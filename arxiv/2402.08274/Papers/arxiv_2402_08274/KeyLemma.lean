module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Papers.arxiv_2402_08274.SpectralGraphs
public import Papers.arxiv_2402_08274.TensorProducts

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Tensor Lifting and the Key Subspace-Pair Lemma

This module formalizes Section 4.2 Part 1–2 (*A Key Lemma*, Eq. (9) and
Lemma 4.5) and Remark 4.6 (`nearly.tex:540-544`) of Dror Chawin and Ishay Haviv,
*Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`), under standard Lean axioms:

1. **The tensor-lifting function $g : \mathbb{F}_p^t \to \mathbb{F}_p^{t^{p-1}+p-1}$**:
   `Papers.arxiv_2402_08274.tensorLiftMap`, the dot-product identity
   `Papers.arxiv_2402_08274.dotProduct_tensorLiftMap` ($\langle g(v_1), g(v_2) \rangle =
   \langle v_1, v_2 \rangle^{p-1} + (p - 1)$), and the Fermat's Little Theorem orthogonality
   reversal characterizations `Papers.arxiv_2402_08274.dotProduct_tensorLiftMap_eq_zero_iff` and
   `Papers.arxiv_2402_08274.areOrthogonalVec_tensorLiftMap_iff`.
2. **Orthogonal subspaces and the Key Lemma (Lemma 4.5)**:
   `Papers.arxiv_2402_08274.AreOrthogonalSubmodules`,
   `Papers.arxiv_2402_08274.tensorLiftPreimage`,
   `Papers.arxiv_2402_08274.card_mul_card_tensorLiftPreimage_le`, and
   `Papers.arxiv_2402_08274.exists_pair_collection_zmod` constructing a collection $\mathcal{C}$
   of pairs $(C_1, C_2)$ of subsets of $\mathbb{F}_p^t$ of size at most $p^{2t(t^{p-1}+p-1)}$ with
   $|C_1| \cdot |C_2| \le p^{t+2}$ covering every cross-non-orthogonal pair $(A_1, A_2)$.
3. **Remark 4.6 (two-squares variant)**:
   replacing the $p - 1$ ones in $g$ by two fixed field elements $a, b \in \mathbb{F}_p$ satisfying
   $a^2 + b^2 = p - 1$ (`ZMod.sq_add_sq`), yielding `Papers.arxiv_2402_08274.tensorLiftTwoSqMap`,
   `Papers.arxiv_2402_08274.tensorLiftTwoSqPreimage`,
   `Papers.arxiv_2402_08274.exists_pair_collection_zmod_two_sq` with collection size bound
   $p^{2t(t^{p-1}+2)}$, and the strict comparison
   `Papers.arxiv_2402_08274.two_sq_collection_bound_lt` for $p \ge 5$ and $t \ge 1$.

## Main declarations

- `Papers.arxiv_2402_08274.tensorLiftMap`,
  `Papers.arxiv_2402_08274.tensorLiftMap_def`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftMap`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftMap_eq_zero_iff`,
  `Papers.arxiv_2402_08274.areOrthogonalVec_tensorLiftMap_iff`: the tensor-lifting function $g$
  and its dot-product and orthogonality reversal properties.
- `Papers.arxiv_2402_08274.AreOrthogonalSubmodules`,
  `Papers.arxiv_2402_08274.areOrthogonalSubmodules_def`,
  `Papers.arxiv_2402_08274.areOrthogonalSubmodules_iff`,
  `Papers.arxiv_2402_08274.areOrthogonalSubmodules_span_of_forall`,
  `Papers.arxiv_2402_08274.tensorLiftPreimage`,
  `Papers.arxiv_2402_08274.mem_tensorLiftPreimage_iff`,
  `Papers.arxiv_2402_08274.dotProduct_ne_zero_of_mem_tensorLiftPreimage`,
  `Papers.arxiv_2402_08274.card_mul_card_tensorLiftPreimage_le`,
  `Papers.arxiv_2402_08274.exists_pair_collection_zmod`: orthogonal submodules, preimage sets
  $g^{-1}(W)$, and the key subspace-pair collection $\mathcal{C}$.
- `Papers.arxiv_2402_08274.tensorLiftTwoSqMap`,
  `Papers.arxiv_2402_08274.tensorLiftTwoSqMap_def`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftTwoSqMap`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftTwoSqMap_eq_zero_iff`,
  `Papers.arxiv_2402_08274.areOrthogonalVec_tensorLiftTwoSqMap_iff`,
  `Papers.arxiv_2402_08274.tensorLiftTwoSqPreimage`,
  `Papers.arxiv_2402_08274.mem_tensorLiftTwoSqPreimage_iff`,
  `Papers.arxiv_2402_08274.dotProduct_ne_zero_of_mem_tensorLiftTwoSqPreimage`,
  `Papers.arxiv_2402_08274.card_mul_card_tensorLiftTwoSqPreimage_le`,
  `Papers.arxiv_2402_08274.exists_pair_collection_zmod_two_sq`,
  `Papers.arxiv_2402_08274.two_sq_collection_bound_lt`: Remark 4.6 two-squares variant.

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 4.2:

- Eq. (9): `Papers.arxiv_2402_08274.tensorLiftMap`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftMap`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftMap_eq_zero_iff`,
  `Papers.arxiv_2402_08274.areOrthogonalVec_tensorLiftMap_iff`.
- Lemma 4.5: `Papers.arxiv_2402_08274.AreOrthogonalSubmodules`,
  `Papers.arxiv_2402_08274.tensorLiftPreimage`,
  `Papers.arxiv_2402_08274.card_mul_card_tensorLiftPreimage_le`,
  `Papers.arxiv_2402_08274.exists_pair_collection_zmod`.
- Remark 4.6 (`nearly.tex:540-544`): `Papers.arxiv_2402_08274.tensorLiftTwoSqMap`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftTwoSqMap`,
  `Papers.arxiv_2402_08274.dotProduct_tensorLiftTwoSqMap_eq_zero_iff`,
  `Papers.arxiv_2402_08274.tensorLiftTwoSqPreimage`,
  `Papers.arxiv_2402_08274.card_mul_card_tensorLiftTwoSqPreimage_le`,
  `Papers.arxiv_2402_08274.exists_pair_collection_zmod_two_sq`,
  `Papers.arxiv_2402_08274.two_sq_collection_bound_lt`.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. The Tensor-Lifting Function $g$ and Eq. (9) -/

section TensorLift

/-- The tensor-lifting map `g : (Fin t → ZMod p) → (Fin (t ^ (p - 1) + (p - 1)) → ZMod p)` that
maps a vector `v` to its `(p - 1)`-fold tensor power `vecTensorPow (p - 1) v` followed by `p - 1`
ones. -/
def tensorLiftMap (p t : ℕ) (v : Fin t → ZMod p) :
    Fin (t ^ (p - 1) + (p - 1)) → ZMod p :=
  Fin.append (vecTensorPow (p - 1) v) (fun _ : Fin (p - 1) ↦ 1)

/-- Definitional unfolding of `tensorLiftMap`. -/
lemma tensorLiftMap_def (p t : ℕ) (v : Fin t → ZMod p) :
    tensorLiftMap p t v =
      Fin.append (vecTensorPow (p - 1) v) (fun _ : Fin (p - 1) ↦ 1) := by
  rfl

private lemma dotProduct_append {R : Type*} [Semiring R] {m n : ℕ}
    (u₁ u₂ : Fin m → R) (w₁ w₂ : Fin n → R) :
    Fin.append u₁ w₁ ⬝ᵥ Fin.append u₂ w₂ = u₁ ⬝ᵥ u₂ + w₁ ⬝ᵥ w₂ := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- For any two vectors `v₁, v₂ : Fin t → ZMod p`, the dot product of their tensor lifts equals
`(v₁ ⬝ᵥ v₂) ^ (p - 1) + ((p - 1 : ℕ) : ZMod p)`. -/
theorem dotProduct_tensorLiftMap {p t : ℕ} (v₁ v₂ : Fin t → ZMod p) :
    tensorLiftMap p t v₁ ⬝ᵥ tensorLiftMap p t v₂ =
      (v₁ ⬝ᵥ v₂) ^ (p - 1) + ((p - 1 : ℕ) : ZMod p) := by
  rw [tensorLiftMap_def, tensorLiftMap_def, dotProduct_append, dotProduct_vecTensorPow]
  congr 1
  simp [dotProduct]

private lemma one_add_natCast_sub_one_eq_zero (p : ℕ) [Fact p.Prime] :
    (1 : ZMod p) + ((p - 1 : ℕ) : ZMod p) = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcast : (1 : ZMod p) + ((p - 1 : ℕ) : ZMod p) = ((1 + (p - 1) : ℕ) : ZMod p) := by
    push_cast
    rfl
  rw [hcast, Nat.add_sub_of_le hp1, ZMod.natCast_self]

private lemma pow_sub_one_add_natCast_sub_one_eq_zero_iff (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    x ^ (p - 1) + ((p - 1 : ℕ) : ZMod p) = 0 ↔ x ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hsub_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  by_cases hx : x = 0
  · simp only [hx, zero_pow hsub_ne, zero_add, ne_eq, not_true_eq_false, iff_false]
    intro h0
    have h1 := one_add_natCast_sub_one_eq_zero p
    rw [h0, add_zero] at h1
    exact one_ne_zero h1
  · simp only [ne_eq, hx, not_false_eq_true, iff_true]
    rw [ZMod.pow_card_sub_one_eq_one hx]
    exact one_add_natCast_sub_one_eq_zero p

/-- For a prime `p`, the tensor lifts of `v₁, v₂ : Fin t → ZMod p` are orthogonal if and only if
`v₁` and `v₂` are non-orthogonal (`v₁ ⬝ᵥ v₂ ≠ 0`). -/
theorem dotProduct_tensorLiftMap_eq_zero_iff {p t : ℕ} [Fact p.Prime]
    (v₁ v₂ : Fin t → ZMod p) :
    tensorLiftMap p t v₁ ⬝ᵥ tensorLiftMap p t v₂ = 0 ↔ v₁ ⬝ᵥ v₂ ≠ 0 := by
  rw [dotProduct_tensorLiftMap]
  exact pow_sub_one_add_natCast_sub_one_eq_zero_iff p (v₁ ⬝ᵥ v₂)

/-- For a prime `p`, `AreOrthogonalVec (tensorLiftMap p t v₁) (tensorLiftMap p t v₂)` holds if and
only if `v₁ ⬝ᵥ v₂ ≠ 0`. -/
theorem areOrthogonalVec_tensorLiftMap_iff {p t : ℕ} [Fact p.Prime]
    (v₁ v₂ : Fin t → ZMod p) :
    AreOrthogonalVec (tensorLiftMap p t v₁) (tensorLiftMap p t v₂) ↔ v₁ ⬝ᵥ v₂ ≠ 0 := by
  rw [areOrthogonalVec_iff, dotProduct_tensorLiftMap_eq_zero_iff]

end TensorLift

/-! ### 2. Orthogonal Submodules and the Key Lemma (Lemma 4.5) -/

section KeyLemma

/-- Two submodules `W₁, W₂ : Submodule F (Fin s → F)` are orthogonal with respect to the standard
dot product when `u₁ ⬝ᵥ u₂ = 0` for all `u₁ ∈ W₁` and `u₂ ∈ W₂`. -/
def AreOrthogonalSubmodules {s : ℕ} {F : Type*} [Semiring F]
    (W₁ W₂ : Submodule F (Fin s → F)) : Prop :=
  ∀ u₁ ∈ W₁, ∀ u₂ ∈ W₂, u₁ ⬝ᵥ u₂ = 0

/-- Definitional unfolding of `AreOrthogonalSubmodules`. -/
lemma areOrthogonalSubmodules_def {s : ℕ} {F : Type*} [Semiring F]
    (W₁ W₂ : Submodule F (Fin s → F)) :
    AreOrthogonalSubmodules W₁ W₂ = (∀ u₁ ∈ W₁, ∀ u₂ ∈ W₂, u₁ ⬝ᵥ u₂ = 0) := by
  rfl

/-- Characterization of `AreOrthogonalSubmodules`. -/
@[simp, grind =]
lemma areOrthogonalSubmodules_iff {s : ℕ} {F : Type*} [Semiring F]
    (W₁ W₂ : Submodule F (Fin s → F)) :
    AreOrthogonalSubmodules W₁ W₂ ↔ ∀ u₁ ∈ W₁, ∀ u₂ ∈ W₂, u₁ ⬝ᵥ u₂ = 0 := by
  rfl

/-- If every vector in `S₁` is orthogonal to every vector in `S₂`, then the submodules spanned by
`S₁` and `S₂` are orthogonal. -/
theorem areOrthogonalSubmodules_span_of_forall {s : ℕ} {F : Type*} [CommSemiring F]
    {S₁ S₂ : Set (Fin s → F)} (h : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, u₁ ⬝ᵥ u₂ = 0) :
    AreOrthogonalSubmodules (Submodule.span F S₁) (Submodule.span F S₂) := by
  intro u₁ hu₁ u₂ hu₂
  induction hu₁ using Submodule.span_induction with
  | mem x hx =>
    induction hu₂ using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => exact dotProduct_zero x
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [dotProduct_add, ih₁, ih₂, add_zero]
    | smul c y _ ih => rw [dotProduct_smul, ih, smul_zero]
  | zero => exact zero_dotProduct u₂
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_dotProduct, ih₁, ih₂, add_zero]
  | smul c x _ ih => rw [smul_dotProduct, ih, smul_zero]

/-- The preimage finset `g⁻¹(W) = {v ∈ Fin t → ZMod p | tensorLiftMap p t v ∈ W}` of a submodule
`W : Submodule (ZMod p) (Fin (t ^ (p - 1) + (p - 1)) → ZMod p)`. -/
noncomputable def tensorLiftPreimage (p t : ℕ) [NeZero p]
    (W : Submodule (ZMod p) (Fin (t ^ (p - 1) + (p - 1)) → ZMod p)) :
    Finset (Fin t → ZMod p) := by
  classical
  exact Finset.univ.filter (fun v ↦ tensorLiftMap p t v ∈ W)

/-- Membership characterization for `tensorLiftPreimage`. -/
@[simp, grind =]
lemma mem_tensorLiftPreimage_iff {p t : ℕ} [NeZero p]
    {W : Submodule (ZMod p) (Fin (t ^ (p - 1) + (p - 1)) → ZMod p)}
    {v : Fin t → ZMod p} :
    v ∈ tensorLiftPreimage p t W ↔ tensorLiftMap p t v ∈ W := by
  classical
  simp [tensorLiftPreimage]

/-- If `W₁` and `W₂` are orthogonal submodules of `Fin (t ^ (p - 1) + (p - 1)) → ZMod p`, then
`v₁ ⬝ᵥ v₂ ≠ 0` for all `v₁ ∈ tensorLiftPreimage p t W₁` and `v₂ ∈ tensorLiftPreimage p t W₂`. -/
theorem dotProduct_ne_zero_of_mem_tensorLiftPreimage {p t : ℕ} [Fact p.Prime]
    {W₁ W₂ : Submodule (ZMod p) (Fin (t ^ (p - 1) + (p - 1)) → ZMod p)}
    (horth : AreOrthogonalSubmodules W₁ W₂)
    {v₁ v₂ : Fin t → ZMod p}
    (hv₁ : v₁ ∈ tensorLiftPreimage p t W₁) (hv₂ : v₂ ∈ tensorLiftPreimage p t W₂) :
    v₁ ⬝ᵥ v₂ ≠ 0 := by
  rw [mem_tensorLiftPreimage_iff] at hv₁ hv₂
  exact (dotProduct_tensorLiftMap_eq_zero_iff v₁ v₂).mp (horth _ hv₁ _ hv₂)

/-- For a prime `p`, `2 ≤ t`, and orthogonal submodules `W₁, W₂` of
`Fin (t ^ (p - 1) + (p - 1)) → ZMod p`, the preimages `C₁ = g⁻¹(W₁)` and `C₂ = g⁻¹(W₂)` satisfy
`C₁.card * C₂.card ≤ p ^ (t + 2)`. -/
theorem card_mul_card_tensorLiftPreimage_le (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t)
    {W₁ W₂ : Submodule (ZMod p) (Fin (t ^ (p - 1) + (p - 1)) → ZMod p)}
    (horth : AreOrthogonalSubmodules W₁ W₂) :
    (tensorLiftPreimage p t W₁).card * (tensorLiftPreimage p t W₂).card ≤ p ^ (t + 2) :=
  card_mul_card_le_of_forall_dotProduct_ne_zero p t ht
    (tensorLiftPreimage p t W₁) (tensorLiftPreimage p t W₂)
    (fun _ hv₁ _ hv₂ ↦ dotProduct_ne_zero_of_mem_tensorLiftPreimage horth hv₁ hv₂)

private lemma three_le_tensorLiftDim (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t) :
    3 ≤ t ^ (p - 1) + (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p - 1 := by omega
  have hpow : 2 ≤ t ^ (p - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ t ^ 1 := Nat.pow_le_pow_left ht 1
      _ ≤ t ^ (p - 1) := Nat.pow_le_pow_right (by omega) hp1
  omega

private noncomputable def subspaceOfTuple {p t s : ℕ} (hs : 3 ≤ s)
    (g : (Fin t → ZMod p) → (Fin s → ZMod p))
    (f : Fin s → Fin t → ZMod p) :
    Submodule (ZMod p) (Fin s → ZMod p) := by
  classical
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let i₂ : Fin s := ⟨2, by omega⟩
  exact
    if f i₀ ≠ f i₁ then
      Submodule.span (ZMod p) (Set.range (fun i ↦ g (f i)))
    else if f i₁ = f i₂ then
      Submodule.span (ZMod p) {g (f i₀)}
    else
      ⊥

private lemma exists_subspaceOfTuple_eq_span_image (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (ht : 2 ≤ t) (hs3 : 3 ≤ s) (g : (Fin t → ZMod p) → (Fin s → ZMod p))
    (A : Finset (Fin t → ZMod p)) :
    ∃ f : Fin s → Fin t → ZMod p,
      subspaceOfTuple hs3 g f =
        Submodule.span (ZMod p) (g '' (A : Set (Fin t → ZMod p))) := by
  classical
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  let i₂ : Fin s := ⟨2, by omega⟩
  have hli₀ : LinearIndepOn (ZMod p) g (∅ : Set (Fin t → ZMod p)) :=
    linearIndepOn_empty (ZMod p) g
  have hsub₀ : (∅ : Set (Fin t → ZMod p)) ⊆ (A : Set (Fin t → ZMod p)) :=
    Set.empty_subset _
  let B : Set (Fin t → ZMod p) := hli₀.extend hsub₀
  have hB_span : Submodule.span (ZMod p) (g '' B) =
      Submodule.span (ZMod p) (g '' (A : Set (Fin t → ZMod p))) :=
    hli₀.span_image_extend_eq_span_image hsub₀
  have hB_li : LinearIndependent (ZMod p) (fun x : B ↦ g x.1) :=
    hli₀.linearIndepOn_extend hsub₀
  let Bfin : Finset (Fin t → ZMod p) := B.toFinset
  have hBfin_coe : (Bfin : Set (Fin t → ZMod p)) = B := Set.coe_toFinset B
  have hBfin_card : Bfin.card ≤ s := by
    have hcard_eq : Bfin.card = Fintype.card B := Set.toFinset_card B
    rw [hcard_eq]
    have hle := hB_li.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun (ZMod p)] using hle
  rcases Nat.eq_zero_or_pos Bfin.card with hcard0 | hcard_pos
  · have hB_empty : B = ∅ := by
      rw [← hBfin_coe, Finset.card_eq_zero.mp hcard0, Finset.coe_empty]
    let v₁ : Fin t → ZMod p := fun _ ↦ 1
    have hv₁_ne : (0 : Fin t → ZMod p) ≠ v₁ := by
      intro h0
      have h := congrFun h0 ⟨0, by omega⟩
      exact zero_ne_one h
    let f : Fin s → Fin t → ZMod p := fun j ↦ if j = i₂ then v₁ else 0
    refine ⟨f, ?_⟩
    have hf0 : f i₀ = 0 :=
      ite_eq_right fun h ↦ by have : (0 : ℕ) = 2 := congrArg Fin.val h; omega
    have hf1 : f i₁ = 0 :=
      ite_eq_right fun h ↦ by have : (1 : ℕ) = 2 := congrArg Fin.val h; omega
    have hf2 : f i₂ = v₁ := ite_eq_left rfl
    have h01 : ¬ f i₀ ≠ f i₁ := not_not.mpr (hf0.trans hf1.symm)
    have h12 : ¬ f i₁ = f i₂ := by
      rw [hf1, hf2]
      exact hv₁_ne
    dsimp only [subspaceOfTuple]
    change (if f i₀ ≠ f i₁ then _ else if f i₁ = f i₂ then _ else ⊥) = _
    rw [ite_eq_right h01, ite_eq_right h12, ← hB_span, hB_empty, Set.image_empty,
      Submodule.span_empty]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcard_pos) with hcard1 | hcard2
    · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard1.symm
      let f : Fin s → Fin t → ZMod p := fun _ ↦ v₀
      refine ⟨f, ?_⟩
      have h01 : ¬ f i₀ ≠ f i₁ := not_not.mpr rfl
      have h12 : f i₁ = f i₂ := rfl
      dsimp only [subspaceOfTuple]
      change (if f i₀ ≠ f i₁ then _ else if f i₁ = f i₂ then _ else ⊥) = _
      rw [ite_eq_right h01, ite_eq_left h12, ← hB_span, ← hBfin_coe, hv₀, Finset.coe_singleton,
        Set.image_singleton]
    · let e : Fin Bfin.card ≃ Bfin := Bfin.equivFin.symm
      let f : Fin s → Fin t → ZMod p := fun j ↦
        if hj : j.1 < Bfin.card then (e ⟨j.1, hj⟩).1 else (e ⟨0, hcard_pos⟩).1
      refine ⟨f, ?_⟩
      have hf0 : f i₀ = (e ⟨0, hcard_pos⟩).1 := dite_eq_left hcard_pos
      have hf1 : f i₁ = (e ⟨1, hcard2⟩).1 := dite_eq_left hcard2
      have h01 : f i₀ ≠ f i₁ := by
        rw [hf0, hf1]
        intro heq
        have hsub : e ⟨0, hcard_pos⟩ = e ⟨1, hcard2⟩ := Subtype.ext heq
        have hfin : (⟨0, hcard_pos⟩ : Fin Bfin.card) = ⟨1, hcard2⟩ := e.injective hsub
        exact Nat.zero_ne_one (congrArg Fin.val hfin)
      have hrange : Set.range f = B := by
        rw [← hBfin_coe]
        ext x
        simp only [Set.mem_range, Finset.mem_coe]
        constructor
        · rintro ⟨j, rfl⟩
          dsimp only [f]
          split_ifs with hj
          · exact (e ⟨j.1, hj⟩).2
          · exact (e ⟨0, hcard_pos⟩).2
        · intro hx
          let k : Fin Bfin.card := e.symm ⟨x, hx⟩
          have hk_lt : k.1 < s := lt_of_lt_of_le k.isLt hBfin_card
          refine ⟨⟨k.1, hk_lt⟩, ?_⟩
          dsimp only [f]
          rw [dite_eq_left k.isLt]
          have hkeq : (⟨k.1, k.isLt⟩ : Fin Bfin.card) = k := rfl
          rw [hkeq, Equiv.apply_symm_apply]
      dsimp only [subspaceOfTuple]
      change (if f i₀ ≠ f i₁ then _ else if f i₁ = f i₂ then _ else ⊥) = _
      rw [ite_eq_left h01, ← hB_span, ← hrange]
      congr 1
      ext y
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]

private lemma exists_pair_collection_of_map (p : ℕ) [Fact p.Prime] {t s : ℕ}
    (ht : 2 ≤ t) (hs3 : 3 ≤ s)
    (g : (Fin t → ZMod p) → (Fin s → ZMod p))
    (preimage : Submodule (ZMod p) (Fin s → ZMod p) → Finset (Fin t → ZMod p))
    (hpre_mem : ∀ {W : Submodule (ZMod p) (Fin s → ZMod p)} {v : Fin t → ZMod p},
      v ∈ preimage W ↔ g v ∈ W)
    (hpre_card : ∀ {W₁ W₂ : Submodule (ZMod p) (Fin s → ZMod p)},
      AreOrthogonalSubmodules W₁ W₂ →
      (preimage W₁).card * (preimage W₂).card ≤ p ^ (t + 2))
    (hg_orth : ∀ v₁ v₂ : Fin t → ZMod p, v₁ ⬝ᵥ v₂ ≠ 0 → g v₁ ⬝ᵥ g v₂ = 0) :
    ∃ C : Finset (Finset (Fin t → ZMod p) × Finset (Fin t → ZMod p)),
      C.card ≤ p ^ (2 * t * s) ∧
      (∀ c ∈ C, c.1.card * c.2.card ≤ p ^ (t + 2)) ∧
      (∀ A₁ A₂ : Finset (Fin t → ZMod p),
        (∀ v₁ ∈ A₁, ∀ v₂ ∈ A₂, v₁ ⬝ᵥ v₂ ≠ 0) →
        ∃ c ∈ C, A₁ ⊆ c.1 ∧ A₂ ⊆ c.2) := by
  classical
  let Tuple := Fin s → Fin t → ZMod p
  let orthPairs : Finset (Tuple × Tuple) :=
    Finset.univ.filter (fun q : Tuple × Tuple ↦
      AreOrthogonalSubmodules (subspaceOfTuple hs3 g q.1) (subspaceOfTuple hs3 g q.2))
  let pairMap : Tuple × Tuple → Finset (Fin t → ZMod p) × Finset (Fin t → ZMod p) :=
    fun q ↦ (preimage (subspaceOfTuple hs3 g q.1), preimage (subspaceOfTuple hs3 g q.2))
  let C : Finset (Finset (Fin t → ZMod p) × Finset (Fin t → ZMod p)) :=
    orthPairs.image pairMap
  refine ⟨C, ?_, ?_, ?_⟩
  · have hcard_tuple : Fintype.card Tuple = p ^ (t * s) := by
      simp only [Tuple, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    have hcard_prod : Fintype.card (Tuple × Tuple) = p ^ (2 * t * s) := by
      rw [Fintype.card_prod, hcard_tuple, ← pow_add,
        show t * s + t * s = 2 * t * s by ring]
    calc C.card ≤ orthPairs.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Tuple × Tuple)).card := Finset.card_filter_le _ _
      _ = p ^ (2 * t * s) := by rw [Finset.card_univ, hcard_prod]
  · intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
    exact hpre_card (Finset.mem_filter.mp hq).2
  · intro A₁ A₂ hA
    obtain ⟨f₁, hf₁⟩ := exists_subspaceOfTuple_eq_span_image p ht hs3 g A₁
    obtain ⟨f₂, hf₂⟩ := exists_subspaceOfTuple_eq_span_image p ht hs3 g A₂
    have horth : AreOrthogonalSubmodules
        (subspaceOfTuple hs3 g f₁) (subspaceOfTuple hs3 g f₂) := by
      rw [hf₁, hf₂]
      refine areOrthogonalSubmodules_span_of_forall ?_
      rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
      exact hg_orth v₁ v₂ (hA v₁ hv₁ v₂ hv₂)
    have hmem : pairMap (f₁, f₂) ∈ C :=
      Finset.mem_image.mpr ⟨(f₁, f₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, horth⟩, rfl⟩
    refine ⟨pairMap (f₁, f₂), hmem, ?_, ?_⟩
    · intro v₁ hv₁
      rw [hpre_mem, hf₁]
      exact Submodule.subset_span ⟨v₁, hv₁, rfl⟩
    · intro v₂ hv₂
      rw [hpre_mem, hf₂]
      exact Submodule.subset_span ⟨v₂, hv₂, rfl⟩

/-- For any prime `p` and integer `t ≥ 2`, there exists a collection `C` of pairs of subsets of
`Fin t → ZMod p` such that:
1. `C.card ≤ p ^ (2 * t * (t ^ (p - 1) + (p - 1)))`,
2. `c.1.card * c.2.card ≤ p ^ (t + 2)` for every `c ∈ C`, and
3. for every pair `(A₁, A₂)` of subsets of `Fin t → ZMod p` with `v₁ ⬝ᵥ v₂ ≠ 0` for all
   `v₁ ∈ A₁` and `v₂ ∈ A₂`, there exists `c ∈ C` with `A₁ ⊆ c.1` and `A₂ ⊆ c.2`. -/
theorem exists_pair_collection_zmod (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : Finset (Finset (Fin t → ZMod p) × Finset (Fin t → ZMod p)),
      C.card ≤ p ^ (2 * t * (t ^ (p - 1) + (p - 1))) ∧
      (∀ c ∈ C, c.1.card * c.2.card ≤ p ^ (t + 2)) ∧
      (∀ A₁ A₂ : Finset (Fin t → ZMod p),
        (∀ v₁ ∈ A₁, ∀ v₂ ∈ A₂, v₁ ⬝ᵥ v₂ ≠ 0) →
        ∃ c ∈ C, A₁ ⊆ c.1 ∧ A₂ ⊆ c.2) :=
  exists_pair_collection_of_map p ht (three_le_tensorLiftDim p ht)
    (tensorLiftMap p t) (tensorLiftPreimage p t)
    mem_tensorLiftPreimage_iff
    (fun horth ↦ card_mul_card_tensorLiftPreimage_le p ht horth)
    (fun v₁ v₂ h ↦ (dotProduct_tensorLiftMap_eq_zero_iff v₁ v₂).mpr h)

end KeyLemma

/-! ### 3. Remark 4.6: Two-Squares Variant of the Tensor-Lifting Construction -/

section RemarkTwoSquares

/-- The two-squares variant of the tensor-lifting map (Remark 4.6, `nearly.tex:540-544`), mapping
`v : Fin t → ZMod p` to `(v ^ (⊗ (p - 1)), a, b) : Fin (t ^ (p - 1) + 2) → ZMod p`. -/
def tensorLiftTwoSqMap (p t : ℕ) (a b : ZMod p) (v : Fin t → ZMod p) :
    Fin (t ^ (p - 1) + 2) → ZMod p :=
  Fin.append (vecTensorPow (p - 1) v) (Fin.cons a (Fin.cons b finZeroElim))

/-- Definitional unfolding of `tensorLiftTwoSqMap`. -/
lemma tensorLiftTwoSqMap_def (p t : ℕ) (a b : ZMod p) (v : Fin t → ZMod p) :
    tensorLiftTwoSqMap p t a b v =
      Fin.append (vecTensorPow (p - 1) v) (Fin.cons a (Fin.cons b finZeroElim)) := by
  rfl

/-- For any `a, b : ZMod p` and `v₁, v₂ : Fin t → ZMod p`, the dot product of their two-squares
tensor lifts equals `(v₁ ⬝ᵥ v₂) ^ (p - 1) + (a ^ 2 + b ^ 2)`. -/
theorem dotProduct_tensorLiftTwoSqMap {p t : ℕ} (a b : ZMod p) (v₁ v₂ : Fin t → ZMod p) :
    tensorLiftTwoSqMap p t a b v₁ ⬝ᵥ tensorLiftTwoSqMap p t a b v₂ =
      (v₁ ⬝ᵥ v₂) ^ (p - 1) + (a ^ 2 + b ^ 2) := by
  rw [tensorLiftTwoSqMap_def, tensorLiftTwoSqMap_def, dotProduct_append, dotProduct_vecTensorPow]
  congr 1
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
  ring

/-- For a prime `p` and `a, b : ZMod p` with `a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p)`, the
two-squares tensor lifts of `v₁, v₂ : Fin t → ZMod p` are orthogonal if and only if
`v₁ ⬝ᵥ v₂ ≠ 0`. -/
theorem dotProduct_tensorLiftTwoSqMap_eq_zero_iff {p t : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p))
    (v₁ v₂ : Fin t → ZMod p) :
    tensorLiftTwoSqMap p t a b v₁ ⬝ᵥ tensorLiftTwoSqMap p t a b v₂ = 0 ↔ v₁ ⬝ᵥ v₂ ≠ 0 := by
  rw [dotProduct_tensorLiftTwoSqMap, hab]
  exact pow_sub_one_add_natCast_sub_one_eq_zero_iff p (v₁ ⬝ᵥ v₂)

/-- For a prime `p` and `a, b : ZMod p` with `a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p)`,
`AreOrthogonalVec (tensorLiftTwoSqMap p t a b v₁) (tensorLiftTwoSqMap p t a b v₂)` holds if and
only if `v₁ ⬝ᵥ v₂ ≠ 0`. -/
theorem areOrthogonalVec_tensorLiftTwoSqMap_iff {p t : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p))
    (v₁ v₂ : Fin t → ZMod p) :
    AreOrthogonalVec (tensorLiftTwoSqMap p t a b v₁) (tensorLiftTwoSqMap p t a b v₂) ↔
      v₁ ⬝ᵥ v₂ ≠ 0 := by
  rw [areOrthogonalVec_iff, dotProduct_tensorLiftTwoSqMap_eq_zero_iff hab]

/-- The preimage finset `{v ∈ Fin t → ZMod p | tensorLiftTwoSqMap p t a b v ∈ W}` of a
submodule `W : Submodule (ZMod p) (Fin (t ^ (p - 1) + 2) → ZMod p)`. -/
noncomputable def tensorLiftTwoSqPreimage (p t : ℕ) [NeZero p] (a b : ZMod p)
    (W : Submodule (ZMod p) (Fin (t ^ (p - 1) + 2) → ZMod p)) :
    Finset (Fin t → ZMod p) := by
  classical
  exact Finset.univ.filter (fun v ↦ tensorLiftTwoSqMap p t a b v ∈ W)

/-- Membership characterization for `tensorLiftTwoSqPreimage`. -/
@[simp, grind =]
lemma mem_tensorLiftTwoSqPreimage_iff {p t : ℕ} [NeZero p] {a b : ZMod p}
    {W : Submodule (ZMod p) (Fin (t ^ (p - 1) + 2) → ZMod p)}
    {v : Fin t → ZMod p} :
    v ∈ tensorLiftTwoSqPreimage p t a b W ↔ tensorLiftTwoSqMap p t a b v ∈ W := by
  classical
  simp [tensorLiftTwoSqPreimage]

/-- If `W₁` and `W₂` are orthogonal submodules of `Fin (t ^ (p - 1) + 2) → ZMod p` and
`a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p)`, then `v₁ ⬝ᵥ v₂ ≠ 0` for all
`v₁ ∈ tensorLiftTwoSqPreimage p t a b W₁` and `v₂ ∈ tensorLiftTwoSqPreimage p t a b W₂`. -/
theorem dotProduct_ne_zero_of_mem_tensorLiftTwoSqPreimage {p t : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p))
    {W₁ W₂ : Submodule (ZMod p) (Fin (t ^ (p - 1) + 2) → ZMod p)}
    (horth : AreOrthogonalSubmodules W₁ W₂)
    {v₁ v₂ : Fin t → ZMod p}
    (hv₁ : v₁ ∈ tensorLiftTwoSqPreimage p t a b W₁)
    (hv₂ : v₂ ∈ tensorLiftTwoSqPreimage p t a b W₂) :
    v₁ ⬝ᵥ v₂ ≠ 0 := by
  rw [mem_tensorLiftTwoSqPreimage_iff] at hv₁ hv₂
  exact (dotProduct_tensorLiftTwoSqMap_eq_zero_iff hab v₁ v₂).mp (horth _ hv₁ _ hv₂)

/-- For a prime `p`, `2 ≤ t`, `a, b : ZMod p` with `a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p)`,
and orthogonal submodules `W₁, W₂` of `Fin (t ^ (p - 1) + 2) → ZMod p`, the preimages
`C₁ = g⁻¹(W₁)` and `C₂ = g⁻¹(W₂)` satisfy `C₁.card * C₂.card ≤ p ^ (t + 2)`. -/
theorem card_mul_card_tensorLiftTwoSqPreimage_le (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t)
    {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = ((p - 1 : ℕ) : ZMod p))
    {W₁ W₂ : Submodule (ZMod p) (Fin (t ^ (p - 1) + 2) → ZMod p)}
    (horth : AreOrthogonalSubmodules W₁ W₂) :
    (tensorLiftTwoSqPreimage p t a b W₁).card *
      (tensorLiftTwoSqPreimage p t a b W₂).card ≤ p ^ (t + 2) :=
  card_mul_card_le_of_forall_dotProduct_ne_zero p t ht
    (tensorLiftTwoSqPreimage p t a b W₁) (tensorLiftTwoSqPreimage p t a b W₂)
    (fun _ hv₁ _ hv₂ ↦ dotProduct_ne_zero_of_mem_tensorLiftTwoSqPreimage hab horth hv₁ hv₂)

private lemma three_le_tensorLiftTwoSqDim {p t : ℕ} (ht : 2 ≤ t) :
    3 ≤ t ^ (p - 1) + 2 := by
  have hpow : 1 ≤ t ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Remark 4.6 (two-squares variant of the Key Lemma): for any prime `p` and integer `t ≥ 2`,
replacing the `p - 1` ones in `tensorLiftMap` by two elements `a, b : ZMod p` with
`a ^ 2 + b ^ 2 = p - 1` yields a collection `C` of pairs of subsets of `Fin t → ZMod p` with
`C.card ≤ p ^ (2 * t * (t ^ (p - 1) + 2))` and `c.1.card * c.2.card ≤ p ^ (t + 2)` covering
every cross-non-orthogonal pair `(A₁, A₂)`. -/
theorem exists_pair_collection_zmod_two_sq (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : Finset (Finset (Fin t → ZMod p) × Finset (Fin t → ZMod p)),
      C.card ≤ p ^ (2 * t * (t ^ (p - 1) + 2)) ∧
      (∀ c ∈ C, c.1.card * c.2.card ≤ p ^ (t + 2)) ∧
      (∀ A₁ A₂ : Finset (Fin t → ZMod p),
        (∀ v₁ ∈ A₁, ∀ v₂ ∈ A₂, v₁ ⬝ᵥ v₂ ≠ 0) →
        ∃ c ∈ C, A₁ ⊆ c.1 ∧ A₂ ⊆ c.2) := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p ((p - 1 : ℕ) : ZMod p)
  exact exists_pair_collection_of_map p ht (three_le_tensorLiftTwoSqDim ht)
    (tensorLiftTwoSqMap p t a b) (tensorLiftTwoSqPreimage p t a b)
    mem_tensorLiftTwoSqPreimage_iff
    (fun horth ↦ card_mul_card_tensorLiftTwoSqPreimage_le p ht hab horth)
    (fun v₁ v₂ h ↦ (dotProduct_tensorLiftTwoSqMap_eq_zero_iff hab v₁ v₂).mpr h)

/-- For `p ≥ 5` and `t ≥ 1`, the two-squares collection bound `p ^ (2 * t * (t ^ (p - 1) + 2))`
is strictly smaller than the standard key-lemma bound `p ^ (2 * t * (t ^ (p - 1) + (p - 1)))`
(Remark 4.6). -/
theorem two_sq_collection_bound_lt {p t : ℕ} (hp : 5 ≤ p) (ht : 1 ≤ t) :
    p ^ (2 * t * (t ^ (p - 1) + 2)) < p ^ (2 * t * (t ^ (p - 1) + (p - 1))) := by
  have hexp : 2 * t * (t ^ (p - 1) + 2) < 2 * t * (t ^ (p - 1) + (p - 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact Nat.pow_lt_pow_right (by omega) hexp

end RemarkTwoSquares

end Papers.arxiv_2402_08274
