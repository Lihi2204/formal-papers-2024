module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. C. Dorlas, "A Determinantal Identity",
   arXiv:2408.14526, https://arxiv.org/abs/2408.14526. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2408_14526.Defs

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2408_14526.TableauMatrix
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Section 1 Product Expansion, Laplace Reduction, and Zero-Sum Identity

This module completes the Section 1 zero-sum identity and its `subsetGamma` corollary from
T. C. Dorlas, *A Determinantal Identity* (`arXiv:2408.14526`, `main.tex`, lines 207--218 and
490--566):

1. **Sequence concatenation (`concatSeq`)**: concatenates length-`k` and length-`(n - k)`
   exponent sequences into an exponent tuple on `Fin n`.
2. **Product expansion (`prod_prod_sub_one_eq_sum_powersetCard`)**: expands
   `∏ i ∈ I, ∏ j ∈ J, (a i * a j - 1)` by subset cardinality over `I ×ˢ J`.
3. **Tableau--Kostka product simplification (`sum_powersetCard_prod_mul_vandermonde`)**: combines
   the ordered-partition decomposition with the Kostka transition matrix identities.
4. **First-`k`-columns Laplace expansion (`subsetVandermondePow_concatSeq_eq_sum`)**: expresses
   `subsetVandermondePow a Finset.univ _ (concatSeq α β)` as a signed `k`-subset sum via
   `Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt`.
5. **Reduced expression (`sum_nu_pairProd_subsetVandermonde_eq_reducedExpr`)**: rewrites the
   Section 1 alternating sum in terms of `concatSeq (tildeSeq u) (psiSeq k (n - k) u)`.
6. **Complementarity and palindromic tableau signs (`tildeSeq_add_psiSeq_ne` et seq.)**: shows
   non-palindromic terms vanish and palindromic terms simplify to `(-1) ^ (k * (k + 1) / 2)` times
   the full Vandermonde determinant.
7. **Palindromic sequence count and zero-sum identity
   (`sum_nu_pairProd_subsetVandermonde_eq_zero`)**: counts box sequences and palindromic box
   sequences via binomial coefficients and proves binomial cancellation for all `1 ≤ n`.
8. **`subsetGamma` corollary (`sum_nonempty_nu_subsetGamma_eq`)**: derives the normalized
   complement identity over a field when `a i * a j ≠ 1` for `i ≠ j`.

## Main declarations

* `Papers.arxiv_2408_14526.concatSeq`
* `Papers.arxiv_2408_14526.prod_prod_sub_one_eq_sum_powersetCard`
* `Papers.arxiv_2408_14526.sum_powersetCard_prod_mul_vandermonde`
* `Papers.arxiv_2408_14526.subsetVandermondePow_concatSeq_eq_sum`,
  `Papers.arxiv_2408_14526.sum_powersetCard_nu_subsetVandermondePow_mul`
* `Papers.arxiv_2408_14526.sum_nu_pairProd_subsetVandermonde_eq_reducedExpr`
* `Papers.arxiv_2408_14526.tildeSeq_add_psiSeq_ne`,
  `Papers.arxiv_2408_14526.injective_concatSeq_tildeSeq_psiSeq_iff`,
  `Papers.arxiv_2408_14526.subsetVandermondePow_concatSeq_eq_zero_of_not_palindromic`,
  `Papers.arxiv_2408_14526.subsetVandermondePow_concatSeq_of_palindromic`
* `Papers.arxiv_2408_14526.card_boxSeqs`,
  `Papers.arxiv_2408_14526.card_filter_palindromic_boxSeqs`,
  `Papers.arxiv_2408_14526.sum_nu_pairProd_subsetVandermonde_eq_zero`
* `Papers.arxiv_2408_14526.sum_nonempty_nu_subsetGamma_eq`

## Source correspondence

* Source section of `arXiv:2408.14526` (`main.tex`,
  lines 207--218 and 490--566):
  - `subsetGamma` complement identity (line 208) -> `sum_nonempty_nu_subsetGamma_eq`
  - Zero-sum identity (line 210) -> `sum_nu_pairProd_subsetVandermonde_eq_zero`
  - Product expansion over `I × Iᶜ` (line 218) -> `prod_prod_sub_one_eq_sum_powersetCard`
  - Tableau--Kostka simplification (lines 492--498) -> `sum_powersetCard_prod_mul_vandermonde`
  - First-`k`-columns Laplace expansion (lines 509--524) ->
    `subsetVandermondePow_concatSeq_eq_sum`, `sum_powersetCard_nu_subsetVandermondePow_mul`
  - Reduced expression (line 526) -> `sum_nu_pairProd_subsetVandermonde_eq_reducedExpr`
  - Complementarity and palindromic tableau cancellation (lines 528--558) ->
    `tildeSeq_add_psiSeq_ne`, `injective_concatSeq_tildeSeq_psiSeq_iff`,
    `subsetVandermondePow_concatSeq_eq_zero_of_not_palindromic`,
    `subsetVandermondePow_concatSeq_of_palindromic`
  - Palindromic count and even/odd binomial cancellation (lines 543--564) ->
    `card_boxSeqs`, `card_filter_palindromic_boxSeqs`,
    `sum_nu_pairProd_subsetVandermonde_eq_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14526

open Finset

/-! ### 1. Sequence concatenation -/

section ConcatSeq

/-- Concatenate a length-`k` exponent sequence `α` and a length-`(n - k)` sequence `β` into an
exponent sequence on `Fin n`. -/
def concatSeq {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) : Fin n → ℕ :=
  fun c ↦ if hc : c.1 < k then α ⟨c.1, hc⟩ else β ⟨c.1 - k, by omega⟩

/-- Definitional unfolding of `concatSeq`. -/
theorem concatSeq_def {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) :
    concatSeq α β = fun c ↦ if hc : c.1 < k then α ⟨c.1, hc⟩ else β ⟨c.1 - k, by omega⟩ := by
  rfl

/-- Entrywise evaluation of `concatSeq`. -/
@[simp] theorem concatSeq_apply {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) (c : Fin n) :
    concatSeq α β c = if hc : c.1 < k then α ⟨c.1, hc⟩ else β ⟨c.1 - k, by omega⟩ := by rfl

/-- Evaluation of `concatSeq` on indices strictly below `k`. -/
theorem concatSeq_lt {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) {c : Fin n}
    (hc : c.1 < k) : concatSeq α β c = α ⟨c.1, hc⟩ := by
  simp [hc]

/-- Evaluation of `concatSeq` on indices at or above `k`. -/
theorem concatSeq_ge {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) {c : Fin n}
    (hc : k ≤ c.1) : concatSeq α β c = β ⟨c.1 - k, by omega⟩ := by
  simp [Nat.not_lt.2 hc]

private theorem concatSeq_mk_lt {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ)
    (r : Fin k) (hr : r.1 < n) : concatSeq α β ⟨r.1, hr⟩ = α r :=
  concatSeq_lt α β r.2

private theorem concatSeq_mk_add {n k : ℕ} (α : Fin k → ℕ) (β : Fin (n - k) → ℕ)
    (j : Fin (n - k)) (hj : k + j.1 < n) : concatSeq α β ⟨k + j.1, hj⟩ = β j := by
  rw [concatSeq_ge α β (by dsimp only; omega)]
  congr 1; ext; dsimp only; omega

/-- Injectivity of `concatSeq` in `(α, β)` when `k ≤ n`. -/
theorem concatSeq_inj {n k : ℕ} (hk : k ≤ n) {α₁ α₂ : Fin k → ℕ} {β₁ β₂ : Fin (n - k) → ℕ} :
    concatSeq α₁ β₁ = concatSeq α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  constructor
  · intro h
    refine ⟨funext fun r ↦ ?_, funext fun j ↦ ?_⟩
    · have h' := congrFun h ⟨r.1, by omega⟩
      rwa [concatSeq_mk_lt, concatSeq_mk_lt] at h'
    · have h' := congrFun h ⟨k + j.1, by omega⟩
      rwa [concatSeq_mk_add, concatSeq_mk_add] at h'
  · rintro ⟨rfl, rfl⟩
    rfl

end ConcatSeq

/-! ### 2. Product expansion and Tableau--Kostka simplification -/

section ProductAndKostka

/-- Product expansion of `∏ i ∈ I, ∏ j ∈ J, (a i * a j - 1)` grouped by subset cardinality over
`I ×ˢ J`. -/
theorem prod_prod_sub_one_eq_sum_powersetCard {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I J : Finset (Fin n)) :
    (∏ i ∈ I, ∏ j ∈ J, (a i * a j - 1)) =
      ∑ p ∈ Finset.range (I.card * J.card + 1), (-1 : R) ^ (I.card * J.card - p) *
        ∑ K ∈ (I ×ˢ J).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2) := by
  classical
  have hprod :
      (∏ i ∈ I, ∏ j ∈ J, (a i * a j - 1)) =
        ∏ e ∈ I ×ˢ J, (a e.1 * a e.2 + (-1 : R)) := by
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, Finset.prod_add (fun e ↦ a e.1 * a e.2) (fun _ ↦ (-1 : R)) (I ×ˢ J)]
  have hpow :
      (∑ K ∈ (I ×ˢ J).powerset, (∏ e ∈ K, a e.1 * a e.2) * ∏ _e ∈ (I ×ˢ J) \ K, (-1 : R)) =
        ∑ K ∈ (I ×ˢ J).powerset,
          (-1 : R) ^ (I.card * J.card - K.card) * ∏ e ∈ K, (a e.1 * a e.2) := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hK),
      Finset.card_product, mul_comm]
  rw [hpow]
  have hmaps : ∀ K ∈ (I ×ˢ J).powerset, K.card ∈ Finset.range (I.card * J.card + 1) := by
    intro K hK
    rw [Finset.mem_range, Nat.lt_succ_iff, ← Finset.card_product]
    exact Finset.card_le_card (Finset.mem_powerset.1 hK)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.1 hK).2]

private def boxSeqEquiv (k m p : ℕ) :
    BoxSeq k m p ≃ {u : Fin k → ℕ // u ∈ (boxSeqs k m).filter (fun u ↦ ∑ r : Fin k, u r = p)} where
  toFun u := ⟨u.1, Finset.mem_filter.2 ⟨u.mem, u.sum_eq⟩⟩
  invFun u := ⟨u.1, (Finset.mem_filter.1 u.2).1, (Finset.mem_filter.1 u.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Simplification of `(∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, a e.1 * a e.2) * Δ(I) * Δ(Iᶜ)`
via the ordered-partition decomposition and Kostka transition identities. -/
theorem sum_powersetCard_prod_mul_vandermonde {n k p : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (hI : I.card = k) (hIc : Iᶜ.card = n - k) :
    (∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2)) *
        (subsetVandermonde a I * subsetVandermonde a Iᶜ) =
      ∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p),
        subsetVandermondePow a I hI (tildeSeq u) *
          subsetVandermondePow a Iᶜ hIc (psiSeq k (n - k) u) := by
  classical
  rw [sum_powersetCard_prod_eq_sum_orderedPartitionPoly a I hI, Finset.sum_mul]
  let S := (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p)
  have h1 :
      (∑ u ∈ S,
          orderedPartitionPoly a I (n - k) u * (∏ r : Fin k, esymmOn a Iᶜ (u r)) *
            (subsetVandermonde a I * subsetVandermonde a Iᶜ)) =
        ∑ u : BoxSeq k (n - k) p,
          (orderedPartitionPoly a I (n - k) u.1 * subsetVandermonde a I) *
            ((∏ r : Fin k, esymmOn a Iᶜ (u.1 r)) * subsetVandermonde a Iᶜ) := by
    rw [← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv (boxSeqEquiv k (n - k) p) _ _ fun u ↦ ?_).symm
    dsimp only [boxSeqEquiv, Equiv.coe_fn_mk]
    ring
  rw [h1]
  have hexp :
      (∑ u : BoxSeq k (n - k) p,
          (orderedPartitionPoly a I (n - k) u.1 * subsetVandermonde a I) *
            ((∏ r : Fin k, esymmOn a Iᶜ (u.1 r)) * subsetVandermonde a Iᶜ)) =
        ∑ u : BoxSeq k (n - k) p, ∑ v : BoxSeq k (n - k) p,
          ((kostkaMatrix k (n - k) p u v : R) *
              (orderedPartitionPoly a I (n - k) u.1 * subsetVandermonde a I)) *
            subsetVandermondePow a Iᶜ hIc (psiSeq k (n - k) v.1) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [prod_esymmOn_mul_subsetVandermonde a Iᶜ hIc u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hexp, Finset.sum_comm]
  have h2 :
      (∑ v : BoxSeq k (n - k) p, ∑ u : BoxSeq k (n - k) p,
          ((kostkaMatrix k (n - k) p u v : R) *
              (orderedPartitionPoly a I (n - k) u.1 * subsetVandermonde a I)) *
            subsetVandermondePow a Iᶜ hIc (psiSeq k (n - k) v.1)) =
        ∑ v : BoxSeq k (n - k) p,
          subsetVandermondePow a I hI (tildeSeq v.1) *
            subsetVandermondePow a Iᶜ hIc (psiSeq k (n - k) v.1) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul, sum_kostkaMatrix_mul_orderedPartitionPoly_mul_subsetVandermonde a I hI v]
  rw [h2, ← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv (boxSeqEquiv k (n - k) p) _ _ fun _ ↦ rfl

end ProductAndKostka

/-! ### 3. First-`k`-columns Laplace expansion and reduced expression -/

section LaplaceAndReduced

private theorem neg_one_units_pow_smul {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    ((-1 : ℤˣ) ^ m) • x = (-1 : R) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem neg_one_pow_add_two_mul {R : Type*} [CommRing R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem sum_val_add_card_eq_nu {n : ℕ} (I : Finset (Fin n)) :
    (∑ i ∈ I, i.1) + I.card = nu I := by
  rw [nu_def, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private theorem sum_val_fin_add_eq {k : ℕ} :
    (∑ r : Fin k, r.1) + k = k * (k + 1) / 2 := by
  have h := nu_univ k
  rw [nu_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h
  exact h

private theorem subsetVandermondePow_concatSeq_eq_sum_powersetCard {n k : ℕ} {R : Type*}
    [CommRing R] (hk : k ≤ n) (a : Fin n → R) (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) :
    subsetVandermondePow a Finset.univ (Finset.card_fin n) (concatSeq α β) =
      (-1 : R) ^ (k * (k + 1) / 2) *
        ∑ s : Set.powersetCard (Fin n) k,
          (-1 : R) ^ nu s.val * subsetVandermondePow a s.val (Set.powersetCard.card_eq s) α *
            subsetVandermondePow a s.valᶜ (card_compl_eq_sub (Set.powersetCard.card_eq s)) β := by
  let H : Finset (Fin n) := Finset.univ.filter (fun c : Fin n ↦ c.1 < k)
  let eInit : Fin k ↪o Fin n :=
    ⟨⟨fun r ↦ ⟨r.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, Iff.rfl⟩
  let eTail : Fin (n - k) ↪o Fin n :=
    ⟨⟨fun j ↦ ⟨k + j.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩,
      Nat.add_le_add_iff_left⟩
  have hH_eq : H = (Finset.univ : Finset (Fin k)).map eInit.toEmbedding := by
    ext c
    simp only [H, Finset.mem_filter, Finset.mem_univ, Finset.mem_map, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨fun hc ↦ ⟨⟨c.1, hc⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
  have hH : H.card = k := by rw [hH_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hHc : Hᶜ.card = n - k := card_compl_eq_sub hH
  have hinit : ∀ c : Fin n, c ∈ H ↔ c.1 < k := fun c ↦ by simp [H]
  have hH_emb : H.orderEmbOfFin hH = eInit :=
    (Finset.orderEmbOfFin_unique' hH fun r ↦ by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      exact r.2).symm
  have hHc_emb : Hᶜ.orderEmbOfFin hHc = eTail :=
    (Finset.orderEmbOfFin_unique' hHc fun j ↦ by
      simp only [H, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      change k ≤ k + j.1; omega).symm
  have hdet := Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt
    (powMatrix a (concatSeq α β)) H hH hinit
  rw [← det_powMatrix_eq_subsetVandermondePow, hdet, Matrix.columnMinorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs_card : s.val.card = k := Set.powersetCard.card_eq s
  have hminor1 :
      ((powMatrix a (concatSeq α β)).submatrix (s.val.orderEmbOfFin hs_card)
          (H.orderEmbOfFin hH)).det =
        subsetVandermondePow a s.val hs_card α := by
    rw [subsetVandermondePow_def]
    congr 1; ext i r
    rw [Matrix.submatrix_apply, powMatrix_apply, hH_emb]
    exact congrArg (a _ ^ ·) (concatSeq_mk_lt α β r (by omega))
  have hsc : s.valᶜ.card = n - k := card_compl_eq_sub hs_card
  have hminor2 :
      ((powMatrix a (concatSeq α β)).submatrix
          (s.valᶜ.orderEmbOfFin (k := n - k)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq s]))
          (Hᶜ.orderEmbOfFin (k := n - k)
            (by rw [Finset.card_compl, Fintype.card_fin, hH]))).det =
        subsetVandermondePow a s.valᶜ hsc β := by
    rw [subsetVandermondePow_def]
    congr 1; ext i j
    rw [Matrix.submatrix_apply, powMatrix_apply]
    have hHc' : Hᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hH]) = eTail :=
      hHc_emb
    rw [hHc']
    exact congrArg (a _ ^ ·) (concatSeq_mk_add α β j (by omega))
  rw [hminor1, hminor2, Set.powersetCard.sign_eq_neg_one_pow_sum s, neg_one_units_pow_smul]
  have hexp :
      (∑ i ∈ s.val, i.1) + (∑ r : Fin k, r.1) + 2 * k = nu s.val + k * (k + 1) / 2 := by
    have h1 := sum_val_add_card_eq_nu s.val
    rw [hs_card] at h1
    have h2 := sum_val_fin_add_eq (k := k)
    omega
  have hsign :
      (-1 : R) ^ ((∑ i ∈ s.val, i.1) + ∑ r : Fin k, r.1) =
        (-1 : R) ^ (k * (k + 1) / 2) * (-1 : R) ^ nu s.val := by
    rw [← neg_one_pow_add_two_mul ((∑ i ∈ s.val, i.1) + ∑ r : Fin k, r.1) k, hexp,
      add_comm (nu s.val), pow_add]
  rw [hsign]
  ring

/-- First-`k`-columns Laplace expansion for `subsetVandermondePow` of a concatenated sequence. -/
theorem subsetVandermondePow_concatSeq_eq_sum {n k : ℕ} {R : Type*} [CommRing R] (hk : k ≤ n)
    (a : Fin n → R) (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) :
    subsetVandermondePow a Finset.univ (Finset.card_fin n) (concatSeq α β) =
      (-1 : R) ^ (k * (k + 1) / 2) *
        ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          if hI : I.card = k then
            (-1 : R) ^ nu I * subsetVandermondePow a I hI α *
              subsetVandermondePow a Iᶜ (by rw [Finset.card_compl, Fintype.card_fin, hI]) β
          else 0 := by
  rw [subsetVandermondePow_concatSeq_eq_sum_powersetCard hk a α β]
  congr 1
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let e : {I : Finset (Fin n) // I ∈ P} ≃ Set.powersetCard (Fin n) k :=
    { toFun := fun I ↦ ⟨I.1, Set.powersetCard.mem_iff.2 (Finset.mem_powersetCard.1 I.2).2⟩
      invFun := fun s ↦
        ⟨s.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Set.powersetCard.card_eq s⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort P]
  refine (Fintype.sum_equiv e _ _ fun I ↦ ?_).symm
  have hI : I.1.card = k := (Finset.mem_powersetCard.1 I.2).2
  rw [dite_eq_left hI]
  rfl

/-- Equivalent form of the first-`k`-columns Laplace expansion isolating the `k`-subset sum. -/
theorem sum_powersetCard_nu_subsetVandermondePow_mul {n k : ℕ} {R : Type*} [CommRing R]
    (hk : k ≤ n) (a : Fin n → R) (α : Fin k → ℕ) (β : Fin (n - k) → ℕ) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        if hI : I.card = k then
          (-1 : R) ^ nu I * subsetVandermondePow a I hI α *
            subsetVandermondePow a Iᶜ (by rw [Finset.card_compl, Fintype.card_fin, hI]) β
        else 0) =
      (-1 : R) ^ (k * (k + 1) / 2) *
        subsetVandermondePow a Finset.univ (Finset.card_fin n) (concatSeq α β) := by
  rw [subsetVandermondePow_concatSeq_eq_sum hk a α β, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Reduced Section 1 expression rewriting the alternating `pairProd`-Vandermonde sum over all
subsets `I ⊆ Fin n` in terms of `concatSeq (tildeSeq u) (psiSeq k (n - k) u)`. -/
theorem sum_nu_pairProd_subsetVandermonde_eq_reducedExpr {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) :
    (∑ I : Finset (Fin n), (-1 : R) ^ nu I * (∏ i ∈ I, ∏ j ∈ Iᶜ, (a i * a j - 1)) *
        (subsetVandermonde a I * subsetVandermonde a Iᶜ)) =
      ∑ k ∈ Finset.range (n + 1), ∑ u ∈ boxSeqs k (n - k),
        (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
          subsetVandermondePow a Finset.univ (Finset.card_fin n)
            (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) := by
  classical
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Finset (Fin n))),
      I.card ∈ Finset.range (n + 1) := fun I _ ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hkmem ↦ ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkmem)
  have hfilt :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext I; simp
  rw [hfilt]
  have hstep1 :
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (-1 : R) ^ nu I * (∏ i ∈ I, ∏ j ∈ Iᶜ, (a i * a j - 1)) *
            (subsetVandermonde a I * subsetVandermonde a Iᶜ)) =
        ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ p ∈ Finset.range (k * (n - k) + 1), (-1 : R) ^ (k * (n - k) - p) *
            ∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p),
              if hI : I.card = k then
                (-1 : R) ^ nu I * subsetVandermondePow a I hI (tildeSeq u) *
                  subsetVandermondePow a Iᶜ (card_compl_eq_sub hI) (psiSeq k (n - k) u)
              else 0 := by
    refine Finset.sum_congr rfl fun I hImem ↦ ?_
    have hI : I.card = k := (Finset.mem_powersetCard.1 hImem).2
    have hIc : Iᶜ.card = n - k := card_compl_eq_sub hI
    have hprod := prod_prod_sub_one_eq_sum_powersetCard a I Iᶜ
    rw [hI, hIc] at hprod
    rw [hprod, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hrearr :
        (-1 : R) ^ nu I *
            ((-1 : R) ^ (k * (n - k) - p) *
              ∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2)) *
            (subsetVandermonde a I * subsetVandermonde a Iᶜ) =
          (-1 : R) ^ (k * (n - k) - p) * ((-1 : R) ^ nu I *
            ((∑ K ∈ (I ×ˢ Iᶜ).powersetCard p, ∏ e ∈ K, (a e.1 * a e.2)) *
              (subsetVandermonde a I * subsetVandermonde a Iᶜ))) := by ring
    rw [hrearr, sum_powersetCard_prod_mul_vandermonde a I hI hIc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [dite_eq_left hI]
    ring
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      (∑ p ∈ Finset.range (k * (n - k) + 1),
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            (-1 : R) ^ (k * (n - k) - p) *
              ∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p),
                if hI : I.card = k then
                  (-1 : R) ^ nu I * subsetVandermondePow a I hI (tildeSeq u) *
                    subsetVandermondePow a Iᶜ (card_compl_eq_sub hI) (psiSeq k (n - k) u)
                else 0) =
        ∑ p ∈ Finset.range (k * (n - k) + 1),
          ∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∑ r : Fin k, u r = p),
            (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
              subsetVandermondePow a Finset.univ (Finset.card_fin n)
                (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hsumu : ∑ r : Fin k, u r = p := (Finset.mem_filter.1 hu).2
    have hlap :=
      sum_powersetCard_nu_subsetVandermondePow_mul hk a (tildeSeq u) (psiSeq k (n - k) u)
    rw [hlap, ← mul_assoc, ← pow_add, hsumu]
  rw [hstep2]
  have hmaps_u : ∀ u ∈ boxSeqs k (n - k),
      (∑ r : Fin k, u r) ∈ Finset.range (k * (n - k) + 1) := fun u hu ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : ∑ r : Fin k, u r ≤ ∑ _r : Fin k, (n - k) :=
      Finset.sum_le_sum fun r _ ↦ (mem_boxSeqs.1 hu).2 r
    simpa [Finset.sum_const, smul_eq_mul] using hle
  exact Finset.sum_fiberwise_of_maps_to hmaps_u _

end LaplaceAndReduced

/-! ### 4. Complementarity and palindromic tableau signs -/

section PalindromicSign

/-- For `k ≤ n` and `u ∈ boxSeqs k (n - k)`, every shifted entry `tildeSeq u r` is `< n`. -/
theorem tildeSeq_lt_of_mem_boxSeqs {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) (r : Fin k) : tildeSeq u r < n := by
  have hub := (mem_boxSeqs.1 hu).2 r
  have hr := r.2
  rw [tildeSeq_apply]
  omega

/-- For `k ≤ n` and any `u : Fin k → ℕ`, every shifted conjugate entry `psiSeq k (n - k) u j`
is `< n`. -/
theorem psiSeq_lt_of_mem_boxSeqs {n k : ℕ} (hk : k ≤ n) (u : Fin k → ℕ) (j : Fin (n - k)) :
    psiSeq k (n - k) u j < n := by
  have hphi : phiSeq k (n - k) u j ≤ k := by
    rw [phiSeq_apply]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hj := j.2
  rw [psiSeq_apply]
  omega

/-- Complementarity bound: for `k ≤ n` and `u ∈ boxSeqs k (n - k)`, `tildeSeq u r +
psiSeq k (n - k) u j` is either `≥ n` or `≤ n - 2`, hence never equal to `n - 1`. -/
theorem tildeSeq_add_psiSeq_ne {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) (r : Fin k) (j : Fin (n - k)) :
    tildeSeq u r + psiSeq k (n - k) u j ≠ n - 1 := by
  have hmon := (mem_boxSeqs.1 hu).1
  have hr := r.2
  have hj := j.2
  rw [tildeSeq_apply, psiSeq_apply, phiSeq_apply]
  by_cases hcmp : n - k - 1 - j.1 < u r
  · have hsub : (Finset.univ.filter fun s : Fin k ↦ r ≤ s) ⊆
        Finset.univ.filter fun s : Fin k ↦ n - k - 1 - j.1 < u s := fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact lt_of_lt_of_le hcmp (hmon hs)
    have hcard : k - r.1 ≤ (Finset.univ.filter fun s : Fin k ↦ n - k - 1 - j.1 < u s).card := by
      have him :
          (Finset.univ.filter fun s : Fin k ↦ r ≤ s).image Fin.val = Finset.Ico r.1 k := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨s, hrs, hs⟩ ↦ hs ▸ ⟨hrs, s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
      have hcr : (Finset.univ.filter fun s : Fin k ↦ r ≤ s).card = k - r.1 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
      exact hcr ▸ Finset.card_le_card hsub
    omega
  · rw [not_lt] at hcmp
    have hsub : (Finset.univ.filter fun s : Fin k ↦ n - k - 1 - j.1 < u s) ⊆
        Finset.univ.filter fun s : Fin k ↦ r < s := fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      by_contra hnot
      have hus : u s ≤ u r := hmon (not_lt.1 hnot)
      omega
    have hcard : (Finset.univ.filter fun s : Fin k ↦ n - k - 1 - j.1 < u s).card ≤ k - 1 - r.1 := by
      have him :
          (Finset.univ.filter fun s : Fin k ↦ r < s).image Fin.val = Finset.Ico (r.1 + 1) k := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨s, hrs, hs⟩ ↦ hs ▸ ⟨hrs, s.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
      have hcr : (Finset.univ.filter fun s : Fin k ↦ r < s).card = k - 1 - r.1 := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
        omega
      exact (Finset.card_le_card hsub).trans hcr.le
    omega

private def tildeImage {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin k)).image fun r ↦ ⟨tildeSeq u r, tildeSeq_lt_of_mem_boxSeqs hk hu r⟩

private def psiImage {n k : ℕ} (hk : k ≤ n) (u : Fin k → ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin (n - k))).image fun j ↦
    ⟨psiSeq k (n - k) u j, psiSeq_lt_of_mem_boxSeqs hk u j⟩

private theorem card_tildeImage {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) : (tildeImage hk hu).card = k := by
  rw [tildeImage, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    exact (strictMono_tildeSeq (mem_boxSeqs.1 hu).1).injective (Fin.mk.inj h)

private theorem card_psiImage {n k : ℕ} (hk : k ≤ n) (u : Fin k → ℕ) :
    (psiImage hk u).card = n - k := by
  rw [psiImage, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact (strictMono_psiSeq k (n - k) u).injective (Fin.mk.inj h)

private theorem psiImage_eq_compl_map_rev {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) :
    psiImage hk u = ((tildeImage hk hu).map Fin.revPerm.toEmbedding)ᶜ := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.subset_compl_iff_disjoint_right, Finset.disjoint_left]
    intro y hyT hyS
    rw [psiImage, Finset.mem_image] at hyT
    rw [Finset.mem_map] at hyS
    obtain ⟨j, -, rfl⟩ := hyT
    obtain ⟨x, hxS, hxy⟩ := hyS
    rw [tildeImage, Finset.mem_image] at hxS
    obtain ⟨r, -, rfl⟩ := hxS
    have hval := congrArg Fin.val hxy
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev] at hval
    have hn : 0 < n := by have := j.2; omega
    have hlt := tildeSeq_lt_of_mem_boxSeqs hk hu r
    exact tildeSeq_add_psiSeq_ne hk hu r j (by omega)
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, card_tildeImage hk hu,
      card_psiImage hk u]

private theorem tildeImage_map_rev_eq_iff {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) :
    (tildeImage hk hu).map Fin.revPerm.toEmbedding = tildeImage hk hu ↔
      ∀ r : Fin k, u r + u r.rev = n - k := by
  let S := tildeImage hk hu
  let f : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun r ↦ ⟨tildeSeq u r, tildeSeq_lt_of_mem_boxSeqs hk hu r⟩)
    (fun _ _ hr ↦ Fin.mk_lt_mk.2 (strictMono_tildeSeq (mem_boxSeqs.1 hu).1 hr))
  let g : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (fun r ↦ (f r.rev).rev)
    (fun r₁ r₂ hr ↦ Fin.rev_lt_rev.2 (f.strictMono (Fin.rev_lt_rev.2 hr)))
  have hf_img : Finset.univ.image f = S := rfl
  have hg_img : Finset.univ.image g = S.map Fin.revPerm.toEmbedding := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Fin.revPerm_apply, S, tildeImage]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨f r.rev, ⟨r.rev, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
      refine ⟨s.rev, ?_⟩
      change (f s.rev.rev).rev = _
      rw [Fin.rev_rev]
      rfl
  have hS : S.card = k := card_tildeImage hk hu
  have hSmap : (S.map Fin.revPerm.toEmbedding).card = k := by rw [Finset.card_map, hS]
  have hf_emb : S.orderEmbOfFin hS = f :=
    (Finset.orderEmbOfFin_unique' hS fun r ↦ by
      rw [← hf_img]; exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩).symm
  have hg_emb : (S.map Fin.revPerm.toEmbedding).orderEmbOfFin hSmap = g :=
    (Finset.orderEmbOfFin_unique' hSmap fun r ↦ by
      rw [← hg_img]; exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩).symm
  have hfg_iff : (∀ r : Fin k, f r = g r) ↔ ∀ r : Fin k, u r + u r.rev = n - k := by
    refine forall_congr' fun r ↦ ?_
    have hr := r.2
    have hrev : r.rev.1 = k - 1 - r.1 := by rw [Fin.val_rev]; omega
    have hub := (mem_boxSeqs.1 hu).2 r.rev
    have hfr : (f r).1 = u r + r.1 := tildeSeq_apply u r
    have hgr : (g r).1 = n - (u r.rev + (k - 1 - r.1) + 1) := by
      change (f r.rev).rev.1 = _
      rw [Fin.val_rev, show (f r.rev).1 = u r.rev + r.rev.1 from tildeSeq_apply u r.rev, hrev]
    rw [Fin.ext_iff, hfr, hgr]
    omega
  constructor
  · intro heq
    rw [← hfg_iff]
    intro r
    rw [← hf_emb, ← hg_emb]
    have key : ∀ (T : Finset (Fin n)) (hT : T = S) (hTcard : T.card = k),
        S.orderEmbOfFin hS r = T.orderEmbOfFin hTcard r := by
      rintro T rfl hTcard; rfl
    exact key (S.map Fin.revPerm.toEmbedding) heq hSmap
  · intro hpal
    have hfg := hfg_iff.2 hpal
    change S.map Fin.revPerm.toEmbedding = S
    rw [← hg_img, ← hf_img]
    congr 1
    exact funext fun r ↦ (hfg r).symm

/-- Injectivity of `concatSeq (tildeSeq u) (psiSeq k (n - k) u)` characterizes the palindromic
condition `∀ r : Fin k, u r + u r.rev = n - k`. -/
theorem injective_concatSeq_tildeSeq_psiSeq_iff {n k : ℕ} (hk : k ≤ n) {u : Fin k → ℕ}
    (hu : u ∈ boxSeqs k (n - k)) :
    Function.Injective (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) ↔
      ∀ r : Fin k, u r + u r.rev = n - k := by
  have hdisj_iff :
      Function.Injective (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) ↔
        Disjoint (tildeImage hk hu) (psiImage hk u) := by
    constructor
    · intro hinj
      rw [Finset.disjoint_left]
      intro x hxS hxT
      rw [tildeImage, Finset.mem_image] at hxS
      rw [psiImage, Finset.mem_image] at hxT
      obtain ⟨r, -, rfl⟩ := hxS
      obtain ⟨j, -, hj⟩ := hxT
      have hc1 : concatSeq (tildeSeq u) (psiSeq k (n - k) u) ⟨r.1, by omega⟩ =
          concatSeq (tildeSeq u) (psiSeq k (n - k) u) ⟨k + j.1, by omega⟩ := by
        rw [concatSeq_mk_lt, concatSeq_mk_add]
        exact (congrArg Fin.val hj).symm
      have hval := congrArg Fin.val (hinj hc1)
      dsimp only at hval
      omega
    · intro hdisj c₁ c₂ hceq
      by_cases h1 : c₁.1 < k <;> by_cases h2 : c₂.1 < k
      · rw [concatSeq_lt _ _ h1, concatSeq_lt _ _ h2] at hceq
        have hinj := (strictMono_tildeSeq (mem_boxSeqs.1 hu).1).injective
        exact Fin.ext (congrArg (Fin.val (n := k)) (hinj hceq))
      · rw [concatSeq_lt _ _ h1, concatSeq_ge _ _ (not_lt.1 h2)] at hceq
        exfalso
        have hmem1 : (⟨tildeSeq u ⟨c₁.1, h1⟩, tildeSeq_lt_of_mem_boxSeqs hk hu _⟩ : Fin n) ∈
            tildeImage hk hu := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
        have hmem2 : (⟨tildeSeq u ⟨c₁.1, h1⟩, tildeSeq_lt_of_mem_boxSeqs hk hu _⟩ : Fin n) ∈
            psiImage hk u := by
          rw [psiImage, Finset.mem_image]
          exact ⟨⟨c₂.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext hceq.symm⟩
        exact Finset.disjoint_left.1 hdisj hmem1 hmem2
      · rw [concatSeq_ge _ _ (not_lt.1 h1), concatSeq_lt _ _ h2] at hceq
        exfalso
        have hmem1 : (⟨tildeSeq u ⟨c₂.1, h2⟩, tildeSeq_lt_of_mem_boxSeqs hk hu _⟩ : Fin n) ∈
            tildeImage hk hu := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
        have hmem2 : (⟨tildeSeq u ⟨c₂.1, h2⟩, tildeSeq_lt_of_mem_boxSeqs hk hu _⟩ : Fin n) ∈
            psiImage hk u := by
          rw [psiImage, Finset.mem_image]
          exact ⟨⟨c₁.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext hceq⟩
        exact Finset.disjoint_left.1 hdisj hmem1 hmem2
      · rw [concatSeq_ge _ _ (not_lt.1 h1), concatSeq_ge _ _ (not_lt.1 h2)] at hceq
        have hinj := (strictMono_psiSeq k (n - k) u).injective
        have hmk := congrArg Fin.val (hinj hceq)
        dsimp only at hmk
        exact Fin.ext (by omega)
  have hmap_iff :
      Disjoint (tildeImage hk hu) (psiImage hk u) ↔
        (tildeImage hk hu).map Fin.revPerm.toEmbedding = tildeImage hk hu := by
    rw [psiImage_eq_compl_map_rev hk hu, ← Finset.subset_compl_iff_disjoint_right, compl_compl]
    exact ⟨fun hsub ↦ (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map])).symm,
      fun heq ↦ heq.symm.subset⟩
  exact hdisj_iff.trans (hmap_iff.trans (tildeImage_map_rev_eq_iff hk hu))

/-- Non-palindromic box sequences contribute `0` to the reduced sum over any commutative ring. -/
theorem subsetVandermondePow_concatSeq_eq_zero_of_not_palindromic {n k : ℕ} {R : Type*}
    [CommRing R] (hk : k ≤ n) (a : Fin n → R) {u : Fin k → ℕ} (hu : u ∈ boxSeqs k (n - k))
    (hnot : ¬ ∀ r : Fin k, u r + u r.rev = n - k) :
    subsetVandermondePow a Finset.univ (Finset.card_fin n)
        (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) = 0 := by
  refine subsetVandermondePow_eq_zero_of_not_injective a Finset.univ (Finset.card_fin n) ?_
  rwa [injective_concatSeq_tildeSeq_psiSeq_iff hk hu]

/-- Twice the entry sum of a palindromic sequence equals `k * (n - k)`. -/
theorem two_mul_sum_eq_of_palindromic {n k : ℕ} {u : Fin k → ℕ}
    (hpal : ∀ r : Fin k, u r + u r.rev = n - k) :
    2 * ∑ r : Fin k, u r = k * (n - k) := by
  have hrev : ∑ r : Fin k, u r = ∑ r : Fin k, u r.rev :=
    (Fintype.sum_equiv Fin.revPerm (fun r ↦ u r.rev) u fun r ↦ by simp).symm
  calc
    2 * ∑ r : Fin k, u r = (∑ r : Fin k, u r) + ∑ r : Fin k, u r.rev := by
      rw [two_mul]; nth_rw 2 [hrev]
    _ = ∑ r : Fin k, (u r + u r.rev) := (Finset.sum_add_distrib).symm
    _ = ∑ _r : Fin k, (n - k) := Finset.sum_congr rfl fun r _ ↦ hpal r
    _ = k * (n - k) := by simp

/-- For a palindromic box sequence, `subsetVandermondePow` of `concatSeq (tildeSeq u) (psiSeq u)`
equals `(-1 : R) ^ (∑ r, u r) * subsetVandermonde a Finset.univ`. -/
theorem subsetVandermondePow_concatSeq_of_palindromic {n k : ℕ} {R : Type*} [CommRing R]
    (hk : k ≤ n) (a : Fin n → R) {u : Fin k → ℕ} (hu : u ∈ boxSeqs k (n - k))
    (hpal : ∀ r : Fin k, u r + u r.rev = n - k) :
    subsetVandermondePow a Finset.univ (Finset.card_fin n)
        (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) =
      (-1 : R) ^ (∑ r : Fin k, u r) * subsetVandermonde a Finset.univ := by
  have hinj := (injective_concatSeq_tildeSeq_psiSeq_iff hk hu).2 hpal
  let toFun : Fin k ⊕ Fin (n - k) → Fin n :=
    Sum.elim (fun r ↦ ⟨tildeSeq u r, tildeSeq_lt_of_mem_boxSeqs hk hu r⟩)
      (fun j ↦ ⟨psiSeq k (n - k) u j, psiSeq_lt_of_mem_boxSeqs hk u j⟩)
  have htoFun_inj : Function.Injective toFun := by
    intro x y hxy
    rcases x with r₁ | j₁ <;> rcases y with r₂ | j₂
    · exact congrArg Sum.inl ((strictMono_tildeSeq (mem_boxSeqs.1 hu).1).injective (Fin.mk.inj hxy))
    · exfalso
      have hc : concatSeq (tildeSeq u) (psiSeq k (n - k) u) ⟨r₁.1, by omega⟩ =
          concatSeq (tildeSeq u) (psiSeq k (n - k) u) ⟨k + j₂.1, by omega⟩ := by
        rw [concatSeq_mk_lt, concatSeq_mk_add]
        exact Fin.mk.inj hxy
      have hmk := congrArg Fin.val (hinj hc)
      dsimp only at hmk
      omega
    · exfalso
      have hc : concatSeq (tildeSeq u) (psiSeq k (n - k) u) ⟨k + j₁.1, by omega⟩ =
          concatSeq (tildeSeq u) (psiSeq k (n - k) u) ⟨r₂.1, by omega⟩ := by
        rw [concatSeq_mk_add, concatSeq_mk_lt]
        exact Fin.mk.inj hxy
      have hmk := congrArg Fin.val (hinj hc)
      dsimp only at hmk
      omega
    · exact congrArg Sum.inr ((strictMono_psiSeq k (n - k) u).injective (Fin.mk.inj hxy))
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) = Fintype.card (Fin n) := by simp; omega
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).2 ⟨htoFun_inj, hcard⟩)
  have hkl : k + (n - k) = n := by omega
  let E : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr hkl)
  let σ : Equiv.Perm (Fin n) := E.symm.trans e
  have hcomp :
      concatSeq (tildeSeq u) (psiSeq k (n - k) u) = (fun c : Fin n ↦ (c : ℕ)) ∘ σ := by
    ext c
    by_cases hc : c.1 < k
    · let r : Fin k := ⟨c.1, hc⟩
      have hsymm : E.symm c = Sum.inl r := E.symm_apply_eq.2 (by ext; simp [E, r])
      rw [concatSeq_lt _ _ hc, Function.comp_apply]
      change _ = (e (E.symm c)).1
      rw [hsymm]; rfl
    · let j : Fin (n - k) := ⟨c.1 - k, by omega⟩
      have hsymm : E.symm c = Sum.inr j := E.symm_apply_eq.2 (by ext; simp [E, j]; omega)
      rw [concatSeq_ge _ _ (not_lt.1 hc), Function.comp_apply]
      change _ = (e (E.symm c)).1
      rw [hsymm]; rfl
  have hl : StrictMono (e ∘ Sum.inl) := fun r₁ r₂ hr ↦
    Fin.mk_lt_mk.2 (strictMono_tildeSeq (mem_boxSeqs.1 hu).1 hr)
  have hr : StrictMono (e ∘ Sum.inr) := fun j₁ j₂ hj ↦
    Fin.mk_lt_mk.2 (strictMono_psiSeq k (n - k) u hj)
  have hshuf := TauCeti.sign_shuffle hkl e hl hr
  rw [hcomp, subsetVandermondePow_comp_perm, ← subsetVandermonde_eq_subsetVandermondePow]
  change Equiv.Perm.sign σ • subsetVandermonde a Finset.univ = _
  rw [hshuf, neg_one_units_pow_smul]
  have hsum_e : (∑ r : Fin k, (e (.inl r) : ℕ)) + ∑ r : Fin k, (r : ℕ) =
      (∑ r : Fin k, u r) + 2 * ∑ r : Fin k, r.1 := by
    have heval : (∑ r : Fin k, (e (.inl r) : ℕ)) = ∑ r : Fin k, (u r + r.1) :=
      Finset.sum_congr rfl fun r _ ↦ tildeSeq_apply u r
    rw [heval, Finset.sum_add_distrib]
    ring
  rw [hsum_e, neg_one_pow_add_two_mul]

/-- Combined sign and Vandermonde simplification for a palindromic box sequence. -/
theorem neg_one_pow_mul_subsetVandermondePow_concatSeq_of_palindromic {n k : ℕ} {R : Type*}
    [CommRing R] (hk : k ≤ n) (a : Fin n → R) {u : Fin k → ℕ} (hu : u ∈ boxSeqs k (n - k))
    (hpal : ∀ r : Fin k, u r + u r.rev = n - k) :
    (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
        subsetVandermondePow a Finset.univ (Finset.card_fin n)
          (concatSeq (tildeSeq u) (psiSeq k (n - k) u)) =
      (-1 : R) ^ (k * (k + 1) / 2) * subsetVandermonde a Finset.univ := by
  rw [subsetVandermondePow_concatSeq_of_palindromic hk a hu hpal]
  have htwo := two_mul_sum_eq_of_palindromic hpal
  have hsub : k * (n - k) - (∑ r : Fin k, u r) = ∑ r : Fin k, u r := by omega
  rw [hsub, ← mul_assoc, ← pow_add]
  have hexp : (∑ r : Fin k, u r) + k * (k + 1) / 2 + ∑ r : Fin k, u r =
      k * (k + 1) / 2 + 2 * ∑ r : Fin k, u r := by ring
  rw [hexp, neg_one_pow_add_two_mul]

end PalindromicSign

/-! ### 5. Box sequence counts, zero-sum identity, and `subsetGamma` corollary -/

section ZeroSumAndGamma

private theorem strictMono_add_diff_le {l m : ℕ} (f : Fin l ↪o Fin (l + m)) :
    ∀ d (r s : Fin l), r.1 + d = s.1 → (f r).1 + d ≤ (f s).1 := by
  intro d
  induction d with
  | zero =>
    intro r s hrs
    have : r = s := Fin.ext hrs
    subst this; exact le_rfl
  | succ d ih =>
    intro r s hrs
    let t : Fin l := ⟨r.1 + d, by omega⟩
    have h1 : (f r).1 + d ≤ (f t).1 := ih r t rfl
    have hts : t < s := Fin.lt_def.2 (by dsimp only [t]; omega)
    have h2 : (f t).1 < (f s).1 := f.strictMono hts
    omega

/-- Counting bounded nondecreasing sequences: `(boxSeqs l m).card = (l + m).choose l`. -/
theorem card_boxSeqs (l m : ℕ) : (boxSeqs l m).card = (l + m).choose l := by
  have hpowcard :
      ((Finset.univ : Finset (Fin (l + m))).powersetCard l).card = (l + m).choose l := by
    simp
  rw [← hpowcard]
  refine Finset.card_bij
    (fun u hu ↦ (Finset.univ : Finset (Fin l)).image fun r : Fin l ↦
      (⟨tildeSeq u r, by
        rw [tildeSeq_apply]; have := (mem_boxSeqs.1 hu).2 r; have := r.2; omega⟩ : Fin (l + m)))
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun S hSmem ↦ ?_)
  · refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      exact (strictMono_tildeSeq (mem_boxSeqs.1 hu).1).injective (Fin.mk.inj h)
  · let mkEmb : ∀ {u : Fin l → ℕ}, u ∈ boxSeqs l m → (Fin l ↪o Fin (l + m)) := fun {u} hu ↦
      OrderEmbedding.ofStrictMono
        (fun r ↦ ⟨tildeSeq u r, by
          rw [tildeSeq_apply]; have := (mem_boxSeqs.1 hu).2 r; have := r.2; omega⟩)
        (fun _ _ hr ↦ Fin.mk_lt_mk.2 (strictMono_tildeSeq (mem_boxSeqs.1 hu).1 hr))
    have hS₁ : ((Finset.univ : Finset (Fin l)).image (mkEmb hu₁)).card = l := by
      rw [Finset.card_image_of_injective _ (mkEmb hu₁).injective]; simp
    have heq' : (Finset.univ : Finset (Fin l)).image (mkEmb hu₁) =
        (Finset.univ : Finset (Fin l)).image (mkEmb hu₂) := heq
    have hf₁ := Finset.orderEmbOfFin_unique' hS₁ fun r ↦
      Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩
    have hf₂ := Finset.orderEmbOfFin_unique' hS₁ fun r ↦ by
      change mkEmb hu₂ r ∈ (Finset.univ : Finset (Fin l)).image (mkEmb hu₁)
      rw [heq']; exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, rfl⟩
    ext r
    have hval := congrArg (fun g : Fin l ↪o Fin (l + m) ↦ (g r).1) (hf₁.trans hf₂.symm)
    change tildeSeq u₁ r = tildeSeq u₂ r at hval
    rw [tildeSeq_apply, tildeSeq_apply] at hval
    omega
  · have hS : S.card = l := (Finset.mem_powersetCard.1 hSmem).2
    let f := S.orderEmbOfFin hS
    let u : Fin l → ℕ := fun r ↦ (f r).1 - r.1
    have hge : ∀ r : Fin l, r.1 ≤ (f r).1 := fun r ↦ by
      have hr := r.2
      have := strictMono_add_diff_le f r.1 ⟨0, by omega⟩ r (by simp)
      omega
    have hub : ∀ r : Fin l, u r ≤ m := fun r ↦ by
      have hr := r.2
      have := strictMono_add_diff_le f (l - 1 - r.1) r ⟨l - 1, by omega⟩ (by dsimp only; omega)
      have := (f ⟨l - 1, by omega⟩).2
      dsimp only [u]; omega
    have hmon : Monotone u := fun r₁ r₂ hr ↦ by
      have := strictMono_add_diff_le f (r₂.1 - r₁.1) r₁ r₂ (by have : r₁.1 ≤ r₂.1 := hr; omega)
      have := hge r₁; have := hge r₂
      dsimp only [u]; omega
    refine ⟨u, mem_boxSeqs.2 ⟨hmon, hub⟩, ?_⟩
    have him : (Finset.univ.image fun r : Fin l ↦
        (⟨tildeSeq u r, by rw [tildeSeq_apply]; have := hub r; have := r.2; omega⟩ :
          Fin (l + m))) = Finset.univ.image f := by
      congr 1; ext r; have := hge r; simp [u, tildeSeq_apply, Nat.sub_add_cancel this]
    rw [him, Finset.image_orderEmbOfFin_univ S hS]

private theorem card_filter_palindromic_even {n L : ℕ} (hk : 2 * L ≤ n) :
    ((boxSeqs (2 * L) (n - 2 * L)).filter
        (fun u ↦ ∀ r : Fin (2 * L), u r + u r.rev = n - 2 * L)).card =
      (n / 2).choose L := by
  let m := n - 2 * L
  have hm_eq : L + m / 2 = n / 2 := by omega
  have hm_le : m / 2 ≤ m := Nat.div_le_self m 2
  rw [← hm_eq, ← card_boxSeqs L (m / 2)]
  refine Finset.card_nbij'
    (fun u (r : Fin L) ↦ u ⟨r.1, by omega⟩)
    (fun v (r : Fin (2 * L)) ↦
      if hr : r.1 < L then v ⟨r.1, hr⟩ else m - v ⟨2 * L - 1 - r.1, by omega⟩)
    (fun u hu ↦ ?_) (fun v hv ↦ ?_) (fun u hu ↦ ?_) (fun v _ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_boxSeqs] at hu ⊢
    refine ⟨fun r₁ r₂ hr ↦ hu.1.1 hr, fun r ↦ ?_⟩
    have hr := r.2
    have hpal := hu.2 ⟨r.1, by omega⟩
    have hrev : (⟨r.1, by omega⟩ : Fin (2 * L)) ≤ (⟨r.1, by omega⟩ : Fin (2 * L)).rev := by
      rw [Fin.le_def, Fin.val_rev]; dsimp only; omega
    have hle := hu.1.1 hrev
    omega
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_boxSeqs] at hv ⊢
    refine ⟨⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ?_⟩, fun r ↦ ?_⟩
    · by_cases h1 : r₁.1 < L <;> by_cases h2 : r₂.1 < L
      · simp only [dite_eq_left h1, dite_eq_left h2]; exact hv.1 hr
      · simp only [dite_eq_left h1, dite_eq_right h2]
        have := hv.2 ⟨r₁.1, h1⟩; have := hv.2 ⟨2 * L - 1 - r₂.1, by omega⟩; omega
      · exfalso; have : r₁.1 ≤ r₂.1 := hr; omega
      · simp only [dite_eq_right h1, dite_eq_right h2]
        have hle : (⟨2 * L - 1 - r₂.1, by omega⟩ : Fin L) ≤ ⟨2 * L - 1 - r₁.1, by omega⟩ := by
          change 2 * L - 1 - r₂.1 ≤ 2 * L - 1 - r₁.1
          have : r₁.1 ≤ r₂.1 := hr; omega
        have := hv.1 hle; omega
    · by_cases h : r.1 < L
      · simp only [dite_eq_left h]; have := hv.2 ⟨r.1, h⟩; omega
      · simp only [dite_eq_right h]; omega
    · have hr := r.2
      by_cases h : r.1 < L
      · have hrev : ¬ r.rev.1 < L := by rw [Fin.val_rev]; omega
        simp only [dite_eq_left h, dite_eq_right hrev]
        have hv_eq : v ⟨2 * L - 1 - r.rev.1, by omega⟩ = v ⟨r.1, h⟩ := by
          congr 1; ext; dsimp only; rw [Fin.val_rev]; omega
        rw [hv_eq]
        have := hv.2 ⟨r.1, h⟩
        change v ⟨r.1, h⟩ + (m - v ⟨r.1, h⟩) = m
        omega
      · have hrev : r.rev.1 < L := by rw [Fin.val_rev]; omega
        simp only [dite_eq_right h, dite_eq_left hrev]
        have hv_eq : v ⟨r.rev.1, hrev⟩ = v ⟨2 * L - 1 - r.1, by omega⟩ := by
          congr 1; ext; dsimp only; rw [Fin.val_rev]; omega
        rw [hv_eq]
        have := hv.2 ⟨2 * L - 1 - r.1, by omega⟩
        change m - v ⟨2 * L - 1 - r.1, by omega⟩ + v ⟨2 * L - 1 - r.1, by omega⟩ = m
        omega
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_boxSeqs] at hu
    ext r
    have hr := r.2
    by_cases h : r.1 < L
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]
      have hpal := hu.2 ⟨2 * L - 1 - r.1, by omega⟩
      have hrev : (⟨2 * L - 1 - r.1, by omega⟩ : Fin (2 * L)).rev = r := by
        ext; rw [Fin.val_rev]; dsimp only; omega
      rw [hrev] at hpal
      change m - u ⟨2 * L - 1 - r.1, by omega⟩ = u r
      omega
  · ext r; simp only [dite_eq_left r.2]

private theorem card_filter_palindromic_odd_odd {n L : ℕ} (hk : 2 * L + 1 ≤ n) (hn : Odd n) :
    ((boxSeqs (2 * L + 1) (n - (2 * L + 1))).filter
        (fun u ↦ ∀ r : Fin (2 * L + 1), u r + u r.rev = n - (2 * L + 1))).card =
      (n / 2).choose L := by
  let m := n - (2 * L + 1)
  have hm_even : 2 * (m / 2) = m := by obtain ⟨M, rfl⟩ := hn; omega
  have hm_eq : L + m / 2 = n / 2 := by obtain ⟨M, rfl⟩ := hn; omega
  have hm_le : m / 2 ≤ m := Nat.div_le_self m 2
  rw [← hm_eq, ← card_boxSeqs L (m / 2)]
  refine Finset.card_nbij'
    (fun u (r : Fin L) ↦ u ⟨r.1, by omega⟩)
    (fun v (r : Fin (2 * L + 1)) ↦
      if hr : r.1 < L then v ⟨r.1, hr⟩
      else if heq : r.1 = L then m / 2
      else m - v ⟨2 * L - r.1, by omega⟩)
    (fun u hu ↦ ?_) (fun v hv ↦ ?_) (fun u hu ↦ ?_) (fun v _ ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_boxSeqs] at hu ⊢
    refine ⟨fun r₁ r₂ hr ↦ hu.1.1 hr, fun r ↦ ?_⟩
    have hr := r.2
    have hpal := hu.2 ⟨r.1, by omega⟩
    have hrev : (⟨r.1, by omega⟩ : Fin (2 * L + 1)) ≤
        (⟨r.1, by omega⟩ : Fin (2 * L + 1)).rev := by
      rw [Fin.le_def, Fin.val_rev]; dsimp only; omega
    have hle := hu.1.1 hrev
    omega
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_boxSeqs] at hv ⊢
    refine ⟨⟨fun r₁ r₂ hr ↦ ?_, fun r ↦ ?_⟩, fun r ↦ ?_⟩
    · by_cases h1 : r₁.1 < L <;> by_cases h2 : r₂.1 < L
      · simp only [dite_eq_left h1, dite_eq_left h2]; exact hv.1 hr
      · by_cases heq2 : r₂.1 = L
        · simp only [dite_eq_left h1, dite_eq_right h2, dite_eq_left heq2]; exact hv.2 ⟨r₁.1, h1⟩
        · simp only [dite_eq_left h1, dite_eq_right h2, dite_eq_right heq2]
          have := hv.2 ⟨r₁.1, h1⟩; have := hv.2 ⟨2 * L - r₂.1, by omega⟩; omega
      · exfalso; have : r₁.1 ≤ r₂.1 := hr; omega
      · dsimp only
        by_cases heq1 : r₁.1 = L <;> by_cases heq2 : r₂.1 = L
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left heq1, dite_eq_left heq2]
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left heq1, dite_eq_right heq2]
          have := hv.2 ⟨2 * L - r₂.1, by omega⟩; omega
        · exfalso; have : r₁.1 ≤ r₂.1 := hr; omega
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right heq1, dite_eq_right heq2]
          have hle : (⟨2 * L - r₂.1, by omega⟩ : Fin L) ≤ ⟨2 * L - r₁.1, by omega⟩ := by
            change 2 * L - r₂.1 ≤ 2 * L - r₁.1
            have : r₁.1 ≤ r₂.1 := hr; omega
          have := hv.1 hle; omega
    · by_cases h : r.1 < L
      · simp only [dite_eq_left h]; have := hv.2 ⟨r.1, h⟩; omega
      · by_cases heq : r.1 = L
        · simp only [dite_eq_right h, dite_eq_left heq]; omega
        · simp only [dite_eq_right h, dite_eq_right heq]; omega
    · have hr := r.2
      by_cases h : r.1 < L
      · have hrev : ¬ r.rev.1 < L := by rw [Fin.val_rev]; omega
        have hne : r.rev.1 ≠ L := by rw [Fin.val_rev]; omega
        simp only [dite_eq_left h, dite_eq_right hrev, dite_eq_right hne]
        have hv_eq : v ⟨2 * L - r.rev.1, by omega⟩ = v ⟨r.1, h⟩ := by
          congr 1; ext; dsimp only; rw [Fin.val_rev]; omega
        rw [hv_eq]
        have := hv.2 ⟨r.1, h⟩
        change v ⟨r.1, h⟩ + (m - v ⟨r.1, h⟩) = m
        omega
      · by_cases heq : r.1 = L
        · have hrev_eq : r.rev.1 = L := by rw [Fin.val_rev]; omega
          have hrev : ¬ r.rev.1 < L := by omega
          simp only [dite_eq_right h, dite_eq_right hrev, dite_eq_left heq, dite_eq_left hrev_eq]
          change m / 2 + m / 2 = m
          omega
        · have hrev : r.rev.1 < L := by rw [Fin.val_rev]; omega
          simp only [dite_eq_right h, dite_eq_right heq, dite_eq_left hrev]
          have hv_eq : v ⟨r.rev.1, hrev⟩ = v ⟨2 * L - r.1, by omega⟩ := by
            congr 1; ext; dsimp only; rw [Fin.val_rev]; omega
          rw [hv_eq]
          have := hv.2 ⟨2 * L - r.1, by omega⟩
          change m - v ⟨2 * L - r.1, by omega⟩ + v ⟨2 * L - r.1, by omega⟩ = m
          omega
  · simp only [Finset.mem_coe, Finset.mem_filter, mem_boxSeqs] at hu
    ext r
    have hr := r.2
    by_cases h : r.1 < L
    · simp only [dite_eq_left h]
    · by_cases heq : r.1 = L
      · simp only [dite_eq_right h, dite_eq_left heq]
        have hpal := hu.2 ⟨L, by omega⟩
        have hrev : (⟨L, by omega⟩ : Fin (2 * L + 1)).rev = ⟨L, by omega⟩ := by
          ext; rw [Fin.val_rev]; dsimp only; omega
        rw [hrev] at hpal
        have hrL : r = ⟨L, by omega⟩ := Fin.ext heq
        rw [hrL]
        change m / 2 = u ⟨L, by omega⟩
        omega
      · simp only [dite_eq_right h, dite_eq_right heq]
        have hpal := hu.2 ⟨2 * L - r.1, by omega⟩
        have hrev : (⟨2 * L - r.1, by omega⟩ : Fin (2 * L + 1)).rev = r := by
          ext; rw [Fin.val_rev]; dsimp only; omega
        rw [hrev] at hpal
        change m - u ⟨2 * L - r.1, by omega⟩ = u r
        omega
  · ext r; simp only [dite_eq_left r.2]

/-- Counting palindromic sequences in `boxSeqs k (n - k)` for `k ≤ n`. -/
theorem card_filter_palindromic_boxSeqs {n k : ℕ} (hk : k ≤ n) :
    ((boxSeqs k (n - k)).filter (fun u ↦ ∀ r : Fin k, u r + u r.rev = n - k)).card =
      if Even n ∧ Odd k then 0 else (n / 2).choose (k / 2) := by
  by_cases hEO : Even n ∧ Odd k
  · rw [ite_eq_left hEO, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hpal
    have htwo := two_mul_sum_eq_of_palindromic hpal
    have hnk_odd : Odd (n - k) := by
      obtain ⟨M, rfl⟩ := hEO.1
      obtain ⟨L, rfl⟩ := hEO.2
      exact ⟨M - L - 1, by omega⟩
    have hprod_odd : Odd (k * (n - k)) := hEO.2.mul hnk_odd
    have hprod_even : Even (k * (n - k)) := ⟨∑ r : Fin k, u r, by omega⟩
    exact (Nat.not_even_iff_odd.2 hprod_odd) hprod_even
  · rw [ite_eq_right hEO]
    rcases Nat.even_or_odd k with ⟨L, rfl⟩ | ⟨L, rfl⟩
    · have hk' : 2 * L ≤ n := by omega
      have h2L : (L + L) / 2 = L := by omega
      rw [h2L, show L + L = 2 * L by omega]
      exact card_filter_palindromic_even hk'
    · have hodd_n : Odd n := by
        rcases Nat.even_or_odd n with he | ho
        · exact False.elim (hEO ⟨he, ⟨L, rfl⟩⟩)
        · exact ho
      have hdiv : (2 * L + 1) / 2 = L := by omega
      rw [hdiv]
      exact card_filter_palindromic_odd_odd hk hodd_n

private theorem neg_one_pow_tri_even {R : Type*} [CommRing R] (l : ℕ) :
    (-1 : R) ^ ((2 * l) * (2 * l + 1) / 2) = (-1 : R) ^ l := by
  have hexp : (2 * l) * (2 * l + 1) / 2 = l + 2 * (l * l) := by
    have : (2 * l) * (2 * l + 1) = 2 * (l + 2 * (l * l)) := by ring
    omega
  rw [hexp, neg_one_pow_add_two_mul]

private theorem neg_one_pow_tri_odd {R : Type*} [CommRing R] (l : ℕ) :
    (-1 : R) ^ ((2 * l + 1) * (2 * l + 2) / 2) = -(-1 : R) ^ l := by
  have hexp : (2 * l + 1) * (2 * l + 2) / 2 = l + 1 + 2 * (l * (l + 1)) := by
    have : (2 * l + 1) * (2 * l + 2) = 2 * (l + 1 + 2 * (l * (l + 1))) := by ring
    omega
  rw [hexp, neg_one_pow_add_two_mul, pow_succ, mul_neg_one]

private theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (M : ℕ) (f : ℕ → R) :
    (∑ k ∈ Finset.range (2 * M), f k) = ∑ l ∈ Finset.range M, (f (2 * l) + f (2 * l + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

/-- Section 1 zero-sum identity: for `1 ≤ n` over any commutative ring `R`, the alternating
`nu`/`pairProd`/Vandermonde sum over all subsets `I ⊆ Fin n` vanishes identically. -/
theorem sum_nu_pairProd_subsetVandermonde_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (hn : 1 ≤ n) (a : Fin n → R) :
    (∑ I : Finset (Fin n), (-1 : R) ^ nu I * (∏ i ∈ I, ∏ j ∈ Iᶜ, (a i * a j - 1)) *
        (subsetVandermonde a I * subsetVandermonde a Iᶜ)) = 0 := by
  classical
  rw [sum_nu_pairProd_subsetVandermonde_eq_reducedExpr a]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (∑ u ∈ boxSeqs k (n - k),
          (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
            subsetVandermondePow a Finset.univ (Finset.card_fin n)
              (concatSeq (tildeSeq u) (psiSeq k (n - k) u))) =
        ((if Even n ∧ Odd k then 0 else (n / 2).choose (k / 2) : ℕ) : R) *
          (-1 : R) ^ (k * (k + 1) / 2) * subsetVandermonde a Finset.univ := by
    intro k hkmem
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkmem)
    rw [← Finset.sum_filter_add_sum_filter_not (boxSeqs k (n - k))
      (fun u ↦ ∀ r : Fin k, u r + u r.rev = n - k)]
    have hzero :
        (∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ¬ ∀ r : Fin k, u r + u r.rev = n - k),
            (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
              subsetVandermondePow a Finset.univ (Finset.card_fin n)
                (concatSeq (tildeSeq u) (psiSeq k (n - k) u))) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_filter] at hu
      rw [subsetVandermondePow_concatSeq_eq_zero_of_not_palindromic hk a hu.1 hu.2, mul_zero]
    have hpal :
        (∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∀ r : Fin k, u r + u r.rev = n - k),
            (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
              subsetVandermondePow a Finset.univ (Finset.card_fin n)
                (concatSeq (tildeSeq u) (psiSeq k (n - k) u))) =
          ((if Even n ∧ Odd k then 0 else (n / 2).choose (k / 2) : ℕ) : R) *
            (-1 : R) ^ (k * (k + 1) / 2) * subsetVandermonde a Finset.univ := by
      have hterm :
          (∑ u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∀ r : Fin k, u r + u r.rev = n - k),
              (-1 : R) ^ (k * (n - k) - (∑ r : Fin k, u r) + k * (k + 1) / 2) *
                subsetVandermondePow a Finset.univ (Finset.card_fin n)
                  (concatSeq (tildeSeq u) (psiSeq k (n - k) u))) =
            ∑ _u ∈ (boxSeqs k (n - k)).filter (fun u ↦ ∀ r : Fin k, u r + u r.rev = n - k),
              (-1 : R) ^ (k * (k + 1) / 2) * subsetVandermonde a Finset.univ := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_filter] at hu
        exact neg_one_pow_mul_subsetVandermondePow_concatSeq_of_palindromic hk a hu.1 hu.2
      rw [hterm, Finset.sum_const, card_filter_palindromic_boxSeqs hk, nsmul_eq_mul, mul_assoc]
    rw [hpal, hzero, add_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  suffices hbin :
      (∑ k ∈ Finset.range (n + 1),
          ((if Even n ∧ Odd k then 0 else (n / 2).choose (k / 2) : ℕ) : R) *
            (-1 : R) ^ (k * (k + 1) / 2)) = 0 by
    rw [hbin, zero_mul]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m from (two_mul m).symm, Finset.sum_range_succ]
    have h2m :
        (∑ k ∈ Finset.range (2 * m),
            ((if Even (2 * m) ∧ Odd k then 0 else (2 * m / 2).choose (k / 2) : ℕ) : R) *
              (-1 : R) ^ (k * (k + 1) / 2)) =
          ∑ l ∈ Finset.range m, ((-1 : R) ^ l * 1 ^ (m - l) * (m.choose l : R)) := by
      rw [sum_range_two_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hev1 : ¬ (Even (2 * m) ∧ Odd (2 * l)) := fun h ↦ by obtain ⟨r, hr⟩ := h.2; omega
      have hod1 : Even (2 * m) ∧ Odd (2 * l + 1) := ⟨⟨m, by omega⟩, ⟨l, rfl⟩⟩
      simp only [ite_eq_right hev1, ite_eq_left hod1, Nat.cast_zero, zero_mul, add_zero, one_pow,
        mul_one]
      rw [show (2 * m) / 2 = m by omega, show (2 * l) / 2 = l by omega, neg_one_pow_tri_even,
        mul_comm]
    have hlast :
        ((if Even (2 * m) ∧ Odd (2 * m) then 0 else (2 * m / 2).choose ((2 * m) / 2) : ℕ) : R) *
            (-1 : R) ^ ((2 * m) * (2 * m + 1) / 2) =
          (-1 : R) ^ m * 1 ^ (m - m) * (m.choose m : R) := by
      have hev : ¬ (Even (2 * m) ∧ Odd (2 * m)) := fun h ↦ by obtain ⟨r, hr⟩ := h.2; omega
      simp only [ite_eq_right hev, show (2 * m) / 2 = m by omega, neg_one_pow_tri_even,
        Nat.sub_self, pow_zero, mul_one]
      rw [mul_comm]
    rw [h2m, hlast, ← Finset.sum_range_succ (fun l ↦ (-1 : R) ^ l * 1 ^ (m - l) * (m.choose l : R)),
      ← add_pow (-1 : R) (1 : R) m, neg_add_cancel, zero_pow (by omega)]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_range_two_mul]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hno1 : ¬ (Even (2 * m + 1) ∧ Odd (2 * l)) := fun h ↦ by obtain ⟨r, hr⟩ := h.1; omega
    have hno2 : ¬ (Even (2 * m + 1) ∧ Odd (2 * l + 1)) := fun h ↦ by
      obtain ⟨r, hr⟩ := h.1; omega
    simp only [ite_eq_right hno1, ite_eq_right hno2, show (2 * l) / 2 = l by omega,
      show (2 * l + 1) / 2 = l by omega, neg_one_pow_tri_even, neg_one_pow_tri_odd]
    ring

/-- Normalized `subsetGamma` complement identity over a field `K`: for `1 ≤ n` and `a : Fin n → K`
with `a i * a j ≠ 1` for `i ≠ j`, the sum over nonempty subsets `J' ⊆ Fin n` equals
`-(-1) ^ nu univ * subsetGamma a univ`. -/
theorem sum_nonempty_nu_subsetGamma_eq {n : ℕ} {K : Type*} [Field K] (hn : 1 ≤ n)
    (a : Fin n → K) (ha : ∀ {i j}, i ≠ j → a i * a j ≠ 1) :
    -(∑ J' ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ) =
      (-1 : K) ^ nu (Finset.univ : Finset (Fin n)) * subsetGamma a Finset.univ := by
  classical
  have hp : pairProd a (Finset.univ : Finset (Fin n)) ≠ 0 :=
    pairProd_ne_zero fun _ _ hij ↦ ha hij
  have hsum_zero :
      (∑ J' : Finset (Fin n), (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ) = 0 := by
    have hmul :
        pairProd a (Finset.univ : Finset (Fin n)) *
            (∑ J' : Finset (Fin n), (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ) =
          0 := by
      rw [Finset.mul_sum]
      have hterm :
          (∑ J' : Finset (Fin n),
              pairProd a Finset.univ * ((-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ)) =
            ∑ J' : Finset (Fin n),
              (-1 : K) ^ nu J'ᶜ * (∏ i ∈ J', ∏ j ∈ J'ᶜ, (a i * a j - 1)) *
                (subsetVandermonde a J' * subsetVandermonde a J'ᶜ) := by
        refine Finset.sum_congr rfl fun J' _ ↦ ?_
        have hclear := pairProd_univ_mul_subsetGamma_mul_subsetGamma_compl a J' ha
        calc
          pairProd a Finset.univ * ((-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ)
              = (-1 : K) ^ nu J'ᶜ * (pairProd a Finset.univ *
                  (subsetGamma a J' * subsetGamma a J'ᶜ)) := by ring
          _ = (-1 : K) ^ nu J'ᶜ * ((∏ i ∈ J', ∏ j ∈ J'ᶜ, (a i * a j - 1)) *
                (subsetVandermonde a J' * subsetVandermonde a J'ᶜ)) := by rw [hclear]
          _ = (-1 : K) ^ nu J'ᶜ * (∏ i ∈ J', ∏ j ∈ J'ᶜ, (a i * a j - 1)) *
                (subsetVandermonde a J' * subsetVandermonde a J'ᶜ) := by ring
      rw [hterm]
      let complEquiv : Finset (Fin n) ≃ Finset (Fin n) :=
        { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
      have hreidx :
          (∑ J' : Finset (Fin n),
              (-1 : K) ^ nu J'ᶜ * (∏ i ∈ J', ∏ j ∈ J'ᶜ, (a i * a j - 1)) *
                (subsetVandermonde a J' * subsetVandermonde a J'ᶜ)) =
            ∑ I : Finset (Fin n),
              (-1 : K) ^ nu I * (∏ i ∈ I, ∏ j ∈ Iᶜ, (a i * a j - 1)) *
                (subsetVandermonde a I * subsetVandermonde a Iᶜ) := by
        refine Fintype.sum_equiv complEquiv _ _ fun J' ↦ ?_
        have hc : complEquiv J' = J'ᶜ := rfl
        rw [hc, compl_compl]
        have hcross :
            (∏ i ∈ J', ∏ j ∈ J'ᶜ, (a i * a j - 1)) =
              ∏ j ∈ J'ᶜ, ∏ i ∈ J', (a j * a i - 1) := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by
            rw [mul_comm (a i)]
        rw [hcross, mul_comm (subsetVandermonde a J')]
      rw [hreidx, sum_nu_pairProd_subsetVandermonde_eq_zero hn a]
    exact (mul_eq_zero.1 hmul).resolve_left hp
  have hsplit :
      (∑ J' : Finset (Fin n), (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ) =
        (∑ J' ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
            (-1 : K) ^ nu J'ᶜ * subsetGamma a J' * subsetGamma a J'ᶜ) +
          (-1 : K) ^ nu (Finset.univ : Finset (Fin n)) * subsetGamma a Finset.univ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      Finset.Nonempty]
    congr 1
    have hnot :
        (Finset.univ : Finset (Finset (Fin n))).filter (fun J' ↦ ¬ J'.Nonempty) = {∅} := by
      ext J'; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hnot, Finset.sum_singleton, compl_empty, subsetGamma_empty, mul_one]
  rw [hsplit] at hsum_zero
  exact neg_eq_iff_add_eq_zero.2 hsum_zero

/-- Concrete sanity check: palindromic count at `n = 4, k = 2` equals `2`. -/
theorem card_filter_palindromic_boxSeqs_four_two :
    ((boxSeqs 2 (4 - 2)).filter (fun u ↦ ∀ r : Fin 2, u r + u r.rev = 4 - 2)).card = 2 := by
  rw [card_filter_palindromic_boxSeqs (by omega)]
  decide

/-- Concrete sanity check: the Section 1 zero-sum identity holds on `![2, 3, 5] : Fin 3 → ℤ`. -/
theorem sum_nu_pairProd_subsetVandermonde_three_witness :
    (∑ I : Finset (Fin 3), (-1 : ℤ) ^ nu I *
        (∏ i ∈ I, ∏ j ∈ Iᶜ, ((![2, 3, 5] : Fin 3 → ℤ) i * (![2, 3, 5] : Fin 3 → ℤ) j - 1)) *
        (subsetVandermonde (![2, 3, 5] : Fin 3 → ℤ) I *
          subsetVandermonde (![2, 3, 5] : Fin 3 → ℤ) Iᶜ)) = 0 :=
  sum_nu_pairProd_subsetVandermonde_eq_zero (by omega) _

/-- Concrete sanity check: `subsetGamma` complement identity holds on `![2, 3, 5] : Fin 3 → ℚ`. -/
theorem sum_nonempty_nu_subsetGamma_three_witness :
    -(∑ J' ∈ (Finset.univ : Finset (Finset (Fin 3))).filter Finset.Nonempty,
        (-1 : ℚ) ^ nu J'ᶜ * subsetGamma (![2, 3, 5] : Fin 3 → ℚ) J' *
          subsetGamma (![2, 3, 5] : Fin 3 → ℚ) J'ᶜ) =
      (-1 : ℚ) ^ nu (Finset.univ : Finset (Fin 3)) * subsetGamma (![2, 3, 5] : Fin 3 → ℚ)
        Finset.univ := by
  refine sum_nonempty_nu_subsetGamma_eq (by omega) (![2, 3, 5] : Fin 3 → ℚ) ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

end ZeroSumAndGamma

end Papers.arxiv_2408_14526

end
