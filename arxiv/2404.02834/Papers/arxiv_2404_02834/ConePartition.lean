module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2404_02834.Defs
public import Papers.arxiv_2404_02834.PrimitiveElements
public import Papers.arxiv_2404_02834.ZigZag
public import Papers.arxiv_2404_02834.ZigZagWeights

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.NatCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicial Cone Partition Proof of the Hypergeometric Hodge Number Theorem

This module formalizes Section 4.3 of Ling Long and Yifan Yang, *Hodge numbers of hypergeometric
data* (`arXiv:2404.02834`), completing the first proof of the main theorem (`hodgeMult γ m =
zigZagHodgeCount γ.p γ.q m`) on top of `PrimitiveElements.lean`:

1. **Primitive apexes (`prop:wt-Phi`)**: `distinctBeta`, `betaHitList`, `hitPrefixSum`,
   `primPairList`, `primApex`, `omittedIndex`, `depth_primApex`, `primApex_mem_conePoints`, and
   `primApex_weights_eq_zigZagHodgeMultiset`.
2. **Simplicial cone partition (`prop:partition`, `eq:key`)**: `simplicialCone`, `partitionPiece`,
   `existsUnique_partitionPiece`, `conePoints_eq_iUnion_partitionPiece`, and
   `pairwise_disjoint_partitionPiece`.
3. **Chu–Vandermonde (`eq:eval`), `prop:H-wt`, and Proof 1 of `thm:main`**:
   `chu_vandermonde_alt_sum`, `card_simplicialCone_weight`, `card_partitionPiece_weight`,
   `hodgeMult_eq_card_of_simplicial_partition`, `hodgeMult_eq_card_primApex`,
   `hodgeMult_eq_zigZagHodgeCount_proof1`, `hodgeMult_eq_zero_of_dim_le`, and
   `hodgeMult_eq_zero_of_dim_lt`.

## Formalization notes

See `README.md#formalization-notes` and `Examples.lean` for verified
counterexamples to the `0 ≤ i ≤ L` indexing in Propositions 2 and 3 (`prop:wt-Phi`,
`prop:partition`). All results below are stated in their exact repaired forms (`0 ≤ k ≤ L - 1`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2404_02834

private theorem finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≤ ·)) i j hi hj hij)
      (List.pairwise_iff_getElem.mp (s.sort_nodup (· ≤ ·)) i j hi hj hij)

/-! ### 1. Primitive Apexes `w_0, ..., w_{L-1}` and Proposition 2 (`prop:wt-Phi`) -/

/-- Strictly increasing list of distinct elements of `betaMultiset γ.q`. -/
def distinctBeta (γ : GammaVec) : List ℚ := (betaMultiset γ.q).toFinset.sort (· ≤ ·)
/-- Definitional unfolding of `distinctBeta`. -/
theorem distinctBeta_def (γ : GammaVec) :
    distinctBeta γ = (betaMultiset γ.q).toFinset.sort (· ≤ ·) := by rfl
/-- Membership in `distinctBeta γ` coincides with membership in `betaMultiset γ.q`. -/
@[simp] theorem mem_distinctBeta (γ : GammaVec) {b : ℚ} :
    b ∈ distinctBeta γ ↔ b ∈ betaMultiset γ.q := by
  rw [distinctBeta_def, Finset.mem_sort, Multiset.mem_toFinset]
/-- `distinctBeta γ` is strictly increasing. -/
theorem distinctBeta_pairwise_lt (γ : GammaVec) : (distinctBeta γ).Pairwise (· < ·) :=
  finset_sort_pairwise_lt _
/-- `distinctBeta γ` has no duplicates. -/
theorem distinctBeta_nodup (γ : GammaVec) : (distinctBeta γ).Nodup :=
  (betaMultiset γ.q).toFinset.sort_nodup (· ≤ ·)

/-- Strictly increasing list of indices `j ∈ betaHitSet γ b`. -/
def betaHitList (γ : GammaVec) (b : ℚ) : List (Fin (γ.s - 1)) := (betaHitSet γ b).sort (· ≤ ·)
/-- Definitional unfolding of `betaHitList`. -/
theorem betaHitList_def (γ : GammaVec) (b : ℚ) :
    betaHitList γ b = (betaHitSet γ b).sort (· ≤ ·) := by rfl
/-- Length of `betaHitList γ b` equals `(betaHitSet γ b).card`. -/
@[simp] theorem length_betaHitList (γ : GammaVec) (b : ℚ) :
    (betaHitList γ b).length = (betaHitSet γ b).card := (betaHitSet γ b).length_sort (· ≤ ·)
/-- Membership in `betaHitList γ b` coincides with membership in `betaHitSet γ b`. -/
@[simp] theorem mem_betaHitList (γ : GammaVec) (b : ℚ) {j : Fin (γ.s - 1)} :
    j ∈ betaHitList γ b ↔ j ∈ betaHitSet γ b := Finset.mem_sort (· ≤ ·)
/-- `betaHitList γ b` is strictly increasing. -/
theorem betaHitList_pairwise_lt (γ : GammaVec) (b : ℚ) : (betaHitList γ b).Pairwise (· < ·) :=
  finset_sort_pairwise_lt _
/-- `betaHitList γ b` has no duplicates. -/
theorem betaHitList_nodup (γ : GammaVec) (b : ℚ) : (betaHitList γ b).Nodup :=
  (betaHitSet γ b).sort_nodup (· ≤ ·)

/-- Sum of `|S_b|` over all distinct `b ∈ β` equals `L - 1`. -/
theorem sum_card_betaHitSet (γ : GammaVec) :
    (∑ b ∈ (betaMultiset γ.q).toFinset, (betaHitSet γ b).card) = γ.natLength - 1 := by
  have h1mem : (1 : ℚ) ∈ (betaMultiset γ.q).toFinset :=
    Multiset.mem_toFinset.mpr (mem_betaMultiset.mpr ⟨⟨0, γ.hs⟩,
      one_mem_unitFractions_iff.mpr (γ.hq_pos _)⟩)
  have htot : ∑ b ∈ (betaMultiset γ.q).toFinset, (betaMultiset γ.q).count b = γ.natLength := by
    rw [Multiset.toFinset_sum_count_eq, card_betaMultiset, γ.natLength_eq_sum_q]
  rw [← Finset.add_sum_erase _ _ h1mem] at htot ⊢
  have hrest : ∑ b ∈ (betaMultiset γ.q).toFinset.erase 1, (betaHitSet γ b).card =
      ∑ b ∈ (betaMultiset γ.q).toFinset.erase 1, (betaMultiset γ.q).count b :=
    Finset.sum_congr rfl fun b hb ↦ by
      have hioc := mem_Ioc_of_mem_betaMultiset
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hb))
      exact card_betaHitSet_of_lt_one γ hioc.1 (lt_of_le_of_ne hioc.2 (Finset.mem_erase.mp hb).1)
  rw [hrest, card_betaHitSet_one]; rw [count_betaMultiset_one γ.hq_pos] at htot
  have := γ.two_le_s; omega

/-- Partial sum `v_{b, l}` of the first `l` vertex vectors `e_{r+j}` for `j ∈ betaHitList γ b`. -/
def hitPrefixSum (γ : GammaVec) (b : ℚ) (l : ℕ) : Fin γ.dim → ℤ :=
  (((betaHitList γ b).take l).map fun j ↦
    vertexVec γ ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩).sum

/-- Definitional unfolding of `hitPrefixSum`. -/
theorem hitPrefixSum_def (γ : GammaVec) (b : ℚ) (l : ℕ) :
    hitPrefixSum γ b l =
      (((betaHitList γ b).take l).map fun j ↦
        vertexVec γ
          ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩).sum := by
  rfl

private theorem hitPrefixSum_eq_qVert (γ : GammaVec) (b : ℚ) (l : ℕ) :
    hitPrefixSum γ b l =
      (((betaHitList γ b).take l).map fun j ↦ vertexVec γ (qVert γ j)).sum := by
  rw [hitPrefixSum_def]; simp_rw [qVert_eq_mk]

private theorem list_sum_apply {n : ℕ} (L : List (Fin n → ℤ)) (k : Fin n) :
    L.sum k = (L.map fun v ↦ v k).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih]

/-- Coordinate evaluation of `hitPrefixSum γ b l`. -/
theorem hitPrefixSum_apply (γ : GammaVec) (b : ℚ) (l : ℕ) (k : Fin γ.dim) :
    hitPrefixSum γ b l k =
      if k.1 = 0 then ((min l (betaHitList γ b).length : ℕ) : ℤ)
      else if hkr : γ.r ≤ k.1 then
        if ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ ∈ (betaHitList γ b).take l
          then 1 else 0
      else 0 := by
  rw [hitPrefixSum_eq_qVert, list_sum_apply, List.map_map]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte]
    have h1 : ∀ j ∈ (betaHitList γ b).take l, vertexVec γ (qVert γ j) k = 1 :=
      fun j _ ↦ (Fin.ext hk0 : k = ⟨0, γ.dim_pos⟩) ▸ vertexVec_coord_zero γ _
    rw [List.map_congr_left fun j hj ↦ by exact h1 j hj, List.map_const', List.sum_replicate,
      List.length_take, nsmul_eq_mul, mul_one]
  · simp only [hk0, ↓reduceIte]
    by_cases hkr : γ.r ≤ k.1
    · simp only [hkr, ↓reduceDIte]
      let jk : Fin (γ.s - 1) := ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩
      have hterm : ∀ j ∈ (betaHitList γ b).take l,
          vertexVec γ (qVert γ j) k = if j = jk then 1 else 0 := fun j _ ↦ by
        rw [vertexVec_qVert_apply]
        by_cases hjeq : j = jk
        · subst hjeq; simp [jk, show γ.r + (k.1 - γ.r) = k.1 by omega]
        · simp [hk0, hjeq, show k.1 ≠ γ.r + j.1 from fun h ↦ hjeq (Fin.ext (by simp [jk]; omega))]
      rw [List.map_congr_left fun j hj ↦ by exact hterm j hj]
      have hind : ∀ L : List (Fin (γ.s - 1)), L.Nodup →
          (L.map fun j ↦ if j = jk then (1 : ℤ) else 0).sum = if jk ∈ L then 1 else 0 := by
        intro L hL; induction L with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hL; rw [List.map_cons, List.sum_cons, ih hL.2]
          by_cases hx : x = jk
          · subst hx; simp [hL.1]
          · simp [hx, Ne.symm hx]
      exact hind _ (betaHitList_nodup γ b).take
    · simp only [hkr, ↓reduceDIte]
      have h0 : ∀ j ∈ (betaHitList γ b).take l, vertexVec γ (qVert γ j) k = 0 := fun j _ ↦ by
        rw [vertexVec_qVert_apply]; simp [hk0, show k.1 ≠ γ.r + j.1 by omega]
      rw [List.map_congr_left fun j hj ↦ by exact h0 j hj, List.map_const', List.sum_replicate,
        nsmul_zero]

/-- `hitPrefixSum γ b l` lies in `subconeH γ`. -/
theorem hitPrefixSum_mem_subconeH (γ : GammaVec) (b : ℚ) (l : ℕ) :
    hitPrefixSum γ b l ∈ subconeH γ := by
  rw [hitPrefixSum_eq_qVert]
  have hgen : ∀ L : List (Fin (γ.s - 1)),
      (L.map fun j ↦ vertexVec γ (qVert γ j)).sum ∈ subconeH γ := fun L ↦ by
    induction L with
    | nil => exact (subconeH γ).zero_mem
    | cons j js ih =>
      rw [List.map_cons, List.sum_cons]
      exact (subconeH γ).add_mem
        (by rw [subconeH_def, qVert_def]; exact AddSubmonoid.subset_closure ⟨qCoord γ j, rfl⟩) ih
  exact hgen _

private theorem coneFunctional_hitPrefixSum (γ : GammaVec) (b : ℚ) (l : ℕ) :
    coneFunctional γ (hitPrefixSum γ b l) = 0 := by
  rw [hitPrefixSum_eq_qVert]
  have h : ∀ L : List (Fin (γ.s - 1)),
      coneFunctional γ (L.map fun j ↦ vertexVec γ (qVert γ j)).sum = 0 := fun L ↦ by
    induction L with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.sum_cons, coneFunctional_add, coneFunctional_qVert, ih, zero_add]
  exact h _

/-- Weight of `hitPrefixSum γ b l` is `l` when `l ≤ (betaHitList γ b).length`. -/
theorem weight_hitPrefixSum (γ : GammaVec) (b : ℚ) {l : ℕ} (hl : l ≤ (betaHitList γ b).length) :
    weight (hitPrefixSum γ b l) = (l : ℤ) := by
  rw [weight_of_pos γ.dim_pos, hitPrefixSum_apply]; simp only [↓reduceIte, Nat.min_eq_left hl]

/-- Depth of `ceilVec γ b + hitPrefixSum γ b l` is `depth (ceilVec γ b) + l`. -/
theorem depth_ceilVec_add_hitPrefixSum (γ : GammaVec) {b : ℚ} (hb : b ∈ betaMultiset γ.q)
    {l : ℕ} (hl : l ≤ (betaHitList γ b).length) :
    depth (ceilVec γ b + hitPrefixSum γ b l) = depth (ceilVec γ b) + (l : ℤ) := by
  have hb_pos : 0 < b := (mem_Ioc_of_mem_betaMultiset hb).1
  rw [depth_def, depth_ceilVec γ hb_pos.le, sum_fin_dim_split γ]
  have h0 : min ((ceilVec γ b + hitPrefixSum γ b l) ⟨0, γ.dim_pos⟩) 0 = 0 :=
    min_eq_right (add_nonneg
      (vertexVec_coord_nonneg_of_mem_conePoints γ (ceilVec_mem_conePoints γ hb_pos.le) γ.hr)
      (by rw [hitPrefixSum_apply]; simp))
  have hp : (∑ i : Fin (γ.r - 1), min ((ceilVec γ b + hitPrefixSum γ b l) (pCoord γ i)) 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ min_eq_right (add_nonneg
      (vertexVec_coord_nonneg_of_mem_conePoints γ (ceilVec_mem_conePoints γ hb_pos.le)
        (by simp; omega))
      (by rw [hitPrefixSum_apply]; simp [show ¬ γ.r ≤ i.1 + 1 by omega]))
  have hq : ∀ j : Fin (γ.s - 1), min ((ceilVec γ b + hitPrefixSum γ b l) (qCoord γ j)) 0 =
      -⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ + if j ∈ (betaHitList γ b).take l then 1 else 0 := fun j ↦ by
    simp only [Pi.add_apply, ceilVec_qCoord, hitPrefixSum_apply, val_qCoord,
      show γ.r + j.1 ≠ 0 by have := γ.hr; omega, ↓reduceIte,
      show γ.r ≤ γ.r + j.1 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    by_cases hmem : j ∈ (betaHitList γ b).take l
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)]
      obtain ⟨m, hm⟩ :=
        (mem_betaHitSet_iff γ b j).mp ((mem_betaHitList γ b).mp (List.mem_of_mem_take hmem))
      have hm_pos : 0 < m := by
        exact_mod_cast (hm ▸ mul_pos hb_pos (Nat.cast_pos.mpr (γ.hq_pos _)) : (0 : ℚ) < m)
      rw [hm, Int.floor_intCast]; exact min_eq_left (by omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hmem h).elim), add_zero]
      exact min_eq_left
        (neg_nonpos.mpr (Int.floor_nonneg.mpr (mul_nonneg hb_pos.le (Nat.cast_nonneg _))))
  rw [h0, hp, add_zero, zero_add]; simp_rw [hq, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  have hcard : (∑ j : Fin (γ.s - 1), if j ∈ (betaHitList γ b).take l then (1 : ℤ) else 0) =
      (((betaHitList γ b).take l).toFinset.card : ℤ) := by
    have hf : Finset.univ.filter (fun j : Fin (γ.s - 1) ↦ j ∈ (betaHitList γ b).take l) =
        ((betaHitList γ b).take l).toFinset := by ext j; simp
    rw [← hf, Finset.card_filter, Nat.cast_sum]; simp
  rw [hcard, List.toFinset_card_of_nodup (betaHitList_nodup γ b).take, List.length_take,
    Nat.min_eq_left hl]

/-- Ordered list of pairs `(b, l)` indexing the `L - 1` primitive apexes `w_1, ..., w_{L-1}`. -/
def primPairList (γ : GammaVec) : List (ℚ × ℕ) :=
  (distinctBeta γ).flatMap fun b ↦
    ((List.range (betaHitList γ b).length).reverse).map fun l ↦ (b, l)

/-- Definitional unfolding of `primPairList`. -/
theorem primPairList_def (γ : GammaVec) :
    primPairList γ =
      (distinctBeta γ).flatMap fun b ↦
        ((List.range (betaHitList γ b).length).reverse).map fun l ↦ (b, l) := by rfl

/-- Length of `primPairList γ` equals `γ.natLength - 1`. -/
@[simp] theorem length_primPairList (γ : GammaVec) : (primPairList γ).length = γ.natLength - 1 := by
  rw [primPairList_def, List.length_flatMap]
  have hmap : ((distinctBeta γ).map fun b ↦
      (((List.range (betaHitList γ b).length).reverse).map fun l ↦ (b, l)).length) =
      (distinctBeta γ).map fun b ↦ (betaHitSet γ b).card :=
    List.map_congr_left fun b _ ↦ by simp
  rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, distinctBeta_def, Finset.sort_eq]
  exact sum_card_betaHitSet γ

/-- Membership characterization for `primPairList γ`. -/
theorem mem_primPairList_iff (γ : GammaVec) (x : ℚ × ℕ) :
    x ∈ primPairList γ ↔ x.1 ∈ betaMultiset γ.q ∧ x.2 < (betaHitList γ x.1).length := by
  rw [primPairList_def, List.mem_flatMap]; constructor
  · rintro ⟨b, hb, hx⟩; rcases List.mem_map.mp hx with ⟨l, hl, rfl⟩
    rw [List.mem_reverse, List.mem_range] at hl; exact ⟨(mem_distinctBeta γ).mp hb, hl⟩
  · rintro ⟨hb, hl⟩
    exact ⟨x.1, (mem_distinctBeta γ).mpr hb,
      List.mem_map.mpr ⟨x.2, by rw [List.mem_reverse, List.mem_range]; exact hl, rfl⟩⟩

/-- `primPairList γ` has no duplicates. -/
theorem primPairList_nodup (γ : GammaVec) : (primPairList γ).Nodup := by
  rw [primPairList_def, List.nodup_flatMap]
  refine ⟨fun b _ ↦ (List.nodup_reverse.mpr List.nodup_range).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  refine (distinctBeta_nodup γ).imp_of_mem fun {b₁ b₂} _ _ hne x hx₁ hx₂ ↦ ?_
  rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hx₂ with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

/-- Primitive apex vector `w_k` (`0 ≤ k ≤ L - 1`) in `Fin γ.dim → ℤ`. -/
def primApex (γ : GammaVec) (k : Fin γ.natLength) : Fin γ.dim → ℤ :=
  if hk : k.1 = 0 then 0
  else
    let pair := (primPairList γ)[k.1 - 1]'(by rw [length_primPairList]; omega)
    ceilVec γ pair.1 + hitPrefixSum γ pair.1 pair.2

/-- Definitional unfolding of `primApex`. -/
theorem primApex_def (γ : GammaVec) (k : Fin γ.natLength) :
    primApex γ k =
      if hk : k.1 = 0 then 0
      else
        let pair := (primPairList γ)[k.1 - 1]'(by rw [length_primPairList]; omega)
        ceilVec γ pair.1 + hitPrefixSum γ pair.1 pair.2 := by rfl

/-- `primApex γ 0 = 0`. -/
@[simp] theorem primApex_zero (γ : GammaVec) : primApex γ ⟨0, γ.natLength_pos⟩ = 0 := by
  simp [primApex_def]

/-- Omitted vertex index `s(k) ∈ Fin (γ.dim + 1)` attached to `primApex γ k`. -/
def omittedIndex (γ : GammaVec) (k : Fin γ.natLength) : Fin (γ.dim + 1) :=
  if hk : k.1 = 0 then Fin.last γ.dim
  else
    let pair := (primPairList γ)[k.1 - 1]'(by rw [length_primPairList]; omega)
    let j := (betaHitList γ pair.1)[pair.2]'
      ((mem_primPairList_iff γ pair).mp (List.getElem_mem _)).2
    ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩

/-- Definitional unfolding of `omittedIndex`. -/
theorem omittedIndex_def (γ : GammaVec) (k : Fin γ.natLength) :
    omittedIndex γ k =
      if hk : k.1 = 0 then Fin.last γ.dim
      else
        let pair := (primPairList γ)[k.1 - 1]'(by rw [length_primPairList]; omega)
        let j := (betaHitList γ pair.1)[pair.2]'
          ((mem_primPairList_iff γ pair).mp (List.getElem_mem _)).2
        ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩ := by rfl

/-- `omittedIndex γ 0 = Fin.last γ.dim`. -/
@[simp] theorem omittedIndex_zero (γ : GammaVec) :
    omittedIndex γ ⟨0, γ.natLength_pos⟩ = Fin.last γ.dim := by simp [omittedIndex_def]

private theorem flatMap_getElem_decomp {α β : Type*} (L : List α) (f : α → List β)
    {idx : ℕ} (hidx : idx < (L.flatMap f).length) :
    ∃ t : ℕ, ∃ ht : t < L.length, ∃ pos : ℕ, ∃ hpos : pos < (f (L[t]'ht)).length,
      idx = ((L.take t).map fun a ↦ (f a).length).sum + pos ∧
        (L.flatMap f)[idx]'hidx = (f (L[t]'ht))[pos]'hpos := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
    have hidx_app : idx < (f a ++ as.flatMap f).length := by simpa [List.flatMap_cons] using hidx
    by_cases hlt : idx < (f a).length
    · exact ⟨0, Nat.zero_lt_succ _, idx, hlt, by simp,
        by simp [List.flatMap_cons, List.getElem_append_left hlt]⟩
    · have hidx' : idx - (f a).length < (as.flatMap f).length := by
        rw [List.length_append] at hidx_app; omega
      obtain ⟨t, ht, pos, hpos, heq, hget⟩ := ih hidx'
      exact ⟨t + 1, Nat.succ_lt_succ ht, pos, hpos,
        by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega,
        by simpa [List.flatMap_cons, List.getElem_append_right (not_lt.mp hlt)] using hget⟩

private theorem sum_ite_mem_hitSet (γ : GammaVec) (b : ℚ) :
    (∑ j : Fin (γ.s - 1), if j ∈ betaHitSet γ b then (1 : ℤ) else 0) =
      ((betaHitList γ b).length : ℤ) := by
  rw [length_betaHitList]
  have hf : Finset.univ.filter (fun j : Fin (γ.s - 1) ↦ j ∈ betaHitSet γ b) = betaHitSet γ b := by
    ext j; simp
  rw [← hf, Finset.card_filter, Nat.cast_sum]; simp

private theorem neg_depth_ceilVec_distinctBeta (γ : GammaVec) :
    ∀ t (ht : t < (distinctBeta γ).length),
      -depth (ceilVec γ ((distinctBeta γ)[t]'ht)) =
        ((((distinctBeta γ).take (t + 1)).map fun b ↦ (betaHitList γ b).length).sum : ℤ) := by
  intro t; induction t with
  | zero =>
    intro ht; set b₀ := (distinctBeta γ)[0]'ht
    have hb₀_ioc := mem_Ioc_of_mem_betaMultiset ((mem_distinctBeta γ).mp (List.getElem_mem ht))
    have hgap : ∀ b ∈ betaMultiset γ.q, ¬ (0 < b ∧ b < b₀) := fun b hb ⟨_, hlt⟩ ↦ by
      rcases List.mem_iff_getElem.mp ((mem_distinctBeta γ).mpr hb) with ⟨u, hu, rfl⟩
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (List.pairwise_iff_getElem.mp (distinctBeta_pairwise_lt γ) 0 u ht hu hu0)
    rw [depth_ceilVec γ hb₀_ioc.1.le, neg_neg]
    simp_rw [floor_mul_q_eq_add_ite_of_no_beta_between γ le_rfl hb₀_ioc.1 hb₀_ioc.2 hgap,
      zero_mul, Int.floor_zero, zero_add]
    have htake : (distinctBeta γ).take 1 = [b₀] := by
      rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem ht]; rfl
    rw [htake, List.map_singleton, List.sum_singleton]; exact sum_ite_mem_hitSet γ b₀
  | succ t ih =>
    intro ht; have ht_prev : t < (distinctBeta γ).length := Nat.lt_of_succ_lt ht
    set b₁ := (distinctBeta γ)[t]'ht_prev; set b₂ := (distinctBeta γ)[t + 1]'ht
    have hb₁_ioc := mem_Ioc_of_mem_betaMultiset ((mem_distinctBeta γ).mp (List.getElem_mem ht_prev))
    have hb₂_ioc := mem_Ioc_of_mem_betaMultiset ((mem_distinctBeta γ).mp (List.getElem_mem ht))
    have h12 : b₁ < b₂ :=
      List.pairwise_iff_getElem.mp (distinctBeta_pairwise_lt γ)
        t (t + 1) ht_prev ht (Nat.lt_succ_self t)
    have hgap : ∀ b ∈ betaMultiset γ.q, ¬ (b₁ < b ∧ b < b₂) := fun b hb ⟨h1, h2⟩ ↦ by
      rcases List.mem_iff_getElem.mp ((mem_distinctBeta γ).mpr hb) with ⟨u, hu, rfl⟩
      by_cases hut : u ≤ t
      · rcases eq_or_lt_of_le hut with rfl | hlt
        · exact lt_irrefl _ h1
        · exact lt_asymm h1
            (List.pairwise_iff_getElem.mp (distinctBeta_pairwise_lt γ) u t hu ht_prev hlt)
      · rcases eq_or_lt_of_le (by omega : t + 1 ≤ u) with h | hlt
        · subst h; exact lt_irrefl _ h2
        · exact lt_asymm h2
            (List.pairwise_iff_getElem.mp (distinctBeta_pairwise_lt γ) (t + 1) u ht hu hlt)
    rw [depth_ceilVec γ hb₂_ioc.1.le, neg_neg]
    have hsum_eq : (∑ j : Fin (γ.s - 1), ⌊b₂ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋) =
        (∑ j : Fin (γ.s - 1), ⌊b₁ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋) +
          ∑ j : Fin (γ.s - 1), if j ∈ betaHitSet γ b₂ then (1 : ℤ) else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        floor_mul_q_eq_add_ite_of_no_beta_between γ hb₁_ioc.1.le h12 hb₂_ioc.2 hgap j
    have hprev := ih ht_prev; rw [depth_ceilVec γ hb₁_ioc.1.le, neg_neg] at hprev
    rw [show (distinctBeta γ)[t.succ]'ht = b₂ from rfl, hsum_eq, hprev, sum_ite_mem_hitSet γ b₂,
      List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.cast_add]

/-- Depth of the `k`-th primitive apex (`prop:wt-Phi`, repaired to `0 ≤ k ≤ L - 1`):
`depth (primApex γ k) = -k`. -/
theorem depth_primApex (γ : GammaVec) (k : Fin γ.natLength) :
    depth (primApex γ k) = -(k.1 : ℤ) := by
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = ⟨0, γ.natLength_pos⟩ := Fin.ext hk0; simp [depth_def]
  · rw [primApex_def]; simp only [hk0, ↓reduceDIte]
    have hidx : k.1 - 1 < (primPairList γ).length := by rw [length_primPairList]; omega
    let f : ℚ → List (ℚ × ℕ) := fun b ↦
      ((List.range (betaHitList γ b).length).reverse).map fun l ↦ (b, l)
    obtain ⟨t, ht, pos, hpos, heq_idx, hget⟩ := flatMap_getElem_decomp (distinctBeta γ) f hidx
    have hf_len : ∀ b : ℚ, (f b).length = (betaHitList γ b).length := fun b ↦ by simp [f]
    have hpos_lt : pos < (betaHitList γ ((distinctBeta γ)[t]'ht)).length := by
      simpa [hf_len] using hpos
    have hpair : (primPairList γ)[k.1 - 1]'hidx =
        ((distinctBeta γ)[t]'ht, (betaHitList γ ((distinctBeta γ)[t]'ht)).length - 1 - pos) := by
      change ((distinctBeta γ).flatMap f)[k.1 - 1]'hidx = _
      rw [hget]; simp [f, List.getElem_reverse]
    rw [hpair,
      depth_ceilVec_add_hitPrefixSum γ ((mem_distinctBeta γ).mp (List.getElem_mem ht)) (by omega)]
    have hnd := neg_depth_ceilVec_distinctBeta γ t ht
    rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Nat.cast_add] at hnd
    have hprev_eq : (((distinctBeta γ).take t).map fun a ↦ (f a).length).sum =
        (((distinctBeta γ).take t).map fun b ↦ (betaHitList γ b).length).sum := by
      congr 1; exact List.map_congr_left fun a _ ↦ hf_len a
    rw [hprev_eq] at heq_idx; omega

/-- Every primitive apex `primApex γ k` belongs to `conePoints γ`. -/
theorem primApex_mem_conePoints (γ : GammaVec) (k : Fin γ.natLength) :
    primApex γ k ∈ conePoints γ := by
  by_cases hk0 : k.1 = 0
  · rw [primApex_def]; simp only [hk0, ↓reduceDIte]; exact (conePoints γ).zero_mem
  · rw [primApex_def]; simp only [hk0, ↓reduceDIte]
    have hidx : k.1 - 1 < (primPairList γ).length := by rw [length_primPairList]; omega
    have hmem := (mem_primPairList_iff γ _).mp (List.getElem_mem hidx)
    exact (conePoints γ).add_mem
      (ceilVec_mem_conePoints γ (mem_Ioc_of_mem_betaMultiset hmem.1).1.le)
      (subconeH_le_conePoints γ (hitPrefixSum_mem_subconeH γ _ _))

/-- Weight-multiset identity (`prop:wt-Phi`, repaired to `0 ≤ k ≤ L - 1`): the multiset of weights
of `primApex γ k` equals `zigZagHodgeMultiset γ.p γ.q`. -/
theorem primApex_weights_eq_zigZagHodgeMultiset (γ : GammaVec) :
    (Finset.univ.val.map fun k : Fin γ.natLength ↦ weight (primApex γ k)) =
      zigZagHodgeMultiset γ.p γ.q := by
  have hsplit_fin : (Finset.univ : Finset (Fin γ.natLength)).val =
      (⟨0, γ.natLength_pos⟩ : Fin γ.natLength) ::ₘ
        ((List.finRange (γ.natLength - 1)).map fun j ↦
          (⟨j.1 + 1, by have := j.isLt; have := γ.natLength_pos; omega⟩ : Fin γ.natLength) :
          Multiset (Fin γ.natLength)) := by
    have hnodup : ((⟨0, γ.natLength_pos⟩ : Fin γ.natLength) ::ₘ
        ((List.finRange (γ.natLength - 1)).map fun j ↦
          (⟨j.1 + 1, by have := j.isLt; have := γ.natLength_pos; omega⟩ :
            Fin γ.natLength))).Nodup := by
      rw [Multiset.nodup_cons]
      exact ⟨by simp [Fin.ext_iff], Multiset.coe_nodup.mpr ((List.nodup_finRange _).map fun _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega))⟩
    refine (Multiset.Nodup.ext (Finset.univ : Finset (Fin γ.natLength)).nodup hnodup).mpr fun k ↦ ?_
    simp only [Finset.mem_val, Finset.mem_univ, Multiset.mem_cons, Multiset.mem_coe, List.mem_map,
      List.mem_finRange, true_and, true_iff]
    by_cases hk0 : k.1 = 0
    · exact Or.inl (Fin.ext hk0)
    · exact Or.inr ⟨⟨k.1 - 1, by have := k.isLt; omega⟩, Fin.ext (by simp; omega)⟩
  rw [hsplit_fin, Multiset.map_cons, primApex_zero, weight_zero, Multiset.map_coe, List.map_map]
  have hmap_pairs :
      ((List.finRange (γ.natLength - 1)).map
        ((fun k : Fin γ.natLength ↦ weight (primApex γ k)) ∘
          fun j : Fin (γ.natLength - 1) ↦
            ⟨j.1 + 1, by have := j.isLt; have := γ.natLength_pos; omega⟩)) =
      (primPairList γ).map fun p ↦ weight (ceilVec γ p.1) + (p.2 : ℤ) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
    simp only [Function.comp_apply, primApex_def, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel, weight_add, Fin.val_cast]
    have hi_p : i < (primPairList γ).length := by simpa using hi2
    rw [weight_hitPrefixSum γ _ ((mem_primPairList_iff γ _).mp (List.getElem_mem hi_p)).2.le]
  rw [hmap_pairs, primPairList_def, List.map_flatMap]
  have hflat : ∀ (L : List ℚ) (g : ℚ → List ℤ),
      ((L.flatMap g : List ℤ) : Multiset ℤ) = (L.map fun b ↦ (g b : Multiset ℤ)).sum := fun L g ↦ by
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]
  rw [hflat, ← Multiset.sum_coe, ← Multiset.map_coe, distinctBeta_def, Finset.sort_eq]
  change (0 : ℤ) ::ₘ (∑ b ∈ (betaMultiset γ.q).toFinset,
    (((((List.range (betaHitList γ b).length).reverse).map fun l ↦ (b, l)).map
      fun p ↦ weight (ceilVec γ p.1) + (p.2 : ℤ) : List ℤ) : Multiset ℤ)) = _
  have hterm : ∀ b ∈ (betaMultiset γ.q).toFinset,
      (((((List.range (betaHitList γ b).length).reverse).map fun l ↦ (b, l)).map
        fun p ↦ weight (ceilVec γ p.1) + (p.2 : ℤ) : List ℤ) : Multiset ℤ) =
      (Multiset.range (betaHitSet γ b).card).map fun l : ℕ ↦ weight (ceilVec γ b) + (l : ℤ) :=
    fun b _ ↦ by
      rw [List.map_map, ← Multiset.map_coe, Multiset.coe_reverse, length_betaHitList]; rfl
  rw [Finset.sum_congr rfl hterm, zigZagHodgeMultiset_eq_sum_beta_range γ.hp_pos γ.hq_pos]
  have h1mem : (1 : ℚ) ∈ (betaMultiset γ.q).toFinset :=
    Multiset.mem_toFinset.mpr (mem_betaMultiset.mpr ⟨⟨0, γ.hs⟩,
      one_mem_unitFractions_iff.mpr (γ.hq_pos _)⟩)
  rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
  have hrest :
      (∑ b ∈ (betaMultiset γ.q).toFinset.erase 1,
        (Multiset.range (betaHitSet γ b).card).map fun l : ℕ ↦ weight (ceilVec γ b) + (l : ℤ)) =
      ∑ b ∈ (betaMultiset γ.q).toFinset.erase 1,
        (Multiset.range ((betaMultiset γ.q).count b)).map
          fun l : ℕ ↦ fracWeightInt γ.p γ.q b + (l : ℤ) :=
    Finset.sum_congr rfl fun b hb ↦ by
      have hioc := mem_Ioc_of_mem_betaMultiset
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hb))
      have hlt1 : b < 1 := lt_of_le_of_ne hioc.2 (Finset.mem_erase.mp hb).1
      rw [card_betaHitSet_of_lt_one γ hioc.1 hlt1, weight_ceilVec_of_lt_one γ hioc.1.le hlt1]
  rw [hrest, ← Multiset.cons_add]; congr 1
  rw [card_betaHitSet_one, weight_ceilVec_one, count_betaMultiset_one γ.hq_pos,
    fracWeightInt_one γ.p γ.q γ.h_sum]
  have hrange : ∀ m : ℕ, (0 : ℤ) ::ₘ ((Multiset.range m).map fun l : ℕ ↦ (1 : ℤ) + (l : ℤ)) =
      (Multiset.range (m + 1)).map fun l : ℕ ↦ (0 : ℤ) + (l : ℤ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Multiset.range_succ, Multiset.map_cons, Multiset.cons_swap, ih]
      conv_rhs => rw [Multiset.range_succ, Multiset.map_cons]
      congr 1; push_cast; omega
  simpa [Nat.sub_add_cancel γ.hs] using hrange (γ.s - 1)

/-! ### 2. Simplicial Cone Partition (`prop:partition`, `eq:key`) -/

/-- Integer simplicial cone `C({e_0, ..., e_sˇ, ..., e_n}, ℤ_{≥ 0})` omitting `e_s`. -/
def simplicialCone (γ : GammaVec) (s : Fin (γ.dim + 1)) : AddSubmonoid (Fin γ.dim → ℤ) :=
  AddSubmonoid.closure (Set.range fun j : Fin γ.dim ↦ vertexVec γ (s.succAbove j))

/-- Definitional unfolding of `simplicialCone`. -/
theorem simplicialCone_def (γ : GammaVec) (s : Fin (γ.dim + 1)) :
    simplicialCone γ s =
      AddSubmonoid.closure (Set.range fun j : Fin γ.dim ↦ vertexVec γ (s.succAbove j)) := by rfl

/-- Characterization of `simplicialCone γ s` as `ℕ`-linear combinations of `{e_j | j ≠ s}`. -/
theorem mem_simplicialCone_iff (γ : GammaVec) (s : Fin (γ.dim + 1)) (u : Fin γ.dim → ℤ) :
    u ∈ simplicialCone γ s ↔
      ∃ a : Fin γ.dim → ℕ, u = ∑ j : Fin γ.dim, a j • vertexVec γ (s.succAbove j) := by
  let S : AddSubmonoid (Fin γ.dim → ℤ) :=
    { carrier := { u | ∃ a : Fin γ.dim → ℕ, u = ∑ j : Fin γ.dim, a j • vertexVec γ (s.succAbove j) }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨fun j ↦ a j + b j, by simp [add_smul, Finset.sum_add_distrib]⟩ }
  constructor
  · intro hu
    have hle : simplicialCone γ s ≤ S := by
      rw [simplicialCone_def]; refine AddSubmonoid.closure_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by rw [Finset.sum_eq_single j] <;> simp +contextual⟩
    exact hle hu
  · rintro ⟨a, rfl⟩; rw [simplicialCone_def]
    exact sum_mem fun j _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) _

/-- Uniqueness of the `ℕ`-coordinates of a vector in `simplicialCone γ s`. -/
theorem simplicialCone_repr_unique (γ : GammaVec) (s : Fin (γ.dim + 1))
    {a b : Fin γ.dim → ℕ}
    (h : (∑ j : Fin γ.dim, a j • vertexVec γ (s.succAbove j)) =
      ∑ j : Fin γ.dim, b j • vertexVec γ (s.succAbove j)) : a = b := by
  have hR : (∑ j : Fin γ.dim, (a j : ℝ) • vertexVecR γ (s.succAbove j)) =
      ∑ j : Fin γ.dim, (b j : ℝ) • vertexVecR γ (s.succAbove j) := by
    ext k; simpa [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul] using
      congrArg (fun v : Fin γ.dim → ℤ ↦ (v k : ℝ)) h
  have hsub : (∑ j : Fin γ.dim, ((a j : ℝ) - (b j : ℝ)) • vertexVecR γ (s.succAbove j)) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hR, sub_self]
  have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_vertexVecR_succAbove γ s)
    (fun j ↦ (a j : ℝ) - (b j : ℝ)) hsub
  ext j; exact_mod_cast sub_eq_zero.mp (hlin j)

/-- `simplicialCone γ s` is contained in `conePoints γ`. -/
theorem simplicialCone_le_conePoints (γ : GammaVec) (s : Fin (γ.dim + 1)) :
    simplicialCone γ s ≤ conePoints γ := by
  rw [simplicialCone_def]; refine AddSubmonoid.closure_le.mpr ?_
  rintro _ ⟨j, rfl⟩; exact vertexVec_mem_conePoints γ _

/-- Omitting `e_n` recovers `subconeH γ`. -/
@[simp] theorem simplicialCone_last_eq_subconeH (γ : GammaVec) :
    simplicialCone γ (Fin.last γ.dim) = subconeH γ := by
  rw [simplicialCone_def, subconeH_def]; congr 1; ext v; simp

/-- Translated simplicial cone piece `w_k + C({e_0, ..., e_{s(k)}ˇ, ..., e_n}, ℤ_{≥ 0})`. -/
def partitionPiece (γ : GammaVec) (k : Fin γ.natLength) : Set (Fin γ.dim → ℤ) :=
  { v | ∃ u ∈ simplicialCone γ (omittedIndex γ k), v = primApex γ k + u }

/-- Definitional unfolding of `partitionPiece`. -/
theorem partitionPiece_def (γ : GammaVec) (k : Fin γ.natLength) :
    partitionPiece γ k =
      { v | ∃ u ∈ simplicialCone γ (omittedIndex γ k), v = primApex γ k + u } := by rfl

/-- Membership characterization for `partitionPiece`. -/
@[simp] theorem mem_partitionPiece_iff (γ : GammaVec) (k : Fin γ.natLength) (v : Fin γ.dim → ℤ) :
    v ∈ partitionPiece γ k ↔
      ∃ u ∈ simplicialCone γ (omittedIndex γ k), v = primApex γ k + u := Iff.rfl

/-- The `k = 0` piece of the partition is `subconeH γ`. -/
@[simp] theorem partitionPiece_zero_eq_subconeH (γ : GammaVec) :
    partitionPiece γ ⟨0, γ.natLength_pos⟩ = (subconeH γ : Set (Fin γ.dim → ℤ)) := by
  ext v; simp [mem_partitionPiece_iff]

/-- Every piece `partitionPiece γ k` is contained in `conePoints γ`. -/
theorem partitionPiece_subset_conePoints (γ : GammaVec) (k : Fin γ.natLength) :
    partitionPiece γ k ⊆ (conePoints γ : Set (Fin γ.dim → ℤ)) := by
  rintro v ⟨u, hu, rfl⟩
  exact (conePoints γ).add_mem (primApex_mem_conePoints γ k) (simplicialCone_le_conePoints γ _ hu)

private theorem mem_simplicialCone_of_pos_lt_dim_iff (γ : GammaVec) {s : Fin (γ.dim + 1)}
    (hs0 : 1 ≤ s.1) (hs : s.1 < γ.dim) (u : Fin γ.dim → ℤ) :
    u ∈ simplicialCone γ s ↔
      ∃ d ∈ subconeH γ, ∃ c : ℕ, d ⟨s.1, hs⟩ = 0 ∧ u = d + c • vertexVec γ (Fin.last γ.dim) := by
  let lastIdx : Fin γ.dim := ⟨γ.dim - 1, Nat.sub_lt γ.dim_pos Nat.one_pos⟩
  have hsucc_last : s.succAbove lastIdx = Fin.last γ.dim := by
    rw [Fin.succAbove_of_le_castSucc]
    · ext; simp [lastIdx]; have := γ.dim_pos; omega
    · simp only [Fin.le_def, Fin.val_castSucc, lastIdx]; omega
  constructor
  · intro hu; rw [mem_simplicialCone_iff] at hu; obtain ⟨a, rfl⟩ := hu
    let d : Fin γ.dim → ℤ := ∑ j ∈ Finset.univ.erase lastIdx, a j • vertexVec γ (s.succAbove j)
    refine ⟨d, ?_, a lastIdx, ?_, ?_⟩
    · refine sum_mem fun j hj ↦ nsmul_mem ?_ _
      have hne_last : s.succAbove j ≠ Fin.last γ.dim := by
        rw [← hsucc_last]; exact s.succAbove_right_injective.ne (Finset.mem_erase.mp hj).1
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne_last
      rw [← hi, subconeH_def]; exact AddSubmonoid.subset_closure (Set.mem_range_self i)
    · dsimp only [d]; rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Pi.smul_apply, nsmul_eq_mul]
      have hne_last : s.succAbove j ≠ Fin.last γ.dim := by
        rw [← hsucc_last]; exact s.succAbove_right_injective.ne (Finset.mem_erase.mp hj).1
      have hlt_dim : (s.succAbove j).1 < γ.dim := by
        have := (s.succAbove j).isLt
        have : (s.succAbove j).1 ≠ γ.dim := fun h ↦ hne_last (Fin.ext h)
        omega
      have hne_s : (s.succAbove j).1 ≠ s.1 := fun h ↦ Fin.succAbove_ne s j (Fin.ext h)
      have hzero : vertexVec γ (s.succAbove j) ⟨s.1, hs⟩ = 0 := by
        rw [vertexVec_def]; by_cases h0 : (s.succAbove j).1 = 0
        · simp [h0, show s.1 ≠ 0 by omega]
        · simp [h0, hlt_dim, show s.1 ≠ 0 by omega, hne_s.symm]
      rw [hzero, mul_zero]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx), hsucc_last, add_comm]
  · rintro ⟨d, hd, c, hd0, rfl⟩
    have hc_mem : c • vertexVec γ (Fin.last γ.dim) ∈ simplicialCone γ s := by
      rw [← hsucc_last, simplicialCone_def]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self lastIdx)) c
    rw [← simplicialCone_last_eq_subconeH, mem_simplicialCone_iff] at hd; obtain ⟨a, rfl⟩ := hd
    have ha_zero : a ⟨s.1, hs⟩ = 0 := by
      rw [Finset.sum_apply] at hd0
      have hsingle :
          (∑ j : Fin γ.dim, (a j • vertexVec γ ((Fin.last γ.dim).succAbove j)) ⟨s.1, hs⟩) =
          (a ⟨s.1, hs⟩ : ℤ) := by
        rw [Finset.sum_eq_single ⟨s.1, hs⟩]
        · rw [Pi.smul_apply, nsmul_eq_mul, Fin.succAbove_last,
            show (⟨s.1, hs⟩ : Fin γ.dim).castSucc = s from Fin.ext rfl,
            vertexVec_mid_apply γ hs0 hs]; simp
        · intro j _ hjne; rw [Pi.smul_apply, nsmul_eq_mul, Fin.succAbove_last]
          have hzero : vertexVec γ j.castSucc ⟨s.1, hs⟩ = 0 := by
            rw [vertexVec_def]; by_cases hj0 : j.1 = 0
            · simp [hj0, show s.1 ≠ 0 by omega]
            · simp [hj0, j.isLt, show s.1 ≠ 0 by omega,
                show s.1 ≠ j.1 from fun h ↦ hjne (Fin.ext h.symm)]
          rw [hzero, mul_zero]
        · simp
      rw [hsingle] at hd0; exact_mod_cast hd0
    have hd_mem : (∑ j : Fin γ.dim, a j • vertexVec γ ((Fin.last γ.dim).succAbove j)) ∈
        simplicialCone γ s := by
      refine sum_mem fun j _ ↦ ?_
      by_cases hjs : j = ⟨s.1, hs⟩
      · rw [hjs, ha_zero, zero_smul]; exact (simplicialCone γ s).zero_mem
      · rw [Fin.succAbove_last]
        have hne : j.castSucc ≠ s := fun h ↦ hjs (Fin.ext (by simpa using congrArg Fin.val h))
        obtain ⟨i, hi⟩ := (Fin.range_succAbove s).ge (show j.castSucc ∈ ({s} : Set _)ᶜ from hne)
        rw [← hi, simplicialCone_def]
        exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
    exact (simplicialCone γ s).add_mem hd_mem hc_mem

private theorem getElem_notMem_take_betaHitList (γ : GammaVec) (b : ℚ) {l : ℕ}
    (hl : l < (betaHitList γ b).length) :
    (betaHitList γ b)[l]'hl ∉ (betaHitList γ b).take l := fun hmem ↦ by
  rcases List.mem_iff_getElem.mp hmem with ⟨a, ha, haeq⟩; rw [List.getElem_take] at haeq
  have ha_lt : a < l := by rw [List.length_take] at ha; omega
  exact lt_irrefl _ (haeq ▸ List.pairwise_iff_getElem.mp (betaHitList_pairwise_lt γ b) a l
    (ha_lt.trans hl) hl ha_lt)

private theorem partitionPiece_pos_invariants (γ : GammaVec) {k : Fin γ.natLength} (hk0 : k.1 ≠ 0)
    {v : Fin γ.dim → ℤ} (hv : v ∈ partitionPiece γ k) :
    let hidx : k.1 - 1 < (primPairList γ).length := by rw [length_primPairList]; omega
    let pair := (primPairList γ)[k.1 - 1]'hidx
    let hl : pair.2 < (betaHitList γ pair.1).length :=
      ((mem_primPairList_iff γ pair).mp (List.getElem_mem hidx)).2
    let jStar := (betaHitList γ pair.1)[pair.2]'hl
    let M := maxNegRatio γ v
    0 < M ∧ pair.1 = M - (((⌈M⌉ - 1).toNat : ℕ) : ℚ) ∧
      (-(v (qCoord γ jStar) : ℚ)) / (γ.q ⟨jStar.1, by omega⟩ : ℚ) = M ∧
      ∀ j : Fin (γ.s - 1), j < jStar →
        (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) < M := by
  have hidx : k.1 - 1 < (primPairList γ).length := by rw [length_primPairList]; omega
  set pair := (primPairList γ)[k.1 - 1]'hidx
  have hpair_mem := (mem_primPairList_iff γ pair).mp (List.getElem_mem hidx)
  set b := pair.1; set l := pair.2
  have hb_ioc := mem_Ioc_of_mem_betaMultiset hpair_mem.1
  set jStar := (betaHitList γ b)[l]'hpair_mem.2
  rcases hv with ⟨u, hu, rfl⟩
  have hprim_eq : primApex γ k = ceilVec γ b + hitPrefixSum γ b l := by
    rw [primApex_def]; simp only [hk0, ↓reduceDIte]; rfl
  have homit_eq : omittedIndex γ k = qVert γ jStar := by
    rw [omittedIndex_def]; simp only [hk0, ↓reduceDIte]; exact (qVert_eq_mk γ jStar).symm
  rw [hprim_eq] at *; rw [homit_eq] at hu
  obtain ⟨d, hd, c, hd0, rfl⟩ :=
    (mem_simplicialCone_of_pos_lt_dim_iff γ (by simp; have := γ.hr; omega)
      (by rw [val_qVert, ← val_qCoord]; exact (qCoord γ jStar).isLt) u).mp hu
  have hcoord : ∀ j : Fin (γ.s - 1),
      (ceilVec γ b + hitPrefixSum γ b l + (d + c • vertexVec γ (Fin.last γ.dim))) (qCoord γ j) =
        -⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ + (if j ∈ (betaHitList γ b).take l then 1 else 0) +
          d (qCoord γ j) - (c : ℤ) * (γ.q ⟨j.1, by omega⟩ : ℤ) := fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply]; rw [nsmul_eq_mul]
    simp only [ceilVec_qCoord, hitPrefixSum_apply, val_qCoord,
      show γ.r + j.1 ≠ 0 by have := γ.hr; omega, ↓reduceIte,
      show γ.r ≤ γ.r + j.1 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [vertexVec_last_apply]
    simp only [val_qCoord, show γ.r + j.1 ≠ 0 by have := γ.hr; omega, ↓reduceDIte,
      show ¬ γ.r + j.1 < γ.r by omega, Nat.add_sub_cancel_left]; ring
  have hd_nn : ∀ j : Fin (γ.s - 1), 0 ≤ d (qCoord γ j) := fun j ↦
    (mem_subconeH_iff γ d).mp hd |>.1 (qCoord γ j) (by simp; have := γ.hr; omega)
  have hjs_not_take := getElem_notMem_take_betaHitList γ b hpair_mem.2
  have hrat_js :
      (-((ceilVec γ b + hitPrefixSum γ b l + (d + c • vertexVec γ (Fin.last γ.dim)))
        (qCoord γ jStar) : ℚ)) / (γ.q ⟨jStar.1, by omega⟩ : ℚ) = b + (c : ℚ) := by
    have hfl := (mem_betaHitSet_iff_eq_floor γ b jStar).mp
      ((mem_betaHitList γ b).mp (List.getElem_mem hpair_mem.2))
    have hd0' : d (qCoord γ jStar) = 0 := by
      convert hd0 using 2; exact Fin.ext (by simp)
    rw [hcoord jStar, ite_eq_right_iff.mpr (fun h ↦ (hjs_not_take h).elim), hd0',
      div_eq_iff (Nat.cast_pos (α := ℚ).mpr (γ.hq_pos _)).ne']
    push_cast; linarith
  have hrat_le : ∀ j : Fin (γ.s - 1),
      (-((ceilVec γ b + hitPrefixSum γ b l + (d + c • vertexVec γ (Fin.last γ.dim)))
        (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) ≤ b + (c : ℚ) := fun j ↦ by
    rw [hcoord j, div_le_iff₀ (Nat.cast_pos (α := ℚ).mpr (γ.hq_pos _))]; push_cast
    have h1 : (⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ : ℚ) ≤ b * (γ.q ⟨j.1, by omega⟩ : ℚ) :=
      Int.floor_le _
    have h2 : (0 : ℚ) ≤ (d (qCoord γ j) : ℚ) := by exact_mod_cast hd_nn j
    have h3 : (0 : ℚ) ≤ if j ∈ (betaHitList γ b).take l then (1 : ℚ) else 0 := by
      split_ifs <;> norm_num
    linarith
  have hrat_lt : ∀ j : Fin (γ.s - 1), j < jStar →
      (-((ceilVec γ b + hitPrefixSum γ b l + (d + c • vertexVec γ (Fin.last γ.dim)))
        (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) < b + (c : ℚ) := fun j hlt ↦ by
    rw [hcoord j, div_lt_iff₀ (Nat.cast_pos (α := ℚ).mpr (γ.hq_pos _))]; push_cast
    have h2 : (0 : ℚ) ≤ (d (qCoord γ j) : ℚ) := by exact_mod_cast hd_nn j
    by_cases hj : j ∈ betaHitSet γ b
    · rcases List.mem_iff_getElem.mp ((mem_betaHitList γ b).mpr hj) with ⟨a, ha, rfl⟩
      have ha_lt : a < l := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with h | hgt
        · subst h; exact lt_irrefl _ hlt
        · exact lt_asymm hlt
            (List.pairwise_iff_getElem.mp (betaHitList_pairwise_lt γ b) l a hpair_mem.2 ha hgt)
      have hmem_take : (betaHitList γ b)[a]'ha ∈ (betaHitList γ b).take l :=
        List.mem_iff_getElem.mpr ⟨a, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem_take).elim)]
      linarith [Int.floor_le (b * (γ.q ⟨((betaHitList γ b)[a]'ha).1, by omega⟩ : ℚ))]
    · have h1 : (⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ : ℚ) < b * (γ.q ⟨j.1, by omega⟩ : ℚ) :=
        lt_of_le_of_ne (Int.floor_le _)
          (Ne.symm fun h ↦ hj ((mem_betaHitSet_iff_eq_floor γ b j).mpr h))
      have h3 : (0 : ℚ) ≤ if j ∈ (betaHitList γ b).take l then (1 : ℚ) else 0 := by
        split_ifs <;> norm_num
      linarith
  have hM_eq : maxNegRatio γ (ceilVec γ b + hitPrefixSum γ b l +
      (d + c • vertexVec γ (Fin.last γ.dim))) = b + (c : ℚ) :=
    le_antisymm (maxNegRatio_le γ _ hrat_le) (hrat_js ▸ le_maxNegRatio γ _ jStar)
  have hceil : ⌈b + (c : ℚ)⌉ = (c : ℤ) + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hb_ioc.1], by push_cast; linarith [hb_ioc.2]⟩
  dsimp only
  refine ⟨hM_eq ▸ by linarith [hb_ioc.1, Nat.cast_nonneg (α := ℚ) c], ?_, hM_eq ▸ hrat_js,
    fun j hj ↦ hM_eq ▸ hrat_lt j hj⟩
  rw [hM_eq, hceil, add_sub_cancel_right, Int.toNat_natCast]; ring

/-- Every `v ∈ conePoints γ` belongs to a unique `partitionPiece γ k`. -/
theorem existsUnique_partitionPiece (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) : ∃! k : Fin γ.natLength, v ∈ partitionPiece γ k := by
  by_cases hprim : isPrimitive v
  · obtain ⟨_, _, hb_mem, hh_mem, hq_eq, hv_eq⟩ := primitive_decomp_via_maxNegRatio γ hv hprim
    set M := maxNegRatio γ v; set c : ℕ := (⌈M⌉ - 1).toNat; set b : ℚ := M - (c : ℚ)
    set h := v - ceilVec γ b - c • vertexVec γ (Fin.last γ.dim)
    have hM_eq : M = b + (c : ℚ) := by dsimp only [b]; ring
    let Satt : Finset (Fin (γ.s - 1)) := Finset.univ.filter fun j ↦
      (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) = M
    have hSatt_ne : Satt.Nonempty :=
      let ⟨j, hj⟩ := exists_eq_maxNegRatio γ v; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    set jStar := Satt.min' hSatt_ne
    have hjStar_eq : (-(v (qCoord γ jStar) : ℚ)) / (γ.q ⟨jStar.1, by omega⟩ : ℚ) = M :=
      (Finset.mem_filter.mp (Finset.min'_mem Satt hSatt_ne)).2
    have hMq_js : M * (γ.q ⟨jStar.1, by omega⟩ : ℚ) = -(v (qCoord γ jStar) : ℚ) := by
      rw [← hjStar_eq, div_mul_cancel₀ _ (Nat.cast_pos (α := ℚ).mpr (γ.hq_pos _)).ne']
    have hjStar_hit : jStar ∈ betaHitSet γ b := (mem_betaHitSet_iff γ b jStar).mpr
      ⟨-v (qCoord γ jStar) - (c : ℤ) * (γ.q ⟨jStar.1, by omega⟩ : ℤ), by
        dsimp only [b]; push_cast; linarith⟩
    rcases List.mem_iff_getElem.mp ((mem_betaHitList γ b).mpr hjStar_hit) with ⟨l, hl, hbl⟩
    rcases List.mem_iff_getElem.mp ((mem_primPairList_iff γ (b, l)).mpr ⟨hb_mem, hl⟩) with
      ⟨idx, hidx, hget_idx⟩
    let k : Fin γ.natLength := ⟨idx + 1, by rw [length_primPairList] at hidx; omega⟩
    have hk_in : v ∈ partitionPiece γ k := by
      let d := h - hitPrefixSum γ b l
      have hd_H : d ∈ subconeH γ := by
        rw [mem_subconeH_iff]; refine ⟨fun t ht0 ↦ ?_, ?_⟩
        · simp only [d, Pi.sub_apply]
          by_cases htr : t.1 < γ.r
          · rw [hitPrefixSum_apply]
            simp only [ht0, ↓reduceIte, not_le.mpr htr, ↓reduceDIte, sub_zero]
            exact (mem_subconeH_iff γ h).mp hh_mem |>.1 t ht0
          · let j : Fin (γ.s - 1) := ⟨t.1 - γ.r, by have := t.isLt; have := γ.dim_def; omega⟩
            have htj : qCoord γ j = t := Fin.ext (by simp [j]; omega)
            rw [← htj, hitPrefixSum_apply]
            simp only [val_qCoord, show γ.r + j.1 ≠ 0 by have := γ.hr; omega, ↓reduceIte,
              show γ.r ≤ γ.r + j.1 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
            by_cases hmem : j ∈ (betaHitList γ b).take l
            · rw [ite_eq_left_iff.mpr (fun hp ↦ (hp hmem).elim)]
              have hqj_val :
                  h (qCoord γ j) = v (qCoord γ j) + ⌊M * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := hq_eq j
              rcases List.mem_iff_getElem.mp hmem with ⟨a, ha, haeq⟩; rw [List.getElem_take] at haeq
              have ha_lt : a < l := by rw [List.length_take] at ha; omega
              have hj_lt : j < jStar := by
                rw [← haeq, ← hbl]
                exact List.pairwise_iff_getElem.mp (betaHitList_pairwise_lt γ b)
                  a l (ha_lt.trans hl) hl ha_lt
              have hrat_lt : (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) < M :=
                lt_of_le_of_ne (le_maxNegRatio γ v j) fun heq ↦
                  not_le_of_gt hj_lt
                    (Finset.min'_le Satt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
              have hmul_lt := (div_lt_iff₀ (Nat.cast_pos (α := ℚ).mpr (γ.hq_pos _))).mp hrat_lt
              obtain ⟨m, hm⟩ := (mem_betaHitSet_iff γ b j).mp
                ((mem_betaHitList γ b).mp (List.mem_of_mem_take hmem))
              have hMq_int : M * (γ.q ⟨j.1, by omega⟩ : ℚ) =
                  ((m + (c : ℤ) * (γ.q ⟨j.1, by omega⟩ : ℤ) : ℤ) : ℚ) := by
                rw [hM_eq, add_mul, hm]; push_cast; ring
              have hltZ : -v (qCoord γ j) < m + (c : ℤ) * (γ.q ⟨j.1, by omega⟩ : ℤ) := by
                exact_mod_cast (hMq_int ▸ hmul_lt)
              rw [hMq_int, Int.floor_intCast] at hqj_val; change 0 ≤ h (qCoord γ j) - 1; omega
            · rw [ite_eq_right_iff.mpr (fun hp ↦ (hmem hp).elim), sub_zero]
              exact (mem_subconeH_iff γ h).mp hh_mem |>.1 (qCoord γ j)
                (by simp; have := γ.hr; omega)
        · have hcf_d : 0 ≤ coneFunctional γ d := by
            dsimp only [d]
            rw [coneFunctional_sub, coneFunctional_hitPrefixSum, sub_zero, coneFunctional_def]
            have := (mem_subconeH_iff γ h).mp hh_mem |>.2; omega
          rw [coneFunctional_def] at hcf_d; omega
      have hd_zero : d (qCoord γ jStar) = 0 := by
        have hnot : jStar ∉ (betaHitList γ b).take l := hbl ▸ getElem_notMem_take_betaHitList γ b hl
        dsimp only [d]; rw [Pi.sub_apply, hq_eq jStar, hitPrefixSum_apply]
        simp only [val_qCoord, show γ.r + jStar.1 ≠ 0 by have := γ.hr; omega, ↓reduceIte,
          show γ.r ≤ γ.r + jStar.1 by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
          ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim), sub_zero]
        have hMqZ : M * (γ.q ⟨jStar.1, by omega⟩ : ℚ) = ((-v (qCoord γ jStar) : ℤ) : ℚ) := by
          push_cast; exact hMq_js
        rw [hMqZ, Int.floor_intCast]; omega
      have hk0' : k.1 ≠ 0 := by simp [k]
      have hp_eq : (primPairList γ)[k.1 - 1]'(by rw [length_primPairList]; omega) = (b, l) := by
        simpa [k] using hget_idx
      have homit : omittedIndex γ k = qVert γ jStar := by
        rw [omittedIndex_def]; simp only [hk0', ↓reduceDIte, hp_eq, hbl]
        exact (qVert_eq_mk γ jStar).symm
      refine ⟨d + c • vertexVec γ (Fin.last γ.dim), ?_, ?_⟩
      · rw [homit,
          mem_simplicialCone_of_pos_lt_dim_iff γ (by simp; have := γ.hr; omega)
            (by rw [val_qVert, ← val_qCoord]; exact (qCoord γ jStar).isLt)]
        exact ⟨d, hd_H, c, by convert hd_zero using 2; exact Fin.ext (by simp), rfl⟩
      · have hpa : primApex γ k = ceilVec γ b + hitPrefixSum γ b l := by
          rw [primApex_def]; simp only [hk0', ↓reduceDIte, hp_eq]
        rw [hpa]; ext t
        have hvt := congrArg (fun f : Fin γ.dim → ℤ ↦ f t) hv_eq
        simp only [d, Pi.add_apply, Pi.sub_apply] at hvt ⊢; omega
    refine ⟨k, hk_in, fun k' hk' ↦ ?_⟩
    have hk'0 : k'.1 ≠ 0 := fun h0 ↦ by
      have : k' = ⟨0, γ.natLength_pos⟩ := Fin.ext h0
      rw [this, partitionPiece_zero_eq_subconeH] at hk'
      exact (isPrimitive_iff_notMem_subconeH γ hv).mp hprim hk'
    have hinv := partitionPiece_pos_invariants γ hk'0 hk'
    set pair' := (primPairList γ)[k'.1 - 1]'(by rw [length_primPairList]; omega)
    have hb' : pair'.1 = b := hinv.2.1
    have hpair'_mem := (mem_primPairList_iff γ pair').mp (List.getElem_mem _)
    set jStar' := (betaHitList γ pair'.1)[pair'.2]'hpair'_mem.2
    have hjs'_eq : jStar' = jStar := by
      have hle1 : jStar ≤ jStar' :=
        Finset.min'_le Satt jStar' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv.2.2.1⟩)
      by_contra hne
      exact (hinv.2.2.2 jStar (lt_of_le_of_ne hle1 (Ne.symm hne))).ne hjStar_eq
    have hl' : pair'.2 = l := by
      have hbl' : (betaHitList γ b)[pair'.2]'(by rw [← hb']; exact hpair'_mem.2) =
          (betaHitList γ b)[l]'hl := by rw [hbl, ← hjs'_eq]; simp [jStar', hb']
      exact (List.Nodup.getElem_inj_iff (betaHitList_nodup γ b)).mp hbl'
    have hpair_eq : (primPairList γ)[k'.1 - 1]'(by rw [length_primPairList]; omega) =
        (primPairList γ)[idx]'hidx := by rw [hget_idx]; exact Prod.ext hb' hl'
    have hidx_eq := (List.Nodup.getElem_inj_iff (primPairList_nodup γ)).mp hpair_eq
    exact Fin.ext (by dsimp [k]; omega)
  · have hvH : v ∈ subconeH γ :=
      by_contra fun hnot ↦ hprim ((isPrimitive_iff_notMem_subconeH γ hv).mpr hnot)
    refine ⟨⟨0, γ.natLength_pos⟩, by simpa using hvH, fun k' hk' ↦ ?_⟩
    by_contra hne
    have hpos := (partitionPiece_pos_invariants γ (fun h ↦ hne (Fin.ext h)) hk').1
    exact hprim ((maxNegRatio_pos_iff_isPrimitive γ hv).mp hpos)

/-- Covering of `conePoints γ` by the simplicial-cone pieces `partitionPiece γ k`
(`prop:partition`, repaired to `0 ≤ k ≤ L - 1`). -/
theorem conePoints_eq_iUnion_partitionPiece (γ : GammaVec) :
    (conePoints γ : Set (Fin γ.dim → ℤ)) = ⋃ k : Fin γ.natLength, partitionPiece γ k := by
  ext v; simp only [SetLike.mem_coe, Set.mem_iUnion]
  exact ⟨fun hv ↦ let ⟨k, hk, _⟩ := existsUnique_partitionPiece γ hv; ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ partitionPiece_subset_conePoints γ k hk⟩

/-- Pairwise disjointness of the simplicial-cone pieces `partitionPiece γ k` (`prop:partition`). -/
theorem pairwise_disjoint_partitionPiece (γ : GammaVec) :
    Pairwise fun k₁ k₂ : Fin γ.natLength ↦
      Disjoint (partitionPiece γ k₁) (partitionPiece γ k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro v hv₁ hv₂
  obtain ⟨k, _, huniq⟩ := existsUnique_partitionPiece γ (partitionPiece_subset_conePoints γ k₁ hv₁)
  exact hne ((huniq k₁ hv₁).trans (huniq k₂ hv₂).symm)

/-! ### 3. Chu–Vandermonde (`eq:eval`), `prop:H-wt`, and Proof 1 of `thm:main` -/

private def backDiff (a : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then a 0 else a k - a (k - 1)

private theorem backDiff_iterate (n : ℕ) (a : ℕ → ℤ) (k : ℕ) :
    backDiff^[n] a k =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ i * (n.choose i : ℤ) * (if i ≤ k then a (k - i) else 0) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']; dsimp only [backDiff]
    cases k with
    | zero =>
      simp only [↓reduceIte, ih 0]; rw [Finset.sum_eq_single 0] <;> simp +contextual
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih (k + 1), ih k]
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ n]
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.zero_le, ↓reduceIte,
        Nat.sub_zero]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (i + 1) * ((n + 1).choose (i + 1) : ℤ) *
            (if i + 1 ≤ k + 1 then a (k + 1 - (i + 1)) else 0) =
          (-1 : ℤ) ^ (i + 1) * (n.choose (i + 1) : ℤ) *
            (if i + 1 ≤ k + 1 then a (k + 1 - (i + 1)) else 0) -
          (-1 : ℤ) ^ i * (n.choose i : ℤ) * (if i ≤ k then a (k - i) else 0) := fun i _ ↦ by
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        by_cases hik : i ≤ k
        · simp [Nat.succ_le_succ hik, hik, Nat.succ_sub_succ]; ring
        · simp [show ¬ i + 1 ≤ k + 1 by omega, hik]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_range_succ
          (fun x ↦ (-1 : ℤ) ^ (x + 1) * (n.choose (x + 1) : ℤ) *
            (if x + 1 ≤ k + 1 then a (k + 1 - (x + 1)) else 0)) n]
      simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero, zero_mul,
        add_zero]; ring

/-- Chu–Vandermonde alternating-sum identity (`eq:eval`) for `1 ≤ n`. -/
theorem chu_vandermonde_alt_sum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * (n.choose i : ℤ) *
        (if i ≤ k then ((n - 1 + (k - i)).choose (n - 1) : ℤ) else 0)) =
      if k = 0 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ← backDiff_iterate (m + 1) (fun r ↦ ((m + r).choose m : ℤ)) k]
  have hstep : ∀ d : ℕ, backDiff (fun r ↦ (((d + 1) + r).choose (d + 1) : ℤ)) =
      fun r ↦ ((d + r).choose d : ℤ) := fun d ↦ by
    ext r; dsimp only [backDiff]; cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hZ : (((d + 1 + (r + 1)).choose (d + 1) : ℕ) : ℤ) =
          (((d + (r + 1)).choose d : ℕ) : ℤ) + (((d + 1 + r).choose (d + 1) : ℕ) : ℤ) := by
        rw [show d + 1 + (r + 1) = (d + 1 + r).succ by omega,
          show d + (r + 1) = d + 1 + r by omega]
        exact_mod_cast Nat.choose_succ_succ (d + 1 + r) d
      omega
  have hiter : ∀ d : ℕ, backDiff^[d] (fun r ↦ ((d + r).choose d : ℤ)) = fun _ ↦ 1 := fun d ↦ by
    induction d with
    | zero => ext r; simp
    | succ d ih => rw [Function.iterate_succ_apply, hstep d, ih]
  rw [Function.iterate_succ_apply', hiter m]; dsimp only [backDiff]; cases k <;> simp

private theorem card_fin_sum_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Nat.card { a : Fin n → ℕ // ∑ j : Fin n, a j = d } = (n - 1 + d).choose (n - 1) := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (α := Fin n) (n := d)),
    Sym.natCard_sym_eq_choose, Nat.card_fin, show n + d - 1 = n - 1 + d by omega,
    ← Nat.choose_symm (by omega : d ≤ n - 1 + d), Nat.add_sub_cancel]

/-- Number of elements of weight `d` in `simplicialCone γ s` equals `C(n - 1 + d, n - 1)`. -/
theorem card_simplicialCone_weight (γ : GammaVec) (s : Fin (γ.dim + 1)) (d : ℕ) :
    Nat.card { u : Fin γ.dim → ℤ // u ∈ simplicialCone γ s ∧ weight u = (d : ℤ) } =
      (γ.dim - 1 + d).choose (γ.dim - 1) := by
  let e : { a : Fin γ.dim → ℕ // ∑ j : Fin γ.dim, a j = d } ≃
      { u : Fin γ.dim → ℤ // u ∈ simplicialCone γ s ∧ weight u = (d : ℤ) } :=
    { toFun := fun ⟨a, ha⟩ ↦
        ⟨∑ j : Fin γ.dim, a j • vertexVec γ (s.succAbove j),
          (mem_simplicialCone_iff γ s _).mpr ⟨a, rfl⟩, by
            rw [weight_of_pos γ.dim_pos, Finset.sum_apply]
            simp only [Pi.smul_apply, nsmul_eq_mul, vertexVec_coord_zero, mul_one,
              ← Nat.cast_sum, ha]⟩
      invFun := fun ⟨u, hu, hw⟩ ↦
        ⟨Classical.choose ((mem_simplicialCone_iff γ s u).mp hu), by
          let a := Classical.choose ((mem_simplicialCone_iff γ s u).mp hu)
          have ha : u = ∑ j : Fin γ.dim, a j • vertexVec γ (s.succAbove j) :=
            Classical.choose_spec ((mem_simplicialCone_iff γ s u).mp hu)
          have h0 : weight (∑ j : Fin γ.dim, a j • vertexVec γ (s.succAbove j)) =
              ((∑ j : Fin γ.dim, a j : ℕ) : ℤ) := by
            rw [weight_of_pos γ.dim_pos, Finset.sum_apply]; simp [Pi.smul_apply]
          rw [← ha, hw] at h0; exact_mod_cast h0.symm⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (simplicialCone_repr_unique γ s
        (Classical.choose_spec ((mem_simplicialCone_iff γ s _).mp
          ((mem_simplicialCone_iff γ s _).mpr ⟨a, rfl⟩))).symm)
      right_inv := fun ⟨u, hu, _⟩ ↦ Subtype.ext
        (Classical.choose_spec ((mem_simplicialCone_iff γ s u).mp hu)).symm }
  rw [← Nat.card_congr e, card_fin_sum_eq γ.dim_pos d]

private theorem card_translate_simplicialCone_weight (γ : GammaVec) {w : Fin γ.dim → ℤ}
    (hw : 0 ≤ weight w) (s : Fin (γ.dim + 1)) (m : ℕ) :
    Nat.card { v : Fin γ.dim → ℤ //
        (∃ u ∈ simplicialCone γ s, v = w + u) ∧ weight v = (m : ℤ) } =
      if (weight w).toNat ≤ m then
        (γ.dim - 1 + (m - (weight w).toNat)).choose (γ.dim - 1) else 0 := by
  set w₀ : ℕ := (weight w).toNat
  have hw₀Z : (w₀ : ℤ) = weight w := Int.toNat_of_nonneg hw
  by_cases hle : w₀ ≤ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), ← card_simplicialCone_weight γ s (m - w₀)]
    exact Nat.card_congr
      { toFun := fun ⟨v, hv, hwm⟩ ↦
          ⟨v - w, by rcases hv with ⟨u, hu, rfl⟩; simpa using hu, by
            rcases hv with ⟨u, _, rfl⟩; simp only [add_sub_cancel_left]
            rw [weight_add, ← hw₀Z] at hwm; omega⟩
        invFun := fun ⟨u, hu, hwu⟩ ↦
          ⟨w + u, ⟨u, hu, rfl⟩, by rw [weight_add, ← hw₀Z, hwu]; omega⟩
        left_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (add_sub_cancel _ _)
        right_inv := fun ⟨u, _, _⟩ ↦ Subtype.ext (add_sub_cancel_left _ _) }
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)]
    have : IsEmpty { v : Fin γ.dim → ℤ //
        (∃ u ∈ simplicialCone γ s, v = w + u) ∧ weight v = (m : ℤ) } :=
      ⟨fun ⟨v, hv, hwm⟩ ↦ by
        rcases hv with ⟨u, hu, rfl⟩
        have := weight_nonneg_of_mem_conePoints γ (simplicialCone_le_conePoints γ _ hu)
        rw [weight_add, ← hw₀Z] at hwm; omega⟩
    simp

/-- Number of elements of weight `m` in `partitionPiece γ k`. -/
theorem card_partitionPiece_weight (γ : GammaVec) (k : Fin γ.natLength) (m : ℕ) :
    Nat.card { v : Fin γ.dim → ℤ // v ∈ partitionPiece γ k ∧ weight v = (m : ℤ) } =
      if (weight (primApex γ k)).toNat ≤ m then
        (γ.dim - 1 + (m - (weight (primApex γ k)).toNat)).choose (γ.dim - 1) else 0 :=
  card_translate_simplicialCone_weight γ
    (weight_nonneg_of_mem_conePoints γ (primApex_mem_conePoints γ k)) (omittedIndex γ k) m

/-- General Hodge multiplicity formula for any finite simplicial-cone partition of
`conePoints γ`. -/
theorem hodgeMult_eq_card_of_simplicial_partition (γ : GammaVec) {ι : Type*} [Fintype ι]
    (w : ι → Fin γ.dim → ℤ) (s : ι → Fin (γ.dim + 1)) (hw_mem : ∀ i, w i ∈ conePoints γ)
    (hpart : ∀ v ∈ conePoints γ, ∃! i : ι, ∃ u ∈ simplicialCone γ (s i), v = w i + u) (m : ℕ) :
    hodgeMult γ m = ((Finset.univ.filter fun i : ι ↦ weight (w i) = (m : ℤ)).card : ℤ) := by
  have hcount : ∀ d : ℕ, coneWeightCount γ d =
      ∑ i : ι, if (weight (w i)).toNat ≤ d then
        (γ.dim - 1 + (d - (weight (w i)).toNat)).choose (γ.dim - 1) else 0 := fun d ↦ by
    rw [coneWeightCount_def]
    let e : { v : Fin γ.dim → ℤ // v ∈ conePoints γ ∧ weight v = (d : ℤ) } ≃
        Σ i : ι, { v : Fin γ.dim → ℤ //
          (∃ u ∈ simplicialCone γ (s i), v = w i + u) ∧ weight v = (d : ℤ) } :=
      { toFun := fun ⟨v, hv, hwd⟩ ↦
          ⟨Classical.choose (hpart v hv), ⟨v, (Classical.choose_spec (hpart v hv)).1, hwd⟩⟩
        invFun := fun ⟨i, ⟨v, hv, hwd⟩⟩ ↦
          ⟨v, by rcases hv with ⟨u, hu, rfl⟩
                 exact (conePoints γ).add_mem (hw_mem i) (simplicialCone_le_conePoints γ _ hu),
            hwd⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨i, ⟨v, hv, hwd⟩⟩ ↦ by
          have hvG : v ∈ conePoints γ := by
            rcases hv with ⟨u, hu, rfl⟩
            exact (conePoints γ).add_mem (hw_mem i) (simplicialCone_le_conePoints γ _ hu)
          have hi : Classical.choose (hpart v hvG) = i :=
            ((Classical.choose_spec (hpart v hvG)).2 i hv).symm
          exact Sigma.ext hi (by subst hi; rfl) }
    have hfin : ∀ i : ι, Finite { v : Fin γ.dim → ℤ //
        (∃ u ∈ simplicialCone γ (s i), v = w i + u) ∧ weight v = (d : ℤ) } := fun i ↦ by
      have : Finite { v : Fin γ.dim → ℤ // v ∈ conePoints γ ∧ weight v = (d : ℤ) } :=
        (finite_conePoints_weight γ d).to_subtype
      exact Finite.of_injective
        (β := { v : Fin γ.dim → ℤ // v ∈ conePoints γ ∧ weight v = (d : ℤ) })
        (fun x ↦ ⟨x.1, by rcases x.2.1 with ⟨u, hu, hx⟩; rw [hx]
                          exact (conePoints γ).add_mem (hw_mem i)
                            (simplicialCone_le_conePoints γ _ hu), x.2.2⟩)
        (fun _ _ h ↦ Subtype.ext (by injection h))
    rw [Nat.card_congr e, Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦
      card_translate_simplicialCone_weight γ (weight_nonneg_of_mem_conePoints γ (hw_mem i)) (s i) d
  rw [hodgeMult_def]; simp_rw [hcount, Nat.cast_sum]
  have hrewrite :
      (∑ j ∈ Finset.range (γ.dim + 1), (-1 : ℤ) ^ j * (γ.dim.choose j : ℤ) *
        if j ≤ m then ∑ i : ι, ((if (weight (w i)).toNat ≤ m - j then
          (γ.dim - 1 + (m - j - (weight (w i)).toNat)).choose (γ.dim - 1) else 0 : ℕ) : ℤ)
        else 0) =
      ∑ i : ι, ∑ j ∈ Finset.range (γ.dim + 1), (-1 : ℤ) ^ j * (γ.dim.choose j : ℤ) *
        if j ≤ m ∧ (weight (w i)).toNat ≤ m - j then
          ((γ.dim - 1 + (m - j - (weight (w i)).toNat)).choose (γ.dim - 1) : ℤ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjm : j ≤ m
    · simp only [hjm, ↓reduceIte, true_and, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    · simp [hjm]
  rw [hrewrite, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi0 := weight_nonneg_of_mem_conePoints γ (hw_mem i)
  set wi : ℕ := (weight (w i)).toNat
  have hwiZ : (wi : ℤ) = weight (w i) := Int.toNat_of_nonneg hwi0
  by_cases hle : wi ≤ m
  · have hinner :
        (∑ j ∈ Finset.range (γ.dim + 1), (-1 : ℤ) ^ j * (γ.dim.choose j : ℤ) *
          if j ≤ m ∧ wi ≤ m - j then
            ((γ.dim - 1 + (m - j - wi)).choose (γ.dim - 1) : ℤ) else 0) =
        ∑ j ∈ Finset.range (γ.dim + 1), (-1 : ℤ) ^ j * (γ.dim.choose j : ℤ) *
          if j ≤ m - wi then ((γ.dim - 1 + (m - wi - j)).choose (γ.dim - 1) : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j ≤ m - wi
        · simp [show j ≤ m ∧ wi ≤ m - j by omega, hj, show m - j - wi = m - wi - j by omega]
        · simp [show ¬ (j ≤ m ∧ wi ≤ m - j) by omega, hj]
    rw [hinner, chu_vandermonde_alt_sum γ.dim_pos (m - wi)]
    by_cases heq : wi = m
    · simp [heq, ← hwiZ]
    · simp [show m - wi ≠ 0 by omega, show weight (w i) ≠ (m : ℤ) by omega]
  · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ (j ≤ m ∧ wi ≤ m - j) by omega],
      ite_eq_right_iff.mpr (fun _ ↦ by omega), Nat.cast_zero]

/-- Hodge multiplicity identity (`prop:H-wt`): `H_Δ(m)` counts primitive apexes `w_k`
(`0 ≤ k ≤ L - 1`) of weight `m`. -/
theorem hodgeMult_eq_card_primApex (γ : GammaVec) (m : ℕ) :
    hodgeMult γ m =
      ((Finset.univ.filter fun k : Fin γ.natLength ↦
        weight (primApex γ k) = (m : ℤ)).card : ℤ) :=
  hodgeMult_eq_card_of_simplicial_partition γ (primApex γ) (omittedIndex γ)
    (primApex_mem_conePoints γ) (fun _ hv ↦ existsUnique_partitionPiece γ hv) m

/-- Proof 1 of `thm:main`: `H_Δ(m) = zigZagHodgeCount γ.p γ.q m` for every `m : ℕ`. -/
theorem hodgeMult_eq_zigZagHodgeCount_proof1 (γ : GammaVec) (m : ℕ) :
    hodgeMult γ m = (zigZagHodgeCount γ.p γ.q (m : ℤ) : ℤ) := by
  rw [hodgeMult_eq_card_primApex, zigZagHodgeCount_def, ← primApex_weights_eq_zigZagHodgeMultiset]
  congr 1; rw [Finset.card, Finset.filter_val, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- `H_Δ(m) = 0` for all `γ.dim ≤ m`. -/
theorem hodgeMult_eq_zero_of_dim_le (γ : GammaVec) {m : ℕ} (hm : γ.dim ≤ m) :
    hodgeMult γ m = 0 := by
  rw [hodgeMult_eq_zigZagHodgeCount_proof1, zigZagHodgeCount_def]
  have hnot : (m : ℤ) ∉ zigZagHodgeMultiset γ.p γ.q := fun hmem ↦ by
    have := mem_zigZagHodgeMultiset_le γ.hr γ.hp_pos γ.hq_pos γ.h_sum hmem
    have := γ.dim_def; omega
  simp [Multiset.count_eq_zero.mpr hnot]

/-- `H_Δ(m) = 0` for all `γ.dim < m` (Section 4.1, `Hodge-arxiv.tex:504`). -/
theorem hodgeMult_eq_zero_of_dim_lt (γ : GammaVec) {m : ℕ} (hm : γ.dim < m) :
    hodgeMult γ m = 0 := hodgeMult_eq_zero_of_dim_le γ hm.le

end Papers.arxiv_2404_02834
