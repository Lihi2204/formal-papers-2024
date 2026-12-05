module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic
public import Papers.arxiv_2402_08751.Muroga
public import Papers.arxiv_2402_08751.Polytope
public import Papers.arxiv_2402_08751.SymELT

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): NN Representations of `SYM ∘ LT`, `IP2`, and `PARITY ∘ COMP`

This module formalizes Theorem 3, Corollary 3.1, and the Table 1 constructions of
`arXiv:2402.08751`:

* `theorem_sym_lt` (Theorem 3 / `th:sym_lt`): `SYM ∘ LT` under regularity conditions and
  non-constant top gate (`2 ≤ intervalCount g`) with `≤ ∑_{t ∈ 𝒯} C(m, m - t)` anchors and
  resolution `O(log m + RES(diag(W Wᵀ)))`, together with `theorem_sym_lt_const_counterexample`
  showing why `2 ≤ intervalCount g` is necessary.
* `corollary_and_lt`, `corollary_or_lt`, `corollary_parity_lt` (Corollary 3.1 / `cor:sym_lt`):
  `AND_m ∘ LT_n` (`m + 1`), `OR_m ∘ LT_n` (`m + 1`), and `PARITY_m ∘ LT_n` (`2^m`), each with
  resolution `O(n log n)`.
* `theorem_ip2` (Table 1 & §3): `IP2_{2n}` with exact size `2^n` and constant resolution `≤ 3`.
* `theorem_parity_comp` (Table 1): `PARITY_m ∘ COMP_{2n}` with `2^m` anchors and resolution `O(n)`.
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

private lemma card_sigma_powerset {m : ℕ} (T : Finset ℕ) :
    Fintype.card (Σ t : {t // t ∈ T}, {I : Finset (Fin m) // I.card = m - t.1}) =
      ∑ t ∈ T, m.choose (m - t) := by
  classical
  rw [Fintype.card_sigma, ← Finset.sum_attach T (fun t => m.choose (m - t)),
    Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hbij : Fintype.card {I : Finset (Fin m) // I.card = m - t.1} =
      ((Finset.univ : Finset (Fin m)).powersetCard (m - t.1)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Theorem 3 (`th:sym_lt`) and Rational-Weight Generalization -/

/-- General rational-weight engine for `SYM ∘ LT`: given `m` mutually orthogonal rational weight
vectors `v_0, …, v_{m-1} ∈ ℚⁿ` of common positive squared norm `Sq`, thresholds `β_i` with
uniform positive margin `δ` on `{0, 1}ⁿ`, and `x' ∈ ℚⁿ` satisfying `v_iᵀ x' = β_i`, any
non-constant symmetric top gate `g` (`2 ≤ intervalCount g`) has an NN representation with anchors
`a_I = x' - d ∑_{i ∈ I} v_i` (`d = δ / (2 * Sq)`) indexed by `t ∈ bothBoundaries g` and
`|I| = m - t`. -/
private theorem sym_lt_rat_engine {m n : ℕ} (g : BooleanFunction m) (hg : g.IsSymmetric)
    (hg_nc : 2 ≤ intervalCount g)
    (bot : Fin m → BooleanFunction n)
    (v : Fin m → Fin n → ℚ) (β : Fin m → ℚ) (x' : Fin n → ℚ)
    (Sq δ : ℚ) (hSq_pos : 0 < Sq) (hδ_pos : 0 < δ)
    (hnorm : ∀ i : Fin m, ∑ r : Fin n, (v i r) ^ 2 = Sq)
    (horth : ∀ i j : Fin m, i ≠ j → ∑ r : Fin n, v i r * v j r = 0)
    (hfeas : ∀ i : Fin m, ∑ r : Fin n, v i r * x' r = β i)
    (hmargin : ∀ i : Fin m, ∀ x : BitString n,
      (bot i x = true → δ ≤ (∑ r : Fin n, v i r * bitVal (x r)) - β i) ∧
      (bot i x = false → (∑ r : Fin n, v i r * bitVal (x r)) - β i ≤ -δ)) :
    let d : ℚ := δ / (2 * Sq)
    let anchor : (Σ t : {t // t ∈ bothBoundaries g},
        {I : Finset (Fin m) // I.card = m - t.1}) → Fin n → ℚ :=
      fun idx r => x' r - d * ∑ i ∈ idx.2.1, v i r
    ∃ r : RationalNNRep (fun x => g (fun i => bot i x)),
      r.size = ∑ t ∈ bothBoundaries g, m.choose (m - t) ∧
      (∀ a ∈ r.pos ∪ r.neg, ∃ idx, anchor idx = a) := by
  classical
  let d : ℚ := δ / (2 * Sq)
  have hd_pos : 0 < d := div_pos hδ_pos (by linarith)
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hSq_ne : Sq ≠ 0 := ne_of_gt hSq_pos
  let T := bothBoundaries g
  let ι := Σ t : {t // t ∈ T}, {I : Finset (Fin m) // I.card = m - t.1}
  let anchor : ι → Fin n → ℚ := fun idx r => x' r - d * ∑ i ∈ idx.2.1, v i r
  let label : ι → Bool := fun idx => symProfile g idx.1.1
  have hinj : Function.Injective anchor := by
    intro idx₁ idx₂ hEq
    have hproj : ∀ (idx : ι) (i : Fin m),
        ∑ r : Fin n, v i r * (x' r - anchor idx r) =
          if i ∈ idx.2.1 then d * Sq else 0 := by
      intro idx i
      have h1 : ∀ r : Fin n, v i r * (x' r - anchor idx r) =
          d * ∑ j ∈ idx.2.1, v i r * v j r := by
        intro r; simp only [anchor, sub_sub_cancel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl (fun r _ => h1 r), ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ j ∈ idx.2.1, (∑ r : Fin n, v i r * v j r) = if j = i then Sq else 0 := by
        intro j _
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, ← hnorm j]
          refine Finset.sum_congr rfl fun r _ => by ring
        · simp only [hji, ↓reduceIte]; exact horth i j (Ne.symm hji)
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      split_ifs <;> ring
    have hI_eq : idx₁.2.1 = idx₂.2.1 := by
      ext i
      have h1 := hproj idx₁ i
      rw [hEq, hproj idx₂ i] at h1
      by_cases hi1 : i ∈ idx₁.2.1 <;> by_cases hi2 : i ∈ idx₂.2.1 <;>
        simp [hi1, hi2, hd_ne, hSq_ne] at h1 ⊢
    have ht_eq : idx₁.1 = idx₂.1 := by
      apply Subtype.ext
      have h1 := idx₁.2.2; have h2 := idx₂.2.2
      have hm1 := mem_bothBoundaries_le g idx₁.1.2
      have hm2 := mem_bothBoundaries_le g idx₂.1.2
      rw [hI_eq] at h1
      omega
    rcases idx₁ with ⟨t₁, I₁⟩
    rcases idx₂ with ⟨t₂, I₂⟩
    dsimp only at ht_eq hI_eq
    subst ht_eq
    congr 1
    exact Subtype.ext hI_eq
  have hdisj : ∀ i j : ι, label i = true → label j = false → anchor i ≠ anchor j := by
    intro i j hi hj hEq
    have := hinj hEq; subst this; rw [hi] at hj; exact Bool.noConfusion hj
  have hdist : ∀ (x : BitString n) (idx : ι),
      sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) x' =
        -2 * d * ((∑ i ∈ idx.2.1, (β i - ∑ r : Fin n, v i r * bitVal (x r))) -
          (δ / 4) * (idx.2.1.card : ℚ)) := by
    intro x idx
    set u : Fin n → ℚ := fun r => ∑ i ∈ idx.2.1, v i r
    have hsq : sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) x' =
        2 * d * (∑ r : Fin n, u r * (bitVal (x r) - x' r)) + d ^ 2 * (∑ r : Fin n, (u r) ^ 2) := by
      simp only [sqDist_eq]
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ r : Fin n,
          (bitVal (R := ℚ) (x r) - anchor idx r) ^ 2 - (bitVal (R := ℚ) (x r) - x' r) ^ 2 =
            (2 * d) * (u r * (bitVal (x r) - x' r)) + d ^ 2 * (u r) ^ 2 := by
        intro r; simp only [anchor, u]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdot : (∑ r : Fin n, u r * (bitVal (R := ℚ) (x r) - x' r)) =
        -(∑ i ∈ idx.2.1, (β i - ∑ r : Fin n, v i r * bitVal (x r))) := by
      simp only [u, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_sub, Finset.sum_sub_distrib, hfeas i]
      ring
    have hunorm : (∑ r : Fin n, (u r) ^ 2) = (idx.2.1.card : ℚ) * Sq := by
      have hsq_u : ∀ r : Fin n, (u r) ^ 2 = ∑ i ∈ idx.2.1, ∑ j ∈ idx.2.1, v i r * v j r := by
        intro r; simp only [u, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [hsq_u]
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ idx.2.1, (∑ r : Fin n, ∑ j ∈ idx.2.1, v i r * v j r) = Sq := by
        intro i hi
        rw [Finset.sum_comm]
        have hterm : ∀ j ∈ idx.2.1, (∑ r : Fin n, v i r * v j r) = if j = i then Sq else 0 := by
          intro j _
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, ← hnorm j]
            refine Finset.sum_congr rfl fun r _ => by ring
          · simp only [hji, ↓reduceIte]; exact horth i j (Ne.symm hji)
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [hi, ↓reduceIte]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hsq, hdot, hunorm]
    have hdSq : d * Sq = δ / 2 := by simp only [d]; field_simp [hSq_ne]
    calc
      2 * d * -(∑ i ∈ idx.2.1, (β i - ∑ r : Fin n, v i r * bitVal (x r))) +
          d ^ 2 * ((idx.2.1.card : ℚ) * Sq)
        = -2 * d * (∑ i ∈ idx.2.1, (β i - ∑ r : Fin n, v i r * bitVal (x r))) +
            d * (d * Sq) * (idx.2.1.card : ℚ) := by ring
      _ = -2 * d * (∑ i ∈ idx.2.1, (β i - ∑ r : Fin n, v i r * bitVal (x r))) +
            d * (δ / 2) * (idx.2.1.card : ℚ) := by rw [hdSq]
      _ = -2 * d * ((∑ i ∈ idx.2.1, (β i - ∑ r : Fin n, v i r * bitVal (x r))) -
            (δ / 4) * (idx.2.1.card : ℚ)) := by ring
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := (bothBoundaries_eq_empty_iff g).mp h
    omega
  have hι_ne : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨t, ht⟩ := hT_ne
    have ht_le : t ≤ m := mem_bothBoundaries_le g ht
    obtain ⟨I, _, hI_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin m))) (show m - t ≤ (Finset.univ : Finset (Fin m)).card by
        simp)
    exact ⟨⟨⟨t, ht⟩, ⟨I, hI_card⟩⟩, Finset.mem_univ _⟩
  have hsep : ∀ x : BitString n, ∃ idx : ι, label idx = g (fun i => bot i x) ∧
      ∀ idx' : ι, label idx' ≠ g (fun i => bot i x) →
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx) <
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx') := by
    intro x
    let z : BitString m := fun i => bot i x
    let w := BitString.weight z
    let val : Fin m → ℚ := fun i => β i - ∑ r : Fin n, v i r * bitVal (x r)
    let score : ι → ℚ := fun idx => (∑ i ∈ idx.2.1, val i) - (δ / 4) * (idx.2.1.card : ℚ)
    let Z0 : Finset (Fin m) := Finset.univ.filter fun i => z i = false
    have hZ0_card : Z0.card = m - w := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun i => z i = true)
      have hcard_u : (Finset.univ : Finset (Fin m)).card = m := by simp
      have hZ0_eq : Z0 = Finset.univ.filter (fun i : Fin m => ¬ z i = true) := by
        ext i; simp [Z0]
      rw [hZ0_eq]
      simp only [w, BitString.weight]
      omega
    have hval_Z0 : ∀ i ∈ Z0, δ ≤ val i := by
      intro i hi
      have hfalse : bot i x = false := (Finset.mem_filter.mp hi).2
      have := (hmargin i x).2 hfalse
      dsimp only [val]; linarith
    have hval_notZ0 : ∀ i : Fin m, i ∉ Z0 → val i ≤ -δ := by
      intro i hi
      have htrue : bot i x = true := by
        have : z i ≠ false := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Bool.eq_true_of_not_eq_false this
      have := (hmargin i x).1 htrue
      dsimp only [val]; linarith
    have hnot_max : ∀ idx : ι, label idx ≠ g z → ∃ idx₂ : ι, score idx < score idx₂ := by
      intro idx hne
      have hprof_ne : symProfile g idx.1.1 ≠ symProfile g w := by
        rw [symProfile_weight_eq hg z]; exact hne
      have ht_ne_w : idx.1.1 ≠ w := fun h => hprof_ne (by rw [h])
      rcases lt_or_gt_of_ne ht_ne_w with hlt | hgt
      · have hex_k : ∃ k, idx.1.1 ≤ k ∧ k < w ∧ k ∈ rightBoundaries g := by
          by_contra hno
          push Not at hno
          exact hprof_ne (symProfile_eq_of_no_rightBoundary g (le_of_lt hlt)
            (BitString.weight_le_length z) hno)
        obtain ⟨k, htk, hkw, hkr⟩ := hex_k
        let t₂ := k + 1
        have ht₂_T : t₂ ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkr, rfl⟩)
        have hcard_diff : t₂ - idx.1.1 ≤ (idx.2.1 \ Z0).card := by
          have h1 := Finset.le_card_sdiff Z0 idx.2.1
          rw [idx.2.2, hZ0_card] at h1
          have hw_le := BitString.weight_le_length z
          omega
        obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hcard_diff
        have hD_in_I : D ⊆ idx.2.1 := Finset.Subset.trans hD_sub Finset.sdiff_subset
        let I₂ := idx.2.1 \ D
        have hI₂_add : I₂.card + D.card = idx.2.1.card := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset hD_in_I]
        have hI₂_card : I₂.card = m - t₂ := by
          have hw_le := BitString.weight_le_length z
          have hidx_card := idx.2.2
          omega
        let idx₂ : ι := ⟨⟨t₂, ht₂_T⟩, ⟨I₂, hI₂_card⟩⟩
        refine ⟨idx₂, ?_⟩
        have hsum_split : ∑ i ∈ idx.2.1, val i = (∑ i ∈ I₂, val i) + (∑ i ∈ D, val i) := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hD_in_I]
        have hD_sum : ∑ i ∈ D, val i ≤ -((D.card : ℚ) * δ) := by
          calc
            ∑ i ∈ D, val i ≤ ∑ _i ∈ D, (-δ) := by
              refine Finset.sum_le_sum fun i hi => hval_notZ0 i (Finset.mem_sdiff.mp (hD_sub hi)).2
            _ = -((D.card : ℚ) * δ) := by simp
        have hD_pos : (0 : ℚ) < (D.card : ℚ) := by exact_mod_cast (by omega : 0 < D.card)
        have hcard_q : (I₂.card : ℚ) + (D.card : ℚ) = (idx.2.1.card : ℚ) := by
          exact_mod_cast hI₂_add
        simp only [score, idx₂]
        nlinarith
      · have hex_k : ∃ k, w ≤ k ∧ k < idx.1.1 ∧ k ∈ rightBoundaries g := by
          by_contra hno
          push Not at hno
          exact hprof_ne (symProfile_eq_of_no_rightBoundary g (le_of_lt hgt)
            (mem_bothBoundaries_le g idx.1.2) hno).symm
        obtain ⟨k, hwk, hkt, hkr⟩ := hex_k
        have hk_T : k ∈ T := Finset.mem_union_left _ hkr
        have hcard_diff : idx.1.1 - k ≤ (Z0 \ idx.2.1).card := by
          have h1 := Finset.le_card_sdiff idx.2.1 Z0
          rw [hZ0_card, idx.2.2] at h1
          have ht_le := mem_bothBoundaries_le g idx.1.2
          omega
        obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcard_diff
        have hdisj_IA : Disjoint idx.2.1 A :=
          Finset.disjoint_of_subset_right hA_sub Finset.disjoint_sdiff
        let I₂ := idx.2.1 ∪ A
        have hI₂_card : I₂.card = m - k := by
          rw [Finset.card_union_of_disjoint hdisj_IA, idx.2.2, hA_card]
          have ht_le := mem_bothBoundaries_le g idx.1.2
          omega
        let idx₂ : ι := ⟨⟨k, hk_T⟩, ⟨I₂, hI₂_card⟩⟩
        refine ⟨idx₂, ?_⟩
        have hsum_split : ∑ i ∈ I₂, val i = (∑ i ∈ idx.2.1, val i) + (∑ i ∈ A, val i) :=
          Finset.sum_union hdisj_IA
        have hA_sum : (A.card : ℚ) * δ ≤ ∑ i ∈ A, val i := by
          calc
            (A.card : ℚ) * δ = ∑ _i ∈ A, δ := by simp
            _ ≤ ∑ i ∈ A, val i :=
              Finset.sum_le_sum fun i hi => hval_Z0 i (Finset.mem_sdiff.mp (hA_sub hi)).1
        have hA_pos : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast (by omega : 0 < A.card)
        have hcard_q : (I₂.card : ℚ) = (idx.2.1.card : ℚ) + (A.card : ℚ) := by
          exact_mod_cast Finset.card_union_of_disjoint hdisj_IA
        simp only [score, idx₂]
        nlinarith
    obtain ⟨idxStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) score hι_ne
    have hlabelStar : label idxStar = g z := by
      by_contra hne
      obtain ⟨idx₂, hgt⟩ := hnot_max idxStar hne
      exact not_lt_of_ge (hmax idx₂ (Finset.mem_univ _)) hgt
    refine ⟨idxStar, hlabelStar, fun idx' hne => ?_⟩
    have hstrict : score idx' < score idxStar := by
      obtain ⟨idx₂, hgt⟩ := hnot_max idx' hne
      exact lt_of_lt_of_le hgt (hmax idx₂ (Finset.mem_univ _))
    have hd1 := hdist x idxStar
    have hd2 := hdist x idx'
    change sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idxStar) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) x' = -2 * d * score idxStar at hd1
    change sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx') -
        sqDist (fun r => bitVal (R := ℚ) (x r)) x' = -2 * d * score idx' at hd2
    nlinarith
  let r := RationalNNRep.ofIndexed anchor label hdisj hsep
  refine ⟨r, ?_, ?_⟩
  · rw [RationalNNRep.size_ofIndexed_eq anchor label hinj hdisj hsep]
    exact card_sigma_powerset (bothBoundaries g)
  · intro a ha
    exact RationalNNRep.mem_pos_union_neg_ofIndexed anchor label hdisj hsep ha

/-- **Theorem 3 (`th:sym_lt`)**: For any non-constant symmetric top gate `g`
(`2 ≤ intervalCount g`) and `m` linear threshold gates obeying the regularity conditions, the
`SYM ∘ LT` circuit admits a rational NN representation of size at most
`∑_{t ∈ 𝒯} C(m, m - t)` (where `𝒯 = bothBoundaries g`) and resolution
`O(log m + RES(diag(W Wᵀ)))`. -/
theorem theorem_sym_lt {m n : ℕ} (g : BooleanFunction m) (hg : g.IsSymmetric)
    (hg_nc : 2 ≤ intervalCount g)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hreg : RegularityConditions W b) :
    ∃ r : RationalNNRep (symLtCircuit g W b),
      r.size ≤ ∑ t ∈ bothBoundaries g, m.choose (m - t) ∧
      r.resolution ≤ 3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4 := by
  have hm : 0 < m := by
    have := intervalCount_le_add_one g; omega
  have hsum_ge_one : 1 ≤ ∑ t ∈ bothBoundaries g, m.choose (m - t) := by
    have hne : (bothBoundaries g).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; have := (bothBoundaries_eq_empty_iff g).mp h; omega
    obtain ⟨t, ht⟩ := hne
    have hle : m.choose (m - t) ≤ ∑ s ∈ bothBoundaries g, m.choose (m - s) :=
      Finset.single_le_sum (f := fun s => m.choose (m - s)) (fun _ _ => Nat.zero_le _) ht
    have hpos : 1 ≤ m.choose (m - t) := Nat.choose_pos (Nat.sub_le m t)
    exact le_trans hpos hle
  let i0 : Fin m := ⟨0, hm⟩
  let S : ℤ := ∑ r : Fin n, (W i0 r) ^ 2
  have hnorm : ∀ i : Fin m, ∑ r : Fin n, (W i r) ^ 2 = S := fun i => hreg.same_norm i i0
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS0 : S = 0
  · obtain ⟨xStar, hxStar⟩ := hreg.feasible
    have hW0 : ∀ i : Fin m, ∀ r : Fin n, W i r = 0 := by
      intro i r
      have hsq : (W i r) ^ 2 ≤ S := by
        rw [← hnorm i]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (W i k)) (Finset.mem_univ r)
      nlinarith
    have hb0 : ∀ i : Fin m, b i = 0 := by
      intro i; rw [← hxStar i]; simp [dotBit_eq, hW0]
    have hconst : ∀ x : BitString n, symLtCircuit g W b x = g (fun _ => true) := by
      intro x; simp only [symLtCircuit_eq, linearThresholdFn_eq]; congr 1; funext i
      simp [dotBit_eq, hW0, hb0]
    refine ⟨(RationalNNRep.const (g (fun _ => true))).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]; exact hsum_ge_one
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hSq_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
    obtain ⟨xStar, hxStar⟩ := hreg.feasible
    let x' : Fin n → ℚ := fun r =>
      bitVal (xStar r) - (1 / (2 * (S : ℚ))) * ∑ i : Fin m, (W i r : ℚ)
    have hfeas' : ∀ i : Fin m, ∑ r : Fin n, (W i r : ℚ) * x' r = (b i : ℚ) - 1 / 2 := by
      intro i
      have h1 : ∀ r : Fin n, (W i r : ℚ) * x' r =
          (W i r : ℚ) * bitVal (xStar r) -
            (1 / (2 * (S : ℚ))) * ∑ j : Fin m, (W i r : ℚ) * (W j r : ℚ) := by
        intro r
        calc (W i r : ℚ) * x' r
            = (W i r : ℚ) * bitVal (xStar r) -
                (1 / (2 * (S : ℚ))) * ((W i r : ℚ) * ∑ j : Fin m, (W j r : ℚ)) := by
              simp only [x']; ring
          _ = (W i r : ℚ) * bitVal (xStar r) -
                (1 / (2 * (S : ℚ))) * ∑ j : Fin m, (W i r : ℚ) * (W j r : ℚ) := by
              rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdot : (∑ r : Fin n, (W i r : ℚ) * bitVal (xStar r)) = (b i : ℚ) := by
        rw [← hxStar i]; simp only [dotBit_eq]; push_cast
        refine Finset.sum_congr rfl fun r _ => by cases xStar r <;> simp [bitVal_eq]
      have hsum_orth : (∑ r : Fin n, ∑ j : Fin m, (W i r : ℚ) * (W j r : ℚ)) = (S : ℚ) := by
        rw [Finset.sum_comm]
        have hterm : ∀ j : Fin m, (∑ r : Fin n, (W i r : ℚ) * (W j r : ℚ)) =
            if j = i then (S : ℚ) else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, ← hnorm j]; push_cast
            refine Finset.sum_congr rfl fun r _ => by ring
          · simp only [hji, ↓reduceIte]; exact_mod_cast hreg.orthogonal i j (Ne.symm hji)
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hdot, hsum_orth]
      have hSq_ne : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
      field_simp [hSq_ne]
    have hmargin : ∀ i : Fin m, ∀ x : BitString n,
        (linearThresholdFn (W i) (b i) x = true →
          (1 / 2 : ℚ) ≤ (∑ r : Fin n, (W i r : ℚ) * bitVal (x r)) - ((b i : ℚ) - 1 / 2)) ∧
        (linearThresholdFn (W i) (b i) x = false →
          (∑ r : Fin n, (W i r : ℚ) * bitVal (x r)) - ((b i : ℚ) - 1 / 2) ≤ -(1 / 2 : ℚ)) := by
      intro i x
      have hdot : (∑ r : Fin n, (W i r : ℚ) * bitVal (x r)) = (dotBit (W i) x : ℚ) := by
        simp only [dotBit_eq]; push_cast
        refine Finset.sum_congr rfl fun r _ => by cases x r <;> simp [bitVal_eq]
      rw [hdot]
      constructor
      · intro h
        have hle : b i ≤ dotBit (W i) x := by simpa [linearThresholdFn_eq] using h
        have hq : (b i : ℚ) ≤ (dotBit (W i) x : ℚ) := by exact_mod_cast hle
        linarith
      · intro h
        have hlt : dotBit (W i) x ≤ b i - 1 := by
          have : ¬ (b i ≤ dotBit (W i) x) := by simpa [linearThresholdFn_eq] using h
          omega
        have hq : (dotBit (W i) x : ℚ) ≤ (b i : ℚ) - 1 := by exact_mod_cast hlt
        linarith
    obtain ⟨r, hsize, hform⟩ := sym_lt_rat_engine g hg hg_nc
      (fun i => linearThresholdFn (W i) (b i)) (fun i r => (W i r : ℚ))
      (fun i => (b i : ℚ) - 1 / 2) x' (S : ℚ) (1 / 2 : ℚ) hSq_pos (by norm_num)
      (fun i => by rw [← hnorm i]; push_cast; rfl)
      (fun i j hij => by exact_mod_cast hreg.orthogonal i j hij)
      hfeas' hmargin
    refine ⟨r, le_of_eq hsize, ?_⟩
    have hS_nat_pos : 0 < S.natAbs := by omega
    have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
    have hS_pow : S.natAbs + 1 ≤ 2 ^ vecResolution (diagGram W) := by
      have h := row_sqNorm_add_one_le_two_pow_vecResolution W i0
      have heq : S.natAbs = ∑ j : Fin n, (W i0 j).natAbs ^ 2 := by
        have hcast : ((∑ j : Fin n, (W i0 j).natAbs ^ 2 : ℕ) : ℤ) = S := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => sq_abs (W i0 j)
        exact_mod_cast hS_eq_nat.trans hcast.symm
      rw [heq]; exact h
    have hm_pow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2)
    have hbound_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin n,
        ratResolution (a j) ≤ 3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4 := by
      intro a ha j
      obtain ⟨idx, rfl⟩ := hform a ha
      let num : ℤ := 4 * S * bitVal (xStar j) - 2 * (∑ i : Fin m, W i j) - ∑ i ∈ idx.2.1, W i j
      have hden_pos : 0 < 4 * S.natAbs := by omega
      have ha_eq : x' j - ((1 / 2 : ℚ) / (2 * (S : ℚ))) * ∑ i ∈ idx.2.1, (W i j : ℚ) =
          (num : ℚ) / ((4 * S.natAbs : ℕ) : ℚ) := by
        have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
          calc
            (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
            _ = (S : ℚ) := by rw [hS_eq_nat]
        have hSq : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
        simp only [x', num, Nat.cast_mul, Nat.cast_ofNat, hS_q]
        cases xStar j <;> simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, mul_zero,
          mul_one] <;>
          push_cast <;> field_simp [hSq] <;> ring
      dsimp only
      rw [ha_eq]
      have hW_le : ∀ i : Fin m, |W i j| ≤ S := by
        intro i
        have hsq : (W i j) ^ 2 ≤ S := by
          rw [← hnorm i]
          exact Finset.single_le_sum (fun k _ => sq_nonneg (W i k)) (Finset.mem_univ j)
        rcases eq_or_ne (W i j) 0 with h0 | h0
        · simp [h0, le_of_lt hS_pos]
        · have hge : 1 ≤ |W i j| := Int.one_le_abs h0
          have : |W i j| ≤ |W i j| * |W i j| := by nlinarith
          exact le_trans (by simpa [sq_abs, sq] using this) hsq
      have hsum1 : |∑ i : Fin m, W i j| ≤ (m : ℤ) * S := by
        calc
          |∑ i : Fin m, W i j| ≤ ∑ i : Fin m, |W i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m, S := Finset.sum_le_sum fun i _ => hW_le i
          _ = (m : ℤ) * S := by simp
      have hsum2 : |∑ i ∈ idx.2.1, W i j| ≤ (m : ℤ) * S := by
        calc
          |∑ i ∈ idx.2.1, W i j| ≤ ∑ i ∈ idx.2.1, |W i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ idx.2.1, S := Finset.sum_le_sum fun i _ => hW_le i
          _ = (idx.2.1.card : ℤ) * S := by simp
          _ ≤ (m : ℤ) * S := by
            have hc : idx.2.1.card ≤ m := le_trans (Finset.card_le_univ _) (by simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (le_of_lt hS_pos)
      have hnum_le : num.natAbs ≤ (4 + 3 * m) * S.natAbs := by
        have h1 : |4 * S * bitVal (xStar j)| ≤ 4 * S := by
          cases xStar j <;> simp [bitVal_eq, abs_of_pos hS_pos, le_of_lt hS_pos]
        have habs : |num| ≤ (4 + 3 * (m : ℤ)) * S := by
          have htri1 := abs_sub (4 * S * bitVal (xStar j) - 2 * ∑ i : Fin m, W i j)
            (∑ i ∈ idx.2.1, W i j)
          have htri2 := abs_sub (4 * S * bitVal (xStar j)) (2 * ∑ i : Fin m, W i j)
          have h2 : |2 * ∑ i : Fin m, W i j| = 2 * |∑ i : Fin m, W i j| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
          dsimp only [num]; linarith
        have hcast : (num.natAbs : ℤ) ≤ (((4 + 3 * m) * S.natAbs : ℕ) : ℤ) := by
          zify; rw [abs_of_pos hS_pos]; exact habs
        exact_mod_cast hcast
      apply ratResolution_div_le num (4 * S.natAbs) hden_pos
      · calc
          num.natAbs + 1 ≤ (4 + 3 * m) * S.natAbs + 1 := by omega
          _ ≤ 4 * (m + 2) * (S.natAbs + 1) := by nlinarith
          _ ≤ 4 * 2 ^ Nat.clog 2 (m + 2) * 2 ^ vecResolution (diagGram W) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_pow) hS_pow
          _ = 2 ^ (Nat.clog 2 (m + 2) + vecResolution (diagGram W) + 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; ring_nf
          _ ≤ 2 ^ (3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
      · calc
          4 * S.natAbs + 1 ≤ 8 * (S.natAbs + 1) := by omega
          _ ≤ 8 * 2 ^ vecResolution (diagGram W) := Nat.mul_le_mul_left 8 hS_pow
          _ = 2 ^ (vecResolution (diagGram W) + 3) := by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; ring_nf
          _ ≤ 2 ^ (3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    exact RationalNNRep.resolution_le r
      (fun p hp j => hbound_entry p (Finset.mem_union_left _ hp) j)
      (fun q hq j => hbound_entry q (Finset.mem_union_right _ hq) j)

/-- **Counterexample witness for Theorem 3 when `g` is constant**: When `g` is a constant symmetric
function (`intervalCount g = 1`), the boundary set `bothBoundaries g` is empty, so the formula
`∑_{t ∈ 𝒯} C(m, m - t)` evaluates to `0`, whereas every Boolean function satisfies `1 ≤ NN(f)`
(even under all regularity conditions). -/
theorem theorem_sym_lt_const_counterexample :
    ∃ (m n : ℕ) (g : BooleanFunction m) (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      g.IsSymmetric ∧ RegularityConditions W b ∧
      (∑ t ∈ bothBoundaries g, m.choose (m - t)) = 0 ∧
      1 ≤ nnComplexity (symLtCircuit g W b) := by
  refine ⟨1, 1, fun _ => true, fun _ _ => 1, fun _ => 1,
    fun _ _ _ => rfl, ?_, ?_, one_le_nnComplexity _⟩
  · exact
      { same_norm := fun _ _ => rfl
        orthogonal := fun i j hij => absurd (Subsingleton.elim i j) hij
        feasible := ⟨fun _ => true, fun _ => by simp [dotBit_eq, bitVal_eq]⟩ }
  · have hrb : rightBoundaries (fun _ : BitString 1 => true) = ∅ := by
      simp [rightBoundaries_eq, symProfile_eq]
    simp [bothBoundaries_eq, hrb]

/-! ### Corollary 3.1 (`cor:sym_lt`), `IP2_{2n}`, and `PARITY_m ∘ COMP_{2n}` -/

/-- **Corollary 3.1(a) (`cor:sym_lt`)**: Any `AND_m ∘ LT_n` circuit over `m` disjoint `n`-input
linear threshold functions admits a rational NN representation of size at most `m + 1` and
resolution `O(n log n)` (without even requiring equal-norm input weights). -/
theorem corollary_and_lt (m n : ℕ) (bot : Fin m → BooleanFunction n)
    (hbot : ∀ i : Fin m, IsLinearThreshold (bot i)) :
    ∃ r : RationalNNRep (composeDisjoint (andFn m) bot),
      r.size ≤ m + 1 ∧ r.resolution ≤ 16 * (n + 2) * Nat.clog 2 (n + 2) + 20 := by
  classical
  have hpick : ∀ i : Fin m, ∃ (w : Fin n → ℤ) (b : ℤ),
      (∀ x, bot i x = linearThresholdFn w b x) ∧
      (∀ j, (w j).natAbs ≤ (n + 1) ^ (n + 1)) ∧ b.natAbs ≤ (n + 1) ^ (n + 1) :=
    fun i => exists_muroga_weights (hbot i)
  choose w b hwb hw_le _ using hpick
  let A : Matrix (Fin m) (Fin (m * n)) ℤ := fun i j =>
    if h : i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n then
      -w i ⟨j.val - i.val * n, by have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
    else 0
  let rhs : Fin m → ℤ := fun i => -b i
  have hdot : ∀ (i : Fin m) (x : BitString (m * n)),
      dotBit (A i) x = -dotBit (w i) (fun j : Fin n => x ⟨i.val * n + j.val, by
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩) := by
    intro i x
    simp only [dotBit_eq, A]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (fun j : Fin (m * n) => i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n)]
    have hzero : (∑ j ∈ Finset.univ.filter
        (fun j : Fin (m * n) => ¬ (i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n)),
        (if h : i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n then
          -w i ⟨j.val - i.val * n, by have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
        else 0) * bitVal (x j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun j hj => ⟨j.val - i.val * n, by
        have h1 := (Finset.mem_filter.mp hj).2.1
        have h2 := (Finset.mem_filter.mp hj).2.2; rw [add_mul, one_mul] at h2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hEq => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := Fin.mk.inj hEq; omega))
      (fun k _ => by
        let j : Fin (m * n) := ⟨i.val * n + k.val, by
          calc i.val * n + k.val < i.val * n + n := Nat.add_lt_add_left k.isLt _
            _ = (i.val + 1) * n := by ring
            _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [j])⟩
        simp only [j, add_mul, one_mul]; omega)
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [hj'.1, hj'.2, and_self, ↓reduceDIte, neg_mul]
        congr 3; exact congrArg x (Fin.ext (by simp; omega)))
  have hfn : ∀ x : BitString (m * n), polytopeFn A rhs x = composeDisjoint (andFn m) bot x := by
    intro x
    simp only [polytopeFn_eq, composeDisjoint_eq, andFn_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h i
      rw [hwb i]; simp only [linearThresholdFn_eq, decide_eq_true_eq]
      have hi := h i; rw [hdot i x] at hi; dsimp only [rhs] at hi; omega
    · intro h i
      have hi := h i; rw [hwb i] at hi
      simp only [linearThresholdFn_eq, decide_eq_true_eq] at hi
      rw [hdot i x]; dsimp only [rhs]; omega
  obtain ⟨r, hsize, hres⟩ := theorem_polytope A rhs
  refine ⟨r.congr hfn, by rw [RationalNNRep.size_congr]; exact hsize, ?_⟩
  rw [RationalNNRep.resolution_congr]
  have hvec : vecResolution (diagGram A) ≤ 3 * (n + 2) * Nat.clog 2 (n + 2) + 2 := by
    rw [vecResolution_le_iff]
    intro i
    have hdiag_le : (∑ j : Fin (m * n), (A i j).natAbs ^ 2) ≤ n * ((n + 1) ^ (n + 1)) ^ 2 := by
      have hsq_eq : (∑ j : Fin (m * n), (A i j).natAbs ^ 2) =
          ∑ k : Fin n, (w i k).natAbs ^ 2 := by
        unfold A
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (fun j : Fin (m * n) => i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n)]
        have hzero : (∑ j ∈ Finset.univ.filter
            (fun j : Fin (m * n) => ¬ (i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n)),
            (if h : i.val * n ≤ j.val ∧ j.val < (i.val + 1) * n then
              -w i ⟨j.val - i.val * n, by have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
            else 0).natAbs ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij
          (fun j hj => ⟨j.val - i.val * n, by
            have h1 := (Finset.mem_filter.mp hj).2.1
            have h2 := (Finset.mem_filter.mp hj).2.2; rw [add_mul, one_mul] at h2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb hEq => by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by have := Fin.mk.inj hEq; omega))
          (fun k _ => by
            let j : Fin (m * n) := ⟨i.val * n + k.val, by
              calc i.val * n + k.val < i.val * n + n := Nat.add_lt_add_left k.isLt _
                _ = (i.val + 1) * n := by ring
                _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [j])⟩
            simp only [j, add_mul, one_mul]; omega)
          (fun j hj => by
            have hj' := (Finset.mem_filter.mp hj).2
            simp only [hj'.1, hj'.2, and_self, ↓reduceDIte, Int.natAbs_neg])
      rw [hsq_eq]
      calc
        ∑ k : Fin n, (w i k).natAbs ^ 2 ≤ ∑ _k : Fin n, ((n + 1) ^ (n + 1)) ^ 2 :=
          Finset.sum_le_sum fun k _ => Nat.pow_le_pow_left (hw_le i k) 2
        _ = n * ((n + 1) ^ (n + 1)) ^ 2 := by simp
    have hdiag_int : diagGram A i = (((∑ j : Fin (m * n), (A i j).natAbs ^ 2 : ℕ) : ℤ) : ℚ) := by
      simp only [diagGram_eq]
      congr 1
      push_cast
      refine Finset.sum_congr rfl fun j _ => (sq_abs (A i j)).symm
    rw [hdiag_int, ratResolution_intCast, Int.natAbs_natCast]
    apply max_le _ (by omega)
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    have hlog := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
    have hpow1 : (n + 1) ^ (n + 1) ≤ 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := by
      calc
        (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 2) :=
          le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (n + 2) := Nat.pow_le_pow_left hlog _
        _ = 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]
    calc
      (∑ j : Fin (m * n), (A i j).natAbs ^ 2) + 1
        ≤ n * ((n + 1) ^ (n + 1)) ^ 2 + 1 := by omega
      _ ≤ (n + 2) * ((n + 1) ^ (n + 1)) ^ 2 := by
        have : 1 ≤ ((n + 1) ^ (n + 1)) ^ 2 := pow_pos (pow_pos (Nat.succ_pos n) _) 2
        nlinarith
      _ ≤ 2 ^ Nat.clog 2 (n + 2) * (2 ^ ((n + 2) * Nat.clog 2 (n + 2))) ^ 2 :=
        Nat.mul_le_mul hlog (Nat.pow_le_pow_left hpow1 2)
      _ = 2 ^ (Nat.clog 2 (n + 2) + 2 * (n + 2) * Nat.clog 2 (n + 2)) := by
        rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (3 * (n + 2) * Nat.clog 2 (n + 2) + 2) := by
        apply Nat.pow_le_pow_right (by norm_num)
        nlinarith
  nlinarith

/-- **Corollary 3.1(b) (`cor:sym_lt`)**: Any `OR_m ∘ LT_n` circuit over `m` disjoint `n`-input
linear threshold functions admits a rational NN representation of size at most `m + 1` and
resolution `O(n log n)`. -/
theorem corollary_or_lt (m n : ℕ) (bot : Fin m → BooleanFunction n)
    (hbot : ∀ i : Fin m, IsLinearThreshold (bot i)) :
    ∃ r : RationalNNRep (composeDisjoint (orFn m) bot),
      r.size ≤ m + 1 ∧ r.resolution ≤ 16 * (n + 2) * Nat.clog 2 (n + 2) + 20 := by
  have hneg : ∀ i : Fin m, IsLinearThreshold (fun x => !bot i x) := by
    intro i
    obtain ⟨w, b, hw⟩ := hbot i
    refine ⟨fun j => -w j, 1 - b, fun x => ?_⟩
    dsimp only
    rw [hw x]
    simp only [linearThresholdFn_eq]
    have hdot : dotBit (fun j => -w j) x = -dotBit w x := by
      simp [dotBit_eq, neg_mul, Finset.sum_neg_distrib]
    rw [hdot, Bool.eq_iff_iff]
    simp
  obtain ⟨r, hsize, hres⟩ := corollary_and_lt m n (fun i x => !bot i x) hneg
  have hcongr : ∀ x : BitString (m * n),
      (!composeDisjoint (andFn m) (fun i y => !bot i y) x) = composeDisjoint (orFn m) bot x := by
    intro x
    simp only [composeDisjoint_eq, andFn_eq, orFn_eq]
    rw [Bool.eq_iff_iff]
    simp
  refine ⟨r.negate.congr hcongr, ?_, ?_⟩
  · simpa using hsize
  · simpa using hres

private lemma parity_lt_entry_res (n : ℕ) (qB qV : ℚ) (inSet : Bool)
    (hV : ratResolution qV ≤ 6 * (n + 2) * Nat.clog 2 (n + 2) + 20)
    (hB : ratResolution qB ≤ 4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :
    let B : ℕ := (n + 1) ^ (n + 2)
    let δ : ℚ := 1 / (8 * (B : ℚ))
    ratResolution (qB * qV - (δ / (2 * 1)) * (if inSet then qV else 0)) ≤
      16 * (n + 2) * Nat.clog 2 (n + 2) + 40 := by
  intro B δ
  have hB_pos : 0 < B := pow_pos (Nat.succ_pos n) (n + 2)
  let coef : ℚ := qB - (if inSet then δ / (2 * 1) else 0)
  have hval_eq : qB * qV - (δ / (2 * 1)) * (if inSet then qV else 0) = coef * qV := by
    simp only [coef]; split_ifs <;> ring
  rw [hval_eq]
  let numC : ℤ := 16 * (B : ℤ) * qB.num - (if inSet then (qB.den : ℤ) else 0)
  let denC : ℕ := 16 * B * qB.den
  have hdenC_pos : 0 < denC := Nat.mul_pos (Nat.mul_pos (by norm_num) hB_pos) qB.pos
  have hcoef_eq : coef = (numC : ℚ) / (denC : ℚ) := by
    have hBne : (B : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hB_pos
    have hdne : (qB.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt qB.pos
    dsimp only [coef, δ, numC, denC]
    conv_lhs => rw [← Rat.num_div_den qB]
    split_ifs <;> push_cast <;> field_simp [hBne, hdne] <;> ring
  have hprod_eq : coef * qV = ((numC * qV.num : ℤ) : ℚ) / ((denC * qV.den : ℕ) : ℚ) := by
    rw [hcoef_eq]
    conv_lhs => rw [← Rat.num_div_den qV]
    push_cast; ring
  rw [hprod_eq]
  have hden_pos : 0 < denC * qV.den := Nat.mul_pos hdenC_pos qV.pos
  have hlog_n := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  have hB_pow : B ≤ 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := by
    calc
      B = (n + 1) ^ (n + 2) := rfl
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (n + 2) := Nat.pow_le_pow_left hlog_n _
      _ = 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) := by rw [← pow_mul, mul_comm]
  have hqV_num : qV.num.natAbs + 1 ≤ 2 ^ (6 * (n + 2) * Nat.clog 2 (n + 2) + 20) :=
    ((ratResolution_le_iff qV _).mp hV).1
  have hqV_den : qV.den + 1 ≤ 2 ^ (6 * (n + 2) * Nat.clog 2 (n + 2) + 20) :=
    ((ratResolution_le_iff qV _).mp hV).2
  have hqB_num : qB.num.natAbs + 1 ≤ 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
    ((ratResolution_le_iff qB _).mp hB).1
  have hqB_den : qB.den + 1 ≤ 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
    ((ratResolution_le_iff qB _).mp hB).2
  have hnumC_le : numC.natAbs ≤ 16 * B * qB.num.natAbs + qB.den := by
    have h1 : |numC| ≤ 16 * (B : ℤ) * |qB.num| + (qB.den : ℤ) := by
      have htri := abs_sub (16 * (B : ℤ) * qB.num) (if inSet then (qB.den : ℤ) else 0)
      have ha1 : |16 * (B : ℤ) * qB.num| = 16 * (B : ℤ) * |qB.num| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 16),
          abs_of_pos (by exact_mod_cast hB_pos)]
      have ha2 : |(if inSet then (qB.den : ℤ) else 0)| ≤ (qB.den : ℤ) := by
        split_ifs <;> simp
      dsimp only [numC]; linarith
    have hcast : (numC.natAbs : ℤ) ≤ ((16 * B * qB.num.natAbs + qB.den : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact h1
    exact_mod_cast hcast
  apply ratResolution_div_le (numC * qV.num) (denC * qV.den) hden_pos
  · have hnumC_pow : numC.natAbs + 1 ≤ 2 ^ (5 * (n + 2) * Nat.clog 2 (n + 2) + 18) := by
      have hstep1 : 16 * B * qB.num.natAbs ≤ 16 * B * (qB.num.natAbs + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hstep2 : 16 * B * (qB.num.natAbs + 1) ≤
          16 * B * 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
        Nat.mul_le_mul_left _ hqB_num
      have hstep3 : qB.den + 1 ≤ 16 * B * 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
        le_trans hqB_den (Nat.le_mul_of_pos_left _ (by omega : 0 < 16 * B))
      calc
        numC.natAbs + 1 ≤ 16 * B * qB.num.natAbs + qB.den + 1 := by omega
        _ ≤ 32 * B * 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) := by
          have : 16 * B * 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) +
              16 * B * 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) =
              32 * B * 2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) := by ring
          omega
        _ ≤ 32 * 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) *
            2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hB_pow)
        _ = 2 ^ (5 * (n + 2) * Nat.clog 2 (n + 2) + 17) := by
          rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ (5 * (n + 2) * Nat.clog 2 (n + 2) + 18) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    calc
      (numC * qV.num).natAbs + 1 = numC.natAbs * qV.num.natAbs + 1 := by rw [Int.natAbs_mul]
      _ ≤ (numC.natAbs + 1) * (qV.num.natAbs + 1) := by
        have : (numC.natAbs + 1) * (qV.num.natAbs + 1) =
            numC.natAbs * qV.num.natAbs + numC.natAbs + qV.num.natAbs + 1 := by ring
        omega
      _ ≤ 2 ^ (5 * (n + 2) * Nat.clog 2 (n + 2) + 18) *
          2 ^ (6 * (n + 2) * Nat.clog 2 (n + 2) + 20) :=
        Nat.mul_le_mul hnumC_pow hqV_num
      _ = 2 ^ (11 * (n + 2) * Nat.clog 2 (n + 2) + 38) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (16 * (n + 2) * Nat.clog 2 (n + 2) + 40) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : 11 * (n + 2) ≤ 16 * (n + 2)))
            (by omega))
  · have hden_le : denC * qV.den + 1 ≤ (16 * B * (qB.den + 1)) * (qV.den + 1) := by
      have h1 : denC ≤ 16 * B * (qB.den + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      have h2 : denC * qV.den ≤ (16 * B * (qB.den + 1)) * qV.den := Nat.mul_le_mul_right _ h1
      have h3 : 1 ≤ 16 * B * (qB.den + 1) := Nat.mul_pos (by omega : 0 < 16 * B) (Nat.succ_pos _)
      have h4 : (16 * B * (qB.den + 1)) * (qV.den + 1) =
          (16 * B * (qB.den + 1)) * qV.den + 16 * B * (qB.den + 1) := by ring
      omega
    calc
      denC * qV.den + 1 ≤ (16 * B * (qB.den + 1)) * (qV.den + 1) := hden_le
      _ ≤ (16 * 2 ^ ((n + 2) * Nat.clog 2 (n + 2)) *
          2 ^ (4 * (n + 2) * Nat.clog 2 (n + 2) + 12)) *
          2 ^ (6 * (n + 2) * Nat.clog 2 (n + 2) + 20) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hB_pow) hqB_den) hqV_den
      _ = 2 ^ (11 * (n + 2) * Nat.clog 2 (n + 2) + 36) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (16 * (n + 2) * Nat.clog 2 (n + 2) + 40) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : 11 * (n + 2) ≤ 16 * (n + 2)))
            (by omega))

/-- **Corollary 3.1(c) (`cor:sym_lt`)**: Any `PARITY_m ∘ LT_n` circuit over `m` disjoint `n`-input
linear threshold functions admits a rational NN representation of size at most `2^m` and resolution
`O(n log n)` (proved unconditionally via Muroga's bound + rational unit-sphere stereographic
projection, with zero equal-norm assumption and zero `log m` dependence). -/
theorem corollary_parity_lt (m n : ℕ) (bot : Fin m → BooleanFunction n)
    (hbot : ∀ i : Fin m, IsLinearThreshold (bot i)) :
    ∃ r : RationalNNRep (composeDisjoint (Cslib.parity m) bot),
      r.size ≤ 2 ^ m ∧ r.resolution ≤ 16 * (n + 2) * Nat.clog 2 (n + 2) + 40 := by
  classical
  let active : Finset (Fin m) := Finset.univ.filter fun i => ∃ x y : BitString n, bot i x ≠ bot i y
  let constFlip : Bool :=
    Cslib.parityOn (Finset.univ \ active) (fun i => bot i (fun _ => false))
  have hinactive_const : ∀ i : Fin m, i ∉ active → ∀ x : BitString n,
      bot i x = bot i (fun _ => false) := by
    intro i hi x
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun _ => false, hne⟩)
  by_cases hact0 : active.card = 0
  · have hall_const : ∀ i : Fin m, ∀ x : BitString n, bot i x = bot i (fun _ => false) := by
      intro i x
      apply hinactive_const i
      intro hmem
      have : 0 < active.card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hfn : ∀ x : BitString (m * n),
        composeDisjoint (Cslib.parity m) bot x =
          Cslib.parity m (fun i => bot i (fun _ => false)) := by
      intro x; simp only [composeDisjoint_eq]; congr 1; funext i; exact hall_const i _
    refine ⟨(RationalNNRep.const (Cslib.parity m (fun i => bot i (fun _ => false)))).congr
      (fun x => (hfn x).symm), ?_, ?_⟩
    · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]; exact Nat.one_le_two_pow
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hact_pos : 0 < active.card := Nat.pos_of_ne_zero hact0
    let k := active.card
    let e : Fin k ≃ active := (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm
    let B : ℕ := (n + 1) ^ (n + 2)
    let δ : ℚ := 1 / (8 * (B : ℚ))
    have hB_pos : 0 < B := pow_pos (Nat.succ_pos n) (n + 2)
    have hδ_pos : 0 < δ := by
      have : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB_pos
      positivity
    have hunit : ∀ a : Fin k, ∃ (v : Fin n → ℚ) (β : ℚ),
        (∑ j : Fin n, (v j) ^ 2 = 1) ∧
        (∀ x : BitString n,
          (bot (e a).1 x = true → δ ≤ (∑ j : Fin n, v j * bitVal (x j)) - β) ∧
          (bot (e a).1 x = false → (∑ j : Fin n, v j * bitVal (x j)) - β ≤ -δ)) ∧
        (∀ j : Fin n, ratResolution (v j) ≤ 6 * (n + 2) * Nat.clog 2 (n + 2) + 20) ∧
        ratResolution β ≤ 4 * (n + 2) * Nat.clog 2 (n + 2) + 12 := by
      intro a
      have hnc : ∃ x y : BitString n, bot (e a).1 x ≠ bot (e a).1 y :=
        (Finset.mem_filter.mp (e a).2).2
      exact exists_ratUnit_threshold (hbot (e a).1) hnc
    choose vLoc βLoc hv_unit hmargin_loc hv_res hβ_res using hunit
    let vFull : Fin k → Fin (m * n) → ℚ := fun a r =>
      let i := (e a).1
      if h : i.val * n ≤ r.val ∧ r.val < (i.val + 1) * n then
        vLoc a ⟨r.val - i.val * n, by have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
      else 0
    let x' : Fin (m * n) → ℚ := fun r => ∑ a : Fin k, βLoc a * vFull a r
    let gTop : BooleanFunction k := fun z => Cslib.parity k z ^^ constFlip
    have hgTop_sym : gTop.IsSymmetric := by
      intro x y hxy; simp only [gTop, isSymmetric_parity k x y hxy]
    have hgTop_nc : 2 ≤ intervalCount gTop := by
      have h0 : 0 ∈ rightBoundaries gTop := by
        simp only [rightBoundaries_eq, Finset.mem_filter, Finset.mem_range]
        refine ⟨hact_pos, ?_⟩
        have h1 : symProfile gTop 0 = (false ^^ constFlip) := by
          simp only [symProfile_eq, gTop, Cslib.parity, Cslib.parityOn]
          have hw := weight_prefixBitString (m := k) (k := 0) (Nat.zero_le k)
          simp only [BitString.weight] at hw; rw [hw]; simp
        have h2 : symProfile gTop 1 = (true ^^ constFlip) := by
          simp only [symProfile_eq, gTop, Cslib.parity, Cslib.parityOn]
          have hw := weight_prefixBitString (m := k) (k := 1) hact_pos
          simp only [BitString.weight] at hw; rw [hw]; simp
        rw [h1, h2]; cases constFlip <;> decide
      have : 1 ≤ (rightBoundaries gTop).card := Finset.card_pos.mpr ⟨0, h0⟩
      simp only [intervalCount_eq]; omega
    have hvFull_dot : ∀ (a : Fin k) (f : Fin (m * n) → ℚ),
        ∑ r : Fin (m * n), vFull a r * f r =
          ∑ j : Fin n, vLoc a j * f ⟨(e a).1.val * n + j.val, by
            calc (e a).1.val * n + j.val < (e a).1.val * n + n := Nat.add_lt_add_left j.isLt _
              _ = ((e a).1.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n (e a).1.isLt⟩ := by
      intro a f
      let i := (e a).1
      unfold vFull
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun r : Fin (m * n) => i.val * n ≤ r.val ∧ r.val < (i.val + 1) * n)]
      have hzero : (∑ r ∈ Finset.univ.filter
          (fun r : Fin (m * n) => ¬ (i.val * n ≤ r.val ∧ r.val < (i.val + 1) * n)),
          (if h : i.val * n ≤ r.val ∧ r.val < (i.val + 1) * n then
            vLoc a ⟨r.val - i.val * n, by have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
          else 0) * f r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => by simp [(Finset.mem_filter.mp hr).2]
      rw [hzero, add_zero]
      refine Finset.sum_bij
        (fun r hr => ⟨r.val - i.val * n, by
          have h1 := (Finset.mem_filter.mp hr).2.1
          have h2 := (Finset.mem_filter.mp hr).2.2; rw [add_mul, one_mul] at h2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ h1 r₂ h2 hEq => by
          have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
          exact Fin.ext (by have := Fin.mk.inj hEq; omega))
        (fun j _ => by
          let r : Fin (m * n) := ⟨i.val * n + j.val, by
            calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩
          refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [r])⟩
          simp only [r, add_mul, one_mul]; omega)
        (fun r hr => by
          have hr' := (Finset.mem_filter.mp hr).2
          dsimp only [i] at hr' ⊢
          simp only [hr'.1, hr'.2, and_self, ↓reduceDIte]
          congr 1
          exact congrArg f (Fin.ext (by simp; omega)))
    have hvFull_norm : ∀ a : Fin k, ∑ r : Fin (m * n), (vFull a r) ^ 2 = 1 := by
      intro a
      have h := hvFull_dot a (vFull a)
      simp_rw [← sq] at h
      rw [h]
      have h2 : (∑ j : Fin n, vLoc a j * vFull a ⟨(e a).1.val * n + j.val, by
          calc (e a).1.val * n + j.val < (e a).1.val * n + n := Nat.add_lt_add_left j.isLt _
            _ = ((e a).1.val + 1) * n := by ring
            _ ≤ m * n := Nat.mul_le_mul_right n (e a).1.isLt⟩) = ∑ j : Fin n, (vLoc a j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcond : (e a).1.val * n ≤ (e a).1.val * n + j.val ∧
            (e a).1.val * n + j.val < ((e a).1.val + 1) * n := by
          have := j.isLt; constructor <;> nlinarith
        simp only [vFull, hcond.1, hcond.2, and_self, ↓reduceDIte]
        have hidx : (⟨(e a).1.val * n + j.val - (e a).1.val * n, by
            have := j.isLt; omega⟩ : Fin n) = j :=
          Fin.ext (by simp)
        rw [hidx, sq]
      rw [h2, hv_unit a]
    have hvFull_orth : ∀ a b : Fin k, a ≠ b → ∑ r : Fin (m * n), vFull a r * vFull b r = 0 := by
      intro a b hab
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne_i : (e a).1.val ≠ (e b).1.val :=
        fun h => hab (e.injective (Subtype.ext (Fin.ext h)))
      unfold vFull
      by_cases h1 : (e a).1.val * n ≤ r.val ∧ r.val < ((e a).1.val + 1) * n
      · have h2 : ¬ ((e b).1.val * n ≤ r.val ∧ r.val < ((e b).1.val + 1) * n) := by
          intro h2
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · have : ((e a).1.val + 1) * n ≤ (e b).1.val * n := Nat.mul_le_mul_right n hlt
            omega
          · have : ((e b).1.val + 1) * n ≤ (e a).1.val * n := Nat.mul_le_mul_right n hgt
            omega
        simp [h1, h2]
      · simp [h1]
    have hfeas' : ∀ a : Fin k, ∑ r : Fin (m * n), vFull a r * x' r = βLoc a := by
      intro a
      simp only [x', Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ b : Fin k, (∑ r : Fin (m * n), vFull a r * (βLoc b * vFull b r)) =
          if b = a then βLoc a else 0 := by
        intro b
        have : (∑ r : Fin (m * n), vFull a r * (βLoc b * vFull b r)) =
            βLoc b * ∑ r : Fin (m * n), vFull a r * vFull b r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        rw [this]
        by_cases hba : b = a
        · subst hba
          simp only [↓reduceIte]
          have h1 := hvFull_norm b
          simp_rw [sq] at h1
          rw [h1, mul_one]
        · simp only [hba, ↓reduceIte, hvFull_orth a b (Ne.symm hba), mul_zero]
      rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_ite_eq']
      simp
    let botFull : Fin k → BooleanFunction (m * n) := fun a x =>
      bot (e a).1 (fun j => x ⟨(e a).1.val * n + j.val, by
        calc (e a).1.val * n + j.val < (e a).1.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = ((e a).1.val + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n (e a).1.isLt⟩)
    have hmargin_full : ∀ a : Fin k, ∀ x : BitString (m * n),
        (botFull a x = true → δ ≤ (∑ r : Fin (m * n), vFull a r * bitVal (x r)) - βLoc a) ∧
        (botFull a x = false → (∑ r : Fin (m * n), vFull a r * bitVal (x r)) - βLoc a ≤ -δ) := by
      intro a x
      rw [hvFull_dot a (fun r => bitVal (x r))]
      exact hmargin_loc a _
    obtain ⟨r, hsize, hform⟩ := sym_lt_rat_engine gTop hgTop_sym hgTop_nc botFull vFull βLoc x'
      1 δ (by norm_num) hδ_pos hvFull_norm hvFull_orth hfeas' hmargin_full
    have hcongr : ∀ x : BitString (m * n),
        gTop (fun a => botFull a x) = composeDisjoint (Cslib.parity m) bot x := by
      intro x
      simp only [gTop, composeDisjoint_eq, Cslib.parity]
      have hunion : active ∪ (Finset.univ \ active) = (Finset.univ : Finset (Fin m)) := by
        ext i; simp
      rw [← hunion, Cslib.parityOn_union Finset.disjoint_sdiff]
      congr 1
      · simp only [Cslib.parityOn_eq_sum]
        rw [← Finset.sum_coe_sort active
          (fun i : Fin m => bot i (fun j => x ⟨i.val * n + j.val, by
            calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩))]
        exact Fintype.sum_equiv e (fun a => botFull a x) _ (fun _ => rfl)
      · refine Cslib.parityOn_congr fun i hi => ?_
        exact (hinactive_const i (Finset.mem_sdiff.mp hi).2 _).symm
    refine ⟨r.congr hcongr, ?_, ?_⟩
    · rw [RationalNNRep.size_congr, hsize]
      have hle_k : ∑ t ∈ bothBoundaries gTop, k.choose (k - t) ≤ 2 ^ k := by
        calc
          ∑ t ∈ bothBoundaries gTop, k.choose (k - t)
            ≤ ∑ t ∈ Finset.range (k + 1), k.choose (k - t) :=
              Finset.sum_le_sum_of_subset (fun t ht =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_bothBoundaries_le gTop ht)))
          _ = ∑ t ∈ Finset.range (k + 1), k.choose t := by
            have hrev := Finset.sum_range_reflect (fun t => k.choose t) (k + 1)
            simpa using hrev
          _ = 2 ^ k := Nat.sum_range_choose k
      have hk_le_m : k ≤ m := le_trans (Finset.card_le_univ active) (by simp)
      exact le_trans hle_k (Nat.pow_le_pow_right (by norm_num) hk_le_m)
    · rw [RationalNNRep.resolution_congr]
      have hres_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin (m * n),
          ratResolution (a j) ≤ 16 * (n + 2) * Nat.clog 2 (n + 2) + 40 := by
        intro a ha j
        obtain ⟨idx, rfl⟩ := hform a ha
        by_cases hex : ∃ a₀ : Fin k,
            (e a₀).1.val * n ≤ j.val ∧ j.val < ((e a₀).1.val + 1) * n
        · obtain ⟨a₀, ha₀_lo, ha₀_hi⟩ := hex
          have huniq : ∀ b : Fin k, b ≠ a₀ → vFull b j = 0 := by
            intro b hne
            have hne_i : (e b).1.val ≠ (e a₀).1.val :=
              fun h => hne (e.injective (Subtype.ext (Fin.ext h)))
            have hnot : ¬ ((e b).1.val * n ≤ j.val ∧ j.val < ((e b).1.val + 1) * n) := by
              intro h2
              rcases lt_or_gt_of_ne hne_i with hlt | hgt
              · have : ((e b).1.val + 1) * n ≤ (e a₀).1.val * n := Nat.mul_le_mul_right n hlt
                omega
              · have : ((e a₀).1.val + 1) * n ≤ (e b).1.val * n := Nat.mul_le_mul_right n hgt
                omega
            simp [vFull, hnot]
          have hx'_j : x' j = βLoc a₀ * vFull a₀ j := by
            simp only [x']
            rw [Finset.sum_eq_single a₀ (fun b _ hne => by simp [huniq b hne])
              (fun h => absurd (Finset.mem_univ a₀) h)]
          have hsum_j : (∑ b ∈ idx.2.1, vFull b j) =
              if a₀ ∈ idx.2.1 then vFull a₀ j else 0 := by
            rw [← Finset.sum_ite_eq' idx.2.1 a₀ (fun b => vFull b j)]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hba : b = a₀
            · subst hba; simp
            · simp [hba, huniq b hba]
          dsimp only
          rw [hx'_j, hsum_j]
          let jLoc : Fin n := ⟨j.val - (e a₀).1.val * n, by
            have h2 := ha₀_hi; rw [add_mul, one_mul] at h2; omega⟩
          have hv_eq : vFull a₀ j = vLoc a₀ jLoc := by
            simp [vFull, ha₀_lo, ha₀_hi, jLoc]
          rw [hv_eq]
          have hif : (if a₀ ∈ idx.2.1 then vLoc a₀ jLoc else 0) =
              (if decide (a₀ ∈ idx.2.1) then vLoc a₀ jLoc else 0) := by
            by_cases h : a₀ ∈ idx.2.1 <;> simp [h]
          rw [hif]
          exact parity_lt_entry_res n (βLoc a₀) (vLoc a₀ jLoc) (decide (a₀ ∈ idx.2.1))
            (hv_res a₀ jLoc) (hβ_res a₀)
        · push Not at hex
          have hzero : ∀ b : Fin k, vFull b j = 0 := by
            intro b
            have hnot : ¬ ((e b).1.val * n ≤ j.val ∧ j.val < ((e b).1.val + 1) * n) :=
              fun h => not_lt_of_ge (hex b h.1) h.2
            simp [vFull, hnot]
          have hval0 : x' j - (δ / (2 * 1)) * ∑ b ∈ idx.2.1, vFull b j = 0 := by
            simp [x', hzero]
          dsimp only
          rw [hval0, ratResolution_zero]
          omega
      exact RationalNNRep.resolution_le r
        (fun p hp j => hres_entry p (Finset.mem_union_left _ hp) j)
        (fun q hq j => hres_entry q (Finset.mem_union_right _ hq) j)

/-- **Table 1 & Section 3 (`IP2_{2n}`)**: The `2n`-input inner-product-mod-2 function `IP2_{2n}`
admits a rational NN representation of exact size `2^n` and constant resolution `≤ 3` (`O(1)`). -/
theorem theorem_ip2 (n : ℕ) :
    ∃ r : RationalNNRep (ip2Fn n), r.size = 2 ^ n ∧ r.resolution ≤ 3 := by
  classical
  let anchor : BitString n → Fin (2 * n) → ℚ := fun I j =>
    if I ⟨j.val / 2, by omega⟩ then 3 / 4 else 1 / 2
  let label : BitString n → Bool := Cslib.parity n
  have hinj : Function.Injective anchor := by
    intro I₁ I₂ hEq
    funext i
    have h := congrFun hEq ⟨2 * i.val, by omega⟩
    have hdiv : (2 * i.val) / 2 = i.val := by omega
    simp only [anchor, hdiv] at h
    cases h1 : I₁ i <;> cases h2 : I₂ i <;> simp [h1, h2] at h ⊢ <;> norm_num at h
  have hdisj : ∀ I₁ I₂, label I₁ = true → label I₂ = false → anchor I₁ ≠ anchor I₂ := by
    intro I₁ I₂ h1 h2 hEq
    have := hinj hEq; subst this; rw [h1] at h2; exact Bool.noConfusion h2
  have hsep : ∀ x : BitString (2 * n), ∃ I : BitString n, label I = ip2Fn n x ∧
      ∀ I' : BitString n, label I' ≠ ip2Fn n x →
        sqDist (fun j => bitVal (R := ℚ) (x j)) (anchor I) <
          sqDist (fun j => bitVal (R := ℚ) (x j)) (anchor I') := by
    intro x
    let IStar : BitString n := fun i => x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩
    refine ⟨IStar, rfl, fun I' hne => ?_⟩
    have hneI : IStar ≠ I' := fun h => hne (by rw [← h]; rfl)
    have hpair : ∀ (I : BitString n),
        sqDist (fun j => bitVal (R := ℚ) (x j)) (anchor I) =
          ∑ i : Fin n,
            ((bitVal (R := ℚ) (x ⟨2 * i.val, by omega⟩) - (if I i then 3 / 4 else 1 / 2)) ^ 2 +
              (bitVal (R := ℚ) (x ⟨2 * i.val + 1, by omega⟩) -
                (if I i then 3 / 4 else 1 / 2)) ^ 2) := by
      intro I
      simp only [sqDist_eq]
      let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
        { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun ⟨i, b⟩ => by
            ext
            · simp only; omega
            · simp only; omega
          right_inv := fun j => Fin.ext (by simp only; omega) }
      rw [← Fintype.sum_equiv e (fun p => (bitVal (R := ℚ) (x (e p)) - anchor I (e p)) ^ 2)
        (fun j => (bitVal (R := ℚ) (x j) - anchor I j) ^ 2) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      simp only [e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one, anchor]
      have hdiv0 : (2 * i.val) / 2 = i.val := by omega
      have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
      simp only [hdiv0, hdiv1]
    rw [hpair IStar, hpair I']
    have hpair_le : ∀ a b c : Bool,
        (bitVal (R := ℚ) a - (if (a && b) then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) b - (if (a && b) then 3 / 4 else 1 / 2)) ^ 2 ≤
        (bitVal (R := ℚ) a - (if c then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) b - (if c then 3 / 4 else 1 / 2)) ^ 2 := by
      intro a b c; cases a <;> cases b <;> cases c <;> norm_num [bitVal_eq]
    have hpair_lt : ∀ a b c : Bool, (a && b) ≠ c →
        (bitVal (R := ℚ) a - (if (a && b) then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) b - (if (a && b) then 3 / 4 else 1 / 2)) ^ 2 <
        (bitVal (R := ℚ) a - (if c then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) b - (if c then 3 / 4 else 1 / 2)) ^ 2 := by
      intro a b c hne; cases a <;> cases b <;> cases c <;> simp at hne <;> norm_num [bitVal_eq]
    have hle : ∀ i : Fin n,
        ((bitVal (R := ℚ) (x ⟨2 * i.val, by omega⟩) - (if IStar i then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) (x ⟨2 * i.val + 1, by omega⟩) -
            (if IStar i then 3 / 4 else 1 / 2)) ^ 2) ≤
        ((bitVal (R := ℚ) (x ⟨2 * i.val, by omega⟩) - (if I' i then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) (x ⟨2 * i.val + 1, by omega⟩) -
            (if I' i then 3 / 4 else 1 / 2)) ^ 2) :=
      fun i => hpair_le (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩) (I' i)
    have hex_lt : ∃ i : Fin n,
        ((bitVal (R := ℚ) (x ⟨2 * i.val, by omega⟩) - (if IStar i then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) (x ⟨2 * i.val + 1, by omega⟩) -
            (if IStar i then 3 / 4 else 1 / 2)) ^ 2) <
        ((bitVal (R := ℚ) (x ⟨2 * i.val, by omega⟩) - (if I' i then 3 / 4 else 1 / 2)) ^ 2 +
          (bitVal (R := ℚ) (x ⟨2 * i.val + 1, by omega⟩) -
            (if I' i then 3 / 4 else 1 / 2)) ^ 2) := by
      have hex_ne : ∃ i : Fin n, IStar i ≠ I' i := by
        by_contra hall; push Not at hall; exact hneI (funext hall)
      obtain ⟨i, hi⟩ := hex_ne
      exact ⟨i, hpair_lt (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩) (I' i) hi⟩
    obtain ⟨i₀, hi₀⟩ := hex_lt
    exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hi₀⟩
  let r := RationalNNRep.ofIndexed anchor label hdisj hsep
  refine ⟨r, ?_, ?_⟩
  · rw [RationalNNRep.size_ofIndexed_eq anchor label hinj hdisj hsep, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  · apply RationalNNRep.resolution_ofIndexed_le
    intro I j
    dsimp only [anchor]
    split_ifs
    · apply ratResolution_div_le 3 4 (by norm_num) 3 <;> norm_num
    · apply ratResolution_div_le 1 2 (by norm_num) 3 <;> norm_num

/-- **Table 1 (`PARITY_m ∘ COMP_{2n}`)**: `PARITY_m ∘ COMP_{2n}` over `m` disjoint `2n`-input
comparison gates admits a rational NN representation of size at most `2^m` and resolution `O(n)`
(explicitly `≤ 2n + 5`). -/
theorem theorem_parity_comp (m n : ℕ) :
    ∃ r : RationalNNRep (composeDisjoint (Cslib.parity m) (fun _ => compFn n)),
      r.size ≤ 2 ^ m ∧ r.resolution ≤ 2 * n + 5 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString (0 * (2 * n)),
        composeDisjoint (Cslib.parity 0) (fun _ => compFn n) x = false := by
      intro x; simp [composeDisjoint_eq, Cslib.parity, Cslib.parityOn]
    refine ⟨(RationalNNRep.const false).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp [RationalNNRep.size_const]
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le false) (by omega)
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hn0 : n = 0
    · subst hn0
      have hconst : ∀ x : BitString (m * (2 * 0)),
          composeDisjoint (Cslib.parity m) (fun _ => compFn 0) x =
            Cslib.parity m (fun _ => true) := by
        intro x; simp only [composeDisjoint_eq]
        exact congrArg (Cslib.parity m) (funext fun i => by simp [compFn_eq])
      refine ⟨(RationalNNRep.const (Cslib.parity m (fun _ => true))).congr
        (fun x => (hconst x).symm), ?_, ?_⟩
      · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]; exact Nat.one_le_two_pow
      · simp only [RationalNNRep.resolution_congr]
        exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      let W := disjointBinaryMatrix m n
      let S : ℤ := ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2
      have hS_pos : 0 < S := by
        have h0 : (0 : ℤ) < (binaryWeight n ⟨0, by omega⟩) ^ 2 := by simp [binaryWeight_eq, hn]
        have hle := Finset.single_le_sum (fun k _ => sq_nonneg (binaryWeight n k))
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
        linarith
      have hSq_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
      have hreg := regularity_disjointBinaryMatrix m n
      let x' : Fin (m * (2 * n)) → ℚ := fun r =>
        -(1 / (2 * (S : ℚ))) * ∑ i : Fin m, (W i r : ℚ)
      have hfeas' : ∀ i : Fin m, ∑ r : Fin (m * (2 * n)), (W i r : ℚ) * x' r = -1 / 2 := by
        intro i
        have h1 : ∀ r : Fin (m * (2 * n)), (W i r : ℚ) * x' r =
            -(1 / (2 * (S : ℚ))) * ∑ j : Fin m, (W i r : ℚ) * (W j r : ℚ) := by
          intro r; simp only [x', Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl (fun r _ => h1 r), ← Finset.mul_sum, Finset.sum_comm]
        have hterm : ∀ j : Fin m, (∑ r : Fin (m * (2 * n)), (W i r : ℚ) * (W j r : ℚ)) =
            if j = i then (S : ℚ) else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, S, ← sqNorm_disjointBinaryMatrix m n j]
            push_cast; refine Finset.sum_congr rfl fun r _ => by ring
          · simp only [hji, ↓reduceIte]; exact_mod_cast hreg.orthogonal i j (Ne.symm hji)
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hSq_ne : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
        field_simp [hSq_ne]
      have hg_nc : 2 ≤ intervalCount (Cslib.parity m) := by
        have h0 : 0 ∈ rightBoundaries (Cslib.parity m) := by
          simp only [rightBoundaries_eq, Finset.mem_filter, Finset.mem_range]
          refine ⟨hm, ?_⟩
          have h1 : symProfile (Cslib.parity m) 0 = false := by
            simp only [symProfile_eq, Cslib.parity, Cslib.parityOn]
            have hw := weight_prefixBitString (m := m) (k := 0) (Nat.zero_le m)
            simp only [BitString.weight] at hw; rw [hw]; simp
          have h2 : symProfile (Cslib.parity m) 1 = true := by
            simp only [symProfile_eq, Cslib.parity, Cslib.parityOn]
            have hw := weight_prefixBitString (m := m) (k := 1) hm
            simp only [BitString.weight] at hw; rw [hw]; simp
          rw [h1, h2]; decide
        have : 1 ≤ (rightBoundaries (Cslib.parity m)).card := Finset.card_pos.mpr ⟨0, h0⟩
        simp only [intervalCount_eq]; omega
      have hmargin : ∀ i : Fin m, ∀ x : BitString (m * (2 * n)),
          (linearThresholdFn (W i) 0 x = true →
            (1 / 2 : ℚ) ≤
              (∑ r : Fin (m * (2 * n)), (W i r : ℚ) * bitVal (x r)) - (-1 / 2 : ℚ)) ∧
          (linearThresholdFn (W i) 0 x = false →
            (∑ r : Fin (m * (2 * n)), (W i r : ℚ) * bitVal (x r)) - (-1 / 2 : ℚ) ≤
              -(1 / 2 : ℚ)) := by
        intro i x
        have hdot : (∑ r : Fin (m * (2 * n)), (W i r : ℚ) * bitVal (x r)) =
            (dotBit (W i) x : ℚ) := by
          simp only [dotBit_eq]; push_cast
          refine Finset.sum_congr rfl fun r _ => by cases x r <;> simp [bitVal_eq]
        rw [hdot]
        constructor
        · intro h
          have hle : (0 : ℤ) ≤ dotBit (W i) x := by simpa [linearThresholdFn_eq] using h
          have hq : (0 : ℚ) ≤ (dotBit (W i) x : ℚ) := by exact_mod_cast hle
          linarith
        · intro h
          have hlt : dotBit (W i) x ≤ -1 := by
            have : ¬ ((0 : ℤ) ≤ dotBit (W i) x) := by simpa [linearThresholdFn_eq] using h
            omega
          have hq : (dotBit (W i) x : ℚ) ≤ -1 := by exact_mod_cast hlt
          linarith
      obtain ⟨r, hsize, hform⟩ := sym_lt_rat_engine (Cslib.parity m) (isSymmetric_parity m) hg_nc
        (fun i => linearThresholdFn (W i) 0) (fun i r => (W i r : ℚ)) (fun _ => -1 / 2)
        x' (S : ℚ) (1 / 2 : ℚ) hSq_pos (by norm_num)
        (fun i => by simp only [S, ← sqNorm_disjointBinaryMatrix m n i]; push_cast; rfl)
        (fun i j hij => by exact_mod_cast hreg.orthogonal i j hij)
        hfeas' hmargin
      have hcongr : ∀ x : BitString (m * (2 * n)),
          Cslib.parity m (fun i => linearThresholdFn (W i) 0 x) =
            composeDisjoint (Cslib.parity m) (fun _ => compFn n) x := by
        intro x; simp only [composeDisjoint_eq]; congr 1; funext i
        rw [compFn_eq_linearThreshold, linearThresholdFn_eq, linearThresholdFn_eq,
          dotBit_disjointBinaryMatrix]
      refine ⟨r.congr hcongr, ?_, ?_⟩
      · rw [RationalNNRep.size_congr, hsize]
        calc
          ∑ t ∈ bothBoundaries (Cslib.parity m), m.choose (m - t)
            ≤ ∑ t ∈ Finset.range (m + 1), m.choose (m - t) :=
              Finset.sum_le_sum_of_subset (fun t ht =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_bothBoundaries_le _ ht)))
          _ = ∑ t ∈ Finset.range (m + 1), m.choose t := by
            have hrev := Finset.sum_range_reflect (fun t => m.choose t) (m + 1)
            simpa using hrev
          _ = 2 ^ m := Nat.sum_range_choose m
      · rw [RationalNNRep.resolution_congr]
        have hS_nat_pos : 0 < S.natAbs := by omega
        have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
        have hS_nat_le : S.natAbs ≤ 2 ^ (2 * n) := by
          have : (S.natAbs : ℤ) ≤ (2 : ℤ) ^ (2 * n) := by
            rw [hS_eq_nat]
            exact le_trans (sqNorm_binaryWeight_le n) (by rw [pow_mul]; norm_num)
          exact_mod_cast this
        have hres_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin (m * (2 * n)),
            ratResolution (a j) ≤ 2 * n + 5 := by
          intro a ha j
          obtain ⟨idx, rfl⟩ := hform a ha
          let q_idx : ℕ := j.val / (2 * n)
          have hq_lt : q_idx < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (mul_comm _ _))
          let i₀ : Fin m := ⟨q_idx, hq_lt⟩
          have hW_zero : ∀ i : Fin m, i ≠ i₀ → W i j = 0 := by
            intro i hi
            simp only [W, disjointBinaryMatrix_eq]
            have hnot : ¬ (i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n)) := by
              intro h
              have hdiv : j.val / (2 * n) = i.val := by
                have h2n : 0 < 2 * n := by omega
                apply le_antisymm
                · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2n).mpr h.2)
                · exact (Nat.le_div_iff_mul_le h2n).mpr h.1
              exact hi (Fin.ext hdiv.symm)
            simp [hnot]
          have hsum_all : (∑ i : Fin m, (W i j : ℚ)) = (W i₀ j : ℚ) :=
            Finset.sum_eq_single i₀ (fun i _ hi => by simp [hW_zero i hi])
              (fun h => absurd (Finset.mem_univ i₀) h)
          have hsum_I : (∑ i ∈ idx.2.1, (W i j : ℚ)) =
              if i₀ ∈ idx.2.1 then (W i₀ j : ℚ) else 0 := by
            rw [← Finset.sum_ite_eq' idx.2.1 i₀ (fun i => (W i j : ℚ))]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi, hW_zero i hi]
          let mult : ℤ := if i₀ ∈ idx.2.1 then -3 else -2
          let num : ℤ := mult * W i₀ j
          have ha_eq : x' j - ((1 / 2 : ℚ) / (2 * (S : ℚ))) * ∑ i ∈ idx.2.1, (W i j : ℚ) =
              (num : ℚ) / ((4 * S.natAbs : ℕ) : ℚ) := by
            have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
              calc
                (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
                _ = (S : ℚ) := by rw [hS_eq_nat]
            have hSq : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
            simp only [x', hsum_all, hsum_I, num, mult, Nat.cast_mul, Nat.cast_ofNat, hS_q]
            split_ifs <;> push_cast <;> field_simp [hSq] <;> ring
          dsimp only
          rw [ha_eq]
          have hW_le : |W i₀ j| ≤ S := by
            have hsq : (W i₀ j) ^ 2 ≤ S := by
              rw [show S = ∑ k : Fin (m * (2 * n)), (W i₀ k) ^ 2 from
                (sqNorm_disjointBinaryMatrix m n i₀).symm]
              exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
            rcases eq_or_ne (W i₀ j) 0 with h0 | h0
            · simp [h0, le_of_lt hS_pos]
            · have hge : 1 ≤ |W i₀ j| := Int.one_le_abs h0
              have : |W i₀ j| ≤ |W i₀ j| * |W i₀ j| := by nlinarith
              exact le_trans (by simpa [sq_abs, sq] using this) hsq
          have hnum_le : num.natAbs ≤ 3 * S.natAbs := by
            have hmult : |mult| ≤ 3 := by simp only [mult]; split_ifs <;> norm_num
            have habs : |num| ≤ 3 * S := by
              simp only [num, abs_mul]
              exact mul_le_mul hmult hW_le (abs_nonneg _) (by norm_num)
            have hcast : (num.natAbs : ℤ) ≤ ((3 * S.natAbs : ℕ) : ℤ) := by
              zify; rw [abs_of_pos hS_pos]; exact habs
            exact_mod_cast hcast
          apply ratResolution_div_le num (4 * S.natAbs) (by omega)
          · calc
              num.natAbs + 1 ≤ 3 * S.natAbs + 1 := by omega
              _ ≤ 4 * 2 ^ (2 * n) := by
                have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
                omega
              _ ≤ 2 ^ (2 * n + 5) := by
                rw [pow_add]; have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow; omega
          · calc
              4 * S.natAbs + 1 ≤ 4 * 2 ^ (2 * n) + 1 := by omega
              _ ≤ 2 ^ (2 * n + 5) := by
                rw [pow_add]; have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow; omega
        exact RationalNNRep.resolution_le r
          (fun p hp j => hres_entry p (Finset.mem_union_left _ hp) j)
          (fun q hq j => hres_entry q (Finset.mem_union_right _ hq) j)

end Papers.arxiv_2402_08751
