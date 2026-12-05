module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, "Hardness and
   Approximability of Dimension Reduction on the Probability Simplex", arXiv:2407.16352 (v1),
   https://arxiv.org/abs/2407.16352v1, DOI: https://doi.org/10.3390/a17070296. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16352.HardnessDefs

import Mathlib.Tactic.FinCases

/-!
# Probability Simplex Dimension Reduction: Hardness Reduction and Theorem 1

Formalizes the Eq. (3) distribution construction and Theorem 1 equisatisfiability equivalence of
Section 3 in Roberto Bruno, *"Hardness and Approximability of Dimension Reduction on the
Probability Simplex"* (`arXiv:2407.16352v1`), reducing `Computability.threePartitionLanguage` to
`simplexAggLanguage` under standard Lean axioms.

## Main declarations

- **Eq. (3) distribution**: `threePartitionToSimplexDist`, `threePartitionToSimplexDist_def`,
  `threePartitionToSimplexDist_apply`, `threePartitionToSimplexDist_mem_sortedPosSimplexSet`.
- **Theorem 1**: `theorem1_dist_iff`, `threePartitionToSimplexAgg`,
  `threePartitionToSimplexAgg_def`, `threePartitionToSimplexAgg_isWellFormed`, `theorem1_iff`.

## Source correspondence

In `arXiv:2407.16352v1` (`ArXiv.tex`, Section 3):
- Eq., Eq., and Theorem 1:
  `threePartitionToSimplexDist`, `threePartitionToSimplexAgg`, `theorem1_dist_iff`, `theorem1_iff`.

## Formalization Notes

None (note that the proof remark $2/(m+1) > 1/m$ on line 441 holds for all $m \ge 2$, and the
base case $m = 1$ also satisfies Theorem 1 directly).
-/

public section

namespace Papers.arxiv_2407_16352

open ProbabilityTheory InformationTheory Computability

/-! ### Section 1: Eq. (3) Distribution Construction -/

/-- Exact Eq. (3) distribution $p \in \mathcal{P}_{m + n}$ associated to a 3-Partition instance `I`:
first $m$ weights equal $1/(m+1)$ and the remaining $n$ weights equal
$(a_i + 2B)/((m+1)\cdot 7mB)$. -/
noncomputable def threePartitionToSimplexDist (I : ThreePartitionInstance) :
    Fin (I.numTriples + I.items.length) → ℝ := fun idx ↦
  if h : idx.1 < I.numTriples then
    1 / ((I.numTriples : ℝ) + 1)
  else
    ((I.items[idx.1 - I.numTriples]'(by have := idx.2; omega) : ℝ) + 2 * (I.bound : ℝ)) /
      (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ))

/-- Definitional unfolding of `threePartitionToSimplexDist`. -/
lemma threePartitionToSimplexDist_def (I : ThreePartitionInstance) :
    threePartitionToSimplexDist I = fun idx : Fin (I.numTriples + I.items.length) ↦
      if h : idx.1 < I.numTriples then
        1 / ((I.numTriples : ℝ) + 1)
      else
        ((I.items[idx.1 - I.numTriples]'(by have := idx.2; omega) : ℝ) + 2 * (I.bound : ℝ)) /
          (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := by rfl

/-- Pointwise evaluation of `threePartitionToSimplexDist`. -/
@[simp, grind =]
lemma threePartitionToSimplexDist_apply (I : ThreePartitionInstance)
    (idx : Fin (I.numTriples + I.items.length)) :
    threePartitionToSimplexDist I idx =
      if h : idx.1 < I.numTriples then
        1 / ((I.numTriples : ℝ) + 1)
      else
        ((I.items[idx.1 - I.numTriples]'(by have := idx.2; omega) : ℝ) + 2 * (I.bound : ℝ)) /
          (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := by rfl

private lemma bound_pos_of_isWellFormed {I : ThreePartitionInstance} (hI : I.IsWellFormed)
    (hm₀ : 0 < I.numTriples) : 0 < I.bound := by
  have hlen : 0 < I.items.length := by rw [hI.1]; omega
  have ha := hI.2.1 (I.items[0]'hlen) (List.getElem_mem hlen)
  omega

private lemma sum_fin_getElem (ws : List ℕ) :
    ∑ i : Fin ws.length, ws[i.1]'i.2 = ws.sum := by
  rw [← List.sum_ofFn (f := fun i : Fin ws.length ↦ ws[i.1]'i.2), List.ofFn_getElem]

private lemma sum_fin_items (xs : List ℕ) :
    ∑ i : Fin xs.length, (xs[i.1]'i.2 : ℝ) = (xs.sum : ℝ) := by
  exact_mod_cast sum_fin_getElem xs

private def natAddEmb (m n : ℕ) : Fin n ↪ Fin (m + n) :=
  ⟨Fin.natAdd m, fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩

@[simp]
private lemma natAddEmb_apply (m n : ℕ) (i : Fin n) :
    natAddEmb m n i = Fin.natAdd m i := rfl

/-- For a well-formed sorted `I` with `0 < I.numTriples`, `threePartitionToSimplexDist I` lies in
`sortedPosSimplexSet (I.numTriples + I.items.length)`. -/
theorem threePartitionToSimplexDist_mem_sortedPosSimplexSet {I : ThreePartitionInstance}
    (hI : I.IsWellFormed) (hm₀ : 0 < I.numTriples) (hsort : I.items.Pairwise (· ≥ ·)) :
    threePartitionToSimplexDist I ∈ sortedPosSimplexSet (I.numTriples + I.items.length) := by
  have hT₀ : 0 < I.bound := bound_pos_of_isWellFormed hI hm₀
  have hmR : (0 : ℝ) < I.numTriples := Nat.cast_pos.mpr hm₀
  have hTR : (0 : ℝ) < I.bound := Nat.cast_pos.mpr hT₀
  have hden : (0 : ℝ) < ((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ) := by
    positivity
  have hp_pairwise := List.pairwise_iff_getElem.mp hsort
  rw [mem_sortedPosSimplexSet_iff, isSortedPosSimplex_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun idx ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [threePartitionToSimplexDist_apply]
    split_ifs
    · positivity
    · exact div_nonneg (by positivity) hden.le
  · rw [Fin.sum_univ_add]
    have hpre : ∑ i : Fin I.numTriples, threePartitionToSimplexDist I (Fin.castAdd _ i) =
        (I.numTriples : ℝ) / ((I.numTriples : ℝ) + 1) := by
      have hterm : ∀ i : Fin I.numTriples,
          threePartitionToSimplexDist I (Fin.castAdd I.items.length i) =
            1 / ((I.numTriples : ℝ) + 1) := fun i ↦ by
        simp [threePartitionToSimplexDist_apply, i.2]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
    have hsuf : ∑ j : Fin I.items.length, threePartitionToSimplexDist I (Fin.natAdd _ j) =
        1 / ((I.numTriples : ℝ) + 1) := by
      have hterm : ∀ j : Fin I.items.length,
          threePartitionToSimplexDist I (Fin.natAdd I.numTriples j) =
            ((I.items[j.1]'j.2 : ℝ) + 2 * (I.bound : ℝ)) /
              (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := fun j ↦ by
        simp [threePartitionToSimplexDist_apply]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_fin_items, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      have hsum_eq : (I.items.sum : ℝ) = (I.numTriples : ℝ) * (I.bound : ℝ) := by
        exact_mod_cast hI.2.2
      have hlen_eq : (I.items.length : ℝ) = 3 * (I.numTriples : ℝ) := by
        exact_mod_cast hI.1
      rw [hsum_eq, hlen_eq]
      field_simp
      ring
    rw [hpre, hsuf]
    field_simp
  · intro idx₁ idx₂ hle
    rw [threePartitionToSimplexDist_apply, threePartitionToSimplexDist_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (lt_of_le_of_lt hle h1)
    · have hmem : I.items[idx₂.1 - I.numTriples]'(by have := idx₂.2; omega) ∈ I.items :=
        List.getElem_mem _
      have hbnd := hI.2.1 _ hmem
      have hle_nat : I.items[idx₂.1 - I.numTriples]'(by have := idx₂.2; omega) + 2 * I.bound ≤
          7 * I.numTriples * I.bound := by nlinarith
      have hle_real :
          ((I.items[idx₂.1 - I.numTriples]'(by have := idx₂.2; omega) : ℝ) +
              2 * (I.bound : ℝ)) ≤
            7 * (I.numTriples : ℝ) * (I.bound : ℝ) := by exact_mod_cast hle_nat
      rw [div_le_div_iff₀ hden (by positivity)]
      nlinarith
    · refine div_le_div_of_nonneg_right ?_ hden.le
      refine add_le_add (Nat.cast_le.mpr ?_) le_rfl
      rcases (show idx₁.1 - I.numTriples ≤ idx₂.1 - I.numTriples by
          have : idx₁.1 ≤ idx₂.1 := hle; omega).eq_or_lt with heq | hlt
      · simp [heq]
      · exact hp_pairwise _ _ (by omega) (by omega) hlt
  · intro idx
    rw [threePartitionToSimplexDist_apply]
    split_ifs
    · positivity
    · exact div_pos (by positivity) hden

/-- Prefix sum of the first `m` coordinates of `threePartitionToSimplexDist I`. -/
private lemma prefixSum_threePartitionToSimplexDist (I : ThreePartitionInstance) :
    ∑ i : Fin I.numTriples, threePartitionToSimplexDist I
        (Fin.castLE (Nat.le_add_right I.numTriples I.items.length) i) =
      (I.numTriples : ℝ) / ((I.numTriples : ℝ) + 1) := by
  have hterm : ∀ i : Fin I.numTriples,
      threePartitionToSimplexDist I
          (Fin.castLE (Nat.le_add_right I.numTriples I.items.length) i) =
        1 / ((I.numTriples : ℝ) + 1) := fun i ↦ by
    simp [threePartitionToSimplexDist_apply, i.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]

/-! ### Section 2: Distribution-Level Theorem 1 Equivalence -/

/-- Forward implication of Theorem 1: a valid 3-partition induces an aggregation attaining
$\log_2((m+1)/m)$. -/
private lemma optDiv_threePartitionToSimplexDist_of_hasThreePartition
    {I : ThreePartitionInstance} (hI : I.IsWellFormed) (hm₀ : 0 < I.numTriples)
    (hsort : I.items.Pairwise (· ≥ ·)) (hpart : I.HasThreePartition) :
    optDiv (threePartitionToSimplexDist I) I.numTriples (Nat.le_add_right _ _) =
      Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples) := by
  have hT₀ : 0 < I.bound := bound_pos_of_isWellFormed hI hm₀
  have hmR : (0 : ℝ) < I.numTriples := Nat.cast_pos.mpr hm₀
  have hTR : (0 : ℝ) < I.bound := Nat.cast_pos.mpr hT₀
  have hn₀ : 0 < I.items.length := by rw [hI.1]; omega
  obtain ⟨S, hdisj, hunion, hcard_sum⟩ :=
    (ThreePartitionInstance.hasThreePartition_iff_exists_finset_partition I).mp hpart
  let emb := natAddEmb I.numTriples I.items.length
  let part : Fin I.numTriples → Finset (Fin (I.numTriples + I.items.length)) := fun j ↦
    insert (Fin.castAdd I.items.length j) ((S j).map emb)
  have hpart_disj : ∀ j₁ j₂ : Fin I.numTriples, j₁ ≠ j₂ → Disjoint (part j₁) (part j₂) := by
    intro j₁ j₂ hjne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [part, Finset.mem_insert, Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with rfl | ⟨i₁, hi₁, rfl⟩
    · rcases hx₂ with h | ⟨i₂, _, h⟩
      · exact hjne (Fin.ext (by simpa [Fin.ext_iff] using h))
      · have hval : (emb i₂).1 = (Fin.castAdd I.items.length j₁).1 := congrArg Fin.val h
        simp only [emb, natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
        have := j₁.2; omega
    · rcases hx₂ with h | ⟨i₂, hi₂, h⟩
      · have hval : (Fin.castAdd I.items.length j₂).1 = (emb i₁).1 := congrArg Fin.val h.symm
        simp only [emb, natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
        have := j₂.2; omega
      · have hi_eq : i₁ = i₂ := emb.injective h.symm
        subst hi_eq
        exact Finset.disjoint_left.mp (hdisj hjne) hi₁ hi₂
  have hpart_union : Finset.univ.biUnion part = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x.1 < I.numTriples
    · refine ⟨⟨x.1, hx⟩, Finset.mem_insert_self _ _⟩
    · let i : Fin I.items.length := ⟨x.1 - I.numTriples, by have := x.2; omega⟩
      have hi : i ∈ Finset.univ.biUnion S := hunion ▸ Finset.mem_univ i
      rcases Finset.mem_biUnion.mp hi with ⟨j, _, hij⟩
      refine ⟨j, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hij, ?_⟩)⟩
      ext; simp only [emb, natAddEmb_apply, Fin.val_natAdd]; dsimp [i]; omega
  let q : Fin I.numTriples → ℝ := fun _ ↦ 1 / (I.numTriples : ℝ)
  have hq_prob : IsProbDist q := isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    simp only [q, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div,
      div_self hmR.ne']⟩
  have hq_simp : IsSortedPosSimplex q :=
    isSortedPosSimplex_iff.mpr ⟨hq_prob, fun _ _ _ ↦ le_rfl, fun _ ↦ by positivity⟩
  have hq_agg : IsAggregationOf (threePartitionToSimplexDist I) q := by
    refine isAggregationOf_iff.mpr ⟨part, isFinsetPartition_iff.mpr ⟨hpart_disj, hpart_union⟩,
      fun j ↦ ?_⟩
    have hnotmem : Fin.castAdd I.items.length j ∉ (S j).map emb := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro i _ h
      have hval := congrArg Fin.val h
      simp only [emb, natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
      have := j.2; omega
    dsimp only [part]
    rw [Finset.sum_insert hnotmem, Finset.sum_map]
    simp only [emb, natAddEmb_apply]
    have hpre : threePartitionToSimplexDist I (Fin.castAdd I.items.length j) =
        1 / ((I.numTriples : ℝ) + 1) := by
      simp [threePartitionToSimplexDist_apply, j.2]
    have hsuf : ∑ i ∈ S j, threePartitionToSimplexDist I (Fin.natAdd I.numTriples i) =
        1 / ((I.numTriples : ℝ) * ((I.numTriples : ℝ) + 1)) := by
      have hterm : ∀ i ∈ S j, threePartitionToSimplexDist I (Fin.natAdd I.numTriples i) =
          ((I.items[i.1]'i.2 : ℝ) + 2 * (I.bound : ℝ)) /
            (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := fun i _ ↦ by
        simp [threePartitionToSimplexDist_apply]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, (hcard_sum j).1, nsmul_eq_mul]
      have hsum_real : (∑ i ∈ S j, (I.items[i.1]'i.2 : ℝ)) = (I.bound : ℝ) := by
        exact_mod_cast (hcard_sum j).2
      rw [hsum_real]
      field_simp
      ring
    rw [hpre, hsuf]
    dsimp only [q]
    field_simp
  have hkl_q : klDivBase2 (Nat.le_add_right _ _) q (threePartitionToSimplexDist I) =
      Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples) := by
    rw [klDivBase2_eq_sum]
    have hterm : ∀ i : Fin I.numTriples,
        q i * Real.logb 2 (q i / threePartitionToSimplexDist I
          (Fin.castLE (Nat.le_add_right _ _) i)) =
          (1 / (I.numTriples : ℝ)) * Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples) := by
      intro i
      have hp_i : threePartitionToSimplexDist I
          (Fin.castLE (Nat.le_add_right _ _) i) = 1 / ((I.numTriples : ℝ) + 1) := by
        simp [threePartitionToSimplexDist_apply, i.2]
      rw [hp_i]
      dsimp only [q]
      congr 2
      field_simp
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div, div_self hmR.ne', one_mul]
  have hp := threePartitionToSimplexDist_mem_sortedPosSimplexSet hI hm₀ hsort
  have hle := optDiv_le_of_mem (Nat.le_add_right _ _) hp
    (mem_aggregationSet_iff.mpr ⟨hq_simp, hq_agg⟩)
  have hge := lowerBoundDist_le_optDiv hm₀ (Nat.lt_add_of_pos_right hn₀) hp
  have hlb_eq := klDivBase2_lowerBoundDist hm₀ (Nat.le_add_right _ _) hp
  have hlog : -Real.logb 2 ((I.numTriples : ℝ) / ((I.numTriples : ℝ) + 1)) =
      Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples) := by
    rw [Real.logb_div hmR.ne' (by positivity), Real.logb_div (by positivity) hmR.ne']
    ring
  rw [prefixSum_threePartitionToSimplexDist, hlog] at hlb_eq
  rw [hlb_eq] at hge
  rw [hkl_q] at hle
  exact le_antisymm hle hge

/-- Backward implication of Theorem 1: if `optDiv` equals $\log_2((m+1)/m)$, then `I` admits
a valid 3-partition (handling both $m = 1$ and $m \ge 2$). -/
private lemma hasThreePartition_of_optDiv_threePartitionToSimplexDist
    {I : ThreePartitionInstance} (hI : I.IsWellFormed) (hm₀ : 0 < I.numTriples)
    (hsort : I.items.Pairwise (· ≥ ·))
    (hopt : optDiv (threePartitionToSimplexDist I) I.numTriples (Nat.le_add_right _ _) =
      Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples)) :
    I.HasThreePartition := by
  have hT₀ : 0 < I.bound := bound_pos_of_isWellFormed hI hm₀
  have hmR : (0 : ℝ) < I.numTriples := Nat.cast_pos.mpr hm₀
  by_cases hm1 : I.numTriples = 1
  · refine ThreePartitionInstance.hasThreePartition_iff.mpr ⟨fun _ ↦ ⟨0, hm₀⟩, fun j ↦ ?_⟩
    have hj : j = ⟨0, hm₀⟩ := Fin.ext (by omega)
    subst hj
    have hfilt : (Finset.univ.filter fun _ : Fin I.items.length ↦
        (⟨0, hm₀⟩ : Fin I.numTriples) = ⟨0, hm₀⟩) = Finset.univ := by ext; simp
    rw [hfilt, Finset.card_fin]
    have hsum_nat : ∑ i : Fin I.items.length, I.items[i.1]'i.2 = I.items.sum :=
      sum_fin_getElem I.items
    refine ⟨by rw [hI.1, hm1], ?_⟩
    have hmT : I.items.sum = I.numTriples * I.bound := hI.2.2
    rw [hm1, one_mul] at hmT
    simpa [hsum_nat] using hmT
  · have hm2 : 2 ≤ I.numTriples := by omega
    have hp := threePartitionToSimplexDist_mem_sortedPosSimplexSet hI hm₀ hsort
    obtain ⟨q, hq, hkl⟩ := optDiv_attained hm₀ (Nat.le_add_right I.numTriples I.items.length) hp
    have hq' := mem_aggregationSet_iff.mp hq
    rw [hopt] at hkl
    have hcross := klDivBase2_eq_cross_sub_entropy (Nat.le_add_right I.numTriples I.items.length)
      hq'.1.nonneg (fun i ↦ (mem_sortedPosSimplexSet_iff.mp hp).pos _)
    have hcross_term : ∀ i : Fin I.numTriples, q i * Real.logb 2
        (1 / threePartitionToSimplexDist I (Fin.castLE (Nat.le_add_right _ _) i)) =
        q i * Real.logb 2 ((I.numTriples : ℝ) + 1) := fun i ↦ by
      have hp_i : threePartitionToSimplexDist I (Fin.castLE (Nat.le_add_right _ _) i) =
          1 / ((I.numTriples : ℝ) + 1) := by simp [threePartitionToSimplexDist_apply, i.2]
      rw [hp_i, one_div_one_div]
    simp_rw [hcross_term, ← Finset.sum_mul, hq'.1.sum_eq_one, one_mul] at hcross
    have hdiv_log : Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples) =
        Real.logb 2 ((I.numTriples : ℝ) + 1) - Real.logb 2 I.numTriples :=
      Real.logb_div (by positivity) hmR.ne'
    have hent : shannonEntropyBase2 q = Real.logb 2 I.numTriples := by linarith
    have hq_unif : ∀ j : Fin I.numTriples, q j = 1 / (I.numTriples : ℝ) :=
      (shannonEntropyBase2_eq_logb_iff hm₀ hq'.1.isProbDist).mp hent
    obtain ⟨part, hpart, hq_sum⟩ := isAggregationOf_iff.mp hq'.2
    rw [isFinsetPartition_iff] at hpart
    let P : Fin I.numTriples → Finset (Fin (I.numTriples + I.items.length)) := fun j ↦
      (part j).filter fun idx ↦ idx.1 < I.numTriples
    have hP_le_one : ∀ j : Fin I.numTriples, (P j).card ≤ 1 := by
      intro j
      by_contra hgt
      have hge2 : 2 ≤ (P j).card := by omega
      have hsub : P j ⊆ part j := Finset.filter_subset _ _
      have hsum_P : (2 : ℝ) / ((I.numTriples : ℝ) + 1) ≤ ∑ idx ∈ P j,
          threePartitionToSimplexDist I idx := by
        have hterm : ∀ idx ∈ P j, threePartitionToSimplexDist I idx =
            1 / ((I.numTriples : ℝ) + 1) := fun idx hidx ↦ by
          have hlt := (Finset.mem_filter.mp hidx).2
          simp [threePartitionToSimplexDist_apply, hlt]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hge2) (by positivity)
      have hle_q : ∑ idx ∈ P j, threePartitionToSimplexDist I idx ≤
          ∑ idx ∈ part j, threePartitionToSimplexDist I idx :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun idx _ _ ↦
          (mem_sortedPosSimplexSet_iff.mp hp).nonneg idx
      rw [← hq_sum j, hq_unif j] at hle_q
      have hle_div : (2 : ℝ) / ((I.numTriples : ℝ) + 1) ≤ 1 / (I.numTriples : ℝ) :=
        hsum_P.trans hle_q
      rw [div_le_div_iff₀ (by positivity) hmR] at hle_div
      have hm_le : (I.numTriples : ℝ) ≤ 1 := by linarith
      have hm_nat : I.numTriples ≤ 1 := by exact_mod_cast hm_le
      omega
    have hP_disj : ∀ j₁ j₂ : Fin I.numTriples, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) :=
      fun j₁ j₂ hne ↦ Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hpart.1 j₁ j₂ hne)
    have hP_union : Finset.univ.biUnion P =
        (Finset.univ : Finset (Fin (I.numTriples + I.items.length))).filter
          fun idx ↦ idx.1 < I.numTriples := by
      ext idx
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, P]
      constructor
      · rintro ⟨j, _, hlt⟩; exact hlt
      · intro hlt
        have hidx : idx ∈ Finset.univ.biUnion part := hpart.2 ▸ Finset.mem_univ idx
        rcases Finset.mem_biUnion.mp hidx with ⟨j, _, hj⟩
        exact ⟨j, hj, hlt⟩
    have hP_card_sum : ∑ j : Fin I.numTriples, (P j).card = I.numTriples := by
      rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hP_disj j₁ j₂ hne), hP_union]
      trans (Finset.univ : Finset (Fin I.numTriples)).card
      · refine Finset.card_bij (fun idx hidx ↦ ⟨idx.1, (Finset.mem_filter.mp hidx).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by injection h with h'; exact Fin.ext h')
          (fun i _ ↦ ⟨Fin.castAdd I.items.length i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp⟩, rfl⟩)
      · exact Finset.card_fin I.numTriples
    have hP_card_eq : ∀ j : Fin I.numTriples, (P j).card = 1 := by
      intro j
      by_contra hne
      have h0 : (P j).card = 0 := by have := hP_le_one j; omega
      have hle_sum : ∑ k : Fin I.numTriples, (P k).card ≤
          ∑ k ∈ Finset.univ.erase j, 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (P k).card) (Finset.mem_univ j),
          h0, zero_add]
        exact Finset.sum_le_sum fun k _ ↦ hP_le_one k
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_fin, smul_eq_mul, mul_one] at hle_sum
      omega
    let S : Fin I.numTriples → Finset (Fin I.items.length) := fun j ↦
      Finset.univ.filter fun i ↦ Fin.natAdd I.numTriples i ∈ part j
    have hS_disj : ∀ j₁ j₂ : Fin I.numTriples, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Finset.disjoint_left.mp (hpart.1 j₁ j₂ hne) hi₁ hi₂
    have hS_union : Finset.univ.biUnion S = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, S, iff_true]
      have hidx : Fin.natAdd I.numTriples i ∈ Finset.univ.biUnion part :=
        hpart.2 ▸ Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hidx with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let emb := natAddEmb I.numTriples I.items.length
    have hS_eq : ∀ j : Fin I.numTriples,
        2 * I.bound * (S j).card + ∑ i ∈ S j, I.items[i.1]'i.2 = 7 * I.bound := by
      intro j
      have hpart_split : part j = P j ∪ (S j).map emb := by
        ext idx
        simp only [Finset.mem_union, P, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
          true_and, S]
        constructor
        · intro hidx
          by_cases hlt : idx.1 < I.numTriples
          · exact Or.inl ⟨hidx, hlt⟩
          · refine Or.inr ⟨⟨idx.1 - I.numTriples, by have := idx.2; omega⟩, ?_, ?_⟩
            · have heq : Fin.natAdd I.numTriples ⟨idx.1 - I.numTriples, by have := idx.2; omega⟩ =
                  idx := Fin.ext (by simp only [Fin.val_natAdd]; omega)
              rwa [heq]
            · ext; simp only [emb, natAddEmb_apply, Fin.val_natAdd]; omega
        · rintro (⟨hidx, _⟩ | ⟨i, hi, rfl⟩)
          · exact hidx
          · exact hi
      have hdisj_ps : Disjoint (P j) ((S j).map emb) := by
        rw [Finset.disjoint_left]
        rintro idx hidx hmem
        rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩
        have hlt := (Finset.mem_filter.mp hidx).2
        simp only [emb, natAddEmb_apply, Fin.val_natAdd] at hlt
        omega
      have hq_split : 1 / (I.numTriples : ℝ) =
          (∑ idx ∈ P j, threePartitionToSimplexDist I idx) +
            ∑ i ∈ S j, threePartitionToSimplexDist I (Fin.natAdd I.numTriples i) := by
        rw [← hq_unif j, hq_sum j, hpart_split, Finset.sum_union hdisj_ps, Finset.sum_map]
        simp only [emb, natAddEmb_apply]
      have hP_sum : ∑ idx ∈ P j, threePartitionToSimplexDist I idx =
          1 / ((I.numTriples : ℝ) + 1) := by
        have hterm : ∀ idx ∈ P j, threePartitionToSimplexDist I idx =
            1 / ((I.numTriples : ℝ) + 1) := fun idx hidx ↦ by
          simp [threePartitionToSimplexDist_apply, (Finset.mem_filter.mp hidx).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hP_card_eq j, nsmul_eq_mul,
          Nat.cast_one, one_mul]
      have hS_sum : ∑ i ∈ S j, threePartitionToSimplexDist I (Fin.natAdd I.numTriples i) =
          ((∑ i ∈ S j, (I.items[i.1]'i.2 : ℝ)) + 2 * ((S j).card : ℝ) * (I.bound : ℝ)) /
            (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := by
        have hterm : ∀ i ∈ S j, threePartitionToSimplexDist I (Fin.natAdd I.numTriples i) =
            ((I.items[i.1]'i.2 : ℝ) + 2 * (I.bound : ℝ)) /
              (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := fun i _ ↦ by
          simp [threePartitionToSimplexDist_apply]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hP_sum, hS_sum] at hq_split
      have hTR : (0 : ℝ) < I.bound := Nat.cast_pos.mpr hT₀
      have hmul : (2 * (I.bound : ℝ) * ((S j).card : ℝ) +
          ∑ i ∈ S j, (I.items[i.1]'i.2 : ℝ)) = 7 * (I.bound : ℝ) := by
        have hdiff : ((∑ i ∈ S j, (I.items[i.1]'i.2 : ℝ)) +
            2 * ((S j).card : ℝ) * (I.bound : ℝ)) /
              (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) =
            1 / (I.numTriples : ℝ) - 1 / ((I.numTriples : ℝ) + 1) := by linarith
        have hdiff' : 1 / (I.numTriples : ℝ) - 1 / ((I.numTriples : ℝ) + 1) =
            (7 * (I.bound : ℝ)) /
              (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) := by
          field_simp; ring
        rw [hdiff'] at hdiff
        have hden_ne : (((I.numTriples : ℝ) + 1) * 7 * (I.numTriples : ℝ) * (I.bound : ℝ)) ≠ 0 := by
          positivity
        have hnum := (div_left_inj₀ hden_ne).mp hdiff
        linarith
      exact_mod_cast hmul
    have hS_le : ∀ j : Fin I.numTriples, (S j).card ≤ 3 := by
      intro j
      have h := hS_eq j
      have hle_mul : 2 * I.bound * (S j).card ≤ 7 * I.bound := by omega
      nlinarith
    have hS_sum_card : ∑ j : Fin I.numTriples, (S j).card = 3 * I.numTriples := by
      rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hS_disj j₁ j₂ hne), hS_union,
        Finset.card_fin, hI.1]
    have hS_card : ∀ j : Fin I.numTriples, (S j).card = 3 := by
      intro j
      by_contra hne
      have hlt : (S j).card ≤ 2 := by have := hS_le j; omega
      have hsum_le : ∑ k : Fin I.numTriples, (S k).card ≤
          2 + ∑ k ∈ Finset.univ.erase j, 3 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (S k).card) (Finset.mem_univ j)]
        exact Nat.add_le_add hlt (Finset.sum_le_sum fun k _ ↦ hS_le k)
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_fin, smul_eq_mul] at hsum_le
      omega
    refine (ThreePartitionInstance.hasThreePartition_iff_exists_finset_partition I).mpr
      ⟨S, fun {_ _} hne ↦ hS_disj _ _ hne, hS_union, fun j ↦ ⟨hS_card j, ?_⟩⟩
    have h := hS_eq j
    rw [hS_card j] at h
    omega

/-- **Theorem 1 (distribution form)**: for any well-formed sorted `I : ThreePartitionInstance`
with `0 < I.numTriples`, `I.HasThreePartition` holds iff `optDiv (threePartitionToSimplexDist I)
I.numTriples _ = logb 2 ((I.numTriples + 1) / I.numTriples)`. -/
theorem theorem1_dist_iff (I : ThreePartitionInstance) (hI : I.IsWellFormed)
    (hm₀ : 0 < I.numTriples) (hsort : I.items.Pairwise (· ≥ ·)) :
    I.HasThreePartition ↔
      optDiv (threePartitionToSimplexDist I) I.numTriples
          (Nat.le_add_right I.numTriples I.items.length) =
        Real.logb 2 (((I.numTriples : ℝ) + 1) / I.numTriples) :=
  ⟨optDiv_threePartitionToSimplexDist_of_hasThreePartition hI hm₀ hsort,
    hasThreePartition_of_optDiv_threePartitionToSimplexDist hI hm₀ hsort⟩

/-! ### Section 3: Total Decision-Language Reduction `threePartitionToSimplexAgg` -/

/-- Total polynomial-time reduction from `ThreePartitionInstance` to `SimplexAggInstance`: sorts
items non-increasingly with `descCountSort` and applies Eq. (3) on well-formed positive-dimension
inputs, mapping well-formed `numTriples = 0` inputs to `yesWitnessSimplexAgg` and malformed inputs
to `noWitnessSimplexAgg`. -/
def threePartitionToSimplexAgg (I : ThreePartitionInstance) : SimplexAggInstance :=
  if I.IsWellFormed then
    if 0 < I.numTriples then
      ⟨I.numTriples,
        List.replicate I.numTriples (7 * I.numTriples * I.bound) ++
          (descCountSort I.items).map (· + 2 * I.bound),
        I.numTriples + 1,
        I.numTriples⟩
    else
      yesWitnessSimplexAgg
  else
    noWitnessSimplexAgg

/-- Definitional unfolding of `threePartitionToSimplexAgg`. -/
lemma threePartitionToSimplexAgg_def (I : ThreePartitionInstance) :
    threePartitionToSimplexAgg I =
      (if I.IsWellFormed then
        if 0 < I.numTriples then
          ⟨I.numTriples,
            List.replicate I.numTriples (7 * I.numTriples * I.bound) ++
              (descCountSort I.items).map (· + 2 * I.bound),
            I.numTriples + 1,
            I.numTriples⟩
        else
          yesWitnessSimplexAgg
      else
        noWitnessSimplexAgg) := by rfl

/-- `threePartitionToSimplexAgg I` is always well-formed. -/
theorem threePartitionToSimplexAgg_isWellFormed (I : ThreePartitionInstance) :
    (threePartitionToSimplexAgg I).IsWellFormed := by
  rw [threePartitionToSimplexAgg_def]
  split_ifs with hI hm₀
  · have hT₀ : 0 < I.bound := bound_pos_of_isWellFormed hI hm₀
    have hperm := descCountSort_perm I.items
    have hsort := descCountSort_pairwise I.items
    rw [SimplexAggInstance.isWellFormed_iff]
    dsimp only
    refine ⟨hm₀, ?_, ?_, ?_, hm₀, Nat.le_succ _⟩
    · simp only [List.length_append, List.length_replicate, List.length_map, hperm.length_eq,
        hI.1]
      omega
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
      · exact hsort.map _ fun _ _ h ↦ Nat.add_le_add_right h _
      · intro x hx y hy
        rw [List.mem_replicate] at hx
        rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
        have hbnd := hI.2.1 a (hperm.mem_iff.mp ha)
        rw [hx.2]
        nlinarith
    · intro w hw
      simp only [List.mem_append, List.mem_replicate, List.mem_map] at hw
      rcases hw with ⟨_, rfl⟩ | ⟨a, _, rfl⟩
      · positivity
      · omega
  · exact yesWitnessSimplexAgg_isWellFormed
  · exact noWitnessSimplexAgg_isWellFormed

private lemma aggregationSet_eq_of_cast {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    {p₁ : Fin n₁ → ℝ} {p₂ : Fin n₂ → ℝ} (hp : ∀ i : Fin n₁, p₁ i = p₂ (Fin.cast h i)) :
    aggregationSet p₁ m = aggregationSet p₂ m := by
  subst h
  have hpeq : p₁ = p₂ := funext fun i ↦ hp i
  subst hpeq; rfl

private lemma klDivBase2_eq_of_cast {m n₁ n₂ : ℕ} (h : n₁ = n₂) (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    {q : Fin m → ℝ} {p₁ : Fin n₁ → ℝ} {p₂ : Fin n₂ → ℝ}
    (hp : ∀ i : Fin n₁, p₁ i = p₂ (Fin.cast h i)) :
    klDivBase2 hm₁ q p₁ = klDivBase2 hm₂ q p₂ := by
  subst h
  have hpeq : p₁ = p₂ := funext fun i ↦ hp i
  subst hpeq; rfl

private lemma list_sum_map_add_const (xs : List ℕ) (c : ℕ) :
    (xs.map (· + c)).sum = xs.sum + xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- **Theorem 1 (decision language reduction)**: `threePartitionToSimplexAgg` reduces
`threePartitionLanguage` to `simplexAggLanguage`. -/
theorem theorem1_iff (I : ThreePartitionInstance) :
    threePartitionToSimplexAgg I ∈ simplexAggLanguage ↔ I ∈ threePartitionLanguage := by
  by_cases hI : I.IsWellFormed
  · by_cases hm₀ : 0 < I.numTriples
    · let J : ThreePartitionInstance := ⟨I.numTriples, I.bound, descCountSort I.items⟩
      have hJ_wf : J.IsWellFormed := (descCountSort_isWellFormed_iff I).mpr hI
      have hJ_sort : J.items.Pairwise (· ≥ ·) := descCountSort_pairwise I.items
      let S : SimplexAggInstance :=
        ⟨J.numTriples,
          List.replicate J.numTriples (7 * J.numTriples * J.bound) ++
            J.items.map (· + 2 * J.bound),
          J.numTriples + 1,
          J.numTriples⟩
      have hagg_eq : threePartitionToSimplexAgg I = S := by
        rw [threePartitionToSimplexAgg_def, ite_eq_left_iff.mpr (fun h ↦ (h hI).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hm₀).elim)]
      have hwf_S : S.IsWellFormed := by
        rw [← hagg_eq]; exact threePartitionToSimplexAgg_isWellFormed I
      have hlen : S.weights.length = J.numTriples + J.items.length := by simp [S]
      have hsum_w : S.weights.sum = 7 * J.numTriples * (J.numTriples + 1) * J.bound := by
        simp only [S, List.sum_append, List.sum_replicate, smul_eq_mul, list_sum_map_add_const,
          hJ_wf.1, hJ_wf.2.2]
        ring
      have hdist : ∀ idx : Fin S.weights.length,
          S.dist idx = threePartitionToSimplexDist J (Fin.cast hlen idx) := by
        intro idx
        rw [SimplexAggInstance.dist_apply, threePartitionToSimplexDist_apply, hsum_w]
        have hT₀ : 0 < J.bound := bound_pos_of_isWellFormed hJ_wf hm₀
        have hmR : (0 : ℝ) < J.numTriples := Nat.cast_pos.mpr hm₀
        have hTR : (0 : ℝ) < J.bound := Nat.cast_pos.mpr hT₀
        simp only [Fin.val_cast]
        split_ifs with hlt
        · have hw_i : S.weights[idx.1]'idx.2 = 7 * J.numTriples * J.bound := by
            have hget : S.weights[idx.1]'idx.2 =
                (List.replicate J.numTriples (7 * J.numTriples * J.bound))[idx.1]'(by
                  rw [List.length_replicate]; exact hlt) :=
              List.getElem_append_left (by rw [List.length_replicate]; exact hlt)
            rw [hget, List.getElem_replicate]
          rw [hw_i]
          push_cast
          field_simp
        · have hge : (List.replicate J.numTriples (7 * J.numTriples * J.bound)).length ≤ idx.1 := by
            rw [List.length_replicate]; omega
          have hidx_lt : idx.1 < J.numTriples + J.items.length := hlen ▸ idx.2
          have hw_i : S.weights[idx.1]'idx.2 =
              J.items[idx.1 - J.numTriples]'(by omega) + 2 * J.bound := by
            have hget : S.weights[idx.1]'idx.2 =
                (J.items.map (· + 2 * J.bound))[idx.1 -
                  (List.replicate J.numTriples (7 * J.numTriples * J.bound)).length]'(by
                  rw [List.length_replicate, List.length_map]; omega) :=
              List.getElem_append_right hge
            simp only [List.length_replicate, List.getElem_map] at hget
            exact hget
          rw [hw_i]
          push_cast
          field_simp
      have hset_eq : aggregationSet S.dist J.numTriples =
          aggregationSet (threePartitionToSimplexDist J) J.numTriples :=
        aggregationSet_eq_of_cast hlen hdist
      have hlog_eq : Real.logb 2 ((S.boundNum : ℝ) / S.boundDen) =
          Real.logb 2 (((J.numTriples : ℝ) + 1) / J.numTriples) := by simp [S]
      rw [hagg_eq, mem_simplexAggLanguage_iff, SimplexAggInstance.hasAggWithin_iff,
        mem_threePartitionLanguage_iff, and_iff_right hI, ← descCountSort_hasThreePartition_iff I,
        theorem1_dist_iff J hJ_wf hm₀ hJ_sort]
      constructor
      · rintro ⟨hwf, q, hq, hkl⟩
        have hq' : q ∈ aggregationSet (threePartitionToSimplexDist J) J.numTriples := by
          rw [← hset_eq]; exact hq
        have hkl' : klDivBase2 (Nat.le_add_right J.numTriples J.items.length) q
            (threePartitionToSimplexDist J) ≤
            Real.logb 2 (((J.numTriples : ℝ) + 1) / J.numTriples) := by
          rw [← klDivBase2_eq_of_cast hlen hwf.targetDim_le
              (Nat.le_add_right J.numTriples J.items.length) hdist]
          exact hkl.trans_eq hlog_eq
        have hpJ := threePartitionToSimplexDist_mem_sortedPosSimplexSet hJ_wf hm₀ hJ_sort
        have hmJ : 0 < J.numTriples := hm₀
        have hopt_le := optDiv_le_of_mem (Nat.le_add_right J.numTriples J.items.length) hpJ hq'
        have hopt_ge := lowerBoundDist_le_optDiv hmJ
          (Nat.lt_add_of_pos_right (by rw [hJ_wf.1]; exact Nat.mul_pos (by decide) hmJ)) hpJ
        have hlb_eq := klDivBase2_lowerBoundDist hmJ
          (Nat.le_add_right J.numTriples J.items.length) hpJ
        have hmR : (0 : ℝ) < J.numTriples := Nat.cast_pos.mpr hmJ
        have hlog : -Real.logb 2 ((J.numTriples : ℝ) / ((J.numTriples : ℝ) + 1)) =
            Real.logb 2 (((J.numTriples : ℝ) + 1) / J.numTriples) := by
          rw [Real.logb_div hmR.ne' (by positivity), Real.logb_div (by positivity) hmR.ne']
          ring
        rw [prefixSum_threePartitionToSimplexDist J, hlog] at hlb_eq
        rw [hlb_eq] at hopt_ge
        exact le_antisymm (hopt_le.trans hkl') hopt_ge
      · intro hopt
        have hpJ := threePartitionToSimplexDist_mem_sortedPosSimplexSet hJ_wf hm₀ hJ_sort
        have hmJ : 0 < J.numTriples := hm₀
        obtain ⟨q, hq, hkl_eq⟩ := optDiv_attained hmJ
          (Nat.le_add_right J.numTriples J.items.length) hpJ
        rw [hopt] at hkl_eq
        refine ⟨hwf_S, q, ?_, ?_⟩
        · rw [hset_eq]; exact hq
        · rw [klDivBase2_eq_of_cast hlen hwf_S.targetDim_le
              (Nat.le_add_right J.numTriples J.items.length) hdist, hlog_eq]
          exact hkl_eq.le
    · have hm_zero : I.numTriples = 0 := Nat.eq_zero_of_not_pos hm₀
      have hlen_zero : I.items.length = 0 := by have := hI.1; omega
      have hleft : threePartitionToSimplexAgg I ∈ simplexAggLanguage := by
        rw [threePartitionToSimplexAgg_def, ite_eq_left_iff.mpr (fun h ↦ (h hI).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hm₀ h).elim)]
        exact yesWitnessSimplexAgg_mem
      have hright : I ∈ threePartitionLanguage := by
        refine mem_threePartitionLanguage_iff.mpr
          ⟨hI, ⟨fun i ↦ False.elim (by have := i.2; omega), fun j ↦ ?_⟩⟩
        exact absurd j.2 (by omega)
      exact iff_of_true hleft hright
  · have hleft : threePartitionToSimplexAgg I ∉ simplexAggLanguage := by
      rw [threePartitionToSimplexAgg_def, ite_eq_right_iff.mpr (fun h ↦ (hI h).elim)]
      exact noWitnessSimplexAgg_not_mem
    have hright : I ∉ threePartitionLanguage := fun hmem ↦
      hI (mem_threePartitionLanguage_iff.mp hmem).1
    exact iff_of_false hleft hright

end Papers.arxiv_2407_16352
