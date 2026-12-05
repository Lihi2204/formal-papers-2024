module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Donato, "Improved Asymptotic Runtime
   of Gotzmann's Decomposition", arXiv:2405.12886, https://arxiv.org/abs/2405.12886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12886.Defs
public import Papers.arxiv_2405_12886.MacaulayShadow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Final Lex-Segment Gotzmann Formula and Partition Stabilization

This module proves the Gotzmann polynomial recursion for final lex-segments
(`finalLexSegment_gotzmann`), strict lexicographic monotonicity of Gotzmann values
(`gotzmannNatVal_strictMono_lex`), and stabilization of lex-non-increasing sequences of Gotzmann
partitions (`exists_stabilizes_of_partitionLex_antitone`).
-/

public section

namespace Papers.arxiv_2405_12886

private theorem getD_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem getD_of_ge {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-! ## Final Lex-Segment Gotzmann Formula -/

/-- Natural-number evaluation of the Gotzmann sum for a list `lam` at `d`:
`∑_{i=0}^{|lam|-1} Nat.choose (d + lam[i] - (i + 1)) (lam[i] - 1)`. -/
def gotzmannNatVal (lam : List ℕ) (d : ℕ) : ℕ :=
  ∑ i : Fin lam.length, (d + lam.get i - (i.val + 1)).choose (lam.get i - 1)

/-- Sum formula for `gotzmannNatVal`. -/
theorem gotzmannNatVal_eq_sum (lam : List ℕ) (d : ℕ) :
    gotzmannNatVal lam d =
      ∑ i : Fin lam.length, (d + lam.get i - (i.val + 1)).choose (lam.get i - 1) := by
  rfl

/-- For `IsGotzmannPartition lam` and `lam.length ≤ d`, `gotzmannPoly lam` evaluated at `d`
equals `gotzmannNatVal lam d`. -/
theorem eval_gotzmannPoly_natCast_eq_gotzmannNatVal {lam : List ℕ} {d : ℕ}
    (hlam : IsGotzmannPartition lam) (hlen : lam.length ≤ d) :
    (gotzmannPoly lam).eval (d : ℚ) = (gotzmannNatVal lam d : ℚ) := by
  rw [gotzmannPoly_eq_sum, Polynomial.eval_finsetSum, gotzmannNatVal, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 1 ≤ lam.get i := ((isGotzmannPartition_iff lam).mp hlam).2 _ (List.get_mem _ _)
  exact eval_gotzmannTerm_natCast hpos (by omega)

/-- Exact complement shadow of a set `M ⊆ monomSet m d` in degree `d + 1`:
all degree-`(d + 1)` monomials not lying in `upperShadow (monomSet m d \ M)`. -/
noncomputable def finalShadowComplement (m d : ℕ) (M : Finset (Fin m →₀ ℕ)) :
    Finset (Fin m →₀ ℕ) :=
  monomSet m (d + 1) \ upperShadow (monomSet m d \ M)

/-- Cardinality of the complement shadow of `monomSet m d \ L` for `L ⊆ monomSet m d`. -/
theorem card_finalShadowComplement_sdiff {m d : ℕ} {L : Finset (Fin m →₀ ℕ)}
    (hL : L ⊆ monomSet m d) :
    (finalShadowComplement m d (monomSet m d \ L)).card =
      (monomSet m (d + 1)).card - (upperShadow L).card := by
  rw [finalShadowComplement, Finset.sdiff_sdiff_eq_self hL,
    Finset.card_sdiff_of_subset (upperShadow_subset_monomSet hL)]

/-- Splitting `gotzmannNatVal` over `List.replicate t a ++ b` under `t ≤ d`. -/
theorem gotzmannNatVal_replicate_append_of_le {t a d : ℕ} (htd : t ≤ d) (b : List ℕ) :
    gotzmannNatVal (List.replicate t a ++ b) d =
      (∑ j ∈ Finset.range t, (d + a - (j + 1)).choose (a - 1)) +
        gotzmannNatVal b (d - t) := by
  unfold gotzmannNatVal
  have hlen : (List.replicate t a ++ b).length = t + b.length := by simp
  rw [show (∑ i : Fin (List.replicate t a ++ b).length,
      (d + (List.replicate t a ++ b).get i - (i.val + 1)).choose
        ((List.replicate t a ++ b).get i - 1)) =
      ∑ i : Fin (t + b.length),
        (d + (List.replicate t a ++ b).get (Fin.cast hlen.symm i) - (i.val + 1)).choose
          ((List.replicate t a ++ b).get (Fin.cast hlen.symm i) - 1) from
    Fintype.sum_equiv (finCongr hlen) _ _ (fun i ↦ by simp)]
  rw [Fin.sum_univ_add]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (d + a - (j + 1)).choose (a - 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < (List.replicate t a).length := by simp
    have hget :
        (List.replicate t a ++ b).get (Fin.cast hlen.symm (Fin.castAdd b.length i)) = a := by
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd, List.getElem_append_left hi,
        List.getElem_replicate]
    simp only [hget, Fin.val_castAdd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (List.replicate t a).length ≤ t + j.val := by simp
    have hget : (List.replicate t a ++ b).get (Fin.cast hlen.symm (Fin.natAdd t j)) = b.get j := by
      simp only [List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd, List.getElem_append_right hj,
        List.length_replicate, add_tsub_cancel_left]
    simp only [hget, Fin.val_natAdd]
    congr 1
    omega

/-- **Final Lex-Segment Gotzmann Representation**:
for any `n, d : ℕ` and `h < (monomSet (n + 1) d).card`, let `M` be the final lex-segment of size `h`
(complement of `initialLexSegment (n + 1) d ((monomSet (n + 1) d).card - h)`).
Then there exists a Gotzmann partition `b` with `IsGotzmannPartitionLe n b` and `b.length ≤ d`
such that `h = gotzmannNatVal b d` and
`(finalShadowComplement (n + 1) d M).card = gotzmannNatVal b (d + 1)`. -/
theorem finalLexSegment_gotzmann (n : ℕ) :
    ∀ (d h : ℕ), h < (monomSet (n + 1) d).card →
      ∃ b : List ℕ, IsGotzmannPartitionLe n b ∧ b.length ≤ d ∧
        h = gotzmannNatVal b d ∧
        (finalShadowComplement (n + 1) d
          (monomSet (n + 1) d \
            initialLexSegment (n + 1) d ((monomSet (n + 1) d).card - h))).card =
          gotzmannNatVal b (d + 1) := by
  induction n with
  | zero =>
    intro d h hlt
    have hcard : (monomSet (0 + 1) d).card = 1 := by
      rw [card_monomSet_succ]; simp
    have hh0 : h = 0 := by omega
    subst hh0
    refine ⟨[], isGotzmannPartitionLe_nil 0, Nat.zero_le d, by simp [gotzmannNatVal], ?_⟩
    have hL_sub : initialLexSegment 1 d (monomSet 1 d).card ⊆ monomSet 1 d :=
      ((isInitialLexSegment_iff 1 d _).mp (isInitialLexSegment_initialLexSegment 1 d _)).1
    have hL : initialLexSegment 1 d (monomSet 1 d).card = monomSet 1 d :=
      Finset.eq_of_subset_of_card_le hL_sub (by rw [card_initialLexSegment le_rfl])
    have hM : monomSet 1 d \ initialLexSegment 1 d ((monomSet 1 d).card - 0) = ∅ := by
      simp [hL]
    rw [show 0 + 1 = 1 from rfl, hM, finalShadowComplement, Finset.sdiff_empty]
    have hsh : upperShadow (monomSet 1 d) = monomSet 1 (d + 1) := by
      refine Finset.eq_of_subset_of_card_le (upperShadow_subset_monomSet Finset.Subset.rfl) ?_
      rw [card_monomSet_succ, Nat.choose_zero_right]
      have hne : (monomSet 1 d).Nonempty :=
        Finset.card_pos.mp (by rw [show (1 : ℕ) = 0 + 1 from rfl, hcard]; omega)
      rcases hne with ⟨α, hα⟩
      exact Finset.card_pos.mpr ⟨α + Finsupp.single 0 1, mem_upperShadow_iff.mpr ⟨α, hα, 0, rfl⟩⟩
    simp [hsh, gotzmannNatVal]
  | succ n ih =>
    intro d h hlt
    set N := n + 2
    set L := initialLexSegment N d ((monomSet N d).card - h)
    set M := monomSet N d \ L
    have hL_seg := (isInitialLexSegment_iff N d L).mp (isInitialLexSegment_initialLexSegment N d _)
    have hL_sub : L ⊆ monomSet N d := hL_seg.1
    have hM_card : M.card = h := by
      rw [Finset.card_sdiff_of_subset hL_sub, card_initialLexSegment (Nat.sub_le _ _)]
      omega
    have hM_sub : M ⊆ monomSet N d := Finset.sdiff_subset
    have hL_eq : monomSet N d \ M = L := Finset.sdiff_sdiff_eq_self hL_sub
    have hslice_L_seg : ∀ j ≤ d, IsInitialLexSegment (n + 1) (d - j) (sliceAt 0 j L) := by
      intro j hj
      rw [isInitialLexSegment_iff]
      refine ⟨sliceAt_subset_monomSet hL_sub, fun α hα β hβ hlt' ↦ ?_⟩
      rw [mem_sliceAt_iff] at hα ⊢
      exact hL_seg.2 _ hα _ (insertCoord_mem_monomSet_iff.mpr ⟨hj, hβ⟩)
        (insertCoord_monomLexLt_iff.mpr hlt')
    have hslice_L_up : ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ ≤ d →
        (sliceAt 0 j₁ L).Nonempty → sliceAt 0 j₂ L = monomSet (n + 1) (d - j₂) := by
      intro j₁ j₂ hlt_j hj₂ ⟨α, hα⟩
      refine Finset.Subset.antisymm (sliceAt_subset_monomSet hL_sub) fun β hβ ↦ ?_
      rw [mem_sliceAt_iff] at hα ⊢
      refine hL_seg.2 _ hα _ (insertCoord_mem_monomSet_iff.mpr ⟨hj₂, hβ⟩) ?_
      exact ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), by simpa using hlt_j⟩
    have hL_ne : L.Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [card_initialLexSegment (Nat.sub_le _ _)]
      omega
    let S_ne : Finset ℕ := (Finset.range (d + 1)).filter fun j ↦ (sliceAt 0 j L).Nonempty
    have hS_ne : S_ne.Nonempty := by
      rcases hL_ne with ⟨α, hα⟩
      have hα0 : α 0 ≤ d := by
        have hsum : ∑ i : Fin N, α i = d := mem_monomSet_iff.mp (hL_sub hα)
        exact (Finset.single_le_sum (f := fun i : Fin N ↦ α i)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hsum.le
      refine ⟨α 0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      exact ⟨dropCoord 0 α, by rw [mem_sliceAt_iff, insertCoord_dropCoord]; exact hα⟩
    let t : ℕ := S_ne.min' hS_ne
    have ht_mem : t ∈ S_ne := Finset.min'_mem S_ne hS_ne
    have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
    have ht_ne : (sliceAt 0 t L).Nonempty := (Finset.mem_filter.mp ht_mem).2
    have hlt_empty : ∀ j < t, sliceAt 0 j L = ∅ := by
      intro j hj
      by_contra hne'
      have hj_mem : j ∈ S_ne := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.nonempty_iff_ne_empty.mpr hne'⟩
      exact not_le_of_gt hj (Finset.min'_le S_ne j hj_mem)
    have hgt_full : ∀ j : ℕ, t < j → j ≤ d → sliceAt 0 j L = monomSet (n + 1) (d - j) :=
      fun j hj hjd ↦ hslice_L_up t j hj hjd ht_ne
    set L' := sliceAt 0 t L
    have hL'_sub : L' ⊆ monomSet (n + 1) (d - t) := sliceAt_subset_monomSet hL_sub
    have hL'_eq : L' = initialLexSegment (n + 1) (d - t) L'.card :=
      eq_initialLexSegment_of_isInitialLexSegment (hslice_L_seg t ht_le)
    set h' := (monomSet (n + 1) (d - t)).card - L'.card
    have hh'_lt : h' < (monomSet (n + 1) (d - t)).card := by
      have hpos : 0 < L'.card := ht_ne.card_pos
      have hle := Finset.card_le_card hL'_sub
      omega
    obtain ⟨b', hb'_le, hb'_len, hh'_eq, hsh'_eq⟩ := ih (d - t) h' hh'_lt
    have hL'_eq' :
        initialLexSegment (n + 1) (d - t) ((monomSet (n + 1) (d - t)).card - h') = L' := by
      have hcard_eq : (monomSet (n + 1) (d - t)).card - h' = L'.card := by
        have := Finset.card_le_card hL'_sub; omega
      rw [hcard_eq, ← hL'_eq]
    let b : List ℕ := List.replicate t (n + 1) ++ b'
    have hb'_le' := (isGotzmannPartitionLe_iff n b').mp hb'_le
    have hb'_g := (isGotzmannPartition_iff b').mp hb'_le'.1
    have hb_le : IsGotzmannPartitionLe (n + 1) b := by
      rw [isGotzmannPartitionLe_iff, isGotzmannPartition_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hb'_g.1, fun x hx y hy ↦ ?_⟩
        rw [List.eq_of_mem_replicate hx]
        exact (hb'_le'.2 y hy).trans (Nat.le_succ n)
      · intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · rw [List.eq_of_mem_replicate hx₁]; omega
        · exact hb'_g.2 x hx₂
      · intro x hx
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · rw [List.eq_of_mem_replicate hx₁]
        · exact (hb'_le'.2 x hx₂).trans (Nat.le_succ n)
    have hb_len : b.length ≤ d := by
      simp only [b, List.length_append, List.length_replicate]; omega
    have hslice_M : ∀ j ≤ d, sliceAt 0 j M = monomSet (n + 1) (d - j) \ sliceAt 0 j L := by
      intro j hj
      ext β
      simp only [Finset.mem_sdiff, mem_sliceAt_iff, M]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(insertCoord_mem_monomSet_iff.mp h1).2, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨insertCoord_mem_monomSet_iff.mpr ⟨hj, h1⟩, h2⟩
    have hh_eq : h = gotzmannNatVal b d := by
      rw [← hM_card, card_eq_sum_sliceAt 0 hM_sub, gotzmannNatVal_replicate_append_of_le ht_le]
      rw [← hh'_eq]
      have hsplit : ∑ j ∈ Finset.range (d + 1), (sliceAt 0 j M).card =
          (∑ j ∈ Finset.range t, (sliceAt 0 j M).card) + (sliceAt 0 t M).card +
            ∑ j ∈ Finset.Icc (t + 1) d, (sliceAt 0 j M).card := by
        have h1 : Finset.range (d + 1) =
            Finset.range t ∪ ({t} ∪ Finset.Icc (t + 1) d) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Icc]; omega
        have hd1 : Disjoint ({t} : Finset ℕ) (Finset.Icc (t + 1) d) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hd2 : Disjoint (Finset.range t) ({t} ∪ Finset.Icc (t + 1) d) := by
          rw [Finset.disjoint_left]
          intro j hj hju
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hju
          omega
        rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        omega
      rw [hsplit]
      have htail0 : ∑ j ∈ Finset.Icc (t + 1) d, (sliceAt 0 j M).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [hslice_M j hj.2, hgt_full j (by omega) hj.2, Finset.sdiff_self, Finset.card_empty]
      have ht_card : (sliceAt 0 t M).card = h' := by
        rw [hslice_M t ht_le, Finset.card_sdiff_of_subset hL'_sub]
      have hpref : ∑ j ∈ Finset.range t, (sliceAt 0 j M).card =
          ∑ j ∈ Finset.range t, (d + (n + 1) - (j + 1)).choose (n + 1 - 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j < t := Finset.mem_range.mp hj
        rw [hslice_M j (by omega), hlt_empty j hjt, Finset.sdiff_empty, card_monomSet_succ]
        congr 1; omega
      rw [hpref, ht_card, htail0, add_zero]
    have hsh_eq : (finalShadowComplement N d M).card = gotzmannNatVal b (d + 1) := by
      rw [finalShadowComplement, hL_eq]
      set F := monomSet N (d + 1) \ upperShadow L
      have hF_sub : F ⊆ monomSet N (d + 1) := Finset.sdiff_subset
      have hslice_F : ∀ j ≤ d + 1,
          sliceAt 0 j F = monomSet (n + 1) (d + 1 - j) \ sliceAt 0 j (upperShadow L) := by
        intro j hj
        ext β
        simp only [Finset.mem_sdiff, mem_sliceAt_iff, F]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨(insertCoord_mem_monomSet_iff.mp h1).2, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨insertCoord_mem_monomSet_iff.mpr ⟨hj, h1⟩, h2⟩
      rw [card_eq_sum_sliceAt 0 hF_sub,
        gotzmannNatVal_replicate_append_of_le (by omega : t ≤ d + 1)]
      have hsplit : ∑ j ∈ Finset.range (d + 2), (sliceAt 0 j F).card =
          (∑ j ∈ Finset.range t, (sliceAt 0 j F).card) + (sliceAt 0 t F).card +
            ∑ j ∈ Finset.Icc (t + 1) (d + 1), (sliceAt 0 j F).card := by
        have h1 : Finset.range (d + 2) =
            Finset.range t ∪ ({t} ∪ Finset.Icc (t + 1) (d + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Icc]; omega
        have hd1 : Disjoint ({t} : Finset ℕ) (Finset.Icc (t + 1) (d + 1)) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hd2 : Disjoint (Finset.range t) ({t} ∪ Finset.Icc (t + 1) (d + 1)) := by
          rw [Finset.disjoint_left]
          intro j hj hju
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hju
          omega
        rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        omega
      rw [hsplit]
      have hpref : ∑ j ∈ Finset.range t, (sliceAt 0 j F).card =
          ∑ j ∈ Finset.range t, (d + 1 + (n + 1) - (j + 1)).choose (n + 1 - 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j < t := Finset.mem_range.mp hj
        rw [hslice_F j (by omega), sliceAt_upperShadow 0 j L]
        have hempty : (if j = 0 then upperShadow (sliceAt 0 0 L)
            else upperShadow (sliceAt 0 j L) ∪ sliceAt 0 (j - 1) L) = ∅ := by
          split_ifs with hj0
          · subst hj0; simp [hlt_empty 0 hjt]
          · simp [hlt_empty j hjt, hlt_empty (j - 1) (by omega)]
        rw [hempty, Finset.sdiff_empty, card_monomSet_succ]
        congr 1; omega
      have ht_card : (sliceAt 0 t F).card = gotzmannNatVal b' (d + 1 - t) := by
        have hL'_init_sub : initialLexSegment (n + 1) (d - t)
            ((monomSet (n + 1) (d - t)).card - h') ⊆ monomSet (n + 1) (d - t) :=
          ((isInitialLexSegment_iff _ _ _).mp
            (isInitialLexSegment_initialLexSegment _ _ _)).1
        rw [show d + 1 - t = d - t + 1 by omega, ← hsh'_eq, finalShadowComplement,
          Finset.sdiff_sdiff_eq_self hL'_init_sub, hL'_eq']
        rw [hslice_F t (by omega), sliceAt_upperShadow 0 t L]
        have hsh_t : (if t = 0 then upperShadow (sliceAt 0 0 L)
            else upperShadow (sliceAt 0 t L) ∪ sliceAt 0 (t - 1) L) = upperShadow L' := by
          split_ifs with ht0
          · simp only [L', ht0]
          · rw [hlt_empty (t - 1) (by omega), Finset.union_empty]
        rw [hsh_t, show d + 1 - t = d - t + 1 by omega]
      have htail0 : ∑ j ∈ Finset.Icc (t + 1) (d + 1), (sliceAt 0 j F).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [hslice_F j hj.2, sliceAt_upperShadow 0 j L]
        have hj0 : j ≠ 0 := by omega
        simp only [hj0, ↓reduceIte]
        have hfull : upperShadow (sliceAt 0 j L) ∪ sliceAt 0 (j - 1) L =
            monomSet (n + 1) (d + 1 - j) := by
          refine Finset.Subset.antisymm ?_ ?_
          · refine Finset.union_subset ?_ ?_
            · by_cases hjd : j ≤ d
              · have h1 := upperShadow_subset_monomSet
                  (sliceAt_subset_monomSet (k := 0) (j := j) hL_sub)
                rwa [show d - j + 1 = d + 1 - j by omega] at h1
              · have hjeq : j = d + 1 := by omega
                subst hjeq
                have hemp : sliceAt 0 (d + 1) L = ∅ := by
                  ext β; simp only [mem_sliceAt_iff, Finset.notMem_empty, iff_false]
                  intro hmem
                  have := (insertCoord_mem_monomSet_iff.mp (hL_sub hmem)).1; omega
                simp [hemp]
            · have := sliceAt_subset_monomSet (k := 0) (j := j - 1) hL_sub
              rwa [show d - (j - 1) = d + 1 - j by omega] at this
          · by_cases hjt1 : j = t + 1
            · subst hjt1
              by_cases htd : t + 1 ≤ d
              · intro β hβ
                have hfull' : sliceAt 0 (t + 1) L = monomSet (n + 1) (d - (t + 1)) :=
                  hgt_full (t + 1) (Nat.lt_succ_self t) htd
                have hβ_sum : ∑ i : Fin (n + 1), β i = d + 1 - (t + 1) := mem_monomSet_iff.mp hβ
                have hex_i : ∃ i : Fin (n + 1), 0 < β i := by
                  by_contra hall
                  push Not at hall
                  have : ∑ i : Fin (n + 1), β i = 0 :=
                    Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
                  omega
                rcases hex_i with ⟨i, hi⟩
                refine Finset.mem_union_left _ (mem_upperShadow_iff.mpr ?_)
                let γ : Fin (n + 1) →₀ ℕ := β - Finsupp.single i 1
                have hγβ : γ + Finsupp.single i 1 = β := by
                  ext r
                  by_cases hr : r = i
                  · subst hr; simp [γ]; omega
                  · simp [γ, Finsupp.single_eq_of_ne hr]
                have hγ_mem : γ ∈ monomSet (n + 1) (d - (t + 1)) := by
                  rw [mem_monomSet_iff]
                  have h1 := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ ∑ r : Fin (n + 1), f r) hγβ
                  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
                    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
                  omega
                exact ⟨γ, hfull'.symm ▸ hγ_mem, i, hγβ⟩
              · have htd_eq : t = d := by omega
                have hdt0 : d - t = 0 := by omega
                have hL'_full : L' = monomSet (n + 1) 0 := by
                  have hcard0 : (monomSet (n + 1) 0).card = 1 := by
                    rw [card_monomSet_succ]; simp
                  have hsub0 : L' ⊆ monomSet (n + 1) 0 := by rwa [hdt0] at hL'_sub
                  exact Finset.eq_of_subset_of_card_le hsub0 (by rw [hcard0]; exact ht_ne.card_pos)
                refine Finset.Subset.trans ?_ Finset.subset_union_right
                rw [Nat.add_sub_cancel, show d + 1 - (t + 1) = 0 by omega, ← hL'_full]
            · have hfull' : sliceAt 0 (j - 1) L = monomSet (n + 1) (d - (j - 1)) :=
                hgt_full (j - 1) (by omega) (by omega)
              rw [show d + 1 - j = d - (j - 1) by omega, ← hfull']
              exact Finset.subset_union_right
        rw [hfull, Finset.sdiff_self, Finset.card_empty]
      rw [hpref, ht_card, htail0, add_zero]
    exact ⟨b, hb_le, hb_len, hh_eq, hsh_eq⟩

/-! ## Strict Lex-Monotonicity and Well-Foundedness on Gotzmann Partitions -/

/-- Strict lexicographic order on integer partitions (padding shorter lists with `0`). -/
def partitionLexLt (b₁ b₂ : List ℕ) : Prop :=
  ∃ i : ℕ, (∀ j < i, b₁.getD j 0 = b₂.getD j 0) ∧ b₁.getD i 0 < b₂.getD i 0

/-- Irreflexivity of `partitionLexLt`. -/
theorem partitionLexLt_irrefl (b : List ℕ) : ¬ partitionLexLt b b := by
  rintro ⟨i, _, hlt⟩; exact Nat.lt_irrefl _ hlt

/-- Asymmetry of `partitionLexLt`. -/
theorem partitionLexLt_asymm {b₁ b₂ : List ℕ} (h : partitionLexLt b₁ b₂) :
    ¬ partitionLexLt b₂ b₁ := by
  rintro ⟨i₁, heq₁, hlt₁⟩
  rcases h with ⟨i₂, heq₂, hlt₂⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := heq₂ i₁ hlt; omega
  · omega
  · have := heq₁ i₂ hgt; omega

/-- Trichotomy of `partitionLexLt` on valid Gotzmann partitions. -/
theorem partitionLexLt_trichotomy {b₁ b₂ : List ℕ}
    (hb₁ : IsGotzmannPartition b₁) (hb₂ : IsGotzmannPartition b₂) :
    partitionLexLt b₁ b₂ ∨ b₁ = b₂ ∨ partitionLexLt b₂ b₁ := by
  have hb₁' := (isGotzmannPartition_iff b₁).mp hb₁
  have hb₂' := (isGotzmannPartition_iff b₂).mp hb₂
  by_cases h : ∀ i : ℕ, b₁.getD i 0 = b₂.getD i 0
  · right; left
    have hlen : b₁.length = b₂.length := by
      rcases lt_trichotomy b₁.length b₂.length with hlt | heq | hgt
      · exfalso
        have hi := h b₁.length
        rw [getD_of_ge le_rfl, getD_of_lt hlt] at hi
        have hpos := hb₂'.2 b₂[b₁.length] (List.getElem_mem hlt)
        omega
      · exact heq
      · exfalso
        have hi := h b₂.length
        rw [getD_of_ge le_rfl, getD_of_lt hgt] at hi
        have hpos := hb₁'.2 b₁[b₂.length] (List.getElem_mem hgt)
        omega
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have := h i
    rwa [getD_of_lt hi₁, getD_of_lt hi₂] at this
  · push Not at h
    classical
    let i₀ : ℕ := Nat.find h
    have hi₀_ne : b₁.getD i₀ 0 ≠ b₂.getD i₀ 0 := Nat.find_spec h
    have hi₀_eq : ∀ j < i₀, b₁.getD j 0 = b₂.getD j 0 := fun j hj ↦
      by_contra fun hne ↦ Nat.find_min h hj hne
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl ⟨i₀, hi₀_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨i₀, fun j hj ↦ (hi₀_eq j hj).symm, hgt⟩)

/-- Hockey-stick sum of binomial coefficients:
`∑_{j=0}^{m} choose (c + j) c = choose (c + m + 1) (c + 1)`. -/
private theorem sum_range_choose_add (c m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (c + j).choose c = (c + m + 1).choose (c + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show c + (m + 1) + 1 = (c + m + 1) + 1 by omega,
      Nat.choose_succ_succ (c + m + 1) c, add_comm, ← add_assoc]

/-- Helper: `gotzmannNatVal` tail sum bounded by a single larger binomial coefficient. -/
private theorem gotzmannNatVal_tail_lt {d i₀ c : ℕ} {b : List ℕ}
    (hb : IsGotzmannPartition b) (hlen : b.length ≤ d)
    (hi₀ : i₀ < d) (hc : b.getD i₀ 0 < c) :
    ∑ i ∈ (Finset.univ : Finset (Fin b.length)).filter (fun i ↦ i₀ ≤ i.val),
        (d + b.get i - (i.val + 1)).choose (b.get i - 1) <
      (d + c - (i₀ + 1)).choose (c - 1) := by
  have hb' := (isGotzmannPartition_iff b).mp hb
  have hc_pos : 1 ≤ c := by omega
  by_cases hlen_le : b.length ≤ i₀
  · have hemp : (Finset.univ.filter fun i : Fin b.length ↦ i₀ ≤ i.val) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty]
    exact Nat.choose_pos (by omega)
  · have hmem : i₀ < b.length := by omega
    have hb_i₀_pos : 1 ≤ b.getD i₀ 0 := by
      rw [getD_of_lt hmem]
      exact hb'.2 _ (List.getElem_mem hmem)
    set c' := c - 1
    have hc'_pos : 1 ≤ c' := by omega
    have hb_le_c' : ∀ i : Fin b.length, i₀ ≤ i.val → b.get i ≤ c' := by
      intro i hi
      rcases eq_or_lt_of_le hi with hEq | hlt
      · have : b.get i = b.getD i₀ 0 := by
          rw [getD_of_lt hmem, List.get_eq_getElem]; congr 1; exact hEq.symm
        omega
      · have hpw := List.pairwise_iff_getElem.mp hb'.1 i₀ i.val hmem i.isLt hlt
        have : b[i₀] = b.getD i₀ 0 := (getD_of_lt hmem).symm
        simp only [List.get_eq_getElem]
        omega
    have hterm_le : ∀ i : Fin b.length, i₀ ≤ i.val →
        (d + b.get i - (i.val + 1)).choose (b.get i - 1) ≤
          (d + c' - (i.val + 1)).choose (c' - 1) := by
      intro i hi
      have hi_lt : i.val < d := lt_of_lt_of_le i.isLt hlen
      have ha_pos : 1 ≤ b.get i := hb'.2 _ (List.get_mem _ _)
      have ha_le : b.get i ≤ c' := hb_le_c' i hi
      have hsymm : ∀ a : ℕ, 1 ≤ a →
          (d + a - (i.val + 1)).choose (a - 1) = (d + a - (i.val + 1)).choose (d - i.val) := by
        intro a ha
        rw [← Nat.choose_symm (show a - 1 ≤ d + a - (i.val + 1) by omega)]
        congr 1; omega
      rw [hsymm (b.get i) ha_pos, hsymm c' hc'_pos]
      exact Nat.choose_le_choose _ (by omega)
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin b.length)).filter (fun i ↦ i₀ ≤ i.val),
          (d + b.get i - (i.val + 1)).choose (b.get i - 1)
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin b.length)).filter (fun i ↦ i₀ ≤ i.val),
              (d + c' - (i.val + 1)).choose (c' - 1) :=
            Finset.sum_le_sum fun i hi ↦ hterm_le i (Finset.mem_filter.mp hi).2
      _ ≤ ∑ j ∈ Finset.Ico i₀ d, (d + c' - (j + 1)).choose (c' - 1) := by
            have hinj : (Finset.univ.filter fun i : Fin b.length ↦ i₀ ≤ i.val).image Fin.val ⊆
                Finset.Ico i₀ d := by
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
              rw [Finset.mem_Ico]
              exact ⟨(Finset.mem_filter.mp hi).2, lt_of_lt_of_le i.isLt hlen⟩
            rw [← Finset.sum_image (f := fun j ↦ (d + c' - (j + 1)).choose (c' - 1))
              (fun _ _ _ _ h ↦ Fin.ext h)]
            exact Finset.sum_le_sum_of_subset hinj
      _ = ∑ k ∈ Finset.range (d - i₀), (c' - 1 + (k + 1)).choose (c' - 1) := by
            refine Finset.sum_bij (fun j _ ↦ d - 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨d - 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
      _ < ∑ k ∈ Finset.range (d - i₀ + 1), (c' - 1 + k).choose (c' - 1) := by
            rw [Finset.sum_range_succ', Nat.add_zero, Nat.choose_self]
            omega
      _ = (d + c - (i₀ + 1)).choose (c - 1) := by
            rw [sum_range_choose_add (c' - 1) (d - i₀)]
            congr 1 <;> omega

/-- **Strict lex-monotonicity of Gotzmann values**: for valid Gotzmann partitions `b₁, b₂` of
length `≤ d`, `partitionLexLt b₁ b₂ → gotzmannNatVal b₁ d < gotzmannNatVal b₂ d`. -/
theorem gotzmannNatVal_strictMono_lex {d : ℕ} {b₁ b₂ : List ℕ}
    (hb₁ : IsGotzmannPartition b₁) (hb₂ : IsGotzmannPartition b₂)
    (hlen₁ : b₁.length ≤ d) (hlen₂ : b₂.length ≤ d)
    (hlt : partitionLexLt b₁ b₂) :
    gotzmannNatVal b₁ d < gotzmannNatVal b₂ d := by
  have hb₂' := (isGotzmannPartition_iff b₂).mp hb₂
  rcases hlt with ⟨i₀, heq, hlt_i₀⟩
  have hi₀_lt_b₂ : i₀ < b₂.length := by
    by_contra hge
    rw [getD_of_ge (Nat.le_of_not_lt hge)] at hlt_i₀
    omega
  have hi₀_lt_d : i₀ < d := lt_of_lt_of_le hi₀_lt_b₂ hlen₂
  have hsplit : ∀ b : List ℕ,
      gotzmannNatVal b d =
        (∑ i ∈ (Finset.univ : Finset (Fin b.length)).filter (fun i ↦ i.val < i₀),
          (d + b.get i - (i.val + 1)).choose (b.get i - 1)) +
        (∑ i ∈ (Finset.univ : Finset (Fin b.length)).filter (fun i ↦ i₀ ≤ i.val),
          (d + b.get i - (i.val + 1)).choose (b.get i - 1)) := by
    intro b
    unfold gotzmannNatVal
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin b.length ↦ i.val < i₀)]
    congr 2
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hsplit b₁, hsplit b₂]
  have hpref :
      (∑ i ∈ (Finset.univ : Finset (Fin b₁.length)).filter (fun i ↦ i.val < i₀),
          (d + b₁.get i - (i.val + 1)).choose (b₁.get i - 1)) =
      (∑ i ∈ (Finset.univ : Finset (Fin b₂.length)).filter (fun i ↦ i.val < i₀),
          (d + b₂.get i - (i.val + 1)).choose (b₂.get i - 1)) := by
    have hi₀_le_b₁ : i₀ ≤ b₁.length := by
      by_contra hlt'
      have h1 := heq b₁.length (Nat.lt_of_not_ge hlt')
      rw [getD_of_ge le_rfl,
        getD_of_lt (lt_trans (Nat.lt_of_not_ge hlt') hi₀_lt_b₂)] at h1
      have hpos := hb₂'.2 _ (List.getElem_mem (lt_trans (Nat.lt_of_not_ge hlt') hi₀_lt_b₂))
      omega
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, lt_trans (Finset.mem_filter.mp hi).2 hi₀_lt_b₂⟩)
      ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (fun x : Fin b₂.length ↦ x.val) h)
    · intro j hj
      have hjlt : j.val < i₀ := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, lt_of_lt_of_le hjlt hi₀_le_b₁⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, Fin.ext rfl⟩
    · intro i hi
      have hilt : i.val < i₀ := (Finset.mem_filter.mp hi).2
      have hget : b₁.get i = b₂.get ⟨i.val, lt_trans hilt hi₀_lt_b₂⟩ := by
        have h := heq i.val hilt
        rw [getD_of_lt i.isLt, getD_of_lt (lt_trans hilt hi₀_lt_b₂)] at h
        simpa [List.get_eq_getElem] using h
      simp only [hget]
  rw [hpref]
  refine Nat.add_lt_add_left ?_ _
  have htail₁ := gotzmannNatVal_tail_lt hb₁ hlen₁ hi₀_lt_d
    (c := b₂.get ⟨i₀, hi₀_lt_b₂⟩) (by
      rw [getD_of_lt hi₀_lt_b₂] at hlt_i₀
      simpa [List.get_eq_getElem] using hlt_i₀)
  have hsingle : (d + b₂.get ⟨i₀, hi₀_lt_b₂⟩ - (i₀ + 1)).choose (b₂.get ⟨i₀, hi₀_lt_b₂⟩ - 1) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin b₂.length)).filter (fun i ↦ i₀ ≤ i.val),
        (d + b₂.get i - (i.val + 1)).choose (b₂.get i - 1) :=
    Finset.single_le_sum (f := fun i : Fin b₂.length ↦
      (d + b₂.get i - (i.val + 1)).choose (b₂.get i - 1))
      (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  exact lt_of_lt_of_le htail₁ hsingle

/-- **Well-foundedness / Stabilization of lex-non-increasing Gotzmann partitions**:
every lex-non-increasing sequence `b : ℕ → List ℕ` of Gotzmann partitions with parts `≤ n`
eventually stabilizes. -/
theorem exists_stabilizes_of_partitionLex_antitone (n : ℕ) :
    ∀ (b : ℕ → List ℕ),
      (∀ d, IsGotzmannPartitionLe n (b d)) →
      (∀ d, ¬ partitionLexLt (b d) (b (d + 1))) →
      ∃ D : ℕ, ∃ lam : List ℕ, IsGotzmannPartitionLe n lam ∧ ∀ d ≥ D, b d = lam := by
  induction n with
  | zero =>
    intro b hb _
    refine ⟨0, [], isGotzmannPartitionLe_nil 0, fun d _ ↦ ?_⟩
    have hbd := (isGotzmannPartitionLe_iff 0 (b d)).mp (hb d)
    have hbd_g := (isGotzmannPartition_iff (b d)).mp hbd.1
    cases hbd_eq : b d with
    | nil => rfl
    | cons a tl =>
      have h1 := hbd_g.2 a (by rw [hbd_eq]; exact List.mem_cons_self ..)
      have h2 := hbd.2 a (by rw [hbd_eq]; exact List.mem_cons_self ..)
      omega
  | succ n ih =>
    intro b hb hanti
    have hmem_split : ∀ (l : List ℕ), IsGotzmannPartitionLe (n + 1) l →
        l = List.replicate (l.count (n + 1)) (n + 1) ++ l.drop (l.count (n + 1)) ∧
        IsGotzmannPartitionLe n (l.drop (l.count (n + 1))) := by
      intro l hl
      induction l with
      | nil => exact ⟨by simp, isGotzmannPartitionLe_nil n⟩
      | cons a rest ihL =>
        have hl' := (isGotzmannPartitionLe_iff (n + 1) (a :: rest)).mp hl
        have hcons := isGotzmannPartition_cons.mp hl'.1
        have hale : a ≤ n + 1 := hl'.2 a (List.mem_cons_self ..)
        by_cases ha : a = n + 1
        · subst ha
          have hrest : IsGotzmannPartitionLe (n + 1) rest :=
            (isGotzmannPartitionLe_iff _ _).mpr
              ⟨hcons.2.2, fun y hy ↦ hl'.2 y (List.mem_cons_of_mem _ hy)⟩
          obtain ⟨h1, h2⟩ := ihL hrest
          rw [List.count_cons_self]
          refine ⟨?_, by simpa using h2⟩
          rw [List.replicate_succ, List.cons_append, List.drop_succ_cons]
          exact congrArg (List.cons (n + 1)) h1
        · have hlt_all : ∀ y ∈ a :: rest, y ≤ n := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · have := hcons.2.1 y hy'; omega
          have hcnt0 : (a :: rest).count (n + 1) = 0 :=
            List.count_eq_zero.mpr fun hm ↦ by have := hlt_all _ hm; omega
          rw [hcnt0]
          exact ⟨by simp, (isGotzmannPartitionLe_iff _ _).mpr ⟨hl'.1, hlt_all⟩⟩
    have hcount_anti : ∀ d : ℕ, (b (d + 1)).count (n + 1) ≤ (b d).count (n + 1) := by
      intro d
      by_contra hlt
      have hgt : (b d).count (n + 1) < (b (d + 1)).count (n + 1) := Nat.lt_of_not_ge hlt
      have hprefix : ∀ (l : List ℕ), IsGotzmannPartitionLe (n + 1) l →
          ∀ j : ℕ, l.getD j 0 = n + 1 ↔ j < l.count (n + 1) := by
        intro l hl j
        obtain ⟨hsplit, htl_le⟩ := hmem_split l hl
        have htl_le' := (isGotzmannPartitionLe_iff n _).mp htl_le
        constructor
        · intro hget
          by_contra hge
          have hge' : l.count (n + 1) ≤ j := Nat.le_of_not_lt hge
          rw [hsplit] at hget
          by_cases hjlen : j < (List.replicate (l.count (n + 1)) (n + 1) ++
              l.drop (l.count (n + 1))).length
          · rw [getD_of_lt hjlen, List.getElem_append_right (by simp; omega)] at hget
            have hmem_tl := List.getElem_mem (l := l.drop (l.count (n + 1)))
              (n := j - (List.replicate (l.count (n + 1)) (n + 1)).length)
              (by simp at hjlen ⊢; omega)
            have := htl_le'.2 _ hmem_tl
            omega
          · rw [getD_of_ge (Nat.le_of_not_lt hjlen)] at hget
            omega
        · intro hjlt
          rw [hsplit, getD_of_lt (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
      apply hanti d
      refine ⟨(b d).count (n + 1), fun j hj ↦ ?_, ?_⟩
      · have h1 := (hprefix (b d) (hb d) j).mpr hj
        have h2 := (hprefix (b (d + 1)) (hb (d + 1)) j).mpr (lt_trans hj hgt)
        rw [h1, h2]
      · have h2 := (hprefix (b (d + 1)) (hb (d + 1)) ((b d).count (n + 1))).mpr hgt
        have h1_ne : (b d).getD ((b d).count (n + 1)) 0 ≠ n + 1 := fun heq ↦
          Nat.lt_irrefl _ ((hprefix (b d) (hb d) _).mp heq)
        have h1_le : (b d).getD ((b d).count (n + 1)) 0 ≤ n + 1 := by
          by_cases hlen : (b d).count (n + 1) < (b d).length
          · rw [getD_of_lt hlen]
            exact ((isGotzmannPartitionLe_iff _ _).mp (hb d)).2 _ (List.getElem_mem hlen)
          · rw [getD_of_ge (Nat.le_of_not_lt hlen)]; omega
        omega
    have hex_c : ∃ D₁ : ℕ, ∀ d ≥ D₁, (b d).count (n + 1) = (b D₁).count (n + 1) := by
      classical
      have hex0 : ∃ m : ℕ, ∃ d : ℕ, (b d).count (n + 1) = m := ⟨(b 0).count (n + 1), 0, rfl⟩
      let m : ℕ := Nat.find hex0
      obtain ⟨D₁, hD₁⟩ := Nat.find_spec hex0
      refine ⟨D₁, fun d hd ↦ ?_⟩
      have hle : (b d).count (n + 1) ≤ (b D₁).count (n + 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
        clear hd
        induction k with
        | zero => exact le_rfl
        | succ k ihk => exact (hcount_anti (D₁ + k)).trans ihk
      rw [hD₁] at hle ⊢
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · exact absurd ⟨d, rfl⟩ (Nat.find_min hex0 hlt)
    rcases hex_c with ⟨D₁, hD₁⟩
    set r := (b D₁).count (n + 1)
    let tail : ℕ → List ℕ := fun d ↦ (b (D₁ + d)).drop r
    have hsplit_eq : ∀ d : ℕ, b (D₁ + d) = List.replicate r (n + 1) ++ tail d ∧
        IsGotzmannPartitionLe n (tail d) := by
      intro d
      have hcnt : (b (D₁ + d)).count (n + 1) = r := hD₁ (D₁ + d) (Nat.le_add_right D₁ d)
      simpa [tail, hcnt] using hmem_split (b (D₁ + d)) (hb (D₁ + d))
    have htail_anti : ∀ d : ℕ, ¬ partitionLexLt (tail d) (tail (d + 1)) := by
      intro d hlt
      apply hanti (D₁ + d)
      rcases hlt with ⟨i, heq, hlt_i⟩
      have h1 := (hsplit_eq d).1
      have h2 := (hsplit_eq (d + 1)).1
      refine ⟨r + i, fun j hj ↦ ?_, ?_⟩
      · rw [h1, show D₁ + d + 1 = D₁ + (d + 1) by omega, h2]
        by_cases hjr : j < r
        · rw [getD_of_lt (by simp; omega), getD_of_lt (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_replicate]
        · have hjr' : r ≤ j := Nat.le_of_not_lt hjr
          have hget :
              ∀ l : List ℕ, (List.replicate r (n + 1) ++ l).getD j 0 = l.getD (j - r) 0 := by
            intro l
            by_cases hjl : j - r < l.length
            · rw [getD_of_lt (by simp; omega), getD_of_lt hjl,
                List.getElem_append_right (by simp; omega)]
              simp
            · rw [getD_of_ge (by simp; omega), getD_of_ge (Nat.le_of_not_lt hjl)]
          rw [hget, hget]
          exact heq (j - r) (by omega)
      · rw [h1, show D₁ + d + 1 = D₁ + (d + 1) by omega, h2]
        have hget : ∀ l : List ℕ, (List.replicate r (n + 1) ++ l).getD (r + i) 0 = l.getD i 0 := by
          intro l
          by_cases hil : i < l.length
          · rw [getD_of_lt (by simp; omega), getD_of_lt hil,
              List.getElem_append_right (by simp)]
            simp
          · rw [getD_of_ge (by simp; omega), getD_of_ge (Nat.le_of_not_lt hil)]
        rw [hget, hget]
        exact hlt_i
    obtain ⟨D₂, lam', hlam'_le, hlam'_eq⟩ := ih tail (fun d ↦ (hsplit_eq d).2) htail_anti
    refine ⟨D₁ + D₂, List.replicate r (n + 1) ++ lam', ?_, fun d hd ↦ ?_⟩
    · have h1 := (hsplit_eq D₂).1
      rw [hlam'_eq D₂ le_rfl] at h1
      rw [← h1]
      exact hb (D₁ + D₂)
    · have hdeq : d = D₁ + (d - D₁) := by omega
      rw [hdeq, (hsplit_eq (d - D₁)).1, hlam'_eq (d - D₁) (by omega)]

end Papers.arxiv_2405_12886
