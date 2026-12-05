module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.Capacity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Capacity Formulas for `-i - j` and `i - j` Hasse Arcs

This module extends `Capacity.lean` with the Claim II `(C2-1)`–`(C2-4)` tight-set memberships and
constant-oracle capacity formulas for `-i - j` and `i - j` Hasse arcs used by Algorithm 2 and the
`n^2` spanning-tree depth analysis in Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first
efficient algorithm for enumerating all the extreme points of a bisubmodular polyhedron"*
(`arXiv:2405.01039`).

## Main results

* `claimII_negNeg`, `capacity_negNeg_eq`: `(C2-1)`–`(C2-4)` and constant-oracle capacity for
  `-i - j ∈ ℋ(x)`.
* `claimII_posNeg_pos`, `capacity_posNeg_eq_of_pos`, `claimII_posNeg_neg`,
  `capacity_posNeg_eq_of_neg`: `(C2-1)`–`(C2-4)` and constant-oracle capacity for `i - j ∈ ℋ(x)`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

section SignedNonSelfloopCapacity

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma step_hasse_unpack {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x x' : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {a : N → ℤ} (ha : a ∈ (vertexHasse f x).arcs) (ha_b : IsBidirectedBoundary a)
    (hx'_def : x' = x + arcCapacity f x a • arcReal a) :
    x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) ∧
    (vertexSignedPoset f x').IsSignedPoset ∧
    tightFamily f x ∩ tightFamily f x' = {A ∈ tightFamily f x | dotInt a A.charVec = 0} ∧
    -a ∈ (vertexHasse f x').arcs ∧
    (augmentGraph f x a ha_b).transitiveClosure =
      (augmentGraph f x' (-a) ha_b.neg).transitiveClosure := by
  subst hx'_def
  have hstep := step_along_vertexHasse hf hx ha
  exact ⟨hstep.2.1, isSignedPoset_vertexSignedPoset hstep.2.1, hstep.2.2.2.2.1,
    hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2⟩

/-- Claim II analog for `a = -e_i - e_j ∈ ℋ(x)` (`i ≠ j`), `i ∈ sat^{(-)}(x)`,
`j ∈ dep(x, -i)^+`: proves all four tight-set memberships and coordinate formulas. -/
theorem claimII_negNeg {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcNeg i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satNeg f x) (hj : j ∈ (depNeg f x i).pos) :
    let D := depNeg f x i
    let x' := x + arcCapacity f x (arcNeg i j) • arcReal (arcNeg i j)
    D ∈ tightFamily f x ∧
    D.erase i ∈ tightFamily f x ∧
    (D.erase i).erase j ∈ tightFamily f x' ∧
    D.erase j ∈ tightFamily f x' ∧
    -x i = f D - f (D.erase i) ∧
    -x' i = f (D.erase j) - f ((D.erase i).erase j) := by
  intro D x'
  have ha_b : IsBidirectedBoundary (arcNeg i j) := isBidirectedBoundary_arcNeg i j
  obtain ⟨hx'_ext, hG', hinter, hnegaH', htc_eq⟩ := step_hasse_unpack (x' := x') hf hx ha ha_b rfl
  have ⟨hDi, hii, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hi
  have hjD : j ∈ D.pos := hj
  have hC22 : D.erase i ∈ tightFamily f x := erase_depNeg_mem_tightFamily hf hx hi
  have hDi' : D ∈ tightFamily f x' := by
    have hdot0 : dotInt (arcNeg i j) D.charVec = 0 := by
      rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hii, SignedSubset.charVec_of_mem_pos hjD]
      omega
    have hmem : D ∈ tightFamily f x ∩ tightFamily f x' := hinter.symm ▸ ⟨hDi, hdot0⟩
    exact hmem.2
  have hmem_tc_x : ∀ v ∈ (vertexSignedPoset f x).arcs,
      v ∈ (augmentGraph f x (arcNeg i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x).addNegArc (arcNeg i j) ha_b).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
  have hmem_tc_x' : ∀ v ∈ (vertexSignedPoset f x').arcs,
      v ∈ (augmentGraph f x (arcNeg i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [htc_eq, augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x').addNegArc (-arcNeg i j) ha_b.neg).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inr hv))
  have hpos_tc : arcPos i j ∈ (augmentGraph f x (arcNeg i j) ha_b).transitiveClosure.arcs := by
    rw [← neg_arcNeg, augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x).addNegArc (arcNeg i j) ha_b).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
  have htc_tr := (BidirectedGraph.isTransitive_iff.1
    (augmentGraph f x (arcNeg i j) ha_b).isTransitive_transitiveClosure).1
  -- `(C2-4)`: `D.erase j ∈ ℱ(x')`.
  have hC24 : D.erase j ∈ tightFamily f x' := by
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1, BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleD : dotInt v D.charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 D hDi'
    rw [dotInt_erase, SignedSubset.charVec_of_mem_pos hjD, mul_one]
    by_cases hvj : 0 ≤ v j
    · omega
    · push Not at hvj
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvj
        have hbj : j = b := by by_contra h; split_ifs at hvj <;> omega
        subst hbj
        simp only [dotInt_arcDiff, arcDiff_apply, hab.symm, ↓reduceIte,
          SignedSubset.charVec_of_mem_pos hjD]
        by_cases ha_p : a ∈ D.pos
        · exfalso
          have hai : a ≠ i := fun h => Finset.disjoint_right.1 D.disjoint hii (h ▸ ha_p)
          have hneg_ia : arcNeg i a ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, a, hai.symm, Or.inl ⟨hi, ha_p⟩, rfl⟩)))))
          have hsum : arcNeg i a + arcPos i j = arcDiff j a := by
            funext k; simp [arcNeg_apply, arcPos_apply, arcDiff_apply]; ring
          have hopp_ia : OppositelyIncident (arcNeg i a) (arcPos i j) :=
            oppositelyIncident_iff.2 ⟨i, by simp [arcNeg_apply, arcPos_apply, hai.symm, hij]⟩
          have hne_sum : arcNeg i a + arcPos i j ≠ 0 := by
            rw [hsum]; exact (isBidirectedBoundary_arcDiff hab.symm).ne_zero
          have hja_tc : arcDiff j a ∈ (augmentGraph f x (arcNeg i j) ha_b).transitiveClosure.arcs :=
            hsum ▸ htc_tr _ (hmem_tc_x _ hneg_ia) _ hpos_tc
              (fun h => not_isSelfloop_arcNeg_of_ne hai.symm h.1) hopp_ia hne_sum
          have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff a j)).1
            ⟨hmem_tc_x' _ hv, by simpa [neg_arcDiff] using hja_tc⟩
          rcases hopp with h | h
          · have h1 := congrFun h a
            simp only [arcDiff_apply, arcNeg_apply, ↓reduceIte, hab] at h1
            split_ifs at h1 <;> omega
          · have h1 := congrFun h j
            simp only [arcDiff_apply, Pi.neg_apply, arcNeg_apply, ↓reduceIte, hab.symm,
              hij.symm] at h1
            omega
        · rcases SignedSubset.charVec_range D a with h1 | h1 | h1
          · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) ha_p
          · omega
          · omega
      · rw [arcPos_apply] at hvj; split_ifs at hvj <;> omega
      · rw [arcNeg_apply] at hvj
        by_cases hab : a = b
        · subst hab
          have haj : j = a := by by_contra h; simp [h] at hvj
          subst haj
          simp only [dotInt_arcNeg, arcNeg_apply, ↓reduceIte, SignedSubset.charVec_of_mem_pos hjD]
          omega
        · have hor : j = a ∨ j = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvj
          have hstep_n : ∀ k : N, k ≠ j → arcNeg j k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcNeg j k) D.charVec - arcNeg j k j ≤ 0 := by
            intro k hkj hjk
            simp only [dotInt_arcNeg, arcNeg_apply, hkj.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_pos hjD]
            by_cases hk : k ∈ D.neg
            · exfalso
              by_cases hki : k = i
              · subst k
                have hposG' : -arcNeg i j ∈ (vertexSignedPoset f x').arcs := by
                  rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
                    (vertexSignedPoset f x').transitiveClosure_eq_self hG'.isTransitive] at hnegaH'
                  exact hnegaH'.1
                have hjk' : arcNeg i j ∈ (vertexSignedPoset f x').arcs := by
                  rw [arcNeg_comm]; exact hjk
                exact BidirectedGraph.noOpposingArcs_iff.1 hG'.noOpposingArcs _ hjk' hposG'
              · have hdiff_ki : arcDiff k i ∈ (vertexSignedPoset f x).arcs := by
                  rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset
                    hf.isBisubmodular hx.1]
                  exact (vertexGraphRaw f x).subset_transitiveClosure
                    (mem_vertexGraphRaw_iff.2
                      (Or.inr (Or.inr (Or.inl ⟨k, i, hki, Or.inr ⟨hi, hk⟩, rfl⟩))))
                have hsum : arcDiff k i + arcPos i j = arcPos j k := by
                  funext m; simp [arcDiff_apply, arcPos_apply]; ring
                have hopp_ki : OppositelyIncident (arcDiff k i) (arcPos i j) :=
                  oppositelyIncident_iff.2
                    ⟨i, by simp [arcDiff_apply, arcPos_apply, Ne.symm hki, hij]⟩
                have hne_sum : arcDiff k i + arcPos i j ≠ 0 := by
                  rw [hsum]; exact (isBidirectedBoundary_arcPos j k).ne_zero
                have hpjk_tc :
                    arcPos j k ∈ (augmentGraph f x (arcNeg i j) ha_b).transitiveClosure.arcs :=
                  hsum ▸ htc_tr _ (hmem_tc_x _ hdiff_ki) _ hpos_tc
                    (fun h => not_isSelfloop_arcDiff_of_ne hki h.1) hopp_ki hne_sum
                have hopp := (opposing_pair_augmentGraph_iff hx ha (arcNeg j k)).1
                  ⟨hmem_tc_x' _ hjk, by simpa [neg_arcNeg] using hpjk_tc⟩
                rcases hopp with h | h
                · have h1 := congrFun h k
                  simp only [arcNeg_apply, ↓reduceIte, hkj, hki] at h1; omega
                · have h1 := congrFun h j
                  simp only [arcNeg_apply, Pi.neg_apply, ↓reduceIte, hkj.symm, hij.symm] at h1
                  omega
            · rcases SignedSubset.charVec_range D k with h1 | h1 | h1
              · omega
              · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hk
              · omega
          rcases hor with rfl | rfl
          · exact hstep_n b (Ne.symm hab) hv
          · rw [arcNeg_comm a j] at hv ⊢
            exact hstep_n a hab hv
  have hcomm_erase : (D.erase i).erase j = (D.erase j).erase i := by
    ext k <;> simp [Finset.erase_right_comm]
  have hC23 : (D.erase i).erase j ∈ tightFamily f x' := by
    rw [hcomm_erase, ← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1,
      BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleDj : dotInt v (D.erase j).charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 _ hC24
    have hii_j : i ∈ (D.erase j).neg := by
      rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2 ⟨hij, hii⟩
    rw [dotInt_erase, SignedSubset.charVec_of_mem_neg hii_j]
    by_cases hvi : v i ≤ 0
    · omega
    · push Not at hvi
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvi
        have hai : i = a := by by_contra h; split_ifs at hvi <;> omega
        subst hai
        simp only [dotInt_arcDiff, arcDiff_apply, hab, ↓reduceIte,
          SignedSubset.charVec_of_mem_neg hii_j]
        by_cases hb_n : b ∈ (D.erase j).neg
        · exfalso
          have hbD : b ∈ D.neg := (Finset.mem_erase.1 (SignedSubset.neg_erase D j ▸ hb_n)).2
          have harc : arcDiff b i ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inl ⟨b, i, Ne.symm hab, Or.inr ⟨hi, hbD⟩, rfl⟩))))
          have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff i b)).1
            ⟨hmem_tc_x' _ hv, by simpa [neg_arcDiff] using hmem_tc_x _ harc⟩
          rcases hopp with h | h
          · have h1 := congrFun h i
            simp only [arcDiff_apply, arcNeg_apply, ↓reduceIte, hab, hij] at h1; omega
          · have h1 := congrFun h b
            simp only [arcDiff_apply, Pi.neg_apply, arcNeg_apply, ↓reduceIte, Ne.symm hab] at h1
            split_ifs at h1 <;> omega
        · rcases SignedSubset.charVec_range (D.erase j) b with h1 | h1 | h1
          · omega
          · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hb_n
          · omega
      · rw [arcPos_apply] at hvi
        by_cases hab : a = b
        · subst hab
          have hai : i = a := by by_contra h; simp [h] at hvi
          subst hai
          simp only [dotInt_arcPos, arcPos_apply, ↓reduceIte, SignedSubset.charVec_of_mem_neg hii_j]
          omega
        · have hor : i = a ∨ i = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvi
          have hstep_p : ∀ k : N, k ≠ i → arcPos i k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcPos i k) (D.erase j).charVec - arcPos i k i * (-1) ≤ 0 := by
            intro k hki hik
            simp only [dotInt_arcPos, arcPos_apply, hki.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_neg hii_j]
            by_cases hk : k ∈ (D.erase j).pos
            · exfalso
              have hk' := Finset.mem_erase.1 (SignedSubset.pos_erase D j ▸ hk)
              have hkj : k ≠ j := hk'.1
              have hkD : k ∈ D.pos := hk'.2
              have harc : arcNeg i k ∈ (vertexSignedPoset f x).arcs := by
                rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
                exact (vertexGraphRaw f x).subset_transitiveClosure
                  (mem_vertexGraphRaw_iff.2
                    (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, k, hki.symm, Or.inl ⟨hi, hkD⟩, rfl⟩)))))
              have hopp := (opposing_pair_augmentGraph_iff hx ha (arcNeg i k)).1
                ⟨hmem_tc_x _ harc, by simpa [neg_arcNeg] using hmem_tc_x' _ hik⟩
              rcases hopp with h | h
              · have h1 := congrFun h k
                simp only [arcNeg_apply, ↓reduceIte, hki, hkj] at h1; omega
              · have h1 := congrFun h i
                simp only [arcNeg_apply, Pi.neg_apply, ↓reduceIte, hki.symm, hij] at h1; omega
            · rcases SignedSubset.charVec_range (D.erase j) k with h1 | h1 | h1
              · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) hk
              · omega
              · omega
          rcases hor with rfl | rfl
          · exact hstep_p b (Ne.symm hab) hv
          · rw [arcPos_comm] at hv ⊢
            exact hstep_p a hab hv
      · rw [arcNeg_apply] at hvi; split_ifs at hvi <;> omega
  have hxi : -x i = f D - f (D.erase i) := by
    have h := evalSigned_sub_erase_of_mem_neg x hii
    rw [mem_tightFamily_iff.1 hDi, mem_tightFamily_iff.1 hC22] at h
    exact h.symm
  have hx'i : -x' i = f (D.erase j) - f ((D.erase i).erase j) := by
    have hii_j : i ∈ (D.erase j).neg := by
      rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2 ⟨hij, hii⟩
    have h := evalSigned_sub_erase_of_mem_neg x' hii_j
    rw [← hcomm_erase, mem_tightFamily_iff.1 hC24, mem_tightFamily_iff.1 hC23] at h
    exact h.symm
  exact ⟨hDi, hC22, hC23, hC24, hxi, hx'i⟩

/-- Constant-oracle capacity formula for `-e_i - e_j ∈ ℋ(x)` (`i ≠ j`), `i ∈ sat^{(-)}(x)`,
`j ∈ dep(x, -i)^+`. -/
theorem capacity_negNeg_eq {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcNeg i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satNeg f x) (hj : j ∈ (depNeg f x i).pos) :
    capacityNegNeg f x i j =
      f ((depNeg f x i).erase i) + f ((depNeg f x i).erase j) -
        f (((depNeg f x i).erase i).erase j) - f (depNeg f x i) := by
  have hc2 := claimII_negNeg hf hx hij ha hi hj
  set c := arcCapacity f x (arcNeg i j)
  have hstep_i : (x + c • arcReal (arcNeg i j)) i = x i - capacityNegNeg f x i j := by
    rw [capacityNegNeg_eq_arcCapacity]
    change x i + c * arcReal (arcNeg i j) i = x i - c
    simp only [arcReal_apply, arcNeg_apply, hij, ↓reduceIte]
    push_cast; ring
  linarith [hc2.2.2.2.2.1, hc2.2.2.2.2.2]

/-- Claim II analog for `a = e_i - e_j ∈ ℋ(x)` (`i ≠ j`), `i ∈ sat^{(+)}(x)`,
`j ∈ dep(x, +i)^+`: proves all four tight-set memberships and coordinate formulas. -/
theorem claimII_posNeg_pos {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcDiff i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satPos f x) (hj : j ∈ (depPos f x i).pos) :
    let D := depPos f x i
    let x' := x + arcCapacity f x (arcDiff i j) • arcReal (arcDiff i j)
    D ∈ tightFamily f x ∧
    D.erase i ∈ tightFamily f x ∧
    (D.erase i).erase j ∈ tightFamily f x' ∧
    D.erase j ∈ tightFamily f x' ∧
    x i = f D - f (D.erase i) ∧
    x' i = f (D.erase j) - f ((D.erase i).erase j) := by
  intro D x'
  have ha_b : IsBidirectedBoundary (arcDiff i j) := isBidirectedBoundary_arcDiff hij
  obtain ⟨hx'_ext, hG', hinter, hnegaH', htc_eq⟩ := step_hasse_unpack hf hx ha ha_b rfl
  have ⟨hDi, hii, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hi
  have hjD : j ∈ D.pos := hj
  have hC22 : D.erase i ∈ tightFamily f x := erase_depPos_mem_tightFamily hf hx hi
  have hDi' : D ∈ tightFamily f x' := by
    have hdot0 : dotInt (arcDiff i j) D.charVec = 0 := by
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hii, SignedSubset.charVec_of_mem_pos hjD]
      omega
    have hmem : D ∈ tightFamily f x ∩ tightFamily f x' := hinter.symm ▸ ⟨hDi, hdot0⟩
    exact hmem.2
  have hmem_tc_x : ∀ v ∈ (vertexSignedPoset f x).arcs,
      v ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x).addNegArc (arcDiff i j) ha_b).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
  have hmem_tc_x' : ∀ v ∈ (vertexSignedPoset f x').arcs,
      v ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [htc_eq, augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x').addNegArc (-arcDiff i j) ha_b.neg).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inr hv))
  have hrev_tc : arcDiff j i ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs := by
    rw [augmentGraph_eq_addNegArc]
    have hmem :
        -arcDiff i j ∈
          ((vertexSignedPoset f x).addNegArc (arcDiff i j) ha_b).transitiveClosure.arcs :=
      ((vertexSignedPoset f x).addNegArc (arcDiff i j) ha_b).subset_transitiveClosure
        ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
    simpa [neg_arcDiff] using hmem
  have htc_tr := (BidirectedGraph.isTransitive_iff.1
    (augmentGraph f x (arcDiff i j) ha_b).isTransitive_transitiveClosure).1
  have hC24 : D.erase j ∈ tightFamily f x' := by
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1, BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleD : dotInt v D.charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 D hDi'
    rw [dotInt_erase, SignedSubset.charVec_of_mem_pos hjD, mul_one]
    by_cases hvj : 0 ≤ v j
    · omega
    · push Not at hvj
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvj
        have hbj : j = b := by by_contra h; split_ifs at hvj <;> omega
        subst hbj
        simp only [dotInt_arcDiff, arcDiff_apply, hab.symm, ↓reduceIte,
          SignedSubset.charVec_of_mem_pos hjD]
        by_cases ha_p : a ∈ D.pos
        · exfalso
          by_cases hai : a = i
          · subst a
            have hrevG' : -arcDiff i j ∈ (vertexSignedPoset f x').arcs := by
              rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
                (vertexSignedPoset f x').transitiveClosure_eq_self hG'.isTransitive] at hnegaH'
              exact hnegaH'.1
            exact BidirectedGraph.noOpposingArcs_iff.1 hG'.noOpposingArcs _ hv hrevG'
          · have hdiff_ia : arcDiff i a ∈ (vertexSignedPoset f x).arcs := by
              rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
              exact (vertexGraphRaw f x).subset_transitiveClosure
                (mem_vertexGraphRaw_iff.2
                  (Or.inr (Or.inr (Or.inl ⟨i, a, Ne.symm hai, Or.inl ⟨hi, ha_p⟩, rfl⟩))))
            have hsum : arcDiff i a + arcDiff j i = arcDiff j a := by
              funext k; simp [arcDiff_apply]
            have hopp_ia : OppositelyIncident (arcDiff i a) (arcDiff j i) :=
              oppositelyIncident_iff.2 ⟨i, by simp [arcDiff_apply, Ne.symm hai, hij]⟩
            have hne_sum : arcDiff i a + arcDiff j i ≠ 0 := by
              rw [hsum]; exact (isBidirectedBoundary_arcDiff hab.symm).ne_zero
            have hja_tc :
                arcDiff j a ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs :=
              hsum ▸ htc_tr _ (hmem_tc_x _ hdiff_ia) _ hrev_tc
                (fun h => not_isSelfloop_arcDiff_of_ne (Ne.symm hai) h.1) hopp_ia hne_sum
            have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff a j)).1
              ⟨hmem_tc_x' _ hv, by simpa [neg_arcDiff] using hja_tc⟩
            rcases hopp with h | h
            · have h1 := congrFun h a
              simp only [arcDiff_apply, ↓reduceIte, hab, hai] at h1; omega
            · have h1 := congrFun h j
              simp only [arcDiff_apply, Pi.neg_apply, ↓reduceIte, hab.symm, hij.symm] at h1; omega
        · rcases SignedSubset.charVec_range D a with h1 | h1 | h1
          · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) ha_p
          · omega
          · omega
      · rw [arcPos_apply] at hvj; split_ifs at hvj <;> omega
      · rw [arcNeg_apply] at hvj
        by_cases hab : a = b
        · subst hab
          have haj : j = a := by by_contra h; simp [h] at hvj
          subst haj
          simp only [dotInt_arcNeg, arcNeg_apply, ↓reduceIte, SignedSubset.charVec_of_mem_pos hjD]
          omega
        · have hor : j = a ∨ j = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvj
          have hstep_n : ∀ k : N, k ≠ j → arcNeg j k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcNeg j k) D.charVec - arcNeg j k j ≤ 0 := by
            intro k hkj hjk
            simp only [dotInt_arcNeg, arcNeg_apply, hkj.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_pos hjD]
            by_cases hk : k ∈ D.neg
            · exfalso
              have hki : k ≠ i := fun h => Finset.disjoint_left.1 D.disjoint hii (h ▸ hk)
              have hpos_ik : arcPos i k ∈ (vertexSignedPoset f x).arcs := by
                rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
                exact (vertexGraphRaw f x).subset_transitiveClosure
                  (mem_vertexGraphRaw_iff.2
                    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, k, hki.symm, Or.inl ⟨hi, hk⟩, rfl⟩)))))
              have hsum : arcPos i k + arcDiff j i = arcPos j k := by
                funext m; simp [arcPos_apply, arcDiff_apply]; ring
              have hopp_ik : OppositelyIncident (arcPos i k) (arcDiff j i) :=
                oppositelyIncident_iff.2 ⟨i, by simp [arcPos_apply, arcDiff_apply, hki.symm, hij]⟩
              have hne_sum : arcPos i k + arcDiff j i ≠ 0 := by
                rw [hsum]; exact (isBidirectedBoundary_arcPos j k).ne_zero
              have hpjk_tc :
                  arcPos j k ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs :=
                hsum ▸ htc_tr _ (hmem_tc_x _ hpos_ik) _ hrev_tc
                  (fun h => not_isSelfloop_arcPos_of_ne hki.symm h.1) hopp_ik hne_sum
              have hopp := (opposing_pair_augmentGraph_iff hx ha (arcNeg j k)).1
                ⟨hmem_tc_x' _ hjk, by simpa [neg_arcNeg] using hpjk_tc⟩
              rcases hopp with h | h
              · have h1 := congrFun h k
                simp only [arcNeg_apply, arcDiff_apply, ↓reduceIte, hkj] at h1
                split_ifs at h1 <;> omega
              · have h1 := congrFun h j
                simp only [arcNeg_apply, Pi.neg_apply, arcDiff_apply, ↓reduceIte, hkj.symm,
                  hij.symm] at h1
                omega
            · rcases SignedSubset.charVec_range D k with h1 | h1 | h1
              · omega
              · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hk
              · omega
          rcases hor with rfl | rfl
          · exact hstep_n b (Ne.symm hab) hv
          · rw [arcNeg_comm a j] at hv ⊢
            exact hstep_n a hab hv
  have hcomm_erase : (D.erase i).erase j = (D.erase j).erase i := by
    ext k <;> simp [Finset.erase_right_comm]
  have hC23 : (D.erase i).erase j ∈ tightFamily f x' := by
    rw [hcomm_erase, ← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1,
      BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleDj : dotInt v (D.erase j).charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 _ hC24
    have hii_j : i ∈ (D.erase j).pos := by
      rw [SignedSubset.pos_erase]; exact Finset.mem_erase.2 ⟨hij, hii⟩
    rw [dotInt_erase, SignedSubset.charVec_of_mem_pos hii_j, mul_one]
    by_cases hvi : 0 ≤ v i
    · omega
    · push Not at hvi
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvi
        have hbi : i = b := by by_contra h; split_ifs at hvi <;> omega
        subst hbi
        simp only [dotInt_arcDiff, arcDiff_apply, hab.symm, ↓reduceIte,
          SignedSubset.charVec_of_mem_pos hii_j]
        by_cases ha_p : a ∈ (D.erase j).pos
        · exfalso
          have ha' := Finset.mem_erase.1 (SignedSubset.pos_erase D j ▸ ha_p)
          have haj : a ≠ j := ha'.1
          have haD : a ∈ D.pos := ha'.2
          have harc : arcDiff i a ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inl ⟨i, a, hab.symm, Or.inl ⟨hi, haD⟩, rfl⟩))))
          have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff i a)).1
            ⟨hmem_tc_x _ harc, by simpa [neg_arcDiff] using hmem_tc_x' _ hv⟩
          rcases hopp with h | h
          · have h1 := congrFun h a
            simp only [arcDiff_apply, ↓reduceIte, hab, haj] at h1; omega
          · have h1 := congrFun h i
            simp only [arcDiff_apply, Pi.neg_apply, ↓reduceIte, hab.symm, hij] at h1; omega
        · rcases SignedSubset.charVec_range (D.erase j) a with h1 | h1 | h1
          · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) ha_p
          · omega
          · omega
      · rw [arcPos_apply] at hvi; split_ifs at hvi <;> omega
      · rw [arcNeg_apply] at hvi
        by_cases hab : a = b
        · subst hab
          have hai : i = a := by by_contra h; simp [h] at hvi
          subst hai
          simp only [dotInt_arcNeg, arcNeg_apply, ↓reduceIte, SignedSubset.charVec_of_mem_pos hii_j]
          omega
        · have hor : i = a ∨ i = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvi
          have hstep_n : ∀ k : N, k ≠ i → arcNeg i k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcNeg i k) (D.erase j).charVec - arcNeg i k i ≤ 0 := by
            intro k hki hik
            simp only [dotInt_arcNeg, arcNeg_apply, hki.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_pos hii_j]
            by_cases hk : k ∈ (D.erase j).neg
            · exfalso
              have hkD : k ∈ D.neg := (Finset.mem_erase.1 (SignedSubset.neg_erase D j ▸ hk)).2
              have harc : arcPos i k ∈ (vertexSignedPoset f x).arcs := by
                rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
                exact (vertexGraphRaw f x).subset_transitiveClosure
                  (mem_vertexGraphRaw_iff.2
                    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, k, hki.symm, Or.inl ⟨hi, hkD⟩, rfl⟩)))))
              have hopp := (opposing_pair_augmentGraph_iff hx ha (arcPos i k)).1
                ⟨hmem_tc_x _ harc, by simpa [neg_arcPos] using hmem_tc_x' _ hik⟩
              rcases hopp with h | h
              · have h1 := congrFun h k
                simp only [arcPos_apply, arcDiff_apply, ↓reduceIte, hki] at h1
                split_ifs at h1 <;> omega
              · have h1 := congrFun h i
                simp only [arcPos_apply, Pi.neg_apply, arcDiff_apply, ↓reduceIte, hki.symm,
                  hij] at h1
                omega
            · rcases SignedSubset.charVec_range (D.erase j) k with h1 | h1 | h1
              · omega
              · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hk
              · omega
          rcases hor with rfl | rfl
          · exact hstep_n b (Ne.symm hab) hv
          · rw [arcNeg_comm] at hv ⊢
            exact hstep_n a hab hv
  have hxi : x i = f D - f (D.erase i) := by
    have h := evalSigned_sub_erase_of_mem_pos x hii
    rw [mem_tightFamily_iff.1 hDi, mem_tightFamily_iff.1 hC22] at h
    exact h.symm
  have hx'i : x' i = f (D.erase j) - f ((D.erase i).erase j) := by
    have hii_j : i ∈ (D.erase j).pos := by
      rw [SignedSubset.pos_erase]; exact Finset.mem_erase.2 ⟨hij, hii⟩
    have h := evalSigned_sub_erase_of_mem_pos x' hii_j
    rw [← hcomm_erase, mem_tightFamily_iff.1 hC24, mem_tightFamily_iff.1 hC23] at h
    exact h.symm
  exact ⟨hDi, hC22, hC23, hC24, hxi, hx'i⟩

/-- Constant-oracle capacity formula for `e_i - e_j ∈ ℋ(x)` (`i ≠ j`), `i ∈ sat^{(+)}(x)`,
`j ∈ dep(x, +i)^+`. -/
theorem capacity_posNeg_eq_of_pos {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcDiff i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satPos f x) (hj : j ∈ (depPos f x i).pos) :
    capacityPosNeg f x i j =
      f ((depPos f x i).erase i) + f ((depPos f x i).erase j) -
        f (((depPos f x i).erase i).erase j) - f (depPos f x i) := by
  have hc2 := claimII_posNeg_pos hf hx hij ha hi hj
  set c := arcCapacity f x (arcDiff i j)
  have hstep_i : (x + c • arcReal (arcDiff i j)) i = x i + capacityPosNeg f x i j := by
    rw [capacityPosNeg_eq_arcCapacity]
    change x i + c * arcReal (arcDiff i j) i = x i + c
    simp only [arcReal_apply, arcDiff_apply, hij, ↓reduceIte]
    push_cast; ring
  linarith [hc2.2.2.2.2.1, hc2.2.2.2.2.2]

/-- Claim II analog for `a = e_i - e_j ∈ ℋ(x)` (`i ≠ j`), `j ∈ sat^{(-)}(x)`,
`i ∈ dep(x, -j)^-`: proves all four tight-set memberships and coordinate formulas for `x(j)`,
`x'(j)`. -/
theorem claimII_posNeg_neg {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcDiff i j ∈ (vertexHasse f x).arcs)
    (hj : j ∈ satNeg f x) (hi : i ∈ (depNeg f x j).neg) :
    let D := depNeg f x j
    let x' := x + arcCapacity f x (arcDiff i j) • arcReal (arcDiff i j)
    D ∈ tightFamily f x ∧
    D.erase j ∈ tightFamily f x ∧
    (D.erase j).erase i ∈ tightFamily f x' ∧
    D.erase i ∈ tightFamily f x' ∧
    -x j = f D - f (D.erase j) ∧
    -x' j = f (D.erase i) - f ((D.erase j).erase i) := by
  intro D x'
  have ha_b : IsBidirectedBoundary (arcDiff i j) := isBidirectedBoundary_arcDiff hij
  obtain ⟨hx'_ext, hG', hinter, hnegaH', htc_eq⟩ := step_hasse_unpack hf hx ha ha_b rfl
  have ⟨hDj, hjj, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hj
  have hiD : i ∈ D.neg := hi
  have hC22 : D.erase j ∈ tightFamily f x := erase_depNeg_mem_tightFamily hf hx hj
  have hDj' : D ∈ tightFamily f x' := by
    have hdot0 : dotInt (arcDiff i j) D.charVec = 0 := by
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hiD, SignedSubset.charVec_of_mem_neg hjj]
      omega
    have hmem : D ∈ tightFamily f x ∩ tightFamily f x' := hinter.symm ▸ ⟨hDj, hdot0⟩
    exact hmem.2
  have hmem_tc_x : ∀ v ∈ (vertexSignedPoset f x).arcs,
      v ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x).addNegArc (arcDiff i j) ha_b).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
  have hmem_tc_x' : ∀ v ∈ (vertexSignedPoset f x').arcs,
      v ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [htc_eq, augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x').addNegArc (-arcDiff i j) ha_b.neg).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inr hv))
  have hrev_tc : arcDiff j i ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs := by
    rw [augmentGraph_eq_addNegArc]
    have hmem :
        -arcDiff i j ∈
          ((vertexSignedPoset f x).addNegArc (arcDiff i j) ha_b).transitiveClosure.arcs :=
      ((vertexSignedPoset f x).addNegArc (arcDiff i j) ha_b).subset_transitiveClosure
        ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
    simpa [neg_arcDiff] using hmem
  have htc_tr := (BidirectedGraph.isTransitive_iff.1
    (augmentGraph f x (arcDiff i j) ha_b).isTransitive_transitiveClosure).1
  have hC24 : D.erase i ∈ tightFamily f x' := by
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1, BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleD : dotInt v D.charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 D hDj'
    rw [dotInt_erase, SignedSubset.charVec_of_mem_neg hiD]
    by_cases hvi : v i ≤ 0
    · omega
    · push Not at hvi
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvi
        have hai : i = a := by by_contra h; split_ifs at hvi <;> omega
        subst hai
        simp only [dotInt_arcDiff, arcDiff_apply, hab, ↓reduceIte,
          SignedSubset.charVec_of_mem_neg hiD]
        by_cases hb_n : b ∈ D.neg
        · exfalso
          by_cases hbj : b = j
          · subst b
            have hrevG' : -arcDiff i j ∈ (vertexSignedPoset f x').arcs := by
              rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
                (vertexSignedPoset f x').transitiveClosure_eq_self hG'.isTransitive] at hnegaH'
              exact hnegaH'.1
            exact BidirectedGraph.noOpposingArcs_iff.1 hG'.noOpposingArcs _ hv hrevG'
          · have hdiff_bj : arcDiff b j ∈ (vertexSignedPoset f x).arcs := by
              rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
              exact (vertexGraphRaw f x).subset_transitiveClosure
                (mem_vertexGraphRaw_iff.2
                  (Or.inr (Or.inr (Or.inl ⟨b, j, hbj, Or.inr ⟨hj, hb_n⟩, rfl⟩))))
            have hsum : arcDiff b j + arcDiff j i = arcDiff b i := by
              funext k; simp [arcDiff_apply]
            have hopp_bj : OppositelyIncident (arcDiff b j) (arcDiff j i) :=
              oppositelyIncident_iff.2 ⟨j, by simp [arcDiff_apply, Ne.symm hbj, hij.symm]⟩
            have hne_sum : arcDiff b j + arcDiff j i ≠ 0 := by
              rw [hsum]; exact (isBidirectedBoundary_arcDiff (Ne.symm hab)).ne_zero
            have hbi_tc :
                arcDiff b i ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs :=
              hsum ▸ htc_tr _ (hmem_tc_x _ hdiff_bj) _ hrev_tc
                (fun h => not_isSelfloop_arcDiff_of_ne hbj h.1) hopp_bj hne_sum
            have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff i b)).1
              ⟨hmem_tc_x' _ hv, by simpa [neg_arcDiff] using hbi_tc⟩
            rcases hopp with h | h
            · have h1 := congrFun h b
              simp only [arcDiff_apply, ↓reduceIte, Ne.symm hab, hbj] at h1; omega
            · have h1 := congrFun h i
              simp only [arcDiff_apply, Pi.neg_apply, ↓reduceIte, hab, hij] at h1; omega
        · rcases SignedSubset.charVec_range D b with h1 | h1 | h1
          · omega
          · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hb_n
          · omega
      · rw [arcPos_apply] at hvi
        by_cases hab : a = b
        · subst hab
          have hai : i = a := by by_contra h; simp [h] at hvi
          subst hai
          simp only [dotInt_arcPos, arcPos_apply, ↓reduceIte, SignedSubset.charVec_of_mem_neg hiD]
          omega
        · have hor : i = a ∨ i = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvi
          have hstep_p : ∀ k : N, k ≠ i → arcPos i k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcPos i k) D.charVec - arcPos i k i * (-1) ≤ 0 := by
            intro k hki hik
            simp only [dotInt_arcPos, arcPos_apply, hki.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_neg hiD]
            by_cases hk : k ∈ D.pos
            · exfalso
              have hkj : k ≠ j := fun h => Finset.disjoint_right.1 D.disjoint hjj (h ▸ hk)
              have hneg_jk : arcNeg j k ∈ (vertexSignedPoset f x).arcs := by
                rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
                exact (vertexGraphRaw f x).subset_transitiveClosure
                  (mem_vertexGraphRaw_iff.2
                    (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, k, hkj.symm, Or.inl ⟨hj, hk⟩, rfl⟩)))))
              have hsum : arcNeg j k + arcDiff j i = arcNeg i k := by
                funext m; simp [arcNeg_apply, arcDiff_apply]; ring
              have hopp_jk : OppositelyIncident (arcNeg j k) (arcDiff j i) :=
                oppositelyIncident_iff.2
                  ⟨j, by simp [arcNeg_apply, arcDiff_apply, hkj.symm, hij.symm]⟩
              have hne_sum : arcNeg j k + arcDiff j i ≠ 0 := by
                rw [hsum]; exact (isBidirectedBoundary_arcNeg i k).ne_zero
              have hnik_tc :
                  arcNeg i k ∈ (augmentGraph f x (arcDiff i j) ha_b).transitiveClosure.arcs :=
                hsum ▸ htc_tr _ (hmem_tc_x _ hneg_jk) _ hrev_tc
                  (fun h => not_isSelfloop_arcNeg_of_ne hkj.symm h.1) hopp_jk hne_sum
              have hopp := (opposing_pair_augmentGraph_iff hx ha (arcPos i k)).1
                ⟨hmem_tc_x' _ hik, by simpa [neg_arcPos] using hnik_tc⟩
              rcases hopp with h | h
              · have h1 := congrFun h k
                simp only [arcPos_apply, arcDiff_apply, ↓reduceIte, hki] at h1
                split_ifs at h1 <;> omega
              · have h1 := congrFun h i
                simp only [arcPos_apply, Pi.neg_apply, arcDiff_apply, ↓reduceIte, hki.symm,
                  hij] at h1
                omega
            · rcases SignedSubset.charVec_range D k with h1 | h1 | h1
              · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) hk
              · omega
              · omega
          rcases hor with rfl | rfl
          · exact hstep_p b (Ne.symm hab) hv
          · rw [arcPos_comm] at hv ⊢
            exact hstep_p a hab hv
      · rw [arcNeg_apply] at hvi; split_ifs at hvi <;> omega
  have hcomm_erase : (D.erase j).erase i = (D.erase i).erase j := by
    ext k <;> simp [Finset.erase_right_comm]
  have hC23 : (D.erase j).erase i ∈ tightFamily f x' := by
    rw [hcomm_erase, ← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1,
      BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleDi : dotInt v (D.erase i).charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 _ hC24
    have hjj_i : j ∈ (D.erase i).neg := by
      rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2 ⟨hij.symm, hjj⟩
    rw [dotInt_erase, SignedSubset.charVec_of_mem_neg hjj_i]
    by_cases hvj : v j ≤ 0
    · omega
    · push Not at hvj
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvj
        have haj : j = a := by by_contra h; split_ifs at hvj <;> omega
        subst haj
        simp only [dotInt_arcDiff, arcDiff_apply, hab, ↓reduceIte,
          SignedSubset.charVec_of_mem_neg hjj_i]
        by_cases hb_n : b ∈ (D.erase i).neg
        · exfalso
          have hbi : b ≠ i := (Finset.mem_erase.1 (SignedSubset.neg_erase D i ▸ hb_n)).1
          have hbD : b ∈ D.neg := (Finset.mem_erase.1 (SignedSubset.neg_erase D i ▸ hb_n)).2
          have harc : arcDiff b j ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inl ⟨b, j, Ne.symm hab, Or.inr ⟨hj, hbD⟩, rfl⟩))))
          have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff b j)).1
            ⟨hmem_tc_x _ harc, by simpa [neg_arcDiff] using hmem_tc_x' _ hv⟩
          rcases hopp with h | h
          · have h1 := congrFun h b
            simp only [arcDiff_apply, ↓reduceIte, Ne.symm hab, hbi] at h1; omega
          · have h1 := congrFun h j
            simp only [arcDiff_apply, Pi.neg_apply, ↓reduceIte, hab, hij.symm] at h1; omega
        · rcases SignedSubset.charVec_range (D.erase i) b with h1 | h1 | h1
          · omega
          · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hb_n
          · omega
      · rw [arcPos_apply] at hvj
        by_cases hab : a = b
        · subst hab
          have haj : j = a := by by_contra h; simp [h] at hvj
          subst haj
          simp only [dotInt_arcPos, arcPos_apply, ↓reduceIte, SignedSubset.charVec_of_mem_neg hjj_i]
          omega
        · have hor : j = a ∨ j = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvj
          have hstep_p : ∀ k : N, k ≠ j → arcPos j k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcPos j k) (D.erase i).charVec - arcPos j k j * (-1) ≤ 0 := by
            intro k hkj hjk
            simp only [dotInt_arcPos, arcPos_apply, hkj.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_neg hjj_i]
            by_cases hk : k ∈ (D.erase i).pos
            · exfalso
              have hkD : k ∈ D.pos := (Finset.mem_erase.1 (SignedSubset.pos_erase D i ▸ hk)).2
              have harc : arcNeg j k ∈ (vertexSignedPoset f x).arcs := by
                rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
                exact (vertexGraphRaw f x).subset_transitiveClosure
                  (mem_vertexGraphRaw_iff.2
                    (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, k, hkj.symm, Or.inl ⟨hj, hkD⟩, rfl⟩)))))
              have hopp := (opposing_pair_augmentGraph_iff hx ha (arcNeg j k)).1
                ⟨hmem_tc_x _ harc, by simpa [neg_arcNeg] using hmem_tc_x' _ hjk⟩
              rcases hopp with h | h
              · have h1 := congrFun h k
                simp only [arcNeg_apply, arcDiff_apply, ↓reduceIte, hkj] at h1
                split_ifs at h1 <;> omega
              · have h1 := congrFun h j
                simp only [arcNeg_apply, Pi.neg_apply, arcDiff_apply, ↓reduceIte, hkj.symm,
                  hij.symm] at h1
                omega
            · rcases SignedSubset.charVec_range (D.erase i) k with h1 | h1 | h1
              · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) hk
              · omega
              · omega
          rcases hor with rfl | rfl
          · exact hstep_p b (Ne.symm hab) hv
          · rw [arcPos_comm] at hv ⊢
            exact hstep_p a hab hv
      · rw [arcNeg_apply] at hvj; split_ifs at hvj <;> omega
  have hxj : -x j = f D - f (D.erase j) := by
    have h := evalSigned_sub_erase_of_mem_neg x hjj
    rw [mem_tightFamily_iff.1 hDj, mem_tightFamily_iff.1 hC22] at h
    exact h.symm
  have hx'j : -x' j = f (D.erase i) - f ((D.erase j).erase i) := by
    have hjj_i : j ∈ (D.erase i).neg := by
      rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2 ⟨hij.symm, hjj⟩
    have h := evalSigned_sub_erase_of_mem_neg x' hjj_i
    rw [← hcomm_erase, mem_tightFamily_iff.1 hC24, mem_tightFamily_iff.1 hC23] at h
    exact h.symm
  exact ⟨hDj, hC22, hC23, hC24, hxj, hx'j⟩

/-- Constant-oracle capacity formula for `e_i - e_j ∈ ℋ(x)` (`i ≠ j`), `j ∈ sat^{(-)}(x)`,
`i ∈ dep(x, -j)^-`. -/
theorem capacity_posNeg_eq_of_neg {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcDiff i j ∈ (vertexHasse f x).arcs)
    (hj : j ∈ satNeg f x) (hi : i ∈ (depNeg f x j).neg) :
    capacityPosNeg f x i j =
      f ((depNeg f x j).erase j) + f ((depNeg f x j).erase i) -
        f (((depNeg f x j).erase j).erase i) - f (depNeg f x j) := by
  have hc2 := claimII_posNeg_neg hf hx hij ha hj hi
  set c := arcCapacity f x (arcDiff i j)
  have hstep_j : (x + c • arcReal (arcDiff i j)) j = x j - capacityPosNeg f x i j := by
    rw [capacityPosNeg_eq_arcCapacity]
    change x j + c * arcReal (arcDiff i j) j = x j - c
    simp only [arcReal_apply, arcDiff_apply, hij.symm, ↓reduceIte]
    push_cast; ring
  linarith [hc2.2.2.2.2.1, hc2.2.2.2.2.2]

end SignedNonSelfloopCapacity

end Papers.arxiv_2405_01039
