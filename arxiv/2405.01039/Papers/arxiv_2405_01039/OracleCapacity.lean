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


public import Papers.arxiv_2405_01039.OracleData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Oracle Capacity Evaluator and Selfloop Orthant Construction

This module implements `computeCapacityM`, evaluating the arc capacity `arcCapacity f x a` for
any Hasse arc `a ∈ ℋ(x)` in `O(n)` elementary operations and at most `4` bisubmodular oracle calls
via Lemma `capacity` (`Capacity.lean`) and `CapacitySigned.lean`.

For selfloop arcs `±2 e_i ∈ ℋ(x)`, we construct the flipped orthant `selfloopOrthant d i` in
`O(n)` time (zero oracle calls) from `VertexOracleData` and prove that both `O'` and `O'.erase i`
belong to `ℱ(x)`.

## Main definitions

* `selfloopOrthant`: `O(n)` zero-oracle construction of an orthant `O' ∈ ℱ(x)` with
  `O'.erase i ∈ ℱ(x)` whenever `±2 e_i ∈ ℋ(x)`.
* `computeCapacityM`: Evaluates `arcCapacity f x a` in `≤ 2*n + 8` ticks (`≤ 4` oracle queries).

## Main results

* `selfloopOrthant_posSelfloop_spec`, `selfloopOrthant_negSelfloop_spec`
* `computeCapacityM_time_le`, `computeCapacityM_spec`
-/

public section

namespace Papers.arxiv_2405_01039

open Cslib.Algorithms.Lean Finset Set

section OracleCapacity

variable {n : ℕ}

/-! ### Selfloop orthant construction for constant-oracle capacity evaluation -/

/-- Given `d : VertexOracleData n` and a coordinate `i`, construct the orthant `O'` obtained by
flipping the strict orthant-upset `U(i) \ {i}` of `i` in `d.orthant`. When `±2 e_i ∈ ℋ(x)`, both
`O'` and `O'.erase i` belong to `ℱ(x)` (allowing Lemma `capacity` eqs. `eq:c-2i`/`eq:c-2in` to
evaluate `c(x, ±i, ±i)` in 3 oracle calls). -/
noncomputable def selfloopOrthant (d : VertexOracleData n) (i : Fin n) : SignedSubset (Fin n) :=
  let chainDep := fun k => if k ∈ d.orthant.pos then d.depPosTbl k else d.depNegTbl k
  flipSubset d.orthant ((orthantUpset chainDep i).erase i)

theorem selfloopOrthant_posSelfloop_spec {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x)
    {i : Fin n} (ha : arcPos i i ∈ (vertexHasse f x).arcs) :
    let O' := selfloopOrthant d i
    IsOrthant O' ∧ i ∉ O'.pos ∧ O' ∈ tightFamily f x ∧ O'.erase i ∈ tightFamily f x := by
  intro O'
  set O := d.orthant
  have hO : IsOrthant O := hd.isOrthant
  have hOtight : O ∈ tightFamily f x := hd.orthant_mem_tightFamily
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  have hH := (mem_hasseDiagram_iff_not_decomp hT).1 (vertexHasse_eq_hasseDiagram f x ▸ ha)
  have hG_i : arcPos i i ∈ (vertexSignedPoset f x).arcs := hH.1
  have hno_decomp := hH.2.1
  have hi_notPos : i ∉ satPos f x := (arcPos_self_mem_vertexSignedPoset_iff hx.1).1 hG_i
  have hi_notOpos : i ∉ O.pos := fun h =>
    hi_notPos ((mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, h⟩)
  have hi_Oneg : i ∈ O.neg := (isOrthant_iff.1 hO i).resolve_left hi_notOpos
  set chainDep := fun k => if k ∈ O.pos then d.depPosTbl k else d.depNegTbl k
  set U := orthantUpset chainDep i
  have hchainDep : ∀ k : Fin n,
      chainDep k = if k ∈ O.pos then depPos f x k else depNeg f x k := by
    intro k
    by_cases hkp : k ∈ O.pos
    · simp only [chainDep, hkp, ↓reduceIte]
      exact hd.depPos_eq ((mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩)
    · simp only [chainDep, hkp, ↓reduceIte]
      have hkn : k ∈ O.neg := (isOrthant_iff.1 hO k).resolve_left hkp
      exact hd.depNeg_eq ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩)
  have hO'_orth : IsOrthant O' := isOrthant_flipSubset hO (U.erase i)
  have hi_not_O'pos : i ∉ O'.pos := by
    simp only [O', selfloopOrthant, mem_flipSubset_pos, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true, and_true, and_false, or_false]
    exact hi_notOpos
  have hraw : ∀ v ∈ (vertexGraphRaw f x).arcs, v ∈ (vertexSignedPoset f x).arcs := fun v hv => by
    rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
    exact (vertexGraphRaw f x).subset_transitiveClosure hv
  have haddG : ∀ {u v : Fin n → ℤ},
      u ∈ (vertexSignedPoset f x).arcs → v ∈ (vertexSignedPoset f x).arcs →
      ¬ (IsSelfloop u ∧ IsSelfloop v) → OppositelyIncident u v →
      u + v ∈ (vertexSignedPoset f x).arcs := fun {u v} hu hv hns hop =>
    (BidirectedGraph.isTransitive_iff.1 hT).1 u hu v hv hns hop fun h0 =>
      BidirectedGraph.noOpposingArcs_iff.1 (isSignedPoset_vertexSignedPoset hx).noOpposingArcs u hu
        (show -u ∈ (vertexSignedPoset f x).arcs from (eq_neg_of_add_eq_zero_right h0) ▸ hv)
  have hnot_both : ∀ k : Fin n, i ≠ k →
      arcPos i k ∈ (vertexSignedPoset f x).arcs →
      arcDiff i k ∈ (vertexSignedPoset f x).arcs → False := by
    intro k hik hp hdiff
    apply hno_decomp (arcPos i k) hp (arcDiff i k) hdiff
      (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hik hsl)
    · exact oppositelyIncident_iff.2 ⟨k, by
        simp only [arcPos_apply, arcDiff_apply, Ne.symm hik, ↓reduceIte]; norm_num⟩
    · funext r; simp only [Pi.add_apply, arcPos_apply, arcDiff_apply]; ring
  have hU_arc : ∀ k ∈ U, k ≠ i →
      (k ∈ O.pos → arcPos i k ∈ (vertexSignedPoset f x).arcs) ∧
      (k ∈ O.neg → arcDiff i k ∈ (vertexSignedPoset f x).arcs) := by
    intro k hkU hki
    have hi_in : i ∈ (chainDep k).support := (mem_orthantUpset _ _ _).1 hkU
    rw [hchainDep k] at hi_in
    constructor
    · intro hkp
      simp only [hkp, ↓reduceIte] at hi_in
      have hks := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩
      have hi_neg : i ∈ (depPos f x k).neg := by
        rcases SignedSubset.mem_support.1 hi_in with hp | hn
        · exact absurd ((mem_satPos_iff_exists_mem_tightFamily hx.1).2
            ⟨_, (depPos_mem_tightFamily hf.isBisubmodular hx.1 hks).1, hp⟩) hi_notPos
        · exact hn
      rw [arcPos_comm]
      exact hraw _ (mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, i, hki, Or.inl ⟨hks, hi_neg⟩, rfl⟩)))))
    · intro hkn
      have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
      simp only [hnp, ↓reduceIte] at hi_in
      have hks := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩
      have hi_neg : i ∈ (depNeg f x k).neg := by
        rcases SignedSubset.mem_support.1 hi_in with hp | hn
        · exact absurd ((mem_satPos_iff_exists_mem_tightFamily hx.1).2
            ⟨_, (depNeg_mem_tightFamily hf.isBisubmodular hx.1 hks).1, hp⟩) hi_notPos
        · exact hn
      exact hraw _ (mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inr (Or.inl ⟨i, k, Ne.symm hki, Or.inr ⟨hks, hi_neg⟩, rfl⟩))))
  have hM_cv : ∀ r : Fin n, (O'.erase i).charVec r =
      if r = i then 0 else if r ∈ U then -O.charVec r else O.charVec r := by
    intro r
    rw [SignedSubset.charVec_erase]
    by_cases hri : r = i
    · simp [hri]
    · simp only [hri, ↓reduceIte]
      change (flipSubset O (U.erase i)).charVec r = _
      rw [charVec_flipSubset hO (U.erase i) r]
      simp [Finset.mem_erase, hri]
  have hM_tight : O'.erase i ∈ tightFamily f x := by
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hO_dot : dotInt v O.charVec ≤ 0 :=
      (mem_vertexSignedPoset_iff.1 hv).2 O hOtight
    have hmem_U_of_pos : ∀ k : Fin n, k ∈ O.pos →
        arcPos i k ∈ (vertexSignedPoset f x).arcs → k ∈ U := by
      intro k hkp harc
      have hks := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩
      have ⟨hD, hkD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hks
      have hdot := (mem_vertexSignedPoset_iff.1 harc).2 _ hD
      rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hkD] at hdot
      simp only [U, mem_orthantUpset,
        hchainDep k, hkp, ↓reduceIte]
      rcases SignedSubset.charVec_range (depPos f x k) i with h | h | h
      · omega
      · exact SignedSubset.mem_support.2 (Or.inr (SignedSubset.charVec_eq_neg_one_iff.1 h))
      · omega
    have hmem_U_of_neg : ∀ k : Fin n, k ∈ O.neg →
        arcDiff i k ∈ (vertexSignedPoset f x).arcs → k ∈ U := by
      intro k hkn harc
      have hks := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩
      have ⟨hD, hkD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hks
      have hdot := (mem_vertexSignedPoset_iff.1 harc).2 _ hD
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hkD] at hdot
      have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
      simp only [U, mem_orthantUpset,
        hchainDep k, hnp, ↓reduceIte]
      rcases SignedSubset.charVec_range (depNeg f x k) i with h | h | h
      · omega
      · exact SignedSubset.mem_support.2 (Or.inr (SignedSubset.charVec_eq_neg_one_iff.1 h))
      · omega
    have hU_of_le : ∀ {a b : Fin n}, a ∈ U → chainDep a ≤ chainDep b → b ∈ U := by
      intro a b haU hle
      simp only [U, mem_orthantUpset] at haU ⊢
      exact SignedSubset.support_mono hle haU
    rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · -- `v = arcDiff a b`, `a ≠ b`.
      rw [dotInt_arcDiff, hM_cv a, hM_cv b]
      by_cases hai : a = i
      · subst hai
        simp only [↓reduceIte, Ne.symm hab, zero_sub]
        by_cases hbU : b ∈ U
        · simp only [hbU, ↓reduceIte, neg_neg]
          rcases isOrthant_iff.1 hO b with hbp | hbn
          · exact False.elim (hnot_both b hab ((hU_arc b hbU (Ne.symm hab)).1 hbp) hv)
          · rw [SignedSubset.charVec_of_mem_neg hbn]; omega
        · simp only [hbU, ↓reduceIte]
          rcases isOrthant_iff.1 hO b with hbp | hbn
          · rw [SignedSubset.charVec_of_mem_pos hbp]; omega
          · exact absurd (hmem_U_of_neg b hbn hv) hbU
      · by_cases hbi : b = i
        · subst hbi
          simp only [hai, ↓reduceIte, sub_zero]
          have hpos_ia : arcPos b a ∈ (vertexSignedPoset f x).arcs := by
            have h1 := haddG hG_i hv (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hab hsl)
              (oppositelyIncident_iff.2 ⟨b, by
                simp only [arcPos_apply, arcDiff_apply, Ne.symm hai, ↓reduceIte]; norm_num⟩)
            have heq : arcPos b b + arcDiff a b = arcPos b a := by
              funext r; simp only [Pi.add_apply, arcPos_apply, arcDiff_apply]; ring
            exact heq ▸ h1
          by_cases haU : a ∈ U
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · rw [SignedSubset.charVec_of_mem_pos hap]; omega
            · exact False.elim (hnot_both a (Ne.symm hai) hpos_ia ((hU_arc a haU hai).2 han))
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · exact absurd (hmem_U_of_pos a hap hpos_ia) haU
            · rw [SignedSubset.charVec_of_mem_neg han]; omega
        · simp only [hai, hbi, ↓reduceIte]
          by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
          · simp only [haU, hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han <;>
              rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
            · exfalso
              have h1 := (hU_arc a haU hai).2 han
              have h2 := (hU_arc b hbU hbi).1 hbp
              have h3 : arcDiff i b ∈ (vertexSignedPoset f x).arcs := by
                have hsum := haddG h1 hv
                  (fun ⟨hsl, _⟩ => not_isSelfloop_arcDiff_of_ne (Ne.symm hai) hsl)
                  (oppositelyIncident_iff.2 ⟨a, by
                    simp only [arcDiff_apply, hai, hab, ↓reduceIte]; norm_num⟩)
                have heq : arcDiff i a + arcDiff a b = arcDiff i b := by
                  funext r; simp only [Pi.add_apply, arcDiff_apply]; ring
                exact heq ▸ hsum
              exact hnot_both b (Ne.symm hbi) h2 h3
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
          · simp only [haU, hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han <;>
              rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
            · exfalso
              have hbs := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbn⟩
              have ⟨hDb, hbD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hbs
              have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDb
              rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hbD] at hdot
              have ha_in : a ∈ (depNeg f x b).neg := by
                rcases SignedSubset.charVec_range (depNeg f x b) a with h | h | h
                · omega
                · exact SignedSubset.charVec_eq_neg_one_iff.1 h
                · omega
              have has := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, han⟩
              have hle : chainDep a ≤ chainDep b := by
                rw [hchainDep a, hchainDep b]
                simp only [Finset.disjoint_right.1 O.disjoint han,
                  Finset.disjoint_right.1 O.disjoint hbn, ↓reduceIte]
                exact (depNeg_mem_tightFamily hf.isBisubmodular hx.1 has).2.2 _ hDb ha_in
              exact hbU (hU_of_le haU hle)
          · simp only [haU, hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han <;>
              rcases isOrthant_iff.1 hO b with hbp | hbn
            · exfalso
              have has := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hap⟩
              have ⟨hDa, haD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 has
              have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDa
              rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos haD] at hdot
              have hb_in : b ∈ (depPos f x a).pos := by
                rcases SignedSubset.charVec_range (depPos f x a) b with h | h | h
                · exact SignedSubset.charVec_eq_one_iff.1 h
                · omega
                · omega
              have hbs := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbp⟩
              have hle : chainDep b ≤ chainDep a := by
                rw [hchainDep a, hchainDep b]
                simp only [hap, hbp, ↓reduceIte]
                exact (depPos_mem_tightFamily hf.isBisubmodular hx.1 hbs).2.2 _ hDa hb_in
              exact haU (hU_of_le hbU hle)
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
          · simp only [haU, hbU, ↓reduceIte]; rwa [dotInt_arcDiff] at hO_dot
    · -- `v = arcPos a b`.
      rw [dotInt_arcPos, hM_cv a, hM_cv b]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · simp [hai]
        · simp only [hai, ↓reduceIte]
          by_cases haU : a ∈ U
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · rw [SignedSubset.charVec_of_mem_pos hap]; omega
            · exfalso
              have h1 := (hU_arc a haU hai).2 han
              have h2 : arcPos i a ∈ (vertexSignedPoset f x).arcs := by
                have hsum := haddG hv h1
                  (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne (Ne.symm hai) hsl)
                  (oppositelyIncident_iff.2 ⟨a, by simp [arcPos_apply, arcDiff_apply, hai]⟩)
                have heq : arcPos a a + arcDiff i a = arcPos i a := by
                  funext r; simp only [Pi.add_apply, arcPos_apply, arcDiff_apply]; ring
                exact heq ▸ hsum
              exact hnot_both a (Ne.symm hai) h2 h1
          · simp only [haU, ↓reduceIte]; rwa [dotInt_arcPos] at hO_dot
      · by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte, Ne.symm hab, zero_add]
          by_cases hbU : b ∈ U
          · simp only [hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hbp]; omega
            · exact False.elim (hnot_both b hab hv ((hU_arc b hbU (Ne.symm hab)).2 hbn))
          · simp only [hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · exact absurd (hmem_U_of_pos b hbp hv) hbU
            · rw [SignedSubset.charVec_of_mem_neg hbn]; omega
        · by_cases hbi : b = i
          · subst hbi
            simp only [hai, ↓reduceIte, add_zero]
            have hv' : arcPos b a ∈ (vertexSignedPoset f x).arcs := arcPos_comm a b ▸ hv
            by_cases haU : a ∈ U
            · simp only [haU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han
              · rw [SignedSubset.charVec_of_mem_pos hap]; omega
              · exact False.elim (hnot_both a (Ne.symm hai) hv' ((hU_arc a haU hai).2 han))
            · simp only [haU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han
              · exact absurd (hmem_U_of_pos a hap hv') haU
              · rw [SignedSubset.charVec_of_mem_neg han]; omega
          · simp only [hai, hbi, ↓reduceIte]
            by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · exfalso
                have h1 := (hU_arc a haU hai).2 han
                have h2 := (hU_arc b hbU hbi).2 hbn
                have h3 : arcPos i b ∈ (vertexSignedPoset f x).arcs := by
                  have hsum := haddG hv h1
                    (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne (Ne.symm hai) hsl)
                    (oppositelyIncident_iff.2 ⟨a, by
                      simp only [arcPos_apply, arcDiff_apply, hab, hai, ↓reduceIte]; norm_num⟩)
                  have heq : arcPos a b + arcDiff i a = arcPos i b := by
                    funext r; simp only [Pi.add_apply, arcPos_apply, arcDiff_apply]; ring
                  exact heq ▸ hsum
                exact hnot_both b (Ne.symm hbi) h3 h2
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · exfalso
                have hbs := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbp⟩
                have ⟨hDb, hbD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hbs
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDb
                rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hbD] at hdot
                have ha_in : a ∈ (depPos f x b).neg := by
                  rcases SignedSubset.charVec_range (depPos f x b) a with h | h | h
                  · omega
                  · exact SignedSubset.charVec_eq_neg_one_iff.1 h
                  · omega
                have has := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, han⟩
                have hle : chainDep a ≤ chainDep b := by
                  rw [hchainDep a, hchainDep b]
                  simp only [Finset.disjoint_right.1 O.disjoint han, hbp, ↓reduceIte]
                  exact (depNeg_mem_tightFamily hf.isBisubmodular hx.1 has).2.2 _ hDb ha_in
                exact hbU (hU_of_le haU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · exfalso
                have has := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hap⟩
                have ⟨hDa, haD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 has
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDa
                rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos haD] at hdot
                have hb_in : b ∈ (depPos f x a).neg := by
                  rcases SignedSubset.charVec_range (depPos f x a) b with h | h | h
                  · omega
                  · exact SignedSubset.charVec_eq_neg_one_iff.1 h
                  · omega
                have hbs := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbn⟩
                have hle : chainDep b ≤ chainDep a := by
                  rw [hchainDep a, hchainDep b]
                  simp only [hap, Finset.disjoint_right.1 O.disjoint hbn, ↓reduceIte]
                  exact (depNeg_mem_tightFamily hf.isBisubmodular hx.1 hbs).2.2 _ hDa hb_in
                exact haU (hU_of_le hbU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]; rwa [dotInt_arcPos] at hO_dot
    · -- `v = arcNeg a b`.
      rw [dotInt_arcNeg, hM_cv a, hM_cv b]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · simp [hai]
        · simp only [hai, ↓reduceIte]
          by_cases haU : a ∈ U
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · exfalso
              have h1 := (hU_arc a haU hai).1 hap
              have h2 : arcDiff i a ∈ (vertexSignedPoset f x).arcs := by
                have hsum := haddG h1 hv
                  (fun ⟨hsl, _⟩ => not_isSelfloop_arcPos_of_ne (Ne.symm hai) hsl)
                  (oppositelyIncident_iff.2 ⟨a, by simp [arcPos_apply, arcNeg_apply, hai]⟩)
                have heq : arcPos i a + arcNeg a a = arcDiff i a := by
                  funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]
                  ring
                exact heq ▸ hsum
              exact hnot_both a (Ne.symm hai) h1 h2
            · rw [SignedSubset.charVec_of_mem_neg han]; omega
          · simp only [haU, ↓reduceIte]; rwa [dotInt_arcNeg] at hO_dot
      · by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte, Ne.symm hab, zero_add]
          have hdiff_ib : arcDiff a b ∈ (vertexSignedPoset f x).arcs := by
            have hsum := haddG hG_i hv (fun ⟨_, hsl⟩ => not_isSelfloop_arcNeg_of_ne hab hsl)
              (oppositelyIncident_iff.2 ⟨a, by
                simp only [arcPos_apply, arcNeg_apply, hab, ↓reduceIte]; norm_num⟩)
            have heq : arcPos a a + arcNeg a b = arcDiff a b := by
              funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
            exact heq ▸ hsum
          by_cases hbU : b ∈ U
          · simp only [hbU, ↓reduceIte, neg_neg]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · exact False.elim (hnot_both b hab ((hU_arc b hbU (Ne.symm hab)).1 hbp) hdiff_ib)
            · rw [SignedSubset.charVec_of_mem_neg hbn]; omega
          · simp only [hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hbp]; omega
            · exact absurd (hmem_U_of_neg b hbn hdiff_ib) hbU
        · by_cases hbi : b = i
          · subst hbi
            simp only [hai, ↓reduceIte, add_zero]
            have hdiff_ia : arcDiff b a ∈ (vertexSignedPoset f x).arcs := by
              have hsum := haddG hG_i (arcNeg_comm a b ▸ hv)
                (fun ⟨_, hsl⟩ => not_isSelfloop_arcNeg_of_ne (Ne.symm hai) hsl)
                (oppositelyIncident_iff.2 ⟨b, by
                  simp only [arcPos_apply, arcNeg_apply, Ne.symm hai, ↓reduceIte]; norm_num⟩)
              have heq : arcPos b b + arcNeg b a = arcDiff b a := by
                funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
              exact heq ▸ hsum
            by_cases haU : a ∈ U
            · simp only [haU, ↓reduceIte, neg_neg]
              rcases isOrthant_iff.1 hO a with hap | han
              · exact False.elim (hnot_both a (Ne.symm hai) ((hU_arc a haU hai).1 hap) hdiff_ia)
              · rw [SignedSubset.charVec_of_mem_neg han]; omega
            · simp only [haU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han
              · rw [SignedSubset.charVec_of_mem_pos hap]; omega
              · exact absurd (hmem_U_of_neg a han hdiff_ia) haU
          · simp only [hai, hbi, ↓reduceIte]
            by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · exfalso
                have h1 := (hU_arc a haU hai).1 hap
                have h2 := (hU_arc b hbU hbi).1 hbp
                have h3 : arcDiff i b ∈ (vertexSignedPoset f x).arcs := by
                  have hsum := haddG h1 hv
                    (fun ⟨hsl, _⟩ => not_isSelfloop_arcPos_of_ne (Ne.symm hai) hsl)
                    (oppositelyIncident_iff.2 ⟨a, by
                      simp only [arcPos_apply, arcNeg_apply, hab, hai, ↓reduceIte]; norm_num⟩)
                  have heq : arcPos i a + arcNeg a b = arcDiff i b := by
                    funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]
                    ring
                  exact heq ▸ hsum
                exact hnot_both b (Ne.symm hbi) h2 h3
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · exfalso
                have hbs := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbn⟩
                have ⟨hDb, hbD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hbs
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDb
                rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hbD] at hdot
                have ha_in : a ∈ (depNeg f x b).pos := by
                  rcases SignedSubset.charVec_range (depNeg f x b) a with h | h | h
                  · exact SignedSubset.charVec_eq_one_iff.1 h
                  · omega
                  · omega
                have has := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hap⟩
                have hle : chainDep a ≤ chainDep b := by
                  rw [hchainDep a, hchainDep b]
                  simp only [hap, Finset.disjoint_right.1 O.disjoint hbn, ↓reduceIte]
                  exact (depPos_mem_tightFamily hf.isBisubmodular hx.1 has).2.2 _ hDb ha_in
                exact hbU (hU_of_le haU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · exfalso
                have has := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, han⟩
                have ⟨hDa, haD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 has
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDa
                rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg haD] at hdot
                have hb_in : b ∈ (depNeg f x a).pos := by
                  rcases SignedSubset.charVec_range (depNeg f x a) b with h | h | h
                  · exact SignedSubset.charVec_eq_one_iff.1 h
                  · omega
                  · omega
                have hbs := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbp⟩
                have hle : chainDep b ≤ chainDep a := by
                  rw [hchainDep a, hchainDep b]
                  simp only [Finset.disjoint_right.1 O.disjoint han, hbp, ↓reduceIte]
                  exact (depPos_mem_tightFamily hf.isBisubmodular hx.1 hbs).2.2 _ hDa hb_in
                exact haU (hU_of_le hbU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]; rwa [dotInt_arcNeg] at hO_dot
  have hO'_tight : O' ∈ tightFamily f x := by
    have hconf : (O'.erase i).conformalUnion O = O' := by
      ext k
      · simp only [SignedSubset.mem_conformalUnion_pos, SignedSubset.pos_erase,
          SignedSubset.neg_erase, Finset.mem_erase]
        by_cases hki : k = i
        · subst hki; simp [hi_notOpos, hi_not_O'pos]
        · rcases isOrthant_iff.1 hO'_orth k with hp | hn
          · simp [hki, hp]
          · simp [hki, hn, Finset.disjoint_right.1 O'.disjoint hn]
      · simp only [SignedSubset.mem_conformalUnion_neg, SignedSubset.pos_erase,
          SignedSubset.neg_erase, Finset.mem_erase]
        by_cases hki : k = i
        · subst hki
          have hi_neg' : k ∈ O'.neg := (isOrthant_iff.1 hO'_orth k).resolve_left hi_not_O'pos
          simp [hi_Oneg, hi_neg']
        · rcases isOrthant_iff.1 hO'_orth k with hp | hn
          · simp [hki, hp, Finset.disjoint_left.1 O'.disjoint hp]
          · simp [hki, hn]
    exact hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hM_tight hOtight
  exact ⟨hO'_orth, hi_not_O'pos, hO'_tight, hM_tight⟩

theorem selfloopOrthant_negSelfloop_spec {f : SignedSubset (Fin n) → ℝ}
    (hf : IsBisubmodularSystem f) {x : Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x)
    {i : Fin n} (ha : arcNeg i i ∈ (vertexHasse f x).arcs) :
    let O' := selfloopOrthant d i
    IsOrthant O' ∧ i ∈ O'.pos ∧ O' ∈ tightFamily f x ∧ O'.erase i ∈ tightFamily f x := by
  intro O'
  set O := d.orthant
  have hO : IsOrthant O := hd.isOrthant
  have hOtight : O ∈ tightFamily f x := hd.orthant_mem_tightFamily
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  have hH := (mem_hasseDiagram_iff_not_decomp hT).1 (vertexHasse_eq_hasseDiagram f x ▸ ha)
  have hG_i : arcNeg i i ∈ (vertexSignedPoset f x).arcs := hH.1
  have hno_decomp := hH.2.1
  have hi_notNeg : i ∉ satNeg f x := (arcNeg_self_mem_vertexSignedPoset_iff hx.1).1 hG_i
  have hi_notOneg : i ∉ O.neg := fun h =>
    hi_notNeg ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, h⟩)
  have hi_Opos : i ∈ O.pos := (isOrthant_iff.1 hO i).resolve_right hi_notOneg
  set chainDep := fun k => if k ∈ O.pos then d.depPosTbl k else d.depNegTbl k
  set U := orthantUpset chainDep i
  have hchainDep : ∀ k : Fin n,
      chainDep k = if k ∈ O.pos then depPos f x k else depNeg f x k := by
    intro k
    by_cases hkp : k ∈ O.pos
    · simp only [chainDep, hkp, ↓reduceIte]
      exact hd.depPos_eq ((mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩)
    · simp only [chainDep, hkp, ↓reduceIte]
      have hkn : k ∈ O.neg := (isOrthant_iff.1 hO k).resolve_left hkp
      exact hd.depNeg_eq ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩)
  have hO'_orth : IsOrthant O' := isOrthant_flipSubset hO (U.erase i)
  have hi_O'pos : i ∈ O'.pos := by
    simp only [O', selfloopOrthant, mem_flipSubset_pos, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true, and_true, and_false, or_false]
    exact hi_Opos
  have hraw : ∀ v ∈ (vertexGraphRaw f x).arcs, v ∈ (vertexSignedPoset f x).arcs := fun v hv => by
    rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
    exact (vertexGraphRaw f x).subset_transitiveClosure hv
  have haddG : ∀ {u v : Fin n → ℤ},
      u ∈ (vertexSignedPoset f x).arcs → v ∈ (vertexSignedPoset f x).arcs →
      ¬ (IsSelfloop u ∧ IsSelfloop v) → OppositelyIncident u v →
      u + v ∈ (vertexSignedPoset f x).arcs := fun {u v} hu hv hns hop =>
    (BidirectedGraph.isTransitive_iff.1 hT).1 u hu v hv hns hop fun h0 =>
      BidirectedGraph.noOpposingArcs_iff.1 (isSignedPoset_vertexSignedPoset hx).noOpposingArcs u hu
        (show -u ∈ (vertexSignedPoset f x).arcs from (eq_neg_of_add_eq_zero_right h0) ▸ hv)
  have hnot_both : ∀ k : Fin n, k ≠ i →
      arcNeg i k ∈ (vertexSignedPoset f x).arcs →
      arcDiff k i ∈ (vertexSignedPoset f x).arcs → False := by
    intro k hki hn hdiff
    apply hno_decomp (arcNeg i k) hn (arcDiff k i) hdiff
      (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hki hsl)
    · exact oppositelyIncident_iff.2 ⟨k, by
        simp only [arcNeg_apply, arcDiff_apply, hki, ↓reduceIte]; norm_num⟩
    · funext r; simp only [Pi.add_apply, arcNeg_apply, arcDiff_apply]; ring
  have hU_arc : ∀ k ∈ U, k ≠ i →
      (k ∈ O.pos → arcDiff k i ∈ (vertexSignedPoset f x).arcs) ∧
      (k ∈ O.neg → arcNeg i k ∈ (vertexSignedPoset f x).arcs) := by
    intro k hkU hki
    have hi_in : i ∈ (chainDep k).support := (mem_orthantUpset _ _ _).1 hkU
    rw [hchainDep k] at hi_in
    constructor
    · intro hkp
      simp only [hkp, ↓reduceIte] at hi_in
      have hks := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩
      have hi_pos : i ∈ (depPos f x k).pos := by
        rcases SignedSubset.mem_support.1 hi_in with hp | hn
        · exact hp
        · exact absurd ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2
            ⟨_, (depPos_mem_tightFamily hf.isBisubmodular hx.1 hks).1, hn⟩) hi_notNeg
      exact hraw _ (mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inr (Or.inl ⟨k, i, hki, Or.inl ⟨hks, hi_pos⟩, rfl⟩))))
    · intro hkn
      have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
      simp only [hnp, ↓reduceIte] at hi_in
      have hks := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩
      have hi_pos : i ∈ (depNeg f x k).pos := by
        rcases SignedSubset.mem_support.1 hi_in with hp | hn
        · exact hp
        · exact absurd ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2
            ⟨_, (depNeg_mem_tightFamily hf.isBisubmodular hx.1 hks).1, hn⟩) hi_notNeg
      rw [arcNeg_comm]
      exact hraw _ (mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, i, hki, Or.inl ⟨hks, hi_pos⟩, rfl⟩)))))
  have hM_cv : ∀ r : Fin n, (O'.erase i).charVec r =
      if r = i then 0 else if r ∈ U then -O.charVec r else O.charVec r := by
    intro r
    rw [SignedSubset.charVec_erase]
    by_cases hri : r = i
    · simp [hri]
    · simp only [hri, ↓reduceIte]
      change (flipSubset O (U.erase i)).charVec r = _
      rw [charVec_flipSubset hO (U.erase i) r]
      simp [Finset.mem_erase, hri]
  have hM_tight : O'.erase i ∈ tightFamily f x := by
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hO_dot : dotInt v O.charVec ≤ 0 :=
      (mem_vertexSignedPoset_iff.1 hv).2 O hOtight
    have hmem_U_of_pos : ∀ k : Fin n, k ∈ O.pos →
        arcDiff k i ∈ (vertexSignedPoset f x).arcs → k ∈ U := by
      intro k hkp harc
      have hks := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkp⟩
      have ⟨hD, hkD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hks
      have hdot := (mem_vertexSignedPoset_iff.1 harc).2 _ hD
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hkD] at hdot
      simp only [U, mem_orthantUpset,
        hchainDep k, hkp, ↓reduceIte]
      rcases SignedSubset.charVec_range (depPos f x k) i with h | h | h
      · exact SignedSubset.mem_support.2 (Or.inl (SignedSubset.charVec_eq_one_iff.1 h))
      · omega
      · omega
    have hmem_U_of_neg : ∀ k : Fin n, k ∈ O.neg →
        arcNeg i k ∈ (vertexSignedPoset f x).arcs → k ∈ U := by
      intro k hkn harc
      have hks := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hkn⟩
      have ⟨hD, hkD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hks
      have hdot := (mem_vertexSignedPoset_iff.1 harc).2 _ hD
      rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hkD] at hdot
      have hnp : k ∉ O.pos := Finset.disjoint_right.1 O.disjoint hkn
      simp only [U, mem_orthantUpset,
        hchainDep k, hnp, ↓reduceIte]
      rcases SignedSubset.charVec_range (depNeg f x k) i with h | h | h
      · exact SignedSubset.mem_support.2 (Or.inl (SignedSubset.charVec_eq_one_iff.1 h))
      · omega
      · omega
    have hU_of_le : ∀ {a b : Fin n}, a ∈ U → chainDep a ≤ chainDep b → b ∈ U := by
      intro a b haU hle
      simp only [U, mem_orthantUpset] at haU ⊢
      exact SignedSubset.support_mono hle haU
    rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · -- `v = arcDiff a b`, `a ≠ b`.
      rw [dotInt_arcDiff, hM_cv a, hM_cv b]
      by_cases hai : a = i
      · subst hai
        simp only [↓reduceIte, Ne.symm hab, zero_sub]
        have hneg_ib : arcNeg a b ∈ (vertexSignedPoset f x).arcs := by
          have hsum := haddG hG_i hv (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hab hsl)
            (oppositelyIncident_iff.2 ⟨a, by
              simp only [arcNeg_apply, arcDiff_apply, hab, ↓reduceIte]; norm_num⟩)
          have heq : arcNeg a a + arcDiff a b = arcNeg a b := by
            funext r; simp only [Pi.add_apply, arcNeg_apply, arcDiff_apply]; ring
          exact heq ▸ hsum
        by_cases hbU : b ∈ U
        · simp only [hbU, ↓reduceIte, neg_neg]
          rcases isOrthant_iff.1 hO b with hbp | hbn
          · exact False.elim
              (hnot_both b (Ne.symm hab) hneg_ib ((hU_arc b hbU (Ne.symm hab)).1 hbp))
          · rw [SignedSubset.charVec_of_mem_neg hbn]; omega
        · simp only [hbU, ↓reduceIte]
          rcases isOrthant_iff.1 hO b with hbp | hbn
          · rw [SignedSubset.charVec_of_mem_pos hbp]; omega
          · exact absurd (hmem_U_of_neg b hbn hneg_ib) hbU
      · by_cases hbi : b = i
        · subst hbi
          simp only [hai, ↓reduceIte, sub_zero]
          by_cases haU : a ∈ U
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · rw [SignedSubset.charVec_of_mem_pos hap]; omega
            · exact False.elim (hnot_both a hai ((hU_arc a haU hai).2 han) hv)
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · exact absurd (hmem_U_of_pos a hap hv) haU
            · rw [SignedSubset.charVec_of_mem_neg han]; omega
        · simp only [hai, hbi, ↓reduceIte]
          by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
          · simp only [haU, hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han <;>
              rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
            · exfalso
              have h1 := (hU_arc a haU hai).2 han
              have h2 := (hU_arc b hbU hbi).1 hbp
              have h3 : arcDiff a i ∈ (vertexSignedPoset f x).arcs := by
                have hsum := haddG hv h2 (fun ⟨hsl, _⟩ => not_isSelfloop_arcDiff_of_ne hab hsl)
                  (oppositelyIncident_iff.2 ⟨b, by
                    simp only [arcDiff_apply, Ne.symm hab, hbi, ↓reduceIte]; norm_num⟩)
                have heq : arcDiff a b + arcDiff b i = arcDiff a i := by
                  funext r; simp only [Pi.add_apply, arcDiff_apply]; ring
                exact heq ▸ hsum
              exact hnot_both a hai h1 h3
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
          · simp only [haU, hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han <;>
              rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
            · exfalso
              have hbs := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbn⟩
              have ⟨hDb, hbD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hbs
              have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDb
              rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hbD] at hdot
              have ha_in : a ∈ (depNeg f x b).neg := by
                rcases SignedSubset.charVec_range (depNeg f x b) a with h | h | h
                · omega
                · exact SignedSubset.charVec_eq_neg_one_iff.1 h
                · omega
              have has := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, han⟩
              have hle : chainDep a ≤ chainDep b := by
                rw [hchainDep a, hchainDep b]
                simp only [Finset.disjoint_right.1 O.disjoint han,
                  Finset.disjoint_right.1 O.disjoint hbn, ↓reduceIte]
                exact (depNeg_mem_tightFamily hf.isBisubmodular hx.1 has).2.2 _ hDb ha_in
              exact hbU (hU_of_le haU hle)
          · simp only [haU, hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han <;>
              rcases isOrthant_iff.1 hO b with hbp | hbn
            · exfalso
              have has := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hap⟩
              have ⟨hDa, haD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 has
              have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDa
              rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos haD] at hdot
              have hb_in : b ∈ (depPos f x a).pos := by
                rcases SignedSubset.charVec_range (depPos f x a) b with h | h | h
                · exact SignedSubset.charVec_eq_one_iff.1 h
                · omega
                · omega
              have hbs := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbp⟩
              have hle : chainDep b ≤ chainDep a := by
                rw [hchainDep a, hchainDep b]
                simp only [hap, hbp, ↓reduceIte]
                exact (depPos_mem_tightFamily hf.isBisubmodular hx.1 hbs).2.2 _ hDa hb_in
              exact haU (hU_of_le hbU hle)
            · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
            · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
          · simp only [haU, hbU, ↓reduceIte]; rwa [dotInt_arcDiff] at hO_dot
    · -- `v = arcPos a b`.
      rw [dotInt_arcPos, hM_cv a, hM_cv b]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · simp [hai]
        · simp only [hai, ↓reduceIte]
          by_cases haU : a ∈ U
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · rw [SignedSubset.charVec_of_mem_pos hap]; omega
            · exfalso
              have h1 := (hU_arc a haU hai).2 han
              have h2 : arcDiff a i ∈ (vertexSignedPoset f x).arcs := by
                have hsum := haddG hv h1
                  (fun ⟨_, hsl⟩ => not_isSelfloop_arcNeg_of_ne (Ne.symm hai) hsl)
                  (oppositelyIncident_iff.2 ⟨a, by simp [arcPos_apply, arcNeg_apply, hai]⟩)
                have heq : arcPos a a + arcNeg i a = arcDiff a i := by
                  funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]
                  ring
                exact heq ▸ hsum
              exact hnot_both a hai h1 h2
          · simp only [haU, ↓reduceIte]; rwa [dotInt_arcPos] at hO_dot
      · by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte, Ne.symm hab, zero_add]
          have hdiff_bi : arcDiff b a ∈ (vertexSignedPoset f x).arcs := by
            have hsum := haddG hv hG_i (fun ⟨hsl, _⟩ => not_isSelfloop_arcPos_of_ne hab hsl)
              (oppositelyIncident_iff.2 ⟨a, by
                simp only [arcPos_apply, arcNeg_apply, hab, ↓reduceIte]; norm_num⟩)
            have heq : arcPos a b + arcNeg a a = arcDiff b a := by
              funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
            exact heq ▸ hsum
          by_cases hbU : b ∈ U
          · simp only [hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hbp]; omega
            · exact False.elim
                (hnot_both b (Ne.symm hab) ((hU_arc b hbU (Ne.symm hab)).2 hbn) hdiff_bi)
          · simp only [hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · exact absurd (hmem_U_of_pos b hbp hdiff_bi) hbU
            · rw [SignedSubset.charVec_of_mem_neg hbn]; omega
        · by_cases hbi : b = i
          · subst hbi
            simp only [hai, ↓reduceIte, add_zero]
            have hdiff_ai : arcDiff a b ∈ (vertexSignedPoset f x).arcs := by
              have hsum := haddG (arcPos_comm a b ▸ hv) hG_i
                (fun ⟨hsl, _⟩ => not_isSelfloop_arcPos_of_ne (Ne.symm hai) hsl)
                (oppositelyIncident_iff.2 ⟨b, by
                  simp only [arcPos_apply, arcNeg_apply, Ne.symm hai, ↓reduceIte]; norm_num⟩)
              have heq : arcPos b a + arcNeg b b = arcDiff a b := by
                funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
              exact heq ▸ hsum
            by_cases haU : a ∈ U
            · simp only [haU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han
              · rw [SignedSubset.charVec_of_mem_pos hap]; omega
              · exact False.elim (hnot_both a hai ((hU_arc a haU hai).2 han) hdiff_ai)
            · simp only [haU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han
              · exact absurd (hmem_U_of_pos a hap hdiff_ai) haU
              · rw [SignedSubset.charVec_of_mem_neg han]; omega
          · simp only [hai, hbi, ↓reduceIte]
            by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · exfalso
                have h1 := (hU_arc a haU hai).2 han
                have h2 := (hU_arc b hbU hbi).2 hbn
                have h3 : arcDiff b i ∈ (vertexSignedPoset f x).arcs := by
                  have hsum := haddG hv h1 (fun ⟨hsl, _⟩ => not_isSelfloop_arcPos_of_ne hab hsl)
                    (oppositelyIncident_iff.2 ⟨a, by
                      simp only [arcPos_apply, arcNeg_apply, hab, hai, ↓reduceIte]; norm_num⟩)
                  have heq : arcPos a b + arcNeg i a = arcDiff b i := by
                    funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]
                    ring
                  exact heq ▸ hsum
                exact hnot_both b hbi h2 h3
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · exfalso
                have hbs := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbp⟩
                have ⟨hDb, hbD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hbs
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDb
                rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hbD] at hdot
                have ha_in : a ∈ (depPos f x b).neg := by
                  rcases SignedSubset.charVec_range (depPos f x b) a with h | h | h
                  · omega
                  · exact SignedSubset.charVec_eq_neg_one_iff.1 h
                  · omega
                have has := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, han⟩
                have hle : chainDep a ≤ chainDep b := by
                  rw [hchainDep a, hchainDep b]
                  simp only [Finset.disjoint_right.1 O.disjoint han, hbp, ↓reduceIte]
                  exact (depNeg_mem_tightFamily hf.isBisubmodular hx.1 has).2.2 _ hDb ha_in
                exact hbU (hU_of_le haU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · exfalso
                have has := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hap⟩
                have ⟨hDa, haD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 has
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDa
                rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos haD] at hdot
                have hb_in : b ∈ (depPos f x a).neg := by
                  rcases SignedSubset.charVec_range (depPos f x a) b with h | h | h
                  · omega
                  · exact SignedSubset.charVec_eq_neg_one_iff.1 h
                  · omega
                have hbs := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbn⟩
                have hle : chainDep b ≤ chainDep a := by
                  rw [hchainDep a, hchainDep b]
                  simp only [hap, Finset.disjoint_right.1 O.disjoint hbn, ↓reduceIte]
                  exact (depNeg_mem_tightFamily hf.isBisubmodular hx.1 hbs).2.2 _ hDa hb_in
                exact haU (hU_of_le hbU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]; rwa [dotInt_arcPos] at hO_dot
    · -- `v = arcNeg a b`.
      rw [dotInt_arcNeg, hM_cv a, hM_cv b]
      by_cases hab : a = b
      · subst hab
        by_cases hai : a = i
        · simp [hai]
        · simp only [hai, ↓reduceIte]
          by_cases haU : a ∈ U
          · simp only [haU, ↓reduceIte]
            rcases isOrthant_iff.1 hO a with hap | han
            · exfalso
              have h1 := (hU_arc a haU hai).1 hap
              have h2 : arcNeg i a ∈ (vertexSignedPoset f x).arcs := by
                have hsum := haddG hv h1 (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hai hsl)
                  (oppositelyIncident_iff.2 ⟨a, by simp [arcNeg_apply, arcDiff_apply, hai]⟩)
                have heq : arcNeg a a + arcDiff a i = arcNeg i a := by
                  funext r; simp only [Pi.add_apply, arcNeg_apply, arcDiff_apply]; ring
                exact heq ▸ hsum
              exact hnot_both a hai h2 h1
            · rw [SignedSubset.charVec_of_mem_neg han]; omega
          · simp only [haU, ↓reduceIte]; rwa [dotInt_arcNeg] at hO_dot
      · by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte, Ne.symm hab, zero_add]
          by_cases hbU : b ∈ U
          · simp only [hbU, ↓reduceIte, neg_neg]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · exact False.elim (hnot_both b (Ne.symm hab) hv ((hU_arc b hbU (Ne.symm hab)).1 hbp))
            · rw [SignedSubset.charVec_of_mem_neg hbn]; omega
          · simp only [hbU, ↓reduceIte]
            rcases isOrthant_iff.1 hO b with hbp | hbn
            · rw [SignedSubset.charVec_of_mem_pos hbp]; omega
            · exact absurd (hmem_U_of_neg b hbn hv) hbU
        · by_cases hbi : b = i
          · subst hbi
            simp only [hai, ↓reduceIte, add_zero]
            have hv' : arcNeg b a ∈ (vertexSignedPoset f x).arcs := arcNeg_comm a b ▸ hv
            by_cases haU : a ∈ U
            · simp only [haU, ↓reduceIte, neg_neg]
              rcases isOrthant_iff.1 hO a with hap | han
              · exact False.elim (hnot_both a hai hv' ((hU_arc a haU hai).1 hap))
              · rw [SignedSubset.charVec_of_mem_neg han]; omega
            · simp only [haU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han
              · rw [SignedSubset.charVec_of_mem_pos hap]; omega
              · exact absurd (hmem_U_of_neg a han hv') haU
          · simp only [hai, hbi, ↓reduceIte]
            by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · exfalso
                have h1 := (hU_arc a haU hai).1 hap
                have h2 := (hU_arc b hbU hbi).1 hbp
                have h3 : arcNeg i b ∈ (vertexSignedPoset f x).arcs := by
                  have hsum := haddG hv h1 (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hai hsl)
                    (oppositelyIncident_iff.2 ⟨a, by
                      simp only [arcNeg_apply, arcDiff_apply, hab, hai, ↓reduceIte]; norm_num⟩)
                  have heq : arcNeg a b + arcDiff a i = arcNeg i b := by
                    funext r; simp only [Pi.add_apply, arcNeg_apply, arcDiff_apply]; ring
                  exact heq ▸ hsum
                exact hnot_both b hbi h3 h2
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · exfalso
                have hbs := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbn⟩
                have ⟨hDb, hbD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hbs
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDb
                rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hbD] at hdot
                have ha_in : a ∈ (depNeg f x b).pos := by
                  rcases SignedSubset.charVec_range (depNeg f x b) a with h | h | h
                  · exact SignedSubset.charVec_eq_one_iff.1 h
                  · omega
                  · omega
                have has := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hap⟩
                have hle : chainDep a ≤ chainDep b := by
                  rw [hchainDep a, hchainDep b]
                  simp only [hap, Finset.disjoint_right.1 O.disjoint hbn, ↓reduceIte]
                  exact (depPos_mem_tightFamily hf.isBisubmodular hx.1 has).2.2 _ hDb ha_in
                exact hbU (hU_of_le haU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]
              rcases isOrthant_iff.1 hO a with hap | han <;>
                rcases isOrthant_iff.1 hO b with hbp | hbn
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_pos hbp]; omega
              · rw [SignedSubset.charVec_of_mem_pos hap, SignedSubset.charVec_of_mem_neg hbn]; omega
              · exfalso
                have has := (mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, han⟩
                have ⟨hDa, haD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 has
                have hdot := (mem_vertexSignedPoset_iff.1 hv).2 _ hDa
                rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg haD] at hdot
                have hb_in : b ∈ (depNeg f x a).pos := by
                  rcases SignedSubset.charVec_range (depNeg f x a) b with h | h | h
                  · exact SignedSubset.charVec_eq_one_iff.1 h
                  · omega
                  · omega
                have hbs := (mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨O, hOtight, hbp⟩
                have hle : chainDep b ≤ chainDep a := by
                  rw [hchainDep a, hchainDep b]
                  simp only [Finset.disjoint_right.1 O.disjoint han, hbp, ↓reduceIte]
                  exact (depPos_mem_tightFamily hf.isBisubmodular hx.1 hbs).2.2 _ hDa hb_in
                exact haU (hU_of_le hbU hle)
              · rw [SignedSubset.charVec_of_mem_neg han, SignedSubset.charVec_of_mem_neg hbn]; omega
            · simp only [haU, hbU, ↓reduceIte]; rwa [dotInt_arcNeg] at hO_dot
  have hO'_tight : O' ∈ tightFamily f x := by
    have hconf : (O'.erase i).conformalUnion O = O' := by
      ext k
      · simp only [SignedSubset.mem_conformalUnion_pos, SignedSubset.pos_erase,
          SignedSubset.neg_erase, Finset.mem_erase]
        by_cases hki : k = i
        · subst hki; simp [hi_Opos, hi_O'pos]
        · rcases isOrthant_iff.1 hO'_orth k with hp | hn
          · simp [hki, hp]
          · simp [hki, hn, Finset.disjoint_right.1 O'.disjoint hn]
      · simp only [SignedSubset.mem_conformalUnion_neg, SignedSubset.pos_erase,
          SignedSubset.neg_erase, Finset.mem_erase]
        by_cases hki : k = i
        · subst hki
          have hi_not_neg' : k ∉ O'.neg := Finset.disjoint_left.1 O'.disjoint hi_O'pos
          simp [hi_notOneg, hi_not_neg']
        · rcases isOrthant_iff.1 hO'_orth k with hp | hn
          · simp [hki, hp, Finset.disjoint_left.1 O'.disjoint hp]
          · simp [hki, hn]
    exact hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hM_tight hOtight
  exact ⟨hO'_orth, hi_O'pos, hO'_tight, hM_tight⟩

/-! ### Constant-oracle (`≤ 4` queries) capacity evaluator (Lemma `capacity` + `CapacitySigned`) -/

private noncomputable def evalCapPairM (f : SignedSubset (Fin n) → ℝ)
    (D : SignedSubset (Fin n)) (p q : Fin n) : TimeM ℕ ℝ := do
  let v1 ← oracleQuery f (D.erase p)
  let v2 ← oracleQuery f (D.erase q)
  let v3 ← oracleQuery f ((D.erase p).erase q)
  let v4 ← oracleQuery f D
  pure (v1 + v2 - v3 - v4)

private lemma evalCapPairM_ret (f : SignedSubset (Fin n) → ℝ)
    (D : SignedSubset (Fin n)) (p q : Fin n) :
    (evalCapPairM f D p q).ret =
      f (D.erase p) + f (D.erase q) - f ((D.erase p).erase q) - f D := by
  simp [evalCapPairM, TimeM.ret_bind, oracleQuery_ret]

private lemma evalCapPairM_time (f : SignedSubset (Fin n) → ℝ)
    (D : SignedSubset (Fin n)) (p q : Fin n) :
    (evalCapPairM f D p q).time = 4 := by
  simp [evalCapPairM, TimeM.time_bind, oracleQuery_time]

/-- Compute `arcCapacity f x a` for any Hasse arc `a ∈ ℋ(x)` using at most `4` oracle calls
(`≤ 2 * n + 8` ticks) via Lemma `capacity` and `CapacitySigned`. -/
noncomputable def computeCapacityM (f : SignedSubset (Fin n) → ℝ)
    (d : VertexOracleData n) (a : Fin n → ℤ) : TimeM ℕ ℝ := by
  classical
  exact do
    TimeM.tick (2 * n + 4)
    if h : ∃ i : Fin n, a = arcPos i i then
      let i := h.choose
      let O := selfloopOrthant d i
      let v1 ← oracleQuery f O
      let v2 ← oracleQuery f (O.insertPos i)
      let v3 ← oracleQuery f (O.erase i)
      pure ((v1 + v2 - 2 * v3) / 2)
    else if h : ∃ i : Fin n, a = arcNeg i i then
      let i := h.choose
      let O := selfloopOrthant d i
      let v1 ← oracleQuery f O
      let v2 ← oracleQuery f (O.insertNeg i)
      let v3 ← oracleQuery f (O.erase i)
      pure ((v1 + v2 - 2 * v3) / 2)
    else if h : ∃ i j : Fin n, i ≠ j ∧ a = arcPos i j then
      let i := h.choose
      let j := h.choose_spec.choose
      if d.satPosB i && decide (j ∈ (d.depPosTbl i).neg) then
        evalCapPairM f (d.depPosTbl i) i j
      else
        evalCapPairM f (d.depPosTbl j) j i
    else if h : ∃ i j : Fin n, i ≠ j ∧ a = arcNeg i j then
      let i := h.choose
      let j := h.choose_spec.choose
      if d.satNegB i && decide (j ∈ (d.depNegTbl i).pos) then
        evalCapPairM f (d.depNegTbl i) i j
      else
        evalCapPairM f (d.depNegTbl j) j i
    else if h : ∃ i j : Fin n, i ≠ j ∧ a = arcDiff i j then
      let i := h.choose
      let j := h.choose_spec.choose
      if d.satPosB i && decide (j ∈ (d.depPosTbl i).pos) then
        evalCapPairM f (d.depPosTbl i) i j
      else
        evalCapPairM f (d.depNegTbl j) j i
    else pure 0

theorem computeCapacityM_time_le (f : SignedSubset (Fin n) → ℝ)
    (d : VertexOracleData n) (a : Fin n → ℤ) :
    (computeCapacityM f d a).time ≤ 2 * n + 8 := by
  classical
  simp only [computeCapacityM, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;>
    simp only [TimeM.time_bind, oracleQuery_time, evalCapPairM_time, TimeM.time_pure] <;> omega

theorem computeCapacityM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x)
    {a : Fin n → ℤ} (ha : a ∈ (vertexHasse f x).arcs) :
    (computeCapacityM f d a).ret = arcCapacity f x a ∧
      (computeCapacityM f d a).time ≤ 2 * n + 8 := by
  classical
  refine ⟨?_, computeCapacityM_time_le f d a⟩
  simp only [computeCapacityM, TimeM.ret_bind]
  split
  next h1 =>
    simp only [TimeM.ret_bind, oracleQuery_ret, TimeM.ret_pure]
    set i := h1.choose
    have ha_eq : a = arcPos i i := h1.choose_spec
    have ⟨hO'_orth, hi_notPos, hO'_tight, hO'_erase⟩ :=
      selfloopOrthant_posSelfloop_spec hf hx hd (ha_eq ▸ ha)
    set O' := selfloopOrthant d i
    have hO'_eq : O' = orthantOfFinset O'.pos := eq_orthantOfFinset_of_isOrthant hO'_orth
    have h2c := two_mul_capacity_posSelfloop hf hx (ha_eq ▸ ha) hi_notPos
      (hO'_eq ▸ hO'_tight) (hO'_eq ▸ hO'_erase)
    have h1eq : orthantOfFinset O'.pos = O' := hO'_eq.symm
    have h2eq : orthantOfFinset (insert i O'.pos) = O'.insertPos i := by
      ext k
      · simp [SignedSubset.pos_insertPos]
      · simp only [neg_orthantOfFinset, SignedSubset.neg_insertPos, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, not_or]
        have hneg : k ∈ O'.neg ↔ k ∉ O'.pos := by
          rw [hO'_eq, neg_orthantOfFinset, Finset.mem_sdiff]; simp
        rw [hneg]
    rw [h1eq, h2eq] at h2c
    rw [ha_eq, ← capacityPosPos_eq_arcCapacity]
    linarith
  next h1 =>
    split
    next h2 =>
      simp only [TimeM.ret_bind, oracleQuery_ret, TimeM.ret_pure]
      set i := h2.choose
      have ha_eq : a = arcNeg i i := h2.choose_spec
      have ⟨hO'_orth, hi_pos, hO'_tight, hO'_erase⟩ :=
        selfloopOrthant_negSelfloop_spec hf hx hd (ha_eq ▸ ha)
      set O' := selfloopOrthant d i
      have hO'_eq : O' = orthantOfFinset O'.pos := eq_orthantOfFinset_of_isOrthant hO'_orth
      have h2c := two_mul_capacity_negSelfloop hf hx (ha_eq ▸ ha) hi_pos
        (hO'_eq ▸ hO'_tight) (hO'_eq ▸ hO'_erase)
      have h1eq : orthantOfFinset O'.pos = O' := hO'_eq.symm
      have h2eq : orthantOfFinset (O'.pos.erase i) = O'.insertNeg i := by
        ext k
        · simp [SignedSubset.pos_insertNeg]
        · simp only [neg_orthantOfFinset, SignedSubset.neg_insertNeg, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
          have hneg : k ∈ O'.neg ↔ k ∉ O'.pos := by
            rw [hO'_eq, neg_orthantOfFinset, Finset.mem_sdiff]; simp
          rw [hneg]
          by_cases hki : k = i
          · subst hki; simp
          · simp [hki]
      rw [h1eq, h2eq] at h2c
      rw [ha_eq, ← capacityNegNeg_eq_arcCapacity]
      linarith
    next h2 =>
      split
      next h3 =>
        let i := h3.choose
        let j := h3.choose_spec.choose
        have hij : i ≠ j := h3.choose_spec.choose_spec.1
        have ha_eq : a = arcPos i j := h3.choose_spec.choose_spec.2
        have hcap : arcCapacity f x a = capacityPosPos f x i j := by
          rw [ha_eq, ← capacityPosPos_eq_arcCapacity]
        change (if d.satPosB i && decide (j ∈ (d.depPosTbl i).neg) then
          evalCapPairM f (d.depPosTbl i) i j else evalCapPairM f (d.depPosTbl j) j i).ret = _
        rw [hcap]
        split
        next hcond =>
          rw [evalCapPairM_ret]
          have ⟨hiB, hjB⟩ := Bool.and_eq_true_iff.1 hcond
          have hi : i ∈ satPos f x := (hd.satPos_iff i).1 hiB
          have hdep : d.depPosTbl i = depPos f x i := hd.depPos_eq hi
          have hj : j ∈ (depPos f x i).neg := hdep ▸ of_decide_eq_true hjB
          rw [hdep]
          exact (capacity_posPos_eq hf hx hij (ha_eq ▸ ha) hi hj).symm
        next hcond =>
          rw [evalCapPairM_ret]
          have hdisj := hasse_arcPos_mem_depPos_neg hx hij (ha_eq ▸ ha)
          have hj_case : j ∈ satPos f x ∧ i ∈ (depPos f x j).neg := by
            rcases hdisj with ⟨hi, hj⟩ | ⟨hj, hi⟩
            · exfalso; apply hcond
              simp [(hd.satPos_iff i).2 hi, hd.depPos_eq hi, hj]
            · exact ⟨hj, hi⟩
          have hdep : d.depPosTbl j = depPos f x j := hd.depPos_eq hj_case.1
          rw [hdep, capacityPosPos_eq_arcCapacity, arcPos_comm i j, ← capacityPosPos_eq_arcCapacity]
          exact (capacity_posPos_eq hf hx (Ne.symm hij) (arcPos_comm i j ▸ ha_eq ▸ ha)
            hj_case.1 hj_case.2).symm
      next h3 =>
        split
        next h4 =>
          let i := h4.choose
          let j := h4.choose_spec.choose
          have hij : i ≠ j := h4.choose_spec.choose_spec.1
          have ha_eq : a = arcNeg i j := h4.choose_spec.choose_spec.2
          have hcap : arcCapacity f x a = capacityNegNeg f x i j := by
            rw [ha_eq, ← capacityNegNeg_eq_arcCapacity]
          change (if d.satNegB i && decide (j ∈ (d.depNegTbl i).pos) then
            evalCapPairM f (d.depNegTbl i) i j else evalCapPairM f (d.depNegTbl j) j i).ret = _
          rw [hcap]
          split
          next hcond =>
            rw [evalCapPairM_ret]
            have ⟨hiB, hjB⟩ := Bool.and_eq_true_iff.1 hcond
            have hi : i ∈ satNeg f x := (hd.satNeg_iff i).1 hiB
            have hdep : d.depNegTbl i = depNeg f x i := hd.depNeg_eq hi
            have hj : j ∈ (depNeg f x i).pos := hdep ▸ of_decide_eq_true hjB
            rw [hdep]
            exact (capacity_negNeg_eq hf hx hij (ha_eq ▸ ha) hi hj).symm
          next hcond =>
            rw [evalCapPairM_ret]
            have hdisj := hasse_arcNeg_mem_depNeg_pos hx hij (ha_eq ▸ ha)
            have hj_case : j ∈ satNeg f x ∧ i ∈ (depNeg f x j).pos := by
              rcases hdisj with ⟨hi, hj⟩ | ⟨hj, hi⟩
              · exfalso; apply hcond
                simp [(hd.satNeg_iff i).2 hi, hd.depNeg_eq hi, hj]
              · exact ⟨hj, hi⟩
            have hdep : d.depNegTbl j = depNeg f x j := hd.depNeg_eq hj_case.1
            rw [hdep, capacityNegNeg_eq_arcCapacity, arcNeg_comm i j,
              ← capacityNegNeg_eq_arcCapacity]
            exact (capacity_negNeg_eq hf hx (Ne.symm hij) (arcNeg_comm i j ▸ ha_eq ▸ ha)
              hj_case.1 hj_case.2).symm
        next h4 =>
          split
          next h5 =>
            let i := h5.choose
            let j := h5.choose_spec.choose
            have hij : i ≠ j := h5.choose_spec.choose_spec.1
            have ha_eq : a = arcDiff i j := h5.choose_spec.choose_spec.2
            have hcap : arcCapacity f x a = capacityPosNeg f x i j := by
              rw [ha_eq, ← capacityPosNeg_eq_arcCapacity]
            change (if d.satPosB i && decide (j ∈ (d.depPosTbl i).pos) then
              evalCapPairM f (d.depPosTbl i) i j else evalCapPairM f (d.depNegTbl j) j i).ret = _
            rw [hcap]
            split
            next hcond =>
              rw [evalCapPairM_ret]
              have ⟨hiB, hjB⟩ := Bool.and_eq_true_iff.1 hcond
              have hi : i ∈ satPos f x := (hd.satPos_iff i).1 hiB
              have hdep : d.depPosTbl i = depPos f x i := hd.depPos_eq hi
              have hj : j ∈ (depPos f x i).pos := hdep ▸ of_decide_eq_true hjB
              rw [hdep]
              exact (capacity_posNeg_eq_of_pos hf hx hij (ha_eq ▸ ha) hi hj).symm
            next hcond =>
              rw [evalCapPairM_ret]
              have hdisj := hasse_arcDiff_mem_dep hx hij (ha_eq ▸ ha)
              have hj_case : j ∈ satNeg f x ∧ i ∈ (depNeg f x j).neg := by
                rcases hdisj with ⟨hi, hj⟩ | ⟨hj, hi⟩
                · exfalso; apply hcond
                  simp [(hd.satPos_iff i).2 hi, hd.depPos_eq hi, hj]
                · exact ⟨hj, hi⟩
              have hdep : d.depNegTbl j = depNeg f x j := hd.depNeg_eq hj_case.1
              rw [hdep]
              exact (capacity_posNeg_eq_of_neg hf hx hij (ha_eq ▸ ha) hj_case.1 hj_case.2).symm
          next h5 =>
            exfalso
            rcases isBidirectedBoundary_iff.1 ((vertexHasse f x).valid a ha) with
              ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
            · exact h5 ⟨i, j, hij, rfl⟩
            · by_cases hij : i = j
              · subst hij; exact h1 ⟨i, rfl⟩
              · exact h3 ⟨i, j, hij, rfl⟩
            · by_cases hij : i = j
              · subst hij; exact h2 ⟨i, rfl⟩
              · exact h4 ⟨i, j, hij, rfl⟩


end OracleCapacity

end Papers.arxiv_2405_01039
