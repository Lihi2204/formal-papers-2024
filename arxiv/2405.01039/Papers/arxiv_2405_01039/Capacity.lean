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

public import Papers.arxiv_2405_01039.Adjacency

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Efficient Capacity Computation along Hasse Arcs (Claim II and Lemma `capacity`)

This module formalizes Claim II `(C2-1)`–`(C2-4)` and Lemma `capacity` (eqs. `eq:c-2i`,
`eq:c-2in`, `eq:c_ij`, and the "Furthermore" symmetry part) of Section 3 and Appendix A in
Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating all
the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`), together with the
corresponding `O(1)`-oracle capacity formulas for `-i - j` and `i - j` arcs used by Algorithm 2:

## Main results

* `erase_depPos_mem_tightFamily`, `erase_depNeg_mem_tightFamily`: property `(C2-2)` for every
  extreme point `x` and saturated element.
* `two_mul_capacity_posSelfloop`, `exists_orthant_two_mul_capacity_posSelfloop` (eq. `eq:c-2i`):
  constant-oracle selfloop capacity `2 c(x, i, i)`.
* `two_mul_capacity_negSelfloop`, `exists_orthant_two_mul_capacity_negSelfloop` (eq. `eq:c-2in`):
  constant-oracle selfloop capacity `2 c(x, -i, -i)`.
* `claimII_posPos` (Claim II, `(C2-1)`–`(C2-4)`), `capacity_posPos_eq` (eq. `eq:c_ij`),
  `mem_depPos_neg_of_nonempty`, `capacity_posPos_formula_symm` ("Furthermore" part of Lemma
  `capacity`): constant-oracle capacity `c(x, i, j)` for `i + j ∈ ℋ(x)`.
* `claimII_negNeg`, `capacity_negNeg_eq`, `claimII_posNeg_pos`, `capacity_posNeg_eq_of_pos`,
  `claimII_posNeg_neg`, `capacity_posNeg_eq_of_neg`: constant-oracle capacity formulas for
  `-i - j` and `i - j` Hasse arcs used by Algorithm 2.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

section CapacityHelpers

variable {N : Type*} [DecidableEq N]

/-- Removing `i ∈ A.pos` subtracts `x i` from `evalSigned x A`. -/
theorem evalSigned_sub_erase_of_mem_pos (x : N → ℝ) {A : SignedSubset N} {i : N}
    (hi : i ∈ A.pos) : evalSigned x A - evalSigned x (A.erase i) = x i := by
  have hni : i ∉ A.neg := Finset.disjoint_left.1 A.disjoint hi
  rw [evalSigned_eq_sum_sub, evalSigned_eq_sum_sub, SignedSubset.pos_erase, SignedSubset.neg_erase,
    Finset.erase_eq_of_notMem hni, ← Finset.add_sum_erase _ _ hi]
  ring

/-- Removing `i ∈ A.neg` adds `x i` to `evalSigned x A` (i.e., difference is `-x i`). -/
theorem evalSigned_sub_erase_of_mem_neg (x : N → ℝ) {A : SignedSubset N} {i : N}
    (hi : i ∈ A.neg) : evalSigned x A - evalSigned x (A.erase i) = -x i := by
  have hni : i ∉ A.pos := Finset.disjoint_right.1 A.disjoint hi
  rw [evalSigned_eq_sum_sub, evalSigned_eq_sum_sub, SignedSubset.pos_erase, SignedSubset.neg_erase,
    Finset.erase_eq_of_notMem hni, ← Finset.add_sum_erase _ _ hi]
  ring

variable [Fintype N]

/-- `dotInt v (A.erase i).charVec = dotInt v A.charVec - v i * A.charVec i`. -/
theorem dotInt_erase (v : N → ℤ) (A : SignedSubset N) (i : N) :
    dotInt v (A.erase i).charVec = dotInt v A.charVec - v i * A.charVec i := by
  rw [dotInt_eq_sum, dotInt_eq_sum,
    ← Finset.add_sum_erase Finset.univ (fun k => v k * (A.erase i).charVec k) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k => v k * A.charVec k) (Finset.mem_univ i)]
  have hzero : v i * (A.erase i).charVec i = 0 := by simp [SignedSubset.charVec_erase]
  have hrest : ∑ k ∈ Finset.univ.erase i, v k * (A.erase i).charVec k =
      ∑ k ∈ Finset.univ.erase i, v k * A.charVec k :=
    Finset.sum_congr rfl fun k hk => by
      simp only [SignedSubset.charVec_erase, Finset.ne_of_mem_erase hk, ↓reduceIte]
  rw [hzero, hrest]
  ring

/-- Property `(C2-2)` (positive): for any vertex `x` and `i ∈ sat^{(+)}(x)`,
`dep(x, +i) \ {i} ∈ ℱ(x)`. -/
theorem erase_depPos_mem_tightFamily {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i : N} (hi : i ∈ satPos f x) :
    (depPos f x i).erase i ∈ tightFamily f x := by
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have ⟨hDi, hii, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hi
  rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
  intro v hv
  have hleD : dotInt v (depPos f x i).charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 _ hDi
  rw [dotInt_erase, SignedSubset.charVec_of_mem_pos hii, mul_one]
  by_cases hvi : 0 ≤ v i
  · omega
  · push Not at hvi
    rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rw [arcDiff_apply] at hvi
      have hbi : i = b := by by_contra h; split_ifs at hvi <;> omega
      subst hbi
      have hne : a ≠ i := hab
      simp only [dotInt_arcDiff, arcDiff_apply, hne.symm, ↓reduceIte]
      rw [SignedSubset.charVec_of_mem_pos hii]
      by_cases ha : a ∈ (depPos f x i).pos
      · exfalso
        have harc : arcDiff i a ∈ (vertexSignedPoset f x).arcs := by
          rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
          exact (vertexGraphRaw f x).subset_transitiveClosure
            (mem_vertexGraphRaw_iff.2
              (Or.inr (Or.inr (Or.inl ⟨i, a, hne.symm, Or.inl ⟨hi, ha⟩, rfl⟩))))
        exact BidirectedGraph.noOpposingArcs_iff.1 hG.noOpposingArcs _ harc
          (by simpa [neg_arcDiff] using hv)
      · rcases SignedSubset.charVec_range (depPos f x i) a with h1 | h1 | h1
        · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) ha
        · omega
        · omega
    · rw [arcPos_apply] at hvi; split_ifs at hvi <;> omega
    · rw [arcNeg_apply] at hvi
      by_cases hab : a = b
      · subst hab
        have hai : i = a := by by_contra h; simp [h] at hvi
        subst hai
        simp only [dotInt_arcNeg, arcNeg_apply, ↓reduceIte, SignedSubset.charVec_of_mem_pos hii]
        omega
      · have hor : i = a ∨ i = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvi
        have hstep : ∀ k : N, k ≠ i → arcNeg i k ∈ (vertexSignedPoset f x).arcs →
            dotInt (arcNeg i k) (depPos f x i).charVec - arcNeg i k i ≤ 0 := by
          intro k hki hik
          simp only [dotInt_arcNeg, arcNeg_apply, hki.symm, ↓reduceIte,
            SignedSubset.charVec_of_mem_pos hii]
          by_cases hk : k ∈ (depPos f x i).neg
          · exfalso
            have harc : arcPos i k ∈ (vertexSignedPoset f x).arcs := by
              rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
              exact (vertexGraphRaw f x).subset_transitiveClosure
                (mem_vertexGraphRaw_iff.2
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, k, hki.symm, Or.inl ⟨hi, hk⟩, rfl⟩)))))
            exact BidirectedGraph.noOpposingArcs_iff.1 hG.noOpposingArcs _ harc
              (by simpa [neg_arcPos] using hik)
          · rcases SignedSubset.charVec_range (depPos f x i) k with h1 | h1 | h1
            · omega
            · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hk
            · omega
        rcases hor with rfl | rfl
        · exact hstep b (Ne.symm hab) hv
        · rw [arcNeg_comm] at hv ⊢
          exact hstep a hab hv

/-- Property `(C2-2)` (negative): for any vertex `x` and `i ∈ sat^{(-)}(x)`,
`dep(x, -i) \ {i} ∈ ℱ(x)`. -/
theorem erase_depNeg_mem_tightFamily {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i : N} (hi : i ∈ satNeg f x) :
    (depNeg f x i).erase i ∈ tightFamily f x := by
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have ⟨hDi, hii, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hi
  rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
  intro v hv
  have hleD : dotInt v (depNeg f x i).charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 _ hDi
  rw [dotInt_erase, SignedSubset.charVec_of_mem_neg hii]
  by_cases hvi : v i ≤ 0
  · omega
  · push Not at hvi
    rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x).valid v hv) with
      ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rw [arcDiff_apply] at hvi
      have hai : i = a := by by_contra h; split_ifs at hvi <;> omega
      subst hai
      simp only [dotInt_arcDiff, arcDiff_apply, hab, ↓reduceIte,
        SignedSubset.charVec_of_mem_neg hii]
      by_cases hb : b ∈ (depNeg f x i).neg
      · exfalso
        have harc : arcDiff b i ∈ (vertexSignedPoset f x).arcs := by
          rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
          exact (vertexGraphRaw f x).subset_transitiveClosure
            (mem_vertexGraphRaw_iff.2
              (Or.inr (Or.inr (Or.inl ⟨b, i, Ne.symm hab, Or.inr ⟨hi, hb⟩, rfl⟩))))
        exact BidirectedGraph.noOpposingArcs_iff.1 hG.noOpposingArcs _ harc
          (by simpa [neg_arcDiff] using hv)
      · rcases SignedSubset.charVec_range (depNeg f x i) b with h1 | h1 | h1
        · omega
        · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hb
        · omega
    · rw [arcPos_apply] at hvi
      by_cases hab : a = b
      · subst hab
        have hai : i = a := by by_contra h; simp [h] at hvi
        subst hai
        simp only [dotInt_arcPos, arcPos_apply, ↓reduceIte, SignedSubset.charVec_of_mem_neg hii]
        omega
      · have hor : i = a ∨ i = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvi
        have hstep : ∀ k : N, k ≠ i → arcPos i k ∈ (vertexSignedPoset f x).arcs →
            dotInt (arcPos i k) (depNeg f x i).charVec - arcPos i k i * (-1) ≤ 0 := by
          intro k hki hik
          simp only [dotInt_arcPos, arcPos_apply, hki.symm, ↓reduceIte,
            SignedSubset.charVec_of_mem_neg hii]
          by_cases hk : k ∈ (depNeg f x i).pos
          · exfalso
            have harc : arcNeg i k ∈ (vertexSignedPoset f x).arcs := by
              rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
              exact (vertexGraphRaw f x).subset_transitiveClosure
                (mem_vertexGraphRaw_iff.2
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, k, hki.symm, Or.inl ⟨hi, hk⟩, rfl⟩)))))
            exact BidirectedGraph.noOpposingArcs_iff.1 hG.noOpposingArcs _ harc
              (by simpa [neg_arcNeg] using hik)
          · rcases SignedSubset.charVec_range (depNeg f x i) k with h1 | h1 | h1
            · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) hk
            · omega
            · omega
        rcases hor with rfl | rfl
        · exact hstep b (Ne.symm hab) hv
        · rw [arcPos_comm] at hv ⊢
          exact hstep a hab hv
    · rw [arcNeg_apply] at hvi; split_ifs at hvi <;> omega

private lemma mem_vertexHasse_unpack {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {v : N → ℤ} (ha : v ∈ (vertexHasse f x).arcs) :
    (∀ A ∈ tightFamily f x, dotInt v A.charVec ≤ 0) ∧
    ¬ (vertexSignedPoset f x).IsReducibleArc v := by
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
    (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
  exact ⟨(mem_vertexSignedPoset_iff.1 ha.1).2, ha.2⟩

/-- Every non-selfloop `i + j ∈ ℋ(x)` (`i ≠ j`) has at least one endpoint in `sat^{(+)}(x)` with
the other in its negative dependence set. -/
theorem hasse_arcPos_mem_depPos_neg {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcPos i j ∈ (vertexHasse f x).arcs) :
    (i ∈ satPos f x ∧ j ∈ (depPos f x i).neg) ∨ (j ∈ satPos f x ∧ i ∈ (depPos f x j).neg) := by
  obtain ⟨hall, hnotred⟩ := mem_vertexHasse_unpack hx ha
  by_cases hi : i ∈ satPos f x
  · left
    refine ⟨hi, (mem_depPos_neg_iff ((mem_satPos_iff_exists_mem_tightFamily hx.1).1 hi)).2 ?_⟩
    intro A hA hiA
    have hle := hall A hA
    rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hiA] at hle
    exact SignedSubset.charVec_eq_neg_one_iff.1
      (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
  · by_cases hj : j ∈ satPos f x
    · right
      refine ⟨hj, (mem_depPos_neg_iff ((mem_satPos_iff_exists_mem_tightFamily hx.1).1 hj)).2 ?_⟩
      intro A hA hjA
      have hle := hall A hA
      rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hjA] at hle
      exact SignedSubset.charVec_eq_neg_one_iff.1
        (by rcases SignedSubset.charVec_range A i with h | h | h <;> omega)
    · exfalso
      have hli : arcPos i i ∈ (vertexSignedPoset f x).arcs :=
        (arcPos_self_mem_vertexSignedPoset_iff hx.1).2 hi
      have hlj : arcPos j j ∈ (vertexSignedPoset f x).arcs :=
        (arcPos_self_mem_vertexSignedPoset_iff hx.1).2 hj
      refine hnotred (BidirectedGraph.isReducibleArc_iff.2 (Or.inr
        ⟨arcPos i i, hli, arcPos j j, hlj,
          diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inl rfl⟩, ?_⟩))
      funext k; simp [arcPos_apply]; ring

/-- Every non-selfloop `-i - j ∈ ℋ(x)` (`i ≠ j`) has at least one endpoint in `sat^{(-)}(x)` with
the other in its positive dependence set. -/
theorem hasse_arcNeg_mem_depNeg_pos {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcNeg i j ∈ (vertexHasse f x).arcs) :
    (i ∈ satNeg f x ∧ j ∈ (depNeg f x i).pos) ∨ (j ∈ satNeg f x ∧ i ∈ (depNeg f x j).pos) := by
  obtain ⟨hall, hnotred⟩ := mem_vertexHasse_unpack hx ha
  by_cases hi : i ∈ satNeg f x
  · left
    refine ⟨hi, (mem_depNeg_pos_iff ((mem_satNeg_iff_exists_mem_tightFamily hx.1).1 hi)).2 ?_⟩
    intro A hA hiA
    have hle := hall A hA
    rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hiA] at hle
    exact SignedSubset.charVec_eq_one_iff.1
      (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
  · by_cases hj : j ∈ satNeg f x
    · right
      refine ⟨hj, (mem_depNeg_pos_iff ((mem_satNeg_iff_exists_mem_tightFamily hx.1).1 hj)).2 ?_⟩
      intro A hA hjA
      have hle := hall A hA
      rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hjA] at hle
      exact SignedSubset.charVec_eq_one_iff.1
        (by rcases SignedSubset.charVec_range A i with h | h | h <;> omega)
    · exfalso
      have hli : arcNeg i i ∈ (vertexSignedPoset f x).arcs :=
        (arcNeg_self_mem_vertexSignedPoset_iff hx.1).2 hi
      have hlj : arcNeg j j ∈ (vertexSignedPoset f x).arcs :=
        (arcNeg_self_mem_vertexSignedPoset_iff hx.1).2 hj
      refine hnotred (BidirectedGraph.isReducibleArc_iff.2 (Or.inr
        ⟨arcNeg i i, hli, arcNeg j j, hlj,
          diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inr rfl, Or.inr rfl⟩, ?_⟩))
      funext k; simp [arcNeg_apply]; ring

/-- Every `i - j ∈ ℋ(x)` (`i ≠ j`) has either `i ∈ sat^{(+)}(x)` with `j ∈ dep(x, +i)^+`, or
`j ∈ sat^{(-)}(x)` with `i ∈ dep(x, -j)^-`. -/
theorem hasse_arcDiff_mem_dep {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcDiff i j ∈ (vertexHasse f x).arcs) :
    (i ∈ satPos f x ∧ j ∈ (depPos f x i).pos) ∨ (j ∈ satNeg f x ∧ i ∈ (depNeg f x j).neg) := by
  obtain ⟨hall, hnotred⟩ := mem_vertexHasse_unpack hx ha
  by_cases hi : i ∈ satPos f x
  · left
    refine ⟨hi, (mem_depPos_pos_iff ((mem_satPos_iff_exists_mem_tightFamily hx.1).1 hi)).2 ?_⟩
    intro A hA hiA
    have hle := hall A hA
    rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hiA] at hle
    exact SignedSubset.charVec_eq_one_iff.1
      (by rcases SignedSubset.charVec_range A j with h | h | h <;> omega)
  · by_cases hj : j ∈ satNeg f x
    · right
      refine ⟨hj, (mem_depNeg_neg_iff ((mem_satNeg_iff_exists_mem_tightFamily hx.1).1 hj)).2 ?_⟩
      intro A hA hjA
      have hle := hall A hA
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hjA] at hle
      exact SignedSubset.charVec_eq_neg_one_iff.1
        (by rcases SignedSubset.charVec_range A i with h | h | h <;> omega)
    · exfalso
      have hli : arcPos i i ∈ (vertexSignedPoset f x).arcs :=
        (arcPos_self_mem_vertexSignedPoset_iff hx.1).2 hi
      have hlj : arcNeg j j ∈ (vertexSignedPoset f x).arcs :=
        (arcNeg_self_mem_vertexSignedPoset_iff hx.1).2 hj
      refine hnotred (BidirectedGraph.isReducibleArc_iff.2 (Or.inr
        ⟨arcPos i i, hli, arcNeg j j, hlj,
          diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inr rfl⟩, ?_⟩))
      funext k; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring

end CapacityHelpers

/-! ### Selfloop Capacities (eqs. `eq:c-2i` and `eq:c-2in` of Lemma `capacity`) -/

section SelfloopCapacity

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **Lemma `capacity`, eq. `eq:c-2i`**: for a positive selfloop `2 e_i ∈ ℋ(x)` and any orthant
`(S, N \ S) ∈ ℱ(x)` with `i ∉ S` and `(S, N \ S \ {i}) ∈ ℱ(x)`,
`2 c(x, i, i) = f(S, N \ S) + f(S ∪ {i}, N \ (S ∪ {i})) - 2 f(S, N \ S \ {i})`. -/
theorem two_mul_capacity_posSelfloop {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i : N} (ha : arcPos i i ∈ (vertexHasse f x).arcs)
    {S : Finset N} (hiS : i ∉ S)
    (hS : orthantOfFinset S ∈ tightFamily f x)
    (hSe : (orthantOfFinset S).erase i ∈ tightFamily f x) :
    2 * capacityPosPos f x i i =
      f (orthantOfFinset S) + f (orthantOfFinset (insert i S)) -
        2 * f ((orthantOfFinset S).erase i) := by
  have hstep := step_along_vertexHasse hf hx ha
  set c : ℝ := arcCapacity f x (arcPos i i)
  set x' : N → ℝ := x + c • arcReal (arcPos i i)
  have hx'_ext : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) := hstep.2.1
  have hinter := hstep.2.2.2.2.1
  have hnegaH' : -arcPos i i ∈ (vertexHasse f x').arcs := hstep.2.2.2.2.2.1
  -- `(orthantOfFinset S).erase i ∈ ℱ(x) ∩ ℱ(x')` since `i` is absent from its support.
  have hSe_x' : (orthantOfFinset S).erase i ∈ tightFamily f x' := by
    have hdot0 : dotInt (arcPos i i) ((orthantOfFinset S).erase i).charVec = 0 := by
      simp only [dotInt_arcPos, SignedSubset.charVec_erase, ↓reduceIte, add_zero]
    have hmem : (orthantOfFinset S).erase i ∈ tightFamily f x ∩ tightFamily f x' :=
      hinter.symm ▸ ⟨hSe, hdot0⟩
    exact hmem.2
  -- Since `-2 e_i ∈ ℋ(x') ⊆ G(x')`, `i ∉ sat^{(-)}(x')`, while `ℱ(x')` is spanning, so some
  -- `B' ∈ ℱ(x')` has `i ∈ B'.pos`. Conformal union with `(orthantOfFinset S).erase i` gives
  -- `orthantOfFinset (insert i S) ∈ ℱ(x')`.
  have hG' : (vertexSignedPoset f x').IsSignedPoset := isSignedPoset_vertexSignedPoset hx'_ext
  have hnegG' : arcNeg i i ∈ (vertexSignedPoset f x').arcs := by
    rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
      (vertexSignedPoset f x').transitiveClosure_eq_self hG'.isTransitive] at hnegaH'
    simpa [neg_arcPos] using hnegaH'.1
  have hi_not_neg' : i ∉ satNeg f x' :=
    (arcNeg_self_mem_vertexSignedPoset_iff hx'_ext.1).1 hnegG'
  obtain ⟨B', hB', hiB'⟩ := exists_mem_tightFamily_support_of_extreme hx'_ext i
  have hiB'_pos : i ∈ B'.pos := by
    rcases SignedSubset.mem_support.1 hiB' with hp | hn
    · exact hp
    · exact absurd ((mem_satNeg_iff_exists_mem_tightFamily hx'_ext.1).2 ⟨B', hB', hn⟩) hi_not_neg'
  have hconf : ((orthantOfFinset S).erase i).conformalUnion B' = orthantOfFinset (insert i S) := by
    ext k
    · simp only [SignedSubset.mem_conformalUnion_pos, SignedSubset.pos_erase,
        SignedSubset.neg_erase, pos_orthantOfFinset, neg_orthantOfFinset, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki; simp [hiB'_pos]
      · simp [hki]; tauto
    · simp only [SignedSubset.mem_conformalUnion_neg, SignedSubset.pos_erase,
        SignedSubset.neg_erase, pos_orthantOfFinset, neg_orthantOfFinset, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki
        simp [Finset.disjoint_left.1 B'.disjoint hiB'_pos]
      · simp [hki]; tauto
  have hSins_x' : orthantOfFinset (insert i S) ∈ tightFamily f x' :=
    hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx'_ext.1 hSe_x' hB'
  -- Read off `-x i` and `x' i` from the tight sets and subtract.
  have hi_neg_S : i ∈ (orthantOfFinset S).neg := by
    rw [neg_orthantOfFinset, Finset.mem_sdiff]; exact ⟨Finset.mem_univ i, hiS⟩
  have hi_pos_ins : i ∈ (orthantOfFinset (insert i S)).pos := by
    rw [pos_orthantOfFinset]; exact Finset.mem_insert_self i S
  have herase_eq : (orthantOfFinset (insert i S)).erase i = (orthantOfFinset S).erase i := by
    ext k
    · simp [pos_orthantOfFinset, Finset.mem_erase]
    · simp only [SignedSubset.neg_erase, neg_orthantOfFinset, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      tauto
  have hx_i : -x i = f (orthantOfFinset S) - f ((orthantOfFinset S).erase i) := by
    have h := evalSigned_sub_erase_of_mem_neg x hi_neg_S
    rw [mem_tightFamily_iff.1 hS, mem_tightFamily_iff.1 hSe] at h
    exact h.symm
  have hx'_i : x' i = f (orthantOfFinset (insert i S)) - f ((orthantOfFinset S).erase i) := by
    have h := evalSigned_sub_erase_of_mem_pos x' hi_pos_ins
    rw [herase_eq, mem_tightFamily_iff.1 hSins_x', mem_tightFamily_iff.1 hSe_x'] at h
    exact h.symm
  have hstep_i : x' i = x i + 2 * capacityPosPos f x i i := by
    rw [capacityPosPos_eq_arcCapacity]
    change x i + c * arcReal (arcPos i i) i = x i + 2 * c
    simp only [arcReal_apply, arcPos_apply, ↓reduceIte]
    push_cast; ring
  linarith

/-- Existence of an orthant `(S, N \ S) ∈ ℱ(x)` with `i ∉ S` and `(S, N \ S \ {i}) ∈ ℱ(x)` for any
positive selfloop `2 e_i ∈ ℋ(x)` (yielding eq. `eq:c-2i` unconditionally). -/
theorem exists_orthant_two_mul_capacity_posSelfloop {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i : N} (ha : arcPos i i ∈ (vertexHasse f x).arcs) :
    ∃ S : Finset N, i ∉ S ∧ orthantOfFinset S ∈ tightFamily f x ∧
      (orthantOfFinset S).erase i ∈ tightFamily f x ∧
      2 * capacityPosPos f x i i =
        f (orthantOfFinset S) + f (orthantOfFinset (insert i S)) -
          2 * f ((orthantOfFinset S).erase i) := by
  classical
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have ha_b : IsBidirectedBoundary (arcPos i i) := isBidirectedBoundary_arcPos i i
  let Fa : Finset (SignedSubset N) :=
    Finset.univ.filter fun A => A ∈ tightFamily f x ∧ dotInt (arcPos i i) A.charVec = 0
  have hFa_ne : Fa.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, empty_mem_tightFamily hf.map_empty x, ?_⟩⟩
    rw [dotInt_arcPos, SignedSubset.charVec_empty]; rfl
  obtain ⟨M, hM_mem, hM_max⟩ := Fa.exists_max_image (fun A => A.support.card) hFa_ne
  obtain ⟨hMx, hMdot⟩ := (Finset.mem_filter.1 hM_mem).2
  have hi_not_M : i ∉ M.support := by
    rw [dotInt_arcPos] at hMdot
    have h0 : M.charVec i = 0 := by omega
    have ⟨hnp, hnn⟩ := SignedSubset.charVec_eq_zero_iff.1 h0
    rw [SignedSubset.mem_support]; tauto
  have hM_supp : M.support = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hk hki; exact hi_not_M (hki ▸ hk)
    · intro hki
      by_contra hkM
      -- Show `k ∉ B.support` for every `B ∈ Fa`.
      have hk_none : ∀ B ∈ tightFamily f x, dotInt (arcPos i i) B.charVec = 0 → k ∉ B.support := by
        intro B hBx hBdot hkB
        let C := M.conformalUnion B
        have hCx : C ∈ tightFamily f x :=
          tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hMx hBx
        have hi_not_B : i ∉ B.support := by
          rw [dotInt_arcPos] at hBdot
          have ⟨hnp, hnn⟩ := SignedSubset.charVec_eq_zero_iff.1 (show B.charVec i = 0 by omega)
          rw [SignedSubset.mem_support]; tauto
        have hCdot : dotInt (arcPos i i) C.charVec = 0 := by
          rw [dotInt_arcPos]
          have hiC : i ∉ C.support := by
            rw [SignedSubset.support_conformalUnion, Finset.mem_union]
            tauto
          rw [SignedSubset.charVec_of_notMem_support hiC]; rfl
        have hCFa : C ∈ Fa := Finset.mem_filter.2 ⟨Finset.mem_univ C, hCx, hCdot⟩
        have hcard_le := hM_max C hCFa
        have hss : M.support ⊂ C.support := by
          rw [SignedSubset.support_conformalUnion, Finset.ssubset_iff_of_subset
            Finset.subset_union_left]
          exact ⟨k, Finset.mem_union_right _ hkB, hkM⟩
        exact absurd (Finset.card_lt_card hss) (not_lt.2 hcard_le)
      -- Then both `2 e_k` and `-2 e_k` lie in `G̃'(x, 2 e_i)`, contradicting unique opposing pair!
      have hIdeals_eq : (augmentGraph f x (arcPos i i) ha_b).transitiveClosure.ideals =
          {B | B ∈ tightFamily f x ∧ dotInt (arcPos i i) B.charVec = 0} := by
        rw [ideals_transitiveClosure, augmentGraph_eq_addNegArc]
        ext B
        rw [BidirectedGraph.mem_ideals_iff]
        have haG : arcPos i i ∈ (vertexSignedPoset f x).arcs := by
          rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
            (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
          exact ha.1
        constructor
        · intro hB
          have hBx : B ∈ tightFamily f x := by
            rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
            exact fun v hv => hB v ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
          have h1 := (mem_vertexSignedPoset_iff.1 haG).2 B hBx
          have h2 := hB (-arcPos i i) ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
          rw [dotInt_neg_left] at h2
          exact ⟨hBx, by omega⟩
        · rintro ⟨hBx, hBdot⟩ v hv
          rcases (BidirectedGraph.mem_addNegArc_iff ha_b).1 hv with rfl | hvG
          · rw [dotInt_neg_left, hBdot]; omega
          · exact (mem_vertexSignedPoset_iff.1 hvG).2 B hBx
      have hpos_k : arcPos k k ∈ (augmentGraph f x (arcPos i i) ha_b).transitiveClosure.arcs := by
        rw [← familyBidirectedGraph_ideals_eq_self
          (augmentGraph f x (arcPos i i) ha_b).isTransitive_transitiveClosure,
          mem_familyBidirectedGraph_iff, hIdeals_eq]
        refine ⟨isBidirectedBoundary_arcPos k k, fun B hB => ?_⟩
        rw [dotInt_arcPos, SignedSubset.charVec_of_notMem_support (hk_none B hB.1 hB.2)]
        omega
      have hneg_k : -arcPos k k ∈ (augmentGraph f x (arcPos i i) ha_b).transitiveClosure.arcs := by
        rw [← familyBidirectedGraph_ideals_eq_self
          (augmentGraph f x (arcPos i i) ha_b).isTransitive_transitiveClosure,
          mem_familyBidirectedGraph_iff, hIdeals_eq]
        refine ⟨(isBidirectedBoundary_arcPos k k).neg, fun B hB => ?_⟩
        rw [dotInt_neg_left, dotInt_arcPos,
          SignedSubset.charVec_of_notMem_support (hk_none B hB.1 hB.2)]
        omega
      have hopp := (opposing_pair_augmentGraph_iff hx ha (arcPos k k)).1 ⟨hpos_k, hneg_k⟩
      rcases hopp with h | h
      · have := congrFun h k; simp [arcPos_apply, hki] at this
      · have := congrFun h k; simp [arcPos_apply, hki] at this
  -- Take `S := M.pos`.
  refine ⟨M.pos, fun hi => hi_not_M (SignedSubset.mem_support.2 (Or.inl hi)), ?_, ?_, ?_⟩
  · -- Show `orthantOfFinset M.pos ∈ tightFamily f x`.
    have haG : arcPos i i ∈ (vertexSignedPoset f x).arcs := by
      rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
        (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
      exact ha.1
    have hi_not_pos : i ∉ satPos f x :=
      (arcPos_self_mem_vertexSignedPoset_iff hx.1).1 haG
    obtain ⟨B, hB, hiB⟩ := exists_mem_tightFamily_support_of_extreme hx i
    have hiB_neg : i ∈ B.neg := by
      rcases SignedSubset.mem_support.1 hiB with hp | hn
      · exact absurd ((mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨B, hB, hp⟩) hi_not_pos
      · exact hn
    have hconf : M.conformalUnion B = orthantOfFinset M.pos := by
      ext k
      · simp only [SignedSubset.mem_conformalUnion_pos, pos_orthantOfFinset]
        by_cases hki : k = i
        · rw [hki]
          have hnp : i ∉ M.pos := fun h => hi_not_M (SignedSubset.mem_support.2 (Or.inl h))
          simp [hnp, Finset.disjoint_right.1 B.disjoint hiB_neg]
        · have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
          rcases SignedSubset.mem_support.1 hkS with hp | hn
          · simp [hp]
          · simp [hn, Finset.disjoint_right.1 M.disjoint hn]
      · simp only [SignedSubset.mem_conformalUnion_neg, neg_orthantOfFinset, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases hki : k = i
        · rw [hki]
          have hnp : i ∉ M.pos := fun h => hi_not_M (SignedSubset.mem_support.2 (Or.inl h))
          simp [hnp, hiB_neg]
        · have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
          rcases SignedSubset.mem_support.1 hkS with hp | hn
          · simp [hp, Finset.disjoint_left.1 M.disjoint hp]
          · simp [hn, Finset.disjoint_right.1 M.disjoint hn]
    exact hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hMx hB
  · have herase : (orthantOfFinset M.pos).erase i = M := by
      ext k
      · simp only [SignedSubset.pos_erase, pos_orthantOfFinset, Finset.mem_erase]
        exact ⟨fun h => h.2,
          fun h => ⟨fun hki => hi_not_M (SignedSubset.mem_support.2 (Or.inl (hki ▸ h))), h⟩⟩
      · simp only [SignedSubset.neg_erase, neg_orthantOfFinset, Finset.mem_erase, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hki, hnp⟩
          have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
          rcases SignedSubset.mem_support.1 hkS with hp | hn
          · exact absurd hp hnp
          · exact hn
        · intro hn
          exact ⟨fun hki => hi_not_M (SignedSubset.mem_support.2 (Or.inr (hki ▸ hn))),
            Finset.disjoint_right.1 M.disjoint hn⟩
    rw [herase]; exact hMx
  · -- Apply `two_mul_capacity_posSelfloop`.
    have hiS : i ∉ M.pos := fun h => hi_not_M (SignedSubset.mem_support.2 (Or.inl h))
    have herase : (orthantOfFinset M.pos).erase i = M := by
      ext k
      · simp only [SignedSubset.pos_erase, pos_orthantOfFinset, Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨fun hki => hiS (hki ▸ h), h⟩⟩
      · simp only [SignedSubset.neg_erase, neg_orthantOfFinset, Finset.mem_erase, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hki, hnp⟩
          have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
          rcases SignedSubset.mem_support.1 hkS with hp | hn
          · exact absurd hp hnp
          · exact hn
        · intro hn
          exact ⟨fun hki => hi_not_M (SignedSubset.mem_support.2 (Or.inr (hki ▸ hn))),
            Finset.disjoint_right.1 M.disjoint hn⟩
    have haG : arcPos i i ∈ (vertexSignedPoset f x).arcs := by
      rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
        (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
      exact ha.1
    have hi_not_pos : i ∉ satPos f x :=
      (arcPos_self_mem_vertexSignedPoset_iff hx.1).1 haG
    obtain ⟨B, hB, hiB⟩ := exists_mem_tightFamily_support_of_extreme hx i
    have hiB_neg : i ∈ B.neg := by
      rcases SignedSubset.mem_support.1 hiB with hp | hn
      · exact absurd ((mem_satPos_iff_exists_mem_tightFamily hx.1).2 ⟨B, hB, hp⟩) hi_not_pos
      · exact hn
    have hconf : M.conformalUnion B = orthantOfFinset M.pos := by
      ext k
      · simp only [SignedSubset.mem_conformalUnion_pos, pos_orthantOfFinset]
        by_cases hki : k = i
        · rw [hki]; simp [hiS, Finset.disjoint_right.1 B.disjoint hiB_neg]
        · have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
          rcases SignedSubset.mem_support.1 hkS with hp | hn
          · simp [hp]
          · simp [hn, Finset.disjoint_right.1 M.disjoint hn]
      · simp only [SignedSubset.mem_conformalUnion_neg, neg_orthantOfFinset, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases hki : k = i
        · rw [hki]; simp [hiS, hiB_neg]
        · have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
          rcases SignedSubset.mem_support.1 hkS with hp | hn
          · simp [hp, Finset.disjoint_left.1 M.disjoint hp]
          · simp [hn, Finset.disjoint_right.1 M.disjoint hn]
    have hS : orthantOfFinset M.pos ∈ tightFamily f x :=
      hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hMx hB
    exact two_mul_capacity_posSelfloop hf hx ha hiS hS (by rw [herase]; exact hMx)

/-- **Lemma `capacity`, eq. `eq:c-2in`**: for a negative selfloop `-2 e_i ∈ ℋ(x)` and any orthant
`(S, N \ S) ∈ ℱ(x)` with `i ∈ S` and `(S \ {i}, N \ S) ∈ ℱ(x)`,
`2 c(x, -i, -i) = f(S, N \ S) + f(S \ {i}, N \ (S \ {i})) - 2 f(S \ {i}, N \ S)`. -/
theorem two_mul_capacity_negSelfloop {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i : N} (ha : arcNeg i i ∈ (vertexHasse f x).arcs)
    {S : Finset N} (hiS : i ∈ S)
    (hS : orthantOfFinset S ∈ tightFamily f x)
    (hSe : (orthantOfFinset S).erase i ∈ tightFamily f x) :
    2 * capacityNegNeg f x i i =
      f (orthantOfFinset S) + f (orthantOfFinset (S.erase i)) -
        2 * f ((orthantOfFinset S).erase i) := by
  have hstep := step_along_vertexHasse hf hx ha
  set c : ℝ := arcCapacity f x (arcNeg i i)
  set x' : N → ℝ := x + c • arcReal (arcNeg i i)
  have hx'_ext : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) := hstep.2.1
  have hinter := hstep.2.2.2.2.1
  have hnegaH' : -arcNeg i i ∈ (vertexHasse f x').arcs := hstep.2.2.2.2.2.1
  have hSe_x' : (orthantOfFinset S).erase i ∈ tightFamily f x' := by
    have hdot0 : dotInt (arcNeg i i) ((orthantOfFinset S).erase i).charVec = 0 := by
      simp only [dotInt_arcNeg, SignedSubset.charVec_erase, ↓reduceIte, add_zero, neg_zero]
    have hmem : (orthantOfFinset S).erase i ∈ tightFamily f x ∩ tightFamily f x' :=
      hinter.symm ▸ ⟨hSe, hdot0⟩
    exact hmem.2
  have hG' : (vertexSignedPoset f x').IsSignedPoset := isSignedPoset_vertexSignedPoset hx'_ext
  have hposG' : arcPos i i ∈ (vertexSignedPoset f x').arcs := by
    rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
      (vertexSignedPoset f x').transitiveClosure_eq_self hG'.isTransitive] at hnegaH'
    simpa [neg_arcNeg] using hnegaH'.1
  have hi_not_pos' : i ∉ satPos f x' :=
    (arcPos_self_mem_vertexSignedPoset_iff hx'_ext.1).1 hposG'
  obtain ⟨B', hB', hiB'⟩ := exists_mem_tightFamily_support_of_extreme hx'_ext i
  have hiB'_neg : i ∈ B'.neg := by
    rcases SignedSubset.mem_support.1 hiB' with hp | hn
    · exact absurd ((mem_satPos_iff_exists_mem_tightFamily hx'_ext.1).2 ⟨B', hB', hp⟩) hi_not_pos'
    · exact hn
  have hconf : ((orthantOfFinset S).erase i).conformalUnion B' = orthantOfFinset (S.erase i) := by
    ext k
    · simp only [SignedSubset.mem_conformalUnion_pos, SignedSubset.pos_erase,
        SignedSubset.neg_erase, pos_orthantOfFinset, neg_orthantOfFinset, Finset.mem_erase,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki; simp [Finset.disjoint_right.1 B'.disjoint hiB'_neg]
      · simp [hki]; tauto
    · simp only [SignedSubset.mem_conformalUnion_neg, SignedSubset.pos_erase,
        SignedSubset.neg_erase, pos_orthantOfFinset, neg_orthantOfFinset, Finset.mem_erase,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki; simp [hiB'_neg]
      · simp [hki]; tauto
  have hSera_x' : orthantOfFinset (S.erase i) ∈ tightFamily f x' :=
    hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx'_ext.1 hSe_x' hB'
  have hi_pos_S : i ∈ (orthantOfFinset S).pos := by rw [pos_orthantOfFinset]; exact hiS
  have hi_neg_era : i ∈ (orthantOfFinset (S.erase i)).neg := by
    rw [neg_orthantOfFinset, Finset.mem_sdiff]; exact ⟨Finset.mem_univ i, Finset.notMem_erase i S⟩
  have herase_eq : (orthantOfFinset (S.erase i)).erase i = (orthantOfFinset S).erase i := by
    ext k
    · simp only [SignedSubset.pos_erase, pos_orthantOfFinset, Finset.mem_erase]
      tauto
    · simp only [SignedSubset.neg_erase, neg_orthantOfFinset, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
  have hx_i : x i = f (orthantOfFinset S) - f ((orthantOfFinset S).erase i) := by
    have h := evalSigned_sub_erase_of_mem_pos x hi_pos_S
    rw [mem_tightFamily_iff.1 hS, mem_tightFamily_iff.1 hSe] at h
    exact h.symm
  have hx'_i : -x' i = f (orthantOfFinset (S.erase i)) - f ((orthantOfFinset S).erase i) := by
    have h := evalSigned_sub_erase_of_mem_neg x' hi_neg_era
    rw [herase_eq, mem_tightFamily_iff.1 hSera_x', mem_tightFamily_iff.1 hSe_x'] at h
    exact h.symm
  have hstep_i : x' i = x i - 2 * capacityNegNeg f x i i := by
    rw [capacityNegNeg_eq_arcCapacity]
    change x i + c * arcReal (arcNeg i i) i = x i - 2 * c
    simp only [arcReal_apply, arcNeg_apply, ↓reduceIte]
    push_cast; ring
  linarith

/-- Existence of an orthant `(S, N \ S) ∈ ℱ(x)` with `i ∈ S` and `(S \ {i}, N \ S) ∈ ℱ(x)` for any
negative selfloop `-2 e_i ∈ ℋ(x)` (yielding eq. `eq:c-2in` unconditionally). -/
theorem exists_orthant_two_mul_capacity_negSelfloop {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i : N} (ha : arcNeg i i ∈ (vertexHasse f x).arcs) :
    ∃ S : Finset N, i ∈ S ∧ orthantOfFinset S ∈ tightFamily f x ∧
      (orthantOfFinset S).erase i ∈ tightFamily f x ∧
      2 * capacityNegNeg f x i i =
        f (orthantOfFinset S) + f (orthantOfFinset (S.erase i)) -
          2 * f ((orthantOfFinset S).erase i) := by
  classical
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have ha_b : IsBidirectedBoundary (arcNeg i i) := isBidirectedBoundary_arcNeg i i
  let Fa : Finset (SignedSubset N) :=
    Finset.univ.filter fun A => A ∈ tightFamily f x ∧ dotInt (arcNeg i i) A.charVec = 0
  have hFa_ne : Fa.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, empty_mem_tightFamily hf.map_empty x, ?_⟩⟩
    rw [dotInt_arcNeg, SignedSubset.charVec_empty]; rfl
  obtain ⟨M, hM_mem, hM_max⟩ := Fa.exists_max_image (fun A => A.support.card) hFa_ne
  obtain ⟨hMx, hMdot⟩ := (Finset.mem_filter.1 hM_mem).2
  have hi_not_M : i ∉ M.support := by
    rw [dotInt_arcNeg] at hMdot
    have ⟨hnp, hnn⟩ := SignedSubset.charVec_eq_zero_iff.1 (show M.charVec i = 0 by omega)
    rw [SignedSubset.mem_support]; tauto
  have hM_supp : M.support = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hk hki; exact hi_not_M (hki ▸ hk)
    · intro hki
      by_contra hkM
      have hk_none : ∀ B ∈ tightFamily f x, dotInt (arcNeg i i) B.charVec = 0 → k ∉ B.support := by
        intro B hBx hBdot hkB
        let C := M.conformalUnion B
        have hCx : C ∈ tightFamily f x :=
          tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hMx hBx
        have hi_not_B : i ∉ B.support := by
          rw [dotInt_arcNeg] at hBdot
          have ⟨hnp, hnn⟩ := SignedSubset.charVec_eq_zero_iff.1 (show B.charVec i = 0 by omega)
          rw [SignedSubset.mem_support]; tauto
        have hCdot : dotInt (arcNeg i i) C.charVec = 0 := by
          rw [dotInt_arcNeg]
          have hiC : i ∉ C.support := by
            rw [SignedSubset.support_conformalUnion, Finset.mem_union]; tauto
          rw [SignedSubset.charVec_of_notMem_support hiC]; rfl
        have hCFa : C ∈ Fa := Finset.mem_filter.2 ⟨Finset.mem_univ C, hCx, hCdot⟩
        have hcard_le := hM_max C hCFa
        have hss : M.support ⊂ C.support := by
          rw [SignedSubset.support_conformalUnion, Finset.ssubset_iff_of_subset
            Finset.subset_union_left]
          exact ⟨k, Finset.mem_union_right _ hkB, hkM⟩
        exact absurd (Finset.card_lt_card hss) (not_lt.2 hcard_le)
      have hIdeals_eq : (augmentGraph f x (arcNeg i i) ha_b).transitiveClosure.ideals =
          {B | B ∈ tightFamily f x ∧ dotInt (arcNeg i i) B.charVec = 0} := by
        rw [ideals_transitiveClosure, augmentGraph_eq_addNegArc]
        ext B
        rw [BidirectedGraph.mem_ideals_iff]
        have haG : arcNeg i i ∈ (vertexSignedPoset f x).arcs := by
          rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
            (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
          exact ha.1
        constructor
        · intro hB
          have hBx : B ∈ tightFamily f x := by
            rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx.1, BidirectedGraph.mem_ideals_iff]
            exact fun v hv => hB v ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
          have h1 := (mem_vertexSignedPoset_iff.1 haG).2 B hBx
          have h2 := hB (-arcNeg i i) ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
          rw [dotInt_neg_left] at h2
          exact ⟨hBx, by omega⟩
        · rintro ⟨hBx, hBdot⟩ v hv
          rcases (BidirectedGraph.mem_addNegArc_iff ha_b).1 hv with rfl | hvG
          · rw [dotInt_neg_left, hBdot]; omega
          · exact (mem_vertexSignedPoset_iff.1 hvG).2 B hBx
      have hpos_k : arcPos k k ∈ (augmentGraph f x (arcNeg i i) ha_b).transitiveClosure.arcs := by
        rw [← familyBidirectedGraph_ideals_eq_self
          (augmentGraph f x (arcNeg i i) ha_b).isTransitive_transitiveClosure,
          mem_familyBidirectedGraph_iff, hIdeals_eq]
        refine ⟨isBidirectedBoundary_arcPos k k, fun B hB => ?_⟩
        rw [dotInt_arcPos, SignedSubset.charVec_of_notMem_support (hk_none B hB.1 hB.2)]
        omega
      have hneg_k : -arcPos k k ∈ (augmentGraph f x (arcNeg i i) ha_b).transitiveClosure.arcs := by
        rw [← familyBidirectedGraph_ideals_eq_self
          (augmentGraph f x (arcNeg i i) ha_b).isTransitive_transitiveClosure,
          mem_familyBidirectedGraph_iff, hIdeals_eq]
        refine ⟨(isBidirectedBoundary_arcPos k k).neg, fun B hB => ?_⟩
        rw [dotInt_neg_left, dotInt_arcPos,
          SignedSubset.charVec_of_notMem_support (hk_none B hB.1 hB.2)]
        omega
      have hopp := (opposing_pair_augmentGraph_iff hx ha (arcPos k k)).1 ⟨hpos_k, hneg_k⟩
      rcases hopp with h | h
      · have := congrFun h k; simp [arcPos_apply, arcNeg_apply, hki] at this
      · have := congrFun h k; simp [arcPos_apply, arcNeg_apply, hki] at this
  let S : Finset N := insert i M.pos
  have haG : arcNeg i i ∈ (vertexSignedPoset f x).arcs := by
    rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
      (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
    exact ha.1
  have hi_not_neg : i ∉ satNeg f x := (arcNeg_self_mem_vertexSignedPoset_iff hx.1).1 haG
  obtain ⟨B, hB, hiB⟩ := exists_mem_tightFamily_support_of_extreme hx i
  have hiB_pos : i ∈ B.pos := by
    rcases SignedSubset.mem_support.1 hiB with hp | hn
    · exact hp
    · exact absurd ((mem_satNeg_iff_exists_mem_tightFamily hx.1).2 ⟨B, hB, hn⟩) hi_not_neg
  have hconf : M.conformalUnion B = orthantOfFinset S := by
    ext k
    · simp only [SignedSubset.mem_conformalUnion_pos, pos_orthantOfFinset, S, Finset.mem_insert]
      by_cases hki : k = i
      · rw [hki]
        have hnn : i ∉ M.neg := fun h => hi_not_M (SignedSubset.mem_support.2 (Or.inr h))
        simp [hnn, hiB_pos]
      · have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
        rcases SignedSubset.mem_support.1 hkS with hp | hn
        · simp [hp]
        · simp [hki, hn, Finset.disjoint_right.1 M.disjoint hn]
    · simp only [SignedSubset.mem_conformalUnion_neg, neg_orthantOfFinset, S, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      by_cases hki : k = i
      · rw [hki]
        have hnn : i ∉ M.neg := fun h => hi_not_M (SignedSubset.mem_support.2 (Or.inr h))
        simp [hnn, Finset.disjoint_left.1 B.disjoint hiB_pos]
      · have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
        rcases SignedSubset.mem_support.1 hkS with hp | hn
        · simp [hki, hp, Finset.disjoint_left.1 M.disjoint hp]
        · simp [hki, hn, Finset.disjoint_right.1 M.disjoint hn]
  have hS : orthantOfFinset S ∈ tightFamily f x :=
    hconf ▸ tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hMx hB
  have herase : (orthantOfFinset S).erase i = M := by
    ext k
    · simp only [SignedSubset.pos_erase, pos_orthantOfFinset, S, Finset.mem_erase,
        Finset.mem_insert]
      constructor
      · rintro ⟨hki, rfl | hp⟩
        · exact absurd rfl hki
        · exact hp
      · intro hp
        exact ⟨fun hki => hi_not_M (SignedSubset.mem_support.2 (Or.inl (hki ▸ hp))), Or.inr hp⟩
    · simp only [SignedSubset.neg_erase, neg_orthantOfFinset, S, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      constructor
      · rintro ⟨hki, _, hnp⟩
        have hkS : k ∈ M.support := hM_supp ▸ Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
        rcases SignedSubset.mem_support.1 hkS with hp | hn
        · exact absurd hp hnp
        · exact hn
      · intro hn
        have hki : k ≠ i := fun h => hi_not_M (SignedSubset.mem_support.2 (Or.inr (h ▸ hn)))
        exact ⟨hki, hki, Finset.disjoint_right.1 M.disjoint hn⟩
  exact ⟨S, Finset.mem_insert_self i M.pos, hS, herase ▸ hMx,
    two_mul_capacity_negSelfloop hf hx ha (Finset.mem_insert_self i M.pos) hS (herase ▸ hMx)⟩

end SelfloopCapacity

/-! ### Claim II `(C2-1)`–`(C2-4)` and Non-Selfloop Capacities (`eq:c_ij`, `-i-j`, `i-j`) -/

section NonSelfloopCapacity

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [Fintype N] in
theorem not_isSelfloop_arcDiff_of_ne {i j : N} (hij : i ≠ j) : ¬ IsSelfloop (arcDiff i j) := by
  intro h; rcases isSelfloop_iff.1 h with ⟨a, h | h⟩
  · have h1 := congrFun h i; have h2 := congrFun h j
    simp only [arcDiff_apply, arcPos_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega
  · have h1 := congrFun h i; have h2 := congrFun h j
    simp only [arcDiff_apply, arcNeg_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega

omit [Fintype N] in
theorem not_isSelfloop_arcPos_of_ne {i j : N} (hij : i ≠ j) : ¬ IsSelfloop (arcPos i j) := by
  intro h; rcases isSelfloop_iff.1 h with ⟨a, h | h⟩
  · have h1 := congrFun h i; have h2 := congrFun h j
    simp only [arcPos_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega
  · have h1 := congrFun h i
    simp only [arcPos_apply, arcNeg_apply, ↓reduceIte, hij] at h1
    split_ifs at h1 <;> omega

omit [Fintype N] in
theorem not_isSelfloop_arcNeg_of_ne {i j : N} (hij : i ≠ j) : ¬ IsSelfloop (arcNeg i j) := by
  intro h; rcases isSelfloop_iff.1 h with ⟨a, h | h⟩
  · have h1 := congrFun h i
    simp only [arcNeg_apply, arcPos_apply, ↓reduceIte, hij] at h1
    split_ifs at h1 <;> omega
  · have h1 := congrFun h i; have h2 := congrFun h j
    simp only [arcNeg_apply, ↓reduceIte, hij, hij.symm] at h1 h2
    split_ifs at h1 h2 <;> omega

/-- **Claim II (Appendix A)** for `a = e_i + e_j ∈ ℋ(x)` (`i ≠ j`), `i ∈ sat^{(+)}(x)`,
`j ∈ dep(x, +i)^-`: proves `(C2-1)`–`(C2-4)` and both coordinate formulas for `x(i)` and `x'(i)`. -/
theorem claimII_posPos {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcPos i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satPos f x) (hj : j ∈ (depPos f x i).neg) :
    let D := depPos f x i
    let x' := x + arcCapacity f x (arcPos i j) • arcReal (arcPos i j)
    D ∈ tightFamily f x ∧
    D.erase i ∈ tightFamily f x ∧
    (D.erase i).erase j ∈ tightFamily f x' ∧
    D.erase j ∈ tightFamily f x' ∧
    x i = f D - f (D.erase i) ∧
    x' i = f (D.erase j) - f ((D.erase i).erase j) := by
  intro D x'
  have hstep := step_along_vertexHasse hf hx ha
  have hx'_ext : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) := hstep.2.1
  have hinter := hstep.2.2.2.2.1
  have hnegaH' := hstep.2.2.2.2.2.1
  have htc_eq := hstep.2.2.2.2.2.2
  have ha_b : IsBidirectedBoundary (arcPos i j) := isBidirectedBoundary_arcPos i j
  have hG' : (vertexSignedPoset f x').IsSignedPoset := isSignedPoset_vertexSignedPoset hx'_ext
  have ⟨hDi, hii, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hi
  have hjD : j ∈ D.neg := hj
  -- `(C2-1)`: `D ∈ ℱ(x)` and `(C2-2)`: `D.erase i ∈ ℱ(x)`.
  have hC22 : D.erase i ∈ tightFamily f x := erase_depPos_mem_tightFamily hf hx hi
  -- `D ∈ ℱ(x')` since `⟨e_i + e_j, χ_D⟩ = 1 + (-1) = 0`.
  have hDi' : D ∈ tightFamily f x' := by
    have hdot0 : dotInt (arcPos i j) D.charVec = 0 := by
      rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hii, SignedSubset.charVec_of_mem_neg hjD]
      omega
    have hmem : D ∈ tightFamily f x ∩ tightFamily f x' := hinter.symm ▸ ⟨hDi, hdot0⟩
    exact hmem.2
  -- Helper: any arc of `G(x)` or `G(x')` belongs to `G̃'(x, e_i + e_j)`.
  have hmem_tc_x : ∀ v ∈ (vertexSignedPoset f x).arcs,
      v ∈ (augmentGraph f x (arcPos i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x).addNegArc (arcPos i j) ha_b).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
  have hmem_tc_x' : ∀ v ∈ (vertexSignedPoset f x').arcs,
      v ∈ (augmentGraph f x (arcPos i j) ha_b).transitiveClosure.arcs := fun v hv => by
    rw [htc_eq, augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x').addNegArc (-arcPos i j) ha_b.neg).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inr hv))
  have hnega_tc : arcNeg i j ∈ (augmentGraph f x (arcPos i j) ha_b).transitiveClosure.arcs := by
    rw [← neg_arcPos, augmentGraph_eq_addNegArc]
    exact ((vertexSignedPoset f x).addNegArc (arcPos i j) ha_b).subset_transitiveClosure
      ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
  have htc_tr := (BidirectedGraph.isTransitive_iff.1
    (augmentGraph f x (arcPos i j) ha_b).isTransitive_transitiveClosure).1
  -- `(C2-4)`: `D.erase j ∈ ℱ(x')`.
  have hC24 : D.erase j ∈ tightFamily f x' := by
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx'_ext.1, BidirectedGraph.mem_ideals_iff]
    intro v hv
    have hleD : dotInt v D.charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hv).2 D hDi'
    rw [dotInt_erase, SignedSubset.charVec_of_mem_neg hjD]
    by_cases hvj : v j ≤ 0
    · omega
    · push Not at hvj
      rcases isBidirectedBoundary_iff.1 ((vertexSignedPoset f x').valid v hv) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [arcDiff_apply] at hvj
        have haj : j = a := by by_contra h; split_ifs at hvj <;> omega
        subst haj
        simp only [dotInt_arcDiff, arcDiff_apply, hab, ↓reduceIte,
          SignedSubset.charVec_of_mem_neg hjD]
        by_cases hb : b ∈ D.neg
        · exfalso
          have hbi : b ≠ i := fun h => Finset.disjoint_left.1 D.disjoint hii (h ▸ hb)
          have hpos_ib : arcPos i b ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, hbi.symm, Or.inl ⟨hi, hb⟩, rfl⟩)))))
          have hsum : arcPos i b + arcNeg i j = arcDiff b j := by
            funext k; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
          have hopp_ib : OppositelyIncident (arcPos i b) (arcNeg i j) :=
            oppositelyIncident_iff.2 ⟨i, by simp [arcPos_apply, arcNeg_apply, hbi.symm, hij]⟩
          have hne_sum : arcPos i b + arcNeg i j ≠ 0 := by
            rw [hsum]; exact (isBidirectedBoundary_arcDiff (Ne.symm hab)).ne_zero
          have hbj_tc : arcDiff b j ∈ (augmentGraph f x (arcPos i j) ha_b).transitiveClosure.arcs :=
            hsum ▸ htc_tr _ (hmem_tc_x _ hpos_ib) _ hnega_tc
              (fun h => not_isSelfloop_arcPos_of_ne hbi.symm h.1) hopp_ib hne_sum
          have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff j b)).1
            ⟨hmem_tc_x' _ hv, by simpa [neg_arcDiff] using hbj_tc⟩
          rcases hopp with h | h
          · have h1 := congrFun h b; have h2 := congrFun h j
            simp only [arcDiff_apply, arcPos_apply, ↓reduceIte, hab, Ne.symm hab] at h1 h2
            split_ifs at h1 h2 <;> omega
          · have h1 := congrFun h j
            simp only [arcDiff_apply, Pi.neg_apply, arcPos_apply, ↓reduceIte, hab] at h1
            split_ifs at h1 <;> omega
        · rcases SignedSubset.charVec_range D b with h1 | h1 | h1
          · omega
          · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hb
          · omega
      · rw [arcPos_apply] at hvj
        by_cases hab : a = b
        · subst hab
          have haj : j = a := by by_contra h; simp [h] at hvj
          subst haj
          simp only [dotInt_arcPos, arcPos_apply, ↓reduceIte,
            SignedSubset.charVec_of_mem_neg hjD]
          omega
        · have hor : j = a ∨ j = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvj
          have hstep_p : ∀ k : N, k ≠ j → arcPos j k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcPos j k) D.charVec - arcPos j k j * (-1) ≤ 0 := by
            intro k hkj hjk
            simp only [dotInt_arcPos, arcPos_apply, hkj.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_neg hjD]
            by_cases hk : k ∈ D.pos
            · exfalso
              by_cases hki : k = i
              · subst k
                have hnegG' : -arcPos i j ∈ (vertexSignedPoset f x').arcs := by
                  rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
                    (vertexSignedPoset f x').transitiveClosure_eq_self hG'.isTransitive] at hnegaH'
                  exact hnegaH'.1
                exact BidirectedGraph.noOpposingArcs_iff.1 hG'.noOpposingArcs _
                  (arcPos_comm j i ▸ hjk) hnegG'
              · have hdiff_ik : arcDiff i k ∈ (vertexSignedPoset f x).arcs := by
                  rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset
                    hf.isBisubmodular hx.1]
                  exact (vertexGraphRaw f x).subset_transitiveClosure
                    (mem_vertexGraphRaw_iff.2
                      (Or.inr (Or.inr (Or.inl ⟨i, k, Ne.symm hki, Or.inl ⟨hi, hk⟩, rfl⟩))))
                have hsum : arcDiff i k + arcNeg i j = arcNeg j k := by
                  funext m; simp [arcDiff_apply, arcNeg_apply]; ring
                have hopp_ik : OppositelyIncident (arcDiff i k) (arcNeg i j) :=
                  oppositelyIncident_iff.2
                    ⟨i, by simp [arcDiff_apply, arcNeg_apply, Ne.symm hki, hij]⟩
                have hne_sum : arcDiff i k + arcNeg i j ≠ 0 := by
                  rw [hsum]; exact (isBidirectedBoundary_arcNeg j k).ne_zero
                have hnjk_tc :
                    arcNeg j k ∈ (augmentGraph f x (arcPos i j) ha_b).transitiveClosure.arcs :=
                  hsum ▸ htc_tr _ (hmem_tc_x _ hdiff_ik) _ hnega_tc
                    (fun h => not_isSelfloop_arcDiff_of_ne (Ne.symm hki) h.1) hopp_ik hne_sum
                have hopp := (opposing_pair_augmentGraph_iff hx ha (arcPos j k)).1
                  ⟨hmem_tc_x' _ hjk, by simpa [neg_arcPos] using hnjk_tc⟩
                rcases hopp with h | h
                · have h1 := congrFun h k
                  simp only [arcPos_apply, ↓reduceIte, hkj, hki] at h1
                  omega
                · have h1 := congrFun h j
                  simp only [arcPos_apply, Pi.neg_apply, ↓reduceIte, hkj.symm, hij.symm] at h1
                  omega
            · rcases SignedSubset.charVec_range D k with h1 | h1 | h1
              · exact absurd (SignedSubset.charVec_eq_one_iff.1 h1) hk
              · omega
              · omega
          rcases hor with rfl | rfl
          · exact hstep_p b (Ne.symm hab) hv
          · rw [arcPos_comm] at hv ⊢
            exact hstep_p a hab hv
      · rw [arcNeg_apply] at hvj; split_ifs at hvj <;> omega
  -- `(C2-3)`: `(D.erase i).erase j ∈ ℱ(x')` (equivalently `(D.erase j).erase i ∈ ℱ(x')`).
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
          have haD : a ∈ D.pos := (Finset.mem_erase.1 (SignedSubset.pos_erase D j ▸ ha_p)).2
          have harc : arcDiff i a ∈ (vertexSignedPoset f x).arcs := by
            rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
            exact (vertexGraphRaw f x).subset_transitiveClosure
              (mem_vertexGraphRaw_iff.2
                (Or.inr (Or.inr (Or.inl ⟨i, a, hab.symm, Or.inl ⟨hi, haD⟩, rfl⟩))))
          have hopp := (opposing_pair_augmentGraph_iff hx ha (arcDiff a i)).1
            ⟨hmem_tc_x' _ hv, by simpa [neg_arcDiff] using hmem_tc_x _ harc⟩
          rcases hopp with h | h
          · have h1 := congrFun h i
            simp only [arcDiff_apply, arcPos_apply, ↓reduceIte, hab.symm, hij] at h1; omega
          · have h1 := congrFun h a
            simp only [arcDiff_apply, Pi.neg_apply, arcPos_apply, ↓reduceIte, hab] at h1
            split_ifs at h1 <;> omega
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
          simp only [dotInt_arcNeg, arcNeg_apply, ↓reduceIte,
            SignedSubset.charVec_of_mem_pos hii_j]
          omega
        · have hor : i = a ∨ i = b := by by_contra h; push Not at h; simp [h.1, h.2] at hvi
          have hstep_n : ∀ k : N, k ≠ i → arcNeg i k ∈ (vertexSignedPoset f x').arcs →
              dotInt (arcNeg i k) (D.erase j).charVec - arcNeg i k i ≤ 0 := by
            intro k hki hik
            simp only [dotInt_arcNeg, arcNeg_apply, hki.symm, ↓reduceIte,
              SignedSubset.charVec_of_mem_pos hii_j]
            by_cases hk : k ∈ (D.erase j).neg
            · exfalso
              have hk' := Finset.mem_erase.1 (SignedSubset.neg_erase D j ▸ hk)
              have hkj : k ≠ j := hk'.1
              have hkD : k ∈ D.neg := hk'.2
              have harc : arcPos i k ∈ (vertexSignedPoset f x).arcs := by
                rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
                exact (vertexGraphRaw f x).subset_transitiveClosure
                  (mem_vertexGraphRaw_iff.2
                    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, k, hki.symm, Or.inl ⟨hi, hkD⟩, rfl⟩)))))
              have hopp := (opposing_pair_augmentGraph_iff hx ha (arcPos i k)).1
                ⟨hmem_tc_x _ harc, by simpa [neg_arcPos] using hmem_tc_x' _ hik⟩
              rcases hopp with h | h
              · have h1 := congrFun h k
                simp only [arcPos_apply, ↓reduceIte, hki, hkj] at h1; omega
              · have h1 := congrFun h i
                simp only [arcPos_apply, Pi.neg_apply, ↓reduceIte, hki.symm, hij] at h1; omega
            · rcases SignedSubset.charVec_range (D.erase j) k with h1 | h1 | h1
              · omega
              · exact absurd (SignedSubset.charVec_eq_neg_one_iff.1 h1) hk
              · omega
          rcases hor with rfl | rfl
          · exact hstep_n b (Ne.symm hab) hv
          · rw [arcNeg_comm] at hv ⊢
            exact hstep_n a hab hv
  -- Coordinate formulas for `x i` and `x' i`.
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

/-- **Lemma `capacity`, eq. `eq:c_ij`**: for `arcPos i j ∈ ℋ(x)` (`i ≠ j`), `i ∈ sat^{(+)}(x)`,
and `j ∈ dep(x, +i)^-`,
`c(x, i, j) = f(dep(x, +i) \ {i}) + f(dep(x, +i) \ {j}) - f(dep(x, +i) \ {i, j}) - f(dep(x, +i))`.
-/
theorem capacity_posPos_eq {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcPos i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satPos f x) (hj : j ∈ (depPos f x i).neg) :
    capacityPosPos f x i j =
      f ((depPos f x i).erase i) + f ((depPos f x i).erase j) -
        f (((depPos f x i).erase i).erase j) - f (depPos f x i) := by
  have hc2 := claimII_posPos hf hx hij ha hi hj
  set c := arcCapacity f x (arcPos i j)
  have hstep_i : (x + c • arcReal (arcPos i j)) i = x i + capacityPosPos f x i j := by
    rw [capacityPosPos_eq_arcCapacity]
    change x i + c * arcReal (arcPos i j) i = x i + c
    simp only [arcReal_apply, arcPos_apply, hij, ↓reduceIte]
    push_cast; ring
  linarith [hc2.2.2.2.2.1, hc2.2.2.2.2.2]

/-- **Lemma `capacity` ("Furthermore" part — dependence symmetry)**:
if `j ∈ dep(x, +i)^-` and `dep(x, +j)^-` is nonempty, then `j ∈ sat^{(+)}(x)` and
`i ∈ dep(x, +j)^-`. -/
theorem mem_depPos_neg_of_nonempty {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    {x : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) {i j : N}
    (hi : i ∈ satPos f x) (hj : j ∈ (depPos f x i).neg)
    (hne : (depPos f x j).neg.Nonempty) :
    j ∈ satPos f x ∧ i ∈ (depPos f x j).neg := by
  have hj_sat : j ∈ satPos f x := by
    by_contra hns
    have hnot : ¬ ∃ A ∈ tightFamily f x, j ∈ A.pos := by
      rwa [← mem_satPos_iff_exists_mem_tightFamily hx]
    have hempty : depPos f x j = ∅ := depPos_eq_empty_of_not_exists hnot
    rw [hempty, SignedSubset.neg_empty] at hne
    exact Finset.not_nonempty_empty hne
  exact ⟨hj_sat, (mem_depPos_neg_iff_symm hf hx hi hj_sat).1 hj⟩

/-- **Lemma `capacity` ("Furthermore" part — formula symmetry)**:
for `arcPos i j ∈ ℋ(x)` (`i ≠ j`), when `i, j ∈ sat^{(+)}(x)` and `j ∈ dep(x, +i)^-`, we have
`i ∈ dep(x, +j)^-`, `c(x, i, j) = c(x, j, i)`, and the `dep(x, +i)` and `dep(x, +j)` formulas
both equal `c(x, i, j)`. -/
theorem capacity_posPos_formula_symm {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {i j : N} (hij : i ≠ j) (ha : arcPos i j ∈ (vertexHasse f x).arcs)
    (hi : i ∈ satPos f x) (hj : j ∈ satPos f x) (hji : j ∈ (depPos f x i).neg) :
    i ∈ (depPos f x j).neg ∧
    capacityPosPos f x i j = capacityPosPos f x j i ∧
    f ((depPos f x i).erase i) + f ((depPos f x i).erase j) -
      f (((depPos f x i).erase i).erase j) - f (depPos f x i) =
    f ((depPos f x j).erase j) + f ((depPos f x j).erase i) -
      f (((depPos f x j).erase j).erase i) - f (depPos f x j) := by
  have hij_neg : i ∈ (depPos f x j).neg :=
    (mem_depPos_neg_iff_symm hf.isBisubmodular hx.1 hi hj).1 hji
  have hcomm : capacityPosPos f x i j = capacityPosPos f x j i := capacityPosPos_comm f x i j
  have h1 := capacity_posPos_eq hf hx hij ha hi hji
  have h2 := capacity_posPos_eq hf hx hij.symm (arcPos_comm i j ▸ ha) hj hij_neg
  exact ⟨hij_neg, hcomm, by linarith⟩


end NonSelfloopCapacity

end Papers.arxiv_2405_01039
