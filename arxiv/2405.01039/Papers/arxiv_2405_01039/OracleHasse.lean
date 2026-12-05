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
# `O(1)` Signed-Poset Lookup and `O(n)` One-Step Hasse Irreducibility Tests

This module implements `O(1)` membership queries in the vertex signed poset `G(x)` from
`VertexOracleData` and zero-oracle `O(n)` one-step irreducibility tests for membership in the
Hasse diagram `ℋ(x)`.

## Main definitions

* `hasArcPosBool`, `hasArcNegBool`, `hasArcDiffBool`: `O(1)` membership predicates in `G(x)`.
* `isHasseArcPosM`, `isHasseArcNegM`, `isHasseArcDiffM`: `O(n)` zero-oracle Hasse tests.

## Main results

* `hasArcPosBool_iff`, `hasArcNegBool_iff`, `hasArcDiffBool_iff`: Exact equivalence with
  `vertexSignedPoset`.
* `isHasseArcPosM_iff`, `isHasseArcNegM_iff`, `isHasseArcDiffM_iff`: Exact equivalence with
  `vertexHasse` in `O(n)` ticks.
-/

public section

namespace Papers.arxiv_2405_01039

open Cslib.Algorithms.Lean Finset Set

section OracleHasse

variable {n : ℕ}

/-! ### `O(1)` lookup in `G(x)` -/

/-- `O(1)` membership test in `G(x)` for positive arcs `e_i + e_j` (including selfloops `i = j`). -/
def hasArcPosBool (d : VertexOracleData n) (i j : Fin n) : Bool :=
  if i = j then !(d.satPosB i)
  else
    (d.satPosB i && decide (j ∈ (d.depPosTbl i).neg)) ||
    (d.satPosB j && decide (i ∈ (d.depPosTbl j).neg)) ||
    (!(d.satPosB i) && !(d.satPosB j))

/-- `O(1)` membership test in `G(x)` for negative arcs `-e_i - e_j`
(including selfloops `i = j`). -/
def hasArcNegBool (d : VertexOracleData n) (i j : Fin n) : Bool :=
  if i = j then !(d.satNegB i)
  else
    (d.satNegB i && decide (j ∈ (d.depNegTbl i).pos)) ||
    (d.satNegB j && decide (i ∈ (d.depNegTbl j).pos)) ||
    (!(d.satNegB i) && !(d.satNegB j))

/-- `O(1)` membership test in `G(x)` for difference arcs `e_i - e_j` (`i ≠ j`). -/
def hasArcDiffBool (d : VertexOracleData n) (i j : Fin n) : Bool :=
  decide (i ≠ j) &&
    ((d.satPosB i && decide (j ∈ (d.depPosTbl i).pos)) ||
     (d.satNegB j && decide (i ∈ (d.depNegTbl j).neg)) ||
     (!(d.satPosB i) && !(d.satNegB j)))

theorem hasArcPosBool_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) (i j : Fin n) :
    hasArcPosBool d i j = true ↔ arcPos i j ∈ (vertexSignedPoset f x).arcs := by
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  have hraw : ∀ v ∈ (vertexGraphRaw f x).arcs, v ∈ (vertexSignedPoset f x).arcs := fun v hv => by
    rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
    exact (vertexGraphRaw f x).subset_transitiveClosure hv
  unfold hasArcPosBool
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hd.satPos_iff]
    constructor
    · intro hns
      exact hraw _ (mem_vertexGraphRaw_iff.2 (Or.inl ⟨i, hns, rfl⟩))
    · intro hmem hsat
      have ⟨hD, hiD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hsat
      have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
      rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hiD] at hdot
      omega
  · simp only [hij, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hd.satPos_iff]
    constructor
    · rintro ((⟨hi, hj⟩ | ⟨hj, hi⟩) | ⟨hni, hnj⟩)
      · rw [hd.depPos_eq hi] at hj
        exact hraw _ (mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inl ⟨hi, hj⟩, rfl⟩)))))
      · rw [hd.depPos_eq hj] at hi
        rw [arcPos_comm]
        exact hraw _ (mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, Ne.symm hij, Or.inl ⟨hj, hi⟩, rfl⟩)))))
      · have h1 : arcPos i i ∈ (vertexSignedPoset f x).arcs :=
          hraw _ (mem_vertexGraphRaw_iff.2 (Or.inl ⟨i, hni, rfl⟩))
        have h2 : arcPos j j ∈ (vertexSignedPoset f x).arcs :=
          hraw _ (mem_vertexGraphRaw_iff.2 (Or.inl ⟨j, hnj, rfl⟩))
        obtain ⟨u, hu, h2u⟩ := (BidirectedGraph.isTransitive_iff.1 hT).2 _ h1 _ h2
          (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inl rfl⟩)
        have hueq : u = arcPos i j := by
          funext k
          have hk := congrFun h2u k
          simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply] at hk ⊢
          omega
        exact hueq ▸ hu
    · intro hmem
      by_cases hi : i ∈ satPos f x
      · left; left; refine ⟨hi, ?_⟩
        rw [hd.depPos_eq hi]
        have ⟨hD, hiD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hi
        have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
        rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hiD] at hdot
        rcases SignedSubset.charVec_range (depPos f x i) j with h | h | h
        · omega
        · exact SignedSubset.charVec_eq_neg_one_iff.1 h
        · omega
      · by_cases hj : j ∈ satPos f x
        · left; right; refine ⟨hj, ?_⟩
          rw [hd.depPos_eq hj]
          have ⟨hD, hjD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hj
          have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
          rw [dotInt_arcPos, SignedSubset.charVec_of_mem_pos hjD] at hdot
          rcases SignedSubset.charVec_range (depPos f x j) i with h | h | h
          · omega
          · exact SignedSubset.charVec_eq_neg_one_iff.1 h
          · omega
        · exact Or.inr ⟨hi, hj⟩

theorem hasArcNegBool_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) (i j : Fin n) :
    hasArcNegBool d i j = true ↔ arcNeg i j ∈ (vertexSignedPoset f x).arcs := by
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  have hraw : ∀ v ∈ (vertexGraphRaw f x).arcs, v ∈ (vertexSignedPoset f x).arcs := fun v hv => by
    rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
    exact (vertexGraphRaw f x).subset_transitiveClosure hv
  unfold hasArcNegBool
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hd.satNeg_iff]
    constructor
    · intro hns
      exact hraw _ (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨i, hns, rfl⟩)))
    · intro hmem hsat
      have ⟨hD, hiD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hsat
      have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
      rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hiD] at hdot
      omega
  · simp only [hij, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hd.satNeg_iff]
    constructor
    · rintro ((⟨hi, hj⟩ | ⟨hj, hi⟩) | ⟨hni, hnj⟩)
      · rw [hd.depNeg_eq hi] at hj
        exact hraw _ (mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, Or.inl ⟨hi, hj⟩, rfl⟩)))))
      · rw [hd.depNeg_eq hj] at hi
        rw [arcNeg_comm]
        exact hraw _ (mem_vertexGraphRaw_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, i, Ne.symm hij, Or.inl ⟨hj, hi⟩, rfl⟩)))))
      · have h1 : arcNeg i i ∈ (vertexSignedPoset f x).arcs :=
          hraw _ (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨i, hni, rfl⟩)))
        have h2 : arcNeg j j ∈ (vertexSignedPoset f x).arcs :=
          hraw _ (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨j, hnj, rfl⟩)))
        obtain ⟨u, hu, h2u⟩ := (BidirectedGraph.isTransitive_iff.1 hT).2 _ h1 _ h2
          (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inr rfl, Or.inr rfl⟩)
        have hueq : u = arcNeg i j := by
          funext k
          have hk := congrFun h2u k
          simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcNeg_apply] at hk ⊢
          omega
        exact hueq ▸ hu
    · intro hmem
      by_cases hi : i ∈ satNeg f x
      · left; left; refine ⟨hi, ?_⟩
        rw [hd.depNeg_eq hi]
        have ⟨hD, hiD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hi
        have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
        rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hiD] at hdot
        rcases SignedSubset.charVec_range (depNeg f x i) j with h | h | h
        · exact SignedSubset.charVec_eq_one_iff.1 h
        · omega
        · omega
      · by_cases hj : j ∈ satNeg f x
        · left; right; refine ⟨hj, ?_⟩
          rw [hd.depNeg_eq hj]
          have ⟨hD, hjD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hj
          have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
          rw [dotInt_arcNeg, SignedSubset.charVec_of_mem_neg hjD] at hdot
          rcases SignedSubset.charVec_range (depNeg f x j) i with h | h | h
          · exact SignedSubset.charVec_eq_one_iff.1 h
          · omega
          · omega
        · exact Or.inr ⟨hi, hj⟩

theorem hasArcDiffBool_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) (i j : Fin n) :
    hasArcDiffBool d i j = true ↔ i ≠ j ∧ arcDiff i j ∈ (vertexSignedPoset f x).arcs := by
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  have hraw : ∀ v ∈ (vertexGraphRaw f x).arcs, v ∈ (vertexSignedPoset f x).arcs := fun v hv => by
    rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hx.1]
    exact (vertexGraphRaw f x).subset_transitiveClosure hv
  unfold hasArcDiffBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, hd.satPos_iff, hd.satNeg_iff]
  refine and_congr_right fun hij => ⟨?_, ?_⟩
  · rintro ((⟨hi, hj⟩ | ⟨hj, hi⟩) | ⟨hni, hnj⟩)
    · rw [hd.depPos_eq hi] at hj
      exact hraw _ (mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inl ⟨hi, hj⟩, rfl⟩))))
    · rw [hd.depNeg_eq hj] at hi
      exact hraw _ (mem_vertexGraphRaw_iff.2
        (Or.inr (Or.inr (Or.inl ⟨i, j, hij, Or.inr ⟨hj, hi⟩, rfl⟩))))
    · have h1 : arcPos i i ∈ (vertexSignedPoset f x).arcs :=
        hraw _ (mem_vertexGraphRaw_iff.2 (Or.inl ⟨i, hni, rfl⟩))
      have h2 : arcNeg j j ∈ (vertexSignedPoset f x).arcs :=
        hraw _ (mem_vertexGraphRaw_iff.2 (Or.inr (Or.inl ⟨j, hnj, rfl⟩)))
      obtain ⟨u, hu, h2u⟩ := (BidirectedGraph.isTransitive_iff.1 hT).2 _ h1 _ h2
        (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inr rfl⟩)
      have hueq : u = arcDiff i j := by
        funext k
        have hk := congrFun h2u k
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, arcNeg_apply,
          arcDiff_apply] at hk ⊢
        omega
      exact hueq ▸ hu
  · intro hmem
    by_cases hi : i ∈ satPos f x
    · left; left; refine ⟨hi, ?_⟩
      rw [hd.depPos_eq hi]
      have ⟨hD, hiD, _⟩ := depPos_mem_tightFamily hf.isBisubmodular hx.1 hi
      have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
      rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_pos hiD] at hdot
      rcases SignedSubset.charVec_range (depPos f x i) j with h | h | h
      · exact SignedSubset.charVec_eq_one_iff.1 h
      · omega
      · omega
    · by_cases hj : j ∈ satNeg f x
      · left; right; refine ⟨hj, ?_⟩
        rw [hd.depNeg_eq hj]
        have ⟨hD, hjD, _⟩ := depNeg_mem_tightFamily hf.isBisubmodular hx.1 hj
        have hdot := (mem_vertexSignedPoset_iff.1 hmem).2 _ hD
        rw [dotInt_arcDiff, SignedSubset.charVec_of_mem_neg hjD] at hdot
        rcases SignedSubset.charVec_range (depNeg f x j) i with h | h | h
        · omega
        · exact SignedSubset.charVec_eq_neg_one_iff.1 h
        · omega
      · exact Or.inr ⟨hi, hj⟩

/-! ### `O(n)` one-step Hasse irreducibility checks (zero oracle calls) -/

/-- `O(n)` test whether `arcPos i j ∈ ℋ(x)` (including selfloops `i = j`). -/
def isHasseArcPosM (d : VertexOracleData n) (i j : Fin n) : TimeM ℕ Bool := do
  TimeM.tick (2 * n + 2)
  if !(hasArcPosBool d i j) then pure false
  else if i = j then
    pure (!((List.finRange n).any fun k => hasArcPosBool d i k && hasArcDiffBool d i k))
  else
    let rule3 := hasArcPosBool d i i && hasArcPosBool d j j
    let rule2 := (List.finRange n).any fun k =>
      (hasArcPosBool d i k && hasArcDiffBool d j k) ||
      (hasArcPosBool d j k && hasArcDiffBool d i k)
    pure (!(rule3 || rule2))

/-- `O(n)` test whether `arcNeg i j ∈ ℋ(x)` (including selfloops `i = j`). -/
def isHasseArcNegM (d : VertexOracleData n) (i j : Fin n) : TimeM ℕ Bool := do
  TimeM.tick (2 * n + 2)
  if !(hasArcNegBool d i j) then pure false
  else if i = j then
    pure (!((List.finRange n).any fun k => hasArcNegBool d i k && hasArcDiffBool d k i))
  else
    let rule3 := hasArcNegBool d i i && hasArcNegBool d j j
    let rule2 := (List.finRange n).any fun k =>
      (hasArcNegBool d i k && hasArcDiffBool d k j) ||
      (hasArcNegBool d j k && hasArcDiffBool d k i)
    pure (!(rule3 || rule2))

/-- `O(n)` test whether `arcDiff i j ∈ ℋ(x)` (`i ≠ j`). -/
def isHasseArcDiffM (d : VertexOracleData n) (i j : Fin n) : TimeM ℕ Bool := do
  TimeM.tick (2 * n + 2)
  if !(hasArcDiffBool d i j) then pure false
  else
    let rule3 := hasArcPosBool d i i && hasArcNegBool d j j
    let rule2 := (List.finRange n).any fun k =>
      (hasArcPosBool d i k && hasArcNegBool d j k) ||
      (hasArcDiffBool d i k && hasArcDiffBool d k j)
    pure (!(rule3 || rule2))

theorem isHasseArcPosM_time (d : VertexOracleData n) (i j : Fin n) :
    (isHasseArcPosM d i j).time = 2 * n + 2 := by
  simp only [isHasseArcPosM, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp [TimeM.time_pure]

theorem isHasseArcNegM_time (d : VertexOracleData n) (i j : Fin n) :
    (isHasseArcNegM d i j).time = 2 * n + 2 := by
  simp only [isHasseArcNegM, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp [TimeM.time_pure]

theorem isHasseArcDiffM_time (d : VertexOracleData n) (i j : Fin n) :
    (isHasseArcDiffM d i j).time = 2 * n + 2 := by
  simp only [isHasseArcDiffM, TimeM.time_bind, TimeM.time_tick]
  split_ifs <;> simp [TimeM.time_pure]

/-! ### Algebraic decomposition lemmas via coordinate sum -/

private def sumInt (w : Fin n → ℤ) : ℤ := ∑ r : Fin n, w r

private lemma sumInt_add (u v : Fin n → ℤ) : sumInt (u + v) = sumInt u + sumInt v := by
  simp [sumInt, Finset.sum_add_distrib]

private lemma sumInt_two_smul (w : Fin n → ℤ) : sumInt (2 • w) = 2 * sumInt w := by
  simp only [sumInt, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]

private lemma sumInt_arcPos (a b : Fin n) : sumInt (arcPos a b) = 2 := by
  simp [sumInt, arcPos_apply, Finset.sum_add_distrib]

private lemma sumInt_arcNeg (a b : Fin n) : sumInt (arcNeg a b) = -2 := by
  simp only [sumInt, arcNeg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

private lemma sumInt_arcDiff (a b : Fin n) : sumInt (arcDiff a b) = 0 := by
  simp [sumInt, arcDiff_apply, Finset.sum_sub_distrib]

private lemma arcPos_eq_iff {a b i j : Fin n} :
    arcPos a b = arcPos i j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    have hi := congrFun h i
    simp only [arcPos_apply] at ha hb hi
    by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · exact Or.inl ⟨rfl, hbj⟩
      · exfalso; split_ifs at hb hi <;> omega
    · have haj : a = j := by by_contra h'; split_ifs at ha <;> omega
      subst haj
      have hbi : b = i := by by_contra h'; split_ifs at hi <;> omega
      exact Or.inr ⟨rfl, hbi⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact arcPos_comm _ _

private lemma arcNeg_eq_iff {a b i j : Fin n} :
    arcNeg a b = arcNeg i j ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    have hi := congrFun h i
    simp only [arcNeg_apply] at ha hb hi
    by_cases hai : a = i
    · subst hai
      by_cases hbj : b = j
      · exact Or.inl ⟨rfl, hbj⟩
      · exfalso; split_ifs at hb hi <;> omega
    · have haj : a = j := by by_contra h'; split_ifs at ha <;> omega
      subst haj
      have hbi : b = i := by by_contra h'; split_ifs at hi <;> omega
      exact Or.inr ⟨rfl, hbi⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact arcNeg_comm _ _

private lemma arcDiff_eq_iff {a b i j : Fin n} (hab : a ≠ b) (hij : i ≠ j) :
    arcDiff a b = arcDiff i j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [arcDiff_apply, hab, hab.symm, ↓reduceIte] at ha hb
    have hai : a = i := by by_contra h'; split_ifs at ha <;> omega
    have hbj : b = j := by by_contra h'; split_ifs at hb <;> omega
    exact ⟨hai, hbj⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma arcPos_add_arcDiff_eq {a c d : Fin n} :
    arcPos a d + arcDiff c d = arcPos a c := by
  funext r; simp only [Pi.add_apply, arcPos_apply, arcDiff_apply]; ring

private lemma arcNeg_add_arcDiff_eq {a c d : Fin n} :
    arcNeg a c + arcDiff c d = arcNeg a d := by
  funext r; simp only [Pi.add_apply, arcNeg_apply, arcDiff_apply]; ring

private lemma arcDiff_add_arcDiff_eq {a b d : Fin n} :
    arcDiff a b + arcDiff b d = arcDiff a d := by
  funext r; simp only [Pi.add_apply, arcDiff_apply]; ring

private lemma arcPos_add_arcNeg_eq {a c k : Fin n} :
    arcPos a k + arcNeg c k = arcDiff a c := by
  funext r; simp only [Pi.add_apply, arcPos_apply, arcNeg_apply, arcDiff_apply]; ring

private lemma add_eq_arcPos_cases {u v : Fin n → ℤ} {i j : Fin n}
    (hu : IsBidirectedBoundary u) (hv : IsBidirectedBoundary v)
    (hopp : OppositelyIncident u v) (heq : u + v = arcPos i j) :
    ∃ k : Fin n,
      (u = arcPos i k ∧ v = arcDiff j k ∧ j ≠ k) ∨
      (u = arcPos j k ∧ v = arcDiff i k ∧ i ≠ k) ∨
      (v = arcPos i k ∧ u = arcDiff j k ∧ j ≠ k) ∨
      (v = arcPos j k ∧ u = arcDiff i k ∧ i ≠ k) := by
  have hsum := congrArg sumInt heq
  rw [sumInt_add, sumInt_arcPos] at hsum
  have hhalf : ∀ a b c d : Fin n, c ≠ d →
      OppositelyIncident (arcPos a b) (arcDiff c d) →
      arcPos a b + arcDiff c d = arcPos i j →
      ∃ k : Fin n,
        (arcPos a b = arcPos i k ∧ arcDiff c d = arcDiff j k ∧ j ≠ k) ∨
        (arcPos a b = arcPos j k ∧ arcDiff c d = arcDiff i k ∧ i ≠ k) := by
    intro a b c d hcd hop hadd
    obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hop
    have hmd : m = d := by
      by_contra h
      simp only [arcPos_apply, arcDiff_apply, h, ↓reduceIte] at hm
      split_ifs at hm <;> nlinarith
    subst hmd
    have hm_ab : m = a ∨ m = b := by
      by_contra h; push Not at h
      simp only [arcPos_apply, arcDiff_apply, h.1, h.2, ↓reduceIte] at hm
      omega
    rcases hm_ab with hma | hmb
    · subst hma
      rw [arcPos_comm m b, arcPos_add_arcDiff_eq] at hadd
      rcases arcPos_eq_iff.1 hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨m, Or.inl ⟨arcPos_comm m _, rfl, hcd⟩⟩
      · exact ⟨m, Or.inr ⟨arcPos_comm m _, rfl, hcd⟩⟩
    · subst hmb
      rw [arcPos_add_arcDiff_eq] at hadd
      rcases arcPos_eq_iff.1 hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨m, Or.inl ⟨rfl, rfl, hcd⟩⟩
      · exact ⟨m, Or.inr ⟨rfl, rfl, hcd⟩⟩
  rcases isBidirectedBoundary_iff.1 hu with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases isBidirectedBoundary_iff.1 hv with ⟨c, d, hcd, rfl⟩ | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
  all_goals first
    | (simp only [sumInt_arcPos, sumInt_arcNeg, sumInt_arcDiff] at hsum; omega)
    | (obtain ⟨k, h1 | h2⟩ := hhalf a b c d hcd hopp heq
       · exact ⟨k, Or.inl h1⟩
       · exact ⟨k, Or.inr (Or.inl h2)⟩)
    | (obtain ⟨k, h1 | h2⟩ := hhalf c d a b hab (by
          obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hopp
          exact oppositelyIncident_iff.2 ⟨m, by linarith⟩)
          (add_comm (arcDiff a b) (arcPos c d) ▸ heq)
       · exact ⟨k, Or.inr (Or.inr (Or.inl h1))⟩
       · exact ⟨k, Or.inr (Or.inr (Or.inr h2))⟩)

private lemma add_eq_arcNeg_cases {u v : Fin n → ℤ} {i j : Fin n}
    (hu : IsBidirectedBoundary u) (hv : IsBidirectedBoundary v)
    (hopp : OppositelyIncident u v) (heq : u + v = arcNeg i j) :
    ∃ k : Fin n,
      (u = arcNeg i k ∧ v = arcDiff k j ∧ k ≠ j) ∨
      (u = arcNeg j k ∧ v = arcDiff k i ∧ k ≠ i) ∨
      (v = arcNeg i k ∧ u = arcDiff k j ∧ k ≠ j) ∨
      (v = arcNeg j k ∧ u = arcDiff k i ∧ k ≠ i) := by
  have hsum := congrArg sumInt heq
  rw [sumInt_add, sumInt_arcNeg] at hsum
  have hhalf : ∀ a b c d : Fin n, c ≠ d →
      OppositelyIncident (arcNeg a b) (arcDiff c d) →
      arcNeg a b + arcDiff c d = arcNeg i j →
      ∃ k : Fin n,
        (arcNeg a b = arcNeg i k ∧ arcDiff c d = arcDiff k j ∧ k ≠ j) ∨
        (arcNeg a b = arcNeg j k ∧ arcDiff c d = arcDiff k i ∧ k ≠ i) := by
    intro a b c d hcd hop hadd
    obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hop
    have hmc : m = c := by
      by_contra h
      simp only [arcNeg_apply, arcDiff_apply, h, ↓reduceIte] at hm
      split_ifs at hm <;> nlinarith
    subst hmc
    have hm_ab : m = a ∨ m = b := by
      by_contra h; push Not at h
      simp only [arcNeg_apply, arcDiff_apply, h.1, h.2, ↓reduceIte] at hm
      omega
    rcases hm_ab with hma | hmb
    · subst hma
      rw [arcNeg_comm m b, arcNeg_add_arcDiff_eq] at hadd
      rcases arcNeg_eq_iff.1 hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨m, Or.inl ⟨arcNeg_comm m _, rfl, hcd⟩⟩
      · exact ⟨m, Or.inr ⟨arcNeg_comm m _, rfl, hcd⟩⟩
    · subst hmb
      rw [arcNeg_add_arcDiff_eq] at hadd
      rcases arcNeg_eq_iff.1 hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨m, Or.inl ⟨rfl, rfl, hcd⟩⟩
      · exact ⟨m, Or.inr ⟨rfl, rfl, hcd⟩⟩
  rcases isBidirectedBoundary_iff.1 hu with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases isBidirectedBoundary_iff.1 hv with ⟨c, d, hcd, rfl⟩ | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
  all_goals first
    | (simp only [sumInt_arcPos, sumInt_arcNeg, sumInt_arcDiff] at hsum; omega)
    | (obtain ⟨k, h1 | h2⟩ := hhalf a b c d hcd hopp heq
       · exact ⟨k, Or.inl h1⟩
       · exact ⟨k, Or.inr (Or.inl h2)⟩)
    | (obtain ⟨k, h1 | h2⟩ := hhalf c d a b hab (by
          obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hopp
          exact oppositelyIncident_iff.2 ⟨m, by linarith⟩)
          (add_comm (arcDiff a b) (arcNeg c d) ▸ heq)
       · exact ⟨k, Or.inr (Or.inr (Or.inl h1))⟩
       · exact ⟨k, Or.inr (Or.inr (Or.inr h2))⟩)

private lemma add_eq_arcDiff_cases {u v : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hu : IsBidirectedBoundary u) (hv : IsBidirectedBoundary v)
    (hopp : OppositelyIncident u v) (heq : u + v = arcDiff i j) :
    ∃ k : Fin n,
      (u = arcPos i k ∧ v = arcNeg j k) ∨
      (v = arcPos i k ∧ u = arcNeg j k) ∨
      (i ≠ k ∧ k ≠ j ∧
        ((u = arcDiff i k ∧ v = arcDiff k j) ∨ (v = arcDiff i k ∧ u = arcDiff k j))) := by
  have hsum := congrArg sumInt heq
  rw [sumInt_add, sumInt_arcDiff] at hsum
  have hpos_neg : ∀ a b c d : Fin n,
      OppositelyIncident (arcPos a b) (arcNeg c d) →
      arcPos a b + arcNeg c d = arcDiff i j →
      ∃ k : Fin n, arcPos a b = arcPos i k ∧ arcNeg c d = arcNeg j k := by
    intro a b c d hop hadd
    obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hop
    have hm_ab : m = a ∨ m = b := by
      by_contra h; push Not at h
      simp only [arcPos_apply, h.1, h.2, ↓reduceIte] at hm; omega
    have hm_cd : m = c ∨ m = d := by
      by_contra h; push Not at h
      simp only [arcNeg_apply, h.1, h.2, ↓reduceIte] at hm; omega
    have hreduce : ∀ p q : Fin n, arcPos p m + arcNeg q m = arcDiff i j →
        p = i ∧ q = j := by
      intro p q hpm
      rw [arcPos_add_arcNeg_eq] at hpm
      have hpq : p ≠ q := by
        rintro rfl
        have hi := congrFun hpm i
        simp [arcDiff_apply, hij] at hi
      exact (arcDiff_eq_iff hpq hij).1 hpm
    rcases hm_ab with rfl | rfl <;> rcases hm_cd with rfl | rfl
    · rw [arcPos_comm m b, arcNeg_comm m d] at hadd
      obtain ⟨rfl, rfl⟩ := hreduce b d hadd
      exact ⟨m, arcPos_comm m b, arcNeg_comm m d⟩
    · rw [arcPos_comm m b] at hadd
      obtain ⟨rfl, rfl⟩ := hreduce b c hadd
      exact ⟨m, arcPos_comm m b, rfl⟩
    · rw [arcNeg_comm m d] at hadd
      obtain ⟨rfl, rfl⟩ := hreduce a d hadd
      exact ⟨m, rfl, arcNeg_comm m d⟩
    · obtain ⟨rfl, rfl⟩ := hreduce a c hadd
      exact ⟨m, rfl, rfl⟩
  rcases isBidirectedBoundary_iff.1 hu with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases isBidirectedBoundary_iff.1 hv with ⟨c, d, hcd, rfl⟩ | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
  all_goals first
    | (simp only [sumInt_arcPos, sumInt_arcNeg, sumInt_arcDiff] at hsum; omega)
    | (obtain ⟨k, h1, h2⟩ := hpos_neg a b c d hopp heq
       exact ⟨k, Or.inl ⟨h1, h2⟩⟩)
    | (obtain ⟨k, h1, h2⟩ := hpos_neg c d a b (by
          obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hopp
          exact oppositelyIncident_iff.2 ⟨m, by linarith⟩)
          (add_comm (arcNeg a b) (arcPos c d) ▸ heq)
       exact ⟨k, Or.inr (Or.inl ⟨h1, h2⟩)⟩)
    | (obtain ⟨m, hm⟩ := oppositelyIncident_iff.1 hopp
       have hm_cases : (m = a ∧ m = d) ∨ (m = b ∧ m = c) := by
         rw [arcDiff_apply, arcDiff_apply] at hm
         split_ifs at hm <;> first
           | exact Or.inl ⟨by assumption, by assumption⟩
           | exact Or.inr ⟨by assumption, by assumption⟩
           | norm_num at hm
       rcases hm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · rw [add_comm, arcDiff_add_arcDiff_eq] at heq
         have hcb : c ≠ b := by
           rintro rfl
           have hi := congrFun heq i; simp [arcDiff_apply, hij] at hi
         obtain ⟨rfl, rfl⟩ := (arcDiff_eq_iff hcb hij).1 heq
         exact ⟨m, Or.inr (Or.inr ⟨hcd, hab, Or.inr ⟨rfl, rfl⟩⟩)⟩
       · rw [arcDiff_add_arcDiff_eq] at heq
         have had : a ≠ d := by
           rintro rfl
           have hi := congrFun heq i; simp [arcDiff_apply, hij] at hi
         obtain ⟨rfl, rfl⟩ := (arcDiff_eq_iff had hij).1 heq
         exact ⟨m, Or.inr (Or.inr ⟨hab, hcd, Or.inl ⟨rfl, rfl⟩⟩)⟩)

private lemma two_smul_arcPos_self_ne_selfloops {u v : Fin n → ℤ} {i : Fin n}
    (hdiff : DiffVertexSelfloops u v) : 2 • arcPos i i ≠ u + v := by
  intro heq
  rcases diffVertexSelfloops_iff.1 hdiff with ⟨a, b, hab, hu, hv⟩
  have hsum := congrArg sumInt heq
  rw [sumInt_two_smul, sumInt_add, sumInt_arcPos] at hsum
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · have ha := congrFun heq a
    have hb := congrFun heq b
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, hab, hab.symm,
      ↓reduceIte] at ha hb
    have hai : a = i := by by_contra h; simp [h] at ha
    have hbi : b = i := by by_contra h; simp [h] at hb
    exact hab (hai.trans hbi.symm)
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · simp [sumInt_arcNeg] at hsum

private lemma two_smul_arcNeg_self_ne_selfloops {u v : Fin n → ℤ} {i : Fin n}
    (hdiff : DiffVertexSelfloops u v) : 2 • arcNeg i i ≠ u + v := by
  intro heq
  rcases diffVertexSelfloops_iff.1 hdiff with ⟨a, b, hab, hu, hv⟩
  have hsum := congrArg sumInt heq
  rw [sumInt_two_smul, sumInt_add, sumInt_arcNeg] at hsum
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [sumInt_arcPos] at hsum
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · have ha := congrFun heq a
    have hb := congrFun heq b
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcNeg_apply, hab, hab.symm,
      ↓reduceIte] at ha hb
    have hai : a = i := by by_contra h; simp [h] at ha
    have hbi : b = i := by by_contra h; simp [h] at hb
    exact hab (hai.trans hbi.symm)

private lemma two_smul_arcPos_eq_selfloops {u v : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hdiff : DiffVertexSelfloops u v) (heq : 2 • arcPos i j = u + v) :
    (u = arcPos i i ∧ v = arcPos j j) ∨ (u = arcPos j j ∧ v = arcPos i i) := by
  rcases diffVertexSelfloops_iff.1 hdiff with ⟨a, b, hab, hu, hv⟩
  have hsum := congrArg sumInt heq
  rw [sumInt_two_smul, sumInt_add, sumInt_arcPos] at hsum
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · have ha := congrFun heq a
    have hb := congrFun heq b
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, hab, hab.symm,
      ↓reduceIte] at ha hb
    have ha_ij : a = i ∨ a = j := by by_contra h; push Not at h; simp [h.1, h.2] at ha
    have hb_ij : b = i ∨ b = j := by by_contra h; push Not at h; simp [h.1, h.2] at hb
    rcases ha_ij with rfl | rfl <;> rcases hb_ij with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · simp [sumInt_arcNeg] at hsum

private lemma two_smul_arcNeg_eq_selfloops {u v : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hdiff : DiffVertexSelfloops u v) (heq : 2 • arcNeg i j = u + v) :
    (u = arcNeg i i ∧ v = arcNeg j j) ∨ (u = arcNeg j j ∧ v = arcNeg i i) := by
  rcases diffVertexSelfloops_iff.1 hdiff with ⟨a, b, hab, hu, hv⟩
  have hsum := congrArg sumInt heq
  rw [sumInt_two_smul, sumInt_add, sumInt_arcNeg] at hsum
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [sumInt_arcPos] at hsum
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · simp [sumInt_arcPos, sumInt_arcNeg] at hsum
  · have ha := congrFun heq a
    have hb := congrFun heq b
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcNeg_apply, hab, hab.symm,
      ↓reduceIte] at ha hb
    have ha_ij : a = i ∨ a = j := by by_contra h; push Not at h; simp [h.1, h.2] at ha
    have hb_ij : b = i ∨ b = j := by by_contra h; push Not at h; simp [h.1, h.2] at hb
    rcases ha_ij with rfl | rfl <;> rcases hb_ij with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

private lemma two_smul_arcDiff_eq_selfloops {u v : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hdiff : DiffVertexSelfloops u v) (heq : 2 • arcDiff i j = u + v) :
    (u = arcPos i i ∧ v = arcNeg j j) ∨ (u = arcNeg j j ∧ v = arcPos i i) := by
  rcases diffVertexSelfloops_iff.1 hdiff with ⟨a, b, hab, hu, hv⟩
  have hsum := congrArg sumInt heq
  rw [sumInt_two_smul, sumInt_add, sumInt_arcDiff] at hsum
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [sumInt_arcPos] at hsum
  · have ha := congrFun heq a
    have hb := congrFun heq b
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, arcNeg_apply,
      arcDiff_apply, hab, hab.symm, ↓reduceIte] at ha hb
    have hai : a = i := by by_contra h; split_ifs at ha <;> omega
    have hbj : b = j := by by_contra h; split_ifs at hb <;> omega
    subst hai; subst hbj; exact Or.inl ⟨rfl, rfl⟩
  · have ha := congrFun heq a
    have hb := congrFun heq b
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, arcNeg_apply,
      arcDiff_apply, hab, hab.symm, ↓reduceIte] at ha hb
    have haj : a = j := by by_contra h; split_ifs at ha <;> omega
    have hbi : b = i := by by_contra h; split_ifs at hb <;> omega
    subst haj; subst hbi; exact Or.inr ⟨rfl, rfl⟩
  · simp [sumInt_arcNeg] at hsum

/-! ### Exact equivalence with `vertexHasse` -/

theorem isHasseArcPosM_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) (i j : Fin n) :
    (isHasseArcPosM d i j).ret = true ↔ arcPos i j ∈ (vertexHasse f x).arcs := by
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT]
  simp only [isHasseArcPosM, TimeM.ret_bind]
  by_cases hmem : hasArcPosBool d i j = true
  · have hG : arcPos i j ∈ (vertexSignedPoset f x).arcs := (hasArcPosBool_iff hf hx hd i j).1 hmem
    simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, TimeM.ret_pure, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.any_eq_true, List.mem_finRange, true_and, not_exists, Bool.and_eq_true,
        hasArcPosBool_iff hf hx hd, hasArcDiffBool_iff hf hx hd]
      constructor
      · intro hno
        refine ⟨hG, ?_, fun u _ v _ hdiff heq => two_smul_arcPos_self_ne_selfloops hdiff heq⟩
        intro u hu v hv _ hopp heq
        obtain ⟨k, hcase⟩ := add_eq_arcPos_cases ((vertexSignedPoset f x).valid u hu)
          ((vertexSignedPoset f x).valid v hv) hopp heq.symm
        rcases hcase with ⟨hu', hv', hik⟩ | ⟨hu', hv', hik⟩ | ⟨hv', hu', hik⟩ | ⟨hv', hu', hik⟩
        · exact hno k ⟨hu' ▸ hu, hik, hv' ▸ hv⟩
        · exact hno k ⟨hu' ▸ hu, hik, hv' ▸ hv⟩
        · exact hno k ⟨hv' ▸ hv, hik, hu' ▸ hu⟩
        · exact hno k ⟨hv' ▸ hv, hik, hu' ▸ hu⟩
      · rintro ⟨_, hadd, _⟩ k ⟨hp, hik, hd'⟩
        apply hadd (arcPos i k) hp (arcDiff i k) hd'
        · exact fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hik hsl
        · exact oppositelyIncident_iff.2 ⟨k, by
            simp only [arcPos_apply, arcDiff_apply, Ne.symm hik, ↓reduceIte]; norm_num⟩
        · exact arcPos_add_arcDiff_eq.symm
    · simp only [hij, ↓reduceIte, TimeM.ret_pure, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        not_or, not_exists, hasArcPosBool_iff hf hx hd, hasArcDiffBool_iff hf hx hd]
      constructor
      · rintro ⟨hr3, hr2⟩
        refine ⟨hG, ?_, ?_⟩
        · intro u hu v hv _ hopp heq
          obtain ⟨k, hcase⟩ := add_eq_arcPos_cases ((vertexSignedPoset f x).valid u hu)
            ((vertexSignedPoset f x).valid v hv) hopp heq.symm
          have ⟨h1, h2⟩ := hr2 k
          rcases hcase with ⟨hu', hv', hjk⟩ | ⟨hu', hv', hik⟩ | ⟨hv', hu', hjk⟩ | ⟨hv', hu', hik⟩
          · exact h1 ⟨hu' ▸ hu, hjk, hv' ▸ hv⟩
          · exact h2 ⟨hu' ▸ hu, hik, hv' ▸ hv⟩
          · exact h1 ⟨hv' ▸ hv, hjk, hu' ▸ hu⟩
          · exact h2 ⟨hv' ▸ hv, hik, hu' ▸ hu⟩
        · intro u hu v hv hdiff heq
          rcases two_smul_arcPos_eq_selfloops hij hdiff heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · exact hr3 ⟨hu' ▸ hu, hv' ▸ hv⟩
          · exact hr3 ⟨hv' ▸ hv, hu' ▸ hu⟩
      · rintro ⟨_, hadd, hhalf⟩
        refine ⟨fun ⟨hi, hj⟩ => ?_, fun k => ⟨fun ⟨hp, hjk, hd'⟩ => ?_, fun ⟨hp, hik, hd'⟩ => ?_⟩⟩
        · apply hhalf (arcPos i i) hi (arcPos j j) hj
            (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inl rfl⟩)
          funext r; simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply]; ring
        · apply hadd (arcPos i k) hp (arcDiff j k) hd'
            (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hjk hsl)
          · exact oppositelyIncident_iff.2 ⟨k, by
              simp only [arcPos_apply, arcDiff_apply, Ne.symm hjk, ↓reduceIte]
              split_ifs <;> norm_num⟩
          · exact arcPos_add_arcDiff_eq.symm
        · apply hadd (arcPos j k) hp (arcDiff i k) hd'
            (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hik hsl)
          · exact oppositelyIncident_iff.2 ⟨k, by
              simp only [arcPos_apply, arcDiff_apply, Ne.symm hik, ↓reduceIte]
              split_ifs <;> norm_num⟩
          · rw [arcPos_add_arcDiff_eq, arcPos_comm]
  · have hnotG : arcPos i j ∉ (vertexSignedPoset f x).arcs :=
      fun h => hmem ((hasArcPosBool_iff hf hx hd i j).2 h)
    have hbf : hasArcPosBool d i j = false := Bool.eq_false_iff.2 hmem
    simp [hbf, TimeM.ret_pure, hnotG]

theorem isHasseArcNegM_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) (i j : Fin n) :
    (isHasseArcNegM d i j).ret = true ↔ arcNeg i j ∈ (vertexHasse f x).arcs := by
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT]
  simp only [isHasseArcNegM, TimeM.ret_bind]
  by_cases hmem : hasArcNegBool d i j = true
  · have hG : arcNeg i j ∈ (vertexSignedPoset f x).arcs := (hasArcNegBool_iff hf hx hd i j).1 hmem
    simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, TimeM.ret_pure, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.any_eq_true, List.mem_finRange, true_and, not_exists, Bool.and_eq_true,
        hasArcNegBool_iff hf hx hd, hasArcDiffBool_iff hf hx hd]
      constructor
      · intro hno
        refine ⟨hG, ?_, fun u _ v _ hdiff heq => two_smul_arcNeg_self_ne_selfloops hdiff heq⟩
        intro u hu v hv _ hopp heq
        obtain ⟨k, hcase⟩ := add_eq_arcNeg_cases ((vertexSignedPoset f x).valid u hu)
          ((vertexSignedPoset f x).valid v hv) hopp heq.symm
        rcases hcase with ⟨hu', hv', hki⟩ | ⟨hu', hv', hki⟩ | ⟨hv', hu', hki⟩ | ⟨hv', hu', hki⟩
        · exact hno k ⟨hu' ▸ hu, hki, hv' ▸ hv⟩
        · exact hno k ⟨hu' ▸ hu, hki, hv' ▸ hv⟩
        · exact hno k ⟨hv' ▸ hv, hki, hu' ▸ hu⟩
        · exact hno k ⟨hv' ▸ hv, hki, hu' ▸ hu⟩
      · rintro ⟨_, hadd, _⟩ k ⟨hn, hki, hd'⟩
        apply hadd (arcNeg i k) hn (arcDiff k i) hd'
        · exact fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hki hsl
        · exact oppositelyIncident_iff.2 ⟨k, by
            simp only [arcNeg_apply, arcDiff_apply, hki, ↓reduceIte]; norm_num⟩
        · exact arcNeg_add_arcDiff_eq.symm
    · simp only [hij, ↓reduceIte, TimeM.ret_pure, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        not_or, not_exists, hasArcNegBool_iff hf hx hd, hasArcDiffBool_iff hf hx hd]
      constructor
      · rintro ⟨hr3, hr2⟩
        refine ⟨hG, ?_, ?_⟩
        · intro u hu v hv _ hopp heq
          obtain ⟨k, hcase⟩ := add_eq_arcNeg_cases ((vertexSignedPoset f x).valid u hu)
            ((vertexSignedPoset f x).valid v hv) hopp heq.symm
          have ⟨h1, h2⟩ := hr2 k
          rcases hcase with ⟨hu', hv', hkj⟩ | ⟨hu', hv', hki⟩ | ⟨hv', hu', hkj⟩ | ⟨hv', hu', hki⟩
          · exact h1 ⟨hu' ▸ hu, hkj, hv' ▸ hv⟩
          · exact h2 ⟨hu' ▸ hu, hki, hv' ▸ hv⟩
          · exact h1 ⟨hv' ▸ hv, hkj, hu' ▸ hu⟩
          · exact h2 ⟨hv' ▸ hv, hki, hu' ▸ hu⟩
        · intro u hu v hv hdiff heq
          rcases two_smul_arcNeg_eq_selfloops hij hdiff heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · exact hr3 ⟨hu' ▸ hu, hv' ▸ hv⟩
          · exact hr3 ⟨hv' ▸ hv, hu' ▸ hu⟩
      · rintro ⟨_, hadd, hhalf⟩
        refine ⟨fun ⟨hi, hj⟩ => ?_, fun k => ⟨fun ⟨hn, hkj, hd'⟩ => ?_, fun ⟨hn, hki, hd'⟩ => ?_⟩⟩
        · apply hhalf (arcNeg i i) hi (arcNeg j j) hj
            (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inr rfl, Or.inr rfl⟩)
          funext r; simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcNeg_apply]; ring
        · apply hadd (arcNeg i k) hn (arcDiff k j) hd'
            (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hkj hsl)
          · exact oppositelyIncident_iff.2 ⟨k, by
              simp only [arcNeg_apply, arcDiff_apply, hkj, ↓reduceIte]
              split_ifs <;> norm_num⟩
          · exact arcNeg_add_arcDiff_eq.symm
        · apply hadd (arcNeg j k) hn (arcDiff k i) hd'
            (fun ⟨_, hsl⟩ => not_isSelfloop_arcDiff_of_ne hki hsl)
          · exact oppositelyIncident_iff.2 ⟨k, by
              simp only [arcNeg_apply, arcDiff_apply, hki, ↓reduceIte]
              split_ifs <;> norm_num⟩
          · rw [arcNeg_add_arcDiff_eq, arcNeg_comm]
  · have hnotG : arcNeg i j ∉ (vertexSignedPoset f x).arcs :=
      fun h => hmem ((hasArcNegBool_iff hf hx hd i j).2 h)
    have hbf : hasArcNegBool d i j = false := Bool.eq_false_iff.2 hmem
    simp [hbf, TimeM.ret_pure, hnotG]

theorem isHasseArcDiffM_iff {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {d : VertexOracleData n} (hd : d.IsValid f x) {i j : Fin n} (hij : i ≠ j) :
    (isHasseArcDiffM d i j).ret = true ↔ arcDiff i j ∈ (vertexHasse f x).arcs := by
  have hT := (isSignedPoset_vertexSignedPoset hx).isTransitive
  rw [vertexHasse_eq_hasseDiagram, mem_hasseDiagram_iff_not_decomp hT]
  simp only [isHasseArcDiffM, TimeM.ret_bind]
  by_cases hmem : hasArcDiffBool d i j = true
  · have hG : arcDiff i j ∈ (vertexSignedPoset f x).arcs :=
      ((hasArcDiffBool_iff hf hx hd i j).1 hmem).2
    simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.or_eq_true, Bool.and_eq_true,
      List.any_eq_true, List.mem_finRange, true_and, not_or, not_exists,
      hasArcPosBool_iff hf hx hd, hasArcNegBool_iff hf hx hd, hasArcDiffBool_iff hf hx hd]
    constructor
    · rintro ⟨hr3, hr2⟩
      refine ⟨hG, ?_, ?_⟩
      · intro u hu v hv _ hopp heq
        obtain ⟨k, hcase⟩ := add_eq_arcDiff_cases hij ((vertexSignedPoset f x).valid u hu)
          ((vertexSignedPoset f x).valid v hv) hopp heq.symm
        have ⟨h1, h2⟩ := hr2 k
        rcases hcase with ⟨hu', hv'⟩ | ⟨hv', hu'⟩ | ⟨hik, hkj, ⟨hu', hv'⟩ | ⟨hv', hu'⟩⟩
        · exact h1 ⟨hu' ▸ hu, hv' ▸ hv⟩
        · exact h1 ⟨hv' ▸ hv, hu' ▸ hu⟩
        · exact h2 ⟨⟨hik, hu' ▸ hu⟩, ⟨hkj, hv' ▸ hv⟩⟩
        · exact h2 ⟨⟨hik, hv' ▸ hv⟩, ⟨hkj, hu' ▸ hu⟩⟩
      · intro u hu v hv hdiff heq
        rcases two_smul_arcDiff_eq_selfloops hij hdiff heq with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
        · exact hr3 ⟨hu' ▸ hu, hv' ▸ hv⟩
        · exact hr3 ⟨hv' ▸ hv, hu' ▸ hu⟩
    · rintro ⟨_, hadd, hhalf⟩
      refine ⟨fun ⟨hi, hj⟩ => ?_, fun k => ⟨fun ⟨hp, hn⟩ => ?_, fun ⟨⟨hik, hd1⟩, ⟨hkj, hd2⟩⟩ => ?_⟩⟩
      · apply hhalf (arcPos i i) hi (arcNeg j j) hj
          (diffVertexSelfloops_iff.2 ⟨i, j, hij, Or.inl rfl, Or.inr rfl⟩)
        funext r
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, arcPos_apply, arcNeg_apply,
          arcDiff_apply]
        ring
      · apply hadd (arcPos i k) hp (arcNeg j k) hn
        · rintro ⟨hsl1, hsl2⟩
          rcases isSelfloop_iff.1 hsl1 with ⟨a, ha | ha⟩
          · have hia : i = a ∧ k = a := by
              rcases arcPos_eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
            rcases isSelfloop_iff.1 hsl2 with ⟨b, hb | hb⟩
            · have hs := congrArg sumInt hb; simp [sumInt_arcNeg, sumInt_arcPos] at hs
            · have hjb : j = b ∧ k = b := by
                rcases arcNeg_eq_iff.1 hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
              exact hij (hia.1.trans (hia.2.symm.trans (hjb.2.trans hjb.1.symm)))
          · have hs := congrArg sumInt ha; simp [sumInt_arcPos, sumInt_arcNeg] at hs
        · exact oppositelyIncident_iff.2 ⟨k, by
            simp only [arcPos_apply, arcNeg_apply, ↓reduceIte]
            split_ifs <;> norm_num⟩
        · exact arcPos_add_arcNeg_eq.symm
      · apply hadd (arcDiff i k) hd1 (arcDiff k j) hd2
          (fun ⟨hsl, _⟩ => not_isSelfloop_arcDiff_of_ne hik hsl)
        · exact oppositelyIncident_iff.2 ⟨k, by
            simp only [arcDiff_apply, Ne.symm hik, hkj, ↓reduceIte]; norm_num⟩
        · exact arcDiff_add_arcDiff_eq.symm
  · have hnotG : arcDiff i j ∉ (vertexSignedPoset f x).arcs :=
      fun h => hmem ((hasArcDiffBool_iff hf hx hd i j).2 ⟨hij, h⟩)
    have hbf : hasArcDiffBool d i j = false := Bool.eq_false_iff.2 hmem
    simp [hbf, TimeM.ret_pure, hnotG]

end OracleHasse

end Papers.arxiv_2405_01039
