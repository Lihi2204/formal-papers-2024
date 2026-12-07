module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v3),
   https://arxiv.org/abs/2404.17564v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17564.ReachabilityPoly

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time BFS Distance and Canonical Shortest-Path Prefix Subroutines

This module formalizes the polynomial-time shortest-path distance and prefix reconstruction
subroutines needed for Section 3.1 (linkage along a shortest path) of Mohammed Elaroussi,
Lhouari Nourine, and Simon Vilmin, *"Half-space separation in monophonic convexity"*
(`arXiv:2404.17564v3`), on canonical `SimpleGraph.FinGraph` carriers under standard Lean axioms:

1. **Polynomial-time BFS distance (`bfsDist`)**:
   - `computableInPolyTime_bfsDist` and `bfsDist_eq_dist` (`bfsDist I u.1 v.1 = I.2.dist u v`
     whenever `I.2.Reachable u v`).
2. **Canonical lexicographic shortest walk (`canonicalNext`, `canonicalShortestWalk`)**:
   - `canonicalNext_adj`, `canonicalNext_dist`, and `canonicalShortestWalk_length`.
3. **Shortest-path prefix/suffix bit-vector (`shortestPathPrefixList`)**:
   - `shortestPathPrefixList_getD_eq_true_iff`: exact equality with `(p.take t).support`.
   - `shortestPathSuffix_eq_sdiff`: `(p.drop (t + 1)).support = p.support \ (p.take t).support`
     for every shortest walk `p` and split index `t < p.length`.
   - `computableInPolyTime_shortestPathPrefixList`.

## Main declarations

- `Papers.arxiv_2404_17564.bfsDist`
- `Papers.arxiv_2404_17564.computableInPolyTime_bfsDist`
- `Papers.arxiv_2404_17564.bfsDist_eq_dist`
- `Papers.arxiv_2404_17564.canonicalNext`
- `Papers.arxiv_2404_17564.canonicalShortestWalk`
- `Papers.arxiv_2404_17564.canonicalShortestWalk_length`
- `Papers.arxiv_2404_17564.shortestPathPrefixList`
- `Papers.arxiv_2404_17564.shortestPathPrefixList_getD_eq_true_iff`
- `Papers.arxiv_2404_17564.shortestPathSuffix_eq_sdiff`
- `Papers.arxiv_2404_17564.computableInPolyTime_shortestPathPrefixList`

## Source correspondence

Corresponds to `content.tex` (§3.1 lines 166–170 and 233–236).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

section ShortestPathSubroutines

open Computability

section LocalPolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma computableInPolyTime_encodeFinGraph_id :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma pfinGraphAdjBit {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ SimpleGraph.finGraphAdjBit (fI x) (fu x) (fv x)) :=
  pgetD (hI.comp computableInPolyTime_encodeFinGraph_id)
    (padd (pmul hu (hI.comp computableInPolyTime_numVertices_finGraph)) hv)

private lemma preachList {fI : α → SimpleGraph.FinGraph} {fC : α → List Bool} {fu ft : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hC : ComputableInPolyTime ea (id : List Bool → List Bool) fC)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.reachList (fI x) (fC x) (fu x) (ft x)) :=
  (((hI.prodMk hC).prodMk hu).prodMk ht).comp SimpleGraph.computableInPolyTime_reachList

end LocalPolyHelpers

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Polynomial-time BFS distance between `u` and `v` in `I : SimpleGraph.FinGraph` (returning
`I.2.dist u v` whenever `u` and `v` are reachable in `I.2`). -/
noncomputable def bfsDist (I : SimpleGraph.FinGraph) (u v : ℕ) : ℕ :=
  if decide (u = v) then 0
  else 1 + ((List.range I.1).filter fun t ↦
    !((SimpleGraph.reachList I [] u t).getD v false)).length

/-- Definitional unfolding of `bfsDist`. -/
lemma bfsDist_def (I : SimpleGraph.FinGraph) (u v : ℕ) :
    bfsDist I u v =
      if decide (u = v) then 0
      else 1 + ((List.range I.1).filter fun t ↦
        !((SimpleGraph.reachList I [] u t).getD v false)).length := by
  rfl

private lemma pbfsDist {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ bfsDist (fI a) (fu a) (fv a)) :=
  ComputableInPolyTime.ite (peq hu hv) (pconst 0)
    (padd (pconst 1)
      ((hI.comp computableInPolyTime_numVertices_finGraph).count_lt
        (pgetD (preachList (pfst.comp hI) (pconst []) (pfst.comp hu) psnd)
          (pfst.comp hv)).not))

/-- `bfsDist` is computable in polynomial time. -/
theorem computableInPolyTime_bfsDist :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ bfsDist q.1.1 q.1.2 q.2) :=
  pbfsDist (pfst.comp pfst) (pfst.comp psnd) psnd

/-- Exact agreement between `bfsDist` and `SimpleGraph.dist` on reachable vertices. -/
theorem bfsDist_eq_dist (I : SimpleGraph.FinGraph) {u v : Fin I.1}
    (hreach : I.2.Reachable u v) : bfsDist I u.1 v.1 = I.2.dist u v := by
  rw [bfsDist_def]
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (of_decide_eq_true h) huv']
    have hd_pos : 1 ≤ I.2.dist u v := by
      by_contra! hlt
      exact huv (hreach.dist_eq_zero_iff.mp (by omega))
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hplen : I.2.dist u v + 1 ≤ I.1 := by
      have hle := List.Nodup.length_le_card (p.isPath_of_length_eq_dist hp).support_nodup
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
      omega
    have hpred : (fun t ↦ !((SimpleGraph.reachList I [] u.1 t).getD v.1 false)) =
        (fun t ↦ decide (t < I.2.dist u v - 1)) := funext fun t ↦ by
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        not_congr (reachList_nil_getD_dist_iff I huv t), decide_eq_true_eq]
      constructor
      · intro h
        by_contra! hge
        exact h ⟨hreach, by omega⟩
      · intro hlt ⟨_, hle⟩
        omega
    rw [hpred, count_range_lt_eq I.1 (I.2.dist u v - 1) (by omega)]
    omega

private lemma exists_next_on_shortest_walk {V : Type*} {G : SimpleGraph V} {u b : V}
    (hreach : G.Reachable u b) (hne : u ≠ b) :
    ∃ w : V, G.Adj u w ∧ G.Reachable w b ∧ G.dist w b + 1 = G.dist u b := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, q.reachable, ?_⟩
    obtain ⟨q₀, _⟩ := q.reachable.exists_walk_length_eq_dist
    have hle1 : G.dist w b ≤ q.length := G.dist_le q
    have hle2 : G.dist u b ≤ (SimpleGraph.Walk.cons hadj q₀).length := G.dist_le _
    simp only [SimpleGraph.Walk.length_cons] at hp hle2
    omega

/-- Minimum next neighbor `w` along a shortest walk from `u` to `b` (`I.2.Adj u w` and
`I.2.dist w b + 1 = I.2.dist u b`), defaulting to `u` if none exists. -/
noncomputable def canonicalNext (I : SimpleGraph.FinGraph) (u b : Fin I.1) : Fin I.1 := by
  classical
  exact if h : ∃ w : Fin I.1, I.2.Adj u w ∧ I.2.Reachable w b ∧ I.2.dist w b + 1 = I.2.dist u b then
    (Finset.univ.filter fun w : Fin I.1 ↦
      I.2.Adj u w ∧ I.2.Reachable w b ∧ I.2.dist w b + 1 = I.2.dist u b).min'
      (let ⟨w, hw⟩ := h; ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)
  else u

/-- Definitional unfolding of `canonicalNext`. -/
lemma canonicalNext_def (I : SimpleGraph.FinGraph) (u b : Fin I.1) :
    canonicalNext I u b = by
      classical
      exact if h : ∃ w : Fin I.1,
          I.2.Adj u w ∧ I.2.Reachable w b ∧ I.2.dist w b + 1 = I.2.dist u b then
        (Finset.univ.filter fun w : Fin I.1 ↦
          I.2.Adj u w ∧ I.2.Reachable w b ∧ I.2.dist w b + 1 = I.2.dist u b).min'
          (let ⟨w, hw⟩ := h; ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)
      else u := by
  rfl

private lemma canonicalNext_spec (I : SimpleGraph.FinGraph) {u b : Fin I.1}
    (hreach : I.2.Reachable u b) (hne : u ≠ b) :
    let w := canonicalNext I u b
    I.2.Adj u w ∧ I.2.Reachable w b ∧ I.2.dist w b + 1 = I.2.dist u b ∧
      ∀ w' : Fin I.1, I.2.Adj u w' → I.2.Reachable w' b →
        I.2.dist w' b + 1 = I.2.dist u b → w.1 ≤ w'.1 := by
  classical
  let S : Finset (Fin I.1) := Finset.univ.filter fun w : Fin I.1 ↦
    I.2.Adj u w ∧ I.2.Reachable w b ∧ I.2.dist w b + 1 = I.2.dist u b
  have hex : S.Nonempty :=
    let ⟨w, hw⟩ := exists_next_on_shortest_walk hreach hne
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  have hcw : canonicalNext I u b = S.min' hex := by
    rw [canonicalNext_def]
    exact dite_eq_left (exists_next_on_shortest_walk hreach hne)
  dsimp only
  rw [hcw]
  have hmem := (Finset.mem_filter.mp (S.min'_mem hex)).2
  exact ⟨hmem.1, hmem.2.1, hmem.2.2, fun w' hw1 hw2 hw3 ↦
    S.min'_le w' (Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw1, hw2, hw3⟩)⟩

/-- Adjacency of `canonicalNext I u b` to `u` when `I.2.Reachable u b` and `u ≠ b`. -/
theorem canonicalNext_adj (I : SimpleGraph.FinGraph) {u b : Fin I.1}
    (hreach : I.2.Reachable u b) (hne : u ≠ b) :
    I.2.Adj u (canonicalNext I u b) :=
  (canonicalNext_spec I hreach hne).1

/-- Distance drop `I.2.dist (canonicalNext I u b) b + 1 = I.2.dist u b` for `u ≠ b`. -/
theorem canonicalNext_dist (I : SimpleGraph.FinGraph) {u b : Fin I.1}
    (hreach : I.2.Reachable u b) (hne : u ≠ b) :
    I.2.dist (canonicalNext I u b) b + 1 = I.2.dist u b :=
  (canonicalNext_spec I hreach hne).2.2.1

/-- Recursive construction of the lexicographically canonical shortest `u`–`b` walk of length `k`
by repeatedly stepping via `canonicalNext`. -/
noncomputable def canonicalWalkRec (I : SimpleGraph.FinGraph) (b : Fin I.1) :
    ∀ (k : ℕ) (u : Fin I.1), I.2.Reachable u b → I.2.dist u b = k → I.2.Walk u b
  | 0, u, hreach, hdist => (hreach.dist_eq_zero_iff.mp hdist) ▸ SimpleGraph.Walk.nil
  | k + 1, u, hreach, hdist =>
    have hne : u ≠ b := fun h ↦ by subst h; simp at hdist
    let hw := canonicalNext_spec I hreach hne
    SimpleGraph.Walk.cons hw.1 (canonicalWalkRec I b k (canonicalNext I u b) hw.2.1 (by omega))

/-- Canonical shortest `a`–`b` walk in `I.2`, agreeing with `shortestPathPrefixList`. -/
noncomputable def canonicalShortestWalk (I : SimpleGraph.FinGraph) {a b : Fin I.1}
    (hreach : I.2.Reachable a b) : I.2.Walk a b :=
  canonicalWalkRec I b (I.2.dist a b) a hreach rfl

/-- Definitional unfolding of `canonicalShortestWalk`. -/
lemma canonicalShortestWalk_def (I : SimpleGraph.FinGraph) {a b : Fin I.1}
    (hreach : I.2.Reachable a b) :
    canonicalShortestWalk I hreach = canonicalWalkRec I b (I.2.dist a b) a hreach rfl := by
  rfl

private lemma canonicalWalkRec_length (I : SimpleGraph.FinGraph) (b : Fin I.1) :
    ∀ (k : ℕ) (u : Fin I.1) (hr : I.2.Reachable u b) (hd : I.2.dist u b = k),
      (canonicalWalkRec I b k u hr hd).length = k
  | 0, u, hr, hd => by rw [canonicalWalkRec]; cases hr.dist_eq_zero_iff.mp hd; rfl
  | k + 1, u, hr, hd => by
    rw [canonicalWalkRec, SimpleGraph.Walk.length_cons, canonicalWalkRec_length]

/-- Length of `canonicalShortestWalk I hreach` equals `I.2.dist a b`. -/
theorem canonicalShortestWalk_length (I : SimpleGraph.FinGraph) {a b : Fin I.1}
    (hreach : I.2.Reachable a b) :
    (canonicalShortestWalk I hreach).length = I.2.dist a b :=
  canonicalWalkRec_length I b (I.2.dist a b) a hreach rfl

private lemma canonicalWalkRec_step_spec (I : SimpleGraph.FinGraph) (b : Fin I.1) :
    ∀ (k t : ℕ) (u : Fin I.1) (hr : I.2.Reachable u b) (hd : I.2.dist u b = k), t ≤ k →
      I.2.Reachable ((canonicalWalkRec I b k u hr hd).getVert t) b ∧
      I.2.dist ((canonicalWalkRec I b k u hr hd).getVert t) b = k - t ∧
      (t < k →
        (canonicalWalkRec I b k u hr hd).getVert (t + 1) =
          canonicalNext I ((canonicalWalkRec I b k u hr hd).getVert t) b)
  | 0, t, u, hr, hd, ht => by
    obtain rfl : t = 0 := by omega
    rw [SimpleGraph.Walk.getVert_zero]
    exact ⟨hr, hd, fun hlt ↦ (Nat.not_lt_zero 0 hlt).elim⟩
  | k + 1, 0, u, hr, hd, _ => by
    refine ⟨hr, hd, fun _ ↦ ?_⟩
    rw [SimpleGraph.Walk.getVert_zero, canonicalWalkRec, SimpleGraph.Walk.getVert_cons_succ,
      SimpleGraph.Walk.getVert_zero]
  | k + 1, t + 1, u, hr, hd, ht => by
    have hne : u ≠ b := fun h ↦ by subst h; simp at hd
    have ih := canonicalWalkRec_step_spec I b k t (canonicalNext I u b)
      (canonicalNext_spec I hr hne).2.1 (by have := (canonicalNext_spec I hr hne).2.2.1; omega)
      (by omega)
    rw [canonicalWalkRec]
    simpa [SimpleGraph.Walk.getVert_cons_succ] using ih

/-- Initial length-`2 * I.1` BFS path state encoding `{a}` as both current singleton and visited
prefix. -/
noncomputable def pathStateInit (p : (SimpleGraph.FinGraph × ℕ) × ℕ) : List Bool :=
  let n := p.1.1.1
  let a := p.1.2
  ((List.range n).map fun i ↦ decide (i = a)) ++ ((List.range n).map fun i ↦ decide (i = a))

/-- Definitional unfolding of `pathStateInit`. -/
lemma pathStateInit_def (p : (SimpleGraph.FinGraph × ℕ) × ℕ) :
    pathStateInit p =
      let n := p.1.1.1
      let a := p.1.2
      ((List.range n).map fun i ↦ decide (i = a)) ++
        ((List.range n).map fun i ↦ decide (i = a)) := by
  rfl

/-- One deterministic step advancing the one-hot current vertex to `canonicalNext` and accumulating
the visited shortest-path prefix inside a length-`2 * I.1` bit-vector. -/
noncomputable def pathStateStep
    (q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × List Bool) : List Bool :=
  let I := q.1.1.1.1
  let b := q.1.1.2
  let st := q.2
  let nextBit : ℕ → Bool := fun w ↦
    (List.range I.1).any fun u ↦
      st.getD u false && SimpleGraph.finGraphAdjBit I u w &&
        decide (bfsDist I w b + 1 = bfsDist I u b)
  let minNextBit : ℕ → Bool := fun w ↦
    nextBit w && (List.range I.1).all fun w' ↦ !(decide (w' < w) && nextBit w')
  (List.range (2 * I.1)).map fun idx ↦
    if decide (idx < I.1) then minNextBit idx
    else st.getD (I.1 + (idx - I.1)) false || minNextBit (idx - I.1)

/-- Definitional unfolding of `pathStateStep`. -/
lemma pathStateStep_def (q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × List Bool) :
    pathStateStep q =
      (let I := q.1.1.1.1
       let b := q.1.1.2
       let st := q.2
       let nextBit : ℕ → Bool := fun w ↦
         (List.range I.1).any fun u ↦
           st.getD u false && SimpleGraph.finGraphAdjBit I u w &&
             decide (bfsDist I w b + 1 = bfsDist I u b)
       let minNextBit : ℕ → Bool := fun w ↦
         nextBit w && (List.range I.1).all fun w' ↦ !(decide (w' < w) && nextBit w')
       (List.range (2 * I.1)).map fun idx ↦
         if decide (idx < I.1) then minNextBit idx
         else st.getD (I.1 + (idx - I.1)) false || minNextBit (idx - I.1)) := by
  rfl

private noncomputable def isNextStepBit (I : SimpleGraph.FinGraph) (b : ℕ) (st : List Bool)
    (w : ℕ) : Bool :=
  (List.range I.1).any fun u ↦
    st.getD u false && SimpleGraph.finGraphAdjBit I u w &&
      decide (bfsDist I w b + 1 = bfsDist I u b)

private noncomputable def isMinNextStepBit (I : SimpleGraph.FinGraph) (b : ℕ) (st : List Bool)
    (w : ℕ) : Bool :=
  isNextStepBit I b st w &&
    (List.range I.1).all fun w' ↦ !(decide (w' < w) && isNextStepBit I b st w')

private noncomputable def pathStateList (I : SimpleGraph.FinGraph) (a b t : ℕ) : List Bool :=
  iterUnary pathStateStep pathStateInit ((I, a), b) t

/-- Bit-vector of length `I.1` computing the vertex support `(p.take t).support` of the first
`t + 1` vertices along `p = canonicalShortestWalk I hreach` via bounded unary iteration on a
length-`2 * I.1` state storing the one-hot current vertex and visited prefix set. -/
noncomputable def shortestPathPrefixList (I : SimpleGraph.FinGraph) (a b t : ℕ) : List Bool :=
  (List.range I.1).map fun v ↦ (pathStateList I a b t).getD (I.1 + v) false

/-- Definitional unfolding of `shortestPathPrefixList`. -/
lemma shortestPathPrefixList_def (I : SimpleGraph.FinGraph) (a b t : ℕ) :
    shortestPathPrefixList I a b t =
      (List.range I.1).map fun v ↦
        (iterUnary pathStateStep pathStateInit ((I, a), b) t).getD (I.1 + v) false := by
  rfl

/-- Length of `shortestPathPrefixList I a b t`. -/
@[simp]
lemma length_shortestPathPrefixList (I : SimpleGraph.FinGraph) (a b t : ℕ) :
    (shortestPathPrefixList I a b t).length = I.1 := by
  simp [shortestPathPrefixList_def]

private lemma length_pathStateList (I : SimpleGraph.FinGraph) (a b t : ℕ) :
    (pathStateList I a b t).length = 2 * I.1 := by
  cases t with
  | zero => simp [pathStateList, iterUnary_zero, pathStateInit]; omega
  | succ t => simp [pathStateList, iterUnary_succ, pathStateStep]

private lemma pathStateList_spec (I : SimpleGraph.FinGraph) {a b : Fin I.1}
    (hreach : I.2.Reachable a b) :
    ∀ t ≤ (canonicalShortestWalk I hreach).length,
      (∀ u : Fin I.1, (pathStateList I a.1 b.1 t).getD u.1 false = true ↔
        u = (canonicalShortestWalk I hreach).getVert t) ∧
      (∀ v : Fin I.1, (pathStateList I a.1 b.1 t).getD (I.1 + v.1) false = true ↔
        v ∈ ((canonicalShortestWalk I hreach).take t).support)
  | 0, _ => by
    simp only [pathStateList, iterUnary_zero, pathStateInit, SimpleGraph.Walk.getVert_zero]
    have hlen1 : ((List.range I.1).map fun i ↦ decide (i = a.1)).length = I.1 := by simp
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [u.2]),
        ← List.getD_eq_getElem?_getD, list_getD_map_range _ u.2, decide_eq_true_eq, Fin.ext_iff]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, list_getD_map_range _ v.2,
        decide_eq_true_eq, SimpleGraph.Walk.take_zero, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_nil, List.mem_singleton, Fin.ext_iff]
  | t + 1, ht => by
    let p := canonicalShortestWalk I hreach
    have ht_le : t ≤ p.length := Nat.le_of_succ_le ht
    have ht_lt : t < p.length := ht
    obtain ⟨ihCur, ihVis⟩ := pathStateList_spec I hreach t ht_le
    have hstep_spec := canonicalWalkRec_step_spec I b (I.2.dist a b) t a hreach rfl
      (canonicalShortestWalk_length I hreach ▸ ht_le)
    have hvt_reach : I.2.Reachable (p.getVert t) b := hstep_spec.1
    have hvt_dist : I.2.dist (p.getVert t) b = p.length - t := by
      change I.2.dist ((canonicalWalkRec I b (I.2.dist a b) a hreach rfl).getVert t) b =
        p.length - t
      rw [canonicalShortestWalk_length I hreach]
      exact hstep_spec.2.1
    have hvt_ne : p.getVert t ≠ b := fun h ↦ by
      have h0 : I.2.dist (p.getVert t) b = 0 := by simp [h]
      omega
    have hv_next : p.getVert (t + 1) = canonicalNext I (p.getVert t) b :=
      hstep_spec.2.2 (canonicalShortestWalk_length I hreach ▸ ht_lt)
    let st := pathStateList I a.1 b.1 t
    have hnext_iff : ∀ w : Fin I.1,
        isNextStepBit I b.1 st w.1 = true ↔
          I.2.Adj (p.getVert t) w ∧ I.2.Reachable w b ∧
            I.2.dist w b + 1 = I.2.dist (p.getVert t) b := fun w ↦ by
      simp only [isNextStepBit, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, ⟨hcur, hadj⟩, hdist⟩
        have hadj' : I.2.Adj (p.getVert t) w :=
          ((ihCur ⟨u, hu⟩).mp hcur) ▸ (finGraphAdjBit_eq_true_iff I hu w.2).mp hadj
        have hu_eq : (⟨u, hu⟩ : Fin I.1) = p.getVert t := (ihCur ⟨u, hu⟩).mp hcur
        have hw_reach : I.2.Reachable w b := hadj'.symm.reachable.trans hvt_reach
        change bfsDist I w.1 b.1 + 1 = bfsDist I (⟨u, hu⟩ : Fin I.1).1 b.1 at hdist
        rw [hu_eq, bfsDist_eq_dist I hw_reach, bfsDist_eq_dist I hvt_reach] at hdist
        exact ⟨hadj', hw_reach, hdist⟩
      · rintro ⟨hadj, hw_reach, hdist⟩
        refine ⟨(p.getVert t).1, (p.getVert t).2,
          ⟨(ihCur (p.getVert t)).mpr rfl,
            (finGraphAdjBit_eq_true_iff I (p.getVert t).2 w.2).mpr hadj⟩, ?_⟩
        rwa [bfsDist_eq_dist I hw_reach, bfsDist_eq_dist I hvt_reach]
    have hmin_iff : ∀ w : Fin I.1,
        isMinNextStepBit I b.1 st w.1 = true ↔ w = p.getVert (t + 1) := fun w ↦ by
      have hcn := canonicalNext_spec I hvt_reach hvt_ne
      simp only [isMinNextStepBit, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hns, hmin⟩
        obtain ⟨hadj, hw_reach, hdist⟩ := (hnext_iff w).mp hns
        have hle1 : (canonicalNext I (p.getVert t) b).1 ≤ w.1 := hcn.2.2.2 w hadj hw_reach hdist
        have hle2 : ¬ (canonicalNext I (p.getVert t) b).1 < w.1 := fun hlt ↦ by
          rcases hmin _ (canonicalNext I (p.getVert t) b).2 with h1 | h2
          · exact h1 hlt
          · exact Bool.noConfusion
              (h2.symm.trans ((hnext_iff (canonicalNext I (p.getVert t) b)).mpr
                ⟨hcn.1, hcn.2.1, hcn.2.2.1⟩))
        exact hv_next.symm ▸ Fin.ext (by omega)
      · rintro rfl
        rw [hv_next]
        refine ⟨(hnext_iff _).mpr ⟨hcn.1, hcn.2.1, hcn.2.2.1⟩, fun w' hw' ↦ ?_⟩
        by_cases hlt : w' < (canonicalNext I (p.getVert t) b).1
        · right; refine Bool.eq_false_iff.mpr fun hT ↦ ?_
          obtain ⟨h1, h2, h3⟩ := (hnext_iff ⟨w', hw'⟩).mp hT
          have hle := hcn.2.2.2 ⟨w', hw'⟩ h1 h2 h3
          change (canonicalNext I (p.getVert t) b).1 ≤ w' at hle; omega
        · exact Or.inl hlt
    have hst1_cur : ∀ u : Fin I.1,
        (pathStateList I a.1 b.1 (t + 1)).getD u.1 false =
          isMinNextStepBit I b.1 st u.1 := fun u ↦ by
      rw [pathStateList, iterUnary_succ]
      change (pathStateStep ((((I, a.1), b.1), t), st)).getD u.1 false = _
      rw [pathStateStep, list_getD_map_range _ (by omega : u.1 < 2 * I.1),
        ite_eq_left_iff.mpr fun h ↦ absurd (decide_eq_true u.2) h]
      rfl
    have hst1_vis : ∀ v : Fin I.1,
        (pathStateList I a.1 b.1 (t + 1)).getD (I.1 + v.1) false =
          (st.getD (I.1 + v.1) false || isMinNextStepBit I b.1 st v.1) := fun v ↦ by
      rw [pathStateList, iterUnary_succ]
      change (pathStateStep ((((I, a.1), b.1), t), st)).getD (I.1 + v.1) false = _
      rw [pathStateStep, list_getD_map_range _ (by omega : I.1 + v.1 < 2 * I.1),
        ite_eq_right_iff.mpr fun h ↦ by simp only [decide_eq_true_eq] at h; omega,
        Nat.add_sub_cancel_left]
      rfl
    refine ⟨fun u ↦ by rw [hst1_cur u]; exact hmin_iff u, fun v ↦ ?_⟩
    rw [hst1_vis v, Bool.or_eq_true, ihVis v, hmin_iff v]
    constructor
    · rintro (h | rfl)
      · obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht_le] at hr
        rw [p.take_getVert, Nat.min_eq_right hr]
        have hm := (p.take (t + 1)).getVert_mem_support r
        rwa [p.take_getVert, Nat.min_eq_right (by omega)] at hm
      · have hm := (p.take (t + 1)).getVert_mem_support (t + 1)
        rwa [p.take_getVert, Nat.min_self] at hm
    · intro h
      obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht] at hr
      rw [p.take_getVert, Nat.min_eq_right hr]
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact Or.inr rfl
      · left; have hm := (p.take t).getVert_mem_support r
        rwa [p.take_getVert, Nat.min_eq_right (by omega)] at hm

/-- Exact agreement between `shortestPathPrefixList` and `((canonicalShortestWalk I hreach).take
t).support` for all `t ≤ (canonicalShortestWalk I hreach).length`. -/
theorem shortestPathPrefixList_getD_eq_true_iff (I : SimpleGraph.FinGraph) {a b : Fin I.1}
    (hreach : I.2.Reachable a b) {t : ℕ} (ht : t ≤ (canonicalShortestWalk I hreach).length)
    (v : Fin I.1) :
    (shortestPathPrefixList I a.1 b.1 t).getD v.1 false = true ↔
      v ∈ ((canonicalShortestWalk I hreach).take t).support := by
  rw [shortestPathPrefixList, list_getD_map_range _ v.2]
  exact (pathStateList_spec I hreach t ht).2 v

/-- For any shortest walk `p : G.Walk a b` and split index `t < p.length`, the suffix vertex
support `(p.drop (t + 1)).support` equals `p.support \ (p.take t).support`. -/
theorem shortestPathSuffix_eq_sdiff {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b) {t : ℕ} (ht : t < p.length) :
    {x : V | x ∈ (p.drop (t + 1)).support} =
      {x : V | x ∈ p.support} \ {x : V | x ∈ (p.take t).support} := by
  have hpath := p.isPath_of_length_eq_dist hp
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · intro hx
    obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    rw [SimpleGraph.Walk.drop_length] at hr
    rw [SimpleGraph.Walk.drop_getVert]
    refine ⟨p.getVert_mem_support _, fun hxT ↦ ?_⟩
    obtain ⟨s, hs_eq, hs⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxT
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left ht.le] at hs
    rw [p.take_getVert, Nat.min_eq_right hs] at hs_eq
    have hinj := hpath.getVert_injOn (by simp; omega) (by simp; omega) hs_eq
    omega
  · rintro ⟨hxP, hxT⟩
    obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hxP
    have hgt : t < r := by
      by_contra! hle
      have hm := (p.take t).getVert_mem_support r
      rw [p.take_getVert, Nat.min_eq_right hle] at hm
      exact hxT hm
    have hm := (p.drop (t + 1)).getVert_mem_support (r - (t + 1))
    rwa [SimpleGraph.Walk.drop_getVert, show t + 1 + (r - (t + 1)) = r by omega] at hm

private lemma pisNextStepBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fb : α → ℕ} {fst : α → List Bool} {fw : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hb : ComputableInPolyTime ea unaryUnit fb)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ isNextStepBit (fI a) (fb a) (fst a) (fw a)) :=
  ((hI.comp computableInPolyTime_numVertices_finGraph).exists_lt
    (((pgetD (pfst.comp hst) psnd).and
      (pfinGraphAdjBit (pfst.comp hI) psnd (pfst.comp hw))).and
      (peq (padd (pbfsDist (pfst.comp hI) (pfst.comp hw) (pfst.comp hb)) (pconst 1))
        (pbfsDist (pfst.comp hI) psnd (pfst.comp hb))))).of_eq fun _ ↦ rfl

private lemma pisMinNextStepBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fb : α → ℕ} {fst : α → List Bool} {fw : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hb : ComputableInPolyTime ea unaryUnit fb)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ isMinNextStepBit (fI a) (fb a) (fst a) (fw a)) :=
  ((pisNextStepBit hI hb hst hw).and
    ((hI.comp computableInPolyTime_numVertices_finGraph).forall_lt
      ((plt psnd (pfst.comp hw)).and
        (pisNextStepBit (pfst.comp hI) (pfst.comp hb) (pfst.comp hst) psnd)).not)).of_eq
    fun _ ↦ rfl

/-- `shortestPathPrefixList` is computable in polynomial time. -/
theorem computableInPolyTime_shortestPathPrefixList :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
        unaryUnit)
      (id : List Bool → List Bool)
      (fun q ↦ shortestPathPrefixList q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let encIa := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encIab := encodeProdList encIa unaryUnit
  let encS := encodeProdList (encodeProdList encIab unaryUnit) (id : List Bool → List Bool)
  let encIdx := encodeProdList encS unaryUnit
  let encQ := encodeProdList encIab unaryUnit
  have hI_0 : ComputableInPolyTime encIab SimpleGraph.encodeFinGraph (fun x ↦ x.1.1) :=
    pfst.comp pfst
  have hn_0 : ComputableInPolyTime encIab unaryUnit (fun x ↦ x.1.1.1) :=
    hI_0.comp computableInPolyTime_numVertices_finGraph
  have hHalfInit := hn_0.build_bool_list (peq psnd (pfst.comp (pfst.comp psnd)))
  have hinit : ComputableInPolyTime encIab (id : List Bool → List Bool) pathStateInit :=
    ((hHalfInit.prodMk hHalfInit).comp computableInPolyTime_list_append).of_eq fun _ ↦ rfl
  have hI_S : ComputableInPolyTime encS SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp hI_0
  have hn_S := hI_S.comp computableInPolyTime_numVertices_finGraph
  have hI_Idx : ComputableInPolyTime encIdx SimpleGraph.encodeFinGraph (fun r ↦ r.1.1.1.1.1) :=
    pfst.comp hI_S
  have hn_Idx : ComputableInPolyTime encIdx unaryUnit (fun r ↦ r.1.1.1.1.1.1) :=
    pfst.comp hn_S
  have hb_Idx : ComputableInPolyTime encIdx unaryUnit (fun r ↦ r.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hst_Idx : ComputableInPolyTime encIdx (id : List Bool → List Bool) (fun r ↦ r.1.2) :=
    pfst.comp psnd
  have hv_Idx := psub psnd hn_Idx
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) pathStateStep :=
    ((pmul (pconst 2) hn_S).build_bool_list
      (ComputableInPolyTime.ite (plt psnd hn_Idx)
        (pisMinNextStepBit hI_Idx hb_Idx hst_Idx psnd)
        ((pgetD hst_Idx (padd hn_Idx hv_Idx)).or
          (pisMinNextStepBit hI_Idx hb_Idx hst_Idx hv_Idx)))).of_eq fun _ ↦ rfl
  have hpathState : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q ↦ pathStateList q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    refine computableInPolyTime_iterUnary_param_bool hinit hstep (Polynomial.C 2 * Polynomial.X)
      fun x j ↦ ?_
    change (pathStateList x.1.1 x.1.2 x.2 j).length ≤ _
    rw [length_pathStateList]
    simp only [encIab, encIa, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      length_encodeProdList, SimpleGraph.length_encodeFinGraph, length_unaryUnit]
    have hsq : x.1.1.1 ≤ x.1.1.1 * x.1.1.1 := Nat.le_mul_self _
    omega
  have hn_Q : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hn_0
  exact (hn_Q.build_bool_list
    (pgetD (pfst.comp hpathState) (padd (pfst.comp hn_Q) psnd))).of_eq fun _ ↦ rfl

end ShortestPathSubroutines

end Papers.arxiv_2404_17564
