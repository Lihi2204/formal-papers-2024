module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Slot and Tag Selection in Billboard Advertisement", arXiv:2401.10601,
   https://arxiv.org/abs/2401.10601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2401_10601.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of Context-Dependent Influential Billboard Slot Selection

Formalization of Theorem 1 (`Th:1`, `main.tex:118-120`) from *Influential Slot and Tag Selection
in Billboard Advertisement* (`arXiv:2401.10601`): finding an optimal `(k, ℓ)`-sized slot and tag
subset maximizing aggregated influence `Φ(S, H')` is `NP`-hard.

We establish `Cslib.Complexity.NPHard` via a polynomial-time many-one reduction from
`Cslib.Complexity.VertexCover` (`Cslib.Complexity.VertexCover_npHard`). Given a graph `G` with
`n` distinct declared vertices and `m` proper edges, we construct an instance with `m` users (one
per proper edge), `n` billboard slots (one per declared vertex), `1` tag (`ℓ = 1`), and strictly
positive rational probabilities `Pr(u, b | c) ∈ {1 / D, (D - 1) / D} ⊂ (0, 1)` where
`D = 2 * (m + n) + 3`. This proves `NP`-hardness both for general `[0, 1]`-probability instances
(`CDIBSSDecision`) and for strictly positive `(0, 1)`-probability instances
(`CDIBSSPositiveDecision`, matching `main.tex:87`).

## Main definitions

* `CDIBSSInstance`: finite rational-valued instance of the Context-Dependent Influential
  Billboard Slot Selection decision problem.
* `encCDIBSSInstance`: binary framing encoding `CDIBSSInstance ↪ List Bool`.
* `CDIBSSDecision`, `CDIBSSPositiveDecision`: decision languages for general `[0, 1]` and
  strictly positive `(0, 1)` tag-specific influence probabilities.
* `vertexCoverToCDIBSS`: polynomial-time reduction from `Cslib.Complexity.VertexCover`.

## Main results

* `vertexCoverToCDIBSS_mem_iff`, `vertexCoverToCDIBSS_mem_positive_iff`: correctness of the
  reduction.
* `computableInPolyTime_vertexCoverToCDIBSS`: polynomial-time computability of the reduction.
* `theorem_1_cdibss_npHard`, `theorem_1_cdibssPositive_npHard`: `NP`-hardness of the
  Context-Dependent Influential Billboard Slot Selection Problem (`Th:1`, `main.tex:118-120`).
-/

public section

namespace Papers.arxiv_2401_10601

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Decision Problem Formulation and Binary Encoding -/

/-- A finite rational-valued instance of the Context-Dependent Influential Billboard Slot
Selection decision problem (`Def:Problem1`, `Th:1`, `main.tex:109-120`). -/
@[ext]
structure CDIBSSInstance where
  /-- Number of users `|𝒰|`. -/
  numUsers : ℕ
  /-- Number of billboard slots `|ℬ𝒮|`. -/
  numSlots : ℕ
  /-- Number of tags `|ℋ|`. -/
  numTags : ℕ
  /-- Common denominator `D` for rational probabilities `probs[u][b][c] / D`. -/
  denom : ℕ
  /-- Three-dimensional table of probability numerators indexed by `(user, slot, tag)`. -/
  probs : List (List (List ℕ))
  /-- Slot selection cardinality `k`. -/
  k : ℕ
  /-- Tag selection cardinality `ℓ`. -/
  ℓ : ℕ
  /-- Target aggregated-influence numerator representing threshold `thresholdNum / denom`. -/
  thresholdNum : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple layout used to frame a `CDIBSSInstance` as a bit string. -/
abbrev CDIBSSFields :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((List (List (List ℕ)) × ℕ) × (ℕ × ℕ)))

/-- Framed binary encoding of `CDIBSSFields`. -/
abbrev encCDIBSSFields : CDIBSSFields ↪ List Bool :=
  encPair
    (encPair (encPair encNat encNat) (encPair encNat encNat))
    (encPair (encPair (encList (encList (encList encNat))) encNat) (encPair encNat encNat))

/-- Conversion from `CDIBSSInstance` to its tuple of fields. -/
@[expose]
def cdibssToFields : CDIBSSInstance ↪ CDIBSSFields where
  toFun I :=
    (((I.numUsers, I.numSlots), (I.numTags, I.denom)), ((I.probs, I.k), (I.ℓ, I.thresholdNum)))
  inj' a b h := by
    cases a
    cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    rfl

/-- Inverse conversion from a field tuple to `CDIBSSInstance`. -/
@[expose]
def cdibssOfFields (t : CDIBSSFields) : CDIBSSInstance :=
  ⟨t.1.1.1, t.1.1.2, t.1.2.1, t.1.2.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2⟩

/-- Binary framing encoding of `CDIBSSInstance`. -/
@[expose]
def encCDIBSSInstance : CDIBSSInstance ↪ List Bool :=
  cdibssToFields.trans encCDIBSSFields

/-- Probability lookup `Pr(u, b | c) = probs[u][b][c] / denom` for a `CDIBSSInstance`. -/
noncomputable def CDIBSSInstance.prob (I : CDIBSSInstance)
    (u : Fin I.numUsers) (b : Fin I.numSlots) (c : Fin I.numTags) : ℝ :=
  (((I.probs.getD u.val []).getD b.val []).getD c.val 0 : ℝ) / (I.denom : ℝ)

/-- Validity predicate for a `CDIBSSInstance`: positive denominator and all probabilities in
`[0, 1]`. -/
def CDIBSSInstance.Valid (I : CDIBSSInstance) : Prop :=
  0 < I.denom ∧ ∀ u b c, 0 ≤ I.prob u b c ∧ I.prob u b c ≤ 1

/-- Strict positivity predicate for a `CDIBSSInstance`: positive denominator and all
tag-specific influence probabilities strictly in `(0, 1)` (`main.tex:87`). -/
def CDIBSSInstance.StrictlyPositive (I : CDIBSSInstance) : Prop :=
  0 < I.denom ∧ ∀ u b c, 0 < I.prob u b c ∧ I.prob u b c < 1

/-- Any `StrictlyPositive` instance is `Valid`. -/
theorem CDIBSSInstance.StrictlyPositive.valid {I : CDIBSSInstance} (h : I.StrictlyPositive) :
    I.Valid :=
  ⟨h.1, fun u b c => ⟨(h.2 u b c).1.le, (h.2 u b c).2.le⟩⟩

/-- Convert a valid `CDIBSSInstance` to a `ContextDependentBillboardInstance`. -/
noncomputable def CDIBSSInstance.toBillboardInstance (I : CDIBSSInstance) (h : I.Valid) :
    ContextDependentBillboardInstance (Fin I.numUsers) (Fin I.numSlots) (Fin I.numTags) where
  users := Finset.univ
  slots := Finset.univ
  tags := Finset.univ
  pr := I.prob
  pr_nonneg := fun u b c => (h.2 u b c).1
  pr_le_one := fun u b c => (h.2 u b c).2
  k := I.k
  ℓ := I.ℓ

/-- Target influence threshold `thresholdNum / denom` of a `CDIBSSInstance`. -/
noncomputable def CDIBSSInstance.threshold (I : CDIBSSInstance) : ℝ :=
  (I.thresholdNum : ℝ) / (I.denom : ℝ)

/-- **Decision version of Context-Dependent Influential Billboard Slot Selection**
(`Def:Problem1`, `Th:1`, `main.tex:109-120`): valid instances admitting `k` slots and `ℓ` tags
whose aggregated influence `Φ(S, H')` reaches at least `threshold`. -/
def CDIBSSDecision : Set CDIBSSInstance :=
  {I | I.Valid ∧ ∃ (S : Finset (Fin I.numSlots)) (H' : Finset (Fin I.numTags)),
    S.card = I.k ∧ H'.card = I.ℓ ∧
      I.threshold ≤ aggregatedInfluence Finset.univ I.prob S H'}

/-- Strictly-positive-probability decision version of Context-Dependent Influential Billboard
Slot Selection (`main.tex:87, 109-120`). -/
def CDIBSSPositiveDecision : Set CDIBSSInstance :=
  {I | I.StrictlyPositive ∧ ∃ (S : Finset (Fin I.numSlots)) (H' : Finset (Fin I.numTags)),
    S.card = I.k ∧ H'.card = I.ℓ ∧
      I.threshold ≤ aggregatedInfluence Finset.univ I.prob S H'}

/-- Membership characterization for `CDIBSSDecision`. -/
theorem mem_CDIBSSDecision_iff {I : CDIBSSInstance} :
    I ∈ CDIBSSDecision ↔
      I.Valid ∧ ∃ (S : Finset (Fin I.numSlots)) (H' : Finset (Fin I.numTags)),
        S.card = I.k ∧ H'.card = I.ℓ ∧
          I.threshold ≤ aggregatedInfluence Finset.univ I.prob S H' :=
  Iff.rfl

/-- Membership characterization for `CDIBSSPositiveDecision`. -/
theorem mem_CDIBSSPositiveDecision_iff {I : CDIBSSInstance} :
    I ∈ CDIBSSPositiveDecision ↔
      I.StrictlyPositive ∧ ∃ (S : Finset (Fin I.numSlots)) (H' : Finset (Fin I.numTags)),
        S.card = I.k ∧ H'.card = I.ℓ ∧
          I.threshold ≤ aggregatedInfluence Finset.univ I.prob S H' :=
  Iff.rfl

/-! ### Polynomial-Time Reduction from `VertexCover` -/

/-- One user row (for edge `e`) of probability numerators over candidate vertex slots `V`
with denominator `D`: `D - 1` if `v` is an endpoint of `e`, and `1` otherwise. -/
@[expose]
def edgeProbRow (V : List ℕ) (D : ℕ) (e : ℕ × ℕ) : List (List ℕ) :=
  V.map fun v => [if decide (v = e.1) || decide (v = e.2) then D - 1 else 1]

/-- Full 3D probability table for a `VertexCover` instance with vertices `V`, edges `E`,
and denominator `D`. -/
@[expose]
def edgeProbTable (V : List ℕ) (D : ℕ) (E : List (ℕ × ℕ)) : List (List (List ℕ)) :=
  E.map (edgeProbRow V D)

/-- Reduction mapping a `VertexCoverInstance` `(G, k)` to a `CDIBSSInstance` with `m` users
(proper edges of `G`), `n` slots (distinct declared vertices of `G`), `1` tag (`ℓ = 1`),
common denominator `D = 2 * (m + n) + 3`, strictly positive probabilities in
`{1 / D, (D - 1) / D}`, and threshold `m * (D - 1) / D`. -/
@[expose]
def vertexCoverToCDIBSS (x : VertexCoverInstance) : CDIBSSInstance :=
  let V := x.graph.distinctVertices
  let E := VertexCover.properEdges x.graph
  let m := E.length
  let n := V.length
  let D := 2 * (m + n) + 3
  { numUsers := m
    numSlots := n
    numTags := 1
    denom := D
    probs := edgeProbTable V D E
    k := x.k
    ℓ := 1
    thresholdNum := m * (D - 1) }

/-- The unique tag index `0` in `vertexCoverToCDIBSS x`. -/
private def reducedTag0 (x : VertexCoverInstance) : Fin (vertexCoverToCDIBSS x).numTags :=
  ⟨0, by simp [vertexCoverToCDIBSS]⟩

private theorem vertexCoverToCDIBSS_prob (x : VertexCoverInstance)
    (u : Fin (vertexCoverToCDIBSS x).numUsers)
    (b : Fin (vertexCoverToCDIBSS x).numSlots)
    (c : Fin (vertexCoverToCDIBSS x).numTags) :
    let V := x.graph.distinctVertices
    let E := VertexCover.properEdges x.graph
    let D := 2 * (E.length + V.length) + 3
    (vertexCoverToCDIBSS x).prob u b c =
      (if V[b.val]'(by simpa [vertexCoverToCDIBSS] using b.isLt) =
            (E[u.val]'(by simpa [vertexCoverToCDIBSS] using u.isLt)).1 ∨
          V[b.val]'(by simpa [vertexCoverToCDIBSS] using b.isLt) =
            (E[u.val]'(by simpa [vertexCoverToCDIBSS] using u.isLt)).2
        then (D - 1 : ℕ) else 1 : ℝ) / (D : ℝ) := by
  intro V E D
  have hu' : u.val < E.length := by simpa [vertexCoverToCDIBSS] using u.isLt
  have hb' : b.val < V.length := by simpa [vertexCoverToCDIBSS] using b.isLt
  have hc0 : c.val = 0 := by
    have hlt : c.val < 1 := by simpa [vertexCoverToCDIBSS] using c.isLt
    omega
  have hu : u.val < (edgeProbTable V D E).length := by
    rw [edgeProbTable, List.length_map]
    exact hu'
  have hb : b.val < (edgeProbRow V D (E[u.val]'hu')).length := by
    rw [edgeProbRow, List.length_map]
    exact hb'
  simp only [CDIBSSInstance.prob, vertexCoverToCDIBSS, hc0]
  change (((((edgeProbTable V D E).getD u.val []).getD b.val []).getD 0 0 : ℕ) : ℝ) / (D : ℝ) = _
  rw [List.getD_eq_getElem _ _ hu]
  simp only [edgeProbTable, List.getElem_map]
  rw [List.getD_eq_getElem _ _ hb]
  simp only [edgeProbRow, List.getElem_map, List.getD_cons_zero, Bool.or_eq_true,
    decide_eq_true_eq]
  split_ifs <;> simp

/-- Every reduced instance `vertexCoverToCDIBSS x` has strictly positive probabilities
in `(0, 1)`. -/
theorem vertexCoverToCDIBSS_strictlyPositive (x : VertexCoverInstance) :
    (vertexCoverToCDIBSS x).StrictlyPositive := by
  refine ⟨by simp [vertexCoverToCDIBSS], fun u b c => ?_⟩
  rw [vertexCoverToCDIBSS_prob]
  set D : ℕ := 2 * ((VertexCover.properEdges x.graph).length +
    x.graph.distinctVertices.length) + 3
  have hDpos : (0 : ℝ) < D := by positivity
  split_ifs with h
  · constructor
    · exact div_pos (by exact_mod_cast (by omega : 0 < D - 1)) hDpos
    · exact (div_lt_one hDpos).mpr (by exact_mod_cast (by omega : D - 1 < D))
  · constructor
    · exact div_pos one_pos hDpos
    · exact (div_lt_one hDpos).mpr (by exact_mod_cast (by omega : 1 < D))

private theorem reducedTag_card_eq_one_iff (x : VertexCoverInstance)
    (H' : Finset (Fin (vertexCoverToCDIBSS x).numTags)) :
    H'.card = (vertexCoverToCDIBSS x).ℓ ↔ H' = {reducedTag0 x} := by
  have hℓ : (vertexCoverToCDIBSS x).ℓ = 1 := rfl
  rw [hℓ]
  constructor
  · intro hcard
    have hsub : H' ⊆ {reducedTag0 x} := fun c _ => by
      simp only [Finset.mem_singleton]
      apply Fin.ext
      have hlt : c.val < 1 := by simpa [vertexCoverToCDIBSS] using c.isLt
      change c.val = 0
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  · rintro rfl
    simp

private theorem prod_le_of_mem_Icc {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) {a : ι} (ha : a ∈ s) :
    ∏ i ∈ s, f i ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have hrest : ∏ i ∈ s.erase a, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_of_mem_erase hi))
      (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
  exact mul_le_of_le_one_right (h0 a ha) hrest

private theorem properEdge_covered_of_threshold (x : VertexCoverInstance)
    {S : Finset (Fin (vertexCoverToCDIBSS x).numSlots)}
    (hthresh : (vertexCoverToCDIBSS x).threshold ≤
      aggregatedInfluence Finset.univ (vertexCoverToCDIBSS x).prob S {reducedTag0 x})
    {e : ℕ × ℕ} (he : e ∈ VertexCover.properEdges x.graph) :
    e.1 ∈ S.image (fun b => x.graph.distinctVertices[b.val]'(by
        simpa [vertexCoverToCDIBSS] using b.isLt)) ∨
      e.2 ∈ S.image (fun b => x.graph.distinctVertices[b.val]'(by
        simpa [vertexCoverToCDIBSS] using b.isLt)) := by
  classical
  set V := x.graph.distinctVertices
  set E := VertexCover.properEdges x.graph
  set m := E.length
  set n := V.length
  set D := 2 * (m + n) + 3
  have hDpos : (0 : ℝ) < D := by positivity
  have hSP := vertexCoverToCDIBSS_strictlyPositive x
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he
  by_contra hnot
  push Not at hnot
  let u₀ : Fin (vertexCoverToCDIBSS x).numUsers := ⟨idx, by simpa [vertexCoverToCDIBSS] using hidx⟩
  have hprob_u₀ : ∀ b ∈ S, (vertexCoverToCDIBSS x).prob u₀ b (reducedTag0 x) = (1 : ℝ) / D := by
    intro b hb
    rw [vertexCoverToCDIBSS_prob]
    have hne1 : V[b.val]'(by simpa [vertexCoverToCDIBSS] using b.isLt) ≠
        (E[u₀.val]'(by simpa [vertexCoverToCDIBSS] using u₀.isLt)).1 := by
      intro heq
      apply hnot.1
      exact Finset.mem_image.mpr ⟨b, hb, heq.trans (congrArg Prod.fst hget)⟩
    have hne2 : V[b.val]'(by simpa [vertexCoverToCDIBSS] using b.isLt) ≠
        (E[u₀.val]'(by simpa [vertexCoverToCDIBSS] using u₀.isLt)).2 := by
      intro heq
      apply hnot.2
      exact Finset.mem_image.mpr ⟨b, hb, heq.trans (congrArg Prod.snd hget)⟩
    simp [hne1, hne2, D, m, n, E, V]
  have htag_u₀ :
      tagAggProb (vertexCoverToCDIBSS x).prob u₀ S {reducedTag0 x} ≤ (n : ℝ) / D := by
    rw [tagAggProb_eq_one_sub_prod_prod]
    have hprod_eq :
        ∏ b ∈ S, ∏ c ∈ ({reducedTag0 x} : Finset _),
            (1 - (vertexCoverToCDIBSS x).prob u₀ b c) =
          (1 - (1 : ℝ) / D) ^ S.card := by
      simp only [Finset.prod_singleton]
      calc
        ∏ b ∈ S, (1 - (vertexCoverToCDIBSS x).prob u₀ b (reducedTag0 x)) =
            ∏ _b ∈ S, (1 - (1 : ℝ) / D) :=
          Finset.prod_congr rfl fun b hb => by rw [hprob_u₀ b hb]
        _ = (1 - (1 : ℝ) / D) ^ S.card := by simp
    rw [hprod_eq]
    have hbern : 1 - (S.card : ℝ) * ((1 : ℝ) / D) ≤ (1 - (1 : ℝ) / D) ^ S.card := by
      have hle1 : (1 : ℝ) / D ≤ 1 :=
        (div_le_one hDpos).mpr (by exact_mod_cast (by omega : 1 ≤ D))
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (D : ℝ))) S.card
    have hcard_le : (S.card : ℝ) ≤ n := by
      have hle : S.card ≤ Fintype.card (Fin (vertexCoverToCDIBSS x).numSlots) :=
        Finset.card_le_univ S
      have hfin : Fintype.card (Fin (vertexCoverToCDIBSS x).numSlots) = n := by
        rw [Fintype.card_fin]
        rfl
      exact_mod_cast hle.trans_eq hfin
    have hmul : (S.card : ℝ) * ((1 : ℝ) / D) ≤ (n : ℝ) / D := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hcard_le hDpos.le
    linarith
  have htotal_le :
      aggregatedInfluence Finset.univ (vertexCoverToCDIBSS x).prob S {reducedTag0 x} ≤
        ((m - 1 : ℕ) : ℝ) + (n : ℝ) / D := by
    rw [aggregatedInfluence_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    have hrest :
        ∑ u ∈ Finset.univ.erase u₀,
            tagAggProb (vertexCoverToCDIBSS x).prob u S {reducedTag0 x} ≤
          ((m - 1 : ℕ) : ℝ) := by
      calc
        ∑ u ∈ Finset.univ.erase u₀,
            tagAggProb (vertexCoverToCDIBSS x).prob u S {reducedTag0 x} ≤
          ∑ _u ∈ Finset.univ.erase u₀, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ =>
              tagAggProb_le_one (fun u' b' c' => (hSP.valid.2 u' b' c').2) u S {reducedTag0 x}
        _ = ((Finset.univ.erase u₀).card : ℝ) := by simp
        _ = ((m - 1 : ℕ) : ℝ) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
          rfl
    linarith
  have hthresh_val :
      (vertexCoverToCDIBSS x).threshold = ((m * (D - 1) : ℕ) : ℝ) / (D : ℝ) := rfl
  have hstrict :
      ((m - 1 : ℕ) : ℝ) + (n : ℝ) / D < ((m * (D - 1) : ℕ) : ℝ) / (D : ℝ) := by
    have hm1 : 1 ≤ m := by omega
    have hD1 : 1 ≤ D := by omega
    rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_sub hD1, Nat.cast_one, lt_div_iff₀ hDpos]
    have hadd : (m : ℝ) + (n : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : m + n < D)
    have hmul : ((m : ℝ) - 1 + (n : ℝ) / D) * D = ((m : ℝ) - 1) * D + n := by
      field_simp [hDpos.ne']
    rw [hmul]
    linarith
  rw [hthresh_val] at hthresh
  linarith

/-- Correctness of the reduction into `CDIBSSPositiveDecision`. -/
theorem vertexCoverToCDIBSS_mem_positive_iff (x : VertexCoverInstance) :
    vertexCoverToCDIBSS x ∈ CDIBSSPositiveDecision ↔ x ∈ VertexCover := by
  classical
  set G := x.graph
  set V := G.distinctVertices
  set E := VertexCover.properEdges G
  set m := E.length
  set n := V.length
  set D := 2 * (m + n) + 3
  let getV : Fin (vertexCoverToCDIBSS x).numSlots → ℕ :=
    fun b => V[b.val]'(by simpa [vertexCoverToCDIBSS] using b.isLt)
  have hVnodup : V.Nodup := Graph.nodup_distinctVertices G
  have hVinj : Function.Injective getV := by
    intro b₁ b₂ hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hVnodup).mp hEq)
  have hSP := vertexCoverToCDIBSS_strictlyPositive x
  rw [mem_CDIBSSPositiveDecision_iff, mem_VertexCover_iff]
  constructor
  · rintro ⟨-, S, H', hScard, hHcard, hthresh⟩
    have hH0 : H' = {reducedTag0 x} := (reducedTag_card_eq_one_iff x H').mp hHcard
    subst hH0
    let C : Finset ℕ := S.image getV
    have hCV : ∀ v ∈ C, v ∈ G.vertices := by
      intro v hv
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
      exact Graph.mem_distinctVertices.mp (List.getElem_mem _)
    have hCcard : C.card = x.k := by
      dsimp only [C]
      rw [Finset.card_image_of_injective _ hVinj]
      exact hScard
    have hcov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
        G.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C := by
      intro u hu v hv hadj
      obtain ⟨hne, he | he⟩ := Graph.toSimpleGraph_adj.mp hadj
      · exact properEdge_covered_of_threshold x hthresh
          (VertexCover.mem_properEdges.mpr ⟨he, hu, hv, hne⟩)
      · exact (properEdge_covered_of_threshold x hthresh
          (VertexCover.mem_properEdges.mpr ⟨he, hv, hu, hne.symm⟩)).symm
    exact ⟨C, hCV, hcov, hCcard⟩
  · rintro ⟨C, hCV, hcov, hCcard⟩
    let S : Finset (Fin (vertexCoverToCDIBSS x).numSlots) := Finset.univ.filter fun b => getV b ∈ C
    have hSimg : S.image getV = C := by
      ext v
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, hbC, rfl⟩
        exact hbC
      · intro hvC
        have hvV : v ∈ V := Graph.mem_distinctVertices.mpr (hCV v hvC)
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hvV
        exact ⟨⟨idx, by simpa [vertexCoverToCDIBSS] using hidx⟩, hget ▸ hvC, hget⟩
    have hScard : S.card = x.k := by
      rw [← Finset.card_image_of_injective S hVinj, hSimg, hCcard]
    refine ⟨hSP, S, {reducedTag0 x}, hScard, Finset.card_singleton _, ?_⟩
    have huser : ∀ u : Fin (vertexCoverToCDIBSS x).numUsers,
        ((D - 1 : ℕ) : ℝ) / (D : ℝ) ≤
          tagAggProb (vertexCoverToCDIBSS x).prob u S {reducedTag0 x} := by
      intro u
      have huLt : u.val < E.length := by simpa [vertexCoverToCDIBSS] using u.isLt
      have hmemE : E[u.val]'huLt ∈ E := List.getElem_mem huLt
      obtain ⟨heG, he1V, he2V, hne⟩ := VertexCover.mem_properEdges.mp hmemE
      have hadj : G.toSimpleGraph.Adj (E[u.val]'huLt).1 (E[u.val]'huLt).2 :=
        Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl heG⟩
      have hend : ∃ b₀ ∈ S, getV b₀ = (E[u.val]'huLt).1 ∨ getV b₀ = (E[u.val]'huLt).2 := by
        rcases hcov _ he1V _ he2V hadj with h1 | h2
        · rw [← hSimg] at h1
          obtain ⟨b₀, hb₀, hEq⟩ := Finset.mem_image.mp h1
          exact ⟨b₀, hb₀, Or.inl hEq⟩
        · rw [← hSimg] at h2
          obtain ⟨b₀, hb₀, hEq⟩ := Finset.mem_image.mp h2
          exact ⟨b₀, hb₀, Or.inr hEq⟩
      obtain ⟨b₀, hb₀S, hb₀end⟩ := hend
      have hprob_b₀ :
          (vertexCoverToCDIBSS x).prob u b₀ (reducedTag0 x) = ((D - 1 : ℕ) : ℝ) / (D : ℝ) := by
        rw [vertexCoverToCDIBSS_prob]
        dsimp only [getV, V, E, G] at hb₀end
        simp only [hb₀end, ↓reduceIte, D, m, n, E, V, G]
      rw [tagAggProb_eq_one_sub_prod_prod]
      simp only [Finset.prod_singleton]
      have hprod_le :
          ∏ b ∈ S, (1 - (vertexCoverToCDIBSS x).prob u b (reducedTag0 x)) ≤
            1 - (vertexCoverToCDIBSS x).prob u b₀ (reducedTag0 x) :=
        prod_le_of_mem_Icc
          (fun b _ => sub_nonneg.mpr (hSP.valid.2 u b (reducedTag0 x)).2)
          (fun b _ => sub_le_self 1 (hSP.valid.2 u b (reducedTag0 x)).1)
          hb₀S
      linarith
    have hsum :
        (m : ℝ) * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤
          aggregatedInfluence Finset.univ (vertexCoverToCDIBSS x).prob S {reducedTag0 x} := by
      calc
        (m : ℝ) * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) =
            ∑ _u : Fin (vertexCoverToCDIBSS x).numUsers, ((D - 1 : ℕ) : ℝ) / (D : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
        _ ≤ aggregatedInfluence Finset.univ (vertexCoverToCDIBSS x).prob S {reducedTag0 x} := by
          rw [aggregatedInfluence_eq_sum]
          exact Finset.sum_le_sum fun u _ => huser u
    have hthresh_eq :
        (vertexCoverToCDIBSS x).threshold = (m : ℝ) * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) := by
      change ((m * (D - 1) : ℕ) : ℝ) / (D : ℝ) = (m : ℝ) * (((D - 1 : ℕ) : ℝ) / (D : ℝ))
      rw [Nat.cast_mul, mul_div_assoc]
    rwa [hthresh_eq]

/-- Correctness of the reduction into `CDIBSSDecision`. -/
theorem vertexCoverToCDIBSS_mem_iff (x : VertexCoverInstance) :
    vertexCoverToCDIBSS x ∈ CDIBSSDecision ↔ x ∈ VertexCover := by
  have hSP := vertexCoverToCDIBSS_strictlyPositive x
  rw [← vertexCoverToCDIBSS_mem_positive_iff]
  simp only [mem_CDIBSSDecision_iff, mem_CDIBSSPositiveDecision_iff, hSP, hSP.valid, true_and]

/-! ### Polynomial-Time Computability and `NP`-Hardness (Theorem 1) -/

private theorem computableInPolyTime_edgeProbRow :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × (ℕ × ℕ) => edgeProbRow p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) (encPair encNat encNat))
      (encList (encList encNat)) := by
  unfold edgeProbRow
  let encQ := encPair (encPair (encPair (encList encNat) encNat) (encPair encNat encNat)) encNat
  have hv : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2) encQ encNat :=
    snd _ _
  have he1 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1) encQ encNat :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have he2 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2) encQ encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hD : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2) encQ encNat :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hcond : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 = q.1.2.1) || decide (q.2 = q.1.2.2))
      encQ encBool :=
    bool_or' (hv.decide_eq' he1) (hv.decide_eq' he2)
  have hD1 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2 - 1)
      encQ encNat :=
    binary_sub' hD (const 1)
  have hval : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        if decide (q.2 = q.1.2.1) || decide (q.2 = q.1.2.2) then q.1.1.2 - 1 else 1)
      encQ encNat :=
    ite hcond hD1 (const 1)
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        [if decide (q.2 = q.1.2.1) || decide (q.2 = q.1.2.2) then q.1.1.2 - 1 else 1])
      encQ (encList encNat) :=
    cons' hval (const [])
  exact mapWithInput ((fst _ _).comp (fst _ _)) hstep

private theorem computableInPolyTime_edgeProbTable :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) => edgeProbTable p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) (encList (encPair encNat encNat)))
      (encList (encList (encList encNat))) := by
  unfold edgeProbTable
  exact mapWithInput (snd _ _)
    (computableInPolyTime_edgeProbRow.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))

/-- The reduction `vertexCoverToCDIBSS` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vertexCoverToCDIBSS :
    ComputableInPolyTime vertexCoverToCDIBSS encVertexCoverInstance encCDIBSSInstance := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime id'
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices)
      encVertexCoverInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance => VertexCover.properEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    VertexCover.computableInPolyTime_properEdges.comp hG
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance => (VertexCover.properEdges x.graph).length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length_list (encPair encNat encNat)).comp hE)
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length_list encNat).comp hV)
  have hD : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        2 * ((VertexCover.properEdges x.graph).length + x.graph.distinctVertices.length) + 3)
      encVertexCoverInstance encNat :=
    binary_add' (binary_mul' (const 2) (binary_add' hm hn)) (const 3)
  have hprobs : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        edgeProbTable x.graph.distinctVertices
          (2 * ((VertexCover.properEdges x.graph).length + x.graph.distinctVertices.length) + 3)
          (VertexCover.properEdges x.graph))
      encVertexCoverInstance (encList (encList (encList encNat))) :=
    computableInPolyTime_edgeProbTable.comp ((hV.prod hD).prod hE)
  have hthresh : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (VertexCover.properEdges x.graph).length *
          (2 * ((VertexCover.properEdges x.graph).length + x.graph.distinctVertices.length) +
            3 - 1))
      encVertexCoverInstance encNat :=
    binary_mul' hm (binary_sub' hD (const 1))
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime id'
  have h1 : ComputableInPolyTime (fun _ : VertexCoverInstance => (1 : ℕ))
      encVertexCoverInstance encNat := const 1
  have hfields : ComputableInPolyTime (fun x => cdibssToFields (vertexCoverToCDIBSS x))
      encVertexCoverInstance encCDIBSSFields :=
    ((hm.prod hn).prod (h1.prod hD)).prod ((hprobs.prod hk).prod (h1.prod hthresh))
  have hof : ComputableInPolyTime cdibssOfFields encCDIBSSFields encCDIBSSInstance :=
    ComputableInPolyTime.of_eq fun t =>
      congrArg encCDIBSSFields (by rcases t with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl)
  have hcomp : (fun x => cdibssOfFields (cdibssToFields (vertexCoverToCDIBSS x))) =
      vertexCoverToCDIBSS := funext fun x => by cases vertexCoverToCDIBSS x; rfl
  rw [← hcomp]
  exact hof.comp hfields

/-- Polynomial-time many-one reduction from `VertexCover` to `CDIBSSDecision`. -/
theorem polyTimeReducible_vertexCover_cdibss :
    PolyTimeReducible encVertexCoverInstance encCDIBSSInstance VertexCover CDIBSSDecision :=
  ⟨vertexCoverToCDIBSS, computableInPolyTime_vertexCoverToCDIBSS,
    fun x => (vertexCoverToCDIBSS_mem_iff x).symm⟩

/-- Polynomial-time many-one reduction from `VertexCover` to `CDIBSSPositiveDecision`. -/
theorem polyTimeReducible_vertexCover_cdibssPositive :
    PolyTimeReducible encVertexCoverInstance encCDIBSSInstance
      VertexCover CDIBSSPositiveDecision :=
  ⟨vertexCoverToCDIBSS, computableInPolyTime_vertexCoverToCDIBSS,
    fun x => (vertexCoverToCDIBSS_mem_positive_iff x).symm⟩

/-- **Theorem 1 (`Th:1`, `main.tex:118-120`)**: The Context-Dependent Influential Billboard Slot
Selection Problem is `NP`-hard. -/
theorem theorem_1_cdibss_npHard : NPHard encCDIBSSInstance CDIBSSDecision :=
  VertexCover_npHard.trans polyTimeReducible_vertexCover_cdibss

/-- **Theorem 1 (strictly positive probabilities, `Th:1`, `main.tex:87, 118-120`)**:
The Context-Dependent Influential Billboard Slot Selection Problem remains `NP`-hard even when
restricted to strictly positive tag-specific influence probabilities `Pr(u, b | c) ∈ (0, 1)`. -/
theorem theorem_1_cdibssPositive_npHard : NPHard encCDIBSSInstance CDIBSSPositiveDecision :=
  VertexCover_npHard.trans polyTimeReducible_vertexCover_cdibssPositive

/-- Non-degenerate yes-instance witness showing `CDIBSSPositiveDecision` (and hence
`CDIBSSDecision`) is inhabited on a concrete multi-user, multi-slot instance. -/
theorem exists_nondegenerate_cdibss_yes_instance :
    ∃ I : CDIBSSInstance,
      2 ≤ I.numUsers ∧ 3 ≤ I.numSlots ∧ 0 < I.k ∧ 0 < I.ℓ ∧
      I ∈ CDIBSSPositiveDecision ∧ I ∈ CDIBSSDecision := by
  let G : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
  let x : VertexCoverInstance := ⟨G, 1⟩
  have hx : x ∈ VertexCover := by
    rw [mem_VertexCover_iff]
    refine ⟨{1}, fun v hv => by simp [x, G, Finset.mem_singleton.mp hv], fun u _ v _ hadj => ?_,
      by simp [x]⟩
    obtain ⟨_, h | h⟩ := Graph.toSimpleGraph_adj.mp hadj
    · simp only [x, G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [x, G, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have husers : 2 ≤ (vertexCoverToCDIBSS x).numUsers := by
    change 2 ≤ (VertexCover.properEdges ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩).length
    decide
  have hslots : 3 ≤ (vertexCoverToCDIBSS x).numSlots := by
    change 3 ≤ (Graph.distinctVertices ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩).length
    decide
  exact ⟨vertexCoverToCDIBSS x, husers, hslots, by simp [vertexCoverToCDIBSS, x],
    by simp [vertexCoverToCDIBSS], (vertexCoverToCDIBSS_mem_positive_iff x).mpr hx,
    (vertexCoverToCDIBSS_mem_iff x).mpr hx⟩

end Papers.arxiv_2401_10601
