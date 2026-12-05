module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arafat Islam, Md. Imtiaz Habib, "Antimagic
   Labeling of Graphs Using Prime Numbers", arXiv:2403.17969 (v1),
   https://arxiv.org/abs/2403.17969. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17969.Defs
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Non-Regular Bipartite Graphs and Ladder Graphs for `arxiv-2403.17969`

Formalizes the non-regular bipartite graph $K_{2,3}$ and the ladder graphs ${}_1 P_2$, ${}_2 P_2$,
and ${}_3 P_2$ under standard Lean axioms from Arafat Islam and Md. Imtiaz Habib, *Antimagic
Labeling of Graphs Using Prime Numbers* (`arXiv:2403.17969v1`).

## Main declarations

- **Non-regular bipartite (`K_{2,3}`)**: `isBipartite_k23`, `degree_completeBipartiteGraph_inl`,
  `degree_completeBipartiteGraph_inr`, `not_exists_isRegularOfDegree_completeBipartite`,
  `not_exists_isRegularOfDegree_k23`, `k23ArbitraryCollisionLabeling`,
  `k23ArbitraryCollision_not_antimagic`,
  `exists_nonregular_bipartite_consecutivePrime_not_antimagic`, `fig12K23ValidLabeling`,
  `isConsecutivePrimeAntimagic_k23`.
- **Ladder graphs (`{}_k P_2 = P_k \square P_2`)**: `ladderGraph`, `ladderGraphOneIsoK2`,
  `not_isPrimeAntimagic_ladderGraph_one`, `ladderGraphTwoIsoCycleFour`,
  `isConsecutivePrimeAntimagicLabeling_of_isConsecutivePrimeEdgeLabeling_ladderGraph_two`,
  `ladderGraphTwoOddPrimesLabeling`, `ladderGraphTwo_oddPrimes_collision`,
  `fig14LadderTwoValidLabeling`, `isConsecutivePrimeAntimagic_ladderGraph_two`,
  `fig15LadderThreeLeftCollision`, `fig15LadderThreeRightValid`,
  `isPrimeAntimagic_ladderGraph_three`, `ladderGraphThreeConsecutiveLabeling`,
  `isConsecutivePrimeAntimagic_ladderGraph_three`.

## Source correspondence

- `template.tex` (`arXiv:2403.17969v1`, §7, `template.tex:498`):
  - Figure 12 (`fig_11.1_cbipartite.png`): `fig12K23ValidLabeling` and
    `isConsecutivePrimeAntimagic_k23` on $K_{2,3}$; `k23ArbitraryCollisionLabeling` refutes §7's
    arbitrary-order claim.
  - Figure 14 (`fig_12.1_ladder.png`): ${}_1 P_2 \simeq K_2$
    (`not_isPrimeAntimagic_ladderGraph_one`) and ${}_2 P_2 \simeq C_4$
    (`isConsecutivePrimeAntimagicLabeling_of_isConsecutivePrimeEdgeLabeling_ladderGraph_two`,
    `ladderGraphTwo_oddPrimes_collision`, `fig14LadderTwoValidLabeling`).
  - Figure 15 (`fig_12.2_ladder.png`): ${}_3 P_2$ (`fig15LadderThreeLeftCollision`,
    `fig15LadderThreeRightValid`, `isConsecutivePrimeAntimagic_ladderGraph_three`).
  - See `README.md` (`## Formalization Notes`, §6) for details on the §7 arbitrary-order bipartite
    counterexample (`k23ArbitraryCollision_not_antimagic`), ladder threshold clarifications, and
    Figure 15's prime set.
-/

public section

namespace Papers.arxiv_2403_17969

/-! ### 0. Small Primes and Finite Concrete-Graph Verification Helpers -/

section Helpers

private lemma nthPrime_eq_of_count {i p : ℕ} (hc : Nat.count Nat.Prime p = i) (hp : p.Prime) :
    nthPrime i = p := by
  rw [nthPrime_def, ← hc]; exact Nat.nth_count hp

private def first8Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private lemma nthPrime_eq_first8 {i : ℕ} (hi : i < 8) :
    nthPrime i = first8Primes[i]'(by simp [first8Primes]; omega) := by
  interval_cases i <;>
    simp only [first8Primes, List.getElem_cons_zero, List.getElem_cons_succ] <;>
    exact nthPrime_eq_of_count (by decide) (by decide)

@[instance_reducible]
private def decAdjCompleteBipartite (m n : ℕ) :
    DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj :=
  fun u v ↦ decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) (by simp)

private def edgeLabelOrZero {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (a b : V) : ℕ :=
  if h : G.Adj a b then f ⟨s(a, b), G.mem_edgeSet.mpr h⟩ else 0

private lemma edgeLabelOrZero_eq {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) {a b : V} (hab : G.Adj a b) :
    edgeLabelOrZero f a b = f ⟨s(a, b), G.mem_edgeSet.mpr hab⟩ := by
  simp [edgeLabelOrZero, hab]

private lemma mem_edgeSet_iff_mem_symEdges {V : Type*} {G : SimpleGraph V}
    {edges : List (V × V)} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2)) (e : Sym2 V) :
    e ∈ G.edgeSet ↔ e ∈ edges.map fun p ↦ s(p.1, p.2) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet]
    refine ⟨hCover a b, fun hm ↦ ?_⟩
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    rcases Sym2.eq_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hAdj p hp
    · exact (hAdj p hp).symm

private lemma ncard_edgeSet_eq_length {V : Type*} {G : SimpleGraph V}
    {edges : List (V × V)} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hNodup : (edges.map fun p ↦ s(p.1, p.2)).Nodup)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2)) :
    G.edgeSet.ncard = edges.length := by
  classical
  have hset : G.edgeSet = ((edges.map fun p ↦ s(p.1, p.2)).toFinset : Set (Sym2 V)) := by
    ext e; rw [Finset.mem_coe, List.mem_toFinset]; exact mem_edgeSet_iff_mem_symEdges hAdj hCover e
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hNodup, List.length_map]

private lemma injective_of_edges {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {edges : List (V × V)} {f : G.EdgeLabeling ℕ} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2))
    (hInjL : (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2).Nodup) :
    Function.Injective f := by
  intro e₁ e₂ heq
  have hm : ∀ e : G.edgeSet, e.1 ∈ edges.map fun p ↦ s(p.1, p.2) := fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b => exact hCover a b (G.mem_edgeSet.mp hs)
  obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp (hm e₁)
  obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp (hm e₂)
  simp only [List.length_map] at hi₁ hi₂
  simp only [List.getElem_map] at h1 h2
  have hl : ∀ (i : ℕ) (hi : i < edges.length) (e : G.edgeSet),
      s(edges[i].1, edges[i].2) = e.1 → edgeLabelOrZero f edges[i].1 edges[i].2 = f e := by
    intro i hi e hse
    rw [edgeLabelOrZero_eq f (hAdj _ (List.getElem_mem hi))]
    congr 1; exact Subtype.ext hse
  have heq' : (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2)[i₁]'(by simpa) =
      (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2)[i₂]'(by simpa) := by
    simp only [List.getElem_map, hl i₁ hi₁ e₁ h1, hl i₂ hi₂ e₂ h2, heq]
  have hi_eq : i₁ = i₂ := hInjL.getElem_inj_iff.mp heq'
  apply Subtype.ext; rw [← h1, ← h2]; subst hi_eq; rfl

private lemma isPrimeEdgeLabeling_of_edges {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {edges : List (V × V)} {f : G.EdgeLabeling ℕ} (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2))
    (hPrimes : ∀ p ∈ edges, (edgeLabelOrZero f p.1 p.2).Prime)
    (hInjL : (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2).Nodup) :
    IsPrimeEdgeLabeling G f := by
  rw [isPrimeEdgeLabeling_iff]
  refine ⟨fun e ↦ ?_, injective_of_edges hAdj hCover hInjL⟩
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((mem_edgeSet_iff_mem_symEdges hAdj hCover e.1).mp e.2)
  have he : e = ⟨s(p.1, p.2), G.mem_edgeSet.mpr (hAdj p hp)⟩ := Subtype.ext hpe.symm
  rw [he, ← edgeLabelOrZero_eq f (hAdj p hp)]; exact hPrimes p hp

private lemma isConsecutivePrimeEdgeLabeling_of_edges {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {edges : List (V × V)} {f : G.EdgeLabeling ℕ} (hlen : edges.length ≤ 8)
    (hAdj : ∀ p ∈ edges, G.Adj p.1 p.2) (hNodup : (edges.map fun p ↦ s(p.1, p.2)).Nodup)
    (hCover : ∀ a b : V, G.Adj a b → s(a, b) ∈ edges.map fun p ↦ s(p.1, p.2))
    (hInjL : (edges.map fun p ↦ edgeLabelOrZero f p.1 p.2).Nodup)
    (hMaps : ∀ p ∈ edges, edgeLabelOrZero f p.1 p.2 ∈ first8Primes.take edges.length)
    (hSurj : ∀ q ∈ first8Primes.take edges.length,
      q ∈ edges.map fun p ↦ edgeLabelOrZero f p.1 p.2) :
    IsConsecutivePrimeEdgeLabeling G f := by
  have htake_len : (first8Primes.take edges.length).length = edges.length := by
    rw [List.length_take, show first8Primes.length = 8 from rfl]; exact Nat.min_eq_left hlen
  rw [isConsecutivePrimeEdgeLabeling_iff, ncard_edgeSet_eq_length hAdj hNodup hCover]
  refine ⟨fun e _ ↦ ?_, (injective_of_edges hAdj hCover hInjL).injOn, fun q hq ↦ ?_⟩
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((mem_edgeSet_iff_mem_symEdges hAdj hCover e.1).mp e.2)
    have he : e = ⟨s(p.1, p.2), G.mem_edgeSet.mpr (hAdj p hp)⟩ := Subtype.ext hpe.symm
    have hmem : f e ∈ first8Primes.take edges.length := by
      rw [he, ← edgeLabelOrZero_eq f (hAdj p hp)]; exact hMaps p hp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hilt : i < edges.length := htake_len ▸ hi
    refine ⟨i, hilt, ?_⟩
    rw [nthPrime_eq_first8 (by omega), ← List.getElem_take (j := edges.length) (i := i)
      (h := hi), hget]
  · obtain ⟨i, hi, rfl⟩ := hq
    have hilt : i < (first8Primes.take edges.length).length := htake_len.symm ▸ hi
    have hmem_take : nthPrime i ∈ first8Primes.take edges.length := by
      rw [nthPrime_eq_first8 (by omega)]
      have hget := List.getElem_mem hilt; rwa [List.getElem_take] at hget
    obtain ⟨p, hp, hwp⟩ := List.mem_map.mp (hSurj _ hmem_take)
    refine ⟨⟨s(p.1, p.2), G.mem_edgeSet.mpr (hAdj p hp)⟩, Set.mem_univ _, ?_⟩
    rw [← edgeLabelOrZero_eq f (hAdj p hp), hwp]

private def vertWeightSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : G.EdgeLabeling ℕ) (v : V) : ℕ :=
  ∑ u : V, edgeLabelOrZero f v u

private lemma inducedWeight_eq_vertWeightSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Finite G.edgeSet]
    (f : G.EdgeLabeling ℕ) (v : V) :
    G.inducedWeight f v = vertWeightSum G f v := by
  classical
  have _ : Fintype (G.neighborSet v) := Fintype.ofFinite _
  rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
  have hsum1 : ∑ u ∈ (G.neighborFinset v).attach,
      f ⟨s(v, u.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2)⟩ =
      ∑ u ∈ (G.neighborFinset v).attach, edgeLabelOrZero f v u.1 :=
    Finset.sum_congr rfl fun u _ ↦
      (edgeLabelOrZero_eq f ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2)).symm
  rw [hsum1, Finset.sum_attach (G.neighborFinset v) (fun u ↦ edgeLabelOrZero f v u)]
  rw [show G.neighborFinset v = Finset.univ.filter (fun u ↦ G.Adj v u) from by
    ext u; simp [SimpleGraph.mem_neighborFinset]]
  rw [Finset.sum_filter, vertWeightSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : G.Adj v u <;> simp [h, edgeLabelOrZero]

end Helpers

/-! ### 1. Non-Regular Bipartite Graphs (`K_{2,3}`) -/

section NonRegularBipartite

/-- The complete bipartite graph `K_{2,3}` is bipartite. -/
theorem isBipartite_k23 : (completeBipartiteGraph (Fin 2) (Fin 3)).IsBipartite :=
  SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3)

/-- Every left vertex in a finite complete bipartite graph `completeBipartiteGraph V W` has
degree `Fintype.card W`. -/
theorem degree_completeBipartiteGraph_inl {V W : Type*} (v : V) [Fintype W]
    [(completeBipartiteGraph V W).LocallyFinite] :
    (completeBipartiteGraph V W).degree (.inl v) = Fintype.card W := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have e : (completeBipartiteGraph V W).neighborSet (.inl v) ≃ W :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | .inr w, _ => w
      invFun := fun w ↦ ⟨.inr w, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl => simp at hx | inr => rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e

/-- Every right vertex in a finite complete bipartite graph `completeBipartiteGraph V W` has
degree `Fintype.card V`. -/
theorem degree_completeBipartiteGraph_inr {V W : Type*} (w : W) [Fintype V]
    [(completeBipartiteGraph V W).LocallyFinite] :
    (completeBipartiteGraph V W).degree (.inr w) = Fintype.card V := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have e : (completeBipartiteGraph V W).neighborSet (.inr w) ≃ V :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | .inl v, _ => v
      invFun := fun v ↦ ⟨.inl v, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl => rfl | inr => simp at hx
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr e

/-- Any complete bipartite graph with nonempty parts of unequal cardinalities is not regular. -/
theorem not_exists_isRegularOfDegree_completeBipartite {V W : Type*} [Nonempty V] [Nonempty W]
    [Fintype V] [Fintype W] (hne : Fintype.card V ≠ Fintype.card W)
    [(completeBipartiteGraph V W).LocallyFinite] :
    ¬ ∃ d, (completeBipartiteGraph V W).IsRegularOfDegree d := by
  rintro ⟨d, hd⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have h1 := hd (.inl v₀); have h2 := hd (.inr w₀)
  rw [degree_completeBipartiteGraph_inl] at h1; rw [degree_completeBipartiteGraph_inr] at h2
  exact hne (h2.trans h1.symm)

/-- The complete bipartite graph `K_{2,3}` is not regular of any degree. -/
theorem not_exists_isRegularOfDegree_k23
    (inst : (completeBipartiteGraph (Fin 2) (Fin 3)).LocallyFinite) :
    ¬ ∃ d, @SimpleGraph.IsRegularOfDegree _ (completeBipartiteGraph (Fin 2) (Fin 3)) inst d :=
  @not_exists_isRegularOfDegree_completeBipartite (Fin 2) (Fin 3) _ _ _ _ (by decide) inst

private def k23Edges : List ((Fin 2 ⊕ Fin 3) × (Fin 2 ⊕ Fin 3)) :=
  [ (.inl 0, .inr 0), (.inl 0, .inr 1), (.inl 0, .inr 2),
    (.inl 1, .inr 0), (.inl 1, .inr 1), (.inl 1, .inr 2) ]

/-- Arbitrary-order consecutive-prime edge labeling on `K_{2,3}` using `{2, 3, 5, 7, 11, 13}`
that produces equal vertex weight `18` at `.inl 0` and `.inr 2`. -/
def k23ArbitraryCollisionLabeling : (completeBipartiteGraph (Fin 2) (Fin 3)).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
    else if e.1 = s(.inl 0, .inr 2) then 13 else if e.1 = s(.inl 1, .inr 0) then 7
    else if e.1 = s(.inl 1, .inr 1) then 11 else if e.1 = s(.inl 1, .inr 2) then 5 else 0

lemma k23ArbitraryCollisionLabeling_def :
    k23ArbitraryCollisionLabeling = fun e ↦
      if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
      else if e.1 = s(.inl 0, .inr 2) then 13 else if e.1 = s(.inl 1, .inr 0) then 7
      else if e.1 = s(.inl 1, .inr 1) then 11 else if e.1 = s(.inl 1, .inr 2) then 5 else 0 := by
  unfold k23ArbitraryCollisionLabeling; rfl

@[simp]
lemma k23ArbitraryCollisionLabeling_apply (e : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet) :
    k23ArbitraryCollisionLabeling e =
      if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
      else if e.1 = s(.inl 0, .inr 2) then 13 else if e.1 = s(.inl 1, .inr 0) then 7
      else if e.1 = s(.inl 1, .inr 1) then 11 else if e.1 = s(.inl 1, .inr 2) then 5 else 0 := by
  unfold k23ArbitraryCollisionLabeling; rfl

/-- `k23ArbitraryCollisionLabeling` is a consecutive-prime edge labeling of `K_{2,3}`. -/
theorem k23ArbitraryCollisionLabeling_isConsecutivePrimeEdgeLabeling :
    IsConsecutivePrimeEdgeLabeling (completeBipartiteGraph (Fin 2) (Fin 3))
      k23ArbitraryCollisionLabeling := by
  let _ := decAdjCompleteBipartite 2 3
  exact isConsecutivePrimeEdgeLabeling_of_edges (edges := k23Edges)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- In `k23ArbitraryCollisionLabeling`, vertices `.inl 0` and `.inr 2` both receive weight `18`. -/
theorem k23ArbitraryCollision_inducedWeight_eq :
    (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight k23ArbitraryCollisionLabeling
        (.inl 0) = 18 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight k23ArbitraryCollisionLabeling
        (.inr 2) = 18 := by
  let _ := decAdjCompleteBipartite 2 3; simp_rw [inducedWeight_eq_vertWeightSum]; decide

/-- `k23ArbitraryCollisionLabeling` is not prime antimagic. -/
theorem k23ArbitraryCollision_not_antimagic :
    ¬ IsPrimeAntimagicLabeling (completeBipartiteGraph (Fin 2) (Fin 3))
      k23ArbitraryCollisionLabeling := fun h ↦
  have ⟨h0, h2⟩ := k23ArbitraryCollision_inducedWeight_eq
  absurd (h.injective_inducedWeight (h0.trans h2.symm)) (by decide)

/-- Counterexample showing that a non-regular bipartite graph (`K_{2,3}`) can admit a
consecutive-prime edge labeling that is not prime antimagic. -/
theorem exists_nonregular_bipartite_consecutivePrime_not_antimagic :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsBipartite ∧
      (∀ inst : (completeBipartiteGraph (Fin 2) (Fin 3)).LocallyFinite,
        ¬ ∃ d, @SimpleGraph.IsRegularOfDegree _ (completeBipartiteGraph (Fin 2) (Fin 3))
          inst d) ∧
      ∃ f : (completeBipartiteGraph (Fin 2) (Fin 3)).EdgeLabeling ℕ,
        IsConsecutivePrimeEdgeLabeling (completeBipartiteGraph (Fin 2) (Fin 3)) f ∧
          ¬ IsPrimeAntimagicLabeling (completeBipartiteGraph (Fin 2) (Fin 3)) f :=
  ⟨isBipartite_k23, not_exists_isRegularOfDegree_k23, k23ArbitraryCollisionLabeling,
    k23ArbitraryCollisionLabeling_isConsecutivePrimeEdgeLabeling,
    k23ArbitraryCollision_not_antimagic⟩

/-- Valid consecutive-prime antimagic labeling of `K_{2,3}`, assigning `2, 3, 5` to the edges
incident to `.inl 0` and `7, 11, 13` to those incident to `.inl 1`. -/
def fig12K23ValidLabeling : (completeBipartiteGraph (Fin 2) (Fin 3)).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
    else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
    else if e.1 = s(.inl 1, .inr 1) then 11 else if e.1 = s(.inl 1, .inr 2) then 13 else 0

lemma fig12K23ValidLabeling_def :
    fig12K23ValidLabeling = fun e ↦
      if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
      else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
      else if e.1 = s(.inl 1, .inr 1) then 11 else if e.1 = s(.inl 1, .inr 2) then 13 else 0 := by
  unfold fig12K23ValidLabeling; rfl

@[simp]
lemma fig12K23ValidLabeling_apply (e : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet) :
    fig12K23ValidLabeling e =
      if e.1 = s(.inl 0, .inr 0) then 2 else if e.1 = s(.inl 0, .inr 1) then 3
      else if e.1 = s(.inl 0, .inr 2) then 5 else if e.1 = s(.inl 1, .inr 0) then 7
      else if e.1 = s(.inl 1, .inr 1) then 11 else if e.1 = s(.inl 1, .inr 2) then 13 else 0 := by
  unfold fig12K23ValidLabeling; rfl

/-- Exact induced vertex weights (`10, 31, 9, 14, 18`) for `fig12K23ValidLabeling`. -/
theorem fig12K23ValidLabeling_weights :
    (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight fig12K23ValidLabeling (.inl 0) = 10 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight fig12K23ValidLabeling (.inl 1) = 31 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight fig12K23ValidLabeling (.inr 0) = 9 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight fig12K23ValidLabeling (.inr 1) = 14 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).inducedWeight fig12K23ValidLabeling (.inr 2) =
        18 := by
  let _ := decAdjCompleteBipartite 2 3; simp_rw [inducedWeight_eq_vertWeightSum]; decide

/-- `fig12K23ValidLabeling` is a consecutive-prime antimagic labeling of `K_{2,3}`. -/
theorem fig12K23ValidLabeling_isConsecutivePrimeAntimagicLabeling :
    IsConsecutivePrimeAntimagicLabeling (completeBipartiteGraph (Fin 2) (Fin 3))
      fig12K23ValidLabeling := by
  let _ := decAdjCompleteBipartite 2 3
  refine isConsecutivePrimeAntimagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ ?_⟩
  · exact isConsecutivePrimeEdgeLabeling_of_edges (edges := k23Edges)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp_rw [inducedWeight_eq_vertWeightSum] at huv; revert u v huv; decide

/-- `K_{2,3}` is consecutive-prime antimagic. -/
theorem isConsecutivePrimeAntimagic_k23 :
    IsConsecutivePrimeAntimagic (completeBipartiteGraph (Fin 2) (Fin 3)) :=
  isConsecutivePrimeAntimagic_iff.mpr
    ⟨fig12K23ValidLabeling, fig12K23ValidLabeling_isConsecutivePrimeAntimagicLabeling⟩

end NonRegularBipartite

/-! ### 2. Ladder Graphs (`{}_k P_2 = P_k \square P_2`) -/

section LadderGraphs

/-- The ladder graph `{}_k P_2` defined as the Cartesian box product `P_k □ P_2`. -/
def ladderGraph (k : ℕ) : SimpleGraph (Fin k × Fin 2) :=
  SimpleGraph.pathGraph k □ SimpleGraph.pathGraph 2

lemma ladderGraph_def (k : ℕ) :
    ladderGraph k = SimpleGraph.pathGraph k □ SimpleGraph.pathGraph 2 := by
  unfold ladderGraph; rfl

@[simp]
lemma ladderGraph_adj {k : ℕ} {x y : Fin k × Fin 2} :
    (ladderGraph k).Adj x y ↔
      ((SimpleGraph.pathGraph k).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((SimpleGraph.pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1) := by
  rw [ladderGraph_def, SimpleGraph.boxProd_adj]

/-- Decidable adjacency instance for the ladder graph `ladderGraph k`. -/
instance instDecidableRelLadderGraphAdj (k : ℕ) : DecidableRel (ladderGraph k).Adj :=
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.pathGraph k).Adj x.1 y.1 ∧ x.2 = y.2 ∨
      (SimpleGraph.pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1)
    ladderGraph_adj.symm

/-- Graph isomorphism `{}_1 P_2 ≃g K_2`. -/
def ladderGraphOneIsoK2 : ladderGraph 1 ≃g SimpleGraph.completeGraph (Fin 2) where
  toFun := Prod.snd
  invFun j := (0, j)
  left_inv x := by rcases x with ⟨a, b⟩; fin_cases a; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    fin_cases a; fin_cases c; (fin_cases b <;> fin_cases d <;> decide)

@[simp]
lemma ladderGraphOneIsoK2_apply (x : Fin 1 × Fin 2) : ladderGraphOneIsoK2 x = x.2 := by
  unfold ladderGraphOneIsoK2; rfl

@[simp]
lemma ladderGraphOneIsoK2_symm_apply (j : Fin 2) : ladderGraphOneIsoK2.symm j = (0, j) := by
  unfold ladderGraphOneIsoK2; rfl

/-- The 2-vertex ladder graph `{}_1 P_2` admits no prime antimagic labeling. -/
theorem not_isPrimeAntimagic_ladderGraph_one : ¬ IsPrimeAntimagic (ladderGraph 1) := by
  rw [isPrimeAntimagic_iso_iff ladderGraphOneIsoK2]
  exact not_isPrimeAntimagic_completeGraph_fin_two

/-- Graph isomorphism `{}_2 P_2 ≃g C_4`. -/
def ladderGraphTwoIsoCycleFour : ladderGraph 2 ≃g SimpleGraph.cycleGraph 4 where
  toFun x := match x.1, x.2 with
    | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨1, _⟩, ⟨0, _⟩ => 3
  invFun i := match i with
    | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, 1) | ⟨3, _⟩ => (1, 0)
  left_inv x := by rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; interval_cases a <;> interval_cases b <;> rfl
  right_inv i := by rcases i with ⟨n, hn⟩; interval_cases n <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide

@[simp]
lemma ladderGraphTwoIsoCycleFour_apply_zero_zero :
    ladderGraphTwoIsoCycleFour (0, 0) = 0 := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_apply_zero_one :
    ladderGraphTwoIsoCycleFour (0, 1) = 1 := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_apply_one_zero :
    ladderGraphTwoIsoCycleFour (1, 0) = 3 := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_apply_one_one :
    ladderGraphTwoIsoCycleFour (1, 1) = 2 := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_symm_apply_zero :
    ladderGraphTwoIsoCycleFour.symm 0 = (0, 0) := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_symm_apply_one :
    ladderGraphTwoIsoCycleFour.symm 1 = (0, 1) := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_symm_apply_two :
    ladderGraphTwoIsoCycleFour.symm 2 = (1, 1) := by unfold ladderGraphTwoIsoCycleFour; rfl

@[simp]
lemma ladderGraphTwoIsoCycleFour_symm_apply_three :
    ladderGraphTwoIsoCycleFour.symm 3 = (1, 0) := by unfold ladderGraphTwoIsoCycleFour; rfl

private def ladder2Edges : List ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  [((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 1), (1, 1)), ((1, 0), (1, 1))]

private lemma ladderGraph_two_inducedWeight_formulas (f : (ladderGraph 2).EdgeLabeling ℕ) :
    let e01 : (ladderGraph 2).edgeSet := ⟨s((0, 0), (0, 1)), by decide⟩
    let e10 : (ladderGraph 2).edgeSet := ⟨s((0, 0), (1, 0)), by decide⟩
    let e31 : (ladderGraph 2).edgeSet := ⟨s((0, 1), (1, 1)), by decide⟩
    let e23 : (ladderGraph 2).edgeSet := ⟨s((1, 0), (1, 1)), by decide⟩
    (ladderGraph 2).inducedWeight f (0, 0) = f e01 + f e10 ∧
      (ladderGraph 2).inducedWeight f (0, 1) = f e01 + f e31 ∧
      (ladderGraph 2).inducedWeight f (1, 0) = f e10 + f e23 ∧
      (ladderGraph 2).inducedWeight f (1, 1) = f e31 + f e23 := by
  dsimp only
  simp_rw [inducedWeight_eq_vertWeightSum, vertWeightSum, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hzero {u v : Fin 2 × Fin 2} (h : ¬ (ladderGraph 2).Adj u v) :
      edgeLabelOrZero f u v = 0 := by
    rw [edgeLabelOrZero, dite_eq_right_iff]; exact fun h' ↦ False.elim (h h')
  have hswap : ∀ {u v : Fin 2 × Fin 2} (huv : (ladderGraph 2).Adj u v)
      (hvu : (ladderGraph 2).Adj v u),
      f ⟨s(u, v), (ladderGraph 2).mem_edgeSet.mpr huv⟩ =
        f ⟨s(v, u), (ladderGraph 2).mem_edgeSet.mpr hvu⟩ := fun _ _ ↦
    congrArg f (Subtype.ext Sym2.eq_swap)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hzero (v := (0, 0)) (by decide), hzero (v := (1, 1)) (by decide),
      edgeLabelOrZero_eq f (a := (0, 0)) (b := (0, 1)) (by decide),
      edgeLabelOrZero_eq f (a := (0, 0)) (b := (1, 0)) (by decide)]
    ring
  · rw [hzero (v := (0, 1)) (by decide), hzero (v := (1, 0)) (by decide),
      edgeLabelOrZero_eq f (a := (0, 1)) (b := (0, 0)) (by decide),
      edgeLabelOrZero_eq f (a := (0, 1)) (b := (1, 1)) (by decide),
      hswap (u := (0, 1)) (v := (0, 0)) (by decide) (by decide)]
    ring
  · rw [hzero (v := (1, 0)) (by decide), hzero (v := (0, 1)) (by decide),
      edgeLabelOrZero_eq f (a := (1, 0)) (b := (0, 0)) (by decide),
      edgeLabelOrZero_eq f (a := (1, 0)) (b := (1, 1)) (by decide),
      hswap (u := (1, 0)) (v := (0, 0)) (by decide) (by decide)]
    ring
  · rw [hzero (v := (0, 0)) (by decide), hzero (v := (1, 1)) (by decide),
      edgeLabelOrZero_eq f (a := (1, 1)) (b := (0, 1)) (by decide),
      edgeLabelOrZero_eq f (a := (1, 1)) (b := (1, 0)) (by decide),
      hswap (u := (1, 1)) (v := (0, 1)) (by decide) (by decide),
      hswap (u := (1, 1)) (v := (1, 0)) (by decide) (by decide)]
    ring

/-- Every consecutive-prime edge labeling of `{}_2 P_2` (using `{2, 3, 5, 7}`) is
consecutive-prime antimagic, since adjacent vertices differ on their non-shared edge while
opposite vertices partition `{2, 3, 5, 7}` whose sum `17` is odd. -/
theorem isConsecutivePrimeAntimagicLabeling_of_isConsecutivePrimeEdgeLabeling_ladderGraph_two
    (f : (ladderGraph 2).EdgeLabeling ℕ) (hf : IsConsecutivePrimeEdgeLabeling (ladderGraph 2) f) :
    IsConsecutivePrimeAntimagicLabeling (ladderGraph 2) f := by
  refine isConsecutivePrimeAntimagicLabeling_iff.mpr ⟨hf, fun u v huv ↦ ?_⟩
  have hncard : (ladderGraph 2).edgeSet.ncard = 4 :=
    ncard_edgeSet_eq_length (edges := ladder2Edges) (by decide) (by decide) (by decide)
  have hbij := isConsecutivePrimeEdgeLabeling_iff.mp hf
  rw [hncard] at hbij
  have hinj := hf.isPrimeEdgeLabeling.injective
  let e01 : (ladderGraph 2).edgeSet := ⟨s((0, 0), (0, 1)), by decide⟩
  let e10 : (ladderGraph 2).edgeSet := ⟨s((0, 0), (1, 0)), by decide⟩
  let e31 : (ladderGraph 2).edgeSet := ⟨s((0, 1), (1, 1)), by decide⟩
  let e23 : (ladderGraph 2).edgeSet := ⟨s((1, 0), (1, 1)), by decide⟩
  set a := f e01; set b := f e10; set c := f e31; set d := f e23
  have hab : a ≠ b := hinj.ne (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hac : a ≠ c := hinj.ne (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have had : a ≠ d := hinj.ne (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hbc : b ≠ c := hinj.ne (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hbd : b ≠ d := hinj.ne (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hcd : c ≠ d := hinj.ne (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hmem4 : ∀ e : (ladderGraph 2).edgeSet, f e ∈ ({2, 3, 5, 7} : Finset ℕ) := fun e ↦ by
    obtain ⟨i, hi, hfi⟩ := hbij.mapsTo (Set.mem_univ e)
    have hi4 : i < 4 := hi; interval_cases i <;> simp [← hfi]
  let S : Finset ℕ := {a, b, c, d}
  have hsub : S ⊆ ({2, 3, 5, 7} : Finset ℕ) := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hmem4 _
  have hcardS : S.card = 4 := by
    simp only [S]; rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hsum17 : a + b + c + d = 17 := by
    have hsumS : ∑ x ∈ S, x = a + b + c + d := by
      simp only [S]; rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; omega
    rw [← hsumS, Finset.eq_of_subset_of_card_le hsub (by simp [hcardS])]; decide
  obtain ⟨hw00, hw01, hw10, hw11⟩ := ladderGraph_two_inducedWeight_formulas f
  have hw (i j : Fin 2) : (ladderGraph 2).inducedWeight f (i, j) =
      if i = 0 then (if j = 0 then a + b else a + c)
      else (if j = 0 then b + d else c + d) := by
    fin_cases i <;> fin_cases j <;> first | exact hw00 | exact hw01 | exact hw10 | exact hw11
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rw [hw u1 u2, hw v1 v2] at huv
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
    simp -zeta only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at huv <;>
    first | rfl | omega

/-- Non-consecutive prime edge labeling of `{}_2 P_2` using `{3, 5, 11, 13}` where opposite
vertices `(0, 0)` and `(1, 1)` both have weight `16`. -/
def ladderGraphTwoOddPrimesLabeling : (ladderGraph 2).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s((0, 0), (0, 1)) then 3 else if e.1 = s((0, 0), (1, 0)) then 13
    else if e.1 = s((0, 1), (1, 1)) then 5 else if e.1 = s((1, 0), (1, 1)) then 11 else 0

lemma ladderGraphTwoOddPrimesLabeling_def :
    ladderGraphTwoOddPrimesLabeling = fun e ↦
      if e.1 = s((0, 0), (0, 1)) then 3 else if e.1 = s((0, 0), (1, 0)) then 13
      else if e.1 = s((0, 1), (1, 1)) then 5 else if e.1 = s((1, 0), (1, 1)) then 11 else 0 := by
  unfold ladderGraphTwoOddPrimesLabeling; rfl

@[simp]
lemma ladderGraphTwoOddPrimesLabeling_apply (e : (ladderGraph 2).edgeSet) :
    ladderGraphTwoOddPrimesLabeling e =
      if e.1 = s((0, 0), (0, 1)) then 3 else if e.1 = s((0, 0), (1, 0)) then 13
      else if e.1 = s((0, 1), (1, 1)) then 5 else if e.1 = s((1, 0), (1, 1)) then 11 else 0 := by
  unfold ladderGraphTwoOddPrimesLabeling; rfl

/-- Counterexample showing `{}_2 P_2` fails prime antimagicness under arbitrary (non-consecutive)
distinct primes `{3, 5, 11, 13}` since `3 + 13 = 16 = 5 + 11`. -/
theorem ladderGraphTwo_oddPrimes_collision :
    IsPrimeEdgeLabeling (ladderGraph 2) ladderGraphTwoOddPrimesLabeling ∧
      ¬ IsPrimeAntimagicLabeling (ladderGraph 2) ladderGraphTwoOddPrimesLabeling := by
  refine ⟨isPrimeEdgeLabeling_of_edges (edges := ladder2Edges)
    (by decide) (by decide) (by decide) (by decide), fun h ↦ ?_⟩
  have h00 : (ladderGraph 2).inducedWeight ladderGraphTwoOddPrimesLabeling (0, 0) = 16 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  have h11 : (ladderGraph 2).inducedWeight ladderGraphTwoOddPrimesLabeling (1, 1) = 16 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  exact absurd (h.injective_inducedWeight (h00.trans h11.symm)) (by decide)

/-- Valid consecutive-prime antimagic labeling of `{}_2 P_2`, assigning edges `5, 3, 2, 7` and
vertex weights `12, 8, 9, 5`. -/
def fig14LadderTwoValidLabeling : (ladderGraph 2).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s((0, 0), (0, 1)) then 5 else if e.1 = s((0, 1), (1, 1)) then 3
    else if e.1 = s((1, 0), (1, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 7 else 0

lemma fig14LadderTwoValidLabeling_def :
    fig14LadderTwoValidLabeling = fun e ↦
      if e.1 = s((0, 0), (0, 1)) then 5 else if e.1 = s((0, 1), (1, 1)) then 3
      else if e.1 = s((1, 0), (1, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 7 else 0 := by
  unfold fig14LadderTwoValidLabeling; rfl

@[simp]
lemma fig14LadderTwoValidLabeling_apply (e : (ladderGraph 2).edgeSet) :
    fig14LadderTwoValidLabeling e =
      if e.1 = s((0, 0), (0, 1)) then 5 else if e.1 = s((0, 1), (1, 1)) then 3
      else if e.1 = s((1, 0), (1, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 7 else 0 := by
  unfold fig14LadderTwoValidLabeling; rfl

/-- Exact induced vertex weights (`12, 8, 9, 5`) for `fig14LadderTwoValidLabeling`. -/
theorem fig14LadderTwoValidLabeling_weights :
    (ladderGraph 2).inducedWeight fig14LadderTwoValidLabeling (0, 0) = 12 ∧
      (ladderGraph 2).inducedWeight fig14LadderTwoValidLabeling (0, 1) = 8 ∧
      (ladderGraph 2).inducedWeight fig14LadderTwoValidLabeling (1, 0) = 9 ∧
      (ladderGraph 2).inducedWeight fig14LadderTwoValidLabeling (1, 1) = 5 := by
  simp_rw [inducedWeight_eq_vertWeightSum]; decide

/-- `fig14LadderTwoValidLabeling` is a consecutive-prime antimagic labeling of `{}_2 P_2`. -/
theorem fig14LadderTwoValidLabeling_isConsecutivePrimeAntimagicLabeling :
    IsConsecutivePrimeAntimagicLabeling (ladderGraph 2) fig14LadderTwoValidLabeling :=
  isConsecutivePrimeAntimagicLabeling_of_isConsecutivePrimeEdgeLabeling_ladderGraph_two
    fig14LadderTwoValidLabeling
    (isConsecutivePrimeEdgeLabeling_of_edges (edges := ladder2Edges)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- `{}_2 P_2` is consecutive-prime antimagic. -/
theorem isConsecutivePrimeAntimagic_ladderGraph_two :
    IsConsecutivePrimeAntimagic (ladderGraph 2) :=
  isConsecutivePrimeAntimagic_iff.mpr
    ⟨fig14LadderTwoValidLabeling, fig14LadderTwoValidLabeling_isConsecutivePrimeAntimagicLabeling⟩

private def ladder3Edges : List ((Fin 3 × Fin 2) × (Fin 3 × Fin 2)) :=
  [ ((0, 0), (0, 1)), ((1, 0), (1, 1)), ((2, 0), (2, 1)),
    ((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 1), (1, 1)), ((1, 1), (2, 1)) ]

/-- Prime edge labeling of `{}_3 P_2` using `{2, 3, 5, 7, 11, 13, 19}` with colliding vertex
weight `18` at `(0, 0)` and `(2, 0)`. -/
def fig15LadderThreeLeftCollision : (ladderGraph 3).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 19
    else if e.1 = s((2, 0), (2, 1)) then 5 else if e.1 = s((0, 0), (1, 0)) then 11
    else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 2
    else if e.1 = s((1, 1), (2, 1)) then 3 else 0

lemma fig15LadderThreeLeftCollision_def :
    fig15LadderThreeLeftCollision = fun e ↦
      if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 19
      else if e.1 = s((2, 0), (2, 1)) then 5 else if e.1 = s((0, 0), (1, 0)) then 11
      else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 2
      else if e.1 = s((1, 1), (2, 1)) then 3 else 0 := by
  unfold fig15LadderThreeLeftCollision; rfl

@[simp]
lemma fig15LadderThreeLeftCollision_apply (e : (ladderGraph 3).edgeSet) :
    fig15LadderThreeLeftCollision e =
      if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 19
      else if e.1 = s((2, 0), (2, 1)) then 5 else if e.1 = s((0, 0), (1, 0)) then 11
      else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 2
      else if e.1 = s((1, 1), (2, 1)) then 3 else 0 := by
  unfold fig15LadderThreeLeftCollision; rfl

/-- `fig15LadderThreeLeftCollision` is a prime edge labeling of `{}_3 P_2` that fails
antimagicness due to `inducedWeight (0, 0) = 18 = inducedWeight (2, 0)`. -/
theorem fig15LadderThreeLeftCollision_spec :
    IsPrimeEdgeLabeling (ladderGraph 3) fig15LadderThreeLeftCollision ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeLeftCollision (0, 0) = 18 ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeLeftCollision (2, 0) = 18 ∧
      ¬ IsPrimeAntimagicLabeling (ladderGraph 3) fig15LadderThreeLeftCollision := by
  have hprime : IsPrimeEdgeLabeling (ladderGraph 3) fig15LadderThreeLeftCollision :=
    isPrimeEdgeLabeling_of_edges (edges := ladder3Edges)
      (by decide) (by decide) (by decide) (by decide)
  have h00 : (ladderGraph 3).inducedWeight fig15LadderThreeLeftCollision (0, 0) = 18 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  have h20 : (ladderGraph 3).inducedWeight fig15LadderThreeLeftCollision (2, 0) = 18 := by
    rw [inducedWeight_eq_vertWeightSum]; decide
  exact ⟨hprime, h00, h20, fun h ↦ absurd (h.injective_inducedWeight (h00.trans h20.symm))
    (by decide)⟩

/-- Valid prime antimagic labeling of `{}_3 P_2` using `{2, 3, 5, 7, 11, 13, 19}` with vertex
weights `18, 43, 15, 12, 27, 5`. -/
def fig15LadderThreeRightValid : (ladderGraph 3).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 19
    else if e.1 = s((2, 0), (2, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 11
    else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 5
    else if e.1 = s((1, 1), (2, 1)) then 3 else 0

lemma fig15LadderThreeRightValid_def :
    fig15LadderThreeRightValid = fun e ↦
      if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 19
      else if e.1 = s((2, 0), (2, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 11
      else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 5
      else if e.1 = s((1, 1), (2, 1)) then 3 else 0 := by
  unfold fig15LadderThreeRightValid; rfl

@[simp]
lemma fig15LadderThreeRightValid_apply (e : (ladderGraph 3).edgeSet) :
    fig15LadderThreeRightValid e =
      if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 19
      else if e.1 = s((2, 0), (2, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 11
      else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 5
      else if e.1 = s((1, 1), (2, 1)) then 3 else 0 := by
  unfold fig15LadderThreeRightValid; rfl

/-- Exact induced vertex weights (`18, 43, 15, 12, 27, 5`) for `fig15LadderThreeRightValid`. -/
theorem fig15LadderThreeRightValid_weights :
    (ladderGraph 3).inducedWeight fig15LadderThreeRightValid (0, 0) = 18 ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeRightValid (1, 0) = 43 ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeRightValid (2, 0) = 15 ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeRightValid (0, 1) = 12 ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeRightValid (1, 1) = 27 ∧
      (ladderGraph 3).inducedWeight fig15LadderThreeRightValid (2, 1) = 5 := by
  simp_rw [inducedWeight_eq_vertWeightSum]; decide

/-- `fig15LadderThreeRightValid` is a prime antimagic labeling of `{}_3 P_2`. -/
theorem fig15LadderThreeRightValid_isPrimeAntimagicLabeling :
    IsPrimeAntimagicLabeling (ladderGraph 3) fig15LadderThreeRightValid := by
  refine isPrimeAntimagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ ?_⟩
  · exact isPrimeEdgeLabeling_of_edges (edges := ladder3Edges)
      (by decide) (by decide) (by decide) (by decide)
  · simp_rw [inducedWeight_eq_vertWeightSum] at huv; revert u v huv; decide

/-- `{}_3 P_2` is prime antimagic. -/
theorem isPrimeAntimagic_ladderGraph_three : IsPrimeAntimagic (ladderGraph 3) :=
  isPrimeAntimagic_iff.mpr
    ⟨fig15LadderThreeRightValid, fig15LadderThreeRightValid_isPrimeAntimagicLabeling⟩

/-- Consecutive-prime antimagic labeling of `{}_3 P_2` using `{2, 3, 5, 7, 11, 13, 17}` with
vertex weights `18, 41, 15, 12, 25, 5`. -/
def ladderGraphThreeConsecutiveLabeling : (ladderGraph 3).EdgeLabeling ℕ :=
  fun e ↦
    if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 17
    else if e.1 = s((2, 0), (2, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 11
    else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 5
    else if e.1 = s((1, 1), (2, 1)) then 3 else 0

lemma ladderGraphThreeConsecutiveLabeling_def :
    ladderGraphThreeConsecutiveLabeling = fun e ↦
      if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 17
      else if e.1 = s((2, 0), (2, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 11
      else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 5
      else if e.1 = s((1, 1), (2, 1)) then 3 else 0 := by
  unfold ladderGraphThreeConsecutiveLabeling; rfl

@[simp]
lemma ladderGraphThreeConsecutiveLabeling_apply (e : (ladderGraph 3).edgeSet) :
    ladderGraphThreeConsecutiveLabeling e =
      if e.1 = s((0, 0), (0, 1)) then 7 else if e.1 = s((1, 0), (1, 1)) then 17
      else if e.1 = s((2, 0), (2, 1)) then 2 else if e.1 = s((0, 0), (1, 0)) then 11
      else if e.1 = s((1, 0), (2, 0)) then 13 else if e.1 = s((0, 1), (1, 1)) then 5
      else if e.1 = s((1, 1), (2, 1)) then 3 else 0 := by
  unfold ladderGraphThreeConsecutiveLabeling; rfl

/-- Exact induced vertex weights (`18, 41, 15, 12, 25, 5`) for
`ladderGraphThreeConsecutiveLabeling`. -/
theorem ladderGraphThreeConsecutiveLabeling_weights :
    (ladderGraph 3).inducedWeight ladderGraphThreeConsecutiveLabeling (0, 0) = 18 ∧
      (ladderGraph 3).inducedWeight ladderGraphThreeConsecutiveLabeling (1, 0) = 41 ∧
      (ladderGraph 3).inducedWeight ladderGraphThreeConsecutiveLabeling (2, 0) = 15 ∧
      (ladderGraph 3).inducedWeight ladderGraphThreeConsecutiveLabeling (0, 1) = 12 ∧
      (ladderGraph 3).inducedWeight ladderGraphThreeConsecutiveLabeling (1, 1) = 25 ∧
      (ladderGraph 3).inducedWeight ladderGraphThreeConsecutiveLabeling (2, 1) = 5 := by
  simp_rw [inducedWeight_eq_vertWeightSum]; decide

/-- `{}_3 P_2` is consecutive-prime antimagic (using `{2, 3, 5, 7, 11, 13, 17}`). -/
theorem isConsecutivePrimeAntimagic_ladderGraph_three :
    IsConsecutivePrimeAntimagic (ladderGraph 3) := by
  rw [isConsecutivePrimeAntimagic_iff]
  refine ⟨ladderGraphThreeConsecutiveLabeling,
    isConsecutivePrimeAntimagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ ?_⟩⟩
  · exact isConsecutivePrimeEdgeLabeling_of_edges (edges := ladder3Edges)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp_rw [inducedWeight_eq_vertWeightSum] at huv; revert u v huv; decide

end LadderGraphs

end Papers.arxiv_2403_17969
