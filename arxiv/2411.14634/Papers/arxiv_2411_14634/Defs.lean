module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayok Chakravarty, Dhruv Mubayi, "Combining
   the theorems of Tur\'an and de Bruijn-Erd\H os", arXiv:2411.14634,
   https://arxiv.org/abs/2411.14634. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for $s$-Covers and Uncovered-Pair Graphs

This module defines $s$-covers of a finite set $X$ (linear hypergraphs in which every $s$-subset
of $X$ contains a pair covered by some hyperedge), vertex degrees and neighborhoods in a line
family, trace restrictions onto subsets $Q \subseteq X$, and the uncovered-pair graph on $X$.

## Main declarations
* `Papers.arxiv_2411_14634.IsSCover`: the $s$-cover predicate on a finite family `L` of subsets
  of `X`.
* `Papers.arxiv_2411_14634.lineNbhd` and `Papers.arxiv_2411_14634.lineDegree`: the set and
  count of lines in `L` containing a given point.
* `Papers.arxiv_2411_14634.uncoveredGraph`: the simple graph on `X` of pairs not covered by any
  line in `L`, proved to be `s`-clique-free.
* `Papers.arxiv_2411_14634.sum_choose_two_ge`: lower bound on $\sum_{A \in \mathcal{L}}
  \binom{|A|}{2}$ via Turán's theorem.
* `Papers.arxiv_2411_14634.restrictCover`: trace restriction of `L` to a subset `Q ⊆ X`.

## Source correspondence
* Definition 1 (`scover.tex`, lines 86–89): `IsSCover`.
* Uncovered-pair graph (`scover.tex`, line 92): `uncoveredGraph` and `uncoveredGraph_cliqueFree`.
* Notation (`scover.tex`, line 156): `lineNbhd`, `lineDegree`.
* Lemma 1, part 4 (`\label{bounds}`, `scover.tex`, line 204): `sum_choose_two_ge`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_14634

section Basic

variable {V : Type*}

/-- A finite collection `L` of subsets (lines) of `X` is an `s`-cover if every line is a subset
of `X`, any two distinct lines share at most one point, and every `s`-subset `S ⊆ X` contains at
least two points lying in a common line of `L`. -/
def IsSCover [DecidableEq V] (s : ℕ) (X : Finset V) (L : Finset (Finset V)) : Prop :=
  (∀ A ∈ L, A ⊆ X) ∧
  (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) ∧
  (∀ S ⊆ X, S.card = s → ∃ A ∈ L, 2 ≤ (S ∩ A).card)

theorem isSCover_def [DecidableEq V] (s : ℕ) (X : Finset V) (L : Finset (Finset V)) :
    IsSCover s X L ↔
      (∀ A ∈ L, A ⊆ X) ∧
      (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) ∧
      (∀ S ⊆ X, S.card = s → ∃ A ∈ L, 2 ≤ (S ∩ A).card) :=
  Iff.rfl

/-- Two points `x, y` are covered by `L` if some set `A ∈ L` contains both. -/
def IsCoveredPair (L : Finset (Finset V)) (x y : V) : Prop :=
  ∃ A ∈ L, x ∈ A ∧ y ∈ A

@[simp]
theorem isCoveredPair_iff {L : Finset (Finset V)} {x y : V} :
    IsCoveredPair L x y ↔ ∃ A ∈ L, x ∈ A ∧ y ∈ A :=
  Iff.rfl

/-- In a linear family `L`, two distinct points determine at most one line. -/
theorem eq_of_mem_of_mem_of_pairwise_inter_le_one [DecidableEq V] {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset V} (hA : A ∈ L) (hB : B ∈ L)
    {x y : V} (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
    A = B := by
  by_contra hne
  have hsub : ({x, y} : Finset V) ⊆ A ∩ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
    · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
  have hcard : 2 ≤ (A ∩ B).card := by
    calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
      _ ≤ (A ∩ B).card := Finset.card_le_card hsub
  have hle := hlin A hA B hB hne
  omega

/-- Equivalent characterization of `2 ≤ (S ∩ A).card` via two distinct common points. -/
theorem two_le_card_inter_iff [DecidableEq V] {S A : Finset V} :
    2 ≤ (S ∩ A).card ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ A ∧ y ∈ A := by
  have h1 : (2 ≤ (S ∩ A).card) ↔ (1 < (S ∩ A).card) := by omega
  rw [h1, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [Finset.mem_inter] at hx hy
    exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
  · rintro ⟨x, hxS, y, hyS, hxy, hxA, hyA⟩
    exact ⟨x, y, Finset.mem_inter.mpr ⟨hxS, hxA⟩, Finset.mem_inter.mpr ⟨hyS, hyA⟩, hxy⟩

/-- The neighborhood `N(x)` of a point `x` in `L`, consisting of all sets in `L` containing `x`. -/
def lineNbhd [DecidableEq V] (L : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  L.filter fun A ↦ x ∈ A

/-- The degree `d(x)` of a point `x` in `L`, equal to `|N(x)|`. -/
def lineDegree [DecidableEq V] (L : Finset (Finset V)) (x : V) : ℕ :=
  (lineNbhd L x).card

@[simp]
theorem mem_lineNbhd [DecidableEq V] {L : Finset (Finset V)} {x : V} {A : Finset V} :
    A ∈ lineNbhd L x ↔ A ∈ L ∧ x ∈ A := by
  simp [lineNbhd]

theorem lineDegree_def [DecidableEq V] (L : Finset (Finset V)) (x : V) :
    lineDegree L x = (lineNbhd L x).card :=
  rfl

/-- Distinct points on a line `A ∈ L` have disjoint neighborhoods outside `A`. -/
theorem pairwiseDisjoint_lineNbhd_erase [DecidableEq V] {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {A : Finset V} (hA : A ∈ L) :
    (A : Set V).PairwiseDisjoint fun w ↦ (lineNbhd L w).erase A := by
  intro u hu v hv huv
  change Disjoint ((lineNbhd L u).erase A) ((lineNbhd L v).erase A)
  rw [Finset.disjoint_left]
  intro B hBu hBv
  simp only [Finset.mem_erase, mem_lineNbhd] at hBu hBv
  exact hBu.1 (eq_of_mem_of_mem_of_pairwise_inter_le_one hlin hBu.2.1 hA huv
    hBu.2.2 hBv.2.2 hu hv)

/-- The simple graph on `X` whose edges are pairs of distinct vertices not covered by any line
in `L`. -/
def uncoveredGraph (X : Finset V) (L : Finset (Finset V)) : SimpleGraph X where
  Adj u v := u ≠ v ∧ ¬ IsCoveredPair L u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨A, hA, hv, hu⟩ ↦ h.2 ⟨A, hA, hu, hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem uncoveredGraph_adj {X : Finset V} {L : Finset (Finset V)} {u v : X} :
    (uncoveredGraph X L).Adj u v ↔ u ≠ v ∧ ¬ IsCoveredPair L u.1 v.1 :=
  Iff.rfl

/-- If `L` is an `s`-cover of `X`, then the uncovered-pair graph is `K_s`-free. -/
theorem uncoveredGraph_cliqueFree [DecidableEq V] {s : ℕ} {X : Finset V} {L : Finset (Finset V)}
    (hL : IsSCover s X L) : (uncoveredGraph X L).CliqueFree s := by
  intro t ht
  obtain ⟨hcl, hcard⟩ := ht
  let S : Finset V := t.image Subtype.val
  have hSX : S ⊆ X := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
  obtain ⟨A, hAL, hSA⟩ := hL.2.2 S hSX hScard
  obtain ⟨x, hxS, y, hyS, hxy, hxA, hyA⟩ := two_le_card_inter_iff.mp hSA
  rcases Finset.mem_image.mp hxS with ⟨u, hut, rfl⟩
  rcases Finset.mem_image.mp hyS with ⟨v, hvt, rfl⟩
  have huv : u ≠ v := fun h ↦ hxy (congrArg Subtype.val h)
  exact (hcl hut hvt huv).2 ⟨A, hAL, hxA, hyA⟩

/-- Exact edge-pair partition on `X`: every unordered pair of distinct vertices in `X` is either
an edge of `uncoveredGraph X L` or covered by a unique line in `L`. -/
theorem card_choose_two_eq_sum_choose_two_add_edges [DecidableEq V] {X : Finset V}
    {L : Finset (Finset V)} (hsub : ∀ A ∈ L, A ⊆ X)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (decAdj : DecidableRel (uncoveredGraph X L).Adj := by classical infer_instance) :
    X.card.choose 2 =
      (∑ A ∈ L, A.card.choose 2) + (uncoveredGraph X L).edgeFinset.card := by
  let _ := decAdj
  classical
  let allPairs : Finset (Sym2 X) := (⊤ : SimpleGraph X).edgeFinset
  have hall_card : allPairs.card = X.card.choose 2 := by
    simpa [allPairs] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := X)
  let linePairs : Finset V → Finset (Sym2 X) := fun A ↦
    allPairs.filter fun e ↦ ∀ x ∈ e, x.1 ∈ A
  have hline_card : ∀ A ∈ L, (linePairs A).card = A.card.choose 2 := by
    intro A hA
    have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := A)
    rw [Fintype.card_coe] at htop
    rw [← htop, eq_comm]
    let emb : A ↪ X := ⟨fun u ↦ ⟨u.1, hsub A hA u.2⟩, fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : X → V) h)⟩
    refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        simp only [linePairs, allPairs, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨emb.injective.ne he, fun z hz ↦ ?_⟩
        rw [Sym2.mem_map] at hz
        rcases hz with ⟨w, _, rfl⟩
        exact w.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective emb.injective h
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [linePairs, allPairs, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          Sym2.mem_iff] at he
        have huA : u.1 ∈ A := he.2 u (Or.inl rfl)
        have hvA : v.1 ∈ A := he.2 v (Or.inr rfl)
        refine ⟨s(⟨u.1, huA⟩, ⟨v.1, hvA⟩), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset]
          intro h
          exact he.1 (Subtype.ext (congrArg (Subtype.val : A → V) h))
        · rfl
  have hdisj : (L : Set (Finset V)).PairwiseDisjoint linePairs := by
    intro A hA B hB hAB
    change Disjoint (linePairs A) (linePairs B)
    rw [Finset.disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with
    | _ u v =>
      simp only [linePairs, allPairs, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.mem_iff] at heA heB
      have huv : u.1 ≠ v.1 := fun h ↦ heA.1 (Subtype.ext h)
      exact hAB (eq_of_mem_of_mem_of_pairwise_inter_le_one hlin hA hB huv
        (heA.2 u (Or.inl rfl)) (heA.2 v (Or.inr rfl))
        (heB.2 u (Or.inl rfl)) (heB.2 v (Or.inr rfl)))
  have hpart : allPairs = (L.biUnion linePairs) ∪ (uncoveredGraph X L).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [allPairs, linePairs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, Sym2.mem_iff]
      constructor
      · intro huv
        by_cases hcov : IsCoveredPair L u.1 v.1
        · left
          rcases hcov with ⟨A, hA, huA, hvA⟩
          refine ⟨A, hA, ⟨huv, ?_⟩⟩
          rintro z (rfl | rfl) <;> assumption
        · right
          exact ⟨huv, hcov⟩
      · rintro (⟨_, _, huv, _⟩ | ⟨huv, _⟩) <;> exact huv
  have hdisj_uncov : Disjoint (L.biUnion linePairs) (uncoveredGraph X L).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_biUnion, linePairs, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.mem_iff] at he1 he2
      rcases he1 with ⟨A, hA, _, hmem⟩
      exact he2.2 ⟨A, hA, hmem u (Or.inl rfl), hmem v (Or.inr rfl)⟩
  rw [← hall_card, hpart, Finset.card_union_of_disjoint hdisj_uncov,
    Finset.card_biUnion hdisj, Finset.sum_congr rfl hline_card]

/-- **Lemma 1, part 4**: for an `s`-cover `L` on `n` points (`s ≥ 2`),
$$\sum_{A \in \mathcal{L}} \binom{|A|}{2} \ge \frac{n^2}{2(s-1)} - \frac{n}{2}.$$ -/
theorem sum_choose_two_ge [DecidableEq V] {s n : ℕ} (hs : 2 ≤ s) {X : Finset V} (hn : X.card = n)
    {L : Finset (Finset V)} (hL : IsSCover s X L) :
    (n : ℝ) ^ 2 / (2 * ((s : ℝ) - 1)) - (n : ℝ) / 2 ≤
      ∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ) := by
  classical
  have hpart := card_choose_two_eq_sum_choose_two_add_edges hL.1 hL.2.1
  rw [hn] at hpart
  have hcf : (uncoveredGraph X L).CliqueFree ((s - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact uncoveredGraph_cliqueFree hL
  have hedge : (uncoveredGraph X L).edgeFinset.card ≤ SimpleGraph.turanNumber n (s - 1) := by
    simpa [hn] using hcf.card_edgeFinset_le
  have hturan : 2 * (s - 1) * SimpleGraph.turanNumber n (s - 1) ≤ (s - 2) * n ^ 2 := by
    have ht := SimpleGraph.mul_turanNumber_le (n := n) (r := s - 1)
    rwa [Nat.sub_sub] at ht
  have hedge' : 2 * (s - 1) * (uncoveredGraph X L).edgeFinset.card ≤ (s - 2) * n ^ 2 :=
    le_trans (Nat.mul_le_mul_left _ hedge) hturan
  have hpart_real : (n.choose 2 : ℝ) =
      (∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ)) + ((uncoveredGraph X L).edgeFinset.card : ℝ) := by
    exact_mod_cast hpart
  have hchoose_real : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have h2r : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h2r
      exact h2r
  have hturan_real :
      2 * ((s : ℝ) - 1) * ((uncoveredGraph X L).edgeFinset.card : ℝ) ≤
        ((s : ℝ) - 2) * (n : ℝ) ^ 2 := by
    have h1 : ((2 * (s - 1) * (uncoveredGraph X L).edgeFinset.card : ℕ) : ℝ) ≤
        (((s - 2) * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hedge'
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub hs] at h1
    exact h1
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hmul : 2 * ((s : ℝ) - 1) * (n.choose 2 : ℝ) =
      2 * ((s : ℝ) - 1) * (∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ)) +
        2 * ((s : ℝ) - 1) * ((uncoveredGraph X L).edgeFinset.card : ℝ) := by
    rw [hpart_real, mul_add]
  have hlhs : 2 * ((s : ℝ) - 1) * (n.choose 2 : ℝ) = ((s : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    calc 2 * ((s : ℝ) - 1) * (n.choose 2 : ℝ)
        = ((s : ℝ) - 1) * (2 * (n.choose 2 : ℝ)) := by ring
      _ = ((s : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) - 1)) := by rw [hchoose_real]
  have hstep : (n : ℝ) ^ 2 - ((s : ℝ) - 1) * (n : ℝ) ≤
      2 * ((s : ℝ) - 1) * (∑ A ∈ L, ((A.card.choose 2 : ℕ) : ℝ)) := by
    nlinarith
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Trace restriction of a line family `L` to a subset `Q ⊆ X`, retaining intersections of size
at least `2`. -/
def restrictCover [DecidableEq V] (L : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  (L.image fun A ↦ A ∩ Q).filter fun B ↦ 2 ≤ B.card

theorem mem_restrictCover [DecidableEq V] {L : Finset (Finset V)} {Q B : Finset V} :
    B ∈ restrictCover L Q ↔ (∃ A ∈ L, A ∩ Q = B) ∧ 2 ≤ B.card := by
  simp [restrictCover]

/-- On sets `A ∈ L` satisfying `2 ≤ (A ∩ Q).card`, the trace map `A ↦ A ∩ Q` is injective. -/
theorem injOn_inter_of_pairwise_inter_le_one [DecidableEq V] {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) (Q : Finset V) :
    ({A ∈ L | 2 ≤ (A ∩ Q).card} : Set (Finset V)).InjOn fun A ↦ A ∩ Q := by
  intro A hA B hB hEq
  rw [Set.mem_ofPred_eq] at hA hB
  by_contra hne
  have hsub : A ∩ Q ⊆ A ∩ B := by
    intro x hx
    have hxB : x ∈ B ∩ Q := by
      change x ∈ (fun C ↦ C ∩ Q) B
      rw [← hEq]
      exact hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hxB).1⟩
  have hle := (Finset.card_le_card hsub).trans (hlin A hA.1 B hB.1 hne)
  omega

/-- The cardinality of `restrictCover L Q` equals the number of lines in `L` having at least `2`
points in `Q`. -/
theorem restrictCover_card [DecidableEq V] {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) (Q : Finset V) :
    (restrictCover L Q).card = (L.filter fun A ↦ 2 ≤ (A ∩ Q).card).card := by
  have heq : restrictCover L Q = (L.filter fun A ↦ 2 ≤ (A ∩ Q).card).image fun A ↦ A ∩ Q := by
    ext B
    simp only [restrictCover, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, h2⟩
      exact ⟨A, ⟨hA, h2⟩, rfl⟩
    · rintro ⟨A, ⟨hA, h2⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, h2⟩
  rw [heq, Finset.card_image_of_injOn]
  simpa only [Finset.coe_filter] using injOn_inter_of_pairwise_inter_le_one hlin Q

/-- If `D ⊆ L` consists of lines disjoint from `Q`, then
`(restrictCover L Q).card + D.card ≤ L.card`. -/
theorem restrictCover_card_add_le [DecidableEq V] {L D : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    {Q : Finset V} (hDL : D ⊆ L) (hdisj : ∀ A ∈ D, Disjoint A Q) :
    (restrictCover L Q).card + D.card ≤ L.card := by
  rw [restrictCover_card hlin Q]
  have hsub : (L.filter fun A ↦ 2 ≤ (A ∩ Q).card) ∪ D ⊆ L := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact (Finset.mem_filter.mp hA).1
    · exact hDL hA
  have hdisj' : Disjoint (L.filter fun A ↦ 2 ≤ (A ∩ Q).card) D := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have h2 := (Finset.mem_filter.mp hA1).2
    have h0 : A ∩ Q = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj A hA2)
    rw [h0] at h2
    simp at h2
  rw [← Finset.card_union_of_disjoint hdisj']
  exact Finset.card_le_card hsub

/-- If `L` is linear and every `s`-subset of `Q` contains a covered pair, then `restrictCover L Q`
is an `s`-cover of `Q`. -/
theorem isSCover_restrictCover [DecidableEq V] {s : ℕ} {Q : Finset V} {L : Finset (Finset V)}
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hcov : ∀ S ⊆ Q, S.card = s → ∃ A ∈ L, 2 ≤ (S ∩ A).card) :
    IsSCover s Q (restrictCover L Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases (mem_restrictCover.mp hB).1 with ⟨A, _, rfl⟩
    exact Finset.inter_subset_right
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases (mem_restrictCover.mp hB₁).1 with ⟨A₁, hA₁, rfl⟩
    rcases (mem_restrictCover.mp hB₂).1 with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h ↦ hne (by subst h; rfl)
    calc ((A₁ ∩ Q) ∩ (A₂ ∩ Q)).card
        ≤ (A₁ ∩ A₂).card := Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_inter] at hx ⊢
          exact ⟨hx.1.1, hx.2.1⟩
      _ ≤ 1 := hlin A₁ hA₁ A₂ hA₂ hAne
  · intro S hSQ hScard
    obtain ⟨A, hAL, hSA⟩ := hcov S hSQ hScard
    have h2 : 2 ≤ (A ∩ Q).card := by
      calc 2 ≤ (S ∩ A).card := hSA
        _ ≤ (A ∩ Q).card := Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_inter] at hx ⊢
          exact ⟨hx.2, hSQ hx.1⟩
    refine ⟨A ∩ Q, mem_restrictCover.mpr ⟨⟨A, hAL, rfl⟩, h2⟩, ?_⟩
    have heq : S ∩ (A ∩ Q) = S ∩ A := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [heq]
    exact hSA

end Basic

end Papers.arxiv_2411_14634
