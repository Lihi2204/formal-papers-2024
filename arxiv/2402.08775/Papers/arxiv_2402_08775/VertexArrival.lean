module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Vertex-Arrival vs. Edge-Arrival Model Equivalence

This module formalizes the vertex-arrival model and both directions of its competitive-ratio
equivalence with the edge-arrival model described in Section 2 (`main.tex:120-125`) of Thorben
Tröbst and Rajan Udwani, *Almost Tight Bounds for Online Hypergraph Matching* (`arXiv:2402.08775`),
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_08775.VertexArrivalDetAlg`: deterministic online algorithms in the
  vertex-arrival model (`main.tex:121`).
* `Papers.arxiv_2402_08775.IsVertexRankK`: rank-`k` condition on a vertex-arrival instance.
* `Papers.arxiv_2402_08775.IsVertexMatching`: valid offline matching in the vertex-arrival model.
* `Papers.arxiv_2402_08775.optVertexMatchingSize`: offline optimum matching size in the
  vertex-arrival model.
* `Papers.arxiv_2402_08775.IsVertexDetRankCompetitive`: deterministic competitive ratio in the
  rank-`k` vertex-arrival model.
* `Papers.arxiv_2402_08775.VertexArrivalDetAlg.toEdgeArrival`: reduction from vertex-arrival to
  edge-arrival (`main.tex:123`).
* `Papers.arxiv_2402_08775.DetAlg.toVertexArrival`: reduction transforming a rank-`(k + 1)`
  edge-arrival deterministic algorithm on `V ⊕ ℕ` into a rank-`k` vertex-arrival deterministic
  algorithm on `V` (`main.tex:123-125`).

## Main results

* `Papers.arxiv_2402_08775.IsVertexDetRankCompetitive.toEdgeArrival`: any `c`-competitive
  vertex-arrival algorithm yields a `c`-competitive edge-arrival algorithm of the same rank
  (`main.tex:123`).
* `Papers.arxiv_2402_08775.IsDetRankCompetitive.toVertexArrival`: any `c`-competitive
  rank-`(k + 1)` edge-arrival algorithm on `V ⊕ ℕ` yields a `c`-competitive rank-`k`
  vertex-arrival algorithm on `V` (`main.tex:123-125`).
-/

public section

namespace Papers.arxiv_2402_08775

section VertexModel

variable {V : Type*}

/-- A deterministic online algorithm in the vertex-arrival model (`main.tex:121`): at each online
vertex arrival `t`, a list `E_t : List (Finset V)` of incident hyperedges is revealed and the
algorithm irrevocably selects at most one edge (`Option (Finset V)`) from `E_t` disjoint from
all previously matched vertices. -/
@[ext]
structure VertexArrivalDetAlg (V : Type*) where
  /-- Choice rule returning at most one candidate hyperedge for the arriving online vertex. -/
  choose : List (List (Finset V)) → Finset V → List (Finset V) → Option (Finset V)

/-- Admissible vertex-arrival step: keep `some e` iff `e ∈ edges` and `Disjoint matched e`. -/
def vertexOnlineStep [DecidableEq V] (matched : Finset V) (edges : List (Finset V)) :
    Option (Finset V) → Option (Finset V)
  | some e => if e ∈ edges ∧ Disjoint matched e then some e else none
  | none => none

/-- Update matched offline vertices after an admissible vertex-arrival decision. -/
def vertexUpdateMatched [DecidableEq V] (matched : Finset V) : Option (Finset V) → Finset V
  | some e => matched ∪ e
  | none => matched

/-- Execute a vertex-arrival algorithm from `(hist, matched)` on remaining online vertices. -/
def VertexArrivalDetAlg.runChoicesFrom [DecidableEq V] (A : VertexArrivalDetAlg V) :
    List (List (Finset V)) → Finset V → List (List (Finset V)) → List (Option (Finset V))
  | _, _, [] => []
  | hist, matched, edges :: rest =>
    let c := vertexOnlineStep matched edges (A.choose hist matched edges)
    c :: A.runChoicesFrom (hist ++ [edges]) (vertexUpdateMatched matched c) rest

/-- Run a vertex-arrival algorithm on a sequence of online vertex arrivals. -/
def VertexArrivalDetAlg.runChoices [DecidableEq V] (A : VertexArrivalDetAlg V)
    (vArrivals : List (List (Finset V))) : List (Option (Finset V)) :=
  A.runChoicesFrom [] ∅ vArrivals

/-- Convert a vertex-arrival deterministic algorithm into an edge-arrival deterministic algorithm
by treating each edge arrival `e` as an online vertex with singleton incident edge list `[e]`
(`main.tex:123`). -/
def VertexArrivalDetAlg.toEdgeArrival [DecidableEq V] (A : VertexArrivalDetAlg V) : DetAlg V where
  choose hist matched e :=
    (vertexOnlineStep matched [e] (A.choose (hist.map fun f ↦ [f]) matched [e])).isSome

/-- On singleton-edge vertex arrivals, `A.toEdgeArrival` makes the exact same acceptance decisions
as `A` (`main.tex:123`). -/
theorem VertexArrivalDetAlg.runChoices_toEdgeArrival [DecidableEq V] (A : VertexArrivalDetAlg V)
    (arrivals : List (Finset V)) :
    A.toEdgeArrival.runChoices arrivals =
      (A.runChoices (arrivals.map fun e ↦ [e])).map Option.isSome := by
  suffices ∀ hist matched rest,
      A.toEdgeArrival.runChoicesFrom hist matched rest =
        (A.runChoicesFrom (hist.map fun e ↦ [e]) matched (rest.map fun e ↦ [e])).map
          Option.isSome by
    rw [DetAlg.runChoices_eq, VertexArrivalDetAlg.runChoices]
    simpa using this [] ∅ arrivals
  intro hist matched rest
  induction rest generalizing hist matched with
  | nil =>
    rw [DetAlg.runChoicesFrom_nil]
    rfl
  | cons e rest ih =>
    rw [List.map_cons, DetAlg.runChoicesFrom_cons]
    dsimp only [VertexArrivalDetAlg.runChoicesFrom]
    rw [List.map_cons]
    have hstep :
        onlineStep matched e (A.toEdgeArrival.choose hist matched e) =
          (vertexOnlineStep matched [e]
            (A.choose (hist.map fun f ↦ [f]) matched [e])).isSome := by
      cases hc : A.choose (hist.map fun f ↦ [f]) matched [e] with
      | none =>
        have hch : A.toEdgeArrival.choose hist matched e = false := by
          simp [toEdgeArrival, hc, vertexOnlineStep]
        rw [hch]
        cases h : onlineStep matched e false
        · simp [vertexOnlineStep]
        · exact absurd (onlineStep_eq_true_iff.mp h).1 (by decide)
      | some f =>
        by_cases hf : f = e ∧ Disjoint matched f
        · rcases hf with ⟨rfl, hdisj⟩
          have hch : A.toEdgeArrival.choose hist matched f = true := by
            simp [toEdgeArrival, hc, vertexOnlineStep, hdisj]
          rw [hch]
          have htrue : onlineStep matched f true = true :=
            onlineStep_eq_true_iff.mpr ⟨rfl, hdisj⟩
          simp [htrue, vertexOnlineStep, hdisj]
        · have hch : A.toEdgeArrival.choose hist matched e = false := by
            simp [toEdgeArrival, hc, vertexOnlineStep, hf]
          rw [hch]
          have hfalse : onlineStep matched e false = false := by
            cases h : onlineStep matched e false
            · rfl
            · exact absurd (onlineStep_eq_true_iff.mp h).1 (by decide)
          simp [hfalse, vertexOnlineStep, hf]
    have hupd :
        updateMatched matched e (onlineStep matched e (A.toEdgeArrival.choose hist matched e)) =
          vertexUpdateMatched matched
            (vertexOnlineStep matched [e] (A.choose (hist.map fun f ↦ [f]) matched [e])) := by
      rw [hstep]
      cases hc : A.choose (hist.map fun f ↦ [f]) matched [e] with
      | none => simp [vertexOnlineStep, vertexUpdateMatched]
      | some f =>
        by_cases hf : f = e ∧ Disjoint matched f
        · rcases hf with ⟨rfl, hdisj⟩
          simp [vertexOnlineStep, vertexUpdateMatched, hdisj]
        · simp [vertexOnlineStep, vertexUpdateMatched, hf]
    rw [hupd, hstep]
    have hih := ih (hist ++ [e])
      (vertexUpdateMatched matched
        (vertexOnlineStep matched [e] (A.choose (hist.map fun f ↦ [f]) matched [e])))
    simpa [List.map_append] using congrArg
      ((vertexOnlineStep matched [e]
        (A.choose (hist.map fun f ↦ [f]) matched [e])).isSome :: ·) hih

/-- Every incident hyperedge of every arriving online vertex has cardinality at most `k`
(`main.tex:121`). -/
def IsVertexRankK (k : ℕ) (vArrivals : List (List (Finset V))) : Prop :=
  ∀ edges ∈ vArrivals, ∀ e ∈ edges, e.card ≤ k

/-- Characterization of `IsVertexRankK`. -/
theorem isVertexRankK_iff {k : ℕ} {vArrivals : List (List (Finset V))} :
    IsVertexRankK k vArrivals ↔ ∀ edges ∈ vArrivals, ∀ e ∈ edges, e.card ≤ k := by
  rfl

/-- An offline matching in the vertex-arrival model selects at most one incident hyperedge per
online vertex arrival, such that all selected hyperedges are pairwise disjoint (`main.tex:121`). -/
def IsVertexMatching (vArrivals : List (List (Finset V)))
    (sel : Fin vArrivals.length → Option (Finset V)) : Prop :=
  (∀ (t : Fin vArrivals.length) (e : Finset V), sel t = some e → e ∈ vArrivals[t.1]) ∧
    ∀ (t₁ t₂ : Fin vArrivals.length) (e₁ e₂ : Finset V),
      t₁ ≠ t₂ → sel t₁ = some e₁ → sel t₂ = some e₂ → Disjoint e₁ e₂

/-- Characterization of `IsVertexMatching`. -/
theorem isVertexMatching_iff {vArrivals : List (List (Finset V))}
    {sel : Fin vArrivals.length → Option (Finset V)} :
    IsVertexMatching vArrivals sel ↔
      (∀ (t : Fin vArrivals.length) (e : Finset V), sel t = some e → e ∈ vArrivals[t.1]) ∧
        ∀ (t₁ t₂ : Fin vArrivals.length) (e₁ e₂ : Finset V),
          t₁ ≠ t₂ → sel t₁ = some e₁ → sel t₂ = some e₂ → Disjoint e₁ e₂ := by
  rfl

/-- Number of online vertices matched by selection `sel`. -/
def vertexMatchingCard {n : ℕ} (sel : Fin n → Option (Finset V)) : ℕ :=
  (Finset.univ.filter fun t ↦ (sel t).isSome).card

/-- Expansion of `vertexMatchingCard`. -/
theorem vertexMatchingCard_eq {n : ℕ} (sel : Fin n → Option (Finset V)) :
    vertexMatchingCard sel = (Finset.univ.filter fun t ↦ (sel t).isSome).card := by
  rfl

/-- `vertexMatchingCard` never exceeds `n`. -/
theorem vertexMatchingCard_le {n : ℕ} (sel : Fin n → Option (Finset V)) :
    vertexMatchingCard sel ≤ n := by
  calc vertexMatchingCard sel
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

/-- Offline optimum matching size in the vertex-arrival model (`main.tex:121`). -/
noncomputable def optVertexMatchingSize (vArrivals : List (List (Finset V))) : ℕ :=
  sSup {m : ℕ | ∃ sel, IsVertexMatching vArrivals sel ∧ vertexMatchingCard sel = m}

private theorem vertexMatchingCard_set_nonempty (vArrivals : List (List (Finset V))) :
    {m : ℕ | ∃ sel, IsVertexMatching vArrivals sel ∧ vertexMatchingCard sel = m}.Nonempty :=
  ⟨0, fun _ ↦ none, ⟨fun _ _ h ↦ by simp at h, fun _ _ _ _ _ h ↦ by simp at h⟩,
    by simp [vertexMatchingCard]⟩

private theorem vertexMatchingCard_set_bddAbove (vArrivals : List (List (Finset V))) :
    BddAbove {m : ℕ | ∃ sel, IsVertexMatching vArrivals sel ∧ vertexMatchingCard sel = m} := by
  refine ⟨vArrivals.length, ?_⟩
  rintro _ ⟨sel, _, rfl⟩
  exact vertexMatchingCard_le sel

/-- Every valid vertex-arrival matching has size at most `optVertexMatchingSize`. -/
theorem IsVertexMatching.card_le_optVertexMatchingSize {vArrivals : List (List (Finset V))}
    {sel : Fin vArrivals.length → Option (Finset V)} (h : IsVertexMatching vArrivals sel) :
    vertexMatchingCard sel ≤ optVertexMatchingSize vArrivals :=
  le_csSup (vertexMatchingCard_set_bddAbove vArrivals) ⟨sel, h, rfl⟩

/-- There exists an optimal offline matching achieving `optVertexMatchingSize`. -/
theorem exists_isVertexMatching_card_eq_optVertexMatchingSize
    (vArrivals : List (List (Finset V))) :
    ∃ sel, IsVertexMatching vArrivals sel ∧
      vertexMatchingCard sel = optVertexMatchingSize vArrivals :=
  Nat.sSup_mem (vertexMatchingCard_set_nonempty vArrivals)
    (vertexMatchingCard_set_bddAbove vArrivals)

/-- Number of edges matched by a deterministic vertex-arrival algorithm on `vArrivals`. -/
def VertexArrivalDetAlg.matchingCard [DecidableEq V] (A : VertexArrivalDetAlg V)
    (vArrivals : List (List (Finset V))) : ℕ :=
  ((A.runChoices vArrivals).filter Option.isSome).length

/-- Expansion of `VertexArrivalDetAlg.matchingCard`. -/
theorem VertexArrivalDetAlg.matchingCard_eq [DecidableEq V] (A : VertexArrivalDetAlg V)
    (vArrivals : List (List (Finset V))) :
    A.matchingCard vArrivals = ((A.runChoices vArrivals).filter Option.isSome).length := by
  rfl

/-- A deterministic vertex-arrival algorithm `A` is `c`-competitive on rank-`k` instances if
`c * optVertexMatchingSize ≤ A.matchingCard` for every rank-`k` vertex-arrival sequence
(`main.tex:123`). -/
def IsVertexDetRankCompetitive [DecidableEq V] (k : ℕ) (A : VertexArrivalDetAlg V)
    (c : ℝ) : Prop :=
  ∀ vArrivals : List (List (Finset V)), IsVertexRankK k vArrivals →
    c * (optVertexMatchingSize vArrivals : ℝ) ≤ (A.matchingCard vArrivals : ℝ)

/-- Characterization of `IsVertexDetRankCompetitive`. -/
theorem isVertexDetRankCompetitive_iff [DecidableEq V] {k : ℕ} {A : VertexArrivalDetAlg V}
    {c : ℝ} :
    IsVertexDetRankCompetitive k A c ↔
      ∀ vArrivals : List (List (Finset V)), IsVertexRankK k vArrivals →
        c * (optVertexMatchingSize vArrivals : ℝ) ≤ (A.matchingCard vArrivals : ℝ) := by
  rfl

private theorem card_filter_getElem_eq_length_filter_id (l : List Bool) :
    (Finset.univ.filter fun j : Fin l.length ↦ l[j.1] = true).card = (l.filter id).length := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    rw [Finset.card_filter]
    change (∑ j : Fin (rest.length + 1), if (b :: rest)[j.1] = true then 1 else 0) =
      ((b :: rest).filter id).length
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.filter_cons, id_eq]
    rw [← Finset.card_filter, ih]
    cases b <;> simp [Nat.add_comm]

private theorem card_runMatching_eq_length_filter_id [DecidableEq V] (A : DetAlg V)
    (arrivals : List (Finset V)) :
    (A.runMatching arrivals).card = ((A.runChoices arrivals).filter id).length := by
  have hlen : (A.runChoices arrivals).length = arrivals.length := A.length_runChoices arrivals
  let eFin : Fin arrivals.length ≃ Fin (A.runChoices arrivals).length := finCongr hlen.symm
  rw [A.runMatching_eq_filter]
  have hcard :
      (Finset.univ.filter fun j : Fin arrivals.length ↦
          (A.runChoices arrivals)[j.1]'(by omega) = true).card =
        (Finset.univ.filter fun j : Fin (A.runChoices arrivals).length ↦
          (A.runChoices arrivals)[j.1] = true).card := by
    refine Finset.card_bij (fun j _ ↦ eFin j) ?_ ?_ ?_
    · intro j hj
      simpa [eFin] using hj
    · intro j₁ _ j₂ _ h
      exact eFin.injective h
    · intro j hj
      refine ⟨eFin.symm j, ?_, eFin.apply_symm_apply j⟩
      simpa [eFin] using hj
  rw [hcard, card_filter_getElem_eq_length_filter_id]

private theorem length_filter_map_isSome {α : Type*} (l : List (Option α)) :
    ((l.map Option.isSome).filter id).length = (l.filter Option.isSome).length := by
  induction l with
  | nil => simp
  | cons o rest ih =>
    cases o <;> simp [ih]

/-- **Section 2 Direction 1 (`main.tex:123`)**: any `c`-competitive deterministic algorithm in the
rank-`k` vertex-arrival model yields a `c`-competitive deterministic algorithm in the rank-`k`
edge-arrival model. -/
theorem IsVertexDetRankCompetitive.toEdgeArrival [DecidableEq V] {k : ℕ}
    {A : VertexArrivalDetAlg V} {c : ℝ} (hc : 0 ≤ c)
    (h : IsVertexDetRankCompetitive k A c) :
    IsDetRankCompetitive k A.toEdgeArrival c := by
  rw [isDetRankCompetitive_iff]
  intro arrivals hrank
  let vArrivals : List (List (Finset V)) := arrivals.map fun e ↦ [e]
  have hvrank : IsVertexRankK k vArrivals := by
    intro edges hedges e he
    rcases List.mem_map.mp hedges with ⟨e', he', rfl⟩
    simp only [List.mem_singleton] at he
    subst he
    exact (isRankK_iff.mp hrank) _ he'
  have hopt : optMatchingSize arrivals ≤ optVertexMatchingSize vArrivals := by
    obtain ⟨M, hM, hMcard⟩ := exists_isEdgeMatching_card_eq_optMatchingSize arrivals
    rw [isEdgeMatching_iff] at hM
    let eFin : Fin vArrivals.length ≃ Fin arrivals.length := finCongr (List.length_map _)
    let sel : Fin vArrivals.length → Option (Finset V) :=
      fun t ↦ if eFin t ∈ M then some (arrivals[(eFin t).1]) else none
    have hsel : IsVertexMatching vArrivals sel := by
      refine ⟨fun t e he ↦ ?_, fun t₁ t₂ e₁ e₂ hne h₁ h₂ ↦ ?_⟩
      · dsimp only [sel] at he
        split_ifs at he with ht
        · injection he with hEq
          subst hEq
          simp [vArrivals, eFin]
      · dsimp only [sel] at h₁ h₂
        split_ifs at h₁ with ht₁
        split_ifs at h₂ with ht₂
        injection h₁ with hEq₁
        injection h₂ with hEq₂
        subst hEq₁; subst hEq₂
        exact hM ht₁ ht₂ fun hEq ↦ hne (eFin.injective hEq)
    have hcard : vertexMatchingCard sel = M.card := by
      rw [vertexMatchingCard_eq]
      refine Finset.card_bij (fun t _ ↦ eFin t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sel] at ht
        by_contra hnot
        simp [hnot] at ht
      · intro t₁ _ t₂ _ heq
        exact eFin.injective heq
      · intro j hj
        refine ⟨eFin.symm j, ?_, eFin.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sel, Equiv.apply_symm_apply, hj,
          ↓reduceIte, Option.isSome_some]
    rw [← hMcard, ← hcard]
    exact hsel.card_le_optVertexMatchingSize
  have halg : (A.toEdgeArrival.runMatching arrivals).card = A.matchingCard vArrivals := by
    rw [card_runMatching_eq_length_filter_id, A.runChoices_toEdgeArrival,
      length_filter_map_isSome, VertexArrivalDetAlg.matchingCard_eq]
  rw [halg]
  have hcomp := (isVertexDetRankCompetitive_iff.mp h) vArrivals hvrank
  have hoptR : (optMatchingSize arrivals : ℝ) ≤ (optVertexMatchingSize vArrivals : ℝ) := by
    exact_mod_cast hopt
  have hmul : c * (optMatchingSize arrivals : ℝ) ≤ c * (optVertexMatchingSize vArrivals : ℝ) :=
    mul_le_mul_of_nonneg_left hoptR hc
  exact le_trans hmul hcomp

/-! ### Edge-arrival to vertex-arrival reduction (`main.tex:123-125`) -/

/-- Augment hyperedge `e ⊆ V` with fresh offline vertex `Sum.inr t` representing online vertex
`t` (`main.tex:125`). -/
def liftVertexEdge [DecidableEq V] (t : ℕ) (e : Finset V) : Finset (V ⊕ ℕ) :=
  insert (Sum.inr t) (e.map Function.Embedding.inl)

/-- Transform a vertex-arrival sequence (indexed starting at `t`) into an edge-arrival sequence
over `V ⊕ ℕ` (`main.tex:125`). -/
def transformVertexArrivalsFrom [DecidableEq V] :
    ℕ → List (List (Finset V)) → List (Finset (V ⊕ ℕ))
  | _, [] => []
  | t, edges :: rest => edges.map (liftVertexEdge t) ++ transformVertexArrivalsFrom (t + 1) rest

private theorem transformVertexArrivalsFrom_append [DecidableEq V] (t : ℕ)
    (a b : List (List (Finset V))) :
    transformVertexArrivalsFrom t (a ++ b) =
      transformVertexArrivalsFrom t a ++ transformVertexArrivalsFrom (t + a.length) b := by
  induction a generalizing t with
  | nil => simp [transformVertexArrivalsFrom]
  | cons edges rest ih =>
    simp only [List.cons_append, transformVertexArrivalsFrom, List.append_assoc, List.length_cons]
    rw [ih (t + 1), show t + 1 + rest.length = t + (rest.length + 1) by omega]

/-- Simulate `A : DetAlg (V ⊕ ℕ)` sequentially on `edges.map (liftVertexEdge t)` from `(eHist,
eMatched)`, returning the first edge accepted by `A` (at most one can be accepted since all share
`Sum.inr t`). -/
def firstAcceptedVertexEdge [DecidableEq V] (A : DetAlg (V ⊕ ℕ)) (t : ℕ) :
    List (Finset (V ⊕ ℕ)) → Finset (V ⊕ ℕ) → List (Finset V) → Option (Finset V)
  | _, _, [] => none
  | eHist, eMatched, e :: rest =>
    let fe := liftVertexEdge t e
    if onlineStep eMatched fe (A.choose eHist eMatched fe) then
      some e
    else
      firstAcceptedVertexEdge A t (eHist ++ [fe]) eMatched rest

/-- Convert a deterministic edge-arrival algorithm on `V ⊕ ℕ` into a deterministic vertex-arrival
algorithm on `V` (`main.tex:123-125`). -/
def DetAlg.toVertexArrival [DecidableEq V] (A : DetAlg (V ⊕ ℕ)) : VertexArrivalDetAlg V where
  choose hist _ edges :=
    let eHist := transformVertexArrivalsFrom 0 hist
    firstAcceptedVertexEdge A hist.length eHist (A.matchedVerts eHist) edges

private theorem runBlock_of_mem_inr [DecidableEq V] (A : DetAlg (V ⊕ ℕ)) (t : ℕ)
    (eHist : List (Finset (V ⊕ ℕ))) (eMatched : Finset (V ⊕ ℕ)) (hmem : Sum.inr t ∈ eMatched)
    (edges : List (Finset V)) :
    ((A.runChoicesFrom eHist eMatched (edges.map (liftVertexEdge t))).filter id).length = 0 ∧
      A.matchedVertsFrom eHist eMatched (edges.map (liftVertexEdge t)) = eMatched := by
  induction edges generalizing eHist with
  | nil =>
    rw [List.map_nil, DetAlg.runChoicesFrom_nil, DetAlg.matchedVertsFrom_nil]
    simp
  | cons e rest ih =>
    rw [List.map_cons, DetAlg.runChoicesFrom_cons, DetAlg.matchedVertsFrom_cons]
    have hnot_disj : ¬ Disjoint eMatched (liftVertexEdge t e) := fun h ↦
      Finset.disjoint_left.mp h hmem (Finset.mem_insert_self (Sum.inr t) _)
    have hstep : onlineStep eMatched (liftVertexEdge t e)
        (A.choose eHist eMatched (liftVertexEdge t e)) = false := by
      cases h : onlineStep eMatched (liftVertexEdge t e)
          (A.choose eHist eMatched (liftVertexEdge t e))
      · rfl
      · exfalso
        exact hnot_disj (onlineStep_eq_true_iff.mp h).2
    rw [hstep]
    dsimp only
    rw [updateMatched_false]
    simpa [List.filter_cons] using ih (eHist ++ [liftVertexEdge t e])

private theorem runBlock_spec [DecidableEq V] (A : DetAlg (V ⊕ ℕ)) (t : ℕ)
    (eHist : List (Finset (V ⊕ ℕ))) (eMatched : Finset (V ⊕ ℕ)) (edges : List (Finset V)) :
    let c := firstAcceptedVertexEdge A t eHist eMatched edges
    ((A.runChoicesFrom eHist eMatched (edges.map (liftVertexEdge t))).filter id).length =
        (if c.isSome then 1 else 0) ∧
      A.matchedVertsFrom eHist eMatched (edges.map (liftVertexEdge t)) =
        (match c with | some e => eMatched ∪ liftVertexEdge t e | none => eMatched) ∧
      ∀ e, c = some e → e ∈ edges ∧ Disjoint eMatched (liftVertexEdge t e) := by
  induction edges generalizing eHist with
  | nil =>
    simp [firstAcceptedVertexEdge]
  | cons e rest ih =>
    rw [List.map_cons, DetAlg.runChoicesFrom_cons, DetAlg.matchedVertsFrom_cons]
    dsimp only [firstAcceptedVertexEdge]
    cases hstep : onlineStep eMatched (liftVertexEdge t e)
        (A.choose eHist eMatched (liftVertexEdge t e))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, id_eq, updateMatched_false]
      rcases ih (eHist ++ [liftVertexEdge t e]) with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun f hf ↦ ?_⟩
      rcases h3 f hf with ⟨hmem, hdisj⟩
      exact ⟨List.mem_cons_of_mem _ hmem, hdisj⟩
    · simp only [↓reduceIte, Option.isSome_some, List.filter_cons, id_eq, List.length_cons,
        updateMatched_true]
      have hmem_inr : Sum.inr t ∈ eMatched ∪ liftVertexEdge t e :=
        Finset.mem_union_right _ (Finset.mem_insert_self (Sum.inr t) _)
      rcases runBlock_of_mem_inr A t (eHist ++ [liftVertexEdge t e])
          (eMatched ∪ liftVertexEdge t e) hmem_inr rest with ⟨h1, h2⟩
      refine ⟨by omega, h2, fun f hf ↦ ?_⟩
      injection hf with hEq
      subst hEq
      exact ⟨List.mem_cons_self, (onlineStep_eq_true_iff.mp hstep).2⟩

private theorem toVertexArrival_matchingCard_eq [DecidableEq V] (A : DetAlg (V ⊕ ℕ))
    (vArrivals : List (List (Finset V))) :
    A.toVertexArrival.matchingCard vArrivals =
      (A.runMatching (transformVertexArrivalsFrom 0 vArrivals)).card := by
  rw [VertexArrivalDetAlg.matchingCard_eq, card_runMatching_eq_length_filter_id]
  suffices ∀ (hist rest : List (List (Finset V))) (matched : Finset V),
      (∀ v, v ∈ matched ↔ Sum.inl v ∈ A.matchedVerts (transformVertexArrivalsFrom 0 hist)) →
      ((A.toVertexArrival.runChoicesFrom hist matched rest).filter Option.isSome).length =
        ((A.runChoicesFrom (transformVertexArrivalsFrom 0 hist)
          (A.matchedVerts (transformVertexArrivalsFrom 0 hist))
          (transformVertexArrivalsFrom hist.length rest)).filter id).length by
    rw [VertexArrivalDetAlg.runChoices, DetAlg.runChoices_eq]
    simpa [transformVertexArrivalsFrom, DetAlg.matchedVerts_nil] using
      this [] vArrivals ∅ (by simp [transformVertexArrivalsFrom])
  intro hist rest
  induction rest generalizing hist with
  | nil =>
    intro matched _
    simp [VertexArrivalDetAlg.runChoicesFrom, transformVertexArrivalsFrom]
  | cons edges rest ih =>
    intro matched hmatch
    simp only [VertexArrivalDetAlg.runChoicesFrom, transformVertexArrivalsFrom,
      DetAlg.runChoicesFrom_append, List.filter_append, List.length_append]
    let eHist := transformVertexArrivalsFrom 0 hist
    let eMatched := A.matchedVerts eHist
    let c := firstAcceptedVertexEdge A hist.length eHist eMatched edges
    have hblock := runBlock_spec A hist.length eHist eMatched edges
    have hc_eq : A.toVertexArrival.choose hist matched edges = c := rfl
    rw [hc_eq]
    have hstep_eq : vertexOnlineStep matched edges c = c := by
      cases hc : c with
      | none => rfl
      | some e =>
        rcases hblock.2.2 e hc with ⟨hmem, hdisj⟩
        have hdisjV : Disjoint matched e := by
          refine Finset.disjoint_left.mpr fun v hvm hve ↦ ?_
          have h1 : Sum.inl v ∈ eMatched := (hmatch v).mp hvm
          have h2 : Sum.inl v ∈ liftVertexEdge hist.length e :=
            Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, hve, rfl⟩)
          exact Finset.disjoint_left.mp hdisj h1 h2
        simp [vertexOnlineStep, hmem, hdisjV]
    rw [hstep_eq]
    have htrans_next :
        eHist ++ edges.map (liftVertexEdge hist.length) =
          transformVertexArrivalsFrom 0 (hist ++ [edges]) := by
      rw [transformVertexArrivalsFrom_append]
      simp [eHist, transformVertexArrivalsFrom]
    have hmatched_next :
        A.matchedVertsFrom eHist eMatched (edges.map (liftVertexEdge hist.length)) =
          A.matchedVerts (transformVertexArrivalsFrom 0 (hist ++ [edges])) := by
      rw [← htrans_next, DetAlg.matchedVerts_eq, DetAlg.matchedVertsFrom_append]
      simp [eMatched, DetAlg.matchedVerts_eq]
    have hmatch' : ∀ v, v ∈ vertexUpdateMatched matched c ↔
        Sum.inl v ∈ A.matchedVerts (transformVertexArrivalsFrom 0 (hist ++ [edges])) := by
      intro v
      rw [← hmatched_next, hblock.2.1]
      cases hc : c with
      | none =>
        have hc' : firstAcceptedVertexEdge A hist.length eHist eMatched edges = none := hc
        rw [hc']
        simpa [vertexUpdateMatched] using hmatch v
      | some e =>
        have hc' : firstAcceptedVertexEdge A hist.length eHist eMatched edges = some e := hc
        rw [hc']
        simp only [vertexUpdateMatched, Finset.mem_union, liftVertexEdge, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, false_or, Sum.inl.injEq,
          exists_eq_right, hmatch v]
        rfl
    have hih := ih (hist ++ [edges]) (vertexUpdateMatched matched c) hmatch'
    have hlen_next : (hist ++ [edges]).length = hist.length + 1 := by simp
    rw [hlen_next] at hih
    rw [← hmatched_next, ← htrans_next] at hih
    have hhead : ((c :: A.toVertexArrival.runChoicesFrom (hist ++ [edges])
          (vertexUpdateMatched matched c) rest).filter Option.isSome).length =
        (if c.isSome then 1 else 0) +
          ((A.toVertexArrival.runChoicesFrom (hist ++ [edges])
            (vertexUpdateMatched matched c) rest).filter Option.isSome).length := by
      cases c <;> simp [Nat.add_comm]
    rw [hhead, hblock.1, hih]

private theorem isRankK_transformVertexArrivalsFrom [DecidableEq V] {k : ℕ} (t : ℕ)
    {vArrivals : List (List (Finset V))} (h : IsVertexRankK k vArrivals) :
    IsRankK (k + 1) (transformVertexArrivalsFrom t vArrivals) := by
  induction vArrivals generalizing t with
  | nil =>
    rw [isRankK_iff]
    intro e he
    simp [transformVertexArrivalsFrom] at he
  | cons edges rest ih =>
    rw [isRankK_iff]
    intro fe hfe
    simp only [transformVertexArrivalsFrom, List.mem_append, List.mem_map] at hfe
    rcases hfe with ⟨e, he, rfl⟩ | hrest
    · have hcard : e.card ≤ k := (isVertexRankK_iff.mp h) edges List.mem_cons_self e he
      calc (liftVertexEdge t e).card
          ≤ (e.map Function.Embedding.inl).card + 1 := Finset.card_insert_le _ _
        _ = e.card + 1 := by rw [Finset.card_map]
        _ ≤ k + 1 := by omega
    · exact (isRankK_iff.mp (ih (t + 1) (fun eds heds e he ↦
        (isVertexRankK_iff.mp h) eds (List.mem_cons_of_mem _ heds) e he))) fe hrest

private theorem exists_edgeMatching_of_vertexMatching [DecidableEq V] (t : ℕ)
    (vArrivals : List (List (Finset V)))
    (sel : Fin vArrivals.length → Option (Finset V))
    (hsel : IsVertexMatching vArrivals sel) :
    ∃ M : Finset (Fin (transformVertexArrivalsFrom t vArrivals).length),
      IsEdgeMatching (transformVertexArrivalsFrom t vArrivals) M ∧
      M.card = vertexMatchingCard sel ∧
      ∀ j ∈ M, ∀ x ∈ (transformVertexArrivalsFrom t vArrivals)[j.1],
        (∀ s, x = Sum.inr s → t ≤ s) ∧
        (∀ v, x = Sum.inl v → ∃ (i : Fin vArrivals.length) (e : Finset V),
          sel i = some e ∧ v ∈ e) := by
  induction vArrivals generalizing t with
  | nil =>
    refine ⟨∅, isEdgeMatching_empty _, by simp [vertexMatchingCard], fun j hj ↦ by simp at hj⟩
  | cons edges rest ih =>
    let selTail : Fin rest.length → Option (Finset V) := fun i ↦ sel i.succ
    have hselTail : IsVertexMatching rest selTail := by
      refine ⟨fun i e he ↦ ?_, fun i₁ i₂ e₁ e₂ hne h₁ h₂ ↦ ?_⟩
      · simpa using hsel.1 i.succ e he
      · exact hsel.2 i₁.succ i₂.succ e₁ e₂ (fun h ↦ hne (Fin.succ_injective _ h)) h₁ h₂
    obtain ⟨Mtail, hMtail, hcardTail, hsuppTail⟩ := ih (t + 1) selTail hselTail
    let L := edges.map (liftVertexEdge t)
    let R := transformVertexArrivalsFrom (t + 1) rest
    have hLR_len : (L ++ R).length = L.length + R.length := List.length_append
    have hlen : (transformVertexArrivalsFrom t (edges :: rest)).length = L.length + R.length :=
      hLR_len
    let shift : Fin R.length ↪ Fin (transformVertexArrivalsFrom t (edges :: rest)).length :=
      { toFun := fun j ↦ ⟨L.length + j.1, by omega⟩
        inj' := fun a b h ↦ by
          have := congrArg Fin.val h
          dsimp only at this
          exact Fin.ext (by omega) }
    have hget_shift : ∀ j : Fin R.length,
        (transformVertexArrivalsFrom t (edges :: rest))[(shift j).1] = R[j.1] := by
      intro j
      change (L ++ R)[L.length + j.1]'(by omega) = R[j.1]
      rw [List.getElem_append_right (by omega)]
      simp
    have hMshift : IsEdgeMatching (transformVertexArrivalsFrom t (edges :: rest))
        (Mtail.map shift) := by
      rw [isEdgeMatching_iff]
      intro a ha b hb hne
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      rw [hget_shift, hget_shift]
      exact (isEdgeMatching_iff.mp hMtail) ha' hb' fun h ↦ hne (congrArg shift h)
    have hcard_split : vertexMatchingCard sel =
        (if (sel 0).isSome then 1 else 0) + vertexMatchingCard selTail := by
      rw [vertexMatchingCard_eq, vertexMatchingCard_eq, Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin (rest.length + 1), if (sel i).isSome then 1 else 0) = _
      rw [Fin.sum_univ_succ]
    cases h0 : sel 0 with
    | none =>
      refine ⟨Mtail.map shift, hMshift, ?_, ?_⟩
      · rw [Finset.card_map, hcardTail, hcard_split, h0]; simp
      · intro j hj x hx
        rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
        rw [hget_shift] at hx
        rcases hsuppTail j' hj' x hx with ⟨hs, hv⟩
        refine ⟨fun s hxs ↦ by have := hs s hxs; omega, fun v hxv ↦ ?_⟩
        rcases hv v hxv with ⟨i, e, hi, hve⟩
        exact ⟨i.succ, e, hi, hve⟩
    | some e0 =>
      have he0_mem : e0 ∈ edges := by simpa using hsel.1 0 e0 h0
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp he0_mem
      have hLlen : L.length = edges.length := List.length_map _
      let j0 : Fin (transformVertexArrivalsFrom t (edges :: rest)).length :=
        ⟨idx, by omega⟩
      have hget_j0 : (transformVertexArrivalsFrom t (edges :: rest))[j0.1] =
          liftVertexEdge t e0 := by
        have hltL : idx < L.length := by omega
        change (L ++ R)[idx]'(by omega) = liftVertexEdge t e0
        rw [List.getElem_append_left hltL]
        simp [L, hidx_eq]
      have hj0_notMem : j0 ∉ Mtail.map shift := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨j', _, hEq⟩
        have hval : (shift j').1 = j0.1 := congrArg Fin.val hEq
        change L.length + j'.1 = idx at hval
        omega
      have hdisj_j0 : ∀ j' ∈ Mtail,
          Disjoint (liftVertexEdge t e0) (R[j'.1]) := by
        intro j' hj'
        refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hsuppTail j' hj' x hx2 with ⟨hs, hv⟩
        simp only [liftVertexEdge, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.inl_apply] at hx1
        rcases hx1 with rfl | ⟨v, hv0, rfl⟩
        · have := hs t rfl; omega
        · rcases hv v rfl with ⟨i, e, hi, hve⟩
          have hdisj := hsel.2 0 i.succ e0 e (Fin.succ_ne_zero i).symm h0 hi
          exact Finset.disjoint_left.mp hdisj hv0 hve
      refine ⟨insert j0 (Mtail.map shift), ?_, ?_, ?_⟩
      · rw [isEdgeMatching_iff]
        intro a ha b hb hne
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hne rfl).elim
        · rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          rw [hget_j0, hget_shift]
          exact hdisj_j0 b' hb'
        · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rw [hget_j0, hget_shift]
          exact (hdisj_j0 a' ha').symm
        · exact (isEdgeMatching_iff.mp hMshift) ha hb hne
      · rw [Finset.card_insert_of_notMem hj0_notMem, Finset.card_map, hcardTail, hcard_split, h0]
        simp [Nat.add_comm]
      · intro j hj x hx
        simp only [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · rw [hget_j0] at hx
          simp only [liftVertexEdge, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.inl_apply] at hx
          rcases hx with rfl | ⟨v, hv0, rfl⟩
          · exact ⟨fun s hs ↦ by injection hs with hEq; omega, fun _ h ↦ by simp at h⟩
          · exact ⟨fun _ h ↦ by simp at h, fun w hw ↦ by
              injection hw with hEq; subst hEq; exact ⟨0, e0, h0, hv0⟩⟩
        · rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
          rw [hget_shift] at hx
          rcases hsuppTail j' hj' x hx with ⟨hs, hv⟩
          refine ⟨fun s hxs ↦ by have := hs s hxs; omega, fun v hxv ↦ ?_⟩
          rcases hv v hxv with ⟨i, e, hi, hve⟩
          exact ⟨i.succ, e, hi, hve⟩

/-- **Section 2 Direction 2 (`main.tex:123-125`)**: any `c`-competitive deterministic algorithm for
rank-`(k + 1)` hypergraphs in the edge-arrival model on `V ⊕ ℕ` yields a `c`-competitive
deterministic algorithm for rank-`k` hypergraphs in the vertex-arrival model on `V`. -/
theorem IsDetRankCompetitive.toVertexArrival [DecidableEq V] {k : ℕ}
    {A : DetAlg (V ⊕ ℕ)} {c : ℝ} (hc : 0 ≤ c)
    (h : IsDetRankCompetitive (k + 1) A c) :
    IsVertexDetRankCompetitive k A.toVertexArrival c := by
  rw [isVertexDetRankCompetitive_iff]
  intro vArrivals hvrank
  have hrank : IsRankK (k + 1) (transformVertexArrivalsFrom 0 vArrivals) :=
    isRankK_transformVertexArrivalsFrom 0 hvrank
  have hopt : optVertexMatchingSize vArrivals ≤
      optMatchingSize (transformVertexArrivalsFrom 0 vArrivals) := by
    obtain ⟨sel, hsel, hcard⟩ := exists_isVertexMatching_card_eq_optVertexMatchingSize vArrivals
    obtain ⟨M, hM, hMcard, _⟩ := exists_edgeMatching_of_vertexMatching 0 vArrivals sel hsel
    rw [← hcard, ← hMcard]
    exact hM.card_le_optMatchingSize
  rw [toVertexArrival_matchingCard_eq]
  have hcomp := (isDetRankCompetitive_iff.mp h) (transformVertexArrivalsFrom 0 vArrivals) hrank
  have hoptR : (optVertexMatchingSize vArrivals : ℝ) ≤
      (optMatchingSize (transformVertexArrivalsFrom 0 vArrivals) : ℝ) := by
    exact_mod_cast hopt
  have hmul : c * (optVertexMatchingSize vArrivals : ℝ) ≤
      c * (optMatchingSize (transformVertexArrivalsFrom 0 vArrivals) : ℝ) :=
    mul_le_mul_of_nonneg_left hoptR hc
  exact le_trans hmul hcomp

end VertexModel

end Papers.arxiv_2402_08775
