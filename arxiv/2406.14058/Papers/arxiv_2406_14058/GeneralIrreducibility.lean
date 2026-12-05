module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14058.GeneralReduction
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Invariant General Irreducibility Theorem and Delta Decompositions

This module proves the Invariant General Irreducibility Theorem, the
connected-relation triad lower bound, and the delta-function decomposition (`\eqref{deltadec}`)
together with disconnectedness of finite relations from Sections 8 and 9 of Sergiy Koshkin's
*"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`).

## Main declarations

- `Papers.arxiv_2406_14058.ExplicatedFOL.incGraph`: place-incidence graph of an explicated
  first-order formula.
- `Papers.arxiv_2406_14058.ExplicatedFOL.le_triadCount_of_not_isDisconnectedRelation`: every
  subtrivalent explicated formula representing a connected `n`-ad (`n ≥ 3`) contains at least
  `n - 2` triads.
- `Papers.arxiv_2406_14058.general_irreducibility_triad`: any `n`-ary relation (`n ≥ 3`)
  representable by an explicated first-order formula over monads and dyads is disconnected.
- `Papers.arxiv_2406_14058.pluridentity_generally_irreducible_of_infinite`: on an infinite
  domain, every pluridentity `I_n` (`n ≥ 3`) is connected and generally irreducible to monads and
  dyads.
- `Papers.arxiv_2406_14058.delta_decomposition`: `R(x) ↔ ∃ a ∈ S, ∀ i, δ_{a_i}(x_i)`.
- `Papers.arxiv_2406_14058.isDisconnectedRelation_of_finset`,
  `Papers.arxiv_2406_14058.isDisconnectedRelation_of_finite`,
  `Papers.arxiv_2406_14058.isDisconnectedRelation_pluridentity_of_finite`: every finite relation
  (`n ≥ 2`), and every `n`-ad (`n ≥ 2`) on a finite domain (including `I_n`), is disconnected.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 8 (`\label{IPRTGen}`, `\eqref{deltadec}`): `ExplicatedFOL.incGraph`,
    `ExplicatedFOL.isDisconnectedRelation_of_not_reachable`, `general_irreducibility_triad`,
    `not_isInPDF_pluridentity_of_infinite`, `not_isDisconnectedRelation_pluridentity_of_infinite`,
    `pluridentity_generally_irreducible_of_infinite`, `delta_decomposition`,
    `isDisconnectedRelation_of_finset`, `isDisconnectedRelation_of_finite`,
    `isDisconnectedRelation_pluridentity_of_finite`, `infinite_of_not_isDisconnectedRelation`.
  - Section 9: `ExplicatedFOL.le_triadCount_of_not_isDisconnectedRelation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_14058

universe u

namespace ExplicatedFOL

variable {D : Type u}

attribute [local instance] instFintypeAtomNode instDecidableEqAtomNode
  instFintypeBoundNode instDecidableEqBoundNode

/-- Underlying simple incidence graph on `AtomNode φ ⊕ Fin n` of an `ExplicatedFOL` formula. -/
def incGraph {n : ℕ} (φ : ExplicatedFOL D n) : SimpleGraph (AtomNode φ ⊕ Fin n) where
  Adj a b := match a, b with
    | Sum.inl u₁, Sum.inl u₂ =>
      u₁ ≠ u₂ ∧ ∃ (j₁ : Fin (φ.atomArity u₁)) (j₂ : Fin (φ.atomArity u₂)) (bv : BoundNode φ),
        φ.atomVar u₁ j₁ = Sum.inr bv ∧ φ.atomVar u₂ j₂ = Sum.inr bv
    | Sum.inl u, Sum.inr p => ∃ j : Fin (φ.atomArity u), φ.atomVar u j = Sum.inl p
    | Sum.inr p, Sum.inl u => ∃ j : Fin (φ.atomArity u), φ.atomVar u j = Sum.inl p
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u₁ | p₁) (u₂ | p₂) h
    · exact ⟨h.1.symm, let ⟨j₁, j₂, bv, h₁, h₂⟩ := h.2; ⟨j₂, j₁, bv, h₂, h₁⟩⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

/-- Skeleton `PositiveExplicatedEG Bool n` associated with an explicated FOL formula `φ`:
real atoms become vertices of arity `φ.atomArity u`, single-place bound variables become monad
vertices of arity `1`, and two-place bound variables become internal bonding edges. -/
private def skeletonEG {n : ℕ} (hn : 3 ≤ n) (φ : ExplicatedFOL D n)
    (hexp : φ.IsExplicated) : PositiveExplicatedEG Bool n :=
  let Places := Σ u : AtomNode φ, Fin (φ.atomArity u)
  let placesOf : BoundNode φ → Finset Places := fun b ↦
    Finset.univ.filter (fun p : Places ↦ φ.atomVar p.1 p.2 = Sum.inr b)
  let SingleDot := {b : BoundNode φ // (placesOf b).card = 1}
  let TwoBond := {b : BoundNode φ // (placesOf b).card = 2}
  let VSkel := AtomNode φ ⊕ SingleDot
  let aritySkel : VSkel → ℕ := fun v ↦ match v with
    | Sum.inl u => φ.atomArity u
    | Sum.inr _ => 1
  let ESkel := TwoBond ⊕ SingleDot
  let portSkel : (Σ v : VSkel, Fin (aritySkel v)) → Fin n ⊕ ESkel := fun s ↦
    match s with
    | ⟨Sum.inl u, j⟩ =>
      match φ.atomVar u j with
      | Sum.inl p => Sum.inl p
      | Sum.inr b =>
        if h2 : (placesOf b).card = 2 then
          Sum.inr (Sum.inl ⟨b, h2⟩)
        else if h1 : (placesOf b).card = 1 then
          Sum.inr (Sum.inr ⟨b, h1⟩)
        else
          Sum.inl ⟨0, by omega⟩
    | ⟨Sum.inr sb, _⟩ => Sum.inr (Sum.inr sb)
  have hcard12 : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)) (b : BoundNode φ),
      φ.atomVar u j = Sum.inr b → (placesOf b).card = 2 ∨ (placesOf b).card = 1 := by
    intro u j b hv
    have hpos : 0 < (placesOf b).card :=
      Finset.card_pos.mpr ⟨⟨u, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hle : (placesOf b).card ≤ 2 := card_places_bound_le_two φ hexp.1 b
    omega
  { V := VSkel
    instFintypeV := @instFintypeSum _ _ (instFintypeAtomNode φ)
      (Subtype.fintype (fun b : BoundNode φ ↦ (placesOf b).card = 1))
    instDecidableEqV := @instDecidableEqSum _ _ (instDecidableEqAtomNode φ) Subtype.instDecidableEq
    arity := aritySkel
    pred := fun v ↦ pluridentity Bool (aritySkel v)
    E := ESkel
    instFintypeE := @instFintypeSum _ _
      (Subtype.fintype (fun b : BoundNode φ ↦ (placesOf b).card = 2))
      (Subtype.fintype (fun b : BoundNode φ ↦ (placesOf b).card = 1))
    instDecidableEqE := @instDecidableEqSum _ _ Subtype.instDecidableEq Subtype.instDecidableEq
    port := portSkel
    port_inj_inl := by
      rintro ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ p hp₁ hp₂
      cases v₁ with
      | inr sb₁ => simp [portSkel] at hp₁
      | inl u₁ =>
        cases v₂ with
        | inr sb₂ => simp [portSkel] at hp₂
        | inl u₂ =>
          dsimp only [portSkel] at hp₁ hp₂
          cases hv₁ : φ.atomVar u₁ j₁ with
          | inr b₁ =>
            rw [hv₁] at hp₁; dsimp only at hp₁
            rcases hcard12 u₁ j₁ b₁ hv₁ with h2 | h1
            · rw [dite_eq_left h2] at hp₁; cases hp₁
            · have hne2 : (placesOf b₁).card ≠ 2 := by omega
              rw [dite_eq_right hne2, dite_eq_left h1] at hp₁; cases hp₁
          | inl p₁ =>
            rw [hv₁] at hp₁; simp only [Sum.inl.injEq] at hp₁; subst p₁
            cases hv₂ : φ.atomVar u₂ j₂ with
            | inr b₂ =>
              rw [hv₂] at hp₂; dsimp only at hp₂
              rcases hcard12 u₂ j₂ b₂ hv₂ with h2 | h1
              · rw [dite_eq_left h2] at hp₂; cases hp₂
              · have hne2 : (placesOf b₂).card ≠ 2 := by omega
                rw [dite_eq_right hne2, dite_eq_left h1] at hp₂; cases hp₂
            | inl p₂ =>
              rw [hv₂] at hp₂; simp only [Sum.inl.injEq] at hp₂; subst p₂
              have hcard : ({⟨u₁, j₁⟩, ⟨u₂, j₂⟩} : Finset Places).card ≤ 1 := by
                calc
                  ({⟨u₁, j₁⟩, ⟨u₂, j₂⟩} : Finset Places).card ≤
                      (Finset.univ.filter (fun q : Places ↦
                        φ.atomVar q.1 q.2 = Sum.inl p)).card := by
                    refine Finset.card_le_card (fun q hq ↦ ?_)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    rcases hq with rfl | rfl
                    · exact hv₁
                    · exact hv₂
                  _ = φ.varOcc p := card_places_free_eq_varOcc φ p
                  _ ≤ 1 := hexp.2 p
              by_contra hne
              have hpair_ne : (⟨u₁, j₁⟩ : Places) ≠ ⟨u₂, j₂⟩ := fun h ↦ hne (by cases h; rfl)
              rw [Finset.card_pair hpair_ne] at hcard
              omega
    edge_endpoints := by
      rintro (⟨b, hb2⟩ | ⟨b, hb1⟩)
      · obtain ⟨⟨u₁, j₁⟩, ⟨u₂, j₂⟩, hqne, hqset⟩ := Finset.card_eq_two.mp hb2
        refine ⟨⟨Sum.inl u₁, j₁⟩, ⟨Sum.inl u₂, j₂⟩,
          fun h ↦ hqne (by cases h; rfl), fun s ↦ ?_⟩
        rcases s with ⟨u | sb, j⟩
        · dsimp only [portSkel, aritySkel] at j ⊢
          cases hv : φ.atomVar u j with
          | inl p =>
            constructor
            · intro h; cases h
            · rintro (h | h)
              · have hq : (⟨u, j⟩ : Places) = ⟨u₁, j₁⟩ := by cases h; rfl
                have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                rw [Finset.mem_filter] at hmem; rw [hmem.2] at hv; cases hv
              · have hq : (⟨u, j⟩ : Places) = ⟨u₂, j₂⟩ := by cases h; rfl
                have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                rw [Finset.mem_filter] at hmem; rw [hmem.2] at hv; cases hv
          | inr b' =>
            dsimp only
            by_cases hb'2 : (placesOf b').card = 2
            · rw [dite_eq_left hb'2]
              constructor
              · intro h
                cases h
                have hmem : (⟨u, j⟩ : Places) ∈ placesOf b :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                rw [hqset, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · left; cases h1; rfl
                · right; cases h2; rfl
              · intro hor
                have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by
                  rw [hqset, Finset.mem_insert, Finset.mem_singleton]
                  rcases hor with h1 | h2
                  · left; cases h1; rfl
                  · right; cases h2; rfl
                have hveq := (Finset.mem_filter.mp hmem).2
                rw [hv] at hveq
                cases hveq
                rfl
            · rw [dite_eq_right hb'2]
              by_cases hb'1 : (placesOf b').card = 1
              · rw [dite_eq_left hb'1]
                constructor
                · intro h; cases h
                · rintro (h | h)
                  · have hq : (⟨u, j⟩ : Places) = ⟨u₁, j₁⟩ := by cases h; rfl
                    have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                    have hveq := (Finset.mem_filter.mp hmem).2
                    rw [hv] at hveq; cases hveq; exact False.elim (hb'2 hb2)
                  · have hq : (⟨u, j⟩ : Places) = ⟨u₂, j₂⟩ := by cases h; rfl
                    have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                    have hveq := (Finset.mem_filter.mp hmem).2
                    rw [hv] at hveq; cases hveq; exact False.elim (hb'2 hb2)
              · exfalso
                rcases hcard12 u j b' hv with h2 | h1
                · exact hb'2 h2
                · exact hb'1 h1
        · dsimp only [portSkel]
          constructor
          · intro h; cases h
          · rintro (h | h) <;> cases h
      · obtain ⟨⟨u₁, j₁⟩, hqset⟩ := Finset.card_eq_one.mp hb1
        refine ⟨⟨Sum.inl u₁, j₁⟩, ⟨Sum.inr ⟨b, hb1⟩, 0⟩, by simp, fun s ↦ ?_⟩
        rcases s with ⟨u | sb, j⟩
        · dsimp only [portSkel, aritySkel] at j ⊢
          cases hv : φ.atomVar u j with
          | inl p =>
            constructor
            · intro h; cases h
            · rintro (h | h)
              · have hq : (⟨u, j⟩ : Places) = ⟨u₁, j₁⟩ := by cases h; rfl
                have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                rw [Finset.mem_filter] at hmem; rw [hmem.2] at hv; cases hv
              · cases h
          | inr b' =>
            dsimp only
            by_cases hb'2 : (placesOf b').card = 2
            · rw [dite_eq_left hb'2]
              constructor
              · intro h; cases h
              · rintro (h | h)
                · have hq : (⟨u, j⟩ : Places) = ⟨u₁, j₁⟩ := by cases h; rfl
                  have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                  have hveq := (Finset.mem_filter.mp hmem).2
                  rw [hv] at hveq; cases hveq; omega
                · cases h
            · rw [dite_eq_right hb'2]
              by_cases hb'1 : (placesOf b').card = 1
              · rw [dite_eq_left hb'1]
                constructor
                · intro h
                  cases h
                  have hmem : (⟨u, j⟩ : Places) ∈ placesOf b :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                  rw [hqset, Finset.mem_singleton] at hmem
                  left; cases hmem; rfl
                · rintro (h | h)
                  · have hq : (⟨u, j⟩ : Places) = ⟨u₁, j₁⟩ := by cases h; rfl
                    have hmem : (⟨u, j⟩ : Places) ∈ placesOf b := by rw [hq, hqset]; simp
                    have hveq := (Finset.mem_filter.mp hmem).2
                    rw [hv] at hveq
                    cases hveq
                    rfl
                  · cases h
              · exfalso
                rcases hcard12 u j b' hv with h2 | h1
                · exact hb'2 h2
                · exact hb'1 h1
        · dsimp only [portSkel]
          constructor
          · intro h
            cases h
            right
            have hj : j = 0 := Subsingleton.elim j 0
            subst hj
            rfl
          · rintro (h | h)
            · cases h
            · cases h
              rfl }

theorem not_all_ports_reachable_of_maxArity_le_two {n : ℕ} (hn : 3 ≤ n)
    (φ : ExplicatedFOL D n) (hexp : φ.IsExplicated) (hmax : φ.maxArity ≤ 2) :
    ∃ p₀ p₁ : Fin n, ¬ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p₁) := by
  let G := skeletonEG hn φ hexp
  have hmaxG : ∀ v : G.V, G.arity v ≤ 2 := by
    dsimp only [G, skeletonEG]
    rintro (u | sb)
    · exact (φ.atomArity_le_maxArity u).trans hmax
    · dsimp only; omega
  have hdegG : IsDegenerate G.eval := by
    by_contra hnd
    obtain ⟨VC, hVC1, hVCbound⟩ := G.connected_component_degree_bound hn hnd
    have hsum_le : ∑ v ∈ VC, G.arity v ≤ 2 * VC.card := by
      calc
        ∑ v ∈ VC, G.arity v ≤ ∑ _v ∈ VC, 2 := Finset.sum_le_sum (fun v _ ↦ hmaxG v)
        _ = 2 * VC.card := by simp [Nat.mul_comm]
    omega
  have hnot_conn : ∃ p₀ p₁ : Fin n, ¬ G.graph.Reachable (Sum.inr p₀) (Sum.inr p₁) := by
    by_contra hall
    push Not at hall
    have heval_eq : G.eval = pluridentity Bool n := by
      ext x
      simp only [PositiveExplicatedEG.eval_def, pluridentity_def]
      constructor
      · rintro ⟨y, hy⟩ i j
        let valOf : G.V ⊕ Fin n → Bool := fun a ↦ match a with
          | Sum.inr p => x p
          | Sum.inl v =>
            if h : 0 < G.arity v then Sum.elim x y (G.port ⟨v, ⟨0, h⟩⟩) else true
        have hplace : ∀ (v : G.V) (k : Fin (G.arity v)),
            Sum.elim x y (G.port ⟨v, k⟩) = valOf (Sum.inl v) := by
          intro v k
          have hpos : 0 < G.arity v := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
          dsimp only [valOf]
          rw [dite_eq_left hpos]
          have hyv := hy v
          dsimp only [G, skeletonEG] at hyv
          exact hyv k ⟨0, hpos⟩
        have hadj_eq : ∀ a b : G.V ⊕ Fin n, G.graph.Adj a b → valOf a = valOf b := by
          rintro (v₁ | p₁) (v₂ | p₂) hadj
          · obtain ⟨_, j₁, j₂, e, hp₁, hp₂⟩ := (G.graph_adj_inl_inl v₁ v₂).mp hadj
            rw [← hplace v₁ j₁, ← hplace v₂ j₂, hp₁, hp₂]
          · obtain ⟨j, hp⟩ := (G.graph_adj_inl_inr v₁ p₂).mp hadj
            rw [← hplace v₁ j, hp]; rfl
          · obtain ⟨j, hp⟩ := (G.graph_adj_inr_inl p₁ v₂).mp hadj
            rw [← hplace v₂ j, hp]; rfl
          · exact False.elim ((G.graph_adj_inr_inr p₁ p₂).mp hadj)
        have hreach_eq : ∀ a b : G.V ⊕ Fin n, G.graph.Reachable a b → valOf a = valOf b := by
          rintro a b ⟨w⟩
          induction w with
          | nil => rfl
          | cons hstep _ ih => exact (hadj_eq _ _ hstep).trans ih
        exact hreach_eq (Sum.inr i) (Sum.inr j) (hall i j)
      · intro hx
        let p₀ : Fin n := ⟨0, by omega⟩
        refine ⟨fun _ ↦ x p₀, fun v ↦ ?_⟩
        change pluridentity Bool (G.arity v) _
        intro k₁ k₂
        dsimp only
        cases hp₁ : G.port ⟨v, k₁⟩ with
        | inl q₁ =>
          cases hp₂ : G.port ⟨v, k₂⟩ with
          | inl q₂ => simp [hx q₁ q₂]
          | inr e₂ => simp [hx q₁ p₀]
        | inr e₁ =>
          cases hp₂ : G.port ⟨v, k₂⟩ with
          | inl q₂ => simp [hx p₀ q₂]
          | inr e₂ => rfl
    exact not_isDegenerate_pluridentity (D := Bool) (heval_eq ▸ hdegG)
  obtain ⟨p₀, p₁, hnotG⟩ := hnot_conn
  refine ⟨p₀, p₁, fun hreach ↦ hnotG ?_⟩
  let vInl (u : AtomNode φ) : G.V := by exact Sum.inl u
  let mapVert : AtomNode φ ⊕ Fin n → G.V ⊕ Fin n :=
    Sum.map vInl id
  have hadj_map : ∀ a b : AtomNode φ ⊕ Fin n,
      (incGraph φ).Adj a b → G.graph.Adj (mapVert a) (mapVert b) := by
    rintro (u₁ | q₁) (u₂ | q₂) hadj
    · obtain ⟨hne, j₁, j₂, bv, hv₁, hv₂⟩ := hadj
      have hcard_le : ({⟨u₁, j₁⟩, ⟨u₂, j₂⟩} :
          Finset (Σ u : AtomNode φ, Fin (φ.atomArity u))).card ≤
          (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
            φ.atomVar p.1 p.2 = Sum.inr bv)).card := by
        refine Finset.card_le_card (fun p hp ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hp with rfl | rfl <;> assumption
      have hpair_ne : (⟨u₁, j₁⟩ : Σ u : AtomNode φ, Fin (φ.atomArity u)) ≠ ⟨u₂, j₂⟩ :=
        fun h ↦ hne (congrArg Sigma.fst h)
      rw [Finset.card_pair hpair_ne] at hcard_le
      have hle2 := card_places_bound_le_two φ hexp.1 bv
      have hb2 : (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
          φ.atomVar p.1 p.2 = Sum.inr bv)).card = 2 := by omega
      refine (G.graph_adj_inl_inl (vInl u₁) (vInl u₂)).mpr
        ⟨fun h ↦ hne (by dsimp only [vInl] at h; exact Sum.inl.inj h),
          j₁, j₂, (by exact Sum.inl ⟨bv, hb2⟩ : G.E), ?_, ?_⟩
      · dsimp only [vInl, G, skeletonEG]; rw [hv₁]; dsimp only; rw [dite_eq_left hb2]
      · dsimp only [vInl, G, skeletonEG]; rw [hv₂]; dsimp only; rw [dite_eq_left hb2]
    · obtain ⟨j, hj⟩ := hadj
      refine (G.graph_adj_inl_inr (vInl u₁) q₂).mpr ⟨j, ?_⟩
      dsimp only [vInl, G, skeletonEG]; rw [hj]
    · obtain ⟨j, hj⟩ := hadj
      refine (G.graph_adj_inr_inl q₁ (vInl u₂)).mpr ⟨j, ?_⟩
      dsimp only [vInl, G, skeletonEG]; rw [hj]
    · exact False.elim hadj
  have hreach_map : ∀ a b : AtomNode φ ⊕ Fin n,
      (incGraph φ).Reachable a b → G.graph.Reachable (mapVert a) (mapVert b) := by
    rintro a b ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hstep _ ih => exact (SimpleGraph.Adj.reachable (hadj_map _ _ hstep)).trans ih
  exact hreach_map (Sum.inr p₀) (Sum.inr p₁) hreach

/-- Translate an `ExplicatedFOL` formula whose free and bound variables are consistently colored
as left (`true`) or right (`false`) into a `PartitionedFOL` formula with the same evaluation. -/
private def toPartitionedFOL {m : ℕ} (φ : ExplicatedFOL D m)
    (cFree : Fin m → Bool) (cAtom : AtomNode φ → Bool) (cBound : BoundNode φ → Bool)
    (hcompat : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      Sum.elim cFree cBound (φ.atomVar u j) = cAtom u)
    {mL mR : ℕ}
    (idxL : ∀ v : Fin m, cFree v = true → Fin mL)
    (idxR : ∀ v : Fin m, cFree v = false → Fin mR) :
    PartitionedFOL D mL mR :=
  match φ with
  | @atom _ _ k P args hinj =>
    if hca : cAtom () = true then
      PartitionedFOL.atomL P (fun j ↦ idxL (args j) (by
        have hc := hcompat () j
        rw [atomVar_atom] at hc
        exact hc.trans hca))
    else
      PartitionedFOL.atomR P (fun j ↦ idxR (args j) (by
        have hc := hcompat () j
        rw [atomVar_atom] at hc
        cases hcv : cFree (args j) with
        | false => rfl
        | true => exfalso; exact hca (hc.symm.trans hcv)))
  | not ψ =>
    PartitionedFOL.not (toPartitionedFOL ψ cFree cAtom cBound hcompat idxL idxR)
  | and ψ₁ ψ₂ =>
    PartitionedFOL.and
      (toPartitionedFOL ψ₁ cFree (fun u ↦ cAtom (Sum.inl u)) (fun b ↦ cBound (Sum.inl b))
        (fun u j ↦ by
          have hc := hcompat (Sum.inl u) j
          rw [atomVar_and_inl] at hc
          cases hv : ψ₁.atomVar u j with
          | inl v => simp only [hv, Sum.map_inl, id_eq, Sum.elim_inl] at hc ⊢; exact hc
          | inr b => simp only [hv, Sum.map_inr, Sum.elim_inr] at hc ⊢; exact hc) idxL idxR)
      (toPartitionedFOL ψ₂ cFree (fun u ↦ cAtom (Sum.inr u)) (fun b ↦ cBound (Sum.inr b))
        (fun u j ↦ by
          have hc := hcompat (Sum.inr u) j
          rw [atomVar_and_inr] at hc
          cases hv : ψ₂.atomVar u j with
          | inl v => simp only [hv, Sum.map_inl, id_eq, Sum.elim_inl] at hc ⊢; exact hc
          | inr b => simp only [hv, Sum.map_inr, Sum.elim_inr] at hc ⊢; exact hc) idxL idxR)
  | exists_ ψ =>
    let cb : Bool := cBound (Sum.inl ())
    let cFree' : Fin (m + 1) → Bool := Fin.cases cb cFree
    have hcompat' : ∀ (u : AtomNode ψ) (j : Fin (ψ.atomArity u)),
        Sum.elim cFree' (fun b ↦ cBound (Sum.inr b)) (ψ.atomVar u j) = cAtom u := by
      intro u j
      have hc := hcompat u j
      rw [atomVar_exists] at hc
      cases hv : ψ.atomVar u j with
      | inl w =>
        rw [hv] at hc
        revert hc
        refine Fin.cases ?_ (fun w' ↦ ?_) w
        · intro hc
          simp only [Sum.elim_inl, Fin.cases_zero, cFree'] at hc ⊢
          exact hc
        · intro hc
          simp only [Sum.elim_inl, Fin.cases_succ, cFree'] at hc ⊢
          exact hc
      | inr b =>
        rw [hv] at hc
        exact hc
    if hcb : cb = true then
      PartitionedFOL.existsL (toPartitionedFOL ψ cFree' cAtom (fun b ↦ cBound (Sum.inr b))
        hcompat'
        (fun w hw ↦ if hw0 : w = 0 then ⟨0, Nat.succ_pos mL⟩ else
          (idxL (w.pred hw0) (by
            have h1 := congrArg cFree' (Fin.succ_pred w hw0).symm
            rw [hw] at h1
            exact h1.symm)).succ)
        (fun w hw ↦
          have hw0 : w ≠ 0 := fun h ↦ by subst h; simp [cFree', hcb] at hw
          idxR (w.pred hw0) (by
            have h1 := congrArg cFree' (Fin.succ_pred w hw0).symm
            rw [hw] at h1
            exact h1.symm)))
    else
      PartitionedFOL.existsR (toPartitionedFOL ψ cFree' cAtom (fun b ↦ cBound (Sum.inr b))
        hcompat'
        (fun w hw ↦
          have hw0 : w ≠ 0 := fun h ↦ by subst h; simp [cFree', hcb] at hw
          idxL (w.pred hw0) (by
            have h1 := congrArg cFree' (Fin.succ_pred w hw0).symm
            rw [hw] at h1
            exact h1.symm))
        (fun w hw ↦ if hw0 : w = 0 then ⟨0, Nat.succ_pos mR⟩ else
          (idxR (w.pred hw0) (by
            have h1 := congrArg cFree' (Fin.succ_pred w hw0).symm
            rw [hw] at h1
            exact h1.symm)).succ))

private theorem toPartitionedFOL_eval {m : ℕ} (φ : ExplicatedFOL D m)
    (cFree : Fin m → Bool) (cAtom : AtomNode φ → Bool) (cBound : BoundNode φ → Bool)
    (hcompat : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      Sum.elim cFree cBound (φ.atomVar u j) = cAtom u)
    {mL mR : ℕ}
    (idxL : ∀ v : Fin m, cFree v = true → Fin mL)
    (idxR : ∀ v : Fin m, cFree v = false → Fin mR)
    (env : Fin m → D) (xL : Fin mL → D) (xR : Fin mR → D)
    (henvL : ∀ (v : Fin m) (hv : cFree v = true), xL (idxL v hv) = env v)
    (henvR : ∀ (v : Fin m) (hv : cFree v = false), xR (idxR v hv) = env v) :
    (toPartitionedFOL φ cFree cAtom cBound hcompat idxL idxR).eval xL xR ↔ φ.eval env := by
  induction φ generalizing mL mR with
  | atom P args hinj =>
    dsimp only [toPartitionedFOL, eval]
    by_cases hca : cAtom () = true
    · rw [dite_eq_left hca, PartitionedFOL.eval_atomL]
      suffices h : (fun i ↦ xL (idxL (args i) (by
          have hc := hcompat () i
          rw [atomVar_atom] at hc
          exact hc.trans hca))) = (fun i ↦ env (args i)) by
        rw [h]
      ext j
      exact henvL (args j) _
    · rw [dite_eq_right hca, PartitionedFOL.eval_atomR]
      suffices h : (fun i ↦ xR (idxR (args i) (by
          have hc := hcompat () i
          rw [atomVar_atom] at hc
          cases hcv : cFree (args i) with
          | false => rfl
          | true => exfalso; exact hca (hc.symm.trans hcv)))) = (fun i ↦ env (args i)) by
        rw [h]
      ext j
      exact henvR (args j) _
  | not ψ ih =>
    dsimp only [toPartitionedFOL, eval]
    rw [PartitionedFOL.eval_not]
    exact not_congr (ih cFree cAtom cBound hcompat idxL idxR env xL xR henvL henvR)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp only [toPartitionedFOL, eval]
    rw [PartitionedFOL.eval_and, ih₁ _ _ _ _ _ _ _ _ _ henvL henvR,
      ih₂ _ _ _ _ _ _ _ _ _ henvL henvR]
  | exists_ ψ ih =>
    dsimp only [toPartitionedFOL, eval]
    by_cases hcb : cBound (Sum.inl ()) = true
    · rw [dite_eq_left hcb, PartitionedFOL.eval_existsL]
      refine exists_congr (fun t ↦ ih _ _ _ _ _ _ (Fin.cons t env) (Fin.cons t xL) xR ?_ ?_)
      · intro w hw
        by_cases hw0 : w = 0
        · subst hw0; simp
        · rw [dite_eq_right hw0]
          have h := henvL (w.pred hw0) (by
            have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree) (Fin.succ_pred w hw0).symm
            rw [hw] at h1
            exact h1.symm)
          have hw' : w = (w.pred hw0).succ := (Fin.succ_pred w hw0).symm
          have hpred : (Fin.cons t env : Fin (_ + 1) → D) w = env (w.pred hw0) := by
            conv_lhs => rw [hw']
            rfl
          exact h.trans hpred.symm
      · intro w hw
        have hw0 : w ≠ 0 := fun h ↦ by subst h; simp [hcb] at hw
        have h := henvR (w.pred hw0) (by
          have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree) (Fin.succ_pred w hw0).symm
          rw [hw] at h1
          exact h1.symm)
        have hw' : w = (w.pred hw0).succ := (Fin.succ_pred w hw0).symm
        have hpred : (Fin.cons t env : Fin (_ + 1) → D) w = env (w.pred hw0) := by
          conv_lhs => rw [hw']
          rfl
        exact h.trans hpred.symm
    · rw [dite_eq_right hcb, PartitionedFOL.eval_existsR]
      refine exists_congr (fun t ↦ ih _ _ _ _ _ _ (Fin.cons t env) xL (Fin.cons t xR) ?_ ?_)
      · intro w hw
        have hw0 : w ≠ 0 := fun h ↦ by subst h; simp [hcb] at hw
        have h := henvL (w.pred hw0) (by
          have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree) (Fin.succ_pred w hw0).symm
          rw [hw] at h1
          exact h1.symm)
        have hw' : w = (w.pred hw0).succ := (Fin.succ_pred w hw0).symm
        have hpred : (Fin.cons t env : Fin (_ + 1) → D) w = env (w.pred hw0) := by
          conv_lhs => rw [hw']
          rfl
        exact h.trans hpred.symm
      · intro w hw
        by_cases hw0 : w = 0
        · subst hw0; simp
        · rw [dite_eq_right hw0]
          have h := henvR (w.pred hw0) (by
            have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree) (Fin.succ_pred w hw0).symm
            rw [hw] at h1
            exact h1.symm)
          have hw' : w = (w.pred hw0).succ := (Fin.succ_pred w hw0).symm
          have hpred : (Fin.cons t env : Fin (_ + 1) → D) w = env (w.pred hw0) := by
            conv_lhs => rw [hw']
            rfl
          exact h.trans hpred.symm

/-- Every explicated first-order formula whose free variables do not all lie in one connected
component of `incGraph φ` represents a disconnected relation. -/
theorem isDisconnectedRelation_of_not_reachable {n : ℕ} (φ : ExplicatedFOL D n)
    (p₀ p₁ : Fin n) (hnot : ¬ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p₁)) :
    IsDisconnectedRelation φ.eval := by
  classical
  let leftSet : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n ↦ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p))
  let rightSet : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n ↦ ¬ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p))
  have hp₀L : p₀ ∈ leftSet := by simp [leftSet]
  have hp₁R : p₁ ∈ rightSet := by simp [rightSet, hnot]
  have hdisj : Disjoint leftSet rightSet := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hpL hpR
    exact hpR hpL
  have hunion : leftSet ∪ rightSet = Finset.univ := by
    ext p
    simp only [leftSet, rightSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
  let bp : NontrivialBipartition n :=
    ⟨leftSet, rightSet, ⟨p₀, hp₀L⟩, ⟨p₁, hp₁R⟩, hdisj, hunion⟩
  let cFree : Fin n → Bool := fun p ↦ decide ((incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p))
  let cAtom : AtomNode φ → Bool :=
    fun u ↦ decide ((incGraph φ).Reachable (Sum.inr p₀) (Sum.inl u))
  let cBound : BoundNode φ → Bool := fun b ↦
    decide (∃ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      φ.atomVar u j = Sum.inr b ∧ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inl u))
  have hcompat : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      Sum.elim cFree cBound (φ.atomVar u j) = cAtom u := by
    intro u j
    cases hv : φ.atomVar u j with
    | inl p =>
      dsimp only [Sum.elim_inl, cFree, cAtom]
      rw [decide_eq_decide]
      have hadj : (incGraph φ).Adj (Sum.inl u) (Sum.inr p) := ⟨j, hv⟩
      exact ⟨fun hr ↦ hr.trans (SimpleGraph.Adj.reachable hadj.symm),
        fun hr ↦ hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    | inr b =>
      dsimp only [Sum.elim_inr, cBound, cAtom]
      rw [decide_eq_decide]
      constructor
      · rintro ⟨u', j', hv', hr'⟩
        by_cases hu : u' = u
        · exact hu ▸ hr'
        · have hadj : (incGraph φ).Adj (Sum.inl u') (Sum.inl u) := ⟨hu, j', j, b, hv', hv⟩
          exact hr'.trans (SimpleGraph.Adj.reachable hadj)
      · intro hr
        exact ⟨u, j, hv, hr⟩
  have hmemL : ∀ (v : Fin n), cFree v = true → v ∈ bp.left := by
    intro v hv
    simp only [cFree, decide_eq_true_eq] at hv
    simp only [bp, leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  have hmemR : ∀ (v : Fin n), cFree v = false → v ∈ bp.right := by
    intro v hv
    simp only [cFree, decide_eq_false_iff_not] at hv
    simp only [bp, rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  let ψ := toPartitionedFOL φ cFree cAtom cBound hcompat
    (fun v hv ↦ bp.left.equivFin ⟨v, hmemL v hv⟩)
    (fun v hv ↦ bp.right.equivFin ⟨v, hmemR v hv⟩)
  refine ⟨bp, ψ, fun x ↦ (toPartitionedFOL_eval φ cFree cAtom cBound hcompat
    (fun v hv ↦ bp.left.equivFin ⟨v, hmemL v hv⟩)
    (fun v hv ↦ bp.right.equivFin ⟨v, hmemR v hv⟩) x
    (fun i : Fin bp.left.card ↦ x (bp.left.equivFin.symm i).1)
    (fun j : Fin bp.right.card ↦ x (bp.right.equivFin.symm j).1)
    (fun v hv ↦ by simp) (fun v hv ↦ by simp)).symm⟩

private theorem toPartitionedFOL_varOccL_apply {m : ℕ} (φ : ExplicatedFOL D m)
    (cFree : Fin m → Bool) (cAtom : AtomNode φ → Bool) (cBound : BoundNode φ → Bool)
    (hcompat : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      Sum.elim cFree cBound (φ.atomVar u j) = cAtom u)
    {mL mR : ℕ}
    (idxL : ∀ v : Fin m, cFree v = true → Fin mL)
    (idxR : ∀ v : Fin m, cFree v = false → Fin mR)
    (hidxL_inj : ∀ (v₁ v₂ : Fin m) (hv₁ : cFree v₁ = true) (hv₂ : cFree v₂ = true),
      idxL v₁ hv₁ = idxL v₂ hv₂ → v₁ = v₂)
    (v : Fin m) (hv : cFree v = true) :
    (toPartitionedFOL φ cFree cAtom cBound hcompat idxL idxR).varOccL (idxL v hv) =
      φ.varOcc v := by
  induction φ generalizing mL mR with
  | atom P args hinj =>
    dsimp only [toPartitionedFOL]
    rw [varOcc_atom]
    by_cases hca : cAtom () = true
    · rw [dite_eq_left hca, PartitionedFOL.varOccL_atomL]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hidxL_inj _ _ _ _ h, fun h ↦ by subst h; rfl⟩
    · rw [dite_eq_right hca, PartitionedFOL.varOccL_atomR]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hjeq
      have hc := hcompat () j
      rw [atomVar_atom] at hc
      dsimp only [Sum.elim_inl] at hc
      rw [hjeq, hv] at hc
      exact hca hc.symm
  | not ψ ih =>
    dsimp only [toPartitionedFOL]
    rw [varOcc_not, PartitionedFOL.varOccL_not]
    exact ih cFree cAtom cBound hcompat idxL idxR hidxL_inj v hv
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp only [toPartitionedFOL]
    rw [varOcc_and, PartitionedFOL.varOccL_and, ih₁ _ _ _ _ _ _ hidxL_inj v hv,
      ih₂ _ _ _ _ _ _ hidxL_inj v hv]
  | exists_ ψ ih =>
    dsimp only [toPartitionedFOL]
    rw [varOcc_exists]
    by_cases hcb : cBound (Sum.inl ()) = true
    · rw [dite_eq_left hcb, PartitionedFOL.varOccL_existsL]
      have hidxL'_inj : ∀ (w₁ w₂ : Fin (_ + 1))
          (hw₁ : Fin.cases (cBound (Sum.inl ())) cFree w₁ = true)
          (hw₂ : Fin.cases (cBound (Sum.inl ())) cFree w₂ = true),
          (if hw0 : w₁ = 0 then (⟨0, Nat.succ_pos mL⟩ : Fin (mL + 1)) else
            (idxL (w₁.pred hw0) (by
              have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
                (Fin.succ_pred w₁ hw0).symm
              rw [hw₁] at h1; exact h1.symm)).succ) =
          (if hw0 : w₂ = 0 then ⟨0, Nat.succ_pos mL⟩ else
            (idxL (w₂.pred hw0) (by
              have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
                (Fin.succ_pred w₂ hw0).symm
              rw [hw₂] at h1; exact h1.symm)).succ) →
          w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂ heq
        by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0
        · exact h1.trans h2.symm
        · subst h1; simp only [↓reduceDIte, dite_eq_right h2] at heq
          exact False.elim (Fin.succ_ne_zero _ heq.symm)
        · subst h2; simp only [dite_eq_right h1, ↓reduceDIte] at heq
          exact False.elim (Fin.succ_ne_zero _ heq)
        · simp only [dite_eq_right h1, dite_eq_right h2, Fin.succ_inj] at heq
          have hp := hidxL_inj _ _ _ _ heq
          rw [← Fin.succ_pred w₁ h1, ← Fin.succ_pred w₂ h2, hp]
      have hv' : Fin.cases (cBound (Sum.inl ())) cFree v.succ = true := hv
      refine (congrArg (PartitionedFOL.varOccL _) ?_).trans
        (ih _ _ _ _ _ _ hidxL'_inj v.succ hv')
      simp [Fin.succ_ne_zero]
    · rw [dite_eq_right hcb, PartitionedFOL.varOccL_existsR]
      have hidxL'_inj : ∀ (w₁ w₂ : Fin (_ + 1))
          (hw₁ : Fin.cases (cBound (Sum.inl ())) cFree w₁ = true)
          (hw₂ : Fin.cases (cBound (Sum.inl ())) cFree w₂ = true),
          idxL (w₁.pred (fun h ↦ by subst h; simp [hcb] at hw₁)) (by
            have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
              (Fin.succ_pred w₁ (fun h ↦ by subst h; simp [hcb] at hw₁)).symm
            rw [hw₁] at h1; exact h1.symm) =
          idxL (w₂.pred (fun h ↦ by subst h; simp [hcb] at hw₂)) (by
            have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
              (Fin.succ_pred w₂ (fun h ↦ by subst h; simp [hcb] at hw₂)).symm
            rw [hw₂] at h1; exact h1.symm) →
          w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂ heq
        have h1 : w₁ ≠ 0 := fun h ↦ by subst h; simp [hcb] at hw₁
        have h2 : w₂ ≠ 0 := fun h ↦ by subst h; simp [hcb] at hw₂
        have hp := hidxL_inj _ _ _ _ heq
        rw [← Fin.succ_pred w₁ h1, ← Fin.succ_pred w₂ h2, hp]
      have hv' : Fin.cases (cBound (Sum.inl ())) cFree v.succ = true := hv
      refine (congrArg (PartitionedFOL.varOccL _) ?_).trans
        (ih _ _ _ _ _ _ hidxL'_inj v.succ hv')
      simp

private theorem toPartitionedFOL_isLeftSubdyadicBound {m : ℕ} (φ : ExplicatedFOL D m)
    (hbound : φ.IsBoundExplicated) (hmax : φ.maxArity ≤ 2)
    (cFree : Fin m → Bool) (cAtom : AtomNode φ → Bool) (cBound : BoundNode φ → Bool)
    (hcompat : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      Sum.elim cFree cBound (φ.atomVar u j) = cAtom u)
    {mL mR : ℕ}
    (idxL : ∀ v : Fin m, cFree v = true → Fin mL)
    (idxR : ∀ v : Fin m, cFree v = false → Fin mR)
    (hidxL_inj : ∀ (v₁ v₂ : Fin m) (hv₁ : cFree v₁ = true) (hv₂ : cFree v₂ = true),
      idxL v₁ hv₁ = idxL v₂ hv₂ → v₁ = v₂) :
    (toPartitionedFOL φ cFree cAtom cBound hcompat idxL idxR).IsLeftSubdyadicBound := by
  induction φ generalizing mL mR with
  | atom P args hinj =>
    dsimp only [toPartitionedFOL]
    by_cases hca : cAtom () = true
    · rw [dite_eq_left hca, PartitionedFOL.isLeftSubdyadicBound_atomL]
      exact ⟨hmax, fun j₁ j₂ h ↦ hinj (hidxL_inj _ _ _ _ h)⟩
    · rw [dite_eq_right hca]
      exact trivial
  | not ψ ih =>
    dsimp only [toPartitionedFOL]
    rw [PartitionedFOL.isLeftSubdyadicBound_not]
    exact ih hbound hmax cFree cAtom cBound hcompat idxL idxR hidxL_inj
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    dsimp only [toPartitionedFOL]
    rw [PartitionedFOL.isLeftSubdyadicBound_and]
    rw [maxArity_and, max_le_iff] at hmax
    exact ⟨ih₁ hbound.1 hmax.1 _ _ _ _ idxL idxR hidxL_inj,
      ih₂ hbound.2 hmax.2 _ _ _ _ idxL idxR hidxL_inj⟩
  | exists_ ψ ih =>
    dsimp only [toPartitionedFOL]
    by_cases hcb : cBound (Sum.inl ()) = true
    · rw [dite_eq_left hcb, PartitionedFOL.isLeftSubdyadicBound_existsL]
      have hidxL'_inj : ∀ (w₁ w₂ : Fin (_ + 1))
          (hw₁ : Fin.cases (cBound (Sum.inl ())) cFree w₁ = true)
          (hw₂ : Fin.cases (cBound (Sum.inl ())) cFree w₂ = true),
          (if hw0 : w₁ = 0 then (⟨0, Nat.succ_pos mL⟩ : Fin (mL + 1)) else
            (idxL (w₁.pred hw0) (by
              have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
                (Fin.succ_pred w₁ hw0).symm
              rw [hw₁] at h1; exact h1.symm)).succ) =
          (if hw0 : w₂ = 0 then ⟨0, Nat.succ_pos mL⟩ else
            (idxL (w₂.pred hw0) (by
              have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
                (Fin.succ_pred w₂ hw0).symm
              rw [hw₂] at h1; exact h1.symm)).succ) →
          w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂ heq
        by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0
        · exact h1.trans h2.symm
        · subst h1; simp only [↓reduceDIte, dite_eq_right h2] at heq
          exact False.elim (Fin.succ_ne_zero _ heq.symm)
        · subst h2; simp only [dite_eq_right h1, ↓reduceDIte] at heq
          exact False.elim (Fin.succ_ne_zero _ heq)
        · simp only [dite_eq_right h1, dite_eq_right h2, Fin.succ_inj] at heq
          have hp := hidxL_inj _ _ _ _ heq
          rw [← Fin.succ_pred w₁ h1, ← Fin.succ_pred w₂ h2, hp]
      refine ⟨?_, ih hbound.2 hmax _ _ _ _ _ _ hidxL'_inj⟩
      refine (le_of_eq ?_).trans hbound.1
      refine (congrArg (PartitionedFOL.varOccL _) ?_).trans
        (toPartitionedFOL_varOccL_apply ψ _ _ _ _ _ _ hidxL'_inj 0 (by simp [hcb]))
      simp
    · rw [dite_eq_right hcb, PartitionedFOL.isLeftSubdyadicBound_existsR]
      have hidxL'_inj : ∀ (w₁ w₂ : Fin (_ + 1))
          (hw₁ : Fin.cases (cBound (Sum.inl ())) cFree w₁ = true)
          (hw₂ : Fin.cases (cBound (Sum.inl ())) cFree w₂ = true),
          idxL (w₁.pred (fun h ↦ by subst h; simp [hcb] at hw₁)) (by
            have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
              (Fin.succ_pred w₁ (fun h ↦ by subst h; simp [hcb] at hw₁)).symm
            rw [hw₁] at h1; exact h1.symm) =
          idxL (w₂.pred (fun h ↦ by subst h; simp [hcb] at hw₂)) (by
            have h1 := congrArg (Fin.cases (cBound (Sum.inl ())) cFree)
              (Fin.succ_pred w₂ (fun h ↦ by subst h; simp [hcb] at hw₂)).symm
            rw [hw₂] at h1; exact h1.symm) →
          w₁ = w₂ := by
        intro w₁ w₂ hw₁ hw₂ heq
        have h1 : w₁ ≠ 0 := fun h ↦ by subst h; simp [hcb] at hw₁
        have h2 : w₂ ≠ 0 := fun h ↦ by subst h; simp [hcb] at hw₂
        have hp := hidxL_inj _ _ _ _ heq
        rw [← Fin.succ_pred w₁ h1, ← Fin.succ_pred w₂ h2, hp]
      exact ih hbound.2 hmax _ _ _ _ _ _ hidxL'_inj

/-- Every explicated first-order formula `φ : ExplicatedFOL D 3` over monads and dyads
(`φ.maxArity ≤ 2`) has an isolated external place `p₀ : Fin 3` separated from the remaining two
places `p₁, p₂ : Fin 3`, inducing an equivalent `PartitionedFOL D 1 2` formula whose left cluster
has at most one free occurrence of `0` and satisfies `IsLeftSubdyadicBound`. -/
theorem exists_isolated_port_partitioned (φ : ExplicatedFOL D 3)
    (hexp : φ.IsExplicated) (hmax : φ.maxArity ≤ 2) :
    ∃ (p₀ p₁ p₂ : Fin 3) (ψ : PartitionedFOL D 1 2),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ψ.varOccL 0 ≤ 1 ∧ ψ.IsLeftSubdyadicBound ∧
      ∀ x : Fin 3 → D, φ.eval x ↔ ψ.eval ![x p₀] ![x p₁, x p₂] := by
  classical
  obtain ⟨qa, qb, hnotab⟩ := φ.not_all_ports_reachable_of_maxArity_le_two (le_refl 3) hexp hmax
  have hiso : ∃ p₀ p₁ p₂ : Fin 3,
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ¬ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p₁) ∧
      ¬ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p₂) := by
    by_cases h01 : (incGraph φ).Reachable (Sum.inr 0) (Sum.inr 1)
    · have hn20 : ¬ (incGraph φ).Reachable (Sum.inr 2) (Sum.inr 0) := by
        intro h20
        apply hnotab
        have hall : ∀ p : Fin 3, (incGraph φ).Reachable (Sum.inr 0) (Sum.inr p) := by
          intro p; fin_cases p
          · exact SimpleGraph.Reachable.refl _
          · exact h01
          · exact h20.symm
        exact (hall qa).symm.trans (hall qb)
      have hn21 : ¬ (incGraph φ).Reachable (Sum.inr 2) (Sum.inr 1) :=
        fun h21 ↦ hn20 (h21.trans h01.symm)
      exact ⟨2, 0, 1, by decide, by decide, by decide, hn20, hn21⟩
    · by_cases h02 : (incGraph φ).Reachable (Sum.inr 0) (Sum.inr 2)
      · have hn12 : ¬ (incGraph φ).Reachable (Sum.inr 1) (Sum.inr 2) :=
          fun h12 ↦ h01 (h02.trans h12.symm)
        exact ⟨1, 0, 2, by decide, by decide, by decide, fun h10 ↦ h01 h10.symm, hn12⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h02⟩
  obtain ⟨p₀, p₁, p₂, hp01, hp02, hp12, hn01, hn02⟩ := hiso
  have hcover : ∀ v : Fin 3, v = p₀ ∨ v = p₁ ∨ v = p₂ := by
    intro v
    fin_cases p₀ <;> fin_cases p₁ <;> fin_cases p₂ <;> fin_cases v <;>
      (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
        contradiction)
  let cFree : Fin 3 → Bool := fun p ↦ decide ((incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p))
  let cAtom : AtomNode φ → Bool :=
    fun u ↦ decide ((incGraph φ).Reachable (Sum.inr p₀) (Sum.inl u))
  let cBound : BoundNode φ → Bool := fun b ↦
    decide (∃ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      φ.atomVar u j = Sum.inr b ∧ (incGraph φ).Reachable (Sum.inr p₀) (Sum.inl u))
  have hcompat : ∀ (u : AtomNode φ) (j : Fin (φ.atomArity u)),
      Sum.elim cFree cBound (φ.atomVar u j) = cAtom u := by
    intro u j
    cases hv : φ.atomVar u j with
    | inl p =>
      dsimp only [Sum.elim_inl, cFree, cAtom]
      rw [decide_eq_decide]
      have hadj : (incGraph φ).Adj (Sum.inl u) (Sum.inr p) := ⟨j, hv⟩
      exact ⟨fun hr ↦ hr.trans (SimpleGraph.Adj.reachable hadj.symm),
        fun hr ↦ hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    | inr b =>
      dsimp only [Sum.elim_inr, cBound, cAtom]
      rw [decide_eq_decide]
      constructor
      · rintro ⟨u', j', hv', hr'⟩
        by_cases hu : u' = u
        · exact hu ▸ hr'
        · have hadj : (incGraph φ).Adj (Sum.inl u') (Sum.inl u) := ⟨hu, j', j, b, hv', hv⟩
          exact hr'.trans (SimpleGraph.Adj.reachable hadj)
      · intro hr
        exact ⟨u, j, hv, hr⟩
  have hcFree_eq : ∀ v : Fin 3, cFree v = true → v = p₀ := by
    intro v hv
    simp only [cFree, decide_eq_true_eq] at hv
    rcases hcover v with rfl | rfl | rfl
    · rfl
    · exact False.elim (hn01 hv)
    · exact False.elim (hn02 hv)
  let idxL : ∀ v : Fin 3, cFree v = true → Fin 1 := fun _ _ ↦ 0
  let idxR : ∀ v : Fin 3, cFree v = false → Fin 2 := fun v _ ↦ if v = p₁ then 0 else 1
  have hidxL_inj : ∀ (v₁ v₂ : Fin 3) (hv₁ : cFree v₁ = true) (hv₂ : cFree v₂ = true),
      idxL v₁ hv₁ = idxL v₂ hv₂ → v₁ = v₂ :=
    fun v₁ v₂ hv₁ hv₂ _ ↦ (hcFree_eq v₁ hv₁).trans (hcFree_eq v₂ hv₂).symm
  let ψ := toPartitionedFOL φ cFree cAtom cBound hcompat idxL idxR
  have hp₀_true : cFree p₀ = true := by simp [cFree]
  have hocc : ψ.varOccL 0 ≤ 1 := by
    have heq := toPartitionedFOL_varOccL_apply φ cFree cAtom cBound hcompat idxL idxR
      hidxL_inj p₀ hp₀_true
    exact heq.le.trans (hexp.2 p₀)
  have hsubd : ψ.IsLeftSubdyadicBound :=
    toPartitionedFOL_isLeftSubdyadicBound φ hexp.1 hmax cFree cAtom cBound hcompat idxL idxR
      hidxL_inj
  refine ⟨p₀, p₁, p₂, ψ, hp01, hp02, hp12, hocc, hsubd, fun x ↦ ?_⟩
  refine (toPartitionedFOL_eval φ cFree cAtom cBound hcompat idxL idxR x
    ![x p₀] ![x p₁, x p₂] ?_ ?_).symm
  · intro v hv
    rcases hcFree_eq v hv with rfl
    rfl
  · intro v hv
    rcases hcover v with rfl | rfl | rfl
    · exfalso; rw [hp₀_true] at hv; exact Bool.noConfusion hv
    · simp [idxR]
    · simp [idxR, hp12.symm]

private theorem card_atomArity_eq_three {m : ℕ} (φ : ExplicatedFOL D m) :
    (Finset.univ.filter (fun u : AtomNode φ ↦ φ.atomArity u = 3)).card = φ.triadCount := by
  classical
  induction φ with
  | @atom _ k P args hinj =>
    rw [triadCount_atom]
    by_cases hk : k = 3
    · rw [ite_eq_left hk]
      have hf : (Finset.univ.filter (fun u : AtomNode (atom P args hinj) ↦
          (atom P args hinj).atomArity u = 3)) = {()} := by
        ext ⟨⟩; simp [hk]
      rw [hf, Finset.card_singleton]
    · rw [ite_eq_right hk]
      have hf : (Finset.univ.filter (fun u : AtomNode (atom P args hinj) ↦
          (atom P args hinj).atomArity u = 3)) = ∅ := by
        ext ⟨⟩; simp [hk]
      rw [hf, Finset.card_empty]
  | not ψ ih => exact ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [triadCount_and, ← ih₁, ← ih₂, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Fintype.card_subtype, ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun u ↦ match u with
          | ⟨Sum.inl u₁, h⟩ => Sum.inl ⟨u₁, h⟩
          | ⟨Sum.inr u₂, h⟩ => Sum.inr ⟨u₂, h⟩
        invFun := fun s ↦ match s with
          | Sum.inl ⟨u₁, h⟩ => ⟨Sum.inl u₁, h⟩
          | Sum.inr ⟨u₂, h⟩ => ⟨Sum.inr u₂, h⟩
        left_inv := fun u ↦ by rcases u with ⟨_ | _, _⟩ <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  | exists_ ψ ih => exact ih

/-- **Connected-relation triad lower bound**: every subtrivalent explicated first-order formula
representing a connected `n`-ary relation (`n ≥ 3`) contains at least `n - 2` triads
(`n - 2 ≤ φ.triadCount`). -/
theorem le_triadCount_of_not_isDisconnectedRelation {n : ℕ} (hn : 3 ≤ n)
    (φ : ExplicatedFOL D n) (hexp : φ.IsExplicated) (hsub : φ.IsSubtrivalent)
    (hconn : ¬ IsDisconnectedRelation φ.eval) :
    n - 2 ≤ φ.triadCount := by
  classical
  let G := skeletonEG hn φ hexp
  let _ : Fintype G.V := G.instFintypeV
  let _ : Fintype G.E := G.instFintypeE
  have hsubG : G.IsSubtrivalent := by
    rw [PositiveExplicatedEG.isSubtrivalent_def]
    dsimp only [G, skeletonEG]
    rintro (u | _)
    · exact (φ.atomArity_le_maxArity u).trans hsub
    · dsimp only; omega
  have hternG : G.ternarity = φ.triadCount := by
    rw [PositiveExplicatedEG.ternarity_def, ← card_atomArity_eq_three φ,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun v ↦ match v with
          | ⟨Sum.inl u, h⟩ => ⟨u, h⟩
          | ⟨Sum.inr _, h⟩ => by dsimp only [G, skeletonEG] at h; omega
        invFun := fun ⟨u, h⟩ ↦ ⟨Sum.inl u, h⟩
        left_inv := fun v ↦ by
          rcases v with ⟨u | _, h⟩
          · rfl
          · dsimp only [G, skeletonEG] at h; omega
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hall_inc : ∀ p₀ p₁ : Fin n, (incGraph φ).Reachable (Sum.inr p₀) (Sum.inr p₁) := by
    intro p₀ p₁
    by_contra hnot
    exact hconn (φ.isDisconnectedRelation_of_not_reachable p₀ p₁ hnot)
  let vInl (u : AtomNode φ) : G.V := Sum.inl u
  let mapVert : AtomNode φ ⊕ Fin n → G.V ⊕ Fin n := Sum.map vInl id
  have hadj_map : ∀ a b : AtomNode φ ⊕ Fin n,
      (incGraph φ).Adj a b → G.graph.Adj (mapVert a) (mapVert b) := by
    rintro (u₁ | q₁) (u₂ | q₂) hadj
    · obtain ⟨hne, j₁, j₂, bv, hv₁, hv₂⟩ := hadj
      have hcard_le : ({⟨u₁, j₁⟩, ⟨u₂, j₂⟩} :
          Finset (Σ u : AtomNode φ, Fin (φ.atomArity u))).card ≤
          (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
            φ.atomVar p.1 p.2 = Sum.inr bv)).card := by
        refine Finset.card_le_card (fun p hp ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hp with rfl | rfl <;> assumption
      have hpair_ne : (⟨u₁, j₁⟩ : Σ u : AtomNode φ, Fin (φ.atomArity u)) ≠ ⟨u₂, j₂⟩ :=
        fun h ↦ hne (congrArg Sigma.fst h)
      rw [Finset.card_pair hpair_ne] at hcard_le
      have hle2 := card_places_bound_le_two φ hexp.1 bv
      have hb2 : (Finset.univ.filter (fun p : Σ u : AtomNode φ, Fin (φ.atomArity u) ↦
          φ.atomVar p.1 p.2 = Sum.inr bv)).card = 2 := by omega
      refine (G.graph_adj_inl_inl (vInl u₁) (vInl u₂)).mpr
        ⟨fun h ↦ hne (by dsimp only [vInl] at h; exact Sum.inl.inj h),
          j₁, j₂, (Sum.inl ⟨bv, hb2⟩ : G.E), ?_, ?_⟩
      · dsimp only [vInl, G, skeletonEG]; rw [hv₁]; dsimp only; rw [dite_eq_left hb2]
      · dsimp only [vInl, G, skeletonEG]; rw [hv₂]; dsimp only; rw [dite_eq_left hb2]
    · obtain ⟨j, hj⟩ := hadj
      refine (G.graph_adj_inl_inr (vInl u₁) q₂).mpr ⟨j, ?_⟩
      dsimp only [vInl, G, skeletonEG]; rw [hj]
    · obtain ⟨j, hj⟩ := hadj
      refine (G.graph_adj_inr_inl q₁ (vInl u₂)).mpr ⟨j, ?_⟩
      dsimp only [vInl, G, skeletonEG]; rw [hj]
    · exact False.elim hadj
  have hreach_map : ∀ a b : AtomNode φ ⊕ Fin n,
      (incGraph φ).Reachable a b → G.graph.Reachable (mapVert a) (mapVert b) := by
    rintro a b ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hstep _ ih => exact (SimpleGraph.Adj.reachable (hadj_map _ _ hstep)).trans ih
  have hallG : ∀ p₀ p₁ : Fin n, G.graph.Reachable (Sum.inr p₀) (Sum.inr p₁) :=
    fun p₀ p₁ ↦ hreach_map (Sum.inr p₀) (Sum.inr p₁) (hall_inc p₀ p₁)
  have heval_eq : G.eval = pluridentity Bool n := by
    ext x
    simp only [PositiveExplicatedEG.eval_def, pluridentity_def]
    constructor
    · rintro ⟨y, hy⟩ i j
      let valOf : G.V ⊕ Fin n → Bool := fun a ↦ match a with
        | Sum.inr p => x p
        | Sum.inl v =>
          if h : 0 < G.arity v then Sum.elim x y (G.port ⟨v, ⟨0, h⟩⟩) else true
      have hplace : ∀ (v : G.V) (k : Fin (G.arity v)),
          Sum.elim x y (G.port ⟨v, k⟩) = valOf (Sum.inl v) := by
        intro v k
        have hpos : 0 < G.arity v := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
        dsimp only [valOf]
        rw [dite_eq_left hpos]
        have hyv := hy v
        dsimp only [G, skeletonEG] at hyv
        exact hyv k ⟨0, hpos⟩
      have hadj_eq : ∀ a b : G.V ⊕ Fin n, G.graph.Adj a b → valOf a = valOf b := by
        rintro (v₁ | p₁) (v₂ | p₂) hadj
        · obtain ⟨_, j₁, j₂, e, hp₁, hp₂⟩ := (G.graph_adj_inl_inl v₁ v₂).mp hadj
          rw [← hplace v₁ j₁, ← hplace v₂ j₂, hp₁, hp₂]
        · obtain ⟨j, hp⟩ := (G.graph_adj_inl_inr v₁ p₂).mp hadj
          rw [← hplace v₁ j, hp]; rfl
        · obtain ⟨j, hp⟩ := (G.graph_adj_inr_inl p₁ v₂).mp hadj
          rw [← hplace v₂ j, hp]; rfl
        · exact False.elim ((G.graph_adj_inr_inr p₁ p₂).mp hadj)
      have hreach_eq : ∀ a b : G.V ⊕ Fin n, G.graph.Reachable a b → valOf a = valOf b := by
        rintro a b ⟨w⟩
        induction w with
        | nil => rfl
        | cons hstep _ ih => exact (hadj_eq _ _ hstep).trans ih
      exact hreach_eq (Sum.inr i) (Sum.inr j) (hallG i j)
    · intro hx
      let p₀ : Fin n := ⟨0, by omega⟩
      refine ⟨fun _ ↦ x p₀, fun v ↦ ?_⟩
      change pluridentity Bool (G.arity v) _
      intro k₁ k₂
      dsimp only
      cases hp₁ : G.port ⟨v, k₁⟩ with
      | inl q₁ =>
        cases hp₂ : G.port ⟨v, k₂⟩ with
        | inl q₂ => simp [hx q₁ q₂]
        | inr _ => simp [hx q₁ p₀]
      | inr _ =>
        cases hp₂ : G.port ⟨v, k₂⟩ with
        | inl q₂ => simp [hx p₀ q₂]
        | inr _ => rfl
  have hndG : ¬ IsDegenerate G.eval := fun hdeg ↦
    not_isDegenerate_pluridentity (D := Bool) (heval_eq ▸ hdeg)
  have hpos_le : n - 2 ≤ positiveTernarity G.eval :=
    le_positiveTernarity_of_not_isDegenerate hn hndG ⟨G, hsubG, rfl⟩
  have htern_ge : positiveTernarity G.eval ≤ G.ternarity := by
    rw [positiveTernarity_def]
    exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨G, hsubG, rfl, rfl⟩
  omega

end ExplicatedFOL

/-- **Invariant General Irreducibility Theorem**: any `n`-ary relation (`n ≥ 3`) representable by
an explicated first-order formula over monads and dyads is disconnected (`IsDisconnectedRelation`).
Contrapositively, no connected triad is generally reducible to monads and dyads. -/
theorem general_irreducibility_triad {D : Type u} {n : ℕ} {R : Relation D n}
    (hn : 3 ≤ n) (hred : IsGenerallyReducibleTo R 2) :
    IsDisconnectedRelation R := by
  obtain ⟨φ, hexp, hmax, rfl⟩ := hred
  obtain ⟨p₀, p₁, hnot⟩ := φ.not_all_ports_reachable_of_maxArity_le_two hn hexp hmax
  exact φ.isDisconnectedRelation_of_not_reachable p₀ p₁ hnot

/-! ### Connectedness and general irreducibility of `I_n` on infinite domains -/

/-- On an infinite domain `D`, no pluridentity `I_n` admits a Partitioned Disjunctive Form over
any nontrivial bipartition. -/
theorem not_isInPDF_pluridentity_of_infinite {D : Type u} [Infinite D] {n : ℕ}
    (bp : NontrivialBipartition n) :
    ¬ IsInPDF (pluridentity D n) bp := by
  rintro ⟨k, P, Q, hPQ⟩
  have hex : ∀ d : D, ∃ i : Fin k, P i (fun _ : bp.left ↦ d) ∧ Q i (fun _ : bp.right ↦ d) := by
    intro d
    exact (hPQ (fun _ : Fin n ↦ d)).mp (fun _ _ ↦ rfl)
  choose f hfP hfQ using hex
  obtain ⟨d₁, d₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  let i₀ := f d₁
  have hP₁ : P i₀ (fun _ : bp.left ↦ d₁) := hfP d₁
  have hQ₂ : Q i₀ (fun _ : bp.right ↦ d₂) := by
    have h := hfQ d₂
    rwa [← hfeq] at h
  classical
  let z : Fin n → D := fun j ↦ if j ∈ bp.left then d₁ else d₂
  have hzL : (fun a : bp.left ↦ z a.1) = fun _ ↦ d₁ := by
    ext a; simp [z, a.2]
  have hzR : (fun b : bp.right ↦ z b.1) = fun _ ↦ d₂ := by
    ext b
    have hbnot : b.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint b.2
    simp [z, hbnot]
  have hz : pluridentity D n z := (hPQ z).mpr ⟨i₀, hzL ▸ hP₁, hzR ▸ hQ₂⟩
  obtain ⟨a₀, ha₀⟩ := bp.left_nonempty
  obtain ⟨b₀, hb₀⟩ := bp.right_nonempty
  have hb₀not : b₀ ∉ bp.left := Finset.disjoint_right.mp bp.disjoint hb₀
  have heq := hz a₀ b₀
  simp only [z, ha₀, hb₀not, ↓reduceIte] at heq
  exact hne heq

/-- On an infinite domain `D`, every pluridentity `I_n` is connected
(`¬ IsDisconnectedRelation`). -/
theorem not_isDisconnectedRelation_pluridentity_of_infinite {D : Type u} [Infinite D] (n : ℕ) :
    ¬ IsDisconnectedRelation (pluridentity D n) := by
  intro hdisc
  obtain ⟨bp, hpdf⟩ := hdisc.exists_isInPDF
  exact not_isInPDF_pluridentity_of_infinite bp hpdf

/-- On an infinite domain `D`, every pluridentity `I_n` (`n ≥ 3`) — and in particular teridentity
`I_3` — is generally irreducible to monads and dyads. -/
theorem pluridentity_generally_irreducible_of_infinite {D : Type u} [Infinite D] {n : ℕ}
    (hn : 3 ≤ n) :
    ¬ IsGenerallyReducibleTo (pluridentity D n) 2 := by
  intro hred
  exact not_isDisconnectedRelation_pluridentity_of_infinite n
    (general_irreducibility_triad hn hred)

/-! ### Delta-function decomposition and disconnectedness of finite relations -/

/-- **Delta-function decomposition of a finite relation**: any `n`-ary relation `R` whose
extension is a finite set `S : Finset (Fin n → D)` decomposes as
`R(x) ↔ ∃ a ∈ S, ∀ i : Fin n, δ_{a_i}(x_i)`. -/
theorem delta_decomposition {D : Type u} {n : ℕ} {R : Relation D n}
    (S : Finset (Fin n → D)) (hS : ∀ x : Fin n → D, R x ↔ x ∈ S) (x : Fin n → D) :
    R x ↔ ∃ a ∈ S, ∀ i : Fin n, deltaMonad (a i) ![x i] := by
  rw [hS]
  simp only [deltaMonad_apply, Matrix.cons_val_zero]
  constructor
  · intro hx
    exact ⟨x, hx, fun _ ↦ rfl⟩
  · rintro ⟨a, haS, haeq⟩
    have hax : a = x := funext haeq
    rwa [← hax]

/-- Every finite `n`-ary relation (`n ≥ 2`) whose extension is a `Finset` is disconnected, since
its delta-function decomposition expresses it in Partitioned Disjunctive Form across any nontrivial
bipartition. -/
theorem isDisconnectedRelation_of_finset {D : Type u} {n : ℕ} (hn : 2 ≤ n)
    {R : Relation D n} (S : Finset (Fin n → D)) (hS : ∀ x : Fin n → D, R x ↔ x ∈ S) :
    IsDisconnectedRelation R := by
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hp₁ : p₁ ∈ Finset.univ.erase p₀ := by
    rw [Finset.mem_erase]
    exact ⟨by intro h; have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega,
      Finset.mem_univ p₁⟩
  let bp : NontrivialBipartition n :=
    { left := {p₀}
      right := Finset.univ.erase p₀
      left_nonempty := ⟨p₀, Finset.mem_singleton_self p₀⟩
      right_nonempty := ⟨p₁, hp₁⟩
      disjoint := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p₀ Finset.univ)
      union_eq := by
        ext p
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
          and_true]
        exact ⟨fun _ ↦ trivial, fun _ ↦ eq_or_ne p p₀⟩ }
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine isDisconnectedRelation_of_isInPDF (bp := bp)
    ⟨S.card,
      fun i xL ↦ ∀ a : bp.left, xL a = (e i).1 a.1,
      fun i xR ↦ ∀ b : bp.right, xR b = (e i).1 b.1,
      fun x ↦ ?_⟩
  rw [hS]
  constructor
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, fun a ↦ ?_, fun b ↦ ?_⟩ <;> simp
  · rintro ⟨i, hL, hR⟩
    have hx : x = (e i).1 := by
      ext p
      by_cases hp : p = p₀
      · subst hp
        exact hL ⟨p₀, Finset.mem_singleton_self p₀⟩
      · exact hR ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩
    rw [hx]
    exact (e i).2

/-- On a finite domain `D`, every `n`-ary relation (`n ≥ 2`) is disconnected. -/
theorem isDisconnectedRelation_of_finite {D : Type u} [Finite D] {n : ℕ} (hn : 2 ≤ n)
    (R : Relation D n) :
    IsDisconnectedRelation R := by
  classical
  cases nonempty_fintype D
  exact isDisconnectedRelation_of_finset hn (Finset.univ.filter R) (fun x ↦ by simp)

/-- On a finite domain `D`, every pluridentity `I_n` (`n ≥ 2`) — including finite teridentity
`I_3` — is disconnected. -/
theorem isDisconnectedRelation_pluridentity_of_finite (D : Type u) [Finite D] {n : ℕ}
    (hn : 2 ≤ n) :
    IsDisconnectedRelation (pluridentity D n) :=
  isDisconnectedRelation_of_finite hn (pluridentity D n)

/-- Contrapositively, if a domain `D` admits a connected `n`-ary relation for `n ≥ 2`, then `D`
is infinite. -/
theorem infinite_of_not_isDisconnectedRelation {D : Type u} {n : ℕ} (hn : 2 ≤ n)
    {R : Relation D n} (hconn : ¬ IsDisconnectedRelation R) :
    Infinite D := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact hconn (isDisconnectedRelation_of_finite hn R)

end Papers.arxiv_2406_14058
