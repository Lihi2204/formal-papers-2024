module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12876.SplittingOff

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Integer Preflow-to-Branchings Decomposition (Bang-Jensen–Frank–Jackson)

Proves the integer version of the Bang-Jensen–Frank–Jackson (1995) preflow decomposition theorem
unconditionally under standard Lean axioms by induction on `|V|`, using `exists_complete_split_off`
(from `SplittingOff.lean`), min-depth unsplitting, and Hall's marriage theorem.

## Main results

- `exists_nat_branching_decomposition_of_preflow`: any loopless integer `r`-preflow with
  `connNat cap r v ≤ K` for all `v ≠ r` decomposes into `K` `r`-branchings respecting arc
  capacities and covering every `v ≠ r` at least `connNat cap r v` times.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section BranchingParentAPI

variable {V : Type*}

/-- Constructing an `r`-branching from a parent function `p : V → V` fixing `r` whose non-fixed
vertices all reach `r`. -/
private theorem isRootedBranching_branchingDigraph [Finite V] {D : Digraph V} {r : V} {p : V → V}
    (hpr : p r = r) (hD : ∀ v, p v ≠ v → D.Adj (p v) v)
    (hreach : ∀ v, p v ≠ v → ∃ k : ℕ, p^[k] v = r) :
    IsRootedBranching D r (Digraph.branchingDigraph p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨hne, rfl⟩ := Digraph.branchingDigraph_adj.1 huv
    exact hD v hne
  · rw [Digraph.isBranching_branchingDigraph_iff]
    intro v
    by_cases hv : p v = v
    · exact ⟨0, hv⟩
    · obtain ⟨k, hk⟩ := hreach v hv
      exact ⟨k, hk.symm ▸ hpr⟩
  · intro u hu
    exact (Digraph.branchingDigraph_adj.1 hu).1 hpr
  · intro u v huv
    obtain ⟨hne, rfl⟩ := Digraph.branchingDigraph_adj.1 huv
    obtain ⟨k, hk⟩ := hreach v hne
    have hstep : ∀ m : ℕ, ∀ x : V, p^[m] x = r →
        Relation.ReflTransGen (Digraph.branchingDigraph p).Adj r x := by
      intro m
      induction m with
      | zero => intro x hx; change x = r at hx; rw [hx]
      | succ m ih =>
        intro x hx
        by_cases hpx : p x = x
        · have hfix : ∀ t : ℕ, p^[t] x = x := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht => rw [Function.iterate_succ_apply', iht, hpx]
          rw [hfix (m + 1)] at hx
          rw [hx]
        · have hm : p^[m] (p x) = r := by rwa [← Function.iterate_succ_apply]
          exact (ih (p x) hm).tail (Digraph.branchingDigraph_adj.2 ⟨hpx, rfl⟩)
    cases k with
    | zero =>
      change v = r at hk
      subst hk
      exact (hne hpr).elim
    | succ m =>
      have hm : p^[m] (p v) = r := by rwa [← Function.iterate_succ_apply]
      exact hstep m (p v) hm

/-- Vertices reachable from `r` in `branchingDigraph p` are precisely `r` and the non-fixed points
of `p`. -/
private theorem mem_branchingVerts_branchingDigraph [Fintype V] {r : V} {p : V → V}
    (hpr : p r = r) (hreach : ∀ v, p v ≠ v → ∃ k : ℕ, p^[k] v = r) (v : V) :
    v ∈ branchingVerts r (Digraph.branchingDigraph p) ↔ v = r ∨ p v ≠ v := by
  rw [mem_branchingVerts]
  constructor
  · intro hr
    rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨u, _, huv⟩
    · exact Or.inl rfl
    · exact Or.inr (Digraph.branchingDigraph_adj.1 huv).1
  · rintro (rfl | hne)
    · exact Relation.ReflTransGen.refl
    · obtain ⟨k, hk⟩ := hreach v hne
      have hstep : ∀ m : ℕ, ∀ x : V, p^[m] x = r →
          Relation.ReflTransGen (Digraph.branchingDigraph p).Adj r x := by
        intro m
        induction m with
        | zero => intro x hx; change x = r at hx; rw [hx]
        | succ m ih =>
          intro x hx
          by_cases hpx : p x = x
          · have hfix : ∀ t : ℕ, p^[t] x = x := by
              intro t
              induction t with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply', iht, hpx]
            rw [hfix (m + 1)] at hx
            rw [hx]
          · have hm : p^[m] (p x) = r := by rwa [← Function.iterate_succ_apply]
            exact (ih (p x) hm).tail (Digraph.branchingDigraph_adj.2 ⟨hpx, rfl⟩)
      exact hstep k v hk

/-- Every `r`-branching `B` has a parent function `p` and depth function `d` with
`B = branchingDigraph p`, `p r = r`, and `B.Adj u v → d u + 1 = d v`. -/
private theorem exists_parent_depth_of_isRootedBranching [Fintype V] {D B : Digraph V} {r : V}
    (hB : IsRootedBranching D r B) :
    ∃ (p : V → V) (d : V → ℕ),
      p r = r ∧
      Digraph.branchingDigraph p = B ∧
      d r = 0 ∧
      (∀ v, v ∈ branchingVerts r B → p^[d v] v = r) ∧
      (∀ u v, B.Adj u v → p v = u ∧ d u + 1 = d v) ∧
      (∀ v, v ∉ branchingVerts r B → p v = v) := by
  classical
  let p : V → V := fun v ↦ if h : ∃ u, B.Adj u v then h.choose else v
  have hpr : p r = r := by
    have hno : ¬ ∃ u, B.Adj u r := fun ⟨u, hu⟩ ↦ hB.no_in_root u hu
    simp [p, hno]
  have hp_adj : ∀ u v, B.Adj u v → p v = u ∧ u ≠ v := by
    intro u v huv
    have hex : ∃ x, B.Adj x v := ⟨u, huv⟩
    have hpu : p v = hex.choose := by simp [p, hex]
    have h1 : B.Adj (p v) v := hpu ▸ hex.choose_spec
    have heq : p v = u := hB.isBranching.1 h1 huv
    have hne : u ≠ v := fun h ↦ hB.isBranching.2 (h ▸ Relation.TransGen.single huv)
    exact ⟨heq, hne⟩
  have hB_eq : Digraph.branchingDigraph p = B := by
    ext u v
    rw [Digraph.branchingDigraph_adj]
    constructor
    · rintro ⟨hne, rfl⟩
      by_cases hex : ∃ x, B.Adj x v
      · have hpu : p v = hex.choose := by simp [p, hex]
        rw [hpu]; exact hex.choose_spec
      · have : p v = v := by simp [p, hex]
        exact (hne this).elim
    · intro huv
      obtain ⟨heq, hne⟩ := hp_adj u v huv
      exact ⟨heq.symm ▸ hne, heq⟩
  have hreach_iter : ∀ v, v ∈ branchingVerts r B → ∃ k : ℕ, p^[k] v = r := by
    intro v hv
    rw [mem_branchingVerts] at hv
    induction hv with
    | refl => exact ⟨0, rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨hpy, _⟩ := hp_adj x y hxy
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hpy, hk]⟩
  let d : V → ℕ := fun v ↦ if hv : v ∈ branchingVerts r B then Nat.find (hreach_iter v hv) else 0
  have hd_spec : ∀ v, v ∈ branchingVerts r B → p^[d v] v = r := by
    intro v hv
    simp only [d, hv, ↓reduceDIte]
    exact Nat.find_spec (hreach_iter v hv)
  have hd_min : ∀ v, v ∈ branchingVerts r B → ∀ k, p^[k] v = r → d v ≤ k := by
    intro v hv k hk
    simp only [d, hv, ↓reduceDIte]
    exact Nat.find_min' (hreach_iter v hv) hk
  have hd_step : ∀ u v, B.Adj u v → p v = u ∧ d u + 1 = d v := by
    intro u v huv
    obtain ⟨hpv, hne⟩ := hp_adj u v huv
    have hu_mem : u ∈ branchingVerts r B := mem_branchingVerts.2 (hB.reachable_tail u v huv)
    have hv_mem : v ∈ branchingVerts r B :=
      mem_branchingVerts.2 ((hB.reachable_tail u v huv).tail huv)
    have hle1 : d v ≤ d u + 1 := hd_min v hv_mem (d u + 1)
      (by rw [Function.iterate_succ_apply, hpv]; exact hd_spec u hu_mem)
    have hdv_pos : 0 < d v := by
      by_contra h0
      have h0' : d v = 0 := by omega
      have hvr : v = r := by simpa [h0'] using hd_spec v hv_mem
      exact hB.no_in_root u (hvr ▸ huv)
    have hle2 : d u ≤ d v - 1 := by
      have hspec := hd_spec v hv_mem
      have hEq : d v = (d v - 1) + 1 := by omega
      rw [hEq, Function.iterate_succ_apply, hpv] at hspec
      exact hd_min u hu_mem (d v - 1) hspec
    exact ⟨hpv, by omega⟩
  have hnot_mem : ∀ v, v ∉ branchingVerts r B → p v = v := by
    intro v hv
    by_cases hex : ∃ u, B.Adj u v
    · obtain ⟨u, huv⟩ := hex
      exact (hv (mem_branchingVerts.2 ((hB.reachable_tail u v huv).tail huv))).elim
    · simp [p, hex]
  have hd_root : d r = 0 := Nat.eq_zero_of_le_zero (hd_min r (root_mem_branchingVerts r B) 0 rfl)
  exact ⟨p, d, hpr, hB_eq, hd_root, hd_spec, hd_step, hnot_mem⟩

end BranchingParentAPI

section IntegerDecomposition

/-- Bang-Jensen–Frank–Jackson (1995) decomposition on `Fin n` for loopless integer `r`-preflows. -/
private theorem bjfj_nat_fin :
    ∀ (n : ℕ) (r : Fin n) (cap : Fin n × Fin n → ℕ) (K : ℕ),
      IsNatPreflow r cap → (∀ v, v ≠ r → connNat cap r v ≤ K) →
      ∃ B : Fin K → Digraph (Fin n),
        (∀ i, IsRootedBranching { Adj := fun u v ↦ 1 ≤ cap (u, v) } r (B i)) ∧
        (∀ u v, (@Finset.filter _ (fun i ↦ (B i).Adj u v) (Classical.decPred _)
          Finset.univ).card ≤ cap (u, v)) ∧
        (∀ v, v ≠ r → connNat cap r v ≤
          (Finset.univ.filter fun i ↦ v ∈ branchingVerts r (B i)).card) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r cap K hpref hK
    let Dcap : Digraph (Fin n) := { Adj := fun u v ↦ 1 ≤ cap (u, v) }
    by_cases htriv : (Finset.univ.erase r : Finset (Fin n)) = ∅
    · -- Base case: only vertex is `r`!
      refine ⟨fun _ ↦ ⊥, fun _ ↦ isRootedBranching_bot Dcap r, ?_, ?_⟩
      · intro u v; simp
      · intro v hvr
        have hmem : v ∈ (Finset.univ : Finset (Fin n)).erase r :=
          Finset.mem_erase.2 ⟨hvr, Finset.mem_univ _⟩
        rw [htriv] at hmem
        exact (Finset.notMem_empty v hmem).elim
    · -- Pick `u ≠ r` minimizing `connNat cap r u`.
      have hne_er : ((Finset.univ : Finset (Fin n)).erase r).Nonempty :=
        Finset.nonempty_iff_ne_empty.2 htriv
      obtain ⟨u, hu_er, hu_min⟩ :=
        Finset.exists_min_image ((Finset.univ : Finset (Fin n)).erase r) (connNat cap r) hne_er
      have hur : u ≠ r := (Finset.mem_erase.1 hu_er).1
      set m : ℕ := connNat cap r u
      have hmK : m ≤ K := hK u hur
      -- Step 1: Completely split off all outgoing arcs of `u`.
      obtain ⟨cap_red, splitCap, hp_red, hout0, hsp_loop, hsp_u, hadd, hsp_in, hsp_out, hconn_eq⟩ :=
        exists_complete_split_off hpref hur
      have hred_u_out : ∀ v : Fin n, cap_red (u, v) = 0 := by
        intro v
        have h0 := hout0
        rw [outDegNat_eq_sum _ (hp_red.loopless u)] at h0
        exact (Finset.sum_eq_zero_iff.1 h0) v (Finset.mem_univ v)
      -- Step 2: Restrict `cap_red` to `W := {v : Fin n // v ≠ u}` (equiv `Fin (n - 1)`).
      let W := { v : Fin n // v ≠ u }
      have hcardW : Fintype.card W < n := by
        have h1 : Fintype.card W = ((Finset.univ : Finset (Fin n)).erase u).card := by
          rw [Fintype.card_subtype]
          congr 1; ext v; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
        have hpos : 0 < n := Fin.pos r
        omega
      let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
      let rW : W := ⟨r, hur.symm⟩
      let capW : W × W → ℕ := fun p ↦ cap_red (p.1.1, p.2.1)
      let liftS : Finset W → Finset (Fin n) := fun SW ↦ SW.map ⟨Subtype.val, Subtype.val_injective⟩
      have hinCut_W : ∀ SW : Finset W, inCutNat capW SW = inCutNat cap_red (liftS SW) := by
        intro SW
        rw [inCutNat_eq, inCutNat_eq, arcSumNat_eq, arcSumNat_eq]
        have h1 : ∑ a ∈ Finset.univ \ liftS SW, ∑ b ∈ liftS SW, cap_red (a, b) =
            ∑ a ∈ (Finset.univ \ liftS SW).erase u, ∑ b ∈ liftS SW, cap_red (a, b) := by
          have hu_mem : u ∈ Finset.univ \ liftS SW := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, liftS, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            rintro ⟨v, _, hv⟩
            exact v.2 hv
          rw [← Finset.add_sum_erase _ _ hu_mem]
          have hz : ∑ b ∈ liftS SW, cap_red (u, b) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ hred_u_out b
          omega
        rw [h1]
        refine Finset.sum_bij (fun a _ ↦ a.1) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, liftS,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine ⟨a.2, ?_⟩
          rintro ⟨x, hx, hxa⟩
          exact (Finset.mem_sdiff.1 ha).2 (Subtype.ext hxa ▸ hx)
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro x hx
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, liftS,
            Finset.mem_map, Function.Embedding.coeFn_mk] at hx
          refine ⟨⟨x, hx.1⟩, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hm ↦ hx.2 ⟨⟨x, hx.1⟩, hm,
            rfl⟩⟩, rfl⟩
        · intro a _
          rw [Finset.sum_map]
          rfl
      have hpW : IsNatPreflow rW capW := by
        refine ⟨fun v ↦ hp_red.loopless v.1, fun v hvr ↦ ?_⟩
        have hvr' : v.1 ≠ r := fun h ↦ hvr (Subtype.ext h)
        have hinW : inDegNat capW v = inDegNat cap_red v.1 := by
          rw [inDegNat_eq, inDegNat_eq, hinCut_W]
          simp [liftS]
        have houtW : outDegNat capW v ≤ outDegNat cap_red v.1 := by
          rw [outDegNat_eq_sum capW (hp_red.loopless v.1),
            outDegNat_eq_sum cap_red (hp_red.loopless v.1)]
          have heq : ∑ b : W, cap_red (v.1, b.1) =
              ∑ b ∈ (Finset.univ : Finset (Fin n)).erase u, cap_red (v.1, b) := by
            refine Finset.sum_bij (fun b _ ↦ b.1) (fun b _ ↦ Finset.mem_erase.2 ⟨b.2,
              Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [heq]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset u Finset.univ)
        exact houtW.trans ((hp_red.excess v.1 hvr').trans hinW.symm.le)
      have hconnW : ∀ v : W, v ≠ rW → connNat capW rW v = connNat cap r v.1 := by
        intro v hvr
        have hvr' : v.1 ≠ r := fun h ↦ hvr (Subtype.ext h)
        rw [← hconn_eq v.1 hvr' v.2]
        apply le_antisymm
        · obtain ⟨S, hvS, hrS, hSmin⟩ := exists_min_cut_connNat cap_red hvr'
          let S' := S.erase u
          have hle_er : inCutNat cap_red S' ≤ inCutNat cap_red S := by
            dsimp only [S']
            by_cases huS : u ∈ S
            · have hbal := inCutNat_erase_eq cap_red huS
              have hzero : arcSumNat cap_red {u} (S.erase u) = 0 := by
                rw [arcSumNat_eq, Finset.sum_singleton]
                exact Finset.sum_eq_zero fun x _ ↦ hred_u_out x
              omega
            · rw [Finset.erase_eq_of_notMem huS]
          let SW : Finset W := Finset.univ.filter fun w ↦ w.1 ∈ S'
          have hlift : liftS SW = S' := by
            ext x
            simp only [liftS, SW, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨w, hw, rfl⟩; exact hw
            · intro hx
              have hxu : x ≠ u := (Finset.mem_erase.1 hx).1
              exact ⟨⟨x, hxu⟩, hx, rfl⟩
          have hvSW : v ∈ SW :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨v.2, hvS⟩⟩
          have hrSW : rW ∉ SW := fun h ↦ hrS (Finset.mem_of_mem_erase (Finset.mem_filter.1 h).2)
          have h1 := connNat_le_inCutNat capW hvSW hrSW
          rw [hinCut_W, hlift] at h1
          omega
        · rw [le_connNat_iff _ hvr]
          intro SW hvSW hrSW
          rw [hinCut_W]
          have hvL : v.1 ∈ liftS SW := Finset.mem_map.2 ⟨v, hvSW, rfl⟩
          have hrL : r ∉ liftS SW := by
            simp only [liftS, Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro ⟨w, hw, hwr⟩
            have hw_eq : w = rW := Subtype.ext hwr
            exact hrSW (hw_eq ▸ hw)
          exact connNat_le_inCutNat cap_red hvL hrL
      -- Transport `capW` to `Fin (Fintype.card W)`, apply `ih`, and transport back to `W`!
      let capF : Fin (Fintype.card W) × Fin (Fintype.card W) → ℕ :=
        fun p ↦ capW (eW.symm p.1, eW.symm p.2)
      have hinCut_F : ∀ SF : Finset (Fin (Fintype.card W)),
          inCutNat capF SF = inCutNat capW (SF.map eW.symm.toEmbedding) := by
        intro SF
        rw [inCutNat_eq, inCutNat_eq, arcSumNat_eq, arcSumNat_eq]
        refine Finset.sum_bij (fun a _ ↦ eW.symm a) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.toEmbedding_apply] at ha ⊢
          rintro ⟨x, hx, hxa⟩
          exact ha (eW.symm.injective hxa ▸ hx)
        · intro _ _ _ _ h; exact eW.symm.injective h
        · intro x hx
          refine ⟨eW x, ?_, eW.symm_apply_apply x⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
          intro hm
          exact hx (Finset.mem_map.2 ⟨eW x, hm, eW.symm_apply_apply x⟩)
        · intro a _
          rw [Finset.sum_map]
          rfl
      have hpF : IsNatPreflow (eW rW) capF := by
        refine ⟨fun a ↦ hpW.loopless (eW.symm a), fun a har ↦ ?_⟩
        have hinF : inDegNat capF a = inDegNat capW (eW.symm a) := by
          rw [inDegNat_eq, inDegNat_eq, hinCut_F]; simp
        have houtF : outDegNat capF a = outDegNat capW (eW.symm a) := by
          rw [outDegNat_eq_sum capF (hpW.loopless _), outDegNat_eq_sum capW (hpW.loopless _)]
          exact Fintype.sum_equiv eW.symm _ _ fun _ ↦ rfl
        rw [hinF, houtF]
        exact hpW.excess (eW.symm a) fun h ↦ har (eW.symm.injective (by simpa using h))
      have hconnF : ∀ a : Fin (Fintype.card W), a ≠ eW rW →
          connNat capF (eW rW) a = connNat capW rW (eW.symm a) := by
        intro a har
        have hneW : eW.symm a ≠ rW := fun h ↦ har (eW.symm.injective (by simpa using h))
        apply le_antisymm
        · obtain ⟨SW, haSW, hrSW, hSmin⟩ := exists_min_cut_connNat capW hneW
          let SF := SW.map eW.toEmbedding
          have haSF : a ∈ SF := Finset.mem_map.2 ⟨eW.symm a, haSW, eW.apply_symm_apply a⟩
          have hrSF : eW rW ∉ SF := by
            simp only [SF, Finset.mem_map, Equiv.toEmbedding_apply]
            rintro ⟨w, hw, hwr⟩; exact hrSW (eW.injective hwr ▸ hw)
          have h1 := connNat_le_inCutNat capF haSF hrSF
          rw [hinCut_F] at h1
          have hmap : SF.map eW.symm.toEmbedding = SW := by ext w; simp [SF]
          rw [hmap, hSmin] at h1
          exact h1
        · rw [le_connNat_iff _ har]
          intro SF haSF hrSF
          rw [hinCut_F]
          refine connNat_le_inCutNat capW (Finset.mem_map.2 ⟨a, haSF, rfl⟩) ?_
          simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          rintro ⟨x, hx, hxr⟩
          have hx_eq : x = eW rW := eW.symm.injective (hxr.trans (eW.symm_apply_apply rW).symm)
          exact hrSF (hx_eq ▸ hx)
      have hKF : ∀ a, a ≠ eW rW → connNat capF (eW rW) a ≤ K := by
        intro a har
        have hneW : eW.symm a ≠ rW := fun h ↦ har (eW.symm.injective (by simpa using h))
        rw [hconnF a har, hconnW (eW.symm a) hneW]
        exact hK (eW.symm a).1 (fun h ↦ hneW (Subtype.ext h))
      obtain ⟨BF, hBF_rb, hBF_cap, hBF_cov⟩ := ih (Fintype.card W) hcardW (eW rW) capF K hpF hKF
      -- Pull `BF` back to `B' : Fin K → Digraph W`!
      let B' : Fin K → Digraph W := fun i ↦ { Adj := fun a b ↦ (BF i).Adj (eW a) (eW b) }
      have hB'_rb : ∀ i, IsRootedBranching { Adj := fun a b ↦ 1 ≤ capW (a, b) } rW (B' i) := by
        intro i
        have hreach_back : ∀ {x y : Fin (Fintype.card W)}, Relation.ReflTransGen (BF i).Adj x y →
            Relation.ReflTransGen (B' i).Adj (eW.symm x) (eW.symm y) := by
          intro x y hr
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hxy ih' => exact ih'.tail (by simpa [B'] using hxy)
        have htrans_fwd : ∀ {a b : W}, Relation.TransGen (B' i).Adj a b →
            Relation.TransGen (BF i).Adj (eW a) (eW b) := by
          intro a b hr
          induction hr with
          | single hab => exact Relation.TransGen.single hab
          | tail _ hbc ih' => exact ih'.tail hbc
        refine ⟨fun a b hab ↦ ?_,
          ⟨fun a₁ a₂ b h1 h2 ↦ eW.injective ((hBF_rb i).isBranching.1 h1 h2),
            fun a ha ↦ (hBF_rb i).isBranching.2 (htrans_fwd ha)⟩,
          fun a ha ↦ (hBF_rb i).no_in_root (eW a) ha,
          fun a b hab ↦ by simpa using hreach_back ((hBF_rb i).reachable_tail (eW a) (eW b) hab)⟩
        simpa [capF] using (hBF_rb i).le hab
      have hB'_cap : ∀ a b : W, (Finset.univ.filter fun i ↦ (B' i).Adj a b).card ≤ capW (a, b) := by
        intro a b
        simpa [B', capF] using hBF_cap (eW a) (eW b)
      have hB'_verts : ∀ (i : Fin K) (v : W),
          v ∈ branchingVerts rW (B' i) ↔ eW v ∈ branchingVerts (eW rW) (BF i) := by
        intro i v
        rw [mem_branchingVerts, mem_branchingVerts]
        constructor
        · intro hr
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hab ih' => exact ih'.tail hab
        · intro hr
          have hback : ∀ {x y : Fin (Fintype.card W)}, Relation.ReflTransGen (BF i).Adj x y →
              Relation.ReflTransGen (B' i).Adj (eW.symm x) (eW.symm y) := by
            intro x y h
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hab ih' => exact ih'.tail (by simpa [B'] using hab)
          simpa using hback hr
      have hB'_cov : ∀ v : W, v ≠ rW → connNat cap r v.1 ≤
          (Finset.univ.filter fun i ↦ v ∈ branchingVerts rW (B' i)).card := by
        intro v hvr
        have har : eW v ≠ eW rW := fun h ↦ hvr (eW.injective h)
        have h1 := hBF_cov (eW v) har
        rw [hconnF (eW v) har, Equiv.symm_apply_apply, hconnW v hvr] at h1
        convert h1 using 2
        ext i; simp [hB'_verts]
      -- Step 3: Split arc usage `(a, b)` into original (`≤ cap`) and shortcut (`≤ splitCap`) arcs!
      let useArc : W × W → Finset (Fin K) := fun p ↦ Finset.univ.filter fun i ↦ (B' i).Adj p.1 p.2
      have hex_orig : ∀ p : W × W,
          ∃ S : Finset (Fin K), S ⊆ useArc p ∧ S.card ≤ cap (p.1.1, p.2.1) ∧
            (useArc p \ S).card ≤ splitCap (p.1.1, p.2.1) := by
        intro p
        have hle : (useArc p).card ≤ cap (p.1.1, p.2.1) + splitCap (p.1.1, p.2.1) := by
          have h1 := hB'_cap p.1 p.2
          have h2 := hadd p.1.1 p.2.1 p.1.2 p.2.2
          simpa [useArc, capW, h2] using h1
        by_cases hle' : (useArc p).card ≤ cap (p.1.1, p.2.1)
        · exact ⟨useArc p, Finset.Subset.rfl, hle', by simp⟩
        · push Not at hle'
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle'.le
          refine ⟨S, hSsub, hScard.le, ?_⟩
          rw [Finset.card_sdiff_of_subset hSsub, hScard]
          omega
      let origArc : W × W → Finset (Fin K) := fun p ↦ (hex_orig p).choose
      let shortArc : W × W → Finset (Fin K) := fun p ↦ useArc p \ origArc p
      have horig_sub : ∀ p, origArc p ⊆ useArc p := fun p ↦ (hex_orig p).choose_spec.1
      have horig_le : ∀ p, (origArc p).card ≤ cap (p.1.1, p.2.1) :=
        fun p ↦ (hex_orig p).choose_spec.2.1
      have hshort_le : ∀ p, (shortArc p).card ≤ splitCap (p.1.1, p.2.1) :=
        fun p ↦ (hex_orig p).choose_spec.2.2
      have hshort_adj : ∀ {i : Fin K} {a b : W}, i ∈ shortArc (a, b) → (B' i).Adj a b :=
        fun hi ↦ (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
      -- Extract parent & depth for each `B' i`.
      let p' : Fin K → W → W := fun i ↦ (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose
      let d' : Fin K → W → ℕ :=
        fun i ↦ (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose_spec.choose
      have hp'_r : ∀ i, p' i rW = rW :=
        fun i ↦ (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose_spec.choose_spec.1
      have hB'_eq : ∀ i, Digraph.branchingDigraph (p' i) = B' i :=
        fun i ↦ (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose_spec.choose_spec.2.1
      have hd'_root : ∀ i, d' i rW = 0 :=
        fun i ↦ (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose_spec.choose_spec.2.2.1
      have hd'_reach : ∀ i v, v ∈ branchingVerts rW (B' i) → (p' i)^[d' i v] v = rW :=
        fun i ↦
          (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose_spec.choose_spec.2.2.2.1
      have hd'_step : ∀ i a b, (B' i).Adj a b → p' i b = a ∧ d' i a + 1 = d' i b :=
        fun i ↦
          (exists_parent_depth_of_isRootedBranching (hB'_rb i)).choose_spec.choose_spec.2.2.2.2.1
      -- Step 4: Unsplit each `i ∈ I_used` via its minimum-depth shortcut arc `(a_i, b_i)`!
      let shortPairs : Fin K → Finset (W × W) :=
        fun i ↦ Finset.univ.filter fun p ↦ i ∈ shortArc p
      let I_used : Finset (Fin K) := Finset.univ.filter fun i ↦ (shortPairs i).Nonempty
      have hex_min_pair : ∀ i : Fin K, i ∈ I_used →
          ∃ p₀ ∈ shortPairs i, ∀ p ∈ shortPairs i, d' i p₀.1 ≤ d' i p.1 := by
        intro i hi
        exact Finset.exists_min_image (shortPairs i) (fun p ↦ d' i p.1) (Finset.mem_filter.1 hi).2
      let uParentUsed : ∀ i : Fin K, i ∈ I_used → W := fun i hi ↦ (hex_min_pair i hi).choose.1
      have huParent_mem : ∀ i (hi : i ∈ I_used), ∃ b : W, i ∈ shortArc (uParentUsed i hi, b) := by
        intro i hi
        have hp₀ := (hex_min_pair i hi).choose_spec.1
        exact ⟨(hex_min_pair i hi).choose.2, (Finset.mem_filter.1 hp₀).2⟩
      have huParent_min : ∀ i (hi : i ∈ I_used) a b, i ∈ shortArc (a, b) →
          d' i (uParentUsed i hi) ≤ d' i a := by
        intro i hi a b hab
        exact (hex_min_pair i hi).choose_spec.2 (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hab⟩)
      -- Count how many `i ∈ I_used` attach `u` to each `a : W`!
      have hused_in_le : ∀ a : W,
          (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a).card ≤ cap (a.1, u) := by
        intro a
        have hsub : (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a) ⊆
            (Finset.univ : Finset W).biUnion fun b ↦ shortArc (a, b) := by
          intro i hi
          obtain ⟨hiU, _, hpa⟩ := Finset.mem_filter.1 hi
          obtain ⟨b, hb⟩ := huParent_mem i hiU
          rw [hpa] at hb
          exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hb⟩
        have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h2 : ∑ b : W, (shortArc (a, b)).card ≤ ∑ b : W, splitCap (a.1, b.1) :=
          Finset.sum_le_sum fun b _ ↦ hshort_le (a, b)
        have h3 : ∑ b : W, splitCap (a.1, b.1) =
            ∑ b ∈ (Finset.univ : Finset (Fin n)).erase u, splitCap (a.1, b) :=
          Finset.sum_bij (fun b _ ↦ b.1) (fun b _ ↦ Finset.mem_erase.2 ⟨b.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        exact h1.trans (h2.trans (h3.le.trans (hsp_in a.1 a.2)))
      -- Step 5: Match remaining branchings `I_free := Finset.univ \ I_used` into remaining `avail
      -- a`
      -- arcs entering `u` via Hall's Marriage Theorem!
      let I_free : Finset (Fin K) := Finset.univ \ I_used
      let avail : W → ℕ :=
        fun a ↦ cap (a.1, u) - (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a).card
      have hex_attach : ∃ attach : Fin K → Option W,
          (∀ i, i ∈ I_used → attach i = none) ∧
          (∀ i a, attach i = some a → i ∈ I_free ∧ a ∈ branchingVerts rW (B' i)) ∧
          (∀ a : W, (Finset.univ.filter fun i ↦ attach i = some a).card ≤ avail a) ∧
          m ≤ I_used.card + (Finset.univ.filter fun i ↦ (attach i).isSome).card := by
        by_cases hdone : m ≤ I_used.card
        · exact ⟨fun _ ↦ none, fun _ _ ↦ rfl, fun _ _ h ↦ absurd h (by simp),
            fun _ ↦ by simp, by omega⟩
        · push Not at hdone
          let need : ℕ := m - I_used.card
          have hcard_part : I_used.card + I_free.card = K := by
            have h := Finset.card_sdiff_of_subset (Finset.subset_univ I_used)
            have hle_K : I_used.card ≤ K := by simpa using Finset.card_le_univ I_used
            dsimp only [I_free]
            rw [Finset.card_fin] at h; omega
          have hneed_le : need ≤ I_free.card := by omega
          let dummy : ℕ := I_free.card - need
          -- Hall's theorem on `ι := {i : Fin K // i ∈ I_free}` and `α := (Σ a : W, Fin (avail a)) ⊕
          -- Fin dummy`!
          let ι := { i : Fin K // i ∈ I_free }
          let α := (Σ a : W, Fin (avail a)) ⊕ Fin dummy
          let t : ι → Finset α := fun i ↦
            Finset.univ.filter fun x ↦
              match x with
              | Sum.inl ⟨a, _⟩ => a ∈ branchingVerts rW (B' i.1)
              | Sum.inr _ => True
          have hsum_avail : ∑ a : W, avail a + I_used.card = inDegNat cap u := by
            have hsum_used : ∑ a : W,
                (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a).card =
                I_used.card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext i
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
                constructor
                · rintro ⟨_, hiU, _, _⟩; exact hiU
                · intro hiU; exact ⟨uParentUsed i hiU, hiU, hiU, rfl⟩
              · intro a₁ _ a₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                rintro i h1 h2
                obtain ⟨_, hi₁, hpa₁⟩ := Finset.mem_filter.1 h1
                obtain ⟨_, hi₂, hpa₂⟩ := Finset.mem_filter.1 h2
                exact hne (hpa₁.symm.trans hpa₂)
            have hsum_cap : ∑ a : W, cap (a.1, u) = inDegNat cap u := by
              rw [inDegNat_eq_sum _ (hpref.loopless u)]
              have h1 : ∑ a : W, cap (a.1, u) =
                  ∑ x ∈ (Finset.univ : Finset (Fin n)).erase u, cap (x, u) :=
                Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_erase.2 ⟨a.2,
                  Finset.mem_univ _⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                  (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.1 hx).1⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ ↦ rfl)
              rw [h1]
              have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ cap (x, u)) (Finset.mem_univ u)
              have hloop := hpref.loopless u
              omega
            have hsum_add : ∑ a : W, avail a + ∑ a : W,
                (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a).card =
                ∑ a : W, cap (a.1, u) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hle := hused_in_le a
              dsimp [avail]; omega
            omega
          have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
            intro s
            by_cases hs : s = ∅
            · subst hs; simp
            · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.2 hs
              let J : Finset (Fin K) := s.image Subtype.val
              have hJ_card : J.card = s.card :=
                Finset.card_image_of_injective s Subtype.val_injective
              have hJ_sub : J ⊆ I_free := by
                intro i hi
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hi
                exact x.2
              let UW : Finset W := J.biUnion fun i ↦ branchingVerts rW (B' i)
              have hcard_bi : (s.biUnion t).card = (∑ a ∈ UW, avail a) + dummy := by
                have hpart : s.biUnion t =
                    ((Finset.univ.filter fun p : Σ a : W, Fin (avail a) ↦ p.1 ∈ UW).image Sum.inl) ∪
                    ((Finset.univ : Finset (Fin dummy)).image Sum.inr) := by
                  ext x
                  cases x with
                  | inl p =>
                    simp only [Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
                      or_false, UW, J]
                    constructor
                    · rintro ⟨i, his, hp⟩
                      exact ⟨p, ⟨i.1, ⟨i, his, rfl⟩, hp⟩, rfl⟩
                    · rintro ⟨q, ⟨_, ⟨i, his, rfl⟩, hp⟩, hq⟩
                      have hqp : q = p := Sum.inl.inj hq
                      exact ⟨i, his, hqp ▸ hp⟩
                  | inr d =>
                    simp only [Finset.mem_biUnion, t, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
                      false_or]
                    obtain ⟨i₀, hi₀⟩ := hs_ne
                    exact iff_of_true ⟨i₀, hi₀, trivial⟩ ⟨d, rfl⟩
                rw [hpart, Finset.card_union_of_disjoint,
                  Finset.card_image_of_injective _ Sum.inl_injective,
                  Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
                · congr 1
                  have hsig : (Finset.univ.filter fun p : Σ a : W, Fin (avail a) ↦ p.1 ∈ UW) =
                      UW.sigma fun a ↦ (Finset.univ : Finset (Fin (avail a))) := by
                    ext ⟨a, c⟩; simp
                  rw [hsig, Finset.card_sigma]
                  simp
                · rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1
                  obtain ⟨_, _, h⟩ := Finset.mem_image.1 hx2
                  exact absurd h (by simp)
              rw [hcard_bi, ← hJ_card]
              by_cases hallW : ∀ w : W, w ∈ UW
              · have hUW_univ : UW = Finset.univ := Finset.eq_univ_iff_forall.2 hallW
                rw [hUW_univ]
                have hin_ge : m ≤ inDegNat cap u := by
                  rw [inDegNat_eq]
                  exact connNat_le_inCutNat cap (Finset.mem_singleton_self u)
                    (by simp [hur.symm])
                have hJ_le : J.card ≤ I_free.card := Finset.card_le_card hJ_sub
                omega
              · push Not at hallW
                obtain ⟨v, hv_not⟩ := hallW
                have hv_ne_r : v ≠ rW := by
                  rintro rfl
                  obtain ⟨i₀, hi₀⟩ := hs_ne
                  exact hv_not (Finset.mem_biUnion.2
                    ⟨i₀.1, Finset.mem_image_of_mem _ hi₀, root_mem_branchingVerts rW (B' i₀.1)⟩)
                have hv_ne_r' : v.1 ≠ r := fun h ↦ hv_ne_r (Subtype.ext h)
                have hm_le_v : m ≤ connNat cap r v.1 :=
                  hu_min v.1 (Finset.mem_erase.2 ⟨hv_ne_r', Finset.mem_univ _⟩)
                have hcov_v := hB'_cov v hv_ne_r
                have hdisj :
                    Disjoint (Finset.univ.filter fun i ↦ v ∈ branchingVerts rW (B' i)) J := by
                  rw [Finset.disjoint_left]
                  intro i hi1 hi2
                  exact hv_not (Finset.mem_biUnion.2 ⟨i, hi2, (Finset.mem_filter.1 hi1).2⟩)
                have hsum_le : (Finset.univ.filter fun i ↦ v ∈ branchingVerts rW (B' i)).card +
                    J.card ≤ K := by
                  have h1 := Finset.card_union_of_disjoint hdisj
                  have h2 : ((Finset.univ.filter fun i ↦ v ∈ branchingVerts rW (B' i)) ∪ J).card ≤
                      (Finset.univ : Finset (Fin K)).card :=
                        Finset.card_le_card (Finset.subset_univ _)
                  rw [Finset.card_fin] at h2; omega
                omega
          obtain ⟨f, hf_inj, hf_mem⟩ :=
            Finset.all_card_le_biUnion_card_iff_existsInjective' t |>.1 hhall
          let attach : Fin K → Option W := fun i ↦
            if hi : i ∈ I_free then
              match f ⟨i, hi⟩ with
              | Sum.inl ⟨a, _⟩ => some a
              | Sum.inr _ => none
            else none
          refine ⟨attach, ?_, ?_, ?_, ?_⟩
          · intro i hiU
            have hnot : i ∉ I_free := fun h ↦ (Finset.mem_sdiff.1 h).2 hiU
            simp [attach, hnot]
          · intro i a ha
            by_cases hi : i ∈ I_free
            · simp only [attach, hi, ↓reduceDIte] at ha
              cases hfi : f ⟨i, hi⟩ with
              | inl p =>
                rw [hfi] at ha
                have hpa : p.1 = a := Option.some.inj ha
                have hmem := (Finset.mem_filter.1 (hf_mem ⟨i, hi⟩)).2
                rw [hfi] at hmem
                exact ⟨hi, hpa ▸ hmem⟩
              | inr d => rw [hfi] at ha; exact absurd ha (by simp)
            · simp [attach, hi] at ha
          · intro a
            -- Inject `{i | attach i = some a}` into `Fin (avail a)` via `f`!
            let S_a := Finset.univ.filter fun i ↦ attach i = some a
            have hinj_a : ∀ i ∈ S_a, ∃ hi : i ∈ I_free, ∃ c : Fin (avail a),
                f ⟨i, hi⟩ = Sum.inl ⟨a, c⟩ := by
              intro i hi
              have ha := (Finset.mem_filter.1 hi).2
              by_cases hif : i ∈ I_free
              · simp only [attach, hif, ↓reduceDIte] at ha
                cases hfi : f ⟨i, hif⟩ with
                | inl p =>
                  rw [hfi] at ha
                  have hpa : p.1 = a := Option.some.inj ha
                  rcases p with ⟨a', c⟩
                  subst hpa
                  exact ⟨hif, c, hfi⟩
                | inr d => rw [hfi] at ha; exact absurd ha (by simp)
              · simp [attach, hif] at ha
            have hcard_S : Fintype.card { i : Fin K // i ∈ S_a } ≤
              Fintype.card (Fin (avail a)) := by
              refine Fintype.card_le_of_injective
                (fun x ↦ (hinj_a x.1 x.2).choose_spec.choose) ?_
              intro x₁ x₂ hEq
              dsimp only at hEq
              have h1 := (hinj_a x₁.1 x₁.2).choose_spec.choose_spec
              have h2 := (hinj_a x₂.1 x₂.2).choose_spec.choose_spec
              have hfEq : f ⟨x₁.1, (hinj_a x₁.1 x₁.2).choose⟩ =
                  f ⟨x₂.1, (hinj_a x₂.1 x₂.2).choose⟩ := by
                rw [h1, h2, hEq]
              exact Subtype.ext (congrArg (Subtype.val : ι → Fin K) (hf_inj hfEq))
            simpa [Fintype.card_coe, Fintype.card_fin] using hcard_S
          · -- At most `dummy = I_free.card - need` elements of `I_free` map to `Sum.inr _`!
            let S_inr := I_free.filter fun i ↦ (attach i).isNone
            have hcard_inr : S_inr.card ≤ dummy := by
              have hval : ∀ i ∈ S_inr, ∃ hi : i ∈ I_free, ∃ d : Fin dummy,
                  f ⟨i, hi⟩ = Sum.inr d := by
                intro i hi
                obtain ⟨hif, hnone⟩ := Finset.mem_filter.1 hi
                simp only [attach, hif, ↓reduceDIte] at hnone
                cases hfi : f ⟨i, hif⟩ with
                | inl p => rw [hfi] at hnone; simp at hnone
                | inr d => exact ⟨hif, d, hfi⟩
              have hle_d : Fintype.card { i : Fin K // i ∈ S_inr } ≤ Fintype.card (Fin dummy) := by
                refine Fintype.card_le_of_injective
                  (fun x ↦ (hval x.1 x.2).choose_spec.choose) ?_
                intro x₁ x₂ hEq
                dsimp only at hEq
                have h1 := (hval x₁.1 x₁.2).choose_spec.choose_spec
                have h2 := (hval x₂.1 x₂.2).choose_spec.choose_spec
                have hfEq : f ⟨x₁.1, (hval x₁.1 x₁.2).choose⟩ =
                    f ⟨x₂.1, (hval x₂.1 x₂.2).choose⟩ := by rw [h1, h2, hEq]
                exact Subtype.ext (congrArg (Subtype.val : ι → Fin K) (hf_inj hfEq))
              simpa [Fintype.card_coe, Fintype.card_fin] using hle_d
            have hpart_free : (Finset.univ.filter fun i ↦ (attach i).isSome).card + S_inr.card =
                I_free.card := by
              have heq_some : (Finset.univ.filter fun i ↦ (attach i).isSome) =
                  I_free.filter fun i ↦ (attach i).isSome := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hs
                  refine ⟨?_, hs⟩
                  by_contra hnot
                  simp [attach, hnot] at hs
                · exact And.right
              rw [heq_some]
              have hdisj_s : Disjoint (I_free.filter fun i ↦ (attach i).isSome) S_inr := by
                rw [Finset.disjoint_left]
                intro i h1 h2
                have hs := (Finset.mem_filter.1 h1).2
                have hn := (Finset.mem_filter.1 h2).2
                cases ha : attach i <;> simp [ha] at hs hn
              have hunion : (I_free.filter fun i ↦ (attach i).isSome) ∪ S_inr = I_free := by
                ext i
                simp only [Finset.mem_union, Finset.mem_filter, S_inr]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h
                  cases ha : attach i
                  · exact Or.inr ⟨h, by simp⟩
                  · exact Or.inl ⟨h, by simp⟩
              rw [← Finset.card_union_of_disjoint hdisj_s, hunion]
            omega
      obtain ⟨attach, hattach_used, hattach_free, hattach_cap, hattach_cov⟩ := hex_attach
      -- Step 6: Build the final `K` branchings `B : Fin K → Digraph (Fin n)` via parent maps `P i`!
      let P : Fin K → Fin n → Fin n := fun i v ↦
        if hvu : v = u then
          if hi : i ∈ I_used then (uParentUsed i hi).1
          else
            match attach i with
            | some a => a.1
            | none => u
        else
          let w : W := ⟨v, hvu⟩
          if ∃ a : W, i ∈ shortArc (a, w) then u
          else (p' i w).1
      let B : Fin K → Digraph (Fin n) := fun i ↦ Digraph.branchingDigraph (P i)
      -- Key properties of `P i`:
      have hP_r : ∀ i, P i r = r := by
        intro i
        have hno : ¬ ∃ a : W, i ∈ shortArc (a, rW) := fun ⟨a, ha⟩ ↦
          (hB'_rb i).no_in_root a (hshort_adj ha)
        simp [P, hur.symm, rW, hno, hp'_r i]
      have hP_reach_of_W : ∀ (i : Fin K) (v : W), v ∈ branchingVerts rW (B' i) →
          ∃ k : ℕ, (P i)^[k] v.1 = r := by
        intro i
        -- First show: if `i ∈ I_used`, then `uParentUsed i hi` reaches `r` under `P i`, hence `u`
        -- does!
        have hu_reach : ∀ hi : i ∈ I_used, ∃ k : ℕ, (P i)^[k] u = r := by
          intro hi
          let astar := uParentUsed i hi
          have hastar_mem : astar ∈ branchingVerts rW (B' i) := by
            obtain ⟨b, hb⟩ := huParent_mem i hi
            exact mem_branchingVerts.2 ((hB'_rb i).reachable_tail astar b (hshort_adj hb))
          have hiter_path : ∀ m : ℕ, ∀ w : W, w ∈ branchingVerts rW (B' i) →
              d' i w ≤ d' i astar → m = d' i w → (P i)^[m] w.1 = r := by
            intro m
            induction m with
            | zero =>
              intro w hw _ h0
              have hwr := hd'_reach i w hw
              rw [← h0] at hwr
              exact congrArg Subtype.val hwr
            | succ m ihm =>
              intro w hw hle hm
              have hne_r : w ≠ rW := by
                rintro rfl
                have h0 := hd'_root i
                omega
              -- Since `w ∈ branchingVerts rW (B' i)` and `w ≠ rW`, `B' i` has entering arc `(p' i
              -- w, w)`!
              have hadj_w : (B' i).Adj (p' i w) w := by
                rw [← hB'_eq i, Digraph.branchingDigraph_adj]
                refine ⟨fun hfix ↦ hne_r ?_, rfl⟩
                have hreach_w := hd'_reach i w hw
                have hfix_it : ∀ t, (p' i)^[t] w = w := by
                  intro t
                  induction t with
                  | zero => rfl
                  | succ t iht => rw [Function.iterate_succ_apply', iht, hfix]
                rw [hfix_it] at hreach_w
                exact hreach_w
              have hdw := (hd'_step i (p' i w) w hadj_w).2
              have hnot_short : ¬ ∃ a : W, i ∈ shortArc (a, w) := by
                rintro ⟨a, ha⟩
                have ha_eq : a = p' i w := ((hB'_rb i).isBranching.1 (hshort_adj ha) hadj_w)
                have hmin_a := huParent_min i hi a w ha
                rw [ha_eq] at hmin_a
                dsimp only [astar] at hle
                omega
              have hPw : P i w.1 = (p' i w).1 := by
                have hw_eta : (⟨w.1, w.2⟩ : W) = w := Subtype.eta w w.2
                simp only [P, w.2, ↓reduceDIte, hw_eta, hnot_short, ↓reduceIte]
              have hp_mem : p' i w ∈ branchingVerts rW (B' i) :=
                mem_branchingVerts.2 ((hB'_rb i).reachable_tail (p' i w) w hadj_w)
              rw [Function.iterate_succ_apply, hPw]
              exact ihm (p' i w) hp_mem (by omega) (by omega)
          have hPu : P i u = astar.1 := by simp [P, hi, astar]
          exact ⟨d' i astar + 1, by
            rw [Function.iterate_succ_apply, hPu]
            exact hiter_path (d' i astar) astar hastar_mem le_rfl rfl⟩
        -- Now prove by induction on `m = d' i v` that every `v ∈ branchingVerts rW (B' i)` reaches
        -- `r`!
        have hall_W : ∀ m : ℕ, ∀ w : W, w ∈ branchingVerts rW (B' i) → d' i w = m →
            ∃ k : ℕ, (P i)^[k] w.1 = r := by
          intro m
          induction m with
          | zero =>
            intro w hw h0
            have hwr := hd'_reach i w hw
            rw [h0] at hwr
            exact ⟨0, congrArg Subtype.val hwr⟩
          | succ m ihm =>
            intro w hw hm
            by_cases hwr : w = rW
            · subst hwr; exact ⟨0, rfl⟩
            · by_cases hsh : ∃ a : W, i ∈ shortArc (a, w)
              · obtain ⟨a, ha⟩ := hsh
                have hiU : i ∈ I_used := Finset.mem_filter.2
                  ⟨Finset.mem_univ _, ⟨(a, w), Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩⟩
                obtain ⟨k, hk⟩ := hu_reach hiU
                have hPw : P i w.1 = u := by
                  simp [P, w.2, show ∃ a, i ∈ shortArc (a, w) from ⟨a, ha⟩]
                exact ⟨k + 1, by rw [Function.iterate_succ_apply, hPw, hk]⟩
              · have hadj_w : (B' i).Adj (p' i w) w := by
                  rw [← hB'_eq i, Digraph.branchingDigraph_adj]
                  refine ⟨fun hfix ↦ hwr ?_, rfl⟩
                  have hreach_w := hd'_reach i w hw
                  have hfix_it : ∀ t, (p' i)^[t] w = w := by
                    intro t
                    induction t with
                    | zero => rfl
                    | succ t iht => rw [Function.iterate_succ_apply', iht, hfix]
                  rw [hfix_it] at hreach_w
                  exact hreach_w
                have hdw := (hd'_step i (p' i w) w hadj_w).2
                have hp_mem : p' i w ∈ branchingVerts rW (B' i) :=
                  mem_branchingVerts.2 ((hB'_rb i).reachable_tail (p' i w) w hadj_w)
                obtain ⟨k, hk⟩ := ihm (p' i w) hp_mem (by omega)
                have hPw : P i w.1 = (p' i w).1 := by simp [P, w.2, hsh]
                exact ⟨k + 1, by rw [Function.iterate_succ_apply, hPw, hk]⟩
        intro v hv
        exact hall_W (d' i v) v hv rfl
      -- Also: `P i v ≠ v` implies `∃ k, (P i)^[k] v = r` AND `1 ≤ cap (P i v, v)`!
      have hP_valid : ∀ i v, P i v ≠ v → 1 ≤ cap (P i v, v) ∧ ∃ k : ℕ, (P i)^[k] v = r := by
        intro i v hne
        by_cases hvu : v = u
        · subst v
          by_cases hi : i ∈ I_used
          · have hPu : P i u = (uParentUsed i hi).1 := by simp [P, hi]
            rw [hPu]
            obtain ⟨b, hb⟩ := huParent_mem i hi
            have hcap1 : 1 ≤ cap ((uParentUsed i hi).1, u) := by
              have h1 := hused_in_le (uParentUsed i hi)
              have hpos : 1 ≤ (I_used.filter fun j ↦ ∃ hj : j ∈ I_used, uParentUsed j hj =
                uParentUsed i hi).card :=
                Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hi, rfl⟩⟩
              omega
            have ha_mem : uParentUsed i hi ∈ branchingVerts rW (B' i) :=
              mem_branchingVerts.2 ((hB'_rb i).reachable_tail _ b (hshort_adj hb))
            obtain ⟨k, hk⟩ := hP_reach_of_W i (uParentUsed i hi) ha_mem
            exact ⟨hcap1, k + 1, by rw [Function.iterate_succ_apply, hPu, hk]⟩
          · cases hat : attach i with
            | none =>
              exfalso; apply hne; simp [P, hi, hat]
            | some a =>
              have hPu : P i u = a.1 := by simp [P, hi, hat]
              rw [hPu]
              have hpos : 1 ≤ avail a := by
                have h1 := hattach_cap a
                have h2 : 1 ≤ (Finset.univ.filter fun j ↦ attach j = some a).card :=
                  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hat⟩⟩
                omega
              have hcap1 : 1 ≤ cap (a.1, u) := by dsimp [avail] at hpos; omega
              obtain ⟨_, ha_mem⟩ := hattach_free i a hat
              obtain ⟨k, hk⟩ := hP_reach_of_W i a ha_mem
              exact ⟨hcap1, k + 1, by rw [Function.iterate_succ_apply, hPu, hk]⟩
        · let w : W := ⟨v, hvu⟩
          by_cases hsh : ∃ a : W, i ∈ shortArc (a, w)
          · obtain ⟨a, ha⟩ := hsh
            have hPv : P i v = u := by simp [P, hvu, w, show ∃ a, i ∈ shortArc (a, w) from ⟨a, ha⟩]
            rw [hPv]
            have hcap1 : 1 ≤ cap (u, v) := by
              have h1 : 1 ≤ (shortArc (a, w)).card := Finset.card_pos.2 ⟨i, ha⟩
              have h2 : (shortArc (a, w)).card ≤ splitCap (a.1, v) := hshort_le (a, w)
              have h3 := hsp_out v hvu
              have h4 : splitCap (a.1, v) ≤
                  ∑ x ∈ (Finset.univ : Finset (Fin n)).erase u, splitCap (x, v) :=
                Finset.single_le_sum (f := fun x ↦ splitCap (x, v)) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.2 ⟨a.2, Finset.mem_univ _⟩)
              omega
            have hw_mem : w ∈ branchingVerts rW (B' i) :=
              mem_branchingVerts.2
                (((hB'_rb i).reachable_tail a w (hshort_adj ha)).tail (hshort_adj ha))
            exact ⟨hcap1, hP_reach_of_W i w hw_mem⟩
          · have hPv : P i v = (p' i w).1 := by simp [P, hvu, w, hsh]
            have hp_ne : p' i w ≠ w := fun heq ↦ hne (hPv.trans (congrArg Subtype.val heq))
            have hadj_w : (B' i).Adj (p' i w) w := by
              rw [← hB'_eq i, Digraph.branchingDigraph_adj]
              exact ⟨hp_ne, rfl⟩
            have hi_orig : i ∈ origArc (p' i w, w) := by
              have hi_use : i ∈ useArc (p' i w, w) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj_w⟩
              by_contra hnot
              exact hsh ⟨p' i w, Finset.mem_sdiff.2 ⟨hi_use, hnot⟩⟩
            have hcap1 : 1 ≤ cap ((p' i w).1, v) := by
              have h1 : (origArc (p' i w, w)).card ≤ cap ((p' i w).1, v) := horig_le (p' i w, w)
              have h2 : 1 ≤ (origArc (p' i w, w)).card := Finset.card_pos.2 ⟨i, hi_orig⟩
              omega
            have hw_mem : w ∈ branchingVerts rW (B' i) :=
              mem_branchingVerts.2 (((hB'_rb i).reachable_tail (p' i w) w hadj_w).tail hadj_w)
            rw [hPv]
            exact ⟨hcap1, hP_reach_of_W i w hw_mem⟩
      -- Assemble the 3 conclusions of `bjfj_nat_fin`!
      refine ⟨B, fun i ↦ isRootedBranching_branchingDigraph (hP_r i)
          (fun v hv ↦ (hP_valid i v hv).1) (fun v hv ↦ (hP_valid i v hv).2), ?_, ?_⟩
      · -- Capacity bound on every arc `(x, y)`!
        intro x y
        convert_to (Finset.univ.filter fun i ↦ (B i).Adj x y).card ≤ cap (x, y) using 2
        · congr 1
        by_cases hxy : x = y
        · subst hxy
          have h0 : (Finset.univ.filter fun i ↦ (B i).Adj x x) = ∅ := by
            ext i; simp [B, Digraph.branchingDigraph_adj]
          rw [h0]; simp
        · by_cases hyu : y = u
          · subst y
            have hxu : x ≠ u := hxy
            let a : W := ⟨x, hxu⟩
            have hsub : (Finset.univ.filter fun i ↦ (B i).Adj x u) ⊆
                (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a) ∪
                (Finset.univ.filter fun i ↦ attach i = some a) := by
              intro i hi
              obtain ⟨hne, hPu⟩ := Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 hi).2
              by_cases hiU : i ∈ I_used
              · simp only [P, ↓reduceDIte, hiU] at hPu
                exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hiU, hiU, Subtype.ext hPu⟩)
              · simp only [P, ↓reduceDIte, hiU] at hPu
                cases hat : attach i with
                | none => rw [hat] at hPu; exact (hxu hPu.symm).elim
                | some a' =>
                  rw [hat] at hPu
                  have ha'_eq : a' = a := Subtype.ext hPu
                  exact Finset.mem_union_right _
                    (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'_eq ▸ hat⟩)
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := hattach_cap a
            have h3 : (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a).card ≤
                cap (x, u) := hused_in_le a
            change (Finset.univ.filter fun i ↦ attach i = some a).card ≤
              cap (x, u) - (I_used.filter fun i ↦ ∃ hi : i ∈ I_used, uParentUsed i hi = a).card
              at h2
            omega
          · by_cases hxu : x = u
            · subst x
              let w : W := ⟨y, hyu⟩
              have hsub : (Finset.univ.filter fun i ↦ (B i).Adj u y) ⊆
                  (Finset.univ : Finset W).biUnion fun a ↦ shortArc (a, w) := by
                intro i hi
                obtain ⟨_, hPy⟩ := Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 hi).2
                simp only [P, hyu, ↓reduceDIte] at hPy
                by_cases hsh : ∃ a : W, i ∈ shortArc (a, w)
                · obtain ⟨a, ha⟩ := hsh
                  exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, ha⟩
                · change (if ∃ a : W, i ∈ shortArc (a, w) then u else (p' i w).1) = u at hPy
                  simp only [hsh, ↓reduceIte] at hPy
                  exact ((p' i w).2 hPy).elim
              have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              have h2 : ∑ a : W, (shortArc (a, w)).card ≤ ∑ a : W, splitCap (a.1, y) :=
                Finset.sum_le_sum fun a _ ↦ hshort_le (a, w)
              have h3 : ∑ a : W, splitCap (a.1, y) =
                  ∑ a ∈ (Finset.univ : Finset (Fin n)).erase u, splitCap (a, y) :=
                Finset.sum_bij (fun a _ ↦ a.1)
                  (fun a _ ↦ Finset.mem_erase.2 ⟨a.2, Finset.mem_univ _⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                  (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.1 hz).1⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ ↦ rfl)
              exact h1.trans (h2.trans (h3.le.trans (hsp_out y hyu)))
            · let a : W := ⟨x, hxu⟩
              let w : W := ⟨y, hyu⟩
              have hsub : (Finset.univ.filter fun i ↦ (B i).Adj x y) ⊆ origArc (a, w) := by
                intro i hi
                obtain ⟨hne, hPy0⟩ := Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 hi).2
                have hPy := hPy0
                simp only [P, hyu, ↓reduceDIte] at hPy
                change (if ∃ a' : W, i ∈ shortArc (a', w) then u else (p' i w).1) = x at hPy
                by_cases hsh : ∃ a' : W, i ∈ shortArc (a', w)
                · simp only [hsh, ↓reduceIte] at hPy
                  exact (hxu hPy.symm).elim
                · simp only [hsh, ↓reduceIte] at hPy
                  have hpa : p' i w = a := Subtype.ext hPy
                  have hadj : (B' i).Adj a w := by
                    rw [← hB'_eq i, Digraph.branchingDigraph_adj]
                    refine ⟨fun heq ↦ hne ?_, hpa⟩
                    have hxy' : x = y := congrArg Subtype.val (hpa.symm.trans heq)
                    exact hPy0.trans hxy'
                  have hi_use : i ∈ useArc (a, w) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
                  by_contra hnot
                  exact hsh ⟨a, Finset.mem_sdiff.2 ⟨hi_use, hnot⟩⟩
              exact (Finset.card_le_card hsub).trans (horig_le (a, w))
      · -- Coverage bound on every `v ≠ r`!
        intro v hvr
        by_cases hvu : v = u
        · subst v
          have hsub : I_used ∪ (Finset.univ.filter fun i ↦ (attach i).isSome) ⊆
              Finset.univ.filter fun i ↦ u ∈ branchingVerts r (B i) := by
            intro i hi
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (mem_branchingVerts_branchingDigraph (hP_r i)
              (fun z hz ↦ (hP_valid i z hz).2) u).2 (Or.inr ?_)⟩
            rcases Finset.mem_union.1 hi with hiU | hiA
            · simp only [P, ↓reduceDIte, hiU]
              exact (uParentUsed i hiU).2
            · have hi_notU : i ∉ I_used := by
                intro hiU
                have hnone := hattach_used i hiU
                have hsome := (Finset.mem_filter.1 hiA).2
                rw [hnone] at hsome; simp at hsome
              have hsome := (Finset.mem_filter.1 hiA).2
              cases hat : attach i with
              | none => rw [hat] at hsome; simp at hsome
              | some a =>
                simp only [P, ↓reduceDIte, hi_notU, hat]
                exact a.2
          have hdisj : Disjoint I_used (Finset.univ.filter fun i ↦ (attach i).isSome) := by
            rw [Finset.disjoint_left]
            intro i hiU hiA
            have hnone := hattach_used i hiU
            have hsome := (Finset.mem_filter.1 hiA).2
            rw [hnone] at hsome; simp at hsome
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at h1
          exact hattach_cov.trans h1
        · let w : W := ⟨v, hvu⟩
          have hw_ne_r : w ≠ rW := fun h ↦ hvr (congrArg Subtype.val h)
          have hcov_w := hB'_cov w hw_ne_r
          refine hcov_w.trans (Finset.card_le_card fun i hi ↦ ?_)
          have hw_mem := (Finset.mem_filter.1 hi).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (mem_branchingVerts_branchingDigraph (hP_r i)
            (fun z hz ↦ (hP_valid i z hz).2) v).2 (Or.inr ?_)⟩
          by_cases hsh : ∃ a : W, i ∈ shortArc (a, w)
          · simp only [P, hvu, ↓reduceDIte, w, hsh, ↓reduceIte]
            exact Ne.symm hvu
          · simp only [P, hvu, ↓reduceDIte, w, hsh, ↓reduceIte]
            intro heq
            have hfix : p' i w = w := Subtype.ext heq
            have hreach_w := hd'_reach i w hw_mem
            have hfix_it : ∀ t, (p' i)^[t] w = w := by
              intro t
              induction t with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply', iht, hfix]
            rw [hfix_it] at hreach_w
            exact hw_ne_r hreach_w

/-- **Bang-Jensen–Frank–Jackson Theorem (integer form)** on any finite type `V`: any loopless
integer `r`-preflow with `connNat cap r v ≤ K` for all `v ≠ r` decomposes into `K` `r`-branchings
respecting arc capacities and covering every `v ≠ r` at least `connNat cap r v` times. -/
theorem exists_nat_branching_decomposition_of_preflow {V : Type*} [Fintype V] [DecidableEq V]
    {r : V} {cap : V × V → ℕ} {K : ℕ}
    (hp : IsNatPreflow r cap) (hK : ∀ v, v ≠ r → connNat cap r v ≤ K) :
    ∃ B : Fin K → Digraph V,
      (∀ i, IsRootedBranching { Adj := fun u v ↦ 1 ≤ cap (u, v) } r (B i)) ∧
      (∀ u v, (@Finset.filter _ (fun i ↦ (B i).Adj u v) (Classical.decPred _)
        Finset.univ).card ≤ cap (u, v)) ∧
      (∀ v, v ≠ r → connNat cap r v ≤
        (Finset.univ.filter fun i ↦ v ∈ branchingVerts r (B i)).card) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let cap' : Fin (Fintype.card V) × Fin (Fintype.card V) → ℕ :=
    fun p ↦ cap (e.symm p.1, e.symm p.2)
  have hinCut_eq : ∀ S' : Finset (Fin (Fintype.card V)),
      inCutNat cap' S' = inCutNat cap (S'.map e.symm.toEmbedding) := by
    intro S'
    rw [inCutNat_eq, inCutNat_eq, arcSumNat_eq, arcSumNat_eq]
    refine Finset.sum_bij (fun a _ ↦ e.symm a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply] at ha ⊢
      rintro ⟨x, hx, hxa⟩; exact ha (e.symm.injective hxa ▸ hx)
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro x hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      intro hm; exact hx (Finset.mem_map.2 ⟨e x, hm, e.symm_apply_apply x⟩)
    · intro a _; rw [Finset.sum_map]; rfl
  have hp' : IsNatPreflow (e r) cap' := by
    refine ⟨fun a ↦ hp.loopless (e.symm a), fun a har ↦ ?_⟩
    have hin : inDegNat cap' a = inDegNat cap (e.symm a) := by
      rw [inDegNat_eq, inDegNat_eq, hinCut_eq]; simp
    have hout : outDegNat cap' a = outDegNat cap (e.symm a) := by
      rw [outDegNat_eq_sum cap' (hp.loopless _), outDegNat_eq_sum cap (hp.loopless _)]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [hin, hout]
    exact hp.excess (e.symm a) fun h ↦ har (e.symm.injective (by simpa using h))
  have hconn_eq : ∀ a : Fin (Fintype.card V), a ≠ e r →
      connNat cap' (e r) a = connNat cap r (e.symm a) := by
    intro a har
    have hne : e.symm a ≠ r := fun h ↦ har (e.symm.injective (by simpa using h))
    apply le_antisymm
    · obtain ⟨S, haS, hrS, hSmin⟩ := exists_min_cut_connNat cap hne
      let S' := S.map e.toEmbedding
      have haS' : a ∈ S' := Finset.mem_map.2 ⟨e.symm a, haS, e.apply_symm_apply a⟩
      have hrS' : e r ∉ S' := by
        simp only [S', Finset.mem_map, Equiv.toEmbedding_apply]
        rintro ⟨v, hv, hvr⟩; exact hrS (e.injective hvr ▸ hv)
      have h1 := connNat_le_inCutNat cap' haS' hrS'
      rw [hinCut_eq] at h1
      have hmap : S'.map e.symm.toEmbedding = S := by ext v; simp [S']
      rw [hmap, hSmin] at h1; exact h1
    · rw [le_connNat_iff _ har]
      intro S' haS' hrS'
      rw [hinCut_eq]
      refine connNat_le_inCutNat cap (Finset.mem_map.2 ⟨a, haS', rfl⟩) ?_
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      rintro ⟨x, hx, hxr⟩
      have hx_eq : x = e r := e.symm.injective (hxr.trans (e.symm_apply_apply r).symm)
      exact hrS' (hx_eq ▸ hx)
  obtain ⟨B', hB'_rb, hB'_cap, hB'_cov⟩ := bjfj_nat_fin (Fintype.card V) (e r) cap' K hp'
    fun a har ↦ by
      rw [hconn_eq a har]
      exact hK (e.symm a) fun h ↦ har (e.symm.injective (by simpa using h))
  let B : Fin K → Digraph V := fun i ↦ { Adj := fun u v ↦ (B' i).Adj (e u) (e v) }
  have hB_verts : ∀ i v, v ∈ branchingVerts r (B i) ↔ e v ∈ branchingVerts (e r) (B' i) := by
    intro i v
    rw [mem_branchingVerts, mem_branchingVerts]
    constructor
    · intro hr; induction hr with | refl => exact .refl | tail _ hab ih' => exact ih'.tail hab
    · intro hr
      have hback : ∀ {x y : Fin (Fintype.card V)}, Relation.ReflTransGen (B' i).Adj x y →
          Relation.ReflTransGen (B i).Adj (e.symm x) (e.symm y) := by
        intro x y h; induction h with
        | refl => exact .refl
        | tail _ hab ih' => exact ih'.tail (by simpa [B] using hab)
      simpa using hback hr
  refine ⟨B, fun i ↦ ?_, fun u v ↦ by simpa [B, cap'] using hB'_cap (e u) (e v), fun v hvr ↦ ?_⟩
  · have hback : ∀ {x y : Fin (Fintype.card V)}, Relation.ReflTransGen (B' i).Adj x y →
        Relation.ReflTransGen (B i).Adj (e.symm x) (e.symm y) := by
      intro x y h; induction h with
      | refl => exact .refl
      | tail _ hab ih' => exact ih'.tail (by simpa [B] using hab)
    have htrans : ∀ {u v : V}, Relation.TransGen (B i).Adj u v →
        Relation.TransGen (B' i).Adj (e u) (e v) := by
      intro u v h
      induction h with
      | single hab => exact .single hab
      | tail _ hbc ih' => exact ih'.tail hbc
    refine ⟨fun u v huv ↦ by simpa [cap'] using (hB'_rb i).le huv,
      ⟨fun u₁ u₂ v h1 h2 ↦ e.injective ((hB'_rb i).isBranching.1 h1 h2),
        fun u hu ↦ (hB'_rb i).isBranching.2 (htrans hu)⟩,
      fun u hu ↦ (hB'_rb i).no_in_root (e u) hu,
      fun u v huv ↦ by simpa using hback ((hB'_rb i).reachable_tail (e u) (e v) huv)⟩
  · have har : e v ≠ e r := fun h ↦ hvr (e.injective h)
    have h1 := hB'_cov (e v) har
    rw [hconn_eq (e v) har, Equiv.symm_apply_apply] at h1
    convert h1 using 2
    ext i; simp [hB_verts]

end IntegerDecomposition


end Papers.arxiv_2405_12876
