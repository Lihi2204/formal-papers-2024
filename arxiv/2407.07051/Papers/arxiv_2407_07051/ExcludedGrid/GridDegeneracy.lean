module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluded Grid Theorem Helper: `GridDegeneracy`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

open scoped Finset

/-! ### Mader's theorem and bounded-degeneracy vertex orderings -/

section Mader

variable {V : Type*}

/-- Inducing a graph on a subset `S` and adding an external vertex `v ∉ S` adjacent to every
vertex of `S` extends any `K_t`-minor of `G.induce S` to a `K_{t+1}`-minor of `G`. -/
private lemma isMinor_completeGraph_succ_of_induce_neighborSet {G : SimpleGraph V} {t : ℕ} {v : V}
    (hmin : IsMinor (completeGraph (Fin t)) (G.induce (G.neighborSet v))) :
    IsMinor (completeGraph (Fin (t + 1))) G := by
  obtain ⟨B, hB⟩ := hmin
  refine ⟨Fin.lastCases {v} (fun i ↦ Subtype.val '' B i), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa using (hB.nonempty j).image Subtype.val
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only
      rw [Fin.lastCases_last, connected_iff_exists_forall_reachable]
      refine ⟨⟨v, rfl⟩, fun ⟨x, hx⟩ ↦ ?_⟩
      change x = v at hx
      subst hx
      exact Reachable.refl _
    · dsimp only
      rw [Fin.lastCases_castSucc]
      have hconn := hB.connected j
      rw [connected_iff_exists_forall_reachable] at hconn ⊢
      obtain ⟨⟨⟨x, hxN⟩, hxB⟩, hreach⟩ := hconn
      refine ⟨⟨x, ⟨⟨x, hxN⟩, hxB, rfl⟩⟩, ?_⟩
      rintro ⟨y, ⟨⟨y', hy'N⟩, hy'B, rfl⟩⟩
      obtain ⟨w⟩ := hreach ⟨⟨y', hy'N⟩, hy'B⟩
      let f : induce (B j) (induce (G.neighborSet v) G) →g induce (Subtype.val '' B j) G :=
        ⟨fun z ↦ ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩, fun hab ↦ hab⟩
      exact ⟨w.map f⟩
  · intro i₁ i₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [Set.disjoint_singleton_left]
      rintro ⟨⟨x, hxN⟩, -, hxv⟩
      exact G.loopless.irrefl v (hxv ▸ hxN)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne' ↦ ?_) i₂
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [Set.disjoint_singleton_right]
        rintro ⟨⟨x, hxN⟩, -, hxv⟩
        exact G.loopless.irrefl v (hxv ▸ hxN)
      · simp only [Fin.lastCases_castSucc]
        have hne_j : j₁ ≠ j₂ := fun h ↦ hne' (congrArg Fin.castSucc h)
        exact Set.disjoint_image_of_injective Subtype.val_injective (hB.disjoint hne_j)
  · intro i₁ i₂
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
    · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₂ _ ↦ ?_) i₂
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      obtain ⟨⟨x, hxN⟩, hxB⟩ := hB.nonempty j₂
      exact ⟨v, rfl, x, ⟨⟨x, hxN⟩, hxB, rfl⟩, hxN⟩
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hadj' ↦ ?_) i₂
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        obtain ⟨⟨x, hxN⟩, hxB⟩ := hB.nonempty j₁
        exact ⟨x, ⟨⟨x, hxN⟩, hxB, rfl⟩, v, rfl, hxN.symm⟩
      · simp only [Fin.lastCases_castSucc]
        have hne_j : j₁ ≠ j₂ := fun h ↦ hadj' (congrArg Fin.castSucc h)
        obtain ⟨⟨x, hxN⟩, hxB, ⟨y, hyN⟩, hyB, hxy⟩ := hB.2.2.2 hne_j
        exact ⟨x, ⟨⟨x, hxN⟩, hxB, rfl⟩, y, ⟨⟨y, hyN⟩, hyB, rfl⟩, hxy⟩

/-- Deleting a single vertex `v` from a finite graph decreases `G.edgeSet.ncard` by at most
`(G.neighborSet v).ncard`. -/
private lemma ncard_edgeSet_le_induce_compl_singleton [Finite V] (G : SimpleGraph V) (v : V) :
    G.edgeSet.ncard ≤
      (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + (G.neighborSet v).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := ({v}ᶜ : Set V)
  let f : Sym2 S → Sym2 V := Sym2.map Subtype.val
  let inc : V → Sym2 V := fun u ↦ s(v, u)
  have hcov : G.edgeSet ⊆ f '' (G.induce S).edgeSet ∪ inc '' G.neighborSet v := by
    intro e he
    rcases e with ⟨a, b⟩
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    by_cases ha : a = v
    · subst ha
      exact Or.inr ⟨b, hab, rfl⟩
    · by_cases hb : b = v
      · subst hb
        exact Or.inr ⟨a, hab.symm, Sym2.eq_swap⟩
      · exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  calc G.edgeSet.ncard
      ≤ (f '' (G.induce S).edgeSet ∪ inc '' G.neighborSet v).ncard :=
        Set.ncard_le_ncard hcov (Set.toFinite _)
    _ ≤ (f '' (G.induce S).edgeSet).ncard + (inc '' G.neighborSet v).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (G.induce S).edgeSet.ncard + (G.neighborSet v).ncard :=
        add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))

/-- If every vertex of a finite graph `H` has at least `k` neighbors, then
`k * Nat.card W ≤ 2 * H.edgeSet.ncard`. -/
private lemma mul_natCard_le_two_mul_ncard_edgeSet {W : Type*} [Finite W] {H : SimpleGraph W}
    {k : ℕ} (hdeg : ∀ w : W, k ≤ (H.neighborSet w).ncard) :
    k * Nat.card W ≤ 2 * H.edgeSet.ncard := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hsum : k * Fintype.card W ≤ ∑ w : W, H.degree w := by
    calc k * Fintype.card W = ∑ _w : W, k := by simp [mul_comm]
      _ ≤ ∑ w : W, H.degree w := Finset.sum_le_sum fun w _ ↦ by
        have h1 := hdeg w
        rw [← coe_neighborFinset, Set.ncard_coe_finset] at h1
        simpa [card_neighborFinset_eq_degree] using h1
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [Nat.card_eq_fintype_card, hedge]
  omega

/-- Auxiliary strong induction on vertex count for Mader's theorem at a fixed universe. -/
private lemma mader_aux.{u} : ∀ (t : ℕ), 1 ≤ t → ∀ (n : ℕ) {W : Type u} [Finite W]
    (H : SimpleGraph W), Nat.card W = n → Nonempty W →
    2 ^ t * Nat.card W ≤ H.edgeSet.ncard →
    IsMinor (completeGraph (Fin t)) H := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro W _ H hcard hne hdens
      by_cases ht0 : t = 0
      · subst ht0
        obtain ⟨w⟩ := hne
        refine ⟨fun _ ↦ {w}, ⟨fun _ ↦ Set.singleton_nonempty w, fun _ ↦ ?_, ?_, ?_⟩⟩
        · rw [connected_iff_exists_forall_reachable]
          refine ⟨⟨w, rfl⟩, fun ⟨x, hx⟩ ↦ ?_⟩
          simp only [Set.mem_singleton_iff] at hx
          subst hx; exact Reachable.refl _
        · intro i j hij; exact (hij (Fin.ext (by omega))).elim
        · intro i j hadj; exact (hadj (Fin.ext (by omega))).elim
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : Nat.card W ≤ 1 := by omega
          have hsub : Subsingleton W := Finite.card_le_one_iff_subsingleton.mp hn1
          have hempty : H.edgeSet = ∅ := by
            ext e; rcases e with ⟨a, b⟩
            simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
            intro hab; exact hab.ne (Subsingleton.elim a b)
          rw [hempty, Set.ncard_empty] at hdens
          have hpos : 0 < Nat.card W := Nat.card_pos
          have hp2 : 0 < 2 ^ (t + 1) := by positivity
          have : 0 < 2 ^ (t + 1) * Nat.card W := Nat.mul_pos hp2 hpos
          omega
        by_cases hlow : ∃ v : W, (H.neighborSet v).ncard ≤ 2 ^ (t + 1)
        · obtain ⟨v, hv⟩ := hlow
          let S : Set W := ({v}ᶜ : Set W)
          have hcardS : Nat.card S + 1 = Nat.card W := by
            rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
            have : 1 ≤ Nat.card W := by omega
            omega
          have hltS : Nat.card S < n := by omega
          have hneS : Nonempty S := by
            have : 0 < Nat.card S := by omega
            exact (Nat.card_pos_iff.mp this).1
          have hcut : H.edgeSet.ncard ≤
              (H.induce S).edgeSet.ncard + (H.neighborSet v).ncard :=
            ncard_edgeSet_le_induce_compl_singleton H v
          have hdensS : 2 ^ (t + 1) * Nat.card S ≤ (H.induce S).edgeSet.ncard := by
            have hmul : 2 ^ (t + 1) * Nat.card W = 2 ^ (t + 1) * Nat.card S + 2 ^ (t + 1) := by
              rw [← hcardS, Nat.mul_add, Nat.mul_one]
            omega
          exact (ihn (Nat.card S) hltS (H.induce S) rfl hneS hdensS).trans (isMinor_induce H S)
        · push Not at hlow
          by_cases hcon : ∃ u v : W, H.Adj u v ∧
              (H.neighborSet u ∩ H.neighborSet v).ncard < 2 ^ (t + 1)
          · obtain ⟨u, v, huv, hcn⟩ := hcon
            let H' := H.contractEdge s(u, v)
            have hcard' : Nat.card (Quotient (edgeSetoid s(u, v))) + 1 = Nat.card W :=
              huv.natCard_quotient_edgeSetoid_add_one
            have hlt' : Nat.card (Quotient (edgeSetoid s(u, v))) < n := by omega
            have hne' : Nonempty (Quotient (edgeSetoid s(u, v))) := ⟨contractProj s(u, v) u⟩
            have hdrop : H.edgeSet.ncard =
                H'.edgeSet.ncard + 1 + (H.neighborSet u ∩ H.neighborSet v).ncard :=
              huv.ncard_edgeSet_eq_ncard_contractEdge_add
            have hdens' : 2 ^ (t + 1) * Nat.card (Quotient (edgeSetoid s(u, v))) ≤
                H'.edgeSet.ncard := by
              have hmul : 2 ^ (t + 1) * Nat.card W =
                  2 ^ (t + 1) * Nat.card (Quotient (edgeSetoid s(u, v))) + 2 ^ (t + 1) := by
                rw [← hcard', Nat.mul_add, Nat.mul_one]
              omega
            exact (ihn _ hlt' H' rfl hne' hdens').trans huv.isMinor_contractEdge
          · push Not at hcon
            obtain ⟨v⟩ := hne
            have hdegv : 2 ^ (t + 1) < (H.neighborSet v).ncard := hlow v
            have hp2 : 0 < 2 ^ (t + 1) := by positivity
            have hneN : Nonempty (H.neighborSet v) := by
              have hnz : (H.neighborSet v).ncard ≠ 0 := by omega
              exact (Set.nonempty_of_ncard_ne_zero hnz).to_subtype
            let HN := H.induce (H.neighborSet v)
            have hdegHN : ∀ u : H.neighborSet v, 2 ^ (t + 1) ≤ (HN.neighborSet u).ncard := by
              intro ⟨u, huN⟩
              have hle := hcon v u huN
              have himg : Subtype.val '' HN.neighborSet ⟨u, huN⟩ =
                  H.neighborSet v ∩ H.neighborSet u := by
                ext x
                simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff, Subtype.exists]
                constructor
                · rintro ⟨w, hwN, hwu, rfl⟩; exact ⟨hwN, hwu⟩
                · rintro ⟨hxN, hxu⟩; exact ⟨x, hxN, hxu, rfl⟩
              rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
              exact hle
            have htwo := mul_natCard_le_two_mul_ncard_edgeSet hdegHN
            have hdensHN : 2 ^ t * Nat.card (H.neighborSet v) ≤ HN.edgeSet.ncard := by
              have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
              rw [hp, Nat.mul_assoc] at htwo
              omega
            have hminN := ih ht1 (Nat.card (H.neighborSet v)) HN rfl hneN hdensHN
            exact isMinor_completeGraph_succ_of_induce_neighborSet hminN

/-- **Mader's Theorem (1967)**: every nonempty finite simple graph with
`2 ^ t * Nat.card V ≤ G.edgeSet.ncard` (`1 ≤ t`) contains `K_t` as a minor. -/
theorem exists_isMinor_completeGraph_of_le_ncard_edgeSet [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (hne : Nonempty V) (hdens : 2 ^ t * Nat.card V ≤ G.edgeSet.ncard) :
    IsMinor (completeGraph (Fin t)) G :=
  mader_aux t ht (Nat.card V) G rfl hne hdens

/-- Edge-density bound for `K_t`-minor-free finite simple graphs:
`#G.edgeFinset < 2 ^ t * Fintype.card V` whenever `V` is nonempty. -/
theorem card_edgeFinset_lt_of_not_isMinor_completeGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hne : Nonempty V)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    #G.edgeFinset < 2 ^ t * Fintype.card V := by
  by_contra hge
  push Not at hge
  apply hfree
  apply exists_isMinor_completeGraph_of_le_ncard_edgeSet ht hne
  rw [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset]
  exact hge

/-- Edge-density bound for `K_t`-minor-free finite simple graphs (no nonemptiness needed). -/
theorem card_edgeFinset_le_of_not_isMinor_completeGraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    #G.edgeFinset ≤ 2 ^ t * Fintype.card V := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : G.edgeFinset = ∅ := by
      ext e; rcases e with ⟨a, _⟩; exact (IsEmpty.false a).elim
    simp [this]
  · exact (card_edgeFinset_lt_of_not_isMinor_completeGraph ht hNE hfree).le

/-- Every nonempty induced subgraph of a `K_t`-minor-free graph has a vertex of degree
`< 2 * 2^t`. -/
theorem exists_low_degree_in_finset_of_not_isMinor_completeGraph [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, #(S.filter fun u ↦ G.Adj v u) < 2 * 2 ^ t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let H := G.induce (S : Set V)
  have hHfree : ¬ IsMinor (completeGraph (Fin t)) H :=
    fun h ↦ hfree (h.trans (isMinor_induce G (S : Set V)))
  have hneS : Nonempty (S : Set V) := hS.to_subtype
  have hlt := card_edgeFinset_lt_of_not_isMinor_completeGraph (G := H) ht hneS hHfree
  have hhand := H.sum_degrees_eq_twice_card_edges
  by_contra hall
  push Not at hall
  have hsum : 2 * 2 ^ t * Fintype.card (S : Set V) ≤ ∑ v : (S : Set V), H.degree v := by
    calc 2 * 2 ^ t * Fintype.card (S : Set V)
        = ∑ _v : (S : Set V), (2 * 2 ^ t) := by simp [mul_comm]
      _ ≤ ∑ v : (S : Set V), H.degree v := Finset.sum_le_sum fun ⟨v, hv⟩ _ ↦ by
        have hv' := hall v hv
        have heq : H.degree ⟨v, hv⟩ = #(S.filter fun u ↦ G.Adj v u) := by
          rw [← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
          · intro w hw
            simp only [mem_neighborFinset, Finset.mem_filter] at hw ⊢
            exact ⟨w.2, hw⟩
          · intro w₁ _ w₂ _ h; exact Subtype.ext h
          · intro u hu
            simp only [Finset.mem_filter] at hu
            exact ⟨⟨u, hu.1⟩, (mem_neighborFinset H ⟨v, hv⟩ ⟨u, hu.1⟩).mpr hu.2, rfl⟩
        omega
  rw [mul_assoc] at hsum
  omega

/-- Every `d`-degenerate finite simple graph admits an injective vertex ordering `ord : V → ℕ`
such that every vertex has `< 2 * d` forward neighbors (`ord v < ord u`). -/
theorem exists_acyclic_order_outDegree_lt [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(S.filter fun u ↦ G.Adj v u) < 2 * d) :
    ∃ ord : V → ℕ, Function.Injective ord ∧
      ∀ v : V, #(Finset.univ.filter fun u ↦ G.Adj v u ∧ ord v < ord u) < 2 * d := by
  classical
  have hmain : ∀ (n : ℕ) (S : Finset V), #S = n →
      ∃ ord : V → ℕ, Set.InjOn ord (S : Set V) ∧
        (∀ v ∈ S, ord v < n) ∧
        ∀ v ∈ S, #(S.filter fun u ↦ G.Adj v u ∧ ord v < ord u) < 2 * d := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hempty : S = ∅ := Finset.card_eq_zero.mp hS
      subst hempty
      exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
    | succ n ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀S, hv₀deg⟩ := hdeg S hne
      let S' := S.erase v₀
      have hS' : #S' = n := by rw [Finset.card_erase_of_mem hv₀S, hS]; omega
      obtain ⟨ord', hinj', hlt', hout'⟩ := ih S' hS'
      let ord : V → ℕ := fun x ↦ if x = v₀ then 0 else ord' x + 1
      refine ⟨ord, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe] at ha hb
        by_cases ha0 : a = v₀ <;> by_cases hb0 : b = v₀
        · exact ha0.trans hb0.symm
        · simp [ord, ha0, hb0] at hab
        · simp [ord, ha0, hb0] at hab
        · simp only [ord, ha0, hb0, ↓reduceIte, Nat.add_right_cancel_iff] at hab
          exact hinj' (Finset.mem_erase.mpr ⟨ha0, ha⟩) (Finset.mem_erase.mpr ⟨hb0, hb⟩) hab
      · intro v hv
        by_cases hv0 : v = v₀
        · simp [ord, hv0]
        · simp only [ord, hv0, ↓reduceIte]
          have := hlt' v (Finset.mem_erase.mpr ⟨hv0, hv⟩)
          omega
      · intro v hv
        by_cases hv0 : v = v₀
        · subst hv0
          refine lt_of_le_of_lt ?_ hv₀deg
          exact Finset.card_le_card (fun u hu ↦ by
            simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1⟩)
        · have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hv0, hv⟩
          have hsub : (S.filter fun u ↦ G.Adj v u ∧ ord v < ord u) ⊆
              (S'.filter fun u ↦ G.Adj v u ∧ ord' v < ord' u) := by
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            have hu0 : u ≠ v₀ := by
              intro h; subst h
              simp [ord, hv0] at hu
            refine ⟨Finset.mem_erase.mpr ⟨hu0, hu.1⟩, hu.2.1, ?_⟩
            have hlt := hu.2.2
            simp only [ord, hv0, hu0, ↓reduceIte] at hlt
            omega
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (hout' v hvS')
  obtain ⟨ord, hinj, -, hout⟩ := hmain (Fintype.card V) Finset.univ rfl
  refine ⟨ord, fun a b hab ↦ hinj (Finset.mem_univ a) (Finset.mem_univ b) hab,
    fun v ↦ hout v (Finset.mem_univ v)⟩

end Mader


end Papers.arxiv_2407_07051.ExcludedGrid
