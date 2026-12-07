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

public import Papers.arxiv_2407_07051.AltEnumBounds
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The All-Even Property and Hardness Lifting via Pointwise Products (Section 5)

This module formalizes Section 5 of Curticapean and Neuen (`arXiv:2407.07051v3`):

* **Theorem 5.1 (`thm:alternating-enumerator-alleven`)**: `(Φ_even)↓(H) = 0` for non-bipartite `H`
  over any commutative ring, and `(Φ_even)↓(H) ≠ 0 ↔ H.IsBipartite` in characteristic `0`.
* **Lemma 5.6 (`lem:alternating-enumerator-intersection`)**: Alternating enumerator convolution
  for pointwise products `Φ · Γ`.
* **Theorem 5.7 (`thm:alternating-enumerator-alleven-bipartite`)** and
  **Theorem 5.8 (`thm:alternating-enumerator-alleven-small`)**: Hardness lifting via `Φ · Φ_even`.
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph Cslib.BitString
open scoped BigOperators

section AllEvenProperty

/-- For any spanning subgraph `edgeSubgraph V S` of `H`, its degree at `v` equals the number of
edges in `S` incident to `v`. -/
private theorem degree_edgeSubgraph_eq_card_incident {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ H.edgeFinset) (v : V)
    [DecidableRel (edgeSubgraph V S).Adj] :
    (edgeSubgraph V S).degree v = (S.filter fun e => v ∈ e).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    have hadj : (edgeSubgraph V S).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    exact Finset.mem_filter.mpr ⟨((edgeSubgraph_adj).mp hadj).2, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heS, hve⟩
    have heH : e ∈ H.edgeFinset := hS heS
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp heH
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (edgeSubgraph_adj.mpr ⟨hab.ne, heS⟩), rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (edgeSubgraph_adj.mpr ⟨hab.ne.symm, by rwa [Sym2.eq_swap]⟩), Sym2.eq_swap⟩

/-- In a bipartite graph, every subgraph whose vertices all have even degree has an even number of
edges. -/
private theorem even_card_of_isBipartite_of_allEven {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hbip : H.IsBipartite)
    {S : Finset (Sym2 V)} (hS : S ⊆ H.edgeFinset)
    [DecidableRel (edgeSubgraph V S).Adj]
    (heven : ∀ v : V, Even ((edgeSubgraph V S).degree v)) :
    Even S.card := by
  classical
  obtain ⟨A, B, hAB⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  let Af : Finset V := Finset.univ.filter fun v => v ∈ A
  have hcard : S.card = ∑ v ∈ Af, (S.filter fun e => v ∈ e).card := by
    have h1 : ∀ e ∈ S, (Af.filter fun v => v ∈ e).card = 1 := by
      intro e he
      have heH : e ∈ H.edgeFinset := hS he
      induction e using Sym2.ind with
      | _ u w =>
        have huw : H.Adj u w := SimpleGraph.mem_edgeFinset.mp heH
        rcases hAB.mem_of_adj huw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
        · have hwA : w ∉ A := fun hw => (Set.disjoint_left.mp hAB.disjoint) hw hwB
          have hset : Af.filter (fun v => v ∈ s(u, w)) = {u} := by
            ext v
            simp only [Finset.mem_filter, Af, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_singleton]
            exact ⟨fun ⟨hvA, hv⟩ => hv.elim id (fun h => (hwA (h ▸ hvA)).elim),
              by rintro rfl; exact ⟨huA, Or.inl rfl⟩⟩
          rw [hset, Finset.card_singleton]
        · have huA : u ∉ A := fun hu => (Set.disjoint_left.mp hAB.disjoint) hu huB
          have hset : Af.filter (fun v => v ∈ s(u, w)) = {w} := by
            ext v
            simp only [Finset.mem_filter, Af, Finset.mem_univ, true_and, Sym2.mem_iff,
              Finset.mem_singleton]
            exact ⟨fun ⟨hvA, hv⟩ => hv.elim (fun h => (huA (h ▸ hvA)).elim) id,
              by rintro rfl; exact ⟨hwA, Or.inr rfl⟩⟩
          rw [hset, Finset.card_singleton]
    have hswap : ∑ e ∈ S, (Af.filter fun v => v ∈ e).card =
        ∑ v ∈ Af, (S.filter fun e => v ∈ e).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [Finset.card_eq_sum_ones, ← Finset.sum_congr rfl h1, hswap]
  rw [hcard]
  have hsum_even : ∀ T : Finset V, (∀ v ∈ T, Even (S.filter fun e => v ∈ e).card) →
      Even (∑ v ∈ T, (S.filter fun e => v ∈ e).card) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun v hv => h v (Finset.mem_insert_of_mem hv))
  exact hsum_even Af fun v _ => by
    rw [← degree_edgeSubgraph_eq_card_incident hS v]
    exact heven v

/-- Number of edges in a walk `w : H.Walk a b` incident to `v`, counted with multiplicity, has the
same parity as `(if v = a then 1 else 0) + (if v = b then 1 else 0)`. -/
private theorem walk_incident_parity {V : Type*} [DecidableEq V] {H : SimpleGraph V} :
    ∀ {a b : V} (w : H.Walk a b) (v : V),
      (w.edges.countP (fun e => decide (v ∈ e))) % 2 =
        ((if v = a then 1 else 0) + (if v = b then 1 else 0)) % 2 := by
  intro a b w
  induction w with
  | nil =>
    intro v
    simp only [SimpleGraph.Walk.edges_nil, List.countP_nil]
    split_ifs <;> decide
  | @cons x y z hxy q ih =>
    intro v
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    have hq := ih v
    have hne : x ≠ y := hxy.ne
    by_cases hvx : v = x
    · subst hvx
      have hvy : v ≠ y := hne
      have hmem : v ∈ s(v, y) := Sym2.mem_mk_left v y
      simp only [hmem, decide_true, ↓reduceIte, hvy] at hq ⊢
      omega
    · by_cases hvy : v = y
      · subst hvy
        have hmem : v ∈ s(x, v) := Sym2.mem_mk_right x v
        simp only [hmem, decide_true, ↓reduceIte, hvx] at hq ⊢
        omega
      · have hnot : v ∉ s(x, y) := by simp [Sym2.mem_iff, hvx, hvy]
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hvx, hvy] at hq ⊢
        omega

/-- **Theorem 5.1 (`thm:alternating-enumerator-alleven`, non-bipartite vanishing)**:
Over any commutative ring `R`, if `H` is not bipartite, then `(Φ_even)↓(H) = 0`. -/
theorem alternating_enumerator_alleven_of_not_isBipartite {R : Type*} [CommRing R]
    {V : Type*} [Fintype V] {H : SimpleGraph V} (hnb : ¬H.IsBipartite) :
    (GraphInvariant.allEvenProp R).altEnum H = 0 := by
  classical
  suffices hZ : (GraphInvariant.allEvenProp ℤ).altEnum H = 0 by
    have hrel : (GraphInvariant.allEvenProp ℤ).relabel (Int.castRingHom R) =
        GraphInvariant.allEvenProp R := by
      ext m G
      simp only [GraphInvariant.relabel_toFun]
      rw [← GraphInvariant.eval_fin, ← GraphInvariant.eval_fin,
        GraphInvariant.allEvenProp_eval, GraphInvariant.allEvenProp_eval]
      split_ifs <;> simp
    have hmap := (GraphInvariant.allEvenProp ℤ).map_altEnum (Int.castRingHom R) H
    rw [hrel, hZ, map_zero] at hmap
    exact hmap.symm
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hnb
  push Not at hnb
  obtain ⟨u, w, hw_odd⟩ := hnb
  let C₀ : Finset (Sym2 V) := H.edgeFinset.filter fun e => Odd (w.edges.count e)
  have hC₀_sub : C₀ ⊆ H.edgeFinset := Finset.filter_subset _ _
  have hw_mem_edge : ∀ e ∈ w.edges, e ∈ H.edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (w.edges_subset_edgeSet he)
  have hmod_sum : ∀ (T : Finset (Sym2 V)) (f : Sym2 V → ℕ),
      (T.filter fun e => Odd (f e)).card % 2 = (∑ e ∈ T, f e) % 2 := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.filter_insert, Finset.sum_insert ha]
      by_cases hodd : Odd (f a)
      · rw [ite_eq_left hodd,
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        have hfa : f a % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      · rw [ite_eq_right hodd]
        have hfa : f a % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
        omega
  have hC₀_odd : Odd C₀.card := by
    have hsum_count : ∑ e ∈ H.edgeFinset, w.edges.count e = w.length := by
      have h1 : ∀ l : List (Sym2 V), (∀ e ∈ l, e ∈ H.edgeFinset) →
          ∑ e ∈ H.edgeFinset, l.count e = l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hmem
          simp only [List.count_cons, List.length_cons]
          rw [Finset.sum_add_distrib, ih (fun e he => hmem e (List.mem_cons_of_mem a he))]
          have ha : a ∈ H.edgeFinset := hmem a List.mem_cons_self
          have hbeq : ∑ e ∈ H.edgeFinset, (if a == e then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [beq_eq_false_iff_ne.mpr hba.symm]
            · intro hnot; exact (hnot ha).elim
          have hcount : ∀ e ∈ H.edgeFinset,
              (if e == a then 1 else 0) = (if a == e then 1 else 0) := by
            intro e _
            by_cases h : e = a
            · subst h; simp
            · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
          have hsum_eq : ∑ e ∈ H.edgeFinset, (if (e == a) then 1 else 0) = 1 := by
            rw [Finset.sum_congr rfl hcount, hbeq]
          simpa [beq_iff_eq, add_comm] using congrArg (· + tl.length) hsum_eq
      rw [h1 w.edges hw_mem_edge, SimpleGraph.Walk.length_edges]
    rw [Nat.odd_iff, hmod_sum H.edgeFinset (fun e => w.edges.count e), hsum_count]
    exact Nat.odd_iff.mp hw_odd
  have hC₀_even (v : V) : Even (C₀.filter fun e => v ∈ e).card := by
    have hsum_inc : ∑ e ∈ H.edgeFinset.filter (fun e => v ∈ e), w.edges.count e =
        w.edges.countP (fun e => decide (v ∈ e)) := by
      have h1 : ∀ l : List (Sym2 V), (∀ e ∈ l, e ∈ H.edgeFinset) →
          ∑ e ∈ H.edgeFinset.filter (fun e => v ∈ e), l.count e =
            l.countP (fun e => decide (v ∈ e)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hmem
          simp only [List.count_cons, List.countP_cons]
          rw [Finset.sum_add_distrib, ih (fun e he => hmem e (List.mem_cons_of_mem a he))]
          have ha : a ∈ H.edgeFinset := hmem a List.mem_cons_self
          by_cases hva : v ∈ a
          · have ha_mem : a ∈ H.edgeFinset.filter (fun e => v ∈ e) :=
              Finset.mem_filter.mpr ⟨ha, hva⟩
            have h1 : ∑ e ∈ H.edgeFinset.filter (fun e => v ∈ e),
                (if a == e then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [beq_eq_false_iff_ne.mpr hba.symm]
              · intro hnot; exact (hnot ha_mem).elim
            have hcount : ∀ e ∈ H.edgeFinset.filter (fun e => v ∈ e),
                (if (a == e) then 1 else 0) = (if (e == a) then 1 else 0) := by
              intro e _
              by_cases h : e = a
              · subst h; simp
              · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
            rw [Finset.sum_congr rfl hcount] at h1
            simp only [hva, decide_true, ↓reduceIte]
            simpa [beq_iff_eq, add_comm] using
              congrArg (tl.countP (fun e => decide (v ∈ e)) + ·) h1
          · have h0 : ∑ e ∈ H.edgeFinset.filter (fun e => v ∈ e),
                (if a == e then 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun b hb => ?_
              have hba : a ≠ b := fun h => hva (h ▸ (Finset.mem_filter.mp hb).2)
              simp [beq_eq_false_iff_ne.mpr hba]
            have hcount : ∀ e ∈ H.edgeFinset.filter (fun e => v ∈ e),
                (if (a == e) then 1 else 0) = (if (e == a) then 1 else 0) := by
              intro e _
              by_cases h : e = a
              · subst h; simp
              · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
            rw [Finset.sum_congr rfl hcount] at h0
            simp only [hva, decide_false, Bool.false_eq_true, ↓reduceIte]
            simpa [beq_iff_eq, add_comm] using
              congrArg (tl.countP (fun e => decide (v ∈ e)) + ·) h0
      exact h1 w.edges hw_mem_edge
    have hfilt_eq : C₀.filter (fun e => v ∈ e) =
        (H.edgeFinset.filter (fun e => v ∈ e)).filter (fun e => Odd (w.edges.count e)) := by
      ext e; simp only [C₀, Finset.mem_filter]; tauto
    rw [Nat.even_iff, hfilt_eq, hmod_sum, hsum_inc, walk_incident_parity w v]
    split_ifs <;> decide
  rw [GraphInvariant.altEnum_eq_sum_sub]
  let GoodS : Finset (Finset (Sym2 V)) :=
    H.edgeFinset.powerset.filter fun S => ∀ v : V, Even ((edgeSubgraph V S).degree v)
  have hsum_good : ∑ S ∈ H.edgeFinset.powerset,
        (-1 : ℤ) ^ (H.edgeFinset.card - S.card) *
          (GraphInvariant.allEvenProp ℤ).eval (edgeSubgraph V S) =
      (-1 : ℤ) ^ H.edgeFinset.card * ∑ S ∈ GoodS, (-1 : ℤ) ^ S.card := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [GraphInvariant.allEvenProp_eval]
    split_ifs with hev
    · rw [mul_one, ← pow_add]
      have hle : S.card ≤ H.edgeFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hpar : H.edgeFinset.card + S.card = (H.edgeFinset.card - S.card) + 2 * S.card := by omega
      rw [hpar, pow_add, pow_mul]; simp
    · simp
  rw [hsum_good]
  have hsymm_card (A B : Finset (Sym2 V)) :
      (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have hdisj : Disjoint (A \ B) (B \ A) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
    have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    omega
  have hsymm_mem (S : Finset (Sym2 V)) (hS : S ∈ GoodS) : symmDiff S C₀ ∈ GoodS := by
    rcases Finset.mem_filter.mp hS with ⟨hSp, hev⟩
    have hSsub : S ⊆ H.edgeFinset := Finset.mem_powerset.mp hSp
    have hSDsub : symmDiff S C₀ ⊆ H.edgeFinset := by
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hSsub h1
      · exact hC₀_sub h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSDsub, fun v => ?_⟩
    rw [degree_edgeSubgraph_eq_card_incident hSDsub v]
    have hfilt_sd : (symmDiff S C₀).filter (fun e => v ∈ e) =
        symmDiff (S.filter fun e => v ∈ e) (C₀.filter fun e => v ∈ e) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
    rw [hfilt_sd]
    have h1 := hsymm_card (S.filter fun e => v ∈ e) (C₀.filter fun e => v ∈ e)
    have hev1 : Even (S.filter fun e => v ∈ e).card := by
      rw [← degree_edgeSubgraph_eq_card_incident hSsub v]; exact hev v
    have hev2 : Even (C₀.filter fun e => v ∈ e).card := hC₀_even v
    rcases hev1 with ⟨a, ha⟩
    rcases hev2 with ⟨b, hb⟩
    refine ⟨a + b - ((S.filter fun e => v ∈ e) ∩ (C₀.filter fun e => v ∈ e)).card, ?_⟩
    omega
  have hneg : ∑ S ∈ GoodS, (-1 : ℤ) ^ S.card = -(∑ S ∈ GoodS, (-1 : ℤ) ^ S.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun S => symmDiff S C₀) (fun S => symmDiff S C₀)
      (fun S hS => hsymm_mem S hS) (fun S hS => hsymm_mem S hS)
      (fun S _ => symmDiff_symmDiff_cancel_right C₀ S)
      (fun S _ => symmDiff_symmDiff_cancel_right C₀ S) fun S _ => ?_
    have h1 := hsymm_card S C₀
    rcases hC₀_odd with ⟨r, hr⟩
    have hpar : (symmDiff S C₀).card % 2 ≠ S.card % 2 := by omega
    rcases Nat.even_or_odd S.card with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hodd' : Odd (symmDiff S C₀).card := Nat.odd_iff.mpr (by omega)
      rw [Even.neg_one_pow ⟨a, ha⟩, Odd.neg_one_pow hodd']
      norm_num
    · have heven' : Even (symmDiff S C₀).card := Nat.even_iff.mpr (by omega)
      rw [Odd.neg_one_pow ⟨a, ha⟩, Even.neg_one_pow heven']
  have hzero : ∑ S ∈ GoodS, (-1 : ℤ) ^ S.card = 0 := by linarith
  rw [hzero, mul_zero]

/-- **Theorem 5.1 (`thm:alternating-enumerator-alleven`, exact characterization in characteristic
`0`)**: Over any characteristic-`0` commutative ring `R`, `(Φ_even)↓(H) ≠ 0` if and only if `H`
is bipartite. -/
theorem alternating_enumerator_alleven_ne_zero_iff {R : Type*} [CommRing R] [CharZero R]
    {V : Type*} [Fintype V] (H : SimpleGraph V) :
    (GraphInvariant.allEvenProp R).altEnum H ≠ 0 ↔ H.IsBipartite := by
  classical
  constructor
  · intro hne
    by_contra hnb
    exact hne (alternating_enumerator_alleven_of_not_isBipartite hnb)
  · intro hbip
    have hZ : (GraphInvariant.allEvenProp ℤ).altEnum H ≠ 0 := by
      rw [GraphInvariant.altEnum_eq_sum_sub]
      have hfactor : ∑ S ∈ H.edgeFinset.powerset,
            (-1 : ℤ) ^ (H.edgeFinset.card - S.card) *
              (GraphInvariant.allEvenProp ℤ).eval (edgeSubgraph V S) =
          (-1 : ℤ) ^ H.edgeFinset.card *
            ∑ S ∈ H.edgeFinset.powerset,
              (-1 : ℤ) ^ S.card * (GraphInvariant.allEvenProp ℤ).eval (edgeSubgraph V S) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← mul_assoc, ← pow_add]
        have hle : S.card ≤ H.edgeFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        have hpar : H.edgeFinset.card + S.card = (H.edgeFinset.card - S.card) + 2 * S.card := by
          omega
        rw [hpar, pow_add, pow_mul]; simp
      rw [hfactor]
      have hsum_pos : 0 < ∑ S ∈ H.edgeFinset.powerset,
          (-1 : ℤ) ^ S.card * (GraphInvariant.allEvenProp ℤ).eval (edgeSubgraph V S) := by
        have hnn : ∀ S ∈ H.edgeFinset.powerset,
            0 ≤ (-1 : ℤ) ^ S.card * (GraphInvariant.allEvenProp ℤ).eval (edgeSubgraph V S) := by
          intro S hS
          rw [GraphInvariant.allEvenProp_eval]
          split_ifs with hev
          · have hSsub : S ⊆ H.edgeFinset := Finset.mem_powerset.mp hS
            have hevenS : Even S.card := even_card_of_isBipartite_of_allEven hbip hSsub hev
            rw [Even.neg_one_pow hevenS]; norm_num
          · simp
        have hempty_val : (-1 : ℤ) ^ (∅ : Finset (Sym2 V)).card *
            (GraphInvariant.allEvenProp ℤ).eval (edgeSubgraph V ∅) = 1 := by
          rw [GraphInvariant.allEvenProp_eval, Finset.card_empty, pow_zero, one_mul]
          have hall : ∀ v : V, Even ((edgeSubgraph V ∅).degree v) := fun v => by
            rw [degree_edgeSubgraph_eq_card_incident (H := H) (Finset.empty_subset _) v]
            simp
          rw [ite_eq_left hall]
        have hle := Finset.single_le_sum hnn (Finset.empty_mem_powerset H.edgeFinset)
        linarith
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hsum_pos.ne'
    have hrel : (GraphInvariant.allEvenProp ℤ).relabel (Int.castRingHom R) =
        GraphInvariant.allEvenProp R := by
      ext m G
      simp only [GraphInvariant.relabel_toFun]
      rw [← GraphInvariant.eval_fin, ← GraphInvariant.eval_fin,
        GraphInvariant.allEvenProp_eval, GraphInvariant.allEvenProp_eval]
      split_ifs <;> simp
    have hmap := (GraphInvariant.allEvenProp ℤ).map_altEnum (Int.castRingHom R) H
    rw [hrel] at hmap
    rw [← hmap]
    exact fun h0 => hZ (Int.cast_injective (α := R) (by simpa using h0))

/-- **Lemma 5.6 (`lem:alternating-enumerator-intersection`)**:
For any graph invariants `Φ, Γ` over a commutative ring `R` and any finite graph `H`,
`(Φ · Γ)↓(H) = ∑_{S₁, S₂ ⊆ E(H), S₁ ∪ S₂ = E(H)} Φ↓(H[S₁]) · Γ↓(H[S₂])`. -/
theorem alternating_enumerator_mul {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (Φ Γ : GraphInvariant R) (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Φ.mul Γ).altEnum H =
      ∑ S₁ ∈ H.edgeFinset.powerset, ∑ S₂ ∈ H.edgeFinset.powerset,
        if S₁ ∪ S₂ = H.edgeFinset then
          Φ.altEnum (edgeSubgraph V S₁) * Γ.altEnum (edgeSubgraph V S₂)
        else 0 := by
  classical
  have hfin : ∀ {k : ℕ} (H₀ : SimpleGraph (Fin k)) [DecidableRel H₀.Adj],
      (Φ.mul Γ).altEnum H₀ =
        ∑ S₁ ∈ H₀.edgeFinset.powerset, ∑ S₂ ∈ H₀.edgeFinset.powerset,
          if S₁ ∪ S₂ = H₀.edgeFinset then
            Φ.altEnum (edgeSubgraph (Fin k) S₁) * Γ.altEnum (edgeSubgraph (Fin k) S₂)
          else 0 := by
    intro k H₀ _
    let emb : EdgeIdx k ↪ Sym2 (Fin k) := Function.Embedding.subtype _
    let S₀ : Finset (EdgeIdx k) := H₀.edgeFinset.subtype (fun e => ¬e.IsDiag)
    have hHS₀ : graphOfEdgeSet S₀ = H₀ := by
      ext u v
      simp only [graphOfEdgeSet_adj, Finset.mem_map, Finset.mem_subtype, S₀,
        SimpleGraph.mem_edgeFinset, Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, e, _, he, heuv⟩ => by rw [heuv] at he; exact he,
        fun huv => ⟨huv.ne, s(u, v), by simpa [Sym2.mk_isDiag_iff] using huv.ne, huv, rfl⟩⟩
    have hedgeS₀ : S₀.map emb = H₀.edgeFinset := by
      ext e
      simp only [Finset.mem_map, Finset.mem_subtype, emb, S₀, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun h => h.2, fun he => ⟨?_, he⟩⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [Sym2.mk_isDiag_iff] using (SimpleGraph.mem_edgeFinset.mp he).ne
    have hmul_fun : graphBoolFun (Φ.mul Γ) k = graphBoolFun Φ k * graphBoolFun Γ k := by
      funext a
      simp only [graphBoolFun_apply, Pi.mul_apply, GraphInvariant.mul_toFun]
    have hLHS : (Φ.mul Γ).altEnum H₀ =
        ∑ T₁ ∈ S₀.powerset, ∑ T₂ ∈ S₀.powerset,
          if T₁ ∪ T₂ = S₀ then
            mobiusCoeff (graphBoolFun Φ k) T₁ * mobiusCoeff (graphBoolFun Γ k) T₂
          else 0 := by
      rw [← congrArg (Φ.mul Γ).altEnum hHS₀, ← mobiusCoeff_graphBoolFun_eq_altEnum, hmul_fun,
        mobiusCoeff_mul]
    rw [hLHS]
    have hpow_equiv : ∀ (f : Finset (Sym2 (Fin k)) → R),
        ∑ T ∈ S₀.powerset, f (T.map emb) = ∑ U ∈ H₀.edgeFinset.powerset, f U := by
      intro f
      refine Finset.sum_nbij' (fun T => T.map emb) (fun U => U.subtype (fun e => ¬e.IsDiag))
        ?_ ?_ ?_ ?_ fun _ _ => rfl
      · intro T hT
        rw [Finset.mem_powerset, ← hedgeS₀]
        exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT)
      · intro U hU
        rw [Finset.mem_powerset] at hU ⊢
        intro e he
        have he' : e.1 ∈ H₀.edgeFinset := hU (Finset.mem_subtype.mp he)
        exact Finset.mem_subtype.mpr he'
      · intro T _; ext e; simp [emb, e.2]
      · intro U hU
        ext e
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        refine ⟨fun h => h.2, fun he => ⟨?_, he⟩⟩
        have heH : e ∈ H₀.edgeFinset := (Finset.mem_powerset.mp hU) he
        rw [← hedgeS₀] at heH
        rcases Finset.mem_map.mp heH with ⟨a, _, rfl⟩
        exact a.2
    rw [← hpow_equiv]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [← hpow_equiv]
    refine Finset.sum_congr rfl fun T₂ _ => ?_
    have hunion_iff : T₁ ∪ T₂ = S₀ ↔ T₁.map emb ∪ T₂.map emb = H₀.edgeFinset := by
      rw [← Finset.map_union, ← hedgeS₀]
      exact ⟨fun h => congrArg (Finset.map emb) h, fun h => by
        ext e
        have := congrArg (e.1 ∈ ·) h
        simpa [emb, e.2] using this⟩
    have hge (T : Finset (EdgeIdx k)) : graphOfEdgeSet T = edgeSubgraph (Fin k) (T.map emb) := by
      ext u v; simp [graphOfEdgeSet_adj, edgeSubgraph_adj, emb]
    simp only [hunion_iff]
    split_ifs
    · rw [mobiusCoeff_graphBoolFun_eq_altEnum, mobiusCoeff_graphBoolFun_eq_altEnum, hge, hge]
    · rfl
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H₀ : SimpleGraph (Fin (Fintype.card V)) := H.map e.toEmbedding
  let hiso : H ≃g H₀ := SimpleGraph.Iso.map e H
  rw [(Φ.mul Γ).altEnum_congr hiso, hfin H₀]
  let φ : Sym2 V ↪ Sym2 (Fin (Fintype.card V)) := sym2MapEmbedding e.toEmbedding
  let ψ : Sym2 (Fin (Fintype.card V)) ↪ Sym2 V := sym2MapEmbedding e.symm.toEmbedding
  have hψφ : ∀ x, ψ (φ x) = x := fun x => by induction x using Sym2.ind with | _ u v => simp [φ, ψ]
  have hφψ : ∀ y, φ (ψ y) = y := fun y => by induction y using Sym2.ind with | _ u v => simp [φ, ψ]
  have hedge : H.edgeFinset.map φ = H₀.edgeFinset := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, φ,
        sym2MapEmbedding_apply]
      constructor
      · rintro ⟨a, ha, hae⟩
        induction a using Sym2.ind with
        | _ x y =>
          have hrel : H₀.Adj (e x) (e y) := hiso.map_rel_iff.mpr ha
          rcases Sym2.eq_iff.mp (by simpa using hae : s(e x, e y) = s(u, v)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hrel
          · exact hrel.symm
      · intro huv
        exact ⟨s(e.symm u, e.symm v), hiso.symm.map_rel_iff.mpr huv, by simp⟩
  have hpow : ∀ (f : Finset (Sym2 (Fin (Fintype.card V))) → R),
      ∑ U ∈ H₀.edgeFinset.powerset, f U = ∑ S ∈ H.edgeFinset.powerset, f (S.map φ) := by
    intro f
    symm
    refine Finset.sum_nbij' (fun S => S.map φ) (fun U => U.map ψ) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro S hS; rw [Finset.mem_powerset, ← hedge]
      exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hS)
    · intro U hU
      rw [Finset.mem_powerset] at hU ⊢
      have h1 := Finset.map_subset_map (f := ψ).mpr hU
      have h2 : H₀.edgeFinset.map ψ = H.edgeFinset := by
        rw [← hedge, Finset.map_map]; ext x; simp [hψφ]
      rwa [h2] at h1
    · intro S _; rw [Finset.map_map]; ext x; simp [hψφ]
    · intro U _; rw [Finset.map_map]; ext y; simp [hφψ]
  rw [hpow]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [hpow]
  refine Finset.sum_congr rfl fun S₂ _ => ?_
  have hunion : S₁.map φ ∪ S₂.map φ = H₀.edgeFinset ↔ S₁ ∪ S₂ = H.edgeFinset := by
    rw [← Finset.map_union, ← hedge]
    exact ⟨fun h => by
      have h1 := congrArg (Finset.map ψ) h
      rw [Finset.map_map, Finset.map_map] at h1
      ext x; simpa [hψφ] using congrArg (x ∈ ·) h1,
      fun h => congrArg (Finset.map φ) h⟩
  simp only [hunion]
  split_ifs
  · rw [Φ.altEnum_congr (edgeSubgraphIsoEquiv e S₁), Γ.altEnum_congr (edgeSubgraphIsoEquiv e S₂)]
  · rfl

/-- **Theorem 5.7 (`thm:alternating-enumerator-alleven-bipartite`)**:
If `Φ` is a graph property over a characteristic-`0` commutative ring `R` whose intersection
`Φ · Φ_even` on `k`-vertex graphs is nonempty and contains only bipartite graphs, then there exist
a `k`-vertex graph `H` and `ℓ ≥ k / 2` with `Φ↓(H) ≠ 0` and `K_ℓ ⊆ H`. -/
theorem alternating_enumerator_alleven_bipartite {R : Type*} [CommRing R] [CharZero R] {k : ℕ}
    (Φ : GraphInvariant R) (hprop : Φ.IsGraphProperty)
    (hne : ((Φ.mul (GraphInvariant.allEvenProp R)).supp k).Nonempty)
    (hbip : ∀ G ∈ (Φ.mul (GraphInvariant.allEvenProp R)).supp k, G.IsBipartite) :
    ∃ (H : SimpleGraph (Fin k)) (ℓ : ℕ),
      (k : ℝ) / 2 ≤ (ℓ : ℝ) ∧ Φ.altEnum H ≠ 0 ∧
        HasSubgraphCopy (⊤ : SimpleGraph (Fin ℓ)) H := by
  classical
  let Ψ := Φ.mul (GraphInvariant.allEvenProp R)
  have hprop' := GraphInvariant.isGraphProperty_iff.mp hprop
  have hΨ_top_ne : Ψ.altEnum (⊤ : SimpleGraph (Fin k)) ≠ 0 := by
    let ΦZ : GraphInvariant ℤ := Φ.relabel fun r => if r = 1 then 1 else 0
    let ΨZ := ΦZ.mul (GraphInvariant.allEvenProp ℤ)
    have hΨ_cast : ΨZ.relabel (Int.castRingHom R) = Ψ := by
      ext m G
      simp only [ΨZ, Ψ, GraphInvariant.relabel_toFun, GraphInvariant.mul_toFun, map_mul]
      congr 1
      · rcases hprop' m G with h0 | h1
        · simp [ΦZ, h0, zero_ne_one]
        · simp [ΦZ, h1]
      · rw [← GraphInvariant.eval_fin, ← GraphInvariant.eval_fin,
          GraphInvariant.allEvenProp_eval, GraphInvariant.allEvenProp_eval]
        split_ifs <;> simp
    have hZ_ne : ΨZ.altEnum (⊤ : SimpleGraph (Fin k)) ≠ 0 := by
      rw [GraphInvariant.altEnum_eq_sum_sub]
      have hfactor : ∑ S ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset,
            (-1 : ℤ) ^ ((⊤ : SimpleGraph (Fin k)).edgeFinset.card - S.card) *
              ΨZ.eval (edgeSubgraph (Fin k) S) =
          (-1 : ℤ) ^ (⊤ : SimpleGraph (Fin k)).edgeFinset.card *
            ∑ S ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset,
              (-1 : ℤ) ^ S.card * ΨZ.eval (edgeSubgraph (Fin k) S) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← mul_assoc, ← pow_add]
        have hle : S.card ≤ (⊤ : SimpleGraph (Fin k)).edgeFinset.card :=
          Finset.card_le_card (Finset.mem_powerset.mp hS)
        have hpar : (⊤ : SimpleGraph (Fin k)).edgeFinset.card + S.card =
            ((⊤ : SimpleGraph (Fin k)).edgeFinset.card - S.card) + 2 * S.card := by omega
        rw [hpar, pow_add, pow_mul]; simp
      rw [hfactor]
      have hterm_nn : ∀ S ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset,
          0 ≤ (-1 : ℤ) ^ S.card * ΨZ.eval (edgeSubgraph (Fin k) S) := by
        intro S hS
        have hSsub : S ⊆ (⊤ : SimpleGraph (Fin k)).edgeFinset := Finset.mem_powerset.mp hS
        by_cases hval : Ψ.toFun k (edgeSubgraph (Fin k) S) = 0
        · have h0 : ΨZ.eval (edgeSubgraph (Fin k) S) = 0 := by
            rw [GraphInvariant.eval_fin]
            have hEq : (ΨZ.toFun k (edgeSubgraph (Fin k) S) : R) =
                Ψ.toFun k (edgeSubgraph (Fin k) S) := by
              have := congrFun (congrFun (congrArg GraphInvariant.toFun hΨ_cast) k)
                (edgeSubgraph (Fin k) S)
              simpa [GraphInvariant.relabel_toFun] using this
            exact Int.cast_injective (α := R) (by simpa [hval] using hEq)
          rw [h0, mul_zero]
        · have hmem : edgeSubgraph (Fin k) S ∈ Ψ.supp k := GraphInvariant.mem_supp_iff.mpr hval
          have hbG : (edgeSubgraph (Fin k) S).IsBipartite := hbip _ hmem
          have hevG : ∀ v : Fin k, Even ((edgeSubgraph (Fin k) S).degree v) := by
            by_contra hnot
            have h0 : (GraphInvariant.allEvenProp R).toFun k (edgeSubgraph (Fin k) S) = 0 := by
              rw [← GraphInvariant.eval_fin, GraphInvariant.allEvenProp_eval, ite_eq_right hnot]
            exact hval (by simp [Ψ, h0])
          have hSself : S ⊆ (edgeSubgraph (Fin k) S).edgeFinset := by
            rw [edgeFinset_edgeSubgraph_of_subset hSsub]
          have hevS : Even S.card := even_card_of_isBipartite_of_allEven hbG hSself hevG
          rw [Even.neg_one_pow hevS, one_mul, GraphInvariant.eval_fin]
          have h1 : ΨZ.toFun k (edgeSubgraph (Fin k) S) = 1 := by
            have hΦ1 : Φ.toFun k (edgeSubgraph (Fin k) S) = 1 := by
              rcases hprop' k (edgeSubgraph (Fin k) S) with h0 | h1
              · exact (hval (by simp [Ψ, h0])).elim
              · exact h1
            simp only [ΨZ, GraphInvariant.mul_toFun, ΦZ, GraphInvariant.relabel_toFun, hΦ1,
              ↓reduceIte, one_mul]
            rw [← GraphInvariant.eval_fin, GraphInvariant.allEvenProp_eval, ite_eq_left hevG]
          linarith
      obtain ⟨G₀, hG₀⟩ := hne
      let S₀ := G₀.edgeFinset
      have hS₀_sub : S₀ ⊆ (⊤ : SimpleGraph (Fin k)).edgeFinset := by
        intro e he
        induction e using Sym2.ind with
        | _ u v => exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp he).ne
      have hG₀_eq : edgeSubgraph (Fin k) S₀ = G₀ := by
        ext u v
        simp only [edgeSubgraph_adj, S₀, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
      have hG₀_pos : 0 < (-1 : ℤ) ^ S₀.card * ΨZ.eval (edgeSubgraph (Fin k) S₀) := by
        have hval : Ψ.toFun k G₀ ≠ 0 := GraphInvariant.mem_supp_iff.mp hG₀
        have hbG : G₀.IsBipartite := hbip G₀ hG₀
        have hevG : ∀ v : Fin k, Even (G₀.degree v) := by
          by_contra hnot
          have h0 : (GraphInvariant.allEvenProp R).toFun k G₀ = 0 := by
            rw [← GraphInvariant.eval_fin, GraphInvariant.allEvenProp_eval, ite_eq_right hnot]
          exact hval (by simp [Ψ, h0])
        have hevS : Even S₀.card := by
          have hev' : ∀ v : Fin k, Even ((edgeSubgraph (Fin k) S₀).degree v) := by
            intro v; convert hevG v using 2
          exact even_card_of_isBipartite_of_allEven (H := G₀) hbG Finset.Subset.rfl hev'
        rw [Even.neg_one_pow hevS, one_mul, hG₀_eq, GraphInvariant.eval_fin]
        have hΦ1 : Φ.toFun k G₀ = 1 :=
          (hprop' k G₀).resolve_left (fun h0 => hval (by simp [Ψ, h0]))
        simp only [ΨZ, GraphInvariant.mul_toFun, ΦZ, GraphInvariant.relabel_toFun, hΦ1,
          ↓reduceIte, one_mul]
        rw [← GraphInvariant.eval_fin, GraphInvariant.allEvenProp_eval, ite_eq_left hevG]
        norm_num
      have hsum_pos : 0 < ∑ S ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset,
          (-1 : ℤ) ^ S.card * ΨZ.eval (edgeSubgraph (Fin k) S) :=
        lt_of_lt_of_le hG₀_pos (Finset.single_le_sum hterm_nn (Finset.mem_powerset.mpr hS₀_sub))
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hsum_pos.ne'
    have hmap := ΨZ.map_altEnum (Int.castRingHom R) (⊤ : SimpleGraph (Fin k))
    rw [hΨ_cast] at hmap
    rw [← hmap]
    exact fun h0 => hZ_ne (Int.cast_injective (α := R) (by simpa using h0))
  rw [alternating_enumerator_mul] at hΨ_top_ne
  have hex : ∃ S₁ ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset,
      ∃ S₂ ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset.powerset,
        S₁ ∪ S₂ = (⊤ : SimpleGraph (Fin k)).edgeFinset ∧
          Φ.altEnum (edgeSubgraph (Fin k) S₁) ≠ 0 ∧
          (GraphInvariant.allEvenProp R).altEnum (edgeSubgraph (Fin k) S₂) ≠ 0 := by
    by_contra! hall
    apply hΨ_top_ne
    refine Finset.sum_eq_zero fun S₁ hS₁ => Finset.sum_eq_zero fun S₂ hS₂ => ?_
    split_ifs with hunion
    · by_cases h1 : Φ.altEnum (edgeSubgraph (Fin k) S₁) = 0
      · rw [h1, zero_mul]
      · rw [hall S₁ hS₁ S₂ hS₂ hunion h1, mul_zero]
    · rfl
  obtain ⟨S₁, _, S₂, _, hunion, hΦ1, heven2⟩ := hex
  have hbip2 : (edgeSubgraph (Fin k) S₂).IsBipartite :=
    (alternating_enumerator_alleven_ne_zero_iff _).mp heven2
  obtain ⟨A₀, B, hAB₀⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip2
  let A : Set (Fin k) := Bᶜ
  have hAB : (edgeSubgraph (Fin k) S₂).IsBipartiteWith A B :=
    ⟨disjoint_compl_left, fun _ _ hadj =>
      (hAB₀.mem_of_adj hadj).elim
        (fun h => Or.inl ⟨Set.disjoint_left.mp hAB₀.disjoint h.1, h.2⟩)
        (fun h => Or.inr ⟨h.1, Set.disjoint_left.mp hAB₀.disjoint h.2⟩)⟩
  let Af : Finset (Fin k) := Finset.univ.filter fun v => v ∈ A
  let Bf : Finset (Fin k) := Finset.univ.filter fun v => v ∈ B
  have hcover : Af.card + Bf.card = k := by
    have hunionV : Af ∪ Bf = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Af, Bf, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint Af Bf := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunionV, Finset.card_univ, Fintype.card_fin]
  have hclique : ∀ (C : Finset (Fin k)),
      (∀ u ∈ C, ∀ v ∈ C, ¬(edgeSubgraph (Fin k) S₂).Adj u v) →
        HasSubgraphCopy (⊤ : SimpleGraph (Fin C.card)) (edgeSubgraph (Fin k) S₁) := by
    intro C hCindep
    let eC : Fin C.card ≃ {v : Fin k // v ∈ C} := (Fintype.equivFinOfCardEq (by simp)).symm
    rw [hasSubgraphCopy_iff_exists_emb]
    refine ⟨⟨fun i => (eC i).1, fun i j hEq => eC.injective (Subtype.ext hEq)⟩, fun i j hij => ?_⟩
    have hne : (eC i).1 ≠ (eC j).1 := fun h => hij (eC.injective (Subtype.ext h))
    have hmem_top : s((eC i).1, (eC j).1) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr hne
    rw [← hunion, Finset.mem_union] at hmem_top
    rcases hmem_top with h1 | h2
    · exact edgeSubgraph_adj.mpr ⟨hne, h1⟩
    · exact (hCindep _ (eC i).2 _ (eC j).2 (edgeSubgraph_adj.mpr ⟨hne, h2⟩)).elim
  by_cases hABcard : Bf.card ≤ Af.card
  · refine ⟨edgeSubgraph (Fin k) S₁, Af.card, ?_, hΦ1, hclique Af fun u hu v hv hadj => ?_⟩
    · have : k ≤ 2 * Af.card := by omega
      have hR : (k : ℝ) ≤ (2 * Af.card : ℕ) := by exact_mod_cast this
      push_cast at hR; linarith
    · rcases hAB.mem_of_adj hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
      · exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_filter.mp hv).2 hvB
      · exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_filter.mp hu).2 huB
  · refine ⟨edgeSubgraph (Fin k) S₁, Bf.card, ?_, hΦ1, hclique Bf fun u hu v hv hadj => ?_⟩
    · have : k ≤ 2 * Bf.card := by omega
      have hR : (k : ℝ) ≤ (2 * Bf.card : ℕ) := by exact_mod_cast this
      push_cast at hR; linarith
    · rcases hAB.mem_of_adj hadj with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact Set.disjoint_left.mp hAB.disjoint huA (Finset.mem_filter.mp hu).2
      · exact Set.disjoint_left.mp hAB.disjoint hvA (Finset.mem_filter.mp hv).2

/-- Every bipartite graph on `k` vertices has at most `⌊k^2 / 4⌋` edges (Mantel's bound). -/
private theorem card_edgeFinset_le_of_isBipartite {k : ℕ} {G : SimpleGraph (Fin k)}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.edgeFinset.card ≤ k * k / 4 := by
  classical
  obtain ⟨A₀, B, hAB₀⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
  let A : Set (Fin k) := Bᶜ
  have hAB : G.IsBipartiteWith A B :=
    ⟨disjoint_compl_left, fun _ _ hadj =>
      (hAB₀.mem_of_adj hadj).elim
        (fun h => Or.inl ⟨Set.disjoint_left.mp hAB₀.disjoint h.1, h.2⟩)
        (fun h => Or.inr ⟨h.1, Set.disjoint_left.mp hAB₀.disjoint h.2⟩)⟩
  let Af : Finset (Fin k) := Finset.univ.filter fun v => v ∈ A
  let Bf : Finset (Fin k) := Finset.univ.filter fun v => v ∈ B
  have hsum : Af.card + Bf.card = k := by
    have hunion : Af ∪ Bf = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Af, Bf, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_compl_iff]
      tauto
    have hdisj : Disjoint Af Bf := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact Set.disjoint_left.mp hAB.disjoint (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle_prod : G.edgeFinset.card ≤ Af.card * Bf.card := by
    rw [← Finset.card_product]
    by_cases hk0 : k = 0
    · subst hk0
      have hemp : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
      simp [hemp]
    refine Finset.card_le_card_of_injOn (fun e =>
      if h : ∃ u ∈ Af, ∃ v ∈ Bf, e = s(u, v) then (h.choose, h.choose_spec.2.choose)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro e he
      have hex : ∃ u ∈ Af, ∃ v ∈ Bf, e = s(u, v) := by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          rcases hAB.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩,
              v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩, rfl⟩
          · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩,
              u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Sym2.eq_swap⟩
      simp only [hex, ↓reduceDIte]
      exact Finset.mem_product.mpr ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec.1⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have hex₁ : ∃ u ∈ Af, ∃ v ∈ Bf, e₁ = s(u, v) := by
        induction e₁ using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₁
          rcases hAB.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩,
              v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩, rfl⟩
          · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩,
              u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Sym2.eq_swap⟩
      have hex₂ : ∃ u ∈ Af, ∃ v ∈ Bf, e₂ = s(u, v) := by
        induction e₂ using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he₂
          rcases hAB.mem_of_adj huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩,
              v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩, rfl⟩
          · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩,
              u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩, Sym2.eq_swap⟩
      simp only [hex₁, hex₂, ↓reduceDIte] at hEq
      have h1 : hex₁.choose = hex₂.choose := congrArg Prod.fst hEq
      have h2 : hex₁.choose_spec.2.choose = hex₂.choose_spec.2.choose := congrArg Prod.snd hEq
      calc e₁ = s(hex₁.choose, hex₁.choose_spec.2.choose) := hex₁.choose_spec.2.choose_spec.2
        _ = s(hex₂.choose, hex₂.choose_spec.2.choose) :=
            congrArg₂ (fun a b => s(a, b)) h1 h2
        _ = e₂ := hex₂.choose_spec.2.choose_spec.2.symm
  have h4 : 4 * (Af.card * Bf.card) ≤ k * k := by
    have : 4 * (Af.card * Bf.card) ≤ (Af.card + Bf.card) * (Af.card + Bf.card) := by
      have : (Af.card : ℤ) ^ 2 + (Bf.card : ℤ) ^ 2 ≥ 2 * (Af.card : ℤ) * (Bf.card : ℤ) := by
        nlinarith [sq_nonneg ((Af.card : ℤ) - (Bf.card : ℤ))]
      zify; nlinarith
    rwa [hsum] at this
  exact hle_prod.trans ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith))

/-- **Theorem 5.8 (`thm:alternating-enumerator-alleven-small`)**:
Let `R` be a characteristic-`0` commutative ring, `k ≥ 1`, `ℓ + k^2 / 4 ≤ k.choose 2`, and `Φ` a
graph invariant over `R` such that
`1 ≤ |supp_k(Φ · Φ_even)| ≤ 2^(k.choose 2 - k^2 / 4 - ℓ)`.
Then there is a `k`-vertex graph `H` with `Φ↓(H) ≠ 0` and `|E(H)| ≥ ℓ`. -/
theorem alternating_enumerator_alleven_small {R : Type*} [CommRing R] [CharZero R] {k ℓ : ℕ}
    (hℓ : k * k / 4 + ℓ ≤ k.choose 2) (Φ : GraphInvariant R)
    (hpos : 1 ≤ ((Φ.mul (GraphInvariant.allEvenProp R)).supp k).card)
    (hle : ((Φ.mul (GraphInvariant.allEvenProp R)).supp k).card ≤
      2 ^ (k.choose 2 - (k * k / 4 + ℓ))) :
    ∃ H : SimpleGraph (Fin k),
      ℓ ≤ (by classical exact H.edgeFinset.card) ∧ Φ.altEnum H ≠ 0 := by
  classical
  let Ψ := Φ.mul (GraphInvariant.allEvenProp R)
  obtain ⟨F, hFcard, hFne⟩ :=
    alternating_enumerator_small (ℓ := k * k / 4 + ℓ) hℓ Ψ hpos hle
  rw [alternating_enumerator_mul] at hFne
  have hex : ∃ S₁ ∈ F.edgeFinset.powerset, ∃ S₂ ∈ F.edgeFinset.powerset,
      S₁ ∪ S₂ = F.edgeFinset ∧
        Φ.altEnum (edgeSubgraph (Fin k) S₁) ≠ 0 ∧
        (GraphInvariant.allEvenProp R).altEnum (edgeSubgraph (Fin k) S₂) ≠ 0 := by
    by_contra! hall
    apply hFne
    refine Finset.sum_eq_zero fun S₁ hS₁ => Finset.sum_eq_zero fun S₂ hS₂ => ?_
    split_ifs with hunion
    · by_cases h1 : Φ.altEnum (edgeSubgraph (Fin k) S₁) = 0
      · rw [h1, zero_mul]
      · rw [hall S₁ hS₁ S₂ hS₂ hunion h1, mul_zero]
    · rfl
  obtain ⟨S₁, hS₁, S₂, hS₂, hunion, hΦ1, heven2⟩ := hex
  have hS₁_sub : S₁ ⊆ F.edgeFinset := Finset.mem_powerset.mp hS₁
  have hS₂_sub : S₂ ⊆ F.edgeFinset := Finset.mem_powerset.mp hS₂
  have hbip2 : (edgeSubgraph (Fin k) S₂).IsBipartite :=
    (alternating_enumerator_alleven_ne_zero_iff _).mp heven2
  have hS₂_card : S₂.card ≤ k * k / 4 := by
    have := card_edgeFinset_le_of_isBipartite hbip2
    rwa [edgeFinset_edgeSubgraph_of_subset hS₂_sub] at this
  have hS₁_card : ℓ ≤ S₁.card := by
    have hu : F.edgeFinset.card ≤ S₁.card + S₂.card := by
      rw [← hunion]; exact Finset.card_union_le S₁ S₂
    omega
  refine ⟨edgeSubgraph (Fin k) S₁, ?_, hΦ1⟩
  have hedge1 : (edgeSubgraph (Fin k) S₁).edgeFinset = S₁ :=
    edgeFinset_edgeSubgraph_of_subset hS₁_sub
  rw [← hedge1] at hS₁_card
  convert hS₁_card

end AllEvenProperty

end Papers.arxiv_2407_07051
