module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Buzdalov, Pavel Martynov, Sergey
   Pankratov, Vitaly Aksenov, Stefan Schmid, "In the Search of Optimal Tree Networks: Hardness
   and Heuristics", arXiv:2403.03724, https://arxiv.org/abs/2403.03724. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2403_03724.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Papers.arxiv_2403_03724.TreeDistance

/-!
# NP Membership of OLA and OBT (`arXiv:2403.03724`)

This module proves that both decision problems in `arXiv:2403.03724` belong to
`Cslib.Complexity.NP`:

- `OLA_mem_NP`: `OLA ∈ NP encOLA`, verified via `Cslib.Complexity.Graph.verifyOrdering` by
  decoding a vertex permutation from unary blocks and summing edge stretches `i - j`.
- `OBT_mem_NP`: `OBT ∈ NP encOBT`, verified by decoding a rooted parent pointer `p`, depth array
  `h`, and distance matrix `D` from unary blocks of width `n`, checking the local parent-depth
  tree characterization, degree bound `≤ 3`, local distance-matrix characterization, matrix
  symmetry, and binary-arithmetic arrangement cost `≤ bound`.

All declarations live in `namespace Papers.arxiv_2403_03724` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2403_03724

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### List-Sum Bridge Helper -/

private theorem list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- A nested `List.range` sum over `0 ≤ j < i < n` equals the corresponding `Finset` double sum
over `Fin n`. -/
theorem sum_range_flatMap_range (n : ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range n).flatMap fun i => (List.range i).map fun j => f i j).sum =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), f i.val j.val := by
  rw [list_sum_flatMap]
  have hmap : ∀ m (g : ℕ → ℕ), ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [hmap]
  refine (Fin.sum_univ_eq_sum_range
    (fun i => ((List.range i).map fun j => f i j).sum) n).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmap, Finset.sum_range]
  refine Finset.sum_nbij (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin n))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-! ### NP Membership of OLA -/

/-- Executable linear arrangement cost of an ordering `p` of vertices of `G`. -/
private def olaOrderCost (G : Graph) (p : List ℕ) : ℕ :=
  ((List.range p.length).flatMap fun i =>
    (List.range i).map fun j =>
      if G.adjBool (p.getD i 0) (p.getD j 0) then i - j else 0).sum

/-- `olaOrderCost` is computable in polynomial time (producing a binary natural number). -/
private theorem computableInPolyTime_olaOrderCost :
    ComputableInPolyTime (fun q : OLAInstance × List ℕ => olaOrderCost q.1.graph q.2)
      (encPair encOLA (encList encNat)) encNat := by
  have hlen : ComputableInPolyTime (fun q : OLAInstance × List ℕ => q.2.length)
      (encPair encOLA (encList encNat)) encUnary :=
    (length_list encNat).comp (snd _ _)
  have houter : ComputableInPolyTime
      (fun q : OLAInstance × List ℕ => List.range q.2.length)
      (encPair encOLA (encList encNat)) (encList encUnary) :=
    range.comp hlen
  have hinner : ComputableInPolyTime
      (fun r : (OLAInstance × List ℕ) × ℕ =>
        (List.range r.2).map fun j =>
          if r.1.1.graph.adjBool (r.1.2.getD r.2 0) (r.1.2.getD j 0) then r.2 - j else 0)
      (encPair (encPair encOLA (encList encNat)) encUnary) (encList encNat) := by
    refine mapWithInput (range.comp (snd _ _)) ?_
    have hcond : ComputableInPolyTime
        (fun s : ((OLAInstance × List ℕ) × ℕ) × ℕ =>
          s.1.1.1.graph.adjBool (s.1.1.2.getD s.1.2 0) (s.1.1.2.getD s.2 0))
        (encPair (encPair (encPair encOLA (encList encNat)) encUnary) encUnary) encBool := by
      fun_prop
    have hdiff : ComputableInPolyTime
        (fun s : ((OLAInstance × List ℕ) × ℕ) × ℕ => s.1.2 - s.2)
        (encPair (encPair (encPair encOLA (encList encNat)) encUnary) encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    exact ComputableInPolyTime.ite hcond hdiff (const 0)
  unfold olaOrderCost
  exact binary_sum.comp (flatMapWithInput houter hinner)

/-- For any duplicate-free list `p` enumerating `G.vertices`, `olaOrderCost G p` equals the
`olaCost` of the induced bijection `φ_p`. -/
private theorem exists_ola_iff_exists_ordering (x : OLAInstance) :
    x ∈ OLA ↔ ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧
      olaOrderCost x.graph p ≤ x.bound := by
  have hcost : ∀ (p : List ℕ) (hnd : p.Nodup) (hmem : ∀ v, v ∈ p ↔ v ∈ x.graph.vertices),
      let e : Fin p.length ≃ {v // v ∈ x.graph.vertices} :=
        (hnd.getEquiv p).trans (Equiv.subtypeEquivRight hmem)
      let φ : {v // v ∈ x.graph.vertices} ≃ Fin (Fintype.card {v // v ∈ x.graph.vertices}) :=
        e.symm.trans (finCongr (by rw [← Fintype.card_of_bijective e.bijective, Fintype.card_fin]))
      olaOrderCost x.graph p = olaCost x.graph.induced φ := by
    intro p hnd hmem e φ
    let H : SimpleGraph (Fin p.length) := x.graph.induced.comap e
    have hdec : DecidableRel H.Adj := fun i j =>
      inferInstanceAs (Decidable (x.graph.induced.Adj (e i) (e j)))
    let iso : H ≃g x.graph.induced :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    have hiso := olaCost_iso iso
      ((Equiv.refl (Fin p.length)).trans (finCongr (Fintype.card_fin _).symm))
    have hφ : φ = ((iso.toEquiv.symm.trans
        ((Equiv.refl (Fin p.length)).trans (finCongr (Fintype.card_fin _).symm))).trans
        (finCongr (Fintype.card_congr iso.toEquiv))) := by
      ext v
      simp [φ, iso]
    rw [hφ, hiso, olaCost_eq_sum_lt, olaOrderCost, sum_range_flatMap_range]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hei : (e i : ℕ) = p.getD i.val 0 := by
      simp [e, List.Nodup.getEquiv, List.getD_eq_getElem?_getD]
    have hej : (e j : ℕ) = p.getD j.val 0 := by
      simp [e, List.Nodup.getEquiv, List.getD_eq_getElem?_getD]
    have hadj : x.graph.adjBool (p.getD i.val 0) (p.getD j.val 0) = true ↔ H.Adj i j := by
      rw [← hei, ← hej, Graph.adjBool_eq_true_iff]
      rfl
    by_cases h : H.Adj i j
    · rw [ite_eq_left (hadj.mpr h), ite_eq_left h]
      simp only [Equiv.trans_apply, Equiv.refl_apply, finCongr_apply, Fin.val_cast]
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hj)]
    · rw [ite_eq_right (mt hadj.mp h), ite_eq_right h]
  constructor
  · rintro ⟨φ, hφ⟩
    let k := Fintype.card {v // v ∈ x.graph.vertices}
    let p : List ℕ := (List.finRange k).map fun i => (φ.symm i).val
    have hnd : p.Nodup := by
      refine (List.nodup_finRange k).map ?_
      intro a b hab
      exact φ.symm.injective (Subtype.ext hab)
    have hmem : ∀ v, v ∈ p ↔ v ∈ x.graph.vertices := by
      intro v
      simp only [p, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (φ.symm i).property
      · intro hv; exact ⟨φ ⟨v, hv⟩, by simp⟩
    refine ⟨p, hnd, hmem, ?_⟩
    have hceq := hcost p hnd hmem
    dsimp only at hceq
    rw [hceq]
    have hlen : p.length = k := by simp [p]
    have heq_φ :
        (((hnd.getEquiv p).trans (Equiv.subtypeEquivRight hmem)).symm.trans
          (finCongr (by
            rw [← Fintype.card_of_bijective
              ((hnd.getEquiv p).trans (Equiv.subtypeEquivRight hmem)).bijective,
              Fintype.card_fin]))) = φ := by
      ext v
      have hidx : ∀ i : Fin p.length,
          ((hnd.getEquiv p) i : ℕ) = (φ.symm ⟨i.val, by omega⟩).val := by
        intro i
        change p[i.val] = (φ.symm ⟨i.val, by omega⟩).val
        simp only [p, List.getElem_map, List.getElem_finRange]
        rfl
      have hsymm : ((hnd.getEquiv p).trans (Equiv.subtypeEquivRight hmem)).symm v =
          ⟨(φ v).val, by omega⟩ := by
        apply ((hnd.getEquiv p).trans (Equiv.subtypeEquivRight hmem)).injective
        ext
        simp only [Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
          hidx]
        have hfin : (⟨(φ v).val, _⟩ : Fin k) = φ v := Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply]
      change (((hnd.getEquiv p).trans (Equiv.subtypeEquivRight hmem)).symm v).val = (φ v).val
      rw [hsymm]
    rw [heq_φ]
    exact hφ
  · rintro ⟨p, hnd, hmem, hle⟩
    have hceq := hcost p hnd hmem
    dsimp only at hceq
    exact ⟨_, hceq ▸ hle⟩

/-- **OLA belongs to NP**: a certificate encodes a permutation of the vertices as unary blocks
decoded by `Cslib.Complexity.Graph.verifyOrdering`. -/
theorem OLA_mem_NP : OLA ∈ NP encOLA := by
  have hset : OLA = {x : OLAInstance | ∃ p : List ℕ, p.Nodup ∧
      (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧ olaOrderCost x.graph p ≤ x.bound} :=
    Set.ext exists_ola_iff_exists_ordering
  rw [hset]
  let V : OLAInstance × List Bool → Bool :=
    Graph.verifyOrdering (fun x => x.graph.vertices)
      (fun x p => decide (olaOrderCost x.graph p ≤ x.bound))
  have hV_len : ∀ x : OLAInstance, x.graph.vertices.length ≤ (encOLA x).length := by
    intro x
    have h1 := x.graph.length_vertices_le_encGraph
    enc_len [encOLA_apply]
  have hcheck : ComputableInPolyTime
      (fun q : OLAInstance × List ℕ => decide (olaOrderCost q.1.graph q.2 ≤ q.1.bound))
      (encPair encOLA (encList encNat)) encBool :=
    binary_le' computableInPolyTime_olaOrderCost (by fun_prop)
  have hpoly : ComputableInPolyTime V (encPair encOLA encBits) encBool :=
    Graph.computableInPolyTime_verifyOrdering (by fun_prop) hcheck
  have hver : IsVerifier encOLA (Polynomial.X ^ 2) V
      {x : OLAInstance | ∃ p : List ℕ, p.Nodup ∧
        (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧ olaOrderCost x.graph p ≤ x.bound} :=
    Graph.isVerifier_verifyOrdering hV_len fun _ _ => decide_eq_true_iff
  exact mem_NP.mpr ⟨Polynomial.X ^ 2, V, hpoly, hver⟩

/-! ### NP Membership of OBT -/

/-- Read block `a` (of width `n`) from a unary-block certificate `w`. -/
private def readBlock (n : ℕ) (w : List Bool) (a : ℕ) : ℕ :=
  (List.range n).countP fun c => w.getD (n * a + c) false

/-- Undirected adjacency defined by a parent pointer `p` rooted at `0`. -/
private def parentAdjBool (p : ℕ → ℕ) (u v : ℕ) : Bool :=
  (decide (u ≠ 0) && decide (p u = v)) || (decide (v ≠ 0) && decide (p v = u))

/-- Executable check that `x.demand` is a square symmetric matrix. -/
private def isSymmetricMatrixBool (x : OBTInstance) : Bool :=
  x.demand.all (fun row => decide (row.length = x.size)) &&
  (List.range x.size).all fun i =>
    (List.range x.size).all fun j => decide (x.entry i j = x.entry j i)

/-- Executable verifier for `OBT`: from unary-block witness `w` encoding `(p, h, D)` on
`0, ..., n - 1`, checks symmetry of `W`, `n > 0`, the parent-depth tree condition, vertex degrees
`≤ 3`, the local shortest-path distance characterization, and arrangement cost `≤ x.bound`. -/
private def obtVerifier (q : OBTInstance × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let n := x.size
  let p := fun u => readBlock n w u
  let h := fun u => readBlock n w (n + u)
  let D := fun u v => readBlock n w (2 * n + u * n + v)
  isSymmetricMatrixBool x &&
  decide (0 < n) &&
  decide (p 0 = 0) &&
  decide (h 0 = 0) &&
  ((List.range n).all fun u =>
    decide (p u < n) && decide (h u < n) &&
    (decide (u = 0) || decide (h u = h (p u) + 1))) &&
  ((List.range n).all fun u =>
    decide (((List.range n).countP fun v => parentAdjBool p u v) ≤ 3)) &&
  ((List.range n).all fun u => decide (D u u = 0)) &&
  ((List.range n).all fun u =>
    (List.range n).all fun v => decide (D u v = D v u)) &&
  ((List.range n).all fun u =>
    (List.range n).all fun a =>
      (List.range n).all fun b =>
        !parentAdjBool p a b || decide (D a u ≤ D b u + 1)) &&
  ((List.range n).all fun u =>
    (List.range n).all fun v =>
      decide (u = v) ||
      (decide (0 < D u v) &&
        (List.range n).any fun y =>
          parentAdjBool p y v && decide (D u y + 1 = D u v))) &&
  decide (((List.range n).flatMap fun i =>
    (List.range i).map fun j => x.entry i j * D i j).sum ≤ x.bound)

/-- Undirected graph on `Fin n` induced by a parent function `p` with depth witnesses `h`. -/
private def parentGraph {n : ℕ} {p h : ℕ → ℕ}
    (hstep : ∀ u < n, u ≠ 0 → h u = h (p u) + 1) : SimpleGraph (Fin n) where
  Adj u v := (u.val ≠ 0 ∧ p u.val = v.val) ∨ (v.val ≠ 0 ∧ p v.val = u.val)
  symm := ⟨fun _ _ hab => hab.symm⟩
  loopless := ⟨fun u hu => by
    rcases hu with ⟨hne, hp⟩ | ⟨hne, hp⟩ <;>
    · have := hstep u.val u.isLt hne
      rw [hp] at this
      omega⟩

/-- The parent-depth certificate defines a tree on `Fin n`. -/
private theorem isTree_of_parent_depth {n : ℕ} (hn : 0 < n) {p h : ℕ → ℕ}
    (hh0 : h 0 = 0)
    (hp_lt : ∀ u < n, p u < n)
    (hstep : ∀ u < n, u ≠ 0 → h u = h (p u) + 1) :
    (parentGraph hstep).IsTree := by
  let B : SimpleGraph (Fin n) := parentGraph hstep
  have hreach0 : ∀ k (u : Fin n), h u.val = k → B.Reachable u ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero =>
      intro u hu
      by_cases h0 : u.val = 0
      · have heq : u = ⟨0, hn⟩ := Fin.ext h0
        exact heq ▸ Reachable.rfl
      · have := hstep u.val u.isLt h0
        omega
    | succ k ih =>
      intro u hu
      by_cases h0 : u.val = 0
      · rw [h0, hh0] at hu
        omega
      · have hpu_lt : p u.val < n := hp_lt u.val u.isLt
        have hadj : B.Adj u ⟨p u.val, hpu_lt⟩ := Or.inl ⟨h0, rfl⟩
        have hstep_u : h (p u.val) = k := by
          have := hstep u.val u.isLt h0
          omega
        exact hadj.reachable.trans (ih ⟨p u.val, hpu_lt⟩ hstep_u)
  have hconn : B.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (hreach0 _ u rfl).trans (hreach0 _ v rfl).symm⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  classical
  have hcard_e : Nat.card B.edgeSet = B.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [hcard_e, Nat.card_eq_fintype_card, Fintype.card_fin]
  let S : Finset (Fin n) := Finset.univ.filter fun u => u.val ≠ 0
  have hScard : S.card + 1 = n := by
    have hcomp : S = Finset.univ.erase ⟨0, hn⟩ := by
      ext u
      simp [S, Fin.ext_iff]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  suffices hbij : B.edgeFinset.card = S.card by omega
  symm
  refine Finset.card_bij (fun u _ => s(u, ⟨p u.val, hp_lt u.val u.isLt⟩)) ?_ ?_ ?_
  · intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact B.mem_edgeFinset.mpr (Or.inl ⟨hu, rfl⟩)
  · intro u hu v hv heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · have h1' : u.val = p v.val := congrArg Fin.val h1
      have h2' : p u.val = v.val := congrArg Fin.val h2
      have hu' := hstep u.val u.isLt hu
      have hv' := hstep v.val v.isLt hv
      rw [h2'] at hu'
      rw [← h1'] at hv'
      omega
  · intro e he
    rw [B.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases he with ⟨ha, hpa⟩ | ⟨hb, hpb⟩
      · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
        congr 1
        exact Fin.ext hpa
      · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
        rw [Sym2.eq_swap]
        congr 1
        exact Fin.ext hpb

/-- The local distance axioms uniquely determine `B.dist` on any connected graph `B`. -/
private theorem dist_eq_of_local_axioms {n : ℕ} (B : SimpleGraph (Fin n)) (hconn : B.Connected)
    (D : Fin n → Fin n → ℕ)
    (hdiag : ∀ u, D u u = 0)
    (htri : ∀ u a b, B.Adj a b → D a u ≤ D b u + 1)
    (hpred : ∀ u v, u ≠ v → 0 < D u v ∧ ∃ y, B.Adj y v ∧ D u y + 1 = D u v) :
    ∀ u v, D u v = B.dist u v := by
  have hwalk : ∀ {a c : Fin n} (q : B.Walk a c), D a c ≤ q.length := by
    intro a c q
    induction q with
    | nil => simp [hdiag]
    | @cons a b c hab q' ih =>
      have h1 := htri c a b hab
      rw [Walk.length_cons]
      omega
  have hle_dist : ∀ u v, D u v ≤ B.dist u v := by
    intro u v
    obtain ⟨q, hq⟩ := (hconn u v).exists_walk_length_eq_dist
    rw [← hq]
    exact hwalk q
  have hdist_le : ∀ k u v, D u v = k → B.dist u v ≤ k := by
    intro k
    induction k with
    | zero =>
      intro u v huv
      by_cases heq : u = v
      · subst heq; simp [SimpleGraph.dist_self]
      · have := (hpred u v heq).1
        omega
    | succ k ih =>
      intro u v huv
      by_cases heq : u = v
      · subst heq; simp [SimpleGraph.dist_self]
      · obtain ⟨_, y, hyv, hstep⟩ := hpred u v heq
        have hdy : B.dist u y ≤ k := ih u y (by omega)
        obtain ⟨q, hq⟩ := (hconn u y).exists_walk_length_eq_dist
        have hle := B.dist_le (q.concat hyv)
        rw [Walk.length_concat, hq] at hle
        omega
  intro u v
  exact le_antisymm (hle_dist u v) (hdist_le (D u v) u v rfl)

/-- Every connected graph on `Fin n` has all pairwise distances strictly less than `n`. -/
private theorem dist_lt_card {n : ℕ} (B : SimpleGraph (Fin n)) (hconn : B.Connected)
    (u v : Fin n) : B.dist u v < n := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  have hle : B.dist u v ≤ p.length := B.dist_le p
  have hsupp : p.support.length ≤ n := by
    have := List.Nodup.length_le_card hp.support_nodup
    simpa using this
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  omega

/-- Every tree on `Fin n` (`0 < n`) arises from a parent-depth certificate rooted at `0`. -/
private theorem exists_parent_depth_of_isTree {n : ℕ} (hn : 0 < n) {B : SimpleGraph (Fin n)}
    (hT : B.IsTree) :
    ∃ p h : ℕ → ℕ,
      p 0 = 0 ∧ h 0 = 0 ∧
      (∀ u < n, p u < n) ∧ (∀ u < n, h u < n) ∧
      (∀ u < n, u ≠ 0 → h u = h (p u) + 1) ∧
      ∀ u v : Fin n, B.Adj u v ↔
        (u.val ≠ 0 ∧ p u.val = v.val) ∨ (v.val ≠ 0 ∧ p v.val = u.val) := by
  classical
  let r : Fin n := ⟨0, hn⟩
  let h : ℕ → ℕ := fun u => if hu : u < n then B.dist r ⟨u, hu⟩ else 0
  have hh_lt : ∀ u < n, h u < n := by
    intro u hu
    simp only [h, dite_eq_left hu]
    exact dist_lt_card B hT.connected r ⟨u, hu⟩
  have hparent_ex : ∀ u : Fin n, u.val ≠ 0 →
      ∃ w : Fin n, B.Adj w u ∧ B.dist r u = B.dist r w + 1 := by
    intro u hu
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath r u
    cases q with
    | nil => exact absurd rfl hu
    | @cons _ b _ hrb q0 =>
      obtain ⟨w, q', hwu, hq_eq⟩ := Walk.exists_cons_eq_concat hrb q0
      have hq'_path : q'.IsPath := by
        rw [hq_eq, Walk.isPath_concat] at hq
        exact hq.1
      refine ⟨w, hwu, ?_⟩
      rw [dist_eq_length_of_isPath hT hq, hq_eq, Walk.length_concat,
        dist_eq_length_of_isPath hT hq'_path]
  choose pfn hpfn_adj hpfn_dist using hparent_ex
  let p : ℕ → ℕ := fun u =>
    if hu : u < n then if h0 : u ≠ 0 then (pfn ⟨u, hu⟩ h0).val else 0 else 0
  have hp0 : p 0 = 0 := by simp [p]
  have hh0 : h 0 = 0 := by simp [h, hn, r, SimpleGraph.dist_self]
  have hp_lt : ∀ u < n, p u < n := by
    intro u hu
    by_cases h0 : u ≠ 0
    · simp only [p, dite_eq_left hu, dite_eq_left h0]; exact (pfn ⟨u, hu⟩ h0).isLt
    · simp only [p, dite_eq_left hu, dite_eq_right h0]; exact hn
  have hstep : ∀ u < n, u ≠ 0 → h u = h (p u) + 1 := by
    intro u hu h0
    simp only [p, dite_eq_left hu, dite_eq_left h0]
    have hpu_lt := (pfn ⟨u, hu⟩ h0).isLt
    simp only [h, dite_eq_left hu, dite_eq_left hpu_lt]
    exact hpfn_dist ⟨u, hu⟩ h0
  let B' : SimpleGraph (Fin n) := parentGraph hstep
  have hB'_tree : B'.IsTree := isTree_of_parent_depth hn hh0 hp_lt hstep
  have hle : B' ≤ B := by
    intro u v huv
    rcases huv with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
    · have hpu' : pfn u hu = v := by
        ext
        simpa [p, u.isLt, hu] using hpu
      exact (hpu' ▸ hpfn_adj u hu).symm
    · have hpv' : pfn v hv = u := by
        ext
        simpa [p, v.isLt, hv] using hpv
      exact hpv' ▸ hpfn_adj v hv
  have hcard_eq : B'.edgeFinset.card = B.edgeFinset.card := by
    have h1 := hB'_tree.card_edgeFinset
    have h2 := hT.card_edgeFinset
    omega
  have hedges_eq : B'.edgeFinset = B.edgeFinset :=
    Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (le_of_eq hcard_eq.symm)
  have hBeq : B' = B := by
    ext u v
    have := Finset.ext_iff.mp hedges_eq s(u, v)
    simpa [SimpleGraph.mem_edgeFinset] using this
  refine ⟨p, h, hp0, hh0, hp_lt, hh_lt, hstep, fun u v => ?_⟩
  rw [← hBeq]
  exact Iff.rfl

/-- `readBlock` is computable in polynomial time. -/
private theorem computableInPolyTime_readBlock {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {w : γ → List Bool} {a : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => readBlock (n x) (w x) (a x)) enc encUnary := by
  unfold readBlock
  fun_prop

/-- `parentAdjBool` applied to computed unary-block parent arrays is computable in polynomial
time. -/
private theorem computableInPolyTime_parentAdjBool {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {w : γ → List Bool} {u v : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => parentAdjBool (fun k => readBlock (n x) (w x) k) (u x) (v x))
      enc encBool := by
  have hpu : ComputableInPolyTime (fun x => readBlock (n x) (w x) (u x)) enc encUnary :=
    computableInPolyTime_readBlock hn hw hu
  have hpv : ComputableInPolyTime (fun x => readBlock (n x) (w x) (v x)) enc encUnary :=
    computableInPolyTime_readBlock hn hw hv
  unfold parentAdjBool
  fun_prop

/-- `x.entry i j` for unary indices `i, j` is computable in polynomial time (producing `encNat`). -/
private theorem computableInPolyTime_entry {γ : Type} {enc : γ ↪ List Bool}
    {x : γ → OBTInstance} {i j : γ → ℕ}
    (hx : ComputableInPolyTime x enc encOBT)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => (x c).entry (i c) (j c)) enc encNat := by
  simp_rw [OBTInstance.entry_eq]
  have hd : ComputableInPolyTime (fun c => (x c).demand) enc (encList (encList encNat)) := by
    fun_prop
  have hrow : ComputableInPolyTime (fun c => (x c).demand.getD (i c) []) enc (encList encNat) :=
    (listGetD []).comp (hd.prod hi)
  exact (listGetD 0).comp (hrow.prod hj)

/-- `obtVerifier` is computable in polynomial time: index formula `2 * n + a * n + b`. -/
private theorem computableInPolyTime_matIdx {γ : Type} {enc : γ ↪ List Bool}
    {n a b : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => 2 * n x + a x * n x + b x) enc encUnary :=
  unary_add.comp
    ((unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod
      (unary_mul.comp (ha.prod hn)))).prod hb)

private theorem computableInPolyTime_obtCheckTree :
    ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        isSymmetricMatrixBool q.1 &&
        decide (0 < q.1.size) &&
        decide (readBlock q.1.size q.2 0 = 0) &&
        decide (readBlock q.1.size q.2 (q.1.size + 0) = 0) &&
        ((List.range q.1.size).all fun u =>
          decide (readBlock q.1.size q.2 u < q.1.size) &&
          decide (readBlock q.1.size q.2 (q.1.size + u) < q.1.size) &&
          (decide (u = 0) ||
            decide (readBlock q.1.size q.2 (q.1.size + u) =
              readBlock q.1.size q.2 (q.1.size + readBlock q.1.size q.2 u) + 1))) &&
        ((List.range q.1.size).all fun u =>
          decide (((List.range q.1.size).countP fun v =>
            parentAdjBool (fun k => readBlock q.1.size q.2 k) u v) ≤ 3)))
      (encPair encOBT encBits) encBool := by
  let enc0 := encPair encOBT encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  have hx : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.1) enc0 encOBT := fst _ _
  have hw : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.2) enc0 encBits := snd _ _
  have hn : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.1.size) enc0 encUnary := by
    simp_rw [OBTInstance.size_eq]; fun_prop
  have hn1 := hn.comp (fst enc0 encUnary)
  have hw1 := hw.comp (fst enc0 encUnary)
  have hn2 := hn1.comp (fst enc1 encUnary)
  have hw2 := hw1.comp (fst enc1 encUnary)
  have hsymm : ComputableInPolyTime (fun q : OBTInstance × List Bool => isSymmetricMatrixBool q.1)
      enc0 encBool := by
    unfold isSymmetricMatrixBool
    refine bool_and' ?_ ?_
    · refine allWithInput (by fun_prop :
        ComputableInPolyTime (fun q : OBTInstance × List Bool => q.1.demand)
          enc0 (encList (encList encNat))) ?_
      have hrl : ComputableInPolyTime (fun r : (OBTInstance × List Bool) × List ℕ => r.2.length)
          (encPair enc0 (encList encNat)) encUnary := (length_list encNat).comp (snd _ _)
      exact decide_eq' hrl (hn.comp (fst _ _))
    · refine allWithInput (range.comp hn) ?_
      refine allWithInput (range.comp hn1) ?_
      have he1 := computableInPolyTime_entry (enc := enc2)
        (x := fun s => s.1.1.1) (i := fun s => s.1.2) (j := fun s => s.2)
        (hx.comp ((fst enc0 encUnary).comp (fst enc1 encUnary)))
        ((snd enc0 encUnary).comp (fst enc1 encUnary)) (snd enc1 encUnary)
      have he2 := computableInPolyTime_entry (enc := enc2)
        (x := fun s => s.1.1.1) (i := fun s => s.2) (j := fun s => s.1.2)
        (hx.comp ((fst enc0 encUnary).comp (fst enc1 encUnary)))
        (snd enc1 encUnary) ((snd enc0 encUnary).comp (fst enc1 encUnary))
      exact decide_eq' he1 he2
  have hpos : ComputableInPolyTime (fun q : OBTInstance × List Bool => decide (0 < q.1.size))
      enc0 encBool := unary_lt.comp ((const 0).prod hn)
  have hp0 : ComputableInPolyTime
      (fun q : OBTInstance × List Bool => decide (readBlock q.1.size q.2 0 = 0)) enc0 encBool :=
    decide_eq' (computableInPolyTime_readBlock hn hw (const 0)) (const 0)
  have hh0 : ComputableInPolyTime
      (fun q : OBTInstance × List Bool => decide (readBlock q.1.size q.2 (q.1.size + 0) = 0))
      enc0 encBool :=
    decide_eq' (computableInPolyTime_readBlock hn hw (unary_add.comp (hn.prod (const 0)))) (const 0)
  have htree : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        (List.range q.1.size).all fun u =>
          decide (readBlock q.1.size q.2 u < q.1.size) &&
          decide (readBlock q.1.size q.2 (q.1.size + u) < q.1.size) &&
          (decide (u = 0) ||
            decide (readBlock q.1.size q.2 (q.1.size + u) =
              readBlock q.1.size q.2 (q.1.size + readBlock q.1.size q.2 u) + 1)))
      enc0 encBool := by
    refine allWithInput (range.comp hn) ?_
    have hpu := computableInPolyTime_readBlock hn1 hw1 (snd enc0 encUnary)
    have hhu := computableInPolyTime_readBlock hn1 hw1
      (unary_add.comp (hn1.prod (snd enc0 encUnary)))
    have hhpu := computableInPolyTime_readBlock hn1 hw1 (unary_add.comp (hn1.prod hpu))
    exact bool_and'
      (bool_and' (unary_lt.comp (hpu.prod hn1)) (unary_lt.comp (hhu.prod hn1)))
      (bool_or' (decide_eq' (snd enc0 encUnary) (const 0))
        (decide_eq' hhu (unary_add.comp (hhpu.prod (const 1)))))
  have hdeg : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        (List.range q.1.size).all fun u =>
          decide (((List.range q.1.size).countP fun v =>
            parentAdjBool (fun k => readBlock q.1.size q.2 k) u v) ≤ 3))
      enc0 encBool := by
    refine allWithInput (range.comp hn) ?_
    have hcnt : ComputableInPolyTime
        (fun r : (OBTInstance × List Bool) × ℕ =>
          (List.range r.1.1.size).countP fun v =>
            parentAdjBool (fun k => readBlock r.1.1.size r.1.2 k) r.2 v)
        enc1 encUnary := by
      refine countPWithInput (range.comp hn1) ?_
      exact computableInPolyTime_parentAdjBool hn2 hw2
        ((snd enc0 encUnary).comp (fst enc1 encUnary)) (snd enc1 encUnary)
    exact unary_le.comp (hcnt.prod (const 3))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hsymm hpos) hp0) hh0) htree) hdeg

private theorem computableInPolyTime_obtCheckDist :
    ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        ((List.range q.1.size).all fun u =>
          decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + u) = 0)) &&
        ((List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun v =>
            decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v) =
              readBlock q.1.size q.2 (2 * q.1.size + v * q.1.size + u))) &&
        ((List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun a =>
            (List.range q.1.size).all fun b =>
              !parentAdjBool (fun k => readBlock q.1.size q.2 k) a b ||
                decide (readBlock q.1.size q.2 (2 * q.1.size + a * q.1.size + u) ≤
                  readBlock q.1.size q.2 (2 * q.1.size + b * q.1.size + u) + 1)) &&
        ((List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun v =>
            decide (u = v) ||
            (decide (0 < readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v)) &&
              (List.range q.1.size).any fun y =>
                parentAdjBool (fun k => readBlock q.1.size q.2 k) y v &&
                  decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + y) + 1 =
                    readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v)))))
      (encPair encOBT encBits) encBool := by
  let enc0 := encPair encOBT encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  let enc3 := encPair enc2 encUnary
  have hw : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.2) enc0 encBits := snd _ _
  have hn : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.1.size) enc0 encUnary := by
    simp_rw [OBTInstance.size_eq]; fun_prop
  have hn1 := hn.comp (fst enc0 encUnary)
  have hw1 := hw.comp (fst enc0 encUnary)
  have hn2 := hn1.comp (fst enc1 encUnary)
  have hw2 := hw1.comp (fst enc1 encUnary)
  have hn3 := hn2.comp (fst enc2 encUnary)
  have hw3 := hw2.comp (fst enc2 encUnary)
  have hu2 : ComputableInPolyTime (fun s : ((OBTInstance × List Bool) × ℕ) × ℕ => s.1.2)
      enc2 encUnary := (snd enc0 encUnary).comp (fst enc1 encUnary)
  have hv2 : ComputableInPolyTime (fun s : ((OBTInstance × List Bool) × ℕ) × ℕ => s.2)
      enc2 encUnary := snd enc1 encUnary
  have hu3 : ComputableInPolyTime
      (fun t : (((OBTInstance × List Bool) × ℕ) × ℕ) × ℕ => t.1.1.2) enc3 encUnary :=
    hu2.comp (fst enc2 encUnary)
  have ha3 : ComputableInPolyTime
      (fun t : (((OBTInstance × List Bool) × ℕ) × ℕ) × ℕ => t.1.2) enc3 encUnary :=
    (snd enc1 encUnary).comp (fst enc2 encUnary)
  have hb3 : ComputableInPolyTime
      (fun t : (((OBTInstance × List Bool) × ℕ) × ℕ) × ℕ => t.2) enc3 encUnary :=
    snd enc2 encUnary
  have hdiag : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        (List.range q.1.size).all fun u =>
          decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + u) = 0))
      enc0 encBool := by
    refine allWithInput (range.comp hn) ?_
    have hd := computableInPolyTime_readBlock hn1 hw1
      (computableInPolyTime_matIdx hn1 (snd enc0 encUnary) (snd enc0 encUnary))
    exact decide_eq' hd (const 0)
  have hdsymm : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        (List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun v =>
            decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v) =
              readBlock q.1.size q.2 (2 * q.1.size + v * q.1.size + u)))
      enc0 encBool := by
    refine allWithInput (range.comp hn) ?_
    refine allWithInput (range.comp hn1) ?_
    have hd1 := computableInPolyTime_readBlock hn2 hw2 (computableInPolyTime_matIdx hn2 hu2 hv2)
    have hd2 := computableInPolyTime_readBlock hn2 hw2 (computableInPolyTime_matIdx hn2 hv2 hu2)
    exact decide_eq' hd1 hd2
  have htri : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        (List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun a =>
            (List.range q.1.size).all fun b =>
              !parentAdjBool (fun k => readBlock q.1.size q.2 k) a b ||
                decide (readBlock q.1.size q.2 (2 * q.1.size + a * q.1.size + u) ≤
                  readBlock q.1.size q.2 (2 * q.1.size + b * q.1.size + u) + 1))
      enc0 encBool := by
    refine allWithInput (range.comp hn) ?_
    refine allWithInput (range.comp hn1) ?_
    refine allWithInput (range.comp hn2) ?_
    have hadj := computableInPolyTime_parentAdjBool hn3 hw3 ha3 hb3
    have hd1 := computableInPolyTime_readBlock hn3 hw3 (computableInPolyTime_matIdx hn3 ha3 hu3)
    have hd2 := computableInPolyTime_readBlock hn3 hw3 (computableInPolyTime_matIdx hn3 hb3 hu3)
    exact bool_or' (bool_not.comp hadj)
      (unary_le.comp (hd1.prod (unary_add.comp (hd2.prod (const 1)))))
  have hpred : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        (List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun v =>
            decide (u = v) ||
            (decide (0 < readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v)) &&
              (List.range q.1.size).any fun y =>
                parentAdjBool (fun k => readBlock q.1.size q.2 k) y v &&
                  decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + y) + 1 =
                    readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v))))
      enc0 encBool := by
    refine allWithInput (range.comp hn) ?_
    refine allWithInput (range.comp hn1) ?_
    have hduv := computableInPolyTime_readBlock hn2 hw2 (computableInPolyTime_matIdx hn2 hu2 hv2)
    have hany : ComputableInPolyTime
        (fun s : ((OBTInstance × List Bool) × ℕ) × ℕ =>
          (List.range s.1.1.1.size).any fun y =>
            parentAdjBool (fun k => readBlock s.1.1.1.size s.1.1.2 k) y s.2 &&
              decide
                (readBlock s.1.1.1.size s.1.1.2 (2 * s.1.1.1.size + s.1.2 * s.1.1.1.size + y) + 1 =
                  readBlock s.1.1.1.size s.1.1.2 (2 * s.1.1.1.size + s.1.2 * s.1.1.1.size + s.2)))
        enc2 encBool := by
      refine anyWithInput (range.comp hn2) ?_
      have hadj := computableInPolyTime_parentAdjBool hn3 hw3 hb3 ha3
      have hd1 := computableInPolyTime_readBlock hn3 hw3 (computableInPolyTime_matIdx hn3 hu3 hb3)
      have hd2 := computableInPolyTime_readBlock hn3 hw3 (computableInPolyTime_matIdx hn3 hu3 ha3)
      exact bool_and' hadj (decide_eq' (unary_add.comp (hd1.prod (const 1))) hd2)
    exact bool_or' (decide_eq' hu2 hv2) (bool_and' (unary_lt.comp ((const 0).prod hduv)) hany)
  exact bool_and' (bool_and' (bool_and' hdiag hdsymm) htri) hpred

/-- `obtVerifier` is computable in polynomial time. -/
private theorem computableInPolyTime_obtVerifier :
    ComputableInPolyTime obtVerifier (encPair encOBT encBits) encBool := by
  let enc0 := encPair encOBT encBits
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  have hx : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.1) enc0 encOBT := fst _ _
  have hw : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.2) enc0 encBits := snd _ _
  have hn : ComputableInPolyTime (fun q : OBTInstance × List Bool => q.1.size) enc0 encUnary := by
    simp_rw [OBTInstance.size_eq]; fun_prop
  have hn2 := (hn.comp (fst enc0 encUnary)).comp (fst enc1 encUnary)
  have hw2 := (hw.comp (fst enc0 encUnary)).comp (fst enc1 encUnary)
  have hi2 : ComputableInPolyTime (fun s : ((OBTInstance × List Bool) × ℕ) × ℕ => s.1.2)
      enc2 encUnary := (snd enc0 encUnary).comp (fst enc1 encUnary)
  have hj2 : ComputableInPolyTime (fun s : ((OBTInstance × List Bool) × ℕ) × ℕ => s.2)
      enc2 encUnary := snd enc1 encUnary
  have hcost : ComputableInPolyTime
      (fun q : OBTInstance × List Bool =>
        decide (((List.range q.1.size).flatMap fun i =>
          (List.range i).map fun j =>
            q.1.entry i j * readBlock q.1.size q.2 (2 * q.1.size + i * q.1.size + j)).sum ≤
          q.1.bound))
      enc0 encBool := by
    have hsum : ComputableInPolyTime
        (fun q : OBTInstance × List Bool =>
          ((List.range q.1.size).flatMap fun i =>
            (List.range i).map fun j =>
              q.1.entry i j * readBlock q.1.size q.2 (2 * q.1.size + i * q.1.size + j)).sum)
        enc0 encNat := by
      refine binary_sum.comp (flatMapWithInput (range.comp hn) ?_)
      refine mapWithInput (range.comp (snd enc0 encUnary)) ?_
      have he := computableInPolyTime_entry (enc := enc2)
        (x := fun s => s.1.1.1) (i := fun s => s.1.2) (j := fun s => s.2)
        (hx.comp ((fst enc0 encUnary).comp (fst enc1 encUnary))) hi2 hj2
      have hd := unary_to_binary.comp
        (computableInPolyTime_readBlock hn2 hw2 (computableInPolyTime_matIdx hn2 hi2 hj2))
      exact binary_mul.comp (he.prod hd)
    exact binary_le' hsum (encOBT_bound_polyTime hx)
  have heq : obtVerifier = fun q : OBTInstance × List Bool =>
      (isSymmetricMatrixBool q.1 &&
        decide (0 < q.1.size) &&
        decide (readBlock q.1.size q.2 0 = 0) &&
        decide (readBlock q.1.size q.2 (q.1.size + 0) = 0) &&
        ((List.range q.1.size).all fun u =>
          decide (readBlock q.1.size q.2 u < q.1.size) &&
          decide (readBlock q.1.size q.2 (q.1.size + u) < q.1.size) &&
          (decide (u = 0) ||
            decide (readBlock q.1.size q.2 (q.1.size + u) =
              readBlock q.1.size q.2 (q.1.size + readBlock q.1.size q.2 u) + 1))) &&
        ((List.range q.1.size).all fun u =>
          decide (((List.range q.1.size).countP fun v =>
            parentAdjBool (fun k => readBlock q.1.size q.2 k) u v) ≤ 3))) &&
      (((List.range q.1.size).all fun u =>
          decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + u) = 0)) &&
        ((List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun v =>
            decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v) =
              readBlock q.1.size q.2 (2 * q.1.size + v * q.1.size + u))) &&
        ((List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun a =>
            (List.range q.1.size).all fun b =>
              !parentAdjBool (fun k => readBlock q.1.size q.2 k) a b ||
                decide (readBlock q.1.size q.2 (2 * q.1.size + a * q.1.size + u) ≤
                  readBlock q.1.size q.2 (2 * q.1.size + b * q.1.size + u) + 1)) &&
        ((List.range q.1.size).all fun u =>
          (List.range q.1.size).all fun v =>
            decide (u = v) ||
            (decide (0 < readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v)) &&
              (List.range q.1.size).any fun y =>
                parentAdjBool (fun k => readBlock q.1.size q.2 k) y v &&
                  decide (readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + y) + 1 =
                    readBlock q.1.size q.2 (2 * q.1.size + u * q.1.size + v))))) &&
      decide (((List.range q.1.size).flatMap fun i =>
        (List.range i).map fun j =>
          q.1.entry i j * readBlock q.1.size q.2 (2 * q.1.size + i * q.1.size + j)).sum ≤
        q.1.bound) := by
    funext q
    simp only [obtVerifier, Bool.and_assoc]
  rw [heq]
  exact bool_and' (bool_and' computableInPolyTime_obtCheckTree computableInPolyTime_obtCheckDist)
    hcost

/-- **OBT belongs to NP**: `obtVerifier` verifies `OBT` with polynomial-length unary-block
certificates encoding the tree's parent pointers, depths, and all-pairs distance matrix. -/
theorem OBT_mem_NP : OBT ∈ NP encOBT := by
  let poly : Polynomial ℕ := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2
  refine mem_NP.mpr ⟨poly, obtVerifier, computableInPolyTime_obtVerifier, fun x => ?_⟩
  have hsymm_iff : isSymmetricMatrixBool x = true ↔ x.IsSymmetricMatrix := by
    rw [OBTInstance.isSymmetricMatrix_iff]
    simp only [isSymmetricMatrixBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq]
    refine and_congr_right fun _ =>
      ⟨fun h i j => by rw [OBTInstance.weightMatrix_apply, OBTInstance.weightMatrix_apply]
                       exact h i.val i.isLt j.val j.isLt,
       fun h i hi j hj => by
         have := h ⟨i, hi⟩ ⟨j, hj⟩
         rwa [OBTInstance.weightMatrix_apply, OBTInstance.weightMatrix_apply] at this⟩
  constructor
  · rintro ⟨hsymm, B, hB, hcost⟩
    have hn : 0 < x.size := by
      simpa using Fintype.card_pos_iff.mpr hB.1.connected.nonempty
    obtain ⟨p, h, hp0, hh0, hp_lt, hh_lt, hstep, hBadj⟩ :=
      exists_parent_depth_of_isTree hn hB.1
    let m := (encOBT x).length
    have hnm : x.size ≤ m := by
      have h1 : x.demand.length ≤ (encList (encList encNat) x.demand).length :=
        length_le_length_encList (encList encNat) x.demand
      have h2 : (encList (encList encNat) x.demand).length ≤ (encOBT x).length := by
        enc_len [encOBT_apply]
      exact h1.trans h2
    let N := poly.eval m
    have hN_eq : N = m ^ 3 + 2 * m ^ 2 := by
      simp [N, poly]
    let f : ℕ → ℕ := fun a =>
      if a < x.size then p a
      else if a < 2 * x.size then h (a - x.size)
      else if a < 2 * x.size + x.size * x.size then
        let idx := a - 2 * x.size
        let u := idx / x.size
        let v := idx % x.size
        if hu : u < x.size then if hv : v < x.size then B.dist ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
      else 0
    let w : List Bool := unaryBlocks x.size N f
    have hN_ge : x.size * (2 * x.size + x.size * x.size) ≤ N := by
      rw [hN_eq]
      have hsq : x.size * x.size ≤ m * m := Nat.mul_le_mul hnm hnm
      have hcu : x.size * (x.size * x.size) ≤ m * (m * m) := Nat.mul_le_mul hnm hsq
      have hpow2 : m ^ 2 = m * m := by ring
      have hpow3 : m ^ 3 = m * (m * m) := by ring
      rw [hpow2, hpow3]
      nlinarith
    have hread : ∀ a < 2 * x.size + x.size * x.size, f a ≤ x.size → readBlock x.size w a = f a := by
      intro a ha hfa
      exact countP_unaryBlocks hfa (le_trans (Nat.mul_le_mul_left x.size (by omega)) hN_ge)
    have hread_p : ∀ u < x.size, readBlock x.size w u = p u := by
      intro u hu
      have hfu : f u = p u := by simp [f, hu]
      rw [hread u (by omega) (hfu ▸ (hp_lt u hu).le), hfu]
    have hread_h : ∀ u < x.size, readBlock x.size w (x.size + u) = h u := by
      intro u hu
      have hfu : f (x.size + u) = h u := by
        simp only [f]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1; omega
      rw [hread (x.size + u) (by omega) (hfu ▸ (hh_lt u hu).le), hfu]
    have hread_D : ∀ u (hu : u < x.size) v (hv : v < x.size),
        readBlock x.size w (2 * x.size + u * x.size + v) = B.dist ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u hu v hv
      have hlt : u * x.size + v < x.size * x.size := by
        calc u * x.size + v < u * x.size + x.size := by omega
          _ = (u + 1) * x.size := by ring
          _ ≤ x.size * x.size := Nat.mul_le_mul_right x.size (by omega)
      have hdiv : (u * x.size + v) / x.size = u := by
        rw [Nat.mul_comm u x.size, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
      have hmod : (u * x.size + v) % x.size = v := by
        rw [Nat.mul_comm u x.size, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      have hfu : f (2 * x.size + u * x.size + v) = B.dist ⟨u, hu⟩ ⟨v, hv⟩ := by
        simp only [f]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsub : 2 * x.size + u * x.size + v - 2 * x.size = u * x.size + v := by omega
        simp only [hsub, hdiv, hmod, dite_eq_left hu, dite_eq_left hv]
      have hdl : B.dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ x.size := (dist_lt_card B hB.1.connected _ _).le
      rw [hread (2 * x.size + u * x.size + v) (by omega) (hfu ▸ hdl), hfu]
    refine ⟨w, length_unaryBlocks _ _ _, ?_⟩
    classical
    have hBdeg : ∀ u : Fin x.size, B.degree u ≤ 3 :=
      (isBinaryTree_iff_degree_le_three B).mp hB |>.2
    have hadj_eq : ∀ u (hu : u < x.size) v (hv : v < x.size),
        parentAdjBool (fun k => readBlock x.size w k) u v = true ↔ B.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u hu v hv
      simp only [parentAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        hread_p u hu, hread_p v hv]
      exact (hBadj ⟨u, hu⟩ ⟨v, hv⟩).symm
    simp only [obtVerifier, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hsymm_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsymm, hn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hread_p 0 hn, hp0]
    · rw [hread_h 0 hn, hh0]
    · intro u hu
      rw [hread_p u hu, hread_h u hu]
      refine ⟨⟨hp_lt u hu, hh_lt u hu⟩, ?_⟩
      by_cases h0 : u = 0
      · exact Or.inl h0
      · right
        rw [hread_h (p u) (hp_lt u hu)]
        exact hstep u hu h0
    · intro u hu
      have hcnt : ((List.range x.size).countP fun v =>
          parentAdjBool (fun k => readBlock x.size w k) u v) = B.degree ⟨u, hu⟩ := by
        rw [← B.card_neighborFinset_eq_degree, List.countP_eq_length_filter]
        have hnd : ((List.range x.size).filter fun v =>
            parentAdjBool (fun k => readBlock x.size w k) u v).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun v hv => ⟨v, by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hv
            exact hv.1⟩) ?_ ?_ ?_
        · intro v hv
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hv
          rw [B.mem_neighborFinset]
          exact (hadj_eq u hu v hv.1).mp hv.2
        · intro a _ b _ h; exact congrArg Fin.val h
        · intro v hv
          rw [B.mem_neighborFinset] at hv
          exact ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr v.isLt, (hadj_eq u hu v.val v.isLt).mpr hv⟩), Fin.ext rfl⟩
      rw [hcnt]
      exact hBdeg ⟨u, hu⟩
    · intro u hu
      rw [hread_D u hu u hu, SimpleGraph.dist_self]
    · intro u hu v hv
      rw [hread_D u hu v hv, hread_D v hv u hu, B.dist_comm]
    · intro u hu a ha b hb
      by_cases hab : parentAdjBool (fun k => readBlock x.size w k) a b = true
      · right
        rw [hread_D a ha u hu, hread_D b hb u hu]
        have hadj := (hadj_eq a ha b hb).mp hab
        obtain ⟨q, hq⟩ := (hB.1.connected ⟨b, hb⟩ ⟨u, hu⟩).exists_walk_length_eq_dist
        have := B.dist_le (Walk.cons hadj q)
        rw [Walk.length_cons, hq] at this
        exact this
      · left
        exact Bool.eq_false_iff.mpr hab
    · intro u hu v hv
      by_cases huv : u = v
      · exact Or.inl huv
      · right
        rw [hread_D u hu v hv]
        have hne : (⟨u, hu⟩ : Fin x.size) ≠ ⟨v, hv⟩ := fun h => huv (congrArg Fin.val h)
        obtain ⟨q, hq⟩ := hB.1.connected.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
        cases q with
        | nil => exact absurd rfl hne
        | @cons _ b _ hub q0 =>
          obtain ⟨y, q', hyv, hq_eq⟩ := Walk.exists_cons_eq_concat hub q0
          have hq'_path : q'.IsPath := by
            rw [hq_eq, Walk.isPath_concat] at hq
            exact hq.1
          have hdist_v : B.dist ⟨u, hu⟩ ⟨v, hv⟩ = B.dist ⟨u, hu⟩ y + 1 := by
            rw [dist_eq_length_of_isPath hB.1 hq, hq_eq, Walk.length_concat,
              dist_eq_length_of_isPath hB.1 hq'_path]
          refine ⟨by omega, y.val, y.isLt, (hadj_eq y.val y.isLt v hv).mpr hyv, ?_⟩
          rw [hread_D u hu y.val y.isLt, ← hdist_v]
    · rw [sum_range_flatMap_range]
      have heq : (∑ i : Fin x.size, ∑ j ∈ Finset.univ.filter (· < i),
          x.entry i.val j.val * readBlock x.size w (2 * x.size + i.val * x.size + j.val)) =
          obtCost x.weightMatrix B := by
        rw [obtCost_eq_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [OBTInstance.weightMatrix_apply, hread_D i.val i.isLt j.val j.isLt]
      rw [heq]
      exact hcost
  · rintro ⟨w, _, hacc⟩
    simp only [obtVerifier, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hsymm_iff] at hacc
    rcases hacc with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsymm, hn⟩, _⟩, hh0⟩, htree⟩, hdeg⟩, hdiag⟩, _⟩, htri⟩, hpred⟩, hcost⟩
    let p : ℕ → ℕ := fun u => readBlock x.size w u
    let h : ℕ → ℕ := fun u => readBlock x.size w (x.size + u)
    let D : ℕ → ℕ → ℕ := fun u v => readBlock x.size w (2 * x.size + u * x.size + v)
    have hh0' : h 0 = 0 := hh0
    have hp_lt : ∀ u < x.size, p u < x.size := fun u hu => (htree u hu).1.1
    have hstep : ∀ u < x.size, u ≠ 0 → h u = h (p u) + 1 := fun u hu h0 =>
      (htree u hu).2.resolve_left h0
    let B : SimpleGraph (Fin x.size) := parentGraph hstep
    have hB_tree : B.IsTree := isTree_of_parent_depth (p := p) (h := h) hn hh0' hp_lt hstep
    have hadj_iff : ∀ u v : Fin x.size, parentAdjBool p u.val v.val = true ↔ B.Adj u v := by
      intro u v
      simp [parentAdjBool, B, parentGraph]
    classical
    have hB_bin : IsBinaryTree B := by
      rw [isBinaryTree_iff_degree_le_three]
      refine ⟨hB_tree, fun u => ?_⟩
      have hcnt : B.degree u = ((List.range x.size).countP fun v => parentAdjBool p u.val v) := by
        rw [← B.card_neighborFinset_eq_degree, List.countP_eq_length_filter]
        have hnd : ((List.range x.size).filter fun v => parentAdjBool p u.val v).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        symm
        refine Finset.card_bij (fun v hv => ⟨v, by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hv
            exact hv.1⟩) ?_ ?_ ?_
        · intro v hv
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hv
          rw [B.mem_neighborFinset]
          exact (hadj_iff u ⟨v, hv.1⟩).mp hv.2
        · intro a _ b _ heq; exact congrArg Fin.val heq
        · intro v hv
          rw [B.mem_neighborFinset] at hv
          exact ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr v.isLt, (hadj_iff u v).mpr hv⟩), Fin.ext rfl⟩
      rw [hcnt]
      exact hdeg u.val u.isLt
    have hD_eq : ∀ u v : Fin x.size, D u.val v.val = B.dist u v :=
      dist_eq_of_local_axioms B hB_tree.connected (fun u v => D u.val v.val)
        (fun u => hdiag u.val u.isLt)
        (fun u a b hab => by
          rcases htri u.val u.isLt a.val a.isLt b.val b.isLt with hfalse | hle
          · have hf : parentAdjBool p a.val b.val = false := hfalse
            exact absurd ((hadj_iff a b).mpr hab) (by rw [hf]; simp)
          · exact hle)
        (fun u v huv => by
          have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          obtain ⟨hpos, y, hy_lt, hyadj, hystep⟩ :=
            (hpred u.val u.isLt v.val v.isLt).resolve_left hne
          exact ⟨hpos, ⟨y, hy_lt⟩, (hadj_iff ⟨y, hy_lt⟩ v).mp hyadj, hystep⟩)
    refine ⟨hsymm, B, hB_bin, ?_⟩
    rw [sum_range_flatMap_range] at hcost
    have heq : obtCost x.weightMatrix B =
        ∑ i : Fin x.size, ∑ j ∈ Finset.univ.filter (· < i),
          x.entry i.val j.val * D i.val j.val := by
      rw [obtCost_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [OBTInstance.weightMatrix_apply, hD_eq i j]
    rw [heq]
    exact hcost

end Papers.arxiv_2403_03724
