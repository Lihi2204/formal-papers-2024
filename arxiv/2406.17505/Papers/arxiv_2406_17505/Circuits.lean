module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Non-Backtracking Walks, Circuits, Girth, and Prime Circuit Factorization

This module formalizes Definitions 2.1–2.2 and Lemmas 2.1–2.2 of Gong, Li, and Liu (*Discrete
trace formulas and holomorphic functional calculus for the adjacency matrix of regular graphs*,
`arXiv:2406.17505v3`) on the canonical `TauCeti.SerreGraph` carrier under standard Lean axioms:

- Closed non-backtracking walks (`ClosedNbw`), circuits (`Circuit`), and graph girth (`girth`),
  together with walk and circuit counts `closedNbwVertexCount` ($f_r(v; G)$), `closedNbwCount`
  ($f_r(G)$), and `circuitCount` ($c_r(G)$).
- The tail-peeling identity (`Lemma \ref{NBWandcircle}`, `closedNbwCount_eq_circuitCount_add`),
  girth characterization (`girth_eq_sInf_circuitCount_pos`), and upper bounds
  `circuitCount_le_closedNbwCount` and `closedNbwCount_le`.
- Prime circuits (`IsPrimeCircuit`), cyclic rotation equivalence (`CircuitEquiv`), equivalence
  classes (`PrimeCircuitClass`), unique prime power factorization (`existsUnique_primeCircuit_pow`),
  orbit length `classLength` ($\ell_\gamma$), and the divisor sum formula
  (`Lemma \ref{primecir}`, `circuitCount_eq_sum_primeCircuitClass`).
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph
open scoped BigOperators

section CircuitsAndGirth

/-- A closed non-backtracking walk of length `r` based at `v`. -/
abbrev ClosedNbw (Γ : SerreGraph) (r : ℕ) (v : Γ.V) : Type _ :=
  Nbw Γ r v v

/-- A circuit of length `r` in `Γ`: a non-trivial (`1 ≤ r`) closed non-backtracking walk
whose first dart is not the reverse of its last dart. -/
structure Circuit (Γ : SerreGraph) (r : ℕ) where
  /-- Base vertex of the circuit. -/
  base : Γ.V
  /-- Underlying closed non-backtracking walk of length `r`. -/
  walk : ClosedNbw Γ r base
  /-- Non-triviality: circuits have positive length. -/
  length_pos : 1 ≤ r
  /-- Cyclically reduced: the first dart does not reverse the last dart. -/
  cyclicallyReduced : ∀ e ∈ (Path.darts Γ walk.path).head?,
    ∀ f ∈ (Path.darts Γ walk.path).getLast?, e ≠ Γ.rev f

/-- The dart sequence of a circuit. -/
@[expose] def circuitDarts {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) : List Γ.E :=
  γ.walk.darts

/-- The dart sequence of a circuit of length `r` has length `r`. -/
@[simp] theorem length_circuitDarts {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    (circuitDarts γ).length = r :=
  γ.walk.length_darts

/-- Two circuits of length `r` with equal dart sequences are equal. -/
theorem Circuit.ext_darts {Γ : SerreGraph} {r : ℕ} {γ₁ γ₂ : Circuit Γ r}
    (h : circuitDarts γ₁ = circuitDarts γ₂) : γ₁ = γ₂ := by
  have hne₁ : circuitDarts γ₁ ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_circuitDarts]; exact γ₁.length_pos)
  have hne₂ : circuitDarts γ₂ ≠ [] := by rwa [← h]
  have hbase : γ₁.base = γ₂.base := by
    have h₁ : Γ.src (circuitDarts γ₁ |>.head hne₁) = γ₁.base :=
      Path.src_eq_of_mem_head?_darts Γ γ₁.walk.path (List.head_mem_head? hne₁)
    have h₂ : Γ.src (circuitDarts γ₂ |>.head hne₂) = γ₂.base :=
      Path.src_eq_of_mem_head?_darts Γ γ₂.walk.path (List.head_mem_head? hne₂)
    rw [← h₁, ← h₂]
    congr 1
    simp [h]
  rcases γ₁ with ⟨b₁, w₁, hp₁, hc₁⟩
  rcases γ₂ with ⟨b₂, w₂, hp₂, hc₂⟩
  dsimp at hbase
  subst hbase
  congr 1
  exact Nbw.ext_darts h

private theorem list_eq_singleton_head {α : Type*} {L : List α} (h : L.length = 1) :
    L = [L.head (List.ne_nil_of_length_eq_add_one h)] := by
  cases L with
  | nil => simp at h
  | cons x xs =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    rfl

private def pathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Γ.Path u w₂ := hw ▸ p

private theorem pathCastEnd_isReduced {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.IsReduced Γ (pathCastEnd hw p) ↔ Path.IsReduced Γ p := by
  subst hw; rfl

private theorem pathCastEnd_length {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : (pathCastEnd hw p).length = p.length := by
  subst hw; rfl

private theorem darts_pathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.darts Γ (pathCastEnd hw p) = Path.darts Γ p := by
  subst hw; rfl

private def IsWalkSeqFrom (Γ : SerreGraph) (u : Γ.V) : List Γ.E → Prop
  | [] => True
  | e :: es => Γ.src e = u ∧ (e :: es).IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a)

private def walkEndFrom (Γ : SerreGraph) (u : Γ.V) : List Γ.E → Γ.V
  | [] => u
  | e :: es => (e :: es).foldl (fun _ d => Γ.tgt d) (Γ.tgt e)

private theorem walkEndFrom_cons (Γ : SerreGraph) (u : Γ.V) (e : Γ.E) (es : List Γ.E) :
    walkEndFrom Γ u (e :: es) = walkEndFrom Γ (Γ.tgt e) es := by
  cases es <;> simp [walkEndFrom, List.foldl]

private theorem walkEndFrom_append_singleton (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (e : Γ.E) : walkEndFrom Γ u (L ++ [e]) = Γ.tgt e := by
  induction L generalizing u with
  | nil => rfl
  | cons d ds ih => rw [List.cons_append, walkEndFrom_cons, ih]

private theorem walkEndFrom_cons_eq_tgt_getLast (Γ : SerreGraph) (u : Γ.V) (d : Γ.E)
    (ds : List Γ.E) :
    walkEndFrom Γ u (d :: ds) = Γ.tgt ((d :: ds).getLast (List.cons_ne_nil d ds)) := by
  cases ds with
  | nil => rfl
  | cons d₂ ds₂ =>
    have hcons : d :: d₂ :: ds₂ = (d :: d₂ :: ds₂).dropLast ++
        [(d :: d₂ :: ds₂).getLast (List.cons_ne_nil d _)] :=
      (List.dropLast_append_getLast (List.cons_ne_nil d _)).symm
    conv_lhs => rw [hcons, walkEndFrom_append_singleton]

private theorem isWalkSeqFrom_append_singleton_iff (Γ : SerreGraph) (u : Γ.V)
    (L : List Γ.E) (e : Γ.E) :
    IsWalkSeqFrom Γ u (L ++ [e]) ↔
      IsWalkSeqFrom Γ u L ∧ Γ.src e = walkEndFrom Γ u L ∧
        ∀ d ∈ L.getLast?, e ≠ Γ.rev d := by
  cases L with
  | nil => simp [IsWalkSeqFrom, walkEndFrom]
  | cons d ds =>
    simp only [IsWalkSeqFrom]
    change Γ.src d = u ∧ ((d :: ds) ++ [e]).IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a) ↔
      (Γ.src d = u ∧ (d :: ds).IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a)) ∧
        Γ.src e = walkEndFrom Γ u (d :: ds) ∧ ∀ d_1 ∈ (d :: ds).getLast?, e ≠ Γ.rev d_1
    simp only [List.isChain_append, List.isChain_singleton, List.head?_singleton,
      Option.mem_def, Option.some.injEq, forall_eq', true_and]
    refine ⟨fun ⟨hsrc, hchain, hlast⟩ => ?_, fun ⟨⟨hsrc, hchain⟩, hsrc_e, hne⟩ => ?_⟩
    · refine ⟨⟨hsrc, hchain⟩, ?_, fun x hx => (hlast x hx).2⟩
      have hmem : (d :: ds).getLast (List.cons_ne_nil d ds) ∈ (d :: ds).getLast? :=
        List.getLast_mem_getLast? (List.cons_ne_nil d ds)
      exact (hlast _ hmem).1.symm.trans (walkEndFrom_cons_eq_tgt_getLast Γ u d ds).symm
    · refine ⟨hsrc, hchain, fun x hx => ⟨?_, hne x hx⟩⟩
      obtain rfl : (d :: ds).getLast (List.cons_ne_nil d ds) = x := Option.some.inj hx
      exact (walkEndFrom_cons_eq_tgt_getLast Γ u d ds).symm.trans hsrc_e.symm

private def walkPathOfSeq (Γ : SerreGraph) (u : Γ.V) :
    (L : List Γ.E) → IsWalkSeqFrom Γ u L → Γ.Path u (walkEndFrom Γ u L)
  | [], _ => Quiver.Path.nil
  | e :: es, h =>
    have he : Quiver.Hom u (Γ.tgt e) := ⟨e, h.1, rfl⟩
    have hes : IsWalkSeqFrom Γ (Γ.tgt e) es := by
      cases es with
      | nil => trivial
      | cons f fs =>
        simp only [IsWalkSeqFrom, List.isChain_cons_cons] at h
        exact ⟨h.2.1.1.symm, h.2.2⟩
    pathCastEnd (walkEndFrom_cons Γ u e es).symm
      (Quiver.Hom.toPath he |>.comp (walkPathOfSeq Γ (Γ.tgt e) es hes))

private theorem darts_walkPathOfSeq (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (h : IsWalkSeqFrom Γ u L) : Path.darts Γ (walkPathOfSeq Γ u L h) = L := by
  induction L generalizing u with
  | nil => change Path.darts Γ Quiver.Path.nil = []; exact Path.darts_nil Γ u
  | cons e es ih =>
    simp only [walkPathOfSeq]
    rw [darts_pathCastEnd, Path.darts_comp, Path.darts_toPath, ih, List.singleton_append]

private theorem isReduced_walkPathOfSeq (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (h : IsWalkSeqFrom Γ u L) : Path.IsReduced Γ (walkPathOfSeq Γ u L h) := by
  rw [Path.isReduced_iff_isChain, darts_walkPathOfSeq]
  cases L with
  | nil => exact List.isChain_nil
  | cons _ _ => exact h.2.imp fun _ _ hstep => hstep.2

private theorem isWalkSeqFrom_darts {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v)
    (hp : Path.IsReduced Γ p) :
    IsWalkSeqFrom Γ u (Path.darts Γ p) ∧ walkEndFrom Γ u (Path.darts Γ p) = v := by
  induction p with
  | nil => rw [Path.darts_nil]; exact ⟨trivial, rfl⟩
  | @cons w v p e ih =>
    obtain ⟨hseq, hend⟩ := ih (hp.of_cons Γ)
    rw [Path.darts_cons, walkEndFrom_append_singleton]
    refine ⟨(isWalkSeqFrom_append_singleton_iff Γ u (Path.darts Γ p) e.1).mpr
      ⟨hseq, e.2.1.trans hend.symm, fun d hd => ?_⟩, e.2.2⟩
    cases p with
    | nil => simp at hd
    | cons p' f =>
      simp only [Path.darts_cons, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.mem_def, Option.some.injEq] at hd
      subst hd
      exact ((Path.isReduced_cons_cons Γ p' f e).mp hp).2

/-- Dart-level characterization of closed non-backtracking walks of positive length. -/
@[expose] def IsClosedNbwList (Γ : SerreGraph) (L : List Γ.E) : Prop :=
  L ≠ [] ∧ L.IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a) ∧
    ∀ e ∈ L.head?, ∀ f ∈ L.getLast?, Γ.tgt f = Γ.src e

/-- Predicate characterizing a non-empty list of darts forming a cyclically reduced closed
non-backtracking walk. -/
@[expose] def IsCircuitList (Γ : SerreGraph) (L : List Γ.E) : Prop :=
  IsClosedNbwList Γ L ∧ ∀ e ∈ L.head?, ∀ f ∈ L.getLast?, e ≠ Γ.rev f

private theorem isClosedNbwList_iff_seq {Γ : SerreGraph} {L : List Γ.E} (hne : L ≠ []) :
    IsClosedNbwList Γ L ↔
      IsWalkSeqFrom Γ (Γ.src (L.head hne)) L ∧
        walkEndFrom Γ (Γ.src (L.head hne)) L = Γ.src (L.head hne) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons e es =>
    simp only [IsClosedNbwList, IsWalkSeqFrom, List.head_cons, ne_eq,
      List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', true_and]
    rw [walkEndFrom_cons_eq_tgt_getLast, List.getLast?_eq_some_getLast (List.cons_ne_nil e es)]
    simp

private theorem closedNbw_sigma_ext {Γ : SerreGraph} {r : ℕ} {v₁ v₂ : Γ.V}
    {w₁ : ClosedNbw Γ r v₁} {w₂ : ClosedNbw Γ r v₂}
    (hv : v₁ = v₂) (hd : w₁.darts = w₂.darts) :
    (⟨v₁, w₁⟩ : Σ v : Γ.V, ClosedNbw Γ r v) = ⟨v₂, w₂⟩ := by
  subst hv
  exact congrArg (Sigma.mk _) (Nbw.ext_darts hd)

private def totalClosedNbwEquivList (Γ : SerreGraph) (r : ℕ) (hr : 1 ≤ r) :
    (Σ v : Γ.V, ClosedNbw Γ r v) ≃ {L : List Γ.E // L.length = r ∧ IsClosedNbwList Γ L} where
  toFun s := by
    have hne : s.2.darts ≠ [] := List.ne_nil_of_length_pos (by rw [Nbw.length_darts]; omega)
    obtain ⟨hseq, hend⟩ := isWalkSeqFrom_darts s.2.path s.2.isReduced
    have hsrc : Γ.src (s.2.darts.head hne) = s.1 :=
      Path.src_eq_of_mem_head?_darts Γ s.2.path (List.head_mem_head? hne)
    exact ⟨s.2.darts, s.2.length_darts, (isClosedNbwList_iff_seq hne).mpr
      ⟨by rw [hsrc]; exact hseq, by rw [hsrc]; exact hend⟩⟩
  invFun L :=
    have hne : L.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hcl := (isClosedNbwList_iff_seq hne).mp L.2.2
    let v := Γ.src (L.1.head hne)
    ⟨v, ⟨pathCastEnd hcl.2 (walkPathOfSeq Γ v L.1 hcl.1),
      (pathCastEnd_isReduced hcl.2 _).mpr (isReduced_walkPathOfSeq Γ v L.1 hcl.1),
      (pathCastEnd_length hcl.2 _).trans
        (by rw [← Path.length_darts, darts_walkPathOfSeq, L.2.1])⟩⟩
  left_inv s := by
    rcases s with ⟨v, w⟩
    dsimp only
    have hne : w.darts ≠ [] := List.ne_nil_of_length_pos (by rw [Nbw.length_darts]; omega)
    have hsrc : Γ.src (w.darts.head hne) = v :=
      Path.src_eq_of_mem_head?_darts Γ w.path (List.head_mem_head? hne)
    refine closedNbw_sigma_ext hsrc ?_
    rw [Nbw.darts_def, darts_pathCastEnd, darts_walkPathOfSeq]
  right_inv L := by
    ext
    simp [Nbw.darts_def, darts_pathCastEnd, darts_walkPathOfSeq]

private def circuitEquivList (Γ : SerreGraph) (r : ℕ) :
    Circuit Γ r ≃ {L : List Γ.E // L.length = r ∧ IsCircuitList Γ L} where
  toFun γ :=
    have hcl := ((totalClosedNbwEquivList Γ r γ.length_pos) ⟨γ.base, γ.walk⟩).2
    ⟨circuitDarts γ, hcl.1, hcl.2, γ.cyclicallyReduced⟩
  invFun L :=
    have hlen := L.2.1
    have hpos := List.length_pos_of_ne_nil L.2.2.1.1
    have hr : 1 ≤ r := by omega
    let s := (totalClosedNbwEquivList Γ r hr).symm ⟨L.1, L.2.1, L.2.2.1⟩
    have hdarts : s.2.darts = L.1 :=
      congrArg Subtype.val ((totalClosedNbwEquivList Γ r hr).apply_symm_apply ⟨L.1, L.2.1, L.2.2.1⟩)
    ⟨s.1, s.2, hr, by rw [← Nbw.darts_def, hdarts]; exact L.2.2.2⟩
  left_inv γ := by
    apply Circuit.ext_darts
    dsimp [circuitDarts]
    exact congrArg (fun x => x.2.darts)
      ((totalClosedNbwEquivList Γ r γ.length_pos).symm_apply_apply ⟨γ.base, γ.walk⟩)
  right_inv L := by
    apply Subtype.ext
    dsimp [circuitDarts]
    have hlen := L.2.1
    have hpos := List.length_pos_of_ne_nil L.2.2.1.1
    have hr : 1 ≤ r := by omega
    exact congrArg Subtype.val
      ((totalClosedNbwEquivList Γ r hr).apply_symm_apply ⟨L.1, L.2.1, L.2.2.1⟩)

/-- The dart list of any circuit satisfies `IsCircuitList`. -/
theorem isCircuitList_circuitDarts {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    IsCircuitList Γ (circuitDarts γ) :=
  ((circuitEquivList Γ r) γ).2.2

/-- Construct a circuit of length `r` from a dart list satisfying `IsCircuitList`. -/
noncomputable def circuitOfDarts {Γ : SerreGraph} {r : ℕ} (L : List Γ.E)
    (hlen : L.length = r) (hcl : IsCircuitList Γ L) : Circuit Γ r :=
  (circuitEquivList Γ r).symm ⟨L, hlen, hcl⟩

/-- Recovering the dart sequence from `circuitOfDarts`. -/
@[simp] theorem circuitDarts_circuitOfDarts {Γ : SerreGraph} {r : ℕ} (L : List Γ.E)
    (hlen : L.length = r) (hcl : IsCircuitList Γ L) :
    circuitDarts (circuitOfDarts L hlen hcl) = L :=
  congrArg Subtype.val ((circuitEquivList Γ r).apply_symm_apply ⟨L, hlen, hcl⟩)

/-- Finiteness of circuits of length `r` on a finite locally finite Serre graph. -/
theorem finite_circuit {Γ : SerreGraph} [Finite Γ.V] (hΓ : IsLocallyFinite Γ) (r : ℕ) :
    Finite (Circuit Γ r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : IsEmpty (Circuit Γ 0) := ⟨fun γ => by have := γ.length_pos; omega⟩
    exact inferInstance
  · have : ∀ v : Γ.V, Finite (ClosedNbw Γ r v) := fun v => finite_nbw hΓ r v v
    have : Finite (Σ v : Γ.V, ClosedNbw Γ r v) := inferInstance
    exact Finite.of_injective
      (fun γ : Circuit Γ r => (⟨γ.base, γ.walk⟩ : Σ v : Γ.V, ClosedNbw Γ r v))
      (fun γ₁ γ₂ h => Circuit.ext_darts (congrArg (fun s => s.2.darts) h))

/-- Number of closed non-backtracking walks of length `r` based at `v`:
$f_r(v; G) = N_r(v, v)$. -/
@[expose] noncomputable def closedNbwVertexCount (Γ : SerreGraph) (r : ℕ) (v : Γ.V) : ℕ :=
  nbwCount Γ r v v

/-- Total number of closed non-backtracking walks of length `r` in a finite graph:
$f_r(G) = \sum_{v \in V} f_r(v; G)$. -/
@[expose] noncomputable def closedNbwCount (Γ : SerreGraph) [Fintype Γ.V] (r : ℕ) : ℕ :=
  ∑ v : Γ.V, closedNbwVertexCount Γ r v

/-- Number of circuits of length `r` in `Γ`: $c_r(G)$. -/
@[expose] noncomputable def circuitCount (Γ : SerreGraph) (r : ℕ) : ℕ :=
  Nat.card (Circuit Γ r)

/-- Definitional unfolding of `circuitCount`. -/
theorem circuitCount_def (Γ : SerreGraph) (r : ℕ) :
    circuitCount Γ r = Nat.card (Circuit Γ r) := rfl

/-- There are no circuits of length `0`: $c_0(G) = 0$. -/
@[simp] theorem circuitCount_zero (Γ : SerreGraph) :
    circuitCount Γ 0 = 0 := by
  have hemp : IsEmpty (Circuit Γ 0) := ⟨fun γ => by have := γ.length_pos; omega⟩
  rw [circuitCount, Nat.card_eq_zero.mpr (Or.inl hemp)]

/-- Every vertex has a unique trivial walk of length `0`, so $f_0(G) = |V|$. -/
@[simp] theorem closedNbwCount_zero (Γ : SerreGraph) [Fintype Γ.V] :
    closedNbwCount Γ 0 = Fintype.card Γ.V := by
  simp [closedNbwCount, closedNbwVertexCount]

/-- The girth of a Serre graph `Γ`: the infimum (in `ℕ∞`) of the lengths of non-trivial
closed non-backtracking walks in `Γ`. -/
@[expose] noncomputable def girth (Γ : SerreGraph) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ (n : ℕ) (v : Γ.V), 1 ≤ n ∧ (n : ℕ∞) = r ∧ Nonempty (ClosedNbw Γ n v)}

end CircuitsAndGirth

section TailPeeling

private noncomputable def peelDepth (Γ : SerreGraph) : List Γ.E → ℕ
  | [] => 0
  | [_] => 0
  | a :: xs =>
    if h : xs.reverse = [] then 0
    else
      let b := xs.reverse.head h
      let ys := xs.reverse.tail
      @ite ℕ (a = Γ.rev b) (Classical.propDecidable _)
        (peelDepth Γ ys.reverse + 1) 0
termination_by L => L.length
decreasing_by
  simp only [List.length_tail, List.length_reverse, List.length_cons,
    List.length_attach, List.length_unattach]
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil (by simpa using h)
  omega

private theorem peelDepth_singleton (Γ : SerreGraph) (e : Γ.E) :
    peelDepth Γ [e] = 0 := by
  rw [peelDepth]

private theorem peelDepth_cons_append_singleton (Γ : SerreGraph) (a : Γ.E) (m : List Γ.E)
    (b : Γ.E) :
    peelDepth Γ (a :: (m ++ [b])) =
      @ite ℕ (a = Γ.rev b) (Classical.propDecidable _)
        (peelDepth Γ m + 1) 0 := by
  rw [peelDepth]
  · have hne : (m ++ [b]).reverse ≠ [] := by simp
    rw [dite_eq_right hne]
    have hhead : (m ++ [b]).reverse.head hne = b := by simp
    have htail : (m ++ [b]).reverse.tail.reverse = m := by simp
    rw [hhead]
    dsimp only
    rw [htail]
  · simp

private theorem isClosedNbwList_middle {Γ : SerreGraph} {a b : Γ.E} {m : List Γ.E}
    (hcl : IsClosedNbwList Γ (a :: (m ++ [b]))) (hab : a = Γ.rev b) :
    IsClosedNbwList Γ m := by
  have hm_ne : m ≠ [] := by
    rintro rfl
    have hch := hcl.2.1
    simp only [List.nil_append, List.isChain_cons_cons] at hch
    exact hch.1.2 ((Γ.rev_rev b).symm.trans (congrArg Γ.rev hab.symm))
  have hch : ([a] ++ m ++ [b]).IsChain (fun x y => Γ.tgt x = Γ.src y ∧ y ≠ Γ.rev x) := by
    simpa [List.append_assoc] using hcl.2.1
  rw [List.isChain_append, List.isChain_append] at hch
  obtain ⟨⟨_, hm_chain, ha_head⟩, _, hlast_b⟩ := hch
  have hlast_am : ([a] ++ m).getLast? = m.getLast? := List.getLast?_append_of_ne_nil [a] hm_ne
  refine ⟨hm_ne, hm_chain, fun e he f hf => ?_⟩
  have h1 : Γ.tgt a = Γ.src e := (ha_head a (by simp) e he).1
  have h2 : Γ.tgt f = Γ.src b := (hlast_b f (hlast_am.symm ▸ hf) b (by simp)).1
  rw [h2, ← h1, hab, Γ.tgt_rev]

private theorem isClosedNbwList_tail_wrap {Γ : SerreGraph} {d : Γ.E} {m : List Γ.E}
    (hcl : IsClosedNbwList Γ m)
    (hd : ∀ e ∈ m.head?, Γ.tgt d = Γ.src e ∧ e ≠ Γ.rev d)
    (hlast : ∀ f ∈ m.getLast?, f ≠ d) :
    IsClosedNbwList Γ (d :: (m ++ [Γ.rev d])) := by
  have hm_ne := hcl.1
  have h1 := hd (m.head hm_ne) (List.head_mem_head? hm_ne)
  have h2 := hlast (m.getLast hm_ne) (List.getLast_mem_getLast? hm_ne)
  have hcl_end : Γ.tgt (m.getLast hm_ne) = Γ.src (m.head hm_ne) :=
    hcl.2.2 _ (List.head_mem_head? hm_ne) _ (List.getLast_mem_getLast? hm_ne)
  refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
  · have hch : ([d] ++ m ++ [Γ.rev d]).IsChain (fun x y => Γ.tgt x = Γ.src y ∧ y ≠ Γ.rev x) := by
      rw [List.isChain_append, List.isChain_append]
      refine ⟨⟨List.isChain_singleton _, hcl.2.1, fun x hx y hy => ?_⟩, List.isChain_singleton _,
        fun x hx y hy => ?_⟩
      · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact hd y hy
      · simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [List.getLast?_append_of_ne_nil [d] hm_ne, List.getLast?_eq_some_getLast hm_ne,
          Option.mem_def, Option.some.injEq] at hx
        subst hx
        refine ⟨?_, fun heq => ?_⟩
        · rw [hcl_end, ← h1.1, Γ.src_rev]
        · have hrev : d = m.getLast hm_ne := by simpa using congrArg Γ.rev heq
          exact h2 hrev.symm
    simpa [List.append_assoc] using hch
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    have hlast_eq : (d :: (m ++ [Γ.rev d])).getLast? = some (Γ.rev d) := by
      change (([d] ++ m) ++ [Γ.rev d]).getLast? = some (Γ.rev d)
      exact List.getLast?_concat
    rw [hlast_eq, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact Γ.tgt_rev d

/-- Validity of a peel tail `T` attached around a circuit `C`. -/
private def IsPeelTailFor (Γ : SerreGraph) (C : List Γ.E) : List Γ.E → Prop
  | [] => True
  | [d] => ∀ e ∈ C.head?, ∀ f ∈ C.getLast?, Γ.tgt d = Γ.src e ∧ e ≠ Γ.rev d ∧ f ≠ d
  | d :: d' :: ds =>
    Γ.tgt d = Γ.src d' ∧ d' ≠ Γ.rev d ∧ IsPeelTailFor Γ C (d' :: ds)

private theorem isPeelTailFor_cons {Γ : SerreGraph} {C : List Γ.E} {d : Γ.E} {T₀ : List Γ.E}
    (hne : T₀ ≠ []) (h1 : Γ.tgt d = Γ.src (T₀.head hne))
    (h2 : T₀.head hne ≠ Γ.rev d) (htail : IsPeelTailFor Γ C T₀) :
    IsPeelTailFor Γ C (d :: T₀) := by
  rcases T₀ with _ | ⟨d', ds'⟩
  · exact absurd rfl hne
  · exact ⟨h1, h2, htail⟩

private theorem peel_decomp (Γ : SerreGraph) :
    ∀ (n : ℕ) (L : List Γ.E), L.length = n → IsClosedNbwList Γ L →
      ∃ (T C : List Γ.E),
        T.length = peelDepth Γ L ∧
        2 * T.length < L.length ∧
        IsCircuitList Γ C ∧
        IsPeelTailFor Γ C T ∧
        L = T ++ C ++ T.reverse.map Γ.rev := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hcl
    rcases L with _ | ⟨a, xs⟩
    · exact absurd rfl hcl.1
    rcases hrev_xs : xs.reverse with _ | ⟨b, ys⟩
    · have hxs : xs = [] := by simpa using congrArg List.reverse hrev_xs
      subst hxs
      refine ⟨[], [a], by simp [peelDepth_singleton], by simp, ?_, trivial, by simp⟩
      refine ⟨hcl, fun x hx y hy => ?_⟩
      simp only [List.head?_singleton, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hx hy
      subst hx hy
      exact (Γ.rev_ne a).symm
    · have hxs : xs = ys.reverse ++ [b] := by
        simpa using congrArg List.reverse hrev_xs
      subst hxs
      rw [peelDepth_cons_append_singleton]
      by_cases hab : a = Γ.rev b
      · rw [ite_eq_left_iff.mpr (fun h => absurd hab h)]
        have hm_cl := isClosedNbwList_middle hcl hab
        have hm_len : ys.reverse.length < n := by
          rw [← hlen, List.length_cons, List.length_append, List.length_singleton]
          omega
        obtain ⟨T', C, hT'_len, h2T', hC, htail', hm_eq⟩ :=
          ih ys.reverse.length hm_len ys.reverse rfl hm_cl
        refine ⟨a :: T', C, by simp [hT'_len], ?_, hC, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append]
          omega
        · cases T' with
          | nil =>
            have hyC : ys.reverse = C := by
              simpa using hm_eq
            rw [hyC] at hcl
            have hch : ([a] ++ C ++ [b]).IsChain (fun x y => Γ.tgt x = Γ.src y ∧ y ≠ Γ.rev x) := by
              simpa [List.append_assoc] using hcl.2.1
            rw [List.isChain_append, List.isChain_append] at hch
            obtain ⟨⟨_, _, ha_head⟩, _, hlast_b⟩ := hch
            have hlast_aC : ([a] ++ C).getLast? = C.getLast? :=
              List.getLast?_append_of_ne_nil [a] hC.1.1
            intro e he f hf
            refine ⟨(ha_head a (by simp) e he).1, (ha_head a (by simp) e he).2, fun hfe => ?_⟩
            have hb_ne := (hlast_b f (hlast_aC.symm ▸ hf) b (by simp)).2
            apply hb_ne
            rw [hfe, hab, Γ.rev_rev]
          | cons d ds =>
            have hch : ([a] ++ ((d :: ds) ++ C ++ (d :: ds).reverse.map Γ.rev) ++ [b]).IsChain
                (fun x y => Γ.tgt x = Γ.src y ∧ y ≠ Γ.rev x) := by
              simpa [hm_eq, List.append_assoc] using hcl.2.1
            rw [List.isChain_append, List.isChain_append] at hch
            have had := hch.1.2.2 a (by simp) d (by simp)
            exact ⟨had.1, had.2, htail'⟩
        · calc a :: (ys.reverse ++ [b])
              = [a] ++ ys.reverse ++ [b] := by simp
            _ = [a] ++ (T' ++ C ++ T'.reverse.map Γ.rev) ++ [b] := by rw [hm_eq]
            _ = (a :: T') ++ C ++ (a :: T').reverse.map Γ.rev := by
              have hb : Γ.rev a = b := by rw [hab, Γ.rev_rev]
              simp [hb, List.append_assoc]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
        refine ⟨[], a :: (ys.reverse ++ [b]), rfl, by simp,
          ⟨hcl, fun x hx y hy => ?_⟩, trivial, by simp⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hlast_eq : (a :: (ys.reverse ++ [b])).getLast? = some b := by
          change (([a] ++ ys.reverse) ++ [b]).getLast? = some b
          exact List.getLast?_concat
        rw [hlast_eq, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact hab

private theorem peel_reconstruct (Γ : SerreGraph) :
    ∀ (T C : List Γ.E), IsCircuitList Γ C → IsPeelTailFor Γ C T →
      IsClosedNbwList Γ (T ++ C ++ T.reverse.map Γ.rev) ∧
        peelDepth Γ (T ++ C ++ T.reverse.map Γ.rev) = T.length := by
  classical
  intro T
  induction T with
  | nil =>
    intro C hC _
    simp only [List.nil_append, List.reverse_nil, List.map_nil, List.append_nil, List.length_nil]
    refine ⟨hC.1, ?_⟩
    cases C with
    | nil => exact absurd rfl hC.1.1
    | cons a xs =>
      rcases hrev_xs : xs.reverse with _ | ⟨b, ys⟩
      · have hxs : xs = [] := by simpa using congrArg List.reverse hrev_xs
        subst hxs
        exact peelDepth_singleton Γ a
      · have hxs : xs = ys.reverse ++ [b] := by
          simpa using congrArg List.reverse hrev_xs
        subst hxs
        rw [peelDepth_cons_append_singleton]
        by_cases hab : a = Γ.rev b
        · have hlast_eq : (a :: (ys.reverse ++ [b])).getLast? = some b := by
            change (([a] ++ ys.reverse) ++ [b]).getLast? = some b
            exact List.getLast?_concat
          exact absurd hab (hC.2 a (by simp) b hlast_eq)
        · exact ite_eq_right_iff.mpr (fun h => absurd h hab)
  | cons d ds ih =>
    intro C hC htail
    cases ds with
    | nil =>
      have ih0 := ih C hC trivial
      simp only [List.nil_append, List.reverse_nil, List.map_nil, List.append_nil,
        List.length_nil] at ih0
      simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
        List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      refine ⟨isClosedNbwList_tail_wrap hC.1
        (fun e he => ⟨(htail e he (C.getLast hC.1.1) (List.getLast_mem_getLast? hC.1.1)).1,
          (htail e he (C.getLast hC.1.1) (List.getLast_mem_getLast? hC.1.1)).2.1⟩)
        (fun f hf => (htail (C.head hC.1.1) (List.head_mem_head? hC.1.1) f hf).2.2), ?_⟩
      rw [peelDepth_cons_append_singleton]
      simp only [Γ.rev_rev, ite_true]
      exact congrArg (· + 1) ih0.2
    | cons d' ds' =>
      have hinner := ih C hC htail.2.2
      have hwrap : (d :: d' :: ds') ++ C ++ (d :: d' :: ds').reverse.map Γ.rev =
          d :: (((d' :: ds') ++ C ++ (d' :: ds').reverse.map Γ.rev) ++ [Γ.rev d]) := by
        simp [List.append_assoc]
      rw [hwrap]
      refine ⟨isClosedNbwList_tail_wrap hinner.1 ?_ ?_, ?_⟩
      · intro e he
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at he
        subst he
        exact ⟨htail.1, htail.2.1⟩
      · intro f hf
        have hlast_eq : ((d' :: ds') ++ C ++ (d' :: ds').reverse.map Γ.rev).getLast? =
            some (Γ.rev d') := by
          simp only [List.cons_append, List.reverse_cons, List.map_append, List.map_cons,
            List.map_nil, ← List.append_assoc]
          change ((d' :: (ds' ++ C ++ ds'.reverse.map Γ.rev)) ++ [Γ.rev d']).getLast? =
            some (Γ.rev d')
          exact List.getLast?_concat
        rw [hlast_eq, Option.mem_def, Option.some.injEq] at hf
        subst hf
        intro heq
        have hrev : d' = Γ.rev d := by simpa using congrArg Γ.rev heq
        exact htail.2.1 hrev
      · rw [peelDepth_cons_append_singleton]
        simp only [Γ.rev_rev, ite_true]
        exact congrArg (· + 1) hinner.2

private theorem natCard_peelTail (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) (C : List Γ.E) (hC : IsCircuitList Γ C) (i : ℕ) (hi : 1 ≤ i) :
    Finite {T : List Γ.E // T.length = i ∧ IsPeelTailFor Γ C T} ∧
      Nat.card {T : List Γ.E // T.length = i ∧ IsPeelTailFor Γ C T} = (q - 1) * q ^ (i - 1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · let e₀ := C.head hC.1.1
      let f₀ := C.getLast hC.1.1
      have hne_ef : e₀ ≠ Γ.rev f₀ :=
        hC.2 e₀ (List.head_mem_head? hC.1.1) f₀ (List.getLast_mem_getLast? hC.1.1)
      have he₀_mem : e₀ ∈ outDarts Γ (Γ.src e₀) := rfl
      have hrf₀_mem : Γ.rev f₀ ∈ outDarts Γ (Γ.src e₀) := by
        rw [mem_outDarts_iff, Γ.src_rev]
        exact hC.1.2.2 e₀ (List.head_mem_head? hC.1.1) f₀ (List.getLast_mem_getLast? hC.1.1)
      let D : Set Γ.E := (outDarts Γ (Γ.src e₀) \ {e₀}) \ {Γ.rev f₀}
      have heq : {T : List Γ.E // T.length = 1 ∧ IsPeelTailFor Γ C T} ≃ D :=
        { toFun := fun T => by
            let d := T.1.head (List.ne_nil_of_length_eq_add_one T.2.1)
            have hT : T.1 = [d] := list_eq_singleton_head T.2.1
            have htail := T.2.2
            rw [hT] at htail
            have hp := htail e₀ (List.head_mem_head? hC.1.1) f₀ (List.getLast_mem_getLast? hC.1.1)
            exact ⟨Γ.rev d, ⟨⟨by rw [mem_outDarts_iff, Γ.src_rev]; exact hp.1,
              fun hde => hp.2.1 hde.symm⟩,
              fun hdf => by
                have hrev : d = f₀ := by simpa using congrArg Γ.rev hdf
                exact hp.2.2 hrev.symm⟩⟩
          invFun := fun d =>
            ⟨[Γ.rev d.1], rfl, fun e he f hf => by
              rw [List.head?_eq_some_head hC.1.1, Option.mem_def, Option.some.injEq] at he
              rw [List.getLast?_eq_some_getLast hC.1.1, Option.mem_def, Option.some.injEq] at hf
              subst he hf
              refine ⟨?_, ?_, fun hfd => ?_⟩
              · rw [Γ.tgt_rev]; exact d.2.1.1
              · rw [Γ.rev_rev]; exact Ne.symm d.2.1.2
              · have hrev : d.1 = Γ.rev f₀ := by
                  simpa [f₀] using (congrArg Γ.rev hfd).symm
                exact d.2.2 hrev⟩
          left_inv := fun T => by
            apply Subtype.ext
            dsimp only
            rw [Γ.rev_rev]
            exact (list_eq_singleton_head T.2.1).symm
          right_inv := fun d => Subtype.ext (Γ.rev_rev d.1) }
      have hfinD : D.Finite := ((hReg _).1.sdiff).sdiff
      have hmem_rf₀ : Γ.rev f₀ ∈ outDarts Γ (Γ.src e₀) \ {e₀} := ⟨hrf₀_mem, hne_ef.symm⟩
      have hcardD : D.ncard = q - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem hmem_rf₀,
          Set.ncard_sdiff_singleton_of_mem he₀_mem, hReg.ncard_outDarts]
        omega
      refine ⟨(Equiv.finite_iff heq).mpr hfinD.to_subtype, ?_⟩
      rw [Nat.card_congr heq, Nat.card_coe_set_eq, hcardD]
      simp
    · obtain ⟨hfin_prev, hcard_prev⟩ := ih hi'
      let TailSucc := Σ T₀ : {T : List Γ.E // T.length = i ∧ IsPeelTailFor Γ C T},
        (outDarts Γ (Γ.src (T₀.1.head (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega)))) \
          {T₀.1.head (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega))} : Set Γ.E)
      have heq : {T : List Γ.E // T.length = i + 1 ∧ IsPeelTailFor Γ C T} ≃ TailSucc :=
        { toFun := fun T => by
            have hne := List.ne_nil_of_length_pos (by rw [T.2.1]; omega : 0 < T.1.length)
            let d := T.1.head hne
            let T₀ := T.1.tail
            have hT : T.1 = d :: T₀ := (List.cons_head_tail hne).symm
            have hT₀_len : T₀.length = i := by
              have hlenT := T.2.1; rw [hT, List.length_cons] at hlenT; omega
            have hne₀ : T₀ ≠ [] := List.ne_nil_of_length_pos (by rw [hT₀_len]; omega)
            let d' := T₀.head hne₀
            have hT₀ : T₀ = d' :: T₀.tail := (List.cons_head_tail hne₀).symm
            have htail := T.2.2
            rw [hT, hT₀] at htail
            exact ⟨⟨T₀, hT₀_len, hT₀ ▸ htail.2.2⟩,
              ⟨Γ.rev d, by rw [mem_outDarts_iff, Γ.src_rev]; exact htail.1,
                fun hrev => htail.2.1 hrev.symm⟩⟩
          invFun := fun p => by
            have hne₀ := List.ne_nil_of_length_pos (by rw [p.1.2.1]; omega : 0 < p.1.1.length)
            exact ⟨Γ.rev p.2.1 :: p.1.1, by rw [List.length_cons, p.1.2.1],
              isPeelTailFor_cons hne₀ (by rw [Γ.tgt_rev]; exact p.2.2.1)
                (by rw [Γ.rev_rev]; exact Ne.symm p.2.2.2) p.1.2.2⟩
          left_inv := fun T => by
            ext
            have hne := List.ne_nil_of_length_pos (by rw [T.2.1]; omega : 0 < T.1.length)
            simp [List.cons_head_tail hne]
          right_inv := fun p => by
            refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext (Γ.rev_rev p.2.1))) }
      have := hfin_prev
      have := Fintype.ofFinite {T : List Γ.E // T.length = i ∧ IsPeelTailFor Γ C T}
      have : ∀ T₀ : {T : List Γ.E // T.length = i ∧ IsPeelTailFor Γ C T},
          Finite (outDarts Γ (Γ.src (T₀.1.head
            (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega)))) \
            {T₀.1.head (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega))} : Set Γ.E) :=
        fun _ => ((hReg _).1.sdiff).to_subtype
      refine ⟨(Equiv.finite_iff heq).mpr inferInstance, ?_⟩
      rw [Nat.card_congr heq, Nat.card_sigma]
      have hfib : ∀ T₀ : {T : List Γ.E // T.length = i ∧ IsPeelTailFor Γ C T},
          Nat.card (outDarts Γ (Γ.src (T₀.1.head
            (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega)))) \
            {T₀.1.head (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega))} : Set Γ.E) = q := by
        intro T₀
        have hmem : T₀.1.head (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega)) ∈
            outDarts Γ (Γ.src (T₀.1.head (List.ne_nil_of_length_pos (by rw [T₀.2.1]; omega)))) :=
          rfl
        rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hmem,
          hReg.ncard_outDarts, Nat.add_sub_cancel]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        hcard_prev]
      have hi1 : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hi1, pow_succ]
      ring

private theorem peel_decomp_unique (Γ : SerreGraph) {T₁ C₁ T₂ C₂ : List Γ.E}
    (h1 : T₁.length = T₂.length)
    (happ : T₁ ++ C₁ ++ T₁.reverse.map Γ.rev = T₂ ++ C₂ ++ T₂.reverse.map Γ.rev) :
    T₁ = T₂ ∧ C₁ = C₂ := by
  have hT : T₁ = T₂ := by
    have htake := congrArg (List.take T₁.length) happ
    simp only [List.append_assoc, List.take_left] at htake
    conv_rhs at htake => rw [h1, List.take_left]
    exact htake
  subst hT
  have hC_len : C₁.length = C₂.length := by
    have hlen := congrArg List.length happ
    simp only [List.length_append, List.length_map, List.length_reverse] at hlen
    omega
  have hC : C₁ = C₂ := by
    have hmid := congrArg (fun l => (l.drop T₁.length).take C₁.length) happ
    simp only [List.append_assoc, List.drop_left, List.take_left] at hmid
    conv_rhs at hmid => rw [hC_len, List.take_left]
    exact hmid
  exact ⟨rfl, hC⟩

private theorem sigma_tail_ext {Γ : SerreGraph} {r : ℕ}
    {i₁ i₂ : Finset.Ico 1 ((r + 1) / 2)}
    {C₁ : {C : List Γ.E // C.length = r - 2 * i₁.1 ∧ IsCircuitList Γ C}}
    {T₁ : {T : List Γ.E // T.length = i₁.1 ∧ IsPeelTailFor Γ C₁.1 T}}
    {C₂ : {C : List Γ.E // C.length = r - 2 * i₂.1 ∧ IsCircuitList Γ C}}
    {T₂ : {T : List Γ.E // T.length = i₂.1 ∧ IsPeelTailFor Γ C₂.1 T}}
    (hi : i₁ = i₂) (hC : C₁.1 = C₂.1) (hT : T₁.1 = T₂.1) :
    (⟨i₁, C₁, T₁⟩ : Σ i : Finset.Ico 1 ((r + 1) / 2),
      Σ C : {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C},
        {T : List Γ.E // T.length = i.1 ∧ IsPeelTailFor Γ C.1 T}) = ⟨i₂, C₂, T₂⟩ := by
  subst hi
  obtain ⟨c1, hc1, hcl1⟩ := C₁
  obtain ⟨c2, hc2, hcl2⟩ := C₂
  dsimp only at hC
  subst hC
  obtain ⟨t1, ht1, htl1⟩ := T₁
  obtain ⟨t2, ht2, htl2⟩ := T₂
  dsimp only at hT
  subst hT
  rfl

private noncomputable def closedListToCircuitOfPeelZero {Γ : SerreGraph} {r : ℕ}
    (L : {L : List Γ.E // L.length = r ∧ IsClosedNbwList Γ L})
    (h0 : peelDepth Γ L.1 = 0) : Circuit Γ r :=
  have hd := peel_decomp Γ r L.1 L.2.1 L.2.2
  have hspec := hd.choose_spec.choose_spec
  have hT_nil : hd.choose = [] := List.eq_nil_of_length_eq_zero (hspec.1.trans h0)
  have hLC : L.1 = hd.choose_spec.choose := by
    set T0 := hd.choose
    set C0 := hd.choose_spec.choose
    have h1 : L.1 = T0 ++ C0 ++ T0.reverse.map Γ.rev := hspec.2.2.2.2
    rw [hT_nil] at h1
    simpa using h1
  (circuitEquivList Γ r).symm ⟨L.1, L.2.1, hLC ▸ hspec.2.2.1⟩

private theorem circuitDarts_closedListToCircuitOfPeelZero {Γ : SerreGraph} {r : ℕ}
    (L : {L : List Γ.E // L.length = r ∧ IsClosedNbwList Γ L})
    (h0 : peelDepth Γ L.1 = 0) :
    circuitDarts (closedListToCircuitOfPeelZero L h0) = L.1 := by
  unfold closedListToCircuitOfPeelZero
  exact congrArg Subtype.val ((circuitEquivList Γ r).apply_symm_apply _)

private noncomputable def closedListEquivCircuitOrTail (Γ : SerreGraph) (r : ℕ) (_hr : 1 ≤ r) :
    {L : List Γ.E // L.length = r ∧ IsClosedNbwList Γ L} ≃
      Circuit Γ r ⊕
        Σ i : Finset.Ico 1 ((r + 1) / 2),
          Σ C : {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C},
            {T : List Γ.E // T.length = i.1 ∧ IsPeelTailFor Γ C.1 T} where
  toFun L := by
    by_cases h0 : peelDepth Γ L.1 = 0
    · exact Sum.inl (closedListToCircuitOfPeelZero L h0)
    · have hd := peel_decomp Γ r L.1 L.2.1 L.2.2
      have hspec := hd.choose_spec.choose_spec
      have hi_pos : 1 ≤ peelDepth Γ L.1 := Nat.one_le_iff_ne_zero.mpr h0
      have hi_lt : peelDepth Γ L.1 < (r + 1) / 2 := by
        have := hspec.2.1; rw [hspec.1, L.2.1] at this; omega
      have hC_len : hd.choose_spec.choose.length = r - 2 * peelDepth Γ L.1 := by
        have hlen_L := congrArg List.length hspec.2.2.2.2
        simp only [List.length_append, List.length_map, List.length_reverse] at hlen_L
        have hT_eq := hspec.1
        have hL_eq := L.2.1
        omega
      exact Sum.inr ⟨⟨peelDepth Γ L.1, Finset.mem_Ico.mpr ⟨hi_pos, hi_lt⟩⟩,
        ⟨hd.choose_spec.choose, hC_len, hspec.2.2.1⟩, ⟨hd.choose, hspec.1, hspec.2.2.2.1⟩⟩
  invFun := fun
    | Sum.inl γ =>
      let C := (circuitEquivList Γ r) γ
      ⟨C.1, C.2.1, C.2.2.1⟩
    | Sum.inr ⟨i, C, T⟩ =>
      have hrec := peel_reconstruct Γ T.1 C.1 C.2.2 T.2.2
      have hi_lt : 2 * i.1 < r := by
        have := (Finset.mem_Ico.mp i.2).2; omega
      have hlen : (T.1 ++ C.1 ++ T.1.reverse.map Γ.rev).length = r := by
        simp only [List.length_append, List.length_map, List.length_reverse]
        rw [T.2.1, C.2.1]; omega
      ⟨T.1 ++ C.1 ++ T.1.reverse.map Γ.rev, hlen, hrec.1⟩
  left_inv L := by
    dsimp only
    split_ifs with h0
    · apply Subtype.ext
      exact circuitDarts_closedListToCircuitOfPeelZero L h0
    · apply Subtype.ext
      exact (peel_decomp Γ r L.1 L.2.1 L.2.2).choose_spec.choose_spec.2.2.2.2.symm
  right_inv := by
    rintro (γ | ⟨i, C, T⟩)
    · dsimp only
      have hrec := peel_reconstruct Γ [] ((circuitEquivList Γ r) γ).1
        ((circuitEquivList Γ r) γ).2.2 trivial
      simp only [List.nil_append, List.reverse_nil, List.map_nil, List.append_nil,
        List.length_nil] at hrec
      split_ifs with h0
      · apply congrArg Sum.inl
        apply Circuit.ext_darts
        exact circuitDarts_closedListToCircuitOfPeelZero _ h0
      · exact absurd hrec.2 h0
    · dsimp only
      have hrec := peel_reconstruct Γ T.1 C.1 C.2.2 T.2.2
      have hi_pos : peelDepth Γ (T.1 ++ C.1 ++ T.1.reverse.map Γ.rev) ≠ 0 := by
        rw [hrec.2, T.2.1]
        have := (Finset.mem_Ico.mp i.2).1; omega
      split_ifs with h0
      · exact absurd h0 hi_pos
      · have hi_lt : 2 * i.1 < r := by
          have := (Finset.mem_Ico.mp i.2).2; omega
        have hlen_L0 : (T.1 ++ C.1 ++ T.1.reverse.map Γ.rev).length = r := by
          simp only [List.length_append, List.length_map, List.length_reverse]
          rw [T.2.1, C.2.1]; omega
        have hd := peel_decomp Γ r (T.1 ++ C.1 ++ T.1.reverse.map Γ.rev) hlen_L0 hrec.1
        have hspec := hd.choose_spec.choose_spec
        have hi_eq : peelDepth Γ (T.1 ++ C.1 ++ T.1.reverse.map Γ.rev) = i.1 :=
          hrec.2.trans T.2.1
        have hTC := peel_decomp_unique Γ (T₂ := T.1) (C₂ := C.1)
          (hspec.1.trans hrec.2) hspec.2.2.2.2.symm
        exact congrArg Sum.inr (sigma_tail_ext (Subtype.ext hi_eq) hTC.2 hTC.1)

/-- Tail-peeling identity (`Lemma \ref{NBWandcircle}`, eq. `\eqref{frcr}`): on a finite
`(q + 1)`-regular Serre graph (`q ≥ 1`), for every `r ≥ 1`,
$$f_r(G) = c_r(G) + (q - 1) \sum_{1 \le i < r/2} q^{i-1} c_{r - 2i}(G).$$ -/
theorem closedNbwCount_eq_circuitCount_add {Γ : SerreGraph} [Fintype Γ.V] {q r : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    closedNbwCount Γ r =
      circuitCount Γ r +
        (q - 1) * ∑ i ∈ Finset.Ico 1 ((r + 1) / 2), q ^ (i - 1) * circuitCount Γ (r - 2 * i) := by
  classical
  have : ∀ v : Γ.V, Finite (ClosedNbw Γ r v) := fun v => finite_nbw hReg.isLocallyFinite r v v
  have hsum : closedNbwCount Γ r = Nat.card (Σ v : Γ.V, ClosedNbw Γ r v) := by
    rw [closedNbwCount, Nat.card_sigma]; rfl
  rw [hsum, Nat.card_congr (totalClosedNbwEquivList Γ r hr),
    Nat.card_congr (closedListEquivCircuitOrTail Γ r hr)]
  let TailPiece := Σ i : Finset.Ico 1 ((r + 1) / 2),
    Σ C : {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C},
      {T : List Γ.E // T.length = i.1 ∧ IsPeelTailFor Γ C.1 T}
  have : Finite (Circuit Γ r) := finite_circuit hReg.isLocallyFinite r
  have : ∀ i : Finset.Ico 1 ((r + 1) / 2),
      Finite {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C} :=
    fun i => (Equiv.finite_iff (circuitEquivList Γ (r - 2 * i.1))).mp
      (finite_circuit hReg.isLocallyFinite (r - 2 * i.1))
  have := fun i : Finset.Ico 1 ((r + 1) / 2) =>
    Fintype.ofFinite {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C}
  have : ∀ (i : Finset.Ico 1 ((r + 1) / 2))
      (C : {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C}),
      Finite {T : List Γ.E // T.length = i.1 ∧ IsPeelTailFor Γ C.1 T} :=
    fun i C => (natCard_peelTail Γ hReg hq C.1 C.2.2 i.1 (Finset.mem_Ico.mp i.2).1).1
  have : Finite TailPiece := inferInstance
  rw [Nat.card_sum, circuitCount, Nat.card_sigma,
    Finset.mul_sum (s := Finset.Ico 1 ((r + 1) / 2))
      (f := fun i => q ^ (i - 1) * circuitCount Γ (r - 2 * i)) (a := q - 1)]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.Ico 1 ((r + 1) / 2))
    (fun i => (q - 1) * (q ^ (i - 1) * circuitCount Γ (r - 2 * i)))]
  refine Finset.sum_congr (M := ℕ) rfl fun i hi => ?_
  rw [Nat.card_sigma]
  have hfib : ∀ C : {C : List Γ.E // C.length = r - 2 * i.1 ∧ IsCircuitList Γ C},
      Nat.card {T : List Γ.E // T.length = i.1 ∧ IsPeelTailFor Γ C.1 T} = (q - 1) * q ^ (i.1 - 1) :=
    fun C => (natCard_peelTail Γ hReg hq C.1 C.2.2 i.1 (Finset.mem_Ico.mp i.2).1).2
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (circuitEquivList Γ (r - 2 * i.1)), circuitCount]
  ring

/-- Girth equals the infimum of positive lengths `n` with `c_n(G) > 0` on a finite-vertex
locally finite Serre graph. -/
theorem girth_eq_sInf_circuitCount_pos {Γ : SerreGraph} [Finite Γ.V]
    (hΓ : IsLocallyFinite Γ) :
    girth Γ = sInf {r : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℕ∞) = r ∧ 0 < circuitCount Γ n} := by
  refine le_antisymm ?_ ?_
  · refine sInf_le_sInf fun r ⟨n, hn, hnr, hpos⟩ => ?_
    have : Finite (Circuit Γ n) := finite_circuit hΓ n
    obtain ⟨⟨γ⟩, _⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨n, γ.base, hn, hnr, ⟨γ.walk⟩⟩
  · refine le_sInf fun r ⟨n, v, hn, hnr, ⟨w⟩⟩ => ?_
    subst hnr
    let L := ((totalClosedNbwEquivList Γ n hn) ⟨v, w⟩).1
    have hL_len : L.length = n := ((totalClosedNbwEquivList Γ n hn) ⟨v, w⟩).2.1
    have hcl := ((totalClosedNbwEquivList Γ n hn) ⟨v, w⟩).2.2
    obtain ⟨T, C, _, _, hC, _, hL⟩ := peel_decomp Γ n L hL_len hcl
    have hC_pos : 1 ≤ C.length := List.length_pos_of_ne_nil hC.1.1
    have hC_le : C.length ≤ n := by
      have hlen := congrArg List.length hL
      simp only [List.length_append, List.length_map, List.length_reverse] at hlen
      rw [hL_len] at hlen; omega
    have hfin_c : Finite (Circuit Γ C.length) := finite_circuit hΓ C.length
    have hne_c : Nonempty (Circuit Γ C.length) :=
      ⟨(circuitEquivList Γ C.length).symm ⟨C, rfl, hC⟩⟩
    have hpos : 0 < circuitCount Γ C.length := by
      rw [circuitCount, Nat.card_pos_iff]
      exact ⟨hne_c, hfin_c⟩
    have hle_sInf : sInf {r : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = r ∧ 0 < circuitCount Γ k} ≤
        (C.length : ℕ∞) :=
      sInf_le ⟨C.length, hC_pos, rfl, hpos⟩
    exact hle_sInf.trans (Nat.cast_le.mpr hC_le)

/-- Every circuit of length `r` gives a distinct closed non-backtracking walk of length `r`, so
$c_r(G) \le f_r(G)$. -/
theorem circuitCount_le_closedNbwCount {Γ : SerreGraph} [Fintype Γ.V]
    (hΓ : IsLocallyFinite Γ) (r : ℕ) :
    circuitCount Γ r ≤ closedNbwCount Γ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have : ∀ v : Γ.V, Finite (ClosedNbw Γ r v) := fun v => finite_nbw hΓ r v v
    have : Finite (Σ v : Γ.V, ClosedNbw Γ r v) := inferInstance
    have hsum : closedNbwCount Γ r = Nat.card (Σ v : Γ.V, ClosedNbw Γ r v) := by
      rw [closedNbwCount, Nat.card_sigma]; rfl
    rw [circuitCount, hsum]
    exact Nat.card_le_card_of_injective
      (fun γ : Circuit Γ r => (⟨γ.base, γ.walk⟩ : Σ v : Γ.V, ClosedNbw Γ r v))
      (fun γ₁ γ₂ h => Circuit.ext_darts (congrArg (fun s => s.2.darts) h))

/-- Total closed non-backtracking walks of length `r` satisfy
$f_r(G) \le |V| (q + 1) q^{r - 1}$. -/
theorem closedNbwCount_le {Γ : SerreGraph} [Fintype Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) :
    closedNbwCount Γ r ≤ Fintype.card Γ.V * ((q + 1) * q ^ (r - 1)) := by
  have hv : ∀ v : Γ.V, closedNbwVertexCount Γ r v ≤ (q + 1) * q ^ (r - 1) := by
    intro v
    have hle : nbwCount Γ r v v ≤ ∑ w : Γ.V, nbwCount Γ r v w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [closedNbwVertexCount]
    refine hle.trans ((sum_nbwCount hReg r v).le.trans ?_)
    split_ifs with hr0
    · subst hr0; simp
    · exact le_rfl
  calc closedNbwCount Γ r
      = ∑ v : Γ.V, closedNbwVertexCount Γ r v := rfl
    _ ≤ ∑ _v : Γ.V, ((q + 1) * q ^ (r - 1)) := Finset.sum_le_sum fun v _ => hv v
    _ = Fintype.card Γ.V * ((q + 1) * q ^ (r - 1)) := by
      simp [Finset.sum_const, smul_eq_mul]

end TailPeeling

end Papers.arxiv_2406_17505
