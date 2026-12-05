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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Dist
public import TauCeti.Combinatorics.Graph.Serre.Tree

import PaperLib.GroupTheory.BassSerre.Axis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# Non-Backtracking Walks and Regular Trees on Serre Graphs

This module formalizes the non-backtracking walk foundations of Section 2.1 of Gong, Li, and Liu
(*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular
graphs*, `arXiv:2406.17505v3`) on the canonical `TauCeti.SerreGraph` carrier under standard Lean
axioms:

- Outgoing and incoming dart fibers (`outDarts`, `inDarts`), local finiteness (`IsLocallyFinite`),
  `(q + 1)`-regularity (`IsRegular`), and compatibility with `SimpleGraph.toSerreGraph`.
- Non-backtracking walks (`Nbw`, `NbwFrom`) bridged to `TauCeti.SerreGraph.Path` and
  `Path.IsReduced`.
- Enumeration of non-backtracking walks (`nbwCount`): reversal symmetry (`nbwCount_symm`), base
  cases (`nbwCount_zero`, `nbwCount_one`), total outgoing count (`sum_nbwCount`), and two-step
  recurrences (`nbwCount_two_eq`, `nbwCount_add_one_eq`).
- Regular tree results (`Γ.IsTree`): unique non-backtracking walk of length `Γ.dist u v`
  (`nbwCount_eq_ite_dist_of_isTree`) and sphere cardinalities (`ncard_sphere_of_isTree`).
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph
open scoped BigOperators

section Regularity

/-- The set of directed edges (darts) originating at vertex `v`. -/
@[expose] def outDarts (Γ : SerreGraph) (v : Γ.V) : Set Γ.E :=
  {e : Γ.E | Γ.src e = v}

/-- The set of directed edges (darts) terminating at vertex `v`. -/
@[expose] def inDarts (Γ : SerreGraph) (v : Γ.V) : Set Γ.E :=
  {e : Γ.E | Γ.tgt e = v}

/-- Definitional unfolding of `outDarts`. -/
theorem outDarts_def (Γ : SerreGraph) (v : Γ.V) :
    outDarts Γ v = {e : Γ.E | Γ.src e = v} := rfl

/-- Definitional unfolding of `inDarts`. -/
theorem inDarts_def (Γ : SerreGraph) (v : Γ.V) :
    inDarts Γ v = {e : Γ.E | Γ.tgt e = v} := rfl

/-- Membership in `outDarts Γ v`. -/
@[simp] theorem mem_outDarts_iff {Γ : SerreGraph} {v : Γ.V} {e : Γ.E} :
    e ∈ outDarts Γ v ↔ Γ.src e = v := Iff.rfl

/-- Membership in `inDarts Γ v`. -/
@[simp] theorem mem_inDarts_iff {Γ : SerreGraph} {v : Γ.V} {e : Γ.E} :
    e ∈ inDarts Γ v ↔ Γ.tgt e = v := Iff.rfl

/-- A Serre graph is locally finite if every vertex has finitely many outgoing darts. -/
@[expose] def IsLocallyFinite (Γ : SerreGraph) : Prop :=
  ∀ v : Γ.V, (outDarts Γ v).Finite

/-- A Serre graph is `d`-regular if every vertex has a finite outgoing dart fiber of
cardinality `d`. -/
@[expose] def IsRegular (Γ : SerreGraph) (d : ℕ) : Prop :=
  ∀ v : Γ.V, (outDarts Γ v).Finite ∧ (outDarts Γ v).ncard = d

/-- A regular Serre graph is locally finite. -/
theorem IsRegular.isLocallyFinite {Γ : SerreGraph} {d : ℕ} (h : IsRegular Γ d) :
    IsLocallyFinite Γ :=
  fun v => (h v).1

/-- Every vertex of a `d`-regular Serre graph has `d` outgoing darts. -/
theorem IsRegular.ncard_outDarts {Γ : SerreGraph} {d : ℕ} (h : IsRegular Γ d) (v : Γ.V) :
    (outDarts Γ v).ncard = d :=
  (h v).2

/-- Incoming darts at `v` are the reversals of outgoing darts at `v`. -/
theorem inDarts_eq_image_rev_outDarts (Γ : SerreGraph) (v : Γ.V) :
    inDarts Γ v = Γ.rev '' outDarts Γ v := by
  ext e
  simp only [mem_inDarts_iff, Set.mem_image, mem_outDarts_iff]
  refine ⟨fun he => ⟨Γ.rev e, ?_, Γ.rev_rev e⟩, ?_⟩
  · simpa using he
  · rintro ⟨f, rfl, rfl⟩
    exact Γ.tgt_rev f

/-- Every vertex of a regular Serre graph has finitely many incoming darts. -/
theorem IsRegular.finite_inDarts {Γ : SerreGraph} {d : ℕ} (h : IsRegular Γ d) (v : Γ.V) :
    (inDarts Γ v).Finite := by
  rw [inDarts_eq_image_rev_outDarts]
  exact (h v).1.image Γ.rev

/-- Every vertex of a `d`-regular Serre graph has `d` incoming darts. -/
theorem IsRegular.ncard_inDarts {Γ : SerreGraph} {d : ℕ} (h : IsRegular Γ d) (v : Γ.V) :
    (inDarts Γ v).ncard = d := by
  rw [inDarts_eq_image_rev_outDarts,
    Set.ncard_image_of_injective _ Γ.rev_injective, h.ncard_outDarts]

/-- The Serre graph associated to a `d`-regular simple graph is `d`-regular. -/
theorem SimpleGraph.isRegular_toSerreGraph {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hG : G.IsRegularOfDegree d) :
    IsRegular G.toSerreGraph d := by
  intro v
  let u : V := v
  have hcard_nbhd : Nat.card ↑(G.neighborSet u) = d := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hG u]
  let f : G.neighborSet u → G.toSerreGraph.E := fun w => (⟨(u, w.1), w.2⟩ : G.Dart)
  have himg : outDarts G.toSerreGraph v = f '' Set.univ := by
    ext e
    rw [mem_outDarts_iff]
    simp only [Set.mem_image, Set.mem_univ, true_and]
    change (e : G.Dart).fst = u ↔ ∃ a : G.neighborSet u, (⟨(u, a.1), a.2⟩ : G.Dart) = e
    refine ⟨fun hv => ⟨⟨(e : G.Dart).snd, ?_⟩, ?_⟩, ?_⟩
    · have hadj := (e : G.Dart).adj
      change G.Adj (e : G.Dart).fst (e : G.Dart).snd at hadj
      rwa [hv] at hadj
    · ext
      · exact hv.symm
      · rfl
    · rintro ⟨w, rfl⟩
      rfl
  have hinj : Function.Injective f := fun w₁ w₂ h =>
    Subtype.ext (congrArg (fun e : G.Dart => e.snd) h)
  change (outDarts G.toSerreGraph v).Finite ∧ (outDarts G.toSerreGraph v).ncard = d
  rw [himg]
  have hfin_img : (f '' Set.univ).Finite := @Set.Finite.image _ _ _ f Set.finite_univ
  refine ⟨hfin_img, ?_⟩
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, hcard_nbhd]

end Regularity

section NonBacktrackingWalks

/-- A non-backtracking walk of length `r` from `u` to `v` in `Γ`: a reduced Serre path
from `u` to `v` of length `r`. -/
structure Nbw (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) where
  /-- Underlying Serre path from `u` to `v`. -/
  path : Γ.Path u v
  /-- Non-backtracking (reducedness) condition. -/
  isReduced : Path.IsReduced Γ path
  /-- Walk length equals `r`. -/
  length : path.length = r

/-- Extensionality for `Nbw` in terms of the underlying Serre path. -/
@[ext] theorem Nbw.ext {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} {γ₁ γ₂ : Nbw Γ r u v}
    (h : γ₁.path = γ₂.path) : γ₁ = γ₂ := by
  cases γ₁
  cases γ₂
  cases h
  rfl

/-- The dart sequence of a non-backtracking walk. -/
@[expose] def Nbw.darts {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) : List Γ.E :=
  Path.darts Γ γ.path

/-- Definitional unfolding of `Nbw.darts`. -/
theorem Nbw.darts_def {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) :
    γ.darts = Path.darts Γ γ.path := rfl

/-- The dart list of a length-`r` non-backtracking walk has length `r`. -/
@[simp] theorem Nbw.length_darts {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) :
    γ.darts.length = r := by
  rw [Nbw.darts, Path.length_darts, γ.length]

private def pathArrows {Γ : SerreGraph} {u : Γ.V} :
    {v : Γ.V} → Γ.Path u v → List (Σ a b : Γ.V, Quiver.Hom a b)
  | _, .nil => []
  | _, .cons p e => pathArrows p ++ [⟨_, _, e⟩]

private theorem darts_eq_map_pathArrows {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v) :
    Path.darts Γ p = (pathArrows p).map (fun x => x.2.2.1) := by
  induction p with
  | nil => rw [Path.darts_nil]; rfl
  | cons p e ih =>
    rw [Path.darts_cons, pathArrows, List.map_append, ih]
    rfl

private theorem pathArrows_injective {Γ : SerreGraph} {u v : Γ.V} :
    Function.Injective (pathArrows (Γ := Γ) (u := u) (v := v)) := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons _ _ => simp [pathArrows] at h
  | cons p e ih =>
    intro q h
    cases q with
    | nil => simp [pathArrows] at h
    | cons q f =>
      have hrev := congrArg List.reverse h
      simp only [pathArrows, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq] at hrev
      rcases hrev with ⟨hef, hp⟩
      rcases Sigma.mk.inj hef with ⟨rfl, hef₂⟩
      rcases Sigma.mk.inj (eq_of_heq hef₂) with ⟨_, hef₃⟩
      subst hef₃
      rw [ih (List.reverse_injective hp)]

/-- Two Serre paths with the same endpoints and dart sequence are identical. -/
theorem path_eq_of_darts_eq {Γ : SerreGraph} {u v : Γ.V} {p q : Γ.Path u v}
    (h : Path.darts Γ p = Path.darts Γ q) : p = q := by
  apply pathArrows_injective
  rw [darts_eq_map_pathArrows, darts_eq_map_pathArrows] at h
  refine List.map_injective_iff.mpr ?_ h
  rintro ⟨a₁, b₁, e₁⟩ ⟨a₂, b₂, e₂⟩ (he : e₁.1 = e₂.1)
  have ha : a₁ = a₂ := e₁.2.1.symm.trans ((congrArg Γ.src he).trans e₂.2.1)
  have hb : b₁ = b₂ := e₁.2.2.symm.trans ((congrArg Γ.tgt he).trans e₂.2.2)
  subst ha hb
  have he' : e₁ = e₂ := Subtype.ext he
  subst he'
  rfl

/-- Two non-backtracking walks with the same endpoints and dart lists are equal. -/
theorem Nbw.ext_darts {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} {γ₁ γ₂ : Nbw Γ r u v}
    (h : γ₁.darts = γ₂.darts) : γ₁ = γ₂ :=
  Nbw.ext (path_eq_of_darts_eq h)

/-- Reversing a non-backtracking walk exchanges its endpoints and preserves length. -/
def Nbw.reverse {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) : Nbw Γ r v u :=
  ⟨γ.path.reverse, (Path.isReduced_reverse Γ γ.path).mpr γ.isReduced,
    (Quiver.Path.length_reverse γ.path).trans γ.length⟩

/-- Reversing a non-backtracking walk twice returns the original walk. -/
@[simp] theorem Nbw.reverse_reverse {Γ : SerreGraph} {r : ℕ} {u v : Γ.V} (γ : Nbw Γ r u v) :
    γ.reverse.reverse = γ :=
  Nbw.ext (Quiver.Path.reverse_reverse γ.path)

/-- Reversal is an involution between `Nbw Γ r u v` and `Nbw Γ r v u`. -/
def Nbw.reverseEquiv (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    Nbw Γ r u v ≃ Nbw Γ r v u where
  toFun := Nbw.reverse
  invFun := Nbw.reverse
  left_inv := Nbw.reverse_reverse
  right_inv := Nbw.reverse_reverse

/-- All non-backtracking walks of length `r` starting from vertex `u`. -/
@[expose] def NbwFrom (Γ : SerreGraph) (r : ℕ) (u : Γ.V) : Type _ :=
  Σ v : Γ.V, Nbw Γ r u v

/-- Definitional unfolding of `NbwFrom`. -/
theorem nbwFrom_def (Γ : SerreGraph) (r : ℕ) (u : Γ.V) :
    NbwFrom Γ r u = Σ v : Γ.V, Nbw Γ r u v := rfl

private theorem list_eq_singleton_head {α : Type*} {L : List α} (h : L.length = 1) :
    L = [L.head (List.ne_nil_of_length_eq_add_one h)] := by
  cases L with
  | nil => simp at h
  | cons x xs =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst hxs
    rfl

private def pathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Γ.Path u w₂ :=
  hw ▸ p

private theorem pathCastEnd_isReduced {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.IsReduced Γ (pathCastEnd hw p) ↔ Path.IsReduced Γ p := by
  subst hw; rfl

private theorem pathCastEnd_length {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : (pathCastEnd hw p).length = p.length := by
  subst hw; rfl

private theorem darts_pathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.darts Γ (pathCastEnd hw p) = Path.darts Γ p := by
  subst hw; rfl

private theorem path_eq_nil_of_length_zero {Γ : SerreGraph} {u : Γ.V} (p : Γ.Path u u)
    (h : p.length = 0) : p = Quiver.Path.nil := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at h

/-- Dart-level predicate characterizing non-backtracking dart sequences starting at `u`. -/
private def IsNbwSeqFrom (Γ : SerreGraph) (u : Γ.V) : List Γ.E → Prop
  | [] => True
  | e :: es =>
    Γ.src e = u ∧ (e :: es).IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a)

private def endVertexFrom (Γ : SerreGraph) (u : Γ.V) : List Γ.E → Γ.V
  | [] => u
  | e :: es => (e :: es).foldl (fun _ d => Γ.tgt d) (Γ.tgt e)

private theorem endVertexFrom_cons (Γ : SerreGraph) (u : Γ.V) (e : Γ.E) (es : List Γ.E) :
    endVertexFrom Γ u (e :: es) = endVertexFrom Γ (Γ.tgt e) es := by
  cases es with
  | nil => rfl
  | cons f fs => simp [endVertexFrom, List.foldl]

private theorem endVertexFrom_append_singleton (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (e : Γ.E) : endVertexFrom Γ u (L ++ [e]) = Γ.tgt e := by
  induction L generalizing u with
  | nil => rfl
  | cons d ds ih =>
    rw [List.cons_append, endVertexFrom_cons, ih]

private theorem isNbwSeqFrom_append_singleton_iff (Γ : SerreGraph) (u : Γ.V)
    (L : List Γ.E) (e : Γ.E) :
    IsNbwSeqFrom Γ u (L ++ [e]) ↔
      IsNbwSeqFrom Γ u L ∧ Γ.src e = endVertexFrom Γ u L ∧
        ∀ d ∈ L.getLast?, e ≠ Γ.rev d := by
  cases L with
  | nil =>
    simp [IsNbwSeqFrom, endVertexFrom]
  | cons d ds =>
    simp only [IsNbwSeqFrom]
    change Γ.src d = u ∧ ((d :: ds) ++ [e]).IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a) ↔
      (Γ.src d = u ∧ (d :: ds).IsChain (fun a b => Γ.tgt a = Γ.src b ∧ b ≠ Γ.rev a)) ∧
        Γ.src e = endVertexFrom Γ u (d :: ds) ∧ ∀ d_1 ∈ (d :: ds).getLast?, e ≠ Γ.rev d_1
    simp only [List.isChain_append, List.isChain_singleton, endVertexFrom_cons,
      List.head?_singleton, Option.mem_def, Option.some.injEq, forall_eq', true_and]
    refine ⟨fun ⟨hsrc, hchain, hlast⟩ => ?_, fun ⟨⟨hsrc, hchain⟩, hsrc_e, hne⟩ => ?_⟩
    · refine ⟨⟨hsrc, hchain⟩, ?_, fun x hx => (hlast x hx).2⟩
      have hmem : (d :: ds).getLast (List.cons_ne_nil d ds) ∈ (d :: ds).getLast? :=
        List.getLast_mem_getLast? (List.cons_ne_nil d ds)
      have htgt := (hlast _ hmem).1
      have hend : endVertexFrom Γ (Γ.tgt d) ds =
          Γ.tgt ((d :: ds).getLast (List.cons_ne_nil d ds)) := by
        cases ds with
        | nil => rfl
        | cons d₂ ds₂ =>
          have hcons : d :: d₂ :: ds₂ = (d :: d₂ :: ds₂).dropLast ++
              [(d :: d₂ :: ds₂).getLast (List.cons_ne_nil d _)] :=
            (List.dropLast_append_getLast (List.cons_ne_nil d _)).symm
          conv_lhs =>
            rw [← endVertexFrom_cons Γ u d (d₂ :: ds₂), hcons,
              endVertexFrom_append_singleton]
      exact htgt.symm.trans hend.symm
    · refine ⟨hsrc, hchain, fun x hx => ⟨?_, hne x hx⟩⟩
      have hend : endVertexFrom Γ (Γ.tgt d) ds = Γ.tgt x := by
        have hlast_eq : (d :: ds).getLast (List.cons_ne_nil d ds) = x := Option.some.inj hx
        subst hlast_eq
        cases ds with
        | nil => rfl
        | cons d₂ ds₂ =>
          have hcons : d :: d₂ :: ds₂ = (d :: d₂ :: ds₂).dropLast ++
              [(d :: d₂ :: ds₂).getLast (List.cons_ne_nil d _)] :=
            (List.dropLast_append_getLast (List.cons_ne_nil d _)).symm
          conv_lhs =>
            rw [← endVertexFrom_cons Γ u d (d₂ :: ds₂), hcons,
              endVertexFrom_append_singleton]
      exact hend.symm.trans hsrc_e.symm

private def pathOfSeqFrom (Γ : SerreGraph) (u : Γ.V) :
    (L : List Γ.E) → IsNbwSeqFrom Γ u L → Γ.Path u (endVertexFrom Γ u L)
  | [], _ => Quiver.Path.nil
  | e :: es, h =>
    have he : Quiver.Hom u (Γ.tgt e) := ⟨e, h.1, rfl⟩
    have hes : IsNbwSeqFrom Γ (Γ.tgt e) es := by
      cases es with
      | nil => trivial
      | cons f fs =>
        simp only [IsNbwSeqFrom, List.isChain_cons_cons] at h
        exact ⟨h.2.1.1.symm, h.2.2⟩
    pathCastEnd (endVertexFrom_cons Γ u e es).symm
      (Quiver.Hom.toPath he |>.comp (pathOfSeqFrom Γ (Γ.tgt e) es hes))

private theorem darts_pathOfSeqFrom (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (h : IsNbwSeqFrom Γ u L) : Path.darts Γ (pathOfSeqFrom Γ u L h) = L := by
  induction L generalizing u with
  | nil =>
    change Path.darts Γ Quiver.Path.nil = []
    exact Path.darts_nil Γ u
  | cons e es ih =>
    simp only [pathOfSeqFrom]
    rw [darts_pathCastEnd, Path.darts_comp, Path.darts_toPath, ih, List.singleton_append]

private theorem isReduced_pathOfSeqFrom (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (h : IsNbwSeqFrom Γ u L) : Path.IsReduced Γ (pathOfSeqFrom Γ u L h) := by
  rw [Path.isReduced_iff_isChain, darts_pathOfSeqFrom]
  cases L with
  | nil => exact List.isChain_nil
  | cons e es => exact h.2.imp fun _ _ hstep => hstep.2

private theorem isNbwSeqFrom_darts {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v)
    (hp : Path.IsReduced Γ p) :
    IsNbwSeqFrom Γ u (Path.darts Γ p) ∧ endVertexFrom Γ u (Path.darts Γ p) = v := by
  induction p with
  | nil =>
    rw [Path.darts_nil]
    exact ⟨trivial, rfl⟩
  | @cons w v p e ih =>
    obtain ⟨hseq, hend⟩ := ih (hp.of_cons Γ)
    rw [Path.darts_cons, endVertexFrom_append_singleton]
    refine ⟨(isNbwSeqFrom_append_singleton_iff Γ u (Path.darts Γ p) e.1).mpr
      ⟨hseq, e.2.1.trans hend.symm, fun d hd => ?_⟩, e.2.2⟩
    cases p with
    | nil => simp at hd
    | cons p' f =>
      simp only [Path.darts_cons, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.mem_def, Option.some.injEq] at hd
      subst hd
      exact ((Path.isReduced_cons_cons Γ p' f e).mp hp).2

private theorem nbw_cast_heq {Γ : SerreGraph} {r : ℕ} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (γ : Nbw Γ r u w₁) :
    HEq (⟨pathCastEnd hw γ.path, (pathCastEnd_isReduced hw _).mpr γ.isReduced,
      (pathCastEnd_length hw _).trans γ.length⟩ : Nbw Γ r u w₂) γ := by
  subst hw; rfl

private def nbwEquivSeq (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    Nbw Γ r u v ≃
      {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L ∧ endVertexFrom Γ u L = v} where
  toFun γ := ⟨γ.darts, γ.length_darts, isNbwSeqFrom_darts γ.path γ.isReduced⟩
  invFun L :=
    ⟨pathCastEnd L.2.2.2 (pathOfSeqFrom Γ u L.1 L.2.2.1),
      (pathCastEnd_isReduced L.2.2.2 _).mpr (isReduced_pathOfSeqFrom Γ u L.1 L.2.2.1),
      (pathCastEnd_length L.2.2.2 _).trans
        (by rw [← Path.length_darts, darts_pathOfSeqFrom, L.2.1])⟩
  left_inv γ := by
    apply Nbw.ext_darts
    rw [Nbw.darts_def, darts_pathCastEnd, darts_pathOfSeqFrom]
  right_inv L :=
    Subtype.ext (by simp [Nbw.darts_def, darts_pathCastEnd, darts_pathOfSeqFrom])

private def nbwFromEquivSeq (Γ : SerreGraph) (r : ℕ) (u : Γ.V) :
    NbwFrom Γ r u ≃ {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L} where
  toFun γ := ⟨γ.2.darts, γ.2.length_darts, (isNbwSeqFrom_darts γ.2.path γ.2.isReduced).1⟩
  invFun L :=
    ⟨endVertexFrom Γ u L.1, ⟨pathOfSeqFrom Γ u L.1 L.2.2,
      isReduced_pathOfSeqFrom Γ u L.1 L.2.2,
      by rw [← Path.length_darts, darts_pathOfSeqFrom, L.2.1]⟩⟩
  left_inv := by
    rintro ⟨v, ⟨p, hp, hlen⟩⟩
    obtain ⟨_, hend⟩ := isNbwSeqFrom_darts p hp
    refine Sigma.ext hend ?_
    refine (nbw_cast_heq hend _).symm.trans (heq_of_eq (Nbw.ext (path_eq_of_darts_eq ?_)))
    rw [darts_pathCastEnd]
    exact darts_pathOfSeqFrom Γ u (Path.darts Γ p) _
  right_inv := by
    rintro ⟨L, hlen, hseq⟩
    exact Subtype.ext (darts_pathOfSeqFrom Γ u L hseq)

private def nbwSeqFromZeroEquiv (Γ : SerreGraph) (u : Γ.V) :
    {L : List Γ.E // L.length = 0 ∧ IsNbwSeqFrom Γ u L} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl, trivial⟩
  left_inv L := Subtype.ext (List.eq_nil_of_length_eq_zero L.2.1).symm
  right_inv _ := rfl

private def nbwSeqFromOneEquiv (Γ : SerreGraph) (u : Γ.V) :
    {L : List Γ.E // L.length = 1 ∧ IsNbwSeqFrom Γ u L} ≃ outDarts Γ u where
  toFun L := ⟨L.1.head (List.ne_nil_of_length_eq_add_one L.2.1), by
    obtain ⟨L, hlen, hseq⟩ := L
    cases L with
    | nil => simp at hlen
    | cons e es =>
      simp only [IsNbwSeqFrom] at hseq
      exact hseq.1⟩
  invFun e := ⟨[e.1], rfl, ⟨e.2, List.isChain_singleton _⟩⟩
  left_inv L := by
    ext
    rcases L with ⟨_ | ⟨e, _ | ⟨f, fs⟩⟩, hlen, hseq⟩ <;> simp at hlen ⊢
  right_inv e := Subtype.ext rfl

private def nbwSeqFromSuccEquiv (Γ : SerreGraph) (r : ℕ) (hr : 1 ≤ r) (u : Γ.V) :
    {L : List Γ.E // L.length = r + 1 ∧ IsNbwSeqFrom Γ u L} ≃
      Σ L₀ : {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L},
        (outDarts Γ (endVertexFrom Γ u L₀.1) \
          {Γ.rev (L₀.1.getLast (List.ne_nil_of_length_pos (by omega)))} : Set Γ.E) where
  toFun L :=
    let L₀ := L.1.dropLast
    let e := L.1.getLast (List.ne_nil_of_length_pos (by omega))
    have hL : L.1 = L₀ ++ [e] := (List.dropLast_append_getLast _).symm
    have hlen₀ : L₀.length = r := by
      change L.1.dropLast.length = r
      rw [List.length_dropLast, L.2.1]
      omega
    have hsplit := (isNbwSeqFrom_append_singleton_iff Γ u L₀ e).mp (hL ▸ L.2.2)
    have hne_nil : L₀ ≠ [] := List.ne_nil_of_length_pos (hlen₀.symm ▸ hr)
    ⟨⟨L₀, hlen₀, hsplit.1⟩, ⟨e, hsplit.2.1, fun heq =>
      hsplit.2.2 _ (List.getLast_mem_getLast? hne_nil) heq⟩⟩
  invFun p :=
    ⟨p.1.1 ++ [p.2.1],
      by rw [List.length_append, List.length_singleton, p.1.2.1],
      (isNbwSeqFrom_append_singleton_iff Γ u p.1.1 p.2.1).mpr
        ⟨p.1.2.2, p.2.2.1, fun d hd => by
          have hne_nil : p.1.1 ≠ [] := List.ne_nil_of_length_pos (p.1.2.1.symm ▸ hr)
          rw [List.getLast?_eq_some_getLast hne_nil, Option.mem_def, Option.some.injEq] at hd
          subst hd
          exact p.2.2.2⟩⟩
  left_inv L := Subtype.ext (List.dropLast_append_getLast _)
  right_inv := by
    rintro ⟨⟨L₀, hlen₀, hseq₀⟩, ⟨e, hsrc, hne⟩⟩
    ext <;> simp [List.dropLast_append_of_ne_nil]

/-- On a locally finite Serre graph, there are finitely many non-backtracking walks of length `r`
starting from any vertex `u`. -/
theorem finite_nbwFrom {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ) (r : ℕ) (u : Γ.V) :
    Finite (NbwFrom Γ r u) := by
  rw [Equiv.finite_iff (nbwFromEquivSeq Γ r u)]
  induction r with
  | zero => exact (Equiv.finite_iff (nbwSeqFromZeroEquiv Γ u)).mpr inferInstance
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Equiv.finite_iff (nbwSeqFromOneEquiv Γ u)]
      exact (hΓ u).to_subtype
    · rw [Equiv.finite_iff (nbwSeqFromSuccEquiv Γ r hr u)]
      have : Finite {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L} := ih
      have : ∀ L₀ : {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L},
          Finite (outDarts Γ (endVertexFrom Γ u L₀.1) \
            {Γ.rev (L₀.1.getLast (List.ne_nil_of_length_pos (by omega)))} : Set Γ.E) :=
        fun L₀ => ((hΓ _).sdiff).to_subtype
      exact inferInstance

/-- On a `(q + 1)`-regular Serre graph, the number of non-backtracking walks of length `r`
starting from `u` is `1` if `r = 0` and `(q + 1) q^{r - 1}` if `r ≥ 1`. -/
theorem natCard_nbwFrom_eq {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (r : ℕ) (u : Γ.V) :
    Nat.card (NbwFrom Γ r u) = if r = 0 then 1 else (q + 1) * q ^ (r - 1) := by
  rw [Nat.card_congr (nbwFromEquivSeq Γ r u)]
  induction r with
  | zero =>
    rw [Nat.card_congr (nbwSeqFromZeroEquiv Γ u)]
    simp
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Nat.card_congr (nbwSeqFromOneEquiv Γ u), Nat.card_coe_set_eq, hReg.ncard_outDarts]
      simp
    · have hfin : Finite {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L} :=
        (Equiv.finite_iff (nbwFromEquivSeq Γ r u)).mp
          (finite_nbwFrom hReg.isLocallyFinite r u)
      have := Fintype.ofFinite {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L}
      have : ∀ L₀ : {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L},
          Finite (outDarts Γ (endVertexFrom Γ u L₀.1) \
            {Γ.rev (L₀.1.getLast (List.ne_nil_of_length_pos (by omega)))} : Set Γ.E) :=
        fun L₀ => ((hReg _).1.sdiff).to_subtype
      rw [Nat.card_congr (nbwSeqFromSuccEquiv Γ r hr u), Nat.card_sigma]
      have hfib : ∀ L₀ : {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L},
          Nat.card (outDarts Γ (endVertexFrom Γ u L₀.1) \
            {Γ.rev (L₀.1.getLast (List.ne_nil_of_length_pos (by omega)))} : Set Γ.E) = q := by
        intro L₀
        set d := L₀.1.getLast (List.ne_nil_of_length_pos (by omega))
        have hmem : Γ.rev d ∈ outDarts Γ (endVertexFrom Γ u L₀.1) := by
          rw [mem_outDarts_iff, Γ.src_rev]
          have hne_nil : L₀.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hcons : L₀.1 = L₀.1.dropLast ++ [d] :=
            (List.dropLast_append_getLast hne_nil).symm
          conv_rhs => rw [hcons, endVertexFrom_append_singleton]
        rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hmem,
          hReg.ncard_outDarts, Nat.add_sub_cancel]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, ih]
      have hr0 : r ≠ 0 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hr0,
        Nat.add_sub_cancel_right]
      calc (q + 1) * q ^ (r - 1) * q
          = (q + 1) * (q ^ (r - 1) * q) := by ring
        _ = (q + 1) * q ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr]

/-- On a locally finite Serre graph, there are finitely many non-backtracking walks of length `r`
from `u` to `v`. -/
theorem finite_nbw {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ) (r : ℕ) (u v : Γ.V) :
    Finite (Nbw Γ r u v) := by
  have hfin : Finite (NbwFrom Γ r u) := finite_nbwFrom hΓ r u
  exact @Finite.of_injective _ _ hfin (fun γ : Nbw Γ r u v => (⟨v, γ⟩ : NbwFrom Γ r u))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)

end NonBacktrackingWalks

section Enumeration

/-- Number of non-backtracking walks of length `r` from `u` to `v`. -/
@[expose] noncomputable def nbwCount (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) : ℕ :=
  Nat.card (Nbw Γ r u v)

/-- Definitional unfolding of `nbwCount`. -/
theorem nbwCount_def (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    nbwCount Γ r u v = Nat.card (Nbw Γ r u v) := rfl

/-- Reversal symmetry $N_r(u, v) = N_r(v, u)$. -/
theorem nbwCount_symm (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    nbwCount Γ r u v = nbwCount Γ r v u :=
  Nat.card_congr (Nbw.reverseEquiv Γ r u v)

/-- A vertex has a unique non-backtracking walk of length `0` to itself. -/
@[simp] theorem nbwCount_zero_self (Γ : SerreGraph) (u : Γ.V) :
    nbwCount Γ 0 u u = 1 := by
  have huniq : Unique (Nbw Γ 0 u u) :=
    { default := ⟨Quiver.Path.nil, Path.isReduced_nil Γ u, rfl⟩
      uniq := fun γ => Nbw.ext (path_eq_nil_of_length_zero γ.path γ.length) }
  rw [nbwCount, Nat.card_unique]

/-- There are no non-backtracking walks of length `0` between distinct vertices. -/
@[simp] theorem nbwCount_zero_of_ne {Γ : SerreGraph} {u v : Γ.V} (huv : u ≠ v) :
    nbwCount Γ 0 u v = 0 := by
  have hemp : IsEmpty (Nbw Γ 0 u v) :=
    ⟨fun γ => huv (γ.path.eq_of_length_zero γ.length)⟩
  rw [nbwCount, Nat.card_eq_zero.mpr (Or.inl hemp)]

/-- Indicator formula for length-`0` non-backtracking walk counts. -/
theorem nbwCount_zero (Γ : SerreGraph) [DecidableEq Γ.V] (u v : Γ.V) :
    nbwCount Γ 0 u v = if u = v then 1 else 0 := by
  split_ifs with huv
  · subst huv; exact nbwCount_zero_self Γ u
  · exact nbwCount_zero_of_ne huv

/-- The number of length-`1` non-backtracking walks from `u` to `v` equals the number of darts
from `u` to `v`. -/
theorem nbwCount_one (Γ : SerreGraph) (u v : Γ.V) :
    nbwCount Γ 1 u v = {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard := by
  have heq : Nbw Γ 1 u v ≃ ({e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v} : Set Γ.E) :=
    { toFun := fun γ =>
        ⟨γ.darts.head (List.ne_nil_of_length_eq_add_one γ.length_darts), by
          obtain ⟨hseq, hend⟩ := isNbwSeqFrom_darts γ.path γ.isReduced
          rw [← Nbw.darts_def, list_eq_singleton_head γ.length_darts] at hseq hend
          simp only [IsNbwSeqFrom, endVertexFrom] at hseq hend
          exact ⟨hseq.1, hend⟩⟩
      invFun := fun e =>
        ⟨Quiver.Hom.toPath (⟨e.1, e.2.1, e.2.2⟩ : Quiver.Hom u v),
          Path.isReduced_toPath Γ _, rfl⟩
      left_inv := fun γ => by
        apply Nbw.ext_darts
        rw [list_eq_singleton_head γ.length_darts]
        simp [Nbw.darts]
      right_inv := fun e =>
        Subtype.ext (by simp [Nbw.darts, Path.darts_toPath]) }
  rw [nbwCount, Nat.card_congr heq, Nat.card_coe_set_eq]

/-- Total number of non-backtracking walks of length `r` starting at `u` on a finite
`(q + 1)`-regular Serre graph. -/
theorem sum_nbwCount {Γ : SerreGraph} [Fintype Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (u : Γ.V) :
    ∑ v : Γ.V, nbwCount Γ r u v = if r = 0 then 1 else (q + 1) * q ^ (r - 1) := by
  have : ∀ v : Γ.V, Finite (Nbw Γ r u v) := fun v => finite_nbw hReg.isLocallyFinite r u v
  rw [← natCard_nbwFrom_eq hReg r u, NbwFrom, Nat.card_sigma]
  rfl

private abbrev NbwSeqTo (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) : Type _ :=
  {L : List Γ.E // L.length = r ∧ IsNbwSeqFrom Γ u L ∧ endVertexFrom Γ u L = v}

private def stepPairSeqEquiv (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    (Σ w : Γ.V, NbwSeqTo Γ 1 u w × NbwSeqTo Γ r w v) ≃
      {p : Γ.E × List Γ.E // Γ.src p.1 = u ∧ p.2.length = r ∧
        IsNbwSeqFrom Γ (Γ.tgt p.1) p.2 ∧ endVertexFrom Γ (Γ.tgt p.1) p.2 = v} where
  toFun s := by
    let e := s.2.1.1.head (List.ne_nil_of_length_eq_add_one s.2.1.2.1)
    have hd₁ : s.2.1.1 = [e] := list_eq_singleton_head s.2.1.2.1
    have hseq₁ := s.2.1.2.2.1
    have hend₁ := s.2.1.2.2.2
    rw [hd₁] at hseq₁ hend₁
    simp only [IsNbwSeqFrom, endVertexFrom, List.foldl_cons, List.foldl_nil] at hseq₁ hend₁
    exact ⟨(e, s.2.2.1), hseq₁.1, s.2.2.2.1,
      (congrArg (fun x => IsNbwSeqFrom Γ x s.2.2.1) hend₁).mpr s.2.2.2.2.1,
      (congrArg (fun x => endVertexFrom Γ x s.2.2.1) hend₁).trans s.2.2.2.2.2⟩
  invFun p :=
    ⟨Γ.tgt p.1.1,
      ⟨[p.1.1], rfl, ⟨p.2.1, List.isChain_singleton _⟩, rfl⟩,
      ⟨p.1.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩⟩
  left_inv := by
    rintro ⟨w, ⟨L₁, hlen₁, hseq₁, hend₁⟩, ⟨L₂, hlen₂, hseq₂, hend₂⟩⟩
    have hd₁ : L₁ = [L₁.head (List.ne_nil_of_length_eq_add_one hlen₁)] :=
      list_eq_singleton_head hlen₁
    have hend₁' := hend₁
    rw [hd₁] at hend₁'
    simp only [endVertexFrom, List.foldl_cons, List.foldl_nil] at hend₁'
    subst hend₁'
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hd₁.symm) (Subtype.ext rfl)))
  right_inv _ := Subtype.ext rfl

/-- Two-step recurrence at `r = 1`:
$\sum_w N_1(u, w) N_1(w, v) = N_2(u, v) + (q + 1)\mathbf{1}_{u = v}$. -/
theorem nbwCount_two_eq {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u v : Γ.V) :
    ∑ w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ 1 w v =
      nbwCount Γ 2 u v + (q + 1) * (if u = v then 1 else 0) := by
  classical
  have : ∀ w, Finite (NbwSeqTo Γ 1 u w) := fun w =>
    (Equiv.finite_iff (nbwEquivSeq Γ 1 u w)).mp (finite_nbw hReg.isLocallyFinite 1 u w)
  have : ∀ w, Finite (NbwSeqTo Γ 1 w v) := fun w =>
    (Equiv.finite_iff (nbwEquivSeq Γ 1 w v)).mp (finite_nbw hReg.isLocallyFinite 1 w v)
  have : ∀ w, Finite (NbwSeqTo Γ 1 u w × NbwSeqTo Γ 1 w v) := fun _ => inferInstance
  have hsum : ∑ w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ 1 w v =
      Nat.card (Σ w : Γ.V, NbwSeqTo Γ 1 u w × NbwSeqTo Γ 1 w v) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nbwCount, nbwCount, Nat.card_congr (nbwEquivSeq Γ 1 u w),
      Nat.card_congr (nbwEquivSeq Γ 1 w v), Nat.card_prod]
  rw [hsum, Nat.card_congr (stepPairSeqEquiv Γ 1 u v)]
  let S := {p : Γ.E × List Γ.E // Γ.src p.1 = u ∧ p.2.length = 1 ∧
    IsNbwSeqFrom Γ (Γ.tgt p.1) p.2 ∧ endVertexFrom Γ (Γ.tgt p.1) p.2 = v}
  have heq : S ≃ NbwSeqTo Γ 2 u v ⊕ {e : outDarts Γ u // u = v} :=
    { toFun := fun p => by
        let f := p.1.2.head (List.ne_nil_of_length_eq_add_one p.2.2.1)
        have hp2 : p.1.2 = [f] := list_eq_singleton_head p.2.2.1
        have hseq₂ := p.2.2.2.1
        have hend₂ := p.2.2.2.2
        rw [hp2] at hseq₂ hend₂
        simp only [IsNbwSeqFrom, endVertexFrom, List.foldl_cons, List.foldl_nil] at hseq₂ hend₂
        by_cases hrev : f = Γ.rev p.1.1
        · exact Sum.inr ⟨⟨p.1.1, p.2.1⟩,
            p.2.1.symm.trans
              ((Γ.tgt_rev p.1.1).symm.trans ((congrArg Γ.tgt hrev.symm).trans hend₂))⟩
        · refine Sum.inl ⟨p.1.1 :: p.1.2, by rw [List.length_cons, p.2.2.1], ?_, ?_⟩
          · simp only [hp2, IsNbwSeqFrom, List.isChain_cons_cons, List.isChain_singleton]
            exact ⟨p.2.1, ⟨hseq₂.1.symm, hrev⟩, trivial⟩
          · rw [endVertexFrom_cons]; exact p.2.2.2.2
      invFun := fun
        | Sum.inl L => by
          cases hL : L.1 with
          | nil => have := L.2.1; simp [hL] at this
          | cons e es =>
            have hlen := L.2.1; rw [hL] at hlen
            have hseq := L.2.2.1; rw [hL] at hseq
            have hend := L.2.2.2; rw [hL] at hend
            have hes : IsNbwSeqFrom Γ (Γ.tgt e) es := by
              cases es with
              | nil => simp at hlen
              | cons f fs =>
                simp only [IsNbwSeqFrom, List.isChain_cons_cons] at hseq
                exact ⟨hseq.2.1.1.symm, hseq.2.2⟩
            exact ⟨(e, es), hseq.1, by simpa using hlen, hes,
              (endVertexFrom_cons Γ u e es).symm.trans hend⟩
        | Sum.inr e =>
          ⟨(e.1.1, [Γ.rev e.1.1]), e.1.2, rfl, ⟨Γ.src_rev e.1.1, List.isChain_singleton _⟩,
            (Γ.tgt_rev e.1.1).trans (e.1.2.trans e.2)⟩
      left_inv := fun p => by
        let f := p.1.2.head (List.ne_nil_of_length_eq_add_one p.2.2.1)
        have hp2 : p.1.2 = [f] := list_eq_singleton_head p.2.2.1
        dsimp only
        split_ifs with h
        · have hf : f = Γ.rev p.1.1 := h
          apply Subtype.ext
          ext
          · rfl
          · simp [hp2, hf]
        · exact Subtype.ext rfl
      right_inv := by
        rintro (⟨L, hlen, hseq, hend⟩ | e)
        · cases L with
          | nil => simp at hlen
          | cons e es =>
            cases es with
            | nil => simp at hlen
            | cons f fs =>
              have hfs : fs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
              subst hfs
              simp only [IsNbwSeqFrom, List.isChain_cons_cons] at hseq
              dsimp only
              split_ifs with h
              · exact absurd h hseq.2.1.2
              · exact congrArg Sum.inl (Subtype.ext rfl)
        · dsimp only
          split_ifs with h
          · exact congrArg Sum.inr (Subtype.ext (Subtype.ext rfl))
          · exact absurd rfl h }
  have : Finite (NbwSeqTo Γ 2 u v) :=
    (Equiv.finite_iff (nbwEquivSeq Γ 2 u v)).mp (finite_nbw hReg.isLocallyFinite 2 u v)
  have : Finite {e : outDarts Γ u // u = v} :=
    @Subtype.finite _ ((hReg u).1.to_subtype) _
  rw [Nat.card_congr heq, Nat.card_sum, nbwCount, Nat.card_congr (nbwEquivSeq Γ 2 u v)]
  congr 1
  by_cases huv : u = v
  · subst huv
    have heq' : {e : outDarts Γ u // u = u} ≃ outDarts Γ u := Equiv.subtypeUnivEquiv fun _ => rfl
    rw [Nat.card_congr heq', Nat.card_coe_set_eq, hReg.ncard_outDarts]
    simp
  · have hemp : IsEmpty {e : outDarts Γ u // u = v} := ⟨fun e => huv e.2⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    simp [huv]

private noncomputable def stepAddOneEquiv (Γ : SerreGraph) (r : ℕ) (hr : 2 ≤ r) (u v : Γ.V) :
    {p : Γ.E × List Γ.E // Γ.src p.1 = u ∧ p.2.length = r ∧
      IsNbwSeqFrom Γ (Γ.tgt p.1) p.2 ∧ endVertexFrom Γ (Γ.tgt p.1) p.2 = v} ≃
    NbwSeqTo Γ (r + 1) u v ⊕
      Σ L : NbwSeqTo Γ (r - 1) u v,
        (outDarts Γ u \ {x : Γ.E | L.1.head? = some x} : Set Γ.E) where
  toFun p := by
    classical
    let f := p.1.2.head (List.ne_nil_of_length_pos (by omega))
    let L' := p.1.2.tail
    have hp2 : p.1.2 = f :: L' := (List.cons_head_tail _).symm
    have hseq₂ : IsNbwSeqFrom Γ (Γ.tgt p.1.1) (f :: L') := hp2 ▸ p.2.2.2.1
    by_cases hrev : f = Γ.rev p.1.1
    · have hL'_seq : IsNbwSeqFrom Γ u L' := by
        cases hL' : L' with
        | nil => trivial
        | cons g gs =>
          rw [hL', IsNbwSeqFrom, List.isChain_cons_cons] at hseq₂
          have hsrc_g : Γ.src g = u :=
            hseq₂.2.1.1.symm.trans ((congrArg Γ.tgt hrev).trans ((Γ.tgt_rev p.1.1).trans p.2.1))
          exact ⟨hsrc_g, hseq₂.2.2⟩
      have hL'_end : endVertexFrom Γ u L' = v := by
        have hend := p.2.2.2.2
        rw [hp2, endVertexFrom_cons, hrev, Γ.tgt_rev, p.2.1] at hend
        exact hend
      have hL'_len : L'.length = r - 1 := by
        have hlen₂ := p.2.2.1; rw [hp2, List.length_cons] at hlen₂; omega
      let Lsub : NbwSeqTo Γ (r - 1) u v := ⟨L', hL'_len, hL'_seq, hL'_end⟩
      have hne_g : p.1.1 ∉ ({x : Γ.E | Lsub.1.head? = some x} : Set Γ.E) := by
        cases hL' : L' with
        | nil => simp [hL'] at hL'_len; omega
        | cons g gs =>
          simp only [Lsub, hL', List.head?_cons, Set.mem_ofPred_eq, Option.some.injEq]
          rw [hL', IsNbwSeqFrom, List.isChain_cons_cons] at hseq₂
          intro heq_g
          apply hseq₂.2.1.2
          rw [hrev, Γ.rev_rev, heq_g]
      exact Sum.inr ⟨Lsub, ⟨p.1.1, p.2.1, hne_g⟩⟩
    · refine Sum.inl ⟨p.1.1 :: p.1.2, by rw [List.length_cons, p.2.2.1], ?_, ?_⟩
      · simp only [IsNbwSeqFrom]
        refine ⟨p.2.1, ?_⟩
        have hseq₂' : IsNbwSeqFrom Γ (Γ.tgt p.1.1) (f :: L') := hp2 ▸ p.2.2.2.1
        simp only [IsNbwSeqFrom] at hseq₂'
        rw [hp2, List.isChain_cons_cons]
        exact ⟨⟨hseq₂'.1.symm, hrev⟩, hseq₂'.2⟩
      · rw [endVertexFrom_cons]; exact p.2.2.2.2
  invFun := fun
    | Sum.inl L => by
      cases hL : L.1 with
      | nil => have := L.2.1; simp [hL] at this
      | cons e es =>
        have hlen := L.2.1; rw [hL] at hlen
        have hseq := L.2.2.1; rw [hL] at hseq
        have hend := L.2.2.2; rw [hL] at hend
        have hes : IsNbwSeqFrom Γ (Γ.tgt e) es := by
          cases es with
          | nil => simp at hlen; omega
          | cons f fs =>
            simp only [IsNbwSeqFrom, List.isChain_cons_cons] at hseq
            exact ⟨hseq.2.1.1.symm, hseq.2.2⟩
        exact ⟨(e, es), hseq.1, by simpa using hlen, hes,
          (endVertexFrom_cons Γ u e es).symm.trans hend⟩
    | Sum.inr ⟨L, e⟩ => by
      obtain ⟨Llist, hLlen, hLseq, hLend⟩ := L
      have hne_nil : Llist ≠ [] := List.ne_nil_of_length_pos (hLlen.symm ▸ Nat.sub_pos_of_lt hr)
      let g := Llist.head hne_nil
      have hg_cons : Llist = g :: Llist.tail := (List.cons_head_tail hne_nil).symm
      have hseq' : IsNbwSeqFrom Γ u (g :: Llist.tail) := hg_cons ▸ hLseq
      have hseq_rev : IsNbwSeqFrom Γ (Γ.tgt e.1) (Γ.rev e.1 :: Llist) := by
        have htmp : IsNbwSeqFrom Γ (Γ.tgt e.1) (Γ.rev e.1 :: g :: Llist.tail) := by
          simp only [IsNbwSeqFrom, List.isChain_cons_cons]
          refine ⟨Γ.src_rev e.1, ⟨?_, ?_⟩, hseq'.2⟩
          · rw [Γ.tgt_rev, e.2.1, hseq'.1]
          · intro hge
            have hmem : e.1 ∈ ({x : Γ.E | Llist.head? = some x} : Set Γ.E) := by
              refine (congrArg (fun tl => e.1 ∈ ({x : Γ.E | tl.head? = some x} : Set Γ.E))
                hg_cons.symm).mp ?_
              simp only [List.head?_cons, Set.mem_ofPred_eq, Option.some.injEq]
              exact hge.trans (Γ.rev_rev e.1)
            exact e.2.2 hmem
        exact (congrArg (fun tl => IsNbwSeqFrom Γ (Γ.tgt e.1) (Γ.rev e.1 :: tl))
          hg_cons.symm).mp htmp
      exact ⟨(e.1, Γ.rev e.1 :: Llist), e.2.1,
        by rw [List.length_cons, hLlen]; omega,
        hseq_rev,
        by rw [endVertexFrom_cons, Γ.tgt_rev, e.2.1]; exact hLend⟩
  left_inv := fun p => by
    let f := p.1.2.head (List.ne_nil_of_length_pos (by omega))
    have hp2 : p.1.2 = f :: p.1.2.tail := (List.cons_head_tail _).symm
    dsimp only
    split_ifs with h
    · have hf : f = Γ.rev p.1.1 := h
      dsimp only
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact (congrArg (· :: p.1.2.tail) hf.symm).trans hp2.symm
    · exact Subtype.ext rfl
  right_inv := by
    rintro (⟨L, hlen, hseq, hend⟩ | ⟨L, e⟩)
    · cases L with
      | nil => simp at hlen
      | cons e es =>
        cases es with
        | nil => simp at hlen; omega
        | cons f fs =>
          simp only [IsNbwSeqFrom, List.isChain_cons_cons] at hseq
          dsimp only
          split_ifs with h
          · exact absurd h hseq.2.1.2
          · exact congrArg Sum.inl (Subtype.ext rfl)
    · dsimp only
      split_ifs with h
      · exact congrArg Sum.inr (Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext rfl)))
      · exact absurd rfl h

/-- Two-step recurrence for `2 ≤ r`:
$\sum_w N_1(u, w) N_r(w, v) = N_{r+1}(u, v) + q N_{r-1}(u, v)$. -/
theorem nbwCount_add_one_eq {Γ : SerreGraph} [Fintype Γ.V] {q r : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hr : 2 ≤ r) (u v : Γ.V) :
    ∑ w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ r w v =
      nbwCount Γ (r + 1) u v + q * nbwCount Γ (r - 1) u v := by
  classical
  have : ∀ w, Finite (NbwSeqTo Γ 1 u w) := fun w =>
    (Equiv.finite_iff (nbwEquivSeq Γ 1 u w)).mp (finite_nbw hReg.isLocallyFinite 1 u w)
  have : ∀ w, Finite (NbwSeqTo Γ r w v) := fun w =>
    (Equiv.finite_iff (nbwEquivSeq Γ r w v)).mp (finite_nbw hReg.isLocallyFinite r w v)
  have : ∀ w, Finite (NbwSeqTo Γ 1 u w × NbwSeqTo Γ r w v) := fun _ => inferInstance
  have hsum : ∑ w : Γ.V, nbwCount Γ 1 u w * nbwCount Γ r w v =
      Nat.card (Σ w : Γ.V, NbwSeqTo Γ 1 u w × NbwSeqTo Γ r w v) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [nbwCount, nbwCount, Nat.card_congr (nbwEquivSeq Γ 1 u w),
      Nat.card_congr (nbwEquivSeq Γ r w v), Nat.card_prod]
  rw [hsum, Nat.card_congr (stepPairSeqEquiv Γ r u v),
    Nat.card_congr (stepAddOneEquiv Γ r hr u v)]
  have : Finite (NbwSeqTo Γ (r + 1) u v) :=
    (Equiv.finite_iff (nbwEquivSeq Γ (r + 1) u v)).mp (finite_nbw hReg.isLocallyFinite (r + 1) u v)
  have : Finite (NbwSeqTo Γ (r - 1) u v) :=
    (Equiv.finite_iff (nbwEquivSeq Γ (r - 1) u v)).mp (finite_nbw hReg.isLocallyFinite (r - 1) u v)
  have := Fintype.ofFinite (NbwSeqTo Γ (r - 1) u v)
  have : ∀ L : NbwSeqTo Γ (r - 1) u v,
      Finite (outDarts Γ u \ {x : Γ.E | L.1.head? = some x} : Set Γ.E) :=
    fun _ => ((hReg u).1.sdiff).to_subtype
  rw [Nat.card_sum, nbwCount, Nat.card_congr (nbwEquivSeq Γ (r + 1) u v)]
  congr 1
  rw [Nat.card_sigma]
  have hfib : ∀ L : NbwSeqTo Γ (r - 1) u v,
      Nat.card (outDarts Γ u \ {x : Γ.E | L.1.head? = some x} : Set Γ.E) = q := by
    intro L
    have hne_nil : L.1 ≠ [] :=
      List.ne_nil_of_length_pos (L.2.1.symm ▸ Nat.sub_pos_of_lt hr)
    have hseq := L.2.2.1
    cases hd : L.1 with
    | nil => exact absurd hd hne_nil
    | cons g gs =>
      have hset : ({x : Γ.E | (g :: gs).head? = some x} : Set Γ.E) = {g} := by
        ext x
        simp [eq_comm]
      have hmem : g ∈ outDarts Γ u := by
        rw [hd] at hseq
        exact hseq.1
      rw [hset, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hmem,
        hReg.ncard_outDarts, Nat.add_sub_cancel]
  simp [hfib, nbwCount, Nat.card_congr (nbwEquivSeq Γ (r - 1) u v), mul_comm]

end Enumeration

section RegularTrees

/-- On a Serre tree, there is a unique non-backtracking walk between any two vertices, so
$N_r(u, v) = \mathbf{1}_{r = \mathrm{dist}(u, v)}$. -/
theorem nbwCount_eq_ite_dist_of_isTree {Γ : SerreGraph} (hTree : Γ.IsTree) (r : ℕ) (u v : Γ.V) :
    nbwCount Γ r u v = if r = Γ.dist u v then 1 else 0 := by
  classical
  by_cases hr : r = Γ.dist u v
  · have huniq : Unique (Nbw Γ r u v) :=
      { default := ⟨hTree.reducedPath u v, hTree.reducedPath_isReduced u v,
          (hTree.length_reducedPath_eq_dist u v).trans hr.symm⟩
        uniq := fun γ => Nbw.ext (hTree.eq_reducedPath_of_isReduced γ.isReduced) }
    rw [nbwCount, Nat.card_unique, ite_eq_left_iff.mpr (fun h => absurd hr h)]
  · have hemp : IsEmpty (Nbw Γ r u v) :=
      ⟨fun γ => hr (γ.length.symm.trans
        ((hTree.eq_reducedPath_of_isReduced γ.isReduced) ▸
          hTree.length_reducedPath_eq_dist u v))⟩
    rw [nbwCount, Nat.card_eq_zero.mpr (Or.inl hemp),
      ite_eq_right_iff.mpr (fun h => absurd h hr)]

/-- The sphere of radius `r` centered at `u` in `Γ`:
$S_r(u) = \{v \in V : \mathrm{dist}(u, v) = r\}$. -/
@[expose] def sphere (Γ : SerreGraph) (u : Γ.V) (r : ℕ) : Set Γ.V :=
  {v : Γ.V | Γ.dist u v = r}

/-- Definitional unfolding of `sphere`. -/
theorem sphere_def (Γ : SerreGraph) (u : Γ.V) (r : ℕ) :
    sphere Γ u r = {v : Γ.V | Γ.dist u v = r} := rfl

/-- Membership characterization for `sphere Γ u r`: `v ∈ sphere Γ u r ↔ Γ.dist u v = r`. -/
@[simp] theorem mem_sphere_iff {Γ : SerreGraph} {u v : Γ.V} {r : ℕ} :
    v ∈ sphere Γ u r ↔ Γ.dist u v = r := Iff.rfl

private noncomputable def nbwFromTreeEquivSphere {Γ : SerreGraph} (hTree : Γ.IsTree)
    (u : Γ.V) (r : ℕ) : NbwFrom Γ r u ≃ sphere Γ u r where
  toFun γ := ⟨γ.1, (hTree.isAcyclic.dist_eq_length γ.2.isReduced).trans γ.2.length⟩
  invFun v :=
    ⟨v.1, ⟨hTree.reducedPath u v.1, hTree.reducedPath_isReduced u v.1,
      (hTree.length_reducedPath_eq_dist u v.1).trans v.2⟩⟩
  left_inv γ := Sigma.ext rfl
    (heq_of_eq (Nbw.ext (hTree.eq_reducedPath_of_isReduced γ.2.isReduced).symm))
  right_inv _ := Subtype.ext rfl

/-- On a `(q + 1)`-regular Serre tree, every sphere `sphere Γ u r` is finite. -/
theorem finite_sphere {Γ : SerreGraph} {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (u : Γ.V) (r : ℕ) :
    (sphere Γ u r).Finite := by
  have : Finite (NbwFrom Γ r u) := finite_nbwFrom hReg.isLocallyFinite r u
  have : Finite (sphere Γ u r) :=
    (Equiv.finite_iff (nbwFromTreeEquivSphere hTree u r)).mp inferInstance
  exact Set.toFinite _

/-- On a `(q + 1)`-regular Serre tree, the sphere of radius `r` around any vertex has
cardinality `1` for `r = 0` and `(q + 1) q^{r - 1}` for `r ≥ 1`. -/
theorem ncard_sphere_of_isTree {Γ : SerreGraph} {q : ℕ} (hTree : Γ.IsTree)
    (hReg : IsRegular Γ (q + 1)) (u : Γ.V) (r : ℕ) :
    (sphere Γ u r).ncard = if r = 0 then 1 else (q + 1) * q ^ (r - 1) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (nbwFromTreeEquivSphere hTree u r),
    natCard_nbwFrom_eq hReg r u]

end RegularTrees

end Papers.arxiv_2406_17505
