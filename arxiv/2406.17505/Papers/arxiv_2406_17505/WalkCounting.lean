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
public import TauCeti.Combinatorics.Graph.Serre.Tree

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Combinatorial Walk Counting on Regular Graphs and Trees

Combinatorial results of Section 6.2 of Gong, Li, and Liu,
*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular
graphs* (`arXiv:2406.17505v3`):
- `walkCount`, `walkCount_def`, `walkCount_zero`, `walkCount_succ`.
- Proposition 6.1 (`walkCount_eq_sum_nbwCount`): expressing walk counts in terms of
  non-backtracking walk counts.
- Corollary 6.2 (`walkCount_dist_add_two_mul_of_isTree`): explicit walk counts on regular trees.
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph
open scoped BigOperators

/-! ### Section 6.2: Walk counting on regular graphs and trees -/

section WalkCounting

/-- Number of walks (Serre paths) of length `n` from `u` to `v` in `Γ`. -/
@[expose] noncomputable def walkCount (Γ : SerreGraph) (n : ℕ) (u v : Γ.V) : ℕ :=
  Nat.card {p : Γ.Path u v // p.length = n}

/-- Definitional unfolding of `walkCount`. -/
theorem walkCount_def (Γ : SerreGraph) (n : ℕ) (u v : Γ.V) :
    walkCount Γ n u v = Nat.card {p : Γ.Path u v // p.length = n} := rfl

private theorem path_eq_nil_of_len_zero {Γ : SerreGraph} {u : Γ.V} (p : Γ.Path u u)
    (h : p.length = 0) : p = Quiver.Path.nil := by
  cases p with | nil => rfl | cons _ _ => simp at h

private def pathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Γ.Path u w₂ := hw ▸ p

private theorem pathCastEnd_length {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : (pathCastEnd hw p).length = p.length := by subst hw; rfl

private theorem pathCastEnd_isReduced {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.IsReduced Γ (pathCastEnd hw p) ↔ Path.IsReduced Γ p := by subst hw; rfl

private theorem darts_pathCastEnd {Γ : SerreGraph} {u w₁ w₂ : Γ.V} (hw : w₁ = w₂)
    (p : Γ.Path u w₁) : Path.darts Γ (pathCastEnd hw p) = Path.darts Γ p := by subst hw; rfl

private def IsWalkSeqFrom (Γ : SerreGraph) (u : Γ.V) : List Γ.E → Prop
  | [] => True
  | e :: es => Γ.src e = u ∧ (e :: es).IsChain (fun a b ↦ Γ.tgt a = Γ.src b)

private def walkEndFrom (Γ : SerreGraph) (u : Γ.V) : List Γ.E → Γ.V
  | [] => u
  | e :: es => walkEndFrom Γ (Γ.tgt e) es

private theorem walkEndFrom_append_singleton (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E) (e : Γ.E) :
    walkEndFrom Γ u (L ++ [e]) = Γ.tgt e := by
  induction L generalizing u with | nil => rfl | cons d ds ih => exact ih (Γ.tgt d)

private theorem isWalkSeqFrom_cons_iff {Γ : SerreGraph} {u : Γ.V} {e : Γ.E} {es : List Γ.E} :
    IsWalkSeqFrom Γ u (e :: es) ↔ Γ.src e = u ∧ IsWalkSeqFrom Γ (Γ.tgt e) es := by
  cases es with
  | nil => simp [IsWalkSeqFrom]
  | cons f fs => simp only [IsWalkSeqFrom, List.isChain_cons_cons]; tauto

private theorem isWalkSeqFrom_append_singleton_iff (Γ : SerreGraph) (u : Γ.V)
    (L : List Γ.E) (e : Γ.E) :
    IsWalkSeqFrom Γ u (L ++ [e]) ↔ IsWalkSeqFrom Γ u L ∧ Γ.src e = walkEndFrom Γ u L := by
  induction L generalizing u with
  | nil => simp [IsWalkSeqFrom, walkEndFrom]
  | cons d ds ih =>
    rw [List.cons_append, isWalkSeqFrom_cons_iff, isWalkSeqFrom_cons_iff, walkEndFrom, ih]; tauto

private def walkPathOfSeq (Γ : SerreGraph) (u : Γ.V) :
    (L : List Γ.E) → IsWalkSeqFrom Γ u L → Γ.Path u (walkEndFrom Γ u L)
  | [], _ => Quiver.Path.nil
  | e :: es, h =>
    have hc := isWalkSeqFrom_cons_iff.mp h
    (Quiver.Hom.toPath (⟨e, hc.1, rfl⟩ : u ⟶ Γ.tgt e)).comp
      (walkPathOfSeq Γ (Γ.tgt e) es hc.2)

private theorem darts_walkPathOfSeq (Γ : SerreGraph) (u : Γ.V) (L : List Γ.E)
    (h : IsWalkSeqFrom Γ u L) : Path.darts Γ (walkPathOfSeq Γ u L h) = L := by
  induction L generalizing u with
  | nil => exact Path.darts_nil Γ u
  | cons e es ih =>
    simp only [walkPathOfSeq, walkEndFrom]
    rw [Path.darts_comp, Path.darts_toPath, ih, List.singleton_append]

private theorem isWalkSeqFrom_darts {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v) :
    IsWalkSeqFrom Γ u (Path.darts Γ p) ∧ walkEndFrom Γ u (Path.darts Γ p) = v := by
  induction p with
  | nil => rw [Path.darts_nil]; exact ⟨trivial, rfl⟩
  | @cons w v p e ih =>
    rw [Path.darts_cons, walkEndFrom_append_singleton]
    exact ⟨(isWalkSeqFrom_append_singleton_iff Γ u (Path.darts Γ p) e.1).mpr
      ⟨ih.1, e.2.1.trans ih.2.symm⟩, e.2.2⟩

private abbrev WalkSeqTo (Γ : SerreGraph) (n : ℕ) (u v : Γ.V) : Type _ :=
  {L : List Γ.E // L.length = n ∧ IsWalkSeqFrom Γ u L ∧ walkEndFrom Γ u L = v}

private def pathEquivWalkSeq (Γ : SerreGraph) (n : ℕ) (u v : Γ.V) :
    {p : Γ.Path u v // p.length = n} ≃ WalkSeqTo Γ n u v where
  toFun p := ⟨Path.darts Γ p.1, (Path.length_darts Γ p.1).trans p.2, isWalkSeqFrom_darts p.1⟩
  invFun L := ⟨pathCastEnd L.2.2.2 (walkPathOfSeq Γ u L.1 L.2.2.1),
    (pathCastEnd_length L.2.2.2 _).trans (by rw [← Path.length_darts, darts_walkPathOfSeq, L.2.1])⟩
  left_inv p := Subtype.ext (path_eq_of_darts_eq
    ((darts_pathCastEnd _ _).trans (darts_walkPathOfSeq Γ u (Path.darts Γ p.1) _)))
  right_inv L := Subtype.ext ((darts_pathCastEnd _ _).trans (darts_walkPathOfSeq Γ u L.1 L.2.2.1))

private def walkSeqSuccEquiv (Γ : SerreGraph) (n : ℕ) (u v : Γ.V) :
    WalkSeqTo Γ (n + 1) u v ≃ Σ e : outDarts Γ u, WalkSeqTo Γ n (Γ.tgt e.1) v where
  toFun
    | ⟨[], hlen, _, _⟩ => by simp only [List.length_nil] at hlen; omega
    | ⟨e :: es, hlen, hseq, hend⟩ =>
      have hc := isWalkSeqFrom_cons_iff.mp hseq
      ⟨⟨e, hc.1⟩, ⟨es, by simpa using hlen, hc.2, hend⟩⟩
  invFun
    | ⟨e, ⟨L, hlen, hseq, hend⟩⟩ =>
      ⟨e.1 :: L, by simp [hlen], isWalkSeqFrom_cons_iff.mpr ⟨e.2, hseq⟩, hend⟩
  left_inv := by
    rintro ⟨_ | ⟨_, _⟩, hlen, _, _⟩
    · simp only [List.length_nil] at hlen; omega
    · rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩; rfl

private abbrev NbwListTo (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) : Type _ :=
  {L : List Γ.E // L.length = r ∧ IsWalkSeqFrom Γ u L ∧
    L.IsChain (fun a b ↦ b ≠ Γ.rev a) ∧ walkEndFrom Γ u L = v}

private def nbwEquivNbwWalkSeq (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    Nbw Γ r u v ≃ NbwListTo Γ r u v where
  toFun γ := ⟨γ.darts, γ.length_darts, (isWalkSeqFrom_darts γ.path).1,
    (Path.isReduced_iff_isChain Γ γ.path).mp γ.isReduced, (isWalkSeqFrom_darts γ.path).2⟩
  invFun L := ⟨pathCastEnd L.2.2.2.2 (walkPathOfSeq Γ u L.1 L.2.2.1),
    (pathCastEnd_isReduced L.2.2.2.2 _).mpr
      (by rw [Path.isReduced_iff_isChain, darts_walkPathOfSeq]; exact L.2.2.2.1),
    (pathCastEnd_length L.2.2.2.2 _).trans
      (by rw [← Path.length_darts, darts_walkPathOfSeq, L.2.1])⟩
  left_inv γ := Nbw.ext_darts ((darts_pathCastEnd _ _).trans (darts_walkPathOfSeq Γ u γ.darts _))
  right_inv L := Subtype.ext ((darts_pathCastEnd _ _).trans (darts_walkPathOfSeq Γ u L.1 L.2.2.1))

private noncomputable def nbwListSuccOneEquiv (Γ : SerreGraph) (u v : Γ.V) :
    (Σ e : outDarts Γ u, NbwListTo Γ 1 (Γ.tgt e.1) v) ≃
      NbwListTo Γ 2 u v ⊕ (outDarts Γ u × PLift (u = v)) where
  toFun := by
    classical
    rintro ⟨e, ⟨_ | ⟨f, fs⟩, hlen, hseq, _, hend⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · obtain rfl : fs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      by_cases hrev : f = Γ.rev e.1
      · exact Sum.inr ⟨e, ⟨e.2.symm.trans ((Γ.tgt_rev e.1).symm.trans
          ((congrArg Γ.tgt hrev.symm).trans hend))⟩⟩
      · exact Sum.inl ⟨[e.1, f], rfl, isWalkSeqFrom_cons_iff.mpr ⟨e.2, hseq⟩,
          List.isChain_cons_cons.mpr ⟨hrev, List.isChain_singleton _⟩, hend⟩
  invFun
    | Sum.inl ⟨L, hlen, hseq, _, hend⟩ => by
      rcases L with _ | ⟨e, _ | ⟨f, fs⟩⟩
      · simp only [List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · obtain rfl : fs = [] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hlen; omega)
        have hc := isWalkSeqFrom_cons_iff.mp hseq
        exact ⟨⟨e, hc.1⟩, ⟨[f], rfl, hc.2, List.isChain_singleton _, hend⟩⟩
    | Sum.inr ⟨e, huv⟩ =>
      ⟨e, ⟨[Γ.rev e.1], rfl, ⟨Γ.src_rev e.1, List.isChain_singleton _⟩,
        List.isChain_singleton _, (Γ.tgt_rev e.1).trans (e.2.trans huv.down)⟩⟩
  left_inv := by
    rintro ⟨e, ⟨_ | ⟨f, fs⟩, hlen, _, _, _⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · obtain rfl : fs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      dsimp only; split_ifs with hrev
      · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [hrev])))
      · rfl
  right_inv := by
    rintro (⟨L, hlen, _, hred, _⟩ | ⟨e, huv⟩)
    · rcases L with _ | ⟨e, _ | ⟨f, fs⟩⟩
      · simp only [List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · obtain rfl : fs = [] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hlen; omega)
        simp only [List.isChain_cons_cons] at hred
        dsimp only; rw [dite_eq_right hred.1]
    · dsimp only; rw [dite_eq_left rfl]

private noncomputable def nbwListSuccGeTwoEquiv (Γ : SerreGraph) (r : ℕ) (hr : 2 ≤ r) (u v : Γ.V) :
    (Σ e : outDarts Γ u, NbwListTo Γ r (Γ.tgt e.1) v) ≃
      NbwListTo Γ (r + 1) u v ⊕
        Σ L : NbwListTo Γ (r - 1) u v,
          (outDarts Γ u \ {x : Γ.E | L.1.head? = some x} : Set Γ.E) where
  toFun := by
    classical
    rintro ⟨e, ⟨_ | ⟨f, fs⟩, hlen, hseq, hred, hend⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · by_cases hrev : f = Γ.rev e.1
      · have hfs_len : fs.length = r - 1 := by simp only [List.length_cons] at hlen; omega
        let Lsub : NbwListTo Γ (r - 1) u v :=
          ⟨fs, hfs_len,
            by have hc := (isWalkSeqFrom_cons_iff.mp hseq).2; rwa [hrev, Γ.tgt_rev, e.2] at hc,
            by cases fs with
              | nil => exact List.isChain_nil
              | cons _ _ => exact (List.isChain_cons_cons.mp hred).2,
            by rwa [walkEndFrom, hrev, Γ.tgt_rev, e.2] at hend⟩
        have hne : e.1 ∉ ({x : Γ.E | Lsub.1.head? = some x} : Set Γ.E) := by
          cases hfs : fs with
          | nil => simp [hfs] at hfs_len; omega
          | cons g gs =>
            simp only [Lsub, hfs, List.head?_cons, Set.mem_ofPred_eq, Option.some.injEq]
            rw [hfs, List.isChain_cons_cons] at hred
            intro heq_g; apply hred.1; rw [hrev, Γ.rev_rev, heq_g]
        exact Sum.inr ⟨Lsub, ⟨e.1, e.2, hne⟩⟩
      · exact Sum.inl ⟨e.1 :: f :: fs, by simp [hlen], isWalkSeqFrom_cons_iff.mpr ⟨e.2, hseq⟩,
          List.isChain_cons_cons.mpr ⟨hrev, hred⟩, hend⟩
  invFun
    | Sum.inl ⟨L, hlen, hseq, hred, hend⟩ => by
      rcases L with _ | ⟨e, _ | ⟨f, fs⟩⟩
      · simp only [List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · have hc := isWalkSeqFrom_cons_iff.mp hseq
        exact ⟨⟨e, hc.1⟩, ⟨f :: fs, by simp only [List.length_cons] at hlen ⊢; omega, hc.2,
          (List.isChain_cons_cons.mp hred).2, hend⟩⟩
    | Sum.inr ⟨⟨L, hlen, hseq, hred, hend⟩, e⟩ => by
      rcases L with _ | ⟨g, gs⟩
      · simp only [List.length_nil] at hlen; omega
      · refine ⟨⟨e.1, e.2.1⟩, ⟨Γ.rev e.1 :: g :: gs,
          by simp only [List.length_cons] at hlen ⊢; omega,
          isWalkSeqFrom_cons_iff.mpr ⟨Γ.src_rev e.1, by rw [Γ.tgt_rev, e.2.1]; exact hseq⟩,
          List.isChain_cons_cons.mpr ⟨fun hge ↦ e.2.2 ?_, hred⟩,
          by rw [walkEndFrom, Γ.tgt_rev, e.2.1]; exact hend⟩⟩
        simp only [List.head?_cons, Set.mem_ofPred_eq, Option.some.injEq]
        exact hge.trans (Γ.rev_rev e.1)
  left_inv := by
    rintro ⟨e, ⟨_ | ⟨f, fs⟩, hlen, _, _, _⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · dsimp only; split_ifs with hrev
      · rcases fs with _ | ⟨g, gs⟩
        · simp only [List.length_cons, List.length_nil] at hlen; omega
        · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [hrev])))
      · rfl
  right_inv := by
    rintro (⟨L, hlen, _, hred, _⟩ | ⟨⟨L, hlen, _, _, _⟩, e⟩)
    · rcases L with _ | ⟨e, _ | ⟨f, fs⟩⟩
      · simp only [List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.isChain_cons_cons] at hred; dsimp only; rw [dite_eq_right hred.1]
    · rcases L with _ | ⟨g, gs⟩
      · simp only [List.length_nil] at hlen; omega
      · dsimp only; rw [dite_eq_left rfl]

/-- Base case: there is `1` walk of length `0` from `u` to `v` if `u = v`, and `0` otherwise. -/
theorem walkCount_zero (Γ : SerreGraph) [DecidableEq Γ.V] (u v : Γ.V) :
    walkCount Γ 0 u v = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    have : Unique {p : Γ.Path u u // p.length = 0} :=
      { default := ⟨Quiver.Path.nil, rfl⟩
        uniq := fun p ↦ Subtype.ext (path_eq_nil_of_len_zero p.1 p.2) }
    rw [walkCount, Nat.card_unique, ite_eq_left rfl]
  · have hemp : IsEmpty {p : Γ.Path u v // p.length = 0} :=
      ⟨fun p ↦ huv (p.1.eq_of_length_zero p.2)⟩
    rw [walkCount, Nat.card_eq_zero.mpr (Or.inl hemp), ite_eq_right huv]

private theorem finite_walkSeqTo (Γ : SerreGraph) (hΓ : IsLocallyFinite Γ) (n : ℕ)
    (u v : Γ.V) : Finite (WalkSeqTo Γ n u v) := by
  induction n generalizing u with
  | zero =>
    by_cases huv : u = v
    · subst huv
      have : Unique (WalkSeqTo Γ 0 u u) :=
        { default := ⟨[], rfl, trivial, rfl⟩,
          uniq := fun L ↦ Subtype.ext (List.eq_nil_of_length_eq_zero L.2.1) }
      infer_instance
    · have : IsEmpty (WalkSeqTo Γ 0 u v) :=
        ⟨fun L ↦ huv (by have h := L.2.2.2; rw [List.eq_nil_of_length_eq_zero L.2.1] at h; exact h)⟩
      infer_instance
  | succ n ih =>
    rw [Equiv.finite_iff (walkSeqSuccEquiv Γ n u v)]
    have : Finite (outDarts Γ u) := (hΓ u).to_subtype
    have : ∀ e : outDarts Γ u, Finite (WalkSeqTo Γ n (Γ.tgt e.1) v) := fun e ↦ ih (Γ.tgt e.1)
    infer_instance

private theorem finite_nbwListTo {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ) (r : ℕ) (u v : Γ.V) :
    Finite (NbwListTo Γ r u v) :=
  (Equiv.finite_iff (nbwEquivNbwWalkSeq Γ r u v)).mp (finite_nbw hΓ r u v)

private theorem card_sigma_outDarts {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ) (u : Γ.V)
    (s : Finset Γ.E) (hs : ∀ e, e ∈ s ↔ e ∈ outDarts Γ u)
    {α : Γ.E → Type*} (hfin : ∀ e : outDarts Γ u, Finite (α e.1)) :
    Nat.card (Σ e : outDarts Γ u, α e.1) = ∑ e ∈ s, Nat.card (α e) := by
  classical
  have : Finite (outDarts Γ u) := (hΓ u).to_subtype
  let _ : Fintype (outDarts Γ u) := Fintype.ofFinite _
  rw [Nat.card_sigma, ← Finset.sum_coe_sort s (fun e ↦ Nat.card (α e))]
  refine Finset.sum_nbij' (fun e : outDarts Γ u ↦ (⟨e.1, (hs e.1).mpr e.2⟩ : s))
    (fun e : s ↦ ⟨e.1, (hs e.1).mp e.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl)
    (fun _ _ ↦ rfl)

/-- One-step recurrence for walk counts on a locally finite Serre graph. -/
theorem walkCount_succ {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ) (n : ℕ) (u v : Γ.V) :
    walkCount Γ (n + 1) u v = ∑ e ∈ (hΓ u).toFinset, walkCount Γ n (Γ.tgt e) v := by
  rw [walkCount, Nat.card_congr (pathEquivWalkSeq Γ (n + 1) u v),
    Nat.card_congr (walkSeqSuccEquiv Γ n u v)]
  simp_rw [walkCount, Nat.card_congr (pathEquivWalkSeq Γ n _ v)]
  exact card_sigma_outDarts (α := fun e ↦ WalkSeqTo Γ n (Γ.tgt e) v) hΓ u (hΓ u).toFinset
    (fun _ ↦ (hΓ u).mem_toFinset) (fun e ↦ finite_walkSeqTo Γ hΓ n (Γ.tgt e.1) v)

private theorem nbwCount_eq_card (Γ : SerreGraph) (r : ℕ) (u v : Γ.V) :
    nbwCount Γ r u v = Nat.card (Nbw Γ r u v) := rfl

private theorem sum_outDarts_nbwCount_eq_card_sigma {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ)
    (r : ℕ) (u v : Γ.V) :
    ∑ e ∈ (hΓ u).toFinset, nbwCount Γ r (Γ.tgt e) v =
      Nat.card (Σ e : outDarts Γ u, NbwListTo Γ r (Γ.tgt e.1) v) := by
  simp_rw [nbwCount_eq_card, Nat.card_congr (nbwEquivNbwWalkSeq Γ r _ v)]
  exact (card_sigma_outDarts (α := fun e ↦ NbwListTo Γ r (Γ.tgt e) v) hΓ u (hΓ u).toFinset
    (fun _ ↦ (hΓ u).mem_toFinset) (fun e ↦ finite_nbwListTo hΓ r (Γ.tgt e.1) v)).symm

private theorem sum_outDarts_nbwCount_zero {Γ : SerreGraph} (hΓ : IsLocallyFinite Γ)
    (u v : Γ.V) :
    ∑ e ∈ (hΓ u).toFinset, nbwCount Γ 0 (Γ.tgt e) v = nbwCount Γ 1 u v := by
  classical
  simp_rw [nbwCount_zero, nbwCount_one]
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1; ext e; simp [mem_outDarts_iff]

private theorem sum_outDarts_nbwCount_one {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u v : Γ.V) :
    ∑ e ∈ (hReg.isLocallyFinite u).toFinset, nbwCount Γ 1 (Γ.tgt e) v =
      nbwCount Γ 2 u v + (q + 1) * nbwCount Γ 0 u v := by
  classical
  have : Finite (outDarts Γ u) := (hReg.isLocallyFinite u).to_subtype
  have : ∀ e : outDarts Γ u, Finite (NbwListTo Γ 1 (Γ.tgt e.1) v) :=
    fun e ↦ finite_nbwListTo hReg.isLocallyFinite 1 (Γ.tgt e.1) v
  have : Finite (NbwListTo Γ 2 u v) := finite_nbwListTo hReg.isLocallyFinite 2 u v
  rw [sum_outDarts_nbwCount_eq_card_sigma hReg.isLocallyFinite,
    Nat.card_congr (nbwListSuccOneEquiv Γ u v), Nat.card_sum,
    nbwCount_eq_card, Nat.card_congr (nbwEquivNbwWalkSeq Γ 2 u v), nbwCount_zero, Nat.card_prod]
  congr 1
  by_cases huv : u = v
  · subst huv; rw [Nat.card_coe_set_eq, hReg.ncard_outDarts]; simp
  · have hemp : IsEmpty (PLift (u = v)) := ⟨fun h ↦ huv h.down⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]; simp [huv]

private theorem sum_outDarts_nbwCount_ge_two {Γ : SerreGraph} {q r : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hr : 2 ≤ r) (u v : Γ.V) :
    ∑ e ∈ (hReg.isLocallyFinite u).toFinset, nbwCount Γ r (Γ.tgt e) v =
      nbwCount Γ (r + 1) u v + q * nbwCount Γ (r - 1) u v := by
  classical
  have : Finite (outDarts Γ u) := (hReg.isLocallyFinite u).to_subtype
  have : ∀ e : outDarts Γ u, Finite (NbwListTo Γ r (Γ.tgt e.1) v) :=
    fun e ↦ finite_nbwListTo hReg.isLocallyFinite r (Γ.tgt e.1) v
  have : Finite (NbwListTo Γ (r + 1) u v) := finite_nbwListTo hReg.isLocallyFinite (r + 1) u v
  have : Finite (NbwListTo Γ (r - 1) u v) := finite_nbwListTo hReg.isLocallyFinite (r - 1) u v
  let _ : Fintype (NbwListTo Γ (r - 1) u v) := Fintype.ofFinite _
  have : ∀ L : NbwListTo Γ (r - 1) u v,
      Finite (outDarts Γ u \ {x : Γ.E | L.1.head? = some x} : Set Γ.E) :=
    fun _ ↦ ((hReg u).1.sdiff).to_subtype
  rw [sum_outDarts_nbwCount_eq_card_sigma hReg.isLocallyFinite,
    Nat.card_congr (nbwListSuccGeTwoEquiv Γ r hr u v), Nat.card_sum, Nat.card_sigma,
    nbwCount_eq_card, Nat.card_congr (nbwEquivNbwWalkSeq Γ (r + 1) u v)]
  congr 1
  have hfib : ∀ L : NbwListTo Γ (r - 1) u v,
      Nat.card (outDarts Γ u \ {x : Γ.E | L.1.head? = some x} : Set Γ.E) = q := by
    rintro ⟨_ | ⟨g, gs⟩, hlen, hseq, _, _⟩
    · simp only [List.length_nil] at hlen; omega
    · have hset : ({x : Γ.E | (g :: gs).head? = some x} : Set Γ.E) = {g} := by ext x; simp [eq_comm]
      rw [hset, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hseq.1,
        hReg.ncard_outDarts, Nat.add_sub_cancel]
  simp [hfib, nbwCount_eq_card, Nat.card_congr (nbwEquivNbwWalkSeq Γ (r - 1) u v), mul_comm]

private def binomDiff (n m : ℕ) : ℤ :=
  (Nat.choose n m : ℤ) - (if m = 0 then 0 else Nat.choose n (m - 1))

private def walkNbwCoeff (q n k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (k + 1), binomDiff n m * (q : ℤ) ^ m

private lemma binomDiff_succ (n m : ℕ) :
    binomDiff (n + 1) m = binomDiff n m + (if m = 0 then 0 else binomDiff n (m - 1)) := by
  rcases m with _ | _ | m <;> simp [binomDiff, Nat.choose_succ_succ]; ring

private lemma walkNbwCoeff_zero (q n : ℕ) : walkNbwCoeff q n 0 = 1 := by
  simp [walkNbwCoeff, binomDiff]

private lemma walkNbwCoeff_succ_k (q n k : ℕ) :
    walkNbwCoeff q (n + 1) (k + 1) =
      walkNbwCoeff q n (k + 1) + (q : ℤ) * walkNbwCoeff q n k := by
  simp only [walkNbwCoeff, Finset.sum_range_succ', binomDiff_succ, add_mul,
    Finset.sum_add_distrib, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [mul_add, Finset.mul_sum, add_zero]
  congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_) (by ring)
  rw [pow_succ]; ring

private lemma walkNbwCoeff_odd_top (q j : ℕ) :
    walkNbwCoeff q (2 * j + 2) (j + 1) = ((q : ℤ) + 1) * walkNbwCoeff q (2 * j + 1) j := by
  rw [walkNbwCoeff_succ_k]
  have htop : walkNbwCoeff q (2 * j + 1) (j + 1) = walkNbwCoeff q (2 * j + 1) j := by
    rw [walkNbwCoeff, Finset.sum_range_succ, walkNbwCoeff]
    have hzero : binomDiff (2 * j + 1) (j + 1) = 0 := by
      simp only [binomDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have h : (j + (j + 1)).choose j = (j + (j + 1)).choose (j + 1) := Nat.choose_symm_add
      rw [show j + (j + 1) = 2 * j + 1 by omega] at h; rw [← h, sub_self]
    rw [hzero, zero_mul, add_zero]
  rw [htop]; ring

private lemma sum_range_walkNbwCoeff_mul_sum_outDarts {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u v : Γ.V) (n j : ℕ) (hj : 2 * j ≤ n) :
    ∑ k ∈ Finset.range j,
      walkNbwCoeff q n k * (∑ e ∈ (hReg.isLocallyFinite u).toFinset,
        nbwCount Γ (n - 2 * k) (Γ.tgt e) v : ℕ) =
    (∑ k ∈ Finset.range j, walkNbwCoeff q n k * (nbwCount Γ (n + 1 - 2 * k) u v : ℤ)) +
      ∑ k ∈ Finset.range j,
        (q : ℤ) * walkNbwCoeff q n k * (nbwCount Γ (n + 1 - 2 * (k + 1)) u v : ℤ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [sum_outDarts_nbwCount_ge_two hReg (by omega), Nat.cast_add, Nat.cast_mul,
    show n - 2 * k + 1 = n + 1 - 2 * k by omega,
    show n - 2 * k - 1 = n + 1 - 2 * (k + 1) by omega]
  ring

private lemma sum_range_walkNbwCoeff_succ (Γ : SerreGraph) (q n j : ℕ) (u v : Γ.V) :
    (∑ k ∈ Finset.range (j + 1),
      walkNbwCoeff q (n + 1) k * (nbwCount Γ (n + 1 - 2 * k) u v : ℤ)) =
    walkNbwCoeff q n 0 * (nbwCount Γ (n + 1) u v : ℤ) +
      (∑ k ∈ Finset.range j,
        walkNbwCoeff q n (k + 1) * (nbwCount Γ (n + 1 - 2 * (k + 1)) u v : ℤ)) +
      ∑ k ∈ Finset.range j,
        (q : ℤ) * walkNbwCoeff q n k * (nbwCount Γ (n + 1 - 2 * (k + 1)) u v : ℤ) := by
  rw [Finset.sum_range_succ' (fun k ↦ walkNbwCoeff q (n + 1) k *
    (nbwCount Γ (n + 1 - 2 * k) u v : ℤ)) j]
  simp_rw [walkNbwCoeff_succ_k, add_mul, Finset.sum_add_distrib]
  rw [show walkNbwCoeff q (n + 1) 0 = walkNbwCoeff q n 0 by simp [walkNbwCoeff_zero],
    Nat.mul_zero, Nat.sub_zero]
  ring

private lemma sum_range_shift_head {q n j : ℕ} (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range j, walkNbwCoeff q n k * f (n + 1 - 2 * k)) +
      walkNbwCoeff q n j * f (n + 1 - 2 * j) =
    walkNbwCoeff q n 0 * f (n + 1) +
      ∑ k ∈ Finset.range j, walkNbwCoeff q n (k + 1) * f (n + 1 - 2 * (k + 1)) := by
  rw [← Finset.sum_range_succ, Finset.sum_range_succ']
  simp [add_comm]

/-- **Proposition 6.1**: on a `(q + 1)`-regular Serre graph, the number of walks of length `n`
from `u` to `v` decomposes in terms of non-backtracking walk counts `nbwCount` as
$$W_n(u, v; \Gamma) = \sum_{k=0}^{\lfloor n/2 \rfloor}
\left(\sum_{m=0}^k \left(\binom{n}{m} - \binom{n}{m-1}\right) q^m\right)
N_{n - 2k}(u, v; \Gamma).$$ -/
theorem walkCount_eq_sum_nbwCount {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (n : ℕ) (u v : Γ.V) :
    (walkCount Γ n u v : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ m ∈ Finset.range (k + 1),
          ((Nat.choose n m : ℤ) - (if m = 0 then 0 else Nat.choose n (m - 1))) *
            (q : ℤ) ^ m) *
        (nbwCount Γ (n - 2 * k) u v : ℤ) := by
  classical
  change (walkCount Γ n u v : ℤ) =
    ∑ k ∈ Finset.range (n / 2 + 1), walkNbwCoeff q n k * (nbwCount Γ (n - 2 * k) u v : ℤ)
  induction n generalizing u with
  | zero => simp [walkCount_zero, nbwCount_zero, walkNbwCoeff_zero]
  | succ n ih =>
    rw [walkCount_succ hReg.isLocallyFinite, Nat.cast_sum]
    simp_rw [ih]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Nat.cast_sum]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show (j + j) / 2 = j by omega, show (j + j + 1) / 2 = j by omega,
        Finset.sum_range_succ, sum_range_walkNbwCoeff_succ,
        show j + j - 2 * j = 0 by omega, sum_outDarts_nbwCount_zero hReg.isLocallyFinite,
        sum_range_walkNbwCoeff_mul_sum_outDarts hReg u v (j + j) j (by omega)]
      have hsh :=
        sum_range_shift_head (q := q) (n := j + j) (j := j) (fun m ↦ (nbwCount Γ m u v : ℤ))
      rw [show j + j + 1 - 2 * j = 1 by omega] at hsh
      have h1 :
          (∑ k ∈ Finset.range j, walkNbwCoeff q (j + j) k *
              (nbwCount Γ (j + j + 1 - 2 * k) u v : ℤ)) +
            (∑ k ∈ Finset.range j, (q : ℤ) * walkNbwCoeff q (j + j) k *
              (nbwCount Γ (j + j + 1 - 2 * (k + 1)) u v : ℤ)) +
            walkNbwCoeff q (j + j) j * (nbwCount Γ 1 u v : ℤ) =
          (walkNbwCoeff q (j + j) 0 * (nbwCount Γ (j + j + 1) u v : ℤ) +
            ∑ k ∈ Finset.range j, walkNbwCoeff q (j + j) (k + 1) *
              (nbwCount Γ (j + j + 1 - 2 * (k + 1)) u v : ℤ)) +
            ∑ k ∈ Finset.range j, (q : ℤ) * walkNbwCoeff q (j + j) k *
              (nbwCount Γ (j + j + 1 - 2 * (k + 1)) u v : ℤ) := by
        rw [← hsh]; ring
      simpa [add_assoc] using h1
    · rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
        Finset.sum_range_succ, show 2 * j + 1 - 2 * j = 1 by omega,
        sum_outDarts_nbwCount_one hReg, Nat.cast_add, Nat.cast_mul,
        sum_range_walkNbwCoeff_mul_sum_outDarts hReg u v (2 * j + 1) j (by omega),
        Finset.sum_range_succ _ (j + 1), sum_range_walkNbwCoeff_succ,
        show 2 * j + 1 + 1 - 2 * (j + 1) = 0 by omega,
        show walkNbwCoeff q (2 * j + 1 + 1) (j + 1) =
          ((q : ℤ) + 1) * walkNbwCoeff q (2 * j + 1) j by
            simpa [Nat.add_assoc] using walkNbwCoeff_odd_top q j]
      simp only [Nat.cast_add, Nat.cast_one]
      have hsh :=
        sum_range_shift_head (q := q) (n := 2 * j + 1) (j := j) (fun m ↦ (nbwCount Γ m u v : ℤ))
      rw [show 2 * j + 1 + 1 - 2 * j = 2 by omega] at hsh
      have h2 :
          (∑ k ∈ Finset.range j, walkNbwCoeff q (2 * j + 1) k *
              (nbwCount Γ (2 * j + 1 + 1 - 2 * k) u v : ℤ)) +
            (∑ k ∈ Finset.range j, (q : ℤ) * walkNbwCoeff q (2 * j + 1) k *
              (nbwCount Γ (2 * j + 1 + 1 - 2 * (k + 1)) u v : ℤ)) +
            walkNbwCoeff q (2 * j + 1) j *
              ((nbwCount Γ 2 u v : ℤ) + ((q : ℤ) + 1) * (nbwCount Γ 0 u v : ℤ)) =
          (walkNbwCoeff q (2 * j + 1) 0 * (nbwCount Γ (2 * j + 1 + 1) u v : ℤ) +
            ∑ k ∈ Finset.range j, walkNbwCoeff q (2 * j + 1) (k + 1) *
              (nbwCount Γ (2 * j + 1 + 1 - 2 * (k + 1)) u v : ℤ)) +
            ∑ k ∈ Finset.range j, (q : ℤ) * walkNbwCoeff q (2 * j + 1) k *
              (nbwCount Γ (2 * j + 1 + 1 - 2 * (k + 1)) u v : ℤ) +
            ((q : ℤ) + 1) * walkNbwCoeff q (2 * j + 1) j * (nbwCount Γ 0 u v : ℤ) := by
        calc
          _ = ((∑ k ∈ Finset.range j, walkNbwCoeff q (2 * j + 1) k *
                (nbwCount Γ (2 * j + 1 + 1 - 2 * k) u v : ℤ)) +
              walkNbwCoeff q (2 * j + 1) j * (nbwCount Γ 2 u v : ℤ)) +
              ∑ k ∈ Finset.range j, (q : ℤ) * walkNbwCoeff q (2 * j + 1) k *
                (nbwCount Γ (2 * j + 1 + 1 - 2 * (k + 1)) u v : ℤ) +
              ((q : ℤ) + 1) * walkNbwCoeff q (2 * j + 1) j * (nbwCount Γ 0 u v : ℤ) := by ring
          _ = _ := by rw [hsh]
      simpa [add_assoc] using h2

/-- **Corollary 6.2**: on a `(q + 1)`-regular Serre tree, for `d = Γ.dist u v` and `k : ℕ`,
$$W_{d + 2k}(u, v; \mathbb{T}_q) = \sum_{m=0}^k
\left(\binom{d + 2k}{m} - \binom{d + 2k}{m-1}\right) q^m.$$ -/
theorem walkCount_dist_add_two_mul_of_isTree {Γ : SerreGraph} (hTree : Γ.IsTree) {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (u v : Γ.V) (k : ℕ) :
    (walkCount Γ (Γ.dist u v + 2 * k) u v : ℤ) =
      ∑ m ∈ Finset.range (k + 1),
        ((Nat.choose (Γ.dist u v + 2 * k) m : ℤ) -
          (if m = 0 then 0 else Nat.choose (Γ.dist u v + 2 * k) (m - 1))) *
        (q : ℤ) ^ m := by
  rw [walkCount_eq_sum_nbwCount hReg]; simp_rw [nbwCount_eq_ite_dist_of_isTree hTree]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj _; rw [Finset.mem_range] at hj
    simp [show Γ.dist u v + 2 * k - 2 * j ≠ Γ.dist u v by omega]
  · exact fun hk ↦ absurd (Finset.mem_range.mpr (by omega)) hk

end WalkCounting

end Papers.arxiv_2406_17505
