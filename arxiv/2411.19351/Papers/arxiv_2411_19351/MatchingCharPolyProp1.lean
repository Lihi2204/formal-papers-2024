module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.MatchingArrangement
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomial of the Matching Arrangement of a Cycle Graph (`§2`, Prop. 1)

Formalization of Proposition 1 from Section 2 of Bolotnikov and Irmatov, *"On the matching
arrangement of a graph, improper weight function problem and its application"* (`arXiv:2411.19351`):
- For an even cycle `cycleGraph n` (`3 ≤ n`, `Even n`),
  `χ_{MA(C_n)}(x) = (x - 1) * (x - n) ^ (n - 1)`.
- For an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`),
  `χ_{MA(C_n)}(x) = (x - (n - 1)) * ∏ r ∈ range (n - 1), (x - (2 * r + 1))`.

## Main declarations

- `cycleEdgeIdx`, `cycleEdgeIdx_symm_apply`, `cycleEdgeIdx_mk`: canonical clockwise edge
  indexing of `cycleGraph n` (`3 ≤ n`) matching Figure 1 (`even_graph.eps`).
- `cycleNormalOp`, `prefixNormalVec`, `prefixAltAffine`: the invertible alternating-bidiagonal
  linear operator `W` from Section 2 and the induced affine equivalence on
  `EuclideanSpace ℝ (Fin n)`.
- `evenReducedArr`, `oddReducedArr`, `oddRestrictedArr`: the reduced hyperplane arrangements `S`
  (even/odd) and `S_{\hat{H}}` in `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin (n - 1))`.
- `charPolySet_matchingArrangement_cycleGraph_even`,
  `charPolySet_matchingArrangement_cycleGraph_odd`: Proposition 1 for arbitrary edge indexings,
  together with `n = 3` and `n = 4` concrete corollaries.

## Source correspondence

`bolotnikov_irmatov.tex` (`§2`, Proposition 1, lines 144–387) and
`even_graph.eps.png`.

## Formalization Notes

None for Section 2 Proposition 1.
-/

public section

namespace Papers.arxiv_2411_19351

open SimpleGraph HyperplaneArrangement Polynomial
open scoped Affine

/-! ### 1. Canonical Clockwise Edge Indexing and Walk Classification on `cycleGraph n` -/

section CycleEdgeIndexing

private lemma mod_one_eq_one {n : ℕ} (hn : 3 ≤ n) : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)

/-- Consecutive vertices `i` and `(i + 1) % n` in `Fin n` are adjacent in `cycleGraph n`
(`3 ≤ n`). -/
theorem cycleGraph_adj_succ_mod {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  have _ : NeZero n := ⟨by omega⟩
  rw [show (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i + 1 from
    Fin.ext (by simp [Fin.val_add, mod_one_eq_one hn]), cycleGraph_adj']
  exact Or.inr (by simp [add_sub_cancel_left, mod_one_eq_one hn])

private def cycleEdgeIdxFun (n : ℕ) (_hn : 3 ≤ n) (u v : Fin n) : Fin n :=
  if v.1 = (u.1 + 1) % n then u else if u.1 = (v.1 + 1) % n then v else min u v
private lemma cycleEdgeIdxFun_symm {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    cycleEdgeIdxFun n hn u v = cycleEdgeIdxFun n hn v u := by
  have mod_s : ∀ k < n, (k + 1) % n = if k + 1 < n then k + 1 else 0 := fun k hk ↦ by
    split_ifs with h <;> [exact Nat.mod_eq_of_lt h; rw [show k + 1 = n by omega, Nat.mod_self]]
  dsimp only [cycleEdgeIdxFun]; split_ifs with h1 h2
  · have := u.isLt; have := v.isLt; rw [mod_s u.1 ‹_›] at h1; rw [mod_s v.1 ‹_›] at h2
    split_ifs at h1 h2 <;> omega
  exacts [rfl, rfl, min_comm u v]
private lemma add_one_of_sub_val {n : ℕ} (hn : 3 ≤ n) [NeZero n] {a b : Fin n}
    (h : (a - b : Fin n).1 = 1) : a = b + 1 :=
  (eq_add_of_sub_eq (Fin.ext (h.trans (mod_one_eq_one hn).symm))).trans (add_comm _ _)
private lemma succ_eq_of_sub_val {n : ℕ} (hn : 3 ≤ n) [NeZero n] {a b : Fin n}
    (h : (a - b : Fin n).1 = 1) : a = ⟨(b.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
  Fin.ext (by rw [add_one_of_sub_val hn h]; simp [Fin.val_add, mod_one_eq_one hn])

/-- Canonical clockwise edge indexing `(cycleGraph n).edgeSet ≃ Fin n` (`3 ≤ n`), numbering edge
`s(i, ⟨(i.1 + 1) % n, _⟩)` by `i` starting at vertex `0`. -/
def cycleEdgeIdx (n : ℕ) (hn : 3 ≤ n) : (cycleGraph n).edgeSet ≃ Fin n where
  toFun e := Sym2.lift ⟨cycleEdgeIdxFun n hn, fun u v ↦ cycleEdgeIdxFun_symm hn u v⟩ e.1
  invFun i := ⟨s(i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩), cycleGraph_adj_succ_mod hn i⟩
  left_inv e := by
    have _ : NeZero n := ⟨by omega⟩; rcases e with ⟨e, he⟩
    refine Subtype.ext (Sym2.ind (fun u v hadj ↦ ?_) e he)
    rw [mem_edgeSet, cycleGraph_adj'] at hadj; simp only [Sym2.lift_mk]
    rcases hadj with huv | hvu
    · have hu := succ_eq_of_sub_val hn huv
      have hres : cycleEdgeIdxFun n hn u v = v := by
        rw [hu, cycleEdgeIdxFun_symm, cycleEdgeIdxFun]; simp
      simp only [hres, ← hu, Sym2.eq_swap]
    · have hv := succ_eq_of_sub_val hn hvu
      have hres : cycleEdgeIdxFun n hn u v = u := by rw [hv, cycleEdgeIdxFun]; simp
      simp only [hres, ← hv]
  right_inv i := by simp [cycleEdgeIdxFun]

/-- Inverse image of index `i` under `cycleEdgeIdx` is the clockwise edge `i` to `(i + 1) % n`. -/
@[simp, grind =] theorem cycleEdgeIdx_symm_apply (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (cycleEdgeIdx n hn).symm i =
      ⟨s(i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩), cycleGraph_adj_succ_mod hn i⟩ := by
  rfl

/-- `cycleEdgeIdx` maps the clockwise edge `s(i, (i + 1) % n)` to `i`. -/
@[simp, grind =] theorem cycleEdgeIdx_mk (n : ℕ) (hn : 3 ≤ n) (i : Fin n)
    (h : (cycleGraph n).Adj i ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) :
    cycleEdgeIdx n hn ⟨s(i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩), h⟩ = i := by
  simpa using (cycleEdgeIdx n hn).apply_symm_apply i

private def finAddNat {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k : ℕ) : Fin n :=
  ⟨(u.1 + k) % n, Nat.mod_lt _ (by omega)⟩
private lemma finAddNat_zero {n : ℕ} (hn : 3 ≤ n) (u : Fin n) : finAddNat hn u 0 = u :=
  Fin.ext (by simp [finAddNat, Nat.mod_eq_of_lt u.isLt])
private lemma finAddNat_succ {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k : ℕ) :
    finAddNat hn (finAddNat hn u 1) k = finAddNat hn u (k + 1) :=
  Fin.ext (by simp only [finAddNat, Nat.mod_add_mod]; congr 1; omega)
private lemma finAddNat_n {n : ℕ} (hn : 3 ≤ n) (u : Fin n) : finAddNat hn u n = u :=
  Fin.ext (by simp [finAddNat, Nat.mod_eq_of_lt u.isLt])
private lemma finAddNat_of_lt {n : ℕ} (hn : 3 ≤ n) (u : Fin n) {k : ℕ} (hk : k < n) :
    finAddNat hn u k = u + ⟨k, hk⟩ := Fin.ext rfl
private lemma finAddNat_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (u : Fin n) :
    finAddNat hn u 1 = u + 1 := Fin.ext (by simp [finAddNat, Fin.val_add, mod_one_eq_one hn])
private lemma cycleGraph_adj_finAddNat_one {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).Adj u (finAddNat hn u 1) := cycleGraph_adj_succ_mod hn u
private lemma cycleEdgeIdx_finAddNat {n : ℕ} (hn : 3 ≤ n) (u : Fin n)
    (h : s(u, finAddNat hn u 1) ∈ (cycleGraph n).edgeSet) :
    cycleEdgeIdx n hn ⟨s(u, finAddNat hn u 1), h⟩ = u := cycleEdgeIdx_mk n hn u h
private def cwWalk {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    ∀ k : ℕ, (cycleGraph n).Walk u (finAddNat hn u k)
  | 0 => Walk.copy Walk.nil rfl (finAddNat_zero hn u).symm
  | k + 1 => Walk.cons (cycleGraph_adj_finAddNat_one hn u)
      ((cwWalk hn (finAddNat hn u 1) k).copy rfl (finAddNat_succ hn u k))
private lemma cwWalk_zero {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    cwWalk hn u 0 = Walk.copy Walk.nil rfl (finAddNat_zero hn u).symm := rfl
private lemma cwWalk_succ {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k : ℕ) :
    cwWalk hn u (k + 1) = Walk.cons (cycleGraph_adj_finAddNat_one hn u)
      ((cwWalk hn (finAddNat hn u 1) k).copy rfl (finAddNat_succ hn u k)) := rfl
private lemma length_cwWalk {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k : ℕ) :
    (cwWalk hn u k).length = k := by
  induction k generalizing u with | zero => simp [cwWalk_zero] | succ k ih => simp [cwWalk_succ, ih]
private lemma getVert_cwWalk {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k t : ℕ) (ht : t ≤ k) :
    (cwWalk hn u k).getVert t = finAddNat hn u t := by
  induction k generalizing u t with
  | zero => obtain rfl : t = 0 := (by omega); simp [cwWalk_zero, finAddNat_zero]
  | succ k ih => cases t with | zero => simp [cwWalk_succ, finAddNat_zero] | succ t =>
    simp [cwWalk_succ, ih (finAddNat hn u 1) t (by omega), finAddNat_succ]
private lemma isPath_cwWalk {n : ℕ} (hn : 3 ≤ n) (u : Fin n) {k : ℕ} (hk : k < n) :
    (cwWalk hn u k).IsPath := by
  have _ : NeZero n := ⟨by omega⟩; rw [Walk.isPath_iff_injective_get_support]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; rw [Walk.length_support, length_cwWalk] at ha hb
  simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert] at hab
  rw [getVert_cwWalk hn u k a (by omega), getVert_cwWalk hn u k b (by omega),
    finAddNat_of_lt hn u (by omega), finAddNat_of_lt hn u (by omega)] at hab
  exact Fin.ext (by simpa using congrArg Fin.val (add_left_cancel hab))
private lemma map_cycleEdgeIdx_edgeSeq_cwWalk {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k : ℕ) :
    (cwWalk hn u k).edgeSeq.map (cycleEdgeIdx n hn) =
      List.ofFn (fun t : Fin k ↦ finAddNat hn u t.1) := by
  induction k generalizing u with | zero => simp [cwWalk_zero] | succ k ih =>
    rw [cwWalk_succ, Walk.edgeSeq_cons, Walk.edgeSeq_copy, List.map_cons,
      ih (finAddNat hn u 1), List.ofFn_succ]
    refine congrArg₂ List.cons
      (by rw [Fin.val_zero, finAddNat_zero]; exact cycleEdgeIdx_finAddNat hn u _)
      (congrArg List.ofFn (funext fun t ↦ by simp [finAddNat_succ, add_comm t.1 1]))
private lemma isCycle_cwWalk {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    ((cwWalk hn u n).copy rfl (finAddNat_n hn u)).IsCycle := by
  have _ : NeZero n := ⟨by omega⟩; rw [Walk.isCycle_def]; refine ⟨?_, fun hnil ↦ ?_, ?_⟩
  · rw [Walk.isTrail_copy, Walk.isTrail_def, ← Walk.map_val_edgeSeq]
    refine List.Nodup.map Subtype.val_injective (List.Nodup.of_map (cycleEdgeIdx n hn) ?_)
    rw [map_cycleEdgeIdx_edgeSeq_cwWalk]; refine List.nodup_ofFn.mpr fun a b hab ↦ ?_
    change finAddNat hn u a.1 = finAddNat hn u b.1 at hab
    rw [finAddNat_of_lt hn u a.2, finAddNat_of_lt hn u b.2] at hab
    exact Fin.ext (by simpa using congrArg Fin.val (add_left_cancel hab))
  · have h := congrArg Walk.length hnil; rw [Walk.length_copy, length_cwWalk, Walk.length_nil] at h
    omega
  · rw [Walk.support_copy]; obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsupp : (cwWalk hn u n).support.tail = (cwWalk hn (finAddNat hn u 1) m).support := by
      rw [show (cwWalk hn u n).support = (cwWalk hn u (m + 1)).support from by subst hm; rfl,
        cwWalk_succ, Walk.support_cons, List.tail_cons, Walk.support_copy]
    rw [hsupp]; exact (isPath_cwWalk hn (finAddNat hn u 1) (by omega)).support_nodup
private lemma walk_adj_eq_add_or_sub {n : ℕ} (hn : 3 ≤ n) [NeZero n] {u v : Fin n}
    (h : (cycleGraph n).Adj u v) : v = u + 1 ∨ v = u + (-1) := by
  rw [cycleGraph_adj'] at h; rcases h with huv | hvu
  · rw [← sub_eq_add_neg]; exact Or.inr (sub_eq_of_eq_add (add_one_of_sub_val hn huv)).symm
  · exact Or.inl (add_one_of_sub_val hn hvu)
private lemma getVert_cw_or_ccw {n : ℕ} (hn : 3 ≤ n) [NeZero n] {u v : Fin n}
    (w : (cycleGraph n).Walk u v) (hne : ¬ w.Nil) (htail : w.support.tail.Nodup)
    (h2 : 2 ≤ w.length → w.getVert 2 ≠ w.getVert 0) :
    (∀ t < w.length, w.getVert (t + 1) = w.getVert t + 1) ∨
      (∀ t < w.length, w.getVert (t + 1) = w.getVert t - 1) := by
  have hlen : 0 < w.length := by cases w with | nil => exact (hne .nil).elim | cons _ _ => simp
  have hcontra : ∀ t, t + 1 < w.length → w.getVert (t + 2) ≠ w.getVert t := by
    rintro (_ | t') ht hback
    · exact h2 ht hback
    · have hid := Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp htail)
        (a₁ := ⟨t' + 2, by simp; omega⟩) (a₂ := ⟨t', by simp; omega⟩) (by
          dsimp only; simpa [List.getElem_tail, Walk.support_getElem_eq_getVert] using hback))
      dsimp only at hid; omega
  have hstep : ∀ s : Fin n, (s = 1 ∨ s = -1) → w.getVert 1 = w.getVert 0 + s →
      ∀ t < w.length, w.getVert (t + 1) = w.getVert t + s := fun s hs h0 t ht ↦ by
    induction t with | zero => exact h0 | succ t ih =>
      rcases walk_adj_eq_add_or_sub hn (w.adj_getVert_succ ht) with hinc | hdec <;>
        rcases hs with rfl | rfl
      exacts [hinc, (hcontra t ht (by rw [hinc, ih (by omega)]; abel)).elim,
        (hcontra t ht (by rw [hdec, ih (by omega)]; abel)).elim, hdec]
  rcases walk_adj_eq_add_or_sub hn (w.adj_getVert_succ hlen) with h0 | h0
  exacts [Or.inl (hstep 1 (Or.inl rfl) h0),
    Or.inr fun t ht ↦ by rw [sub_eq_add_neg]; exact hstep (-1) (Or.inr rfl) h0 t ht]
private lemma edgeSeq_reverse_eq_reverse_edgeSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), w.reverse.edgeSeq = w.edgeSeq.reverse
  | _, _, .nil => by simp
  | _, _, .cons _ p => by
    rw [Walk.reverse_cons, Walk.edgeSeq_append, edgeSeq_reverse_eq_reverse_edgeSeq p,
      Walk.edgeSeq_cons, Walk.edgeSeq_cons, Walk.edgeSeq_nil, List.reverse_cons]
    congr 1; simp [Sym2.eq_swap]
private lemma edgeSeq_eq_cwWalk_of_cw {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    ∀ {u v : Fin n} (w : (cycleGraph n).Walk u v),
      (∀ t < w.length, w.getVert (t + 1) = w.getVert t + 1) →
      w.edgeSeq = (cwWalk hn u w.length).edgeSeq
  | _, _, .nil, _ => by simp [cwWalk_zero]
  | u, _, .cons (v := v') _ p, hcw => by
    have hv1 : v' = finAddNat hn u 1 :=
      (by simpa using hcw 0 (by simp) : v' = u + 1).trans (finAddNat_one hn u).symm
    have hp := edgeSeq_eq_cwWalk_of_cw hn p fun t ht ↦ by
      simpa [Walk.getVert_cons_succ] using hcw (t + 1) (by simp; omega)
    subst hv1
    rw [Walk.edgeSeq_cons, Walk.length_cons, cwWalk_succ, Walk.edgeSeq_cons, Walk.edgeSeq_copy, hp]
private lemma reverse_getVert_cw {n : ℕ} [NeZero n] {u v : Fin n} (w : (cycleGraph n).Walk u v)
    (hccw : ∀ t < w.length, w.getVert (t + 1) = w.getVert t - 1) :
    ∀ t < w.reverse.length, w.reverse.getVert (t + 1) = w.reverse.getVert t + 1 := fun t ht ↦ by
  rw [Walk.length_reverse] at ht; rw [Walk.getVert_reverse, Walk.getVert_reverse]
  have hstep := hccw (w.length - (t + 1)) (by omega)
  rw [show w.length - (t + 1) + 1 = w.length - t by omega] at hstep
  exact (add_eq_of_eq_sub hstep).symm
private lemma path_or_reverse_cwWalk {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    {w : (cycleGraph n).Walk u v} (hp : w.IsPath) (hnil : ¬ w.Nil) :
    ∃ (u₀ : Fin n) (k : ℕ), 1 ≤ k ∧ k ≤ n - 1 ∧
      (w.edgeSeq = (cwWalk hn u₀ k).edgeSeq ∨ w.edgeSeq.reverse = (cwWalk hn u₀ k).edgeSeq) := by
  have _ : NeZero n := ⟨by omega⟩
  have hk_pos : 1 ≤ w.length := by cases w with | nil => exact (hnil .nil).elim | cons _ _ => simp
  have hk_le : w.length ≤ n - 1 := by
    have hcard := hp.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hcard; omega
  have h2 : 2 ≤ w.length → w.getVert 2 ≠ w.getVert 0 := fun hlen heq ↦ by
    have hid := Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hp.support_nodup)
      (a₁ := ⟨2, by simp; omega⟩) (a₂ := ⟨0, by simp⟩)
      (by dsimp only; simpa [Walk.support_getElem_eq_getVert] using heq))
    dsimp only at hid; omega
  rcases getVert_cw_or_ccw hn w hnil hp.support_nodup.tail h2 with hcw | hccw
  · exact ⟨u, w.length, hk_pos, hk_le, Or.inl (edgeSeq_eq_cwWalk_of_cw hn w hcw)⟩
  · refine ⟨v, w.reverse.length, by simpa using hk_pos, by simpa using hk_le, Or.inr ?_⟩
    rw [← edgeSeq_reverse_eq_reverse_edgeSeq]
    exact edgeSeq_eq_cwWalk_of_cw hn w.reverse (reverse_getVert_cw w hccw)
private lemma length_eq_n_of_cw {n : ℕ} (hn : 3 ≤ n) [NeZero n] {u : Fin n}
    (p : (cycleGraph n).Walk u u) (h3 : 3 ≤ p.length) (hle : p.length ≤ n)
    (hp : ∀ t < p.length, p.getVert (t + 1) = p.getVert t + 1) : p.length = n := by
  have hgen : ∀ t ≤ p.length, p.getVert t = finAddNat hn u t := fun t ht ↦ by
    induction t with | zero => simp [finAddNat_zero] | succ t ih =>
      rw [hp t (by omega), ih (by omega), ← finAddNat_one hn]
      exact Fin.ext (by simp [finAddNat, Nat.mod_add_mod, add_assoc])
  have hmod : (u.1 + p.length) % n = u.1 := by
    simpa [finAddNat, Walk.getVert_length] using congrArg Fin.val (hgen p.length le_rfl).symm
  rcases Nat.lt_or_ge (u.1 + p.length) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by have := u.isLt; omega)] at hmod; omega
private lemma cycle_length_eq_and_cwWalk {n : ℕ} (hn : 3 ≤ n) {u : Fin n}
    {w : (cycleGraph n).Walk u u} (hc : w.IsCycle) : w.length = n ∧
      (w.edgeSeq = (cwWalk hn u n).edgeSeq ∨ w.edgeSeq.reverse = (cwWalk hn u n).edgeSeq) := by
  have _ : NeZero n := ⟨by omega⟩; have hlen3 := hc.three_le_length
  have hle_n : w.length ≤ n := by
    have hcard := hc.support_nodup.length_le_card
    rw [List.length_tail, Walk.length_support, Fintype.card_fin] at hcard; omega
  have h2 : 2 ≤ w.length → w.getVert 2 ≠ w.getVert 0 := fun hlen heq ↦ by
    have hid := Fin.ext_iff.mp ((List.nodup_iff_injective_getElem.mp hc.support_nodup)
      (a₁ := ⟨1, by simp; omega⟩) (a₂ := ⟨w.length - 1, by simp; omega⟩) (by
        dsimp only; simp only [List.getElem_tail, Walk.support_getElem_eq_getVert,
          Nat.sub_add_cancel (by omega : 1 ≤ w.length), Walk.getVert_length]; simpa using heq))
    dsimp only at hid; omega
  rcases getVert_cw_or_ccw hn w hc.not_nil hc.support_nodup h2 with hcw | hccw
  · have hweq := length_eq_n_of_cw hn w hlen3 hle_n hcw
    exact ⟨hweq, Or.inl (by have he := edgeSeq_eq_cwWalk_of_cw hn w hcw; rwa [hweq] at he)⟩
  · have hrev_cw := reverse_getVert_cw w hccw; have hweq : w.length = n := by
      simpa [Walk.length_reverse] using
        length_eq_n_of_cw hn w.reverse (by simpa using hlen3) (by simpa using hle_n) hrev_cw
    exact ⟨hweq, Or.inr (by rw [← edgeSeq_reverse_eq_reverse_edgeSeq]; have he :=
      edgeSeq_eq_cwWalk_of_cw hn w.reverse hrev_cw; rwa [Walk.length_reverse, hweq] at he)⟩

end CycleEdgeIndexing

/-! ### 2. Invertible Operator `W`, Prefix Alternating Equivalence, and Reduced Arrangements -/

section LinearOperatorAndReduced

private lemma sum_ge_eq_add_sum_ge_succ {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n)
    (hk1 : k + 1 < n) : (∑ j : Fin n, if (⟨k, hk⟩ : Fin n) ≤ j then f j else 0) =
      f ⟨k, hk⟩ + ∑ j : Fin n, if (⟨k + 1, hk1⟩ : Fin n) ≤ j then f j else 0 := by
  have hp : ∀ j : Fin n, (if (⟨k, hk⟩ : Fin n) ≤ j then f j else 0) =
      (if j = ⟨k, hk⟩ then f j else 0) + (if (⟨k + 1, hk1⟩ : Fin n) ≤ j then f j else 0) :=
    fun j ↦ by
      rcases eq_or_ne j ⟨k, hk⟩ with rfl | h1
      · simp [Fin.le_def]
      · simp [h1, show (⟨k, hk⟩ : Fin n) ≤ j ↔ (⟨k + 1, hk1⟩ : Fin n) ≤ j by
          have : j.1 ≠ k := Fin.val_ne_of_ne h1; simp only [Fin.le_def]; omega]
  simp_rw [hp, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
private lemma sum_le_succ_sub_sum_le {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n)
    (hk1 : k + 1 < n) : (∑ r : Fin n, if r ≤ ⟨k + 1, hk1⟩ then f r else 0) -
        (∑ r : Fin n, if r ≤ ⟨k, hk⟩ then f r else 0) = f ⟨k + 1, hk1⟩ := by
  have hd : ∀ r : Fin n, (if r ≤ ⟨k + 1, hk1⟩ then f r else 0) -
      (if r ≤ ⟨k, hk⟩ then f r else 0) = if r = ⟨k + 1, hk1⟩ then f r else 0 := fun r ↦ by
    rcases eq_or_ne r ⟨k + 1, hk1⟩ with rfl | hr
    · simp [Fin.le_def]
    · simp [hr, show r ≤ ⟨k + 1, hk1⟩ ↔ r ≤ ⟨k, hk⟩ by
        have : r.1 ≠ k + 1 := Fin.val_ne_of_ne hr; simp only [Fin.le_def]; omega]
  rw [← Finset.sum_sub_distrib]; simp_rw [hd]; simp
private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; norm_num

/-- Invertible linear operator `W : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)` from Section 2, whose main
diagonal and first superdiagonal alternate `1, -1, 1, -1, ...`. -/
noncomputable def cycleNormalOp (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun v r := (-1 : ℝ) ^ r.1 * v r +
    if h : r.1 + 1 < n then (-1 : ℝ) ^ r.1 * v ⟨r.1 + 1, h⟩ else 0
  invFun w r := (-1 : ℝ) ^ r.1 * ∑ j : Fin n, if r ≤ j then w j else 0
  map_add' _ _ := by ext r; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv v := by
    ext r
    have hsum : ∀ (k : ℕ) (hk : k < n), (∑ j : Fin n, if (⟨k, hk⟩ : Fin n) ≤ j then
        ((-1 : ℝ) ^ j.1 * v j + if h : j.1 + 1 < n then (-1 : ℝ) ^ j.1 * v ⟨j.1 + 1, h⟩ else 0)
        else 0) = (-1 : ℝ) ^ k * v ⟨k, hk⟩ := fun k hk ↦ by
      induction hd : (n - 1 - k) generalizing k with
      | zero =>
        rw [Finset.sum_eq_single ⟨k, hk⟩ _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
        · simp [show ¬ k + 1 < n by omega]
        · intro j _ hjk; simp [show ¬ (⟨k, hk⟩ : Fin n) ≤ j from fun hle ↦
            hjk (Fin.ext (by change k ≤ j.1 at hle; change j.1 = k; have := j.isLt; omega))]
      | succ d ih =>
        have hk1 : k + 1 < n := by omega
        rw [sum_ge_eq_add_sum_ge_succ _ hk hk1, ih (k + 1) hk1 (by omega)]
        simp only [hk1, ↓reduceDIte, pow_succ]; ring
    have hsum_r := hsum r.1 r.2; simp only [Fin.eta] at hsum_r
    dsimp only; rw [hsum_r, ← mul_assoc, neg_one_pow_sq, one_mul]
  right_inv w := by
    ext r; by_cases hr1 : r.1 + 1 < n
    · simp only [hr1, ↓reduceDIte, pow_succ, mul_neg, mul_one, ← mul_assoc, neg_one_pow_sq,
        one_mul, neg_mul]
      rw [sum_ge_eq_add_sum_ge_succ w r.2 hr1]; ring
    · simp only [hr1, ↓reduceDIte, add_zero, ← mul_assoc, neg_one_pow_sq, one_mul]
      rw [Finset.sum_eq_single r (fun j _ hjr ↦ by simp [show ¬ r ≤ j from fun hle ↦
        hjr (Fin.ext (by rw [Fin.le_def] at hle; have := j.isLt; omega))])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

/-- Standard prefix normal vector `t_k = ∑_{r ≤ k} (-1)^r e_r` (1-indexed `t_{k+1}` in §2). -/
noncomputable def prefixNormalVec (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun r ↦ if r ≤ k then (-1 : ℝ) ^ r.1 else 0

/-- Section 2 identity `W(t_k) = d_k`: `cycleNormalOp n` maps `prefixNormalVec n k` to the `k`-th
standard basis vector. -/
theorem cycleNormalOp_prefixNormalVec (n : ℕ) (k : Fin n) :
    cycleNormalOp n (prefixNormalVec n k) = Pi.single k (1 : ℝ) := by
  ext r; simp only [cycleNormalOp, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    prefixNormalVec]
  by_cases hrk : r = k
  · subst hrk; rw [Pi.single_eq_same]; by_cases h1 : r.1 + 1 < n
    · simp [h1, show ¬ (⟨r.1 + 1, h1⟩ : Fin n) ≤ r from fun hle ↦ by
        rw [Fin.le_def] at hle; dsimp at hle; omega, neg_one_pow_sq]
    · simp [h1, neg_one_pow_sq]
  · rw [Pi.single_eq_of_ne hrk]; by_cases hlt : r < k
    · have hk1 : r.1 + 1 < n := by have := k.2; rw [Fin.lt_def] at hlt; omega
      simp only [hlt.le, hk1, show (⟨r.1 + 1, hk1⟩ : Fin n) ≤ k from hlt, ↓reduceIte,
        ↓reduceDIte]; ring
    · have hnot1 : ¬ r ≤ k := fun hle ↦ hrk (le_antisymm hle (not_lt.mp hlt))
      have hnot2 : ∀ h : r.1 + 1 < n, ¬ (⟨r.1 + 1, h⟩ : Fin n) ≤ k := fun h hle ↦
        hnot1 (le_trans (Fin.le_def.mpr (by dsimp; omega)) hle)
      by_cases hr1 : r.1 + 1 < n <;> simp [hr1, hnot1, hnot2]

private noncomputable def prefixAltFun (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ r : Fin n, if r ≤ k then (-1 : ℝ) ^ r.1 * x r else 0
private lemma prefixAltFun_zero {n : ℕ} (x : Fin n → ℝ) (h0 : 0 < n) :
    prefixAltFun n x ⟨0, h0⟩ = x ⟨0, h0⟩ := by
  rw [prefixAltFun, Finset.sum_eq_single ⟨0, h0⟩ (fun j _ hj0 ↦ by simp [show ¬ j ≤ ⟨0, h0⟩ from
    fun hle ↦ hj0 (Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hle)))])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
private noncomputable def prefixAltInvFun (n : ℕ) (y : Fin n → ℝ) : Fin n → ℝ
  | ⟨0, _⟩ => y ⟨0, by omega⟩
  | ⟨k + 1, hk⟩ => (-1 : ℝ) ^ (k + 1) * (y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩)

/-- Alternating prefix-sum linear equivalence `x ↦ (k ↦ ∑_{r ≤ k} (-1)^r x_r)` on
`EuclideanSpace ℝ (Fin n)`, whose inverse is the transpose `W^T` of `cycleNormalOp n`. -/
noncomputable def prefixAltLinearEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (prefixAltFun n (fun r ↦ x r))
  invFun y := WithLp.toLp 2 (prefixAltInvFun n (fun k ↦ y k))
  map_add' _ _ := PiLp.ext fun _ ↦ by
    simp only [prefixAltFun, PiLp.add_apply, mul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' c x := PiLp.ext fun k ↦ by
    change prefixAltFun n _ k = c * prefixAltFun n _ k
    simp only [prefixAltFun, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  left_inv x := PiLp.ext fun ⟨r, hr⟩ ↦ by
    cases r with | zero => exact prefixAltFun_zero _ hr | succ k =>
      change (-1 : ℝ) ^ (k + 1) * (prefixAltFun n (fun j ↦ x j) ⟨k + 1, hr⟩ -
        prefixAltFun n (fun j ↦ x j) ⟨k, by omega⟩) = x ⟨k + 1, hr⟩
      simp only [prefixAltFun, sum_le_succ_sub_sum_le (fun j ↦ (-1 : ℝ) ^ j.1 * x j) (by omega) hr]
      rw [← mul_assoc, neg_one_pow_sq, one_mul]
  right_inv y := PiLp.ext fun ⟨k, hk⟩ ↦ by
    change prefixAltFun n (prefixAltInvFun n (fun j ↦ y j)) ⟨k, hk⟩ = y ⟨k, hk⟩
    induction k with | zero => exact prefixAltFun_zero _ hk | succ k ih =>
      have hd := sum_le_succ_sub_sum_le
        (fun j ↦ (-1 : ℝ) ^ j.1 * prefixAltInvFun n (fun t ↦ y t) j) (by omega) hk
      have ih' := ih (by omega); rw [prefixAltFun] at ih' ⊢
      rw [eq_add_of_sub_eq hd, ih', prefixAltInvFun, ← mul_assoc, neg_one_pow_sq, one_mul,
        sub_add_cancel]

/-- Induced affine equivalence `EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)`
transporting `MA(C_n)` to the reduced arrangement `S`. -/
noncomputable def prefixAltAffine (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (prefixAltLinearEquiv n).toAffineEquiv

/-- Duality between `cycleNormalOp n` and `(prefixAltAffine n).symm`: pairing `a` with
`(prefixAltAffine n).symm y` equals pairing `cycleNormalOp n a` with `y`. -/
theorem sum_mul_prefixAltAffine_symm (n : ℕ) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ r : Fin n, a r * ((prefixAltAffine n).symm y) r = ∑ r : Fin n, cycleNormalOp n a r * y r := by
  cases n with | zero => simp | succ m =>
    rw [Fin.sum_univ_succ]
    have hmul : ∀ i : Fin m, a i.succ * ((prefixAltAffine (m + 1)).symm y) i.succ = (-1 : ℝ) ^
        (i.1 + 1) * (a i.succ * y i.succ) - (-1 : ℝ) ^ (i.1 + 1) * (a i.succ * y i.castSucc) :=
      fun i ↦ by change a i.succ * ((-1 : ℝ) ^ (i.1 + 1) * (y i.succ - y i.castSucc)) = _; ring
    change a 0 * y 0 + ∑ i : Fin m, a i.succ * ((prefixAltAffine (m + 1)).symm y) i.succ = _
    simp_rw [hmul, Finset.sum_sub_distrib]
    have h1 : a 0 * y 0 + ∑ i : Fin m, (-1 : ℝ) ^ (i.1 + 1) * (a i.succ * y i.succ) =
        ∑ r : Fin (m + 1), (-1 : ℝ) ^ r.1 * a r * y r := by rw [Fin.sum_univ_succ]; simp [mul_assoc]
    have h2 : -(∑ i : Fin m, (-1 : ℝ) ^ (i.1 + 1) * (a i.succ * y i.castSucc)) = ∑ r : Fin (m + 1),
        if h : r.1 + 1 < m + 1 then (-1 : ℝ) ^ r.1 * a ⟨r.1 + 1, h⟩ * y r else 0 := by
      rw [← Finset.sum_neg_distrib, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc, Nat.succ_lt_succ i.isLt, ↓reduceDIte, pow_succ]
      rw [show (⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1)) = i.succ from rfl]; ring
    rw [sub_eq_add_neg, ← add_assoc, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [cycleNormalOp, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> ring

end LinearOperatorAndReduced

section ReducedArrangements

private def coordVec (n : ℕ) (i : Fin n) : Fin n → ℤ := fun r ↦ if r = i then 1 else 0
private lemma coordVec_ne_zero (n : ℕ) (i : Fin n) : coordVec n i ≠ 0 := fun h ↦ by
  have := congrFun h i; simp [coordVec] at this
private noncomputable def coordHyp (n : ℕ) (i : Fin n) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) := mkOfIntEq (coordVec_ne_zero n i) 0
private def pairVec (n : ℕ) (s : ℤ) (i₁ i₂ : Fin n) : Fin n → ℤ :=
  fun r ↦ (if r = i₂ then 1 else 0) + s * (if r = i₁ then 1 else 0)
private lemma pairVec_ne_zero (n : ℕ) (s : ℤ) {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    pairVec n s i₁ i₂ ≠ 0 := fun h0 ↦ by have := congrFun h0 i₂; simp [pairVec, h.ne'] at this
private noncomputable def pairHyp (n : ℕ) (s : ℤ) {i₁ i₂ : Fin n} (h : i₁ < i₂) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) := mkOfIntEq (pairVec_ne_zero n s h) 0
private def wrapVec (n : ℕ) (hn : 3 ≤ n) (s : ℤ) (i₁ i₂ : Fin n) : Fin n → ℤ :=
  fun r ↦ (if r = ⟨n - 1, by omega⟩ then 1 else 0) -
    (if r = i₂ then 1 else 0) + s * (if r = i₁ then 1 else 0)
private lemma wrapVec_ne_zero (n : ℕ) (hn : 3 ≤ n) (s : ℤ) {i₁ i₂ : Fin n} (h₁₂ : i₁ < i₂)
    (h₂ : i₂.1 < n - 1) : wrapVec n hn s i₁ i₂ ≠ 0 := fun h0 ↦ by
  have h0' := congrFun h0 ⟨n - 1, by omega⟩
  simp [wrapVec, Fin.ext_iff, (show n - 1 ≠ i₁.1 by change i₁.1 < i₂.1 at h₁₂; omega),
    (show n - 1 ≠ i₂.1 by omega)] at h0'
private noncomputable def wrapHyp (n : ℕ) (hn : 3 ≤ n) (s : ℤ) {i₁ i₂ : Fin n} (h₁₂ : i₁ < i₂)
    (h₂ : i₂.1 < n - 1) : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  mkOfIntEq (wrapVec_ne_zero n hn s h₁₂ h₂) 0
private def cycleAllVec (n : ℕ) : Fin n → ℤ := fun r ↦ (-1 : ℤ) ^ r.1
private lemma cycleAllVec_ne_zero (n : ℕ) (hn : 3 ≤ n) : cycleAllVec n ≠ 0 := fun h0 ↦ by
  have := congrFun h0 ⟨0, by omega⟩; simp [cycleAllVec] at this
private noncomputable def cycleAllHyp (n : ℕ) (hn : 3 ≤ n) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) := mkOfIntEq (cycleAllVec_ne_zero n hn) 0
private lemma isPrim_of_entry_one {n : ℕ} {a : Fin n → ℤ} (ha : a ≠ 0) (i₀ : Fin n)
    (hi₀ : (a i₀).natAbs = 1) : IsPrimitiveIntEq (mkOfIntEq ha 0) a 0 := by
  rw [isPrimitiveIntEq_iff, intEqGcd_def, Int.natAbs_zero, Nat.gcd_zero_left]
  exact ⟨isIntDefiningEq_mkOfIntEq ha 0, Nat.dvd_one.mp (by
    simpa [hi₀] using Finset.gcd_dvd (f := fun i : Fin n ↦ (a i).natAbs) (Finset.mem_univ i₀))⟩
private lemma sum_coordVec {R : Type*} [CommRing R] (n : ℕ) (i : Fin n) (x : Fin n → R) :
    ∑ r : Fin n, (coordVec n i r : R) * x r = x i := by simp [coordVec, ite_mul]
private lemma sum_pairVec {R : Type*} [CommRing R] (n : ℕ) (s : ℤ) (i₁ i₂ : Fin n) (x : Fin n → R) :
    ∑ r : Fin n, (pairVec n s i₁ i₂ r : R) * x r = x i₂ + (s : R) * x i₁ := by
  simp [pairVec, add_mul, ite_mul, Finset.sum_add_distrib]
private lemma sum_wrapVec {R : Type*} [CommRing R] (n : ℕ) (hn : 3 ≤ n) (s : ℤ) (i₁ i₂ : Fin n)
    (x : Fin n → R) : ∑ r : Fin n, (wrapVec n hn s i₁ i₂ r : R) * x r =
      x ⟨n - 1, by omega⟩ - x i₂ + (s : R) * x i₁ := by
  simp [wrapVec, add_mul, sub_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
private lemma mem_coordHyp_iff {n : ℕ} (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordHyp n i ↔ x i = 0 := by
  rw [coordHyp, mem_mkOfIntEq_iff]; simpa using congrArg (· = (0 : ℝ)) (sum_coordVec n i (x ·))
private lemma mem_direction_coordHyp_iff {n : ℕ} (i : Fin n) {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ (coordHyp n i).direction ↔ v i = 0 := by
  rw [coordHyp, mkOfIntEq_def, AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker,
    intLinearForm_apply, sum_coordVec]
private lemma mem_pairHyp_iff {n : ℕ} (s : ℤ) {i₁ i₂ : Fin n} (h : i₁ < i₂)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ pairHyp n s h ↔ x i₂ + (s : ℝ) * x i₁ = 0 := by
  rw [pairHyp, mem_mkOfIntEq_iff]; simpa using congrArg (· = (0 : ℝ)) (sum_pairVec n s i₁ i₂ (x ·))
private lemma mem_wrapHyp_iff {n : ℕ} (hn : 3 ≤ n) (s : ℤ) {i₁ i₂ : Fin n} (h₁₂ : i₁ < i₂)
    (h₂ : i₂.1 < n - 1) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ wrapHyp n hn s h₁₂ h₂ ↔ x ⟨n - 1, by omega⟩ - x i₂ + (s : ℝ) * x i₁ = 0 := by
  rw [wrapHyp, mem_mkOfIntEq_iff]
  simpa using congrArg (· = (0 : ℝ)) (sum_wrapVec n hn s i₁ i₂ (x ·))
private lemma mem_cycleAllHyp_iff {n : ℕ} (hn : 3 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cycleAllHyp n hn ↔ ∑ r : Fin n, (-1 : ℝ) ^ r.1 * x r = 0 := by
  rw [cycleAllHyp, mem_mkOfIntEq_iff]; simp [cycleAllVec]
private noncomputable def pairArr (n : ℕ) (s : ℤ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical exact Finset.univ.biUnion fun i₁ : Fin n ↦ Finset.univ.biUnion fun i₂ : Fin n ↦
    if h : i₁ < i₂ then {pairHyp n s h} else ∅
private noncomputable def wrapArr (n : ℕ) (hn : 3 ≤ n) (s : ℤ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical exact Finset.univ.biUnion fun i₁ : Fin n ↦ Finset.univ.biUnion fun i₂ : Fin n ↦
    if h : i₁ < i₂ ∧ i₂.1 < n - 1 then {wrapHyp n hn s h.1 h.2} else ∅
private lemma mem_pairArr_iff {n : ℕ} {s : ℤ} {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ pairArr n s ↔ ∃ i₁ i₂ : Fin n, ∃ h : i₁ < i₂, pairHyp n s h = H := by
  classical simp only [pairArr, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i₁, i₂, hH⟩ ↦ ?_, fun ⟨i₁, i₂, h, hEq⟩ ↦ ⟨i₁, i₂, hEq ▸ by simp [h]⟩⟩
  split_ifs at hH with h; exacts [⟨i₁, i₂, h, (Finset.mem_singleton.mp hH).symm⟩, by simp at hH]
private lemma mem_wrapArr_iff {n : ℕ} {hn : 3 ≤ n} {s : ℤ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} : H ∈ wrapArr n hn s ↔
      ∃ i₁ i₂ : Fin n, ∃ (h₁₂ : i₁ < i₂) (h₂ : i₂.1 < n - 1), wrapHyp n hn s h₁₂ h₂ = H := by
  classical simp only [wrapArr, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i₁, i₂, hH⟩ ↦ ?_, fun ⟨i₁, i₂, h₁₂, h₂, hEq⟩ ↦ ⟨i₁, i₂, hEq ▸ by simp [h₁₂, h₂]⟩⟩
  split_ifs at hH with h
  exacts [⟨i₁, i₂, h.1, h.2, (Finset.mem_singleton.mp hH).symm⟩, by simp at hH]
private noncomputable def cycleReducedArr (n : ℕ) (hn : 3 ≤ n) (s : ℤ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical exact Finset.univ.image (coordHyp n) ∪ pairArr n (-1) ∪ wrapArr n hn s

/-- Reduced hyperplane arrangement `S` in `EuclideanSpace ℝ (Fin n)` for an even cycle `C_n`
(`x_i = 0`, `x_{i₂} - x_{i₁} = 0`, and `x_{n-1} - x_{i₂} + x_{i₁} = 0` for `i₁ < i₂ < n - 1`). -/
noncomputable def evenReducedArr (n : ℕ) (hn : 3 ≤ n) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := cycleReducedArr n hn 1

/-- Reduced hyperplane arrangement `S` in `EuclideanSpace ℝ (Fin n)` for the augmented odd-cycle
arrangement `L = MA(C_n) ∪ {H_cyc}` (`x_i = 0`, `x_{i₂} - x_{i₁} = 0`, and
`x_{n-1} - x_{i₂} - x_{i₁} = 0` for `i₁ < i₂ < n - 1`). -/
noncomputable def oddReducedArr (n : ℕ) (hn : 3 ≤ n) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := cycleReducedArr n hn (-1)

/-- Restricted hyperplane arrangement `S_{\hat H}` in `EuclideanSpace ℝ (Fin m)` obtained by
intersecting `oddReducedArr (m + 1)` with `\hat H = {x_m = 0}` (`x_i = 0`, `x_{i₂} - x_{i₁} = 0`,
and `x_{i₂} + x_{i₁} = 0` for `i₁ < i₂`). -/
noncomputable def oddRestrictedArr (m : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))) := by
  classical exact Finset.univ.image (coordHyp m) ∪ pairArr m (-1) ∪ pairArr m 1

private lemma mem_cycleReducedArr_iff {n : ℕ} (hn : 3 ≤ n) (s : ℤ)
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ cycleReducedArr n hn s ↔ (∃ i, coordHyp n i = H) ∨
      (∃ i₁ i₂, ∃ h : i₁ < i₂, pairHyp n (-1) h = H) ∨
      (∃ i₁ i₂, ∃ (h₁₂ : i₁ < i₂) (h₂ : i₂.1 < n - 1), wrapHyp n hn s h₁₂ h₂ = H) := by
  classical simp only [cycleReducedArr, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, mem_pairArr_iff, mem_wrapArr_iff, or_assoc]
private lemma mem_oddRestrictedArr_iff {m : ℕ} {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin m))} :
    H ∈ oddRestrictedArr m ↔ (∃ i, coordHyp m i = H) ∨
      (∃ i₁ i₂, ∃ h : i₁ < i₂, pairHyp m (-1) h = H) ∨
      (∃ i₁ i₂, ∃ h : i₁ < i₂, pairHyp m 1 h = H) := by
  classical simp only [oddRestrictedArr, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, mem_pairArr_iff, or_assoc]
private lemma isRationalArrangement_cycleReducedArr (n : ℕ) (hn : 3 ≤ n) (s : ℤ) :
    IsRationalArrangement (cycleReducedArr n hn s) := isRationalArrangement_iff.mpr fun _ hH ↦ by
  rcases (mem_cycleReducedArr_iff hn s).mp hH with
    ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact isRationalHyperplane_mkOfIntEq _ 0
private lemma isRationalArrangement_oddRestrictedArr (m : ℕ) :
    IsRationalArrangement (oddRestrictedArr m) := isRationalArrangement_iff.mpr fun _ hH ↦ by
  rcases mem_oddRestrictedArr_iff.mp hH with
    ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact isRationalHyperplane_mkOfIntEq _ 0
private lemma mem_modHyperplane_coordHyp_iff (F : Type*) [CommRing F] {n : ℕ} (i : Fin n)
    {y : Fin n → F} : y ∈ modHyperplane F (coordHyp n i) ↔ y i = 0 := by
  rw [coordHyp, mem_modHyperplane_of_isPrimitiveIntEq F (isPrim_of_entry_one
    (coordVec_ne_zero n i) i (by simp [coordVec])), sum_coordVec, Int.cast_zero]
private lemma mem_modHyperplane_pairHyp_iff (F : Type*) [CommRing F] {n : ℕ} (s : ℤ)
    {i₁ i₂ : Fin n} (h : i₁ < i₂) {y : Fin n → F} :
    y ∈ modHyperplane F (pairHyp n s h) ↔ y i₂ + (s : F) * y i₁ = 0 := by
  rw [pairHyp, mem_modHyperplane_of_isPrimitiveIntEq F
    (isPrim_of_entry_one (pairVec_ne_zero n s h) i₂ (by simp [pairVec, h.ne'])),
    sum_pairVec, Int.cast_zero]
private lemma mem_modHyperplane_wrapHyp_iff (F : Type*) [CommRing F] {n : ℕ} (hn : 3 ≤ n) (s : ℤ)
    {i₁ i₂ : Fin n} (h₁₂ : i₁ < i₂) (h₂ : i₂.1 < n - 1) {y : Fin n → F} :
    y ∈ modHyperplane F (wrapHyp n hn s h₁₂ h₂) ↔
      y ⟨n - 1, by omega⟩ - y i₂ + (s : F) * y i₁ = 0 := by
  rw [wrapHyp, mem_modHyperplane_of_isPrimitiveIntEq F (isPrim_of_entry_one
    (wrapVec_ne_zero n hn s h₁₂ h₂) ⟨n - 1, by omega⟩ (by simp [wrapVec, Fin.ext_iff,
      (show n - 1 ≠ i₁.1 by change i₁.1 < i₂.1 at h₁₂; omega), show n - 1 ≠ i₂.1 by omega])),
    sum_wrapVec, Int.cast_zero]
private lemma mem_modComplement_cycleReducedArr_iff (F : Type*) [CommRing F] {n : ℕ} (hn : 3 ≤ n)
    (s : ℤ) {y : Fin n → F} :
    y ∈ modComplement F (cycleReducedArr n hn s) ↔ (∀ i : Fin n, y i ≠ 0) ∧
      (∀ i₁ i₂ : Fin n, i₁ < i₂ → y i₂ - y i₁ ≠ 0) ∧
      (∀ i₁ i₂ : Fin n, i₁ < i₂ → i₂.1 < n - 1 →
        y ⟨n - 1, by omega⟩ - y i₂ + (s : F) * y i₁ ≠ 0) := by
  rw [mem_modComplement_iff]
  refine ⟨fun hy ↦ ⟨fun i ↦ ?_, fun i₁ i₂ h ↦ ?_, fun i₁ i₂ h₁₂ h₂ ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ H hH ↦ ?_⟩
  · simpa [mem_modHyperplane_coordHyp_iff] using
      hy _ ((mem_cycleReducedArr_iff hn s).mpr (Or.inl ⟨i, rfl⟩))
  · simpa [mem_modHyperplane_pairHyp_iff, ← sub_eq_add_neg] using
      hy _ ((mem_cycleReducedArr_iff hn s).mpr (Or.inr (Or.inl ⟨i₁, i₂, h, rfl⟩)))
  · simpa [mem_modHyperplane_wrapHyp_iff] using
      hy _ ((mem_cycleReducedArr_iff hn s).mpr (Or.inr (Or.inr ⟨i₁, i₂, h₁₂, h₂, rfl⟩)))
  · rcases (mem_cycleReducedArr_iff hn s).mp hH with
      ⟨i, rfl⟩ | ⟨i₁, i₂, h, rfl⟩ | ⟨i₁, i₂, h₁₂, h₂, rfl⟩
    exacts [by simpa [mem_modHyperplane_coordHyp_iff] using h1 i,
      by simpa [mem_modHyperplane_pairHyp_iff, ← sub_eq_add_neg] using h2 i₁ i₂ h,
      by simpa [mem_modHyperplane_wrapHyp_iff] using h3 i₁ i₂ h₁₂ h₂]
private lemma mem_modComplement_oddRestrictedArr_iff (F : Type*) [CommRing F] {m : ℕ}
    {y : Fin m → F} : y ∈ modComplement F (oddRestrictedArr m) ↔ (∀ i : Fin m, y i ≠ 0) ∧
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → y i₂ - y i₁ ≠ 0) ∧
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → y i₂ + y i₁ ≠ 0) := by
  rw [mem_modComplement_iff]
  refine ⟨fun hy ↦ ⟨fun i ↦ ?_, fun i₁ i₂ h ↦ ?_, fun i₁ i₂ h ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ H hH ↦ ?_⟩
  · simpa [mem_modHyperplane_coordHyp_iff] using
      hy _ (mem_oddRestrictedArr_iff.mpr (Or.inl ⟨i, rfl⟩))
  · simpa [mem_modHyperplane_pairHyp_iff, ← sub_eq_add_neg] using
      hy _ (mem_oddRestrictedArr_iff.mpr (Or.inr (Or.inl ⟨i₁, i₂, h, rfl⟩)))
  · simpa [mem_modHyperplane_pairHyp_iff] using
      hy _ (mem_oddRestrictedArr_iff.mpr (Or.inr (Or.inr ⟨i₁, i₂, h, rfl⟩)))
  · rcases mem_oddRestrictedArr_iff.mp hH with ⟨i, rfl⟩ | ⟨i₁, i₂, h, rfl⟩ | ⟨i₁, i₂, h, rfl⟩
    exacts [by simpa [mem_modHyperplane_coordHyp_iff] using h1 i,
      by simpa [mem_modHyperplane_pairHyp_iff, ← sub_eq_add_neg] using h2 i₁ i₂ h,
      by simpa [mem_modHyperplane_pairHyp_iff] using h3 i₁ i₂ h]

private lemma altEdgeSum_cwWalk_eq_sum (n : ℕ) (hn : 3 ≤ n) (u : Fin n) (k : ℕ) (x : Fin n → ℝ) :
    altEdgeSum (fun e ↦ x (cycleEdgeIdx n hn e)) (cwWalk hn u k).edgeSeq =
      ∑ t : Fin k, (-1 : ℝ) ^ t.1 * x (finAddNat hn u t.1) := by
  induction k generalizing u with
  | zero => simp [cwWalk_zero]
  | succ k ih =>
    have hidx := cycleEdgeIdx_finAddNat hn u (cycleGraph_adj_finAddNat_one hn u)
    rw [cwWalk_succ, Walk.edgeSeq_cons, altEdgeSum_cons, Walk.edgeSeq_copy, hidx,
      ih (finAddNat hn u 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, finAddNat_succ, finAddNat_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ]; ring)
private lemma sum_fin_shift {n a k : ℕ} (hak : a + k ≤ n) (f : Fin n → ℝ) :
    (∑ t : Fin k, f ⟨a + t.1, by omega⟩) = (∑ r : Fin n, if r.1 < a + k then f r else 0) -
      (∑ r : Fin n, if r.1 < a then f r else 0) := by
  have hsub : ∀ r : Fin n, (if r.1 < a + k then f r else 0) - (if r.1 < a then f r else 0) =
      if a ≤ r.1 ∧ r.1 < a + k then f r else 0 := fun r ↦ by split_ifs <;> simp <;> omega
  rw [← Finset.sum_sub_distrib]; simp_rw [hsub, ← Finset.sum_filter]
  exact Finset.sum_bij (fun t _ ↦ ⟨a + t.1, by omega⟩) (fun t _ ↦ by simp [Finset.mem_filter])
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun r hr ↦ ⟨⟨r.1 - a, by have := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _,
      Fin.ext (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)
private lemma sum_prefixAlt_lt_pos {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ n) : (∑ r : Fin n, if r.1 < m then (-1 : ℝ) ^ r.1 * ((prefixAltAffine n).symm y) r
      else 0) = y ⟨m - 1, by omega⟩ := by
  simp_rw [show ∀ r : Fin n, r.1 < m ↔ r ≤ ⟨m - 1, by omega⟩ from
    fun r ↦ by change r.1 < m ↔ r.1 ≤ m - 1; omega]
  exact PiLp.ext_iff.mp ((prefixAltAffine n).apply_symm_apply y) ⟨m - 1, by omega⟩
private lemma altEdgeSum_cwWalk_le {n : ℕ} (hn : 3 ≤ n) (y : EuclideanSpace ℝ (Fin n))
    (u : Fin n) {k : ℕ} (hk1 : 1 ≤ k) (huk : u.1 + k ≤ n) :
    altEdgeSum (fun e ↦ ((prefixAltAffine n).symm y) (cycleEdgeIdx n hn e))
        (cwWalk hn u k).edgeSeq = (-1 : ℝ) ^ u.1 * (y ⟨u.1 + k - 1, by omega⟩ -
      if h : 0 < u.1 then y ⟨u.1 - 1, by omega⟩ else 0) := by
  rw [altEdgeSum_cwWalk_eq_sum]
  have hterm : ∀ t : Fin k, (-1 : ℝ) ^ t.1 * ((prefixAltAffine n).symm y) (finAddNat hn u t.1) =
      (-1 : ℝ) ^ u.1 * ((-1 : ℝ) ^ (u.1 + t.1) *
        ((prefixAltAffine n).symm y) ⟨u.1 + t.1, by omega⟩) := fun t ↦ by
    rw [show finAddNat hn u t.1 = ⟨u.1 + t.1, by omega⟩ from Fin.ext (by
      simp [finAddNat, Nat.mod_eq_of_lt (by omega : u.1 + t.1 < n)]), pow_add, ← mul_assoc,
      ← mul_assoc, neg_one_pow_sq, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_fin_shift huk (fun r ↦ (-1 : ℝ) ^ r.1 * ((prefixAltAffine n).symm y) r),
    sum_prefixAlt_lt_pos y (by omega) huk]
  by_cases hu : 0 < u.1
  · rw [sum_prefixAlt_lt_pos y hu (by omega)]; simp [hu]
  · simp [show u.1 = 0 by omega]
private lemma altEdgeSum_cwWalk_wrap {n : ℕ} (hn : 3 ≤ n) (y : EuclideanSpace ℝ (Fin n))
    {u : Fin n} (hu : 0 < u.1) {k : ℕ} (huk : n < u.1 + k) (hkn : k ≤ n) :
    altEdgeSum (fun e ↦ ((prefixAltAffine n).symm y) (cycleEdgeIdx n hn e))
        (cwWalk hn u k).edgeSeq = (-1 : ℝ) ^ u.1 * (y ⟨n - 1, by omega⟩ - y ⟨u.1 - 1, by omega⟩ +
      (((-1 : ℤ) ^ n : ℤ) : ℝ) * y ⟨u.1 + k - n - 1, by omega⟩) := by
  rw [altEdgeSum_cwWalk_eq_sum]; let m₁ : ℕ := n - u.1; let m₂ : ℕ := u.1 + k - n
  rw [← Equiv.sum_comp (finCongr (show m₁ + m₂ = k by omega)) (fun t : Fin k ↦
    (-1 : ℝ) ^ t.1 * ((prefixAltAffine n).symm y) (finAddNat hn u t.1))]
  simp only [Fin.sum_univ_add, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have hfirst : (∑ i : Fin m₁, (-1 : ℝ) ^ i.1 * ((prefixAltAffine n).symm y) (finAddNat hn u i.1)) =
      (-1 : ℝ) ^ u.1 * (y ⟨n - 1, by omega⟩ - y ⟨u.1 - 1, by omega⟩) := by
    simpa [altEdgeSum_cwWalk_eq_sum, hu, show (⟨u.1 + m₁ - 1, by omega⟩ : Fin n) =
      ⟨n - 1, by omega⟩ from Fin.ext (by dsimp [m₁]; omega)] using
      altEdgeSum_cwWalk_le hn y u (k := m₁) (by omega) (by dsimp [m₁]; omega)
  have hsecond : (∑ j : Fin m₂, (-1 : ℝ) ^ (m₁ + j.1) * ((prefixAltAffine n).symm y)
        (finAddNat hn u (m₁ + j.1))) = (-1 : ℝ) ^ m₁ * y ⟨m₂ - 1, by omega⟩ := by
    have ht : ∀ j : Fin m₂, (-1 : ℝ) ^ (m₁ + j.1) * ((prefixAltAffine n).symm y)
        (finAddNat hn u (m₁ + j.1)) = (-1 : ℝ) ^ m₁ * ((-1 : ℝ) ^ j.1 *
          ((prefixAltAffine n).symm y) (finAddNat hn ⟨0, by omega⟩ j.1)) := fun j ↦ by
      rw [show finAddNat hn u (m₁ + j.1) = finAddNat hn ⟨0, by omega⟩ j.1 from Fin.ext (by
        simp [finAddNat, show u.1 + (m₁ + j.1) = n + j.1 by dsimp [m₁]; omega]), pow_add, mul_assoc]
    simp_rw [ht, ← Finset.mul_sum]
    simpa [altEdgeSum_cwWalk_eq_sum] using congrArg ((-1 : ℝ) ^ m₁ * ·)
      (altEdgeSum_cwWalk_le hn y ⟨0, by omega⟩ (k := m₂) (by dsimp [m₂]; omega)
        (by change 0 + m₂ ≤ n; dsimp [m₂]; omega))
  have hm1_pow : (-1 : ℝ) ^ m₁ = (-1 : ℝ) ^ u.1 * (((-1 : ℤ) ^ n : ℤ) : ℝ) := by
    have h : (-1 : ℝ) ^ m₁ = ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ u.1) * (-1 : ℝ) ^ u.1 := by
      rw [mul_assoc, neg_one_pow_sq, mul_one]
    rw [h, ← pow_add, show m₁ + u.1 = n by dsimp [m₁]; omega, mul_comm]; push_cast; rfl
  rw [hfirst, hsecond, hm1_pow]; simp only [m₂]; ring
private lemma altEdgeSum_cwWalk_iff_reverse {n : ℕ} (hn : 3 ≤ n) (y : EuclideanSpace ℝ (Fin n))
    (es : List (cycleGraph n).edgeSet) {u : Fin n} {k : ℕ}
    (hes : es = (cwWalk hn u k).edgeSeq ∨ es.reverse = (cwWalk hn u k).edgeSeq) :
    altEdgeSum (fun e ↦ ((prefixAltAffine n).symm y) (cycleEdgeIdx n hn e)) es = 0 ↔
      altEdgeSum (fun e ↦ ((prefixAltAffine n).symm y) (cycleEdgeIdx n hn e))
        (cwWalk hn u k).edgeSeq = 0 := by
  rcases hes with h | h
  · rw [h]
  · have hrev := altEdgeSum_reverse
      (fun e ↦ ((prefixAltAffine n).symm y) (cycleEdgeIdx n hn e)) es
    rw [h] at hrev; rw [hrev, zsmul_eq_mul, mul_eq_zero]; simp
private lemma cwWalk_map_coord {n : ℕ} (hn : 3 ≤ n) (es : List (cycleGraph n).edgeSet)
    (hne : es ≠ []) (hnodup : es.Nodup) {u : Fin n} (hu0 : u.1 = 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hes : es = (cwWalk hn u k).edgeSeq ∨ es.reverse = (cwWalk hn u k).edgeSeq) :
    (matchingHyperplane (cycleEdgeIdx n hn) es hne hnodup).map (prefixAltAffine n) =
      coordHyp n ⟨k - 1, by omega⟩ := by
  ext y; rw [AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum,
    altEdgeSum_cwWalk_iff_reverse hn y es hes, altEdgeSum_cwWalk_le hn y u hk1 (by omega),
    mem_coordHyp_iff]; simp [hu0]
private lemma cwWalk_map_pair {n : ℕ} (hn : 3 ≤ n) (es : List (cycleGraph n).edgeSet)
    (hne : es ≠ []) (hnodup : es.Nodup) {u : Fin n} (hu : 0 < u.1) {k : ℕ} (hk1 : 1 ≤ k)
    (huk : u.1 + k ≤ n)
    (hes : es = (cwWalk hn u k).edgeSeq ∨ es.reverse = (cwWalk hn u k).edgeSeq) :
    (matchingHyperplane (cycleEdgeIdx n hn) es hne hnodup).map (prefixAltAffine n) =
      pairHyp n (-1) (by change u.1 - 1 < u.1 + k - 1; omega :
        (⟨u.1 - 1, by omega⟩ : Fin n) < ⟨u.1 + k - 1, by omega⟩) := by
  ext y; rw [AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum,
    altEdgeSum_cwWalk_iff_reverse hn y es hes, altEdgeSum_cwWalk_le hn y u hk1 huk, mem_pairHyp_iff]
  simp [pow_ne_zero u.1 (by norm_num : (-1 : ℝ) ≠ 0), hu, sub_eq_add_neg]
private lemma cwWalk_map_wrap {n : ℕ} (hn : 3 ≤ n) (es : List (cycleGraph n).edgeSet)
    (hne : es ≠ []) (hnodup : es.Nodup) {u : Fin n} (hu : 0 < u.1) {k : ℕ} (huk : n < u.1 + k)
    (hkn : k ≤ n - 1) (hes : es = (cwWalk hn u k).edgeSeq ∨ es.reverse = (cwWalk hn u k).edgeSeq) :
    (matchingHyperplane (cycleEdgeIdx n hn) es hne hnodup).map (prefixAltAffine n) =
      wrapHyp n hn ((-1 : ℤ) ^ n) (by change u.1 + k - n - 1 < u.1 - 1; omega :
        (⟨u.1 + k - n - 1, by omega⟩ : Fin n) < ⟨u.1 - 1, by omega⟩) (by dsimp; omega) := by
  ext y; rw [AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum,
    altEdgeSum_cwWalk_iff_reverse hn y es hes, altEdgeSum_cwWalk_wrap hn y hu huk (by omega),
    mem_wrapHyp_iff]; simp [pow_ne_zero u.1 (by norm_num : (-1 : ℝ) ≠ 0)]
private lemma cycleAllHyp_map_prefixAlt (n : ℕ) (hn : 3 ≤ n) :
    (cycleAllHyp n hn).map (prefixAltAffine n) = coordHyp n ⟨n - 1, by omega⟩ := by
  ext y; rw [AffineHyperplane.mem_map_iff, mem_cycleAllHyp_iff, mem_coordHyp_iff]
  simpa using congrArg (· = (0 : ℝ)) (sum_prefixAlt_lt_pos y (by omega : 0 < n) le_rfl)
private lemma path_cwWalk_realizes {n : ℕ} (hn : 3 ≤ n) (u : Fin n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) : let w := cwWalk hn u k
    ∃ (hes : (cycleGraph n).IsMatchingSequence w.edgeSeq),
      matchingHyperplane (cycleEdgeIdx n hn) w.edgeSeq hes.ne_nil hes.nodup ∈
        matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn) := by
  intro w; have hes := IsMatchingSequence.of_isPath (isPath_cwWalk hn u (k := k) (by omega))
    fun h ↦ by have hlen := Walk.Nil.length_eq_zero h; rw [length_cwWalk] at hlen; omega
  exact ⟨hes, (mem_matchingArrangement_iff _ _).mpr ⟨w.edgeSeq, hes, rfl⟩⟩
private lemma realize_coord_diff_wrap {n : ℕ} (hn : 3 ≤ n) :
    (∀ i : Fin n, i.1 < n - 1 → ∃ H ∈ matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn),
      H.map (prefixAltAffine n) = coordHyp n i) ∧
    (∀ i₁ i₂ : Fin n, ∀ h : i₁ < i₂, ∃ H ∈ matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn),
      H.map (prefixAltAffine n) = pairHyp n (-1) h) ∧
    (∀ i₁ i₂ : Fin n, ∀ (h₁₂ : i₁ < i₂) (h₂ : i₂.1 < n - 1),
      ∃ H ∈ matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn),
        H.map (prefixAltAffine n) = wrapHyp n hn ((-1 : ℤ) ^ n) h₁₂ h₂) := by
  refine ⟨fun i hi ↦ ?_, fun i₁ i₂ h ↦ ?_, fun i₁ i₂ h₁₂ h₂ ↦ ?_⟩
  · obtain ⟨hes, hH⟩ := path_cwWalk_realizes hn ⟨0, by omega⟩ (by omega : 1 ≤ i.1 + 1) (by omega)
    exact ⟨_, hH, cwWalk_map_coord hn _ hes.ne_nil hes.nodup rfl (by omega) (by omega) (Or.inl rfl)⟩
  · have hi12 : i₁.1 < i₂.1 := h; let u : Fin n := ⟨i₁.1 + 1, by omega⟩
    obtain ⟨hes, hH⟩ := path_cwWalk_realizes hn u (by omega : 1 ≤ i₂.1 - i₁.1) (by omega)
    refine ⟨_, hH, (cwWalk_map_pair hn _ hes.ne_nil hes.nodup (u := u) (k := i₂.1 - i₁.1)
      (by dsimp [u]; omega) (by omega) (by dsimp [u]; omega) (Or.inl rfl)).trans (by
      ext y; simp only [mem_pairHyp_iff]
      rw [show (⟨u.1 - 1, by omega⟩ : Fin n) = i₁ from rfl, show (⟨u.1 + (i₂.1 - i₁.1) - 1, _⟩ :
        Fin n) = i₂ from Fin.ext (by dsimp [u]; omega)])⟩
  · have hi12 : i₁.1 < i₂.1 := h₁₂; let u : Fin n := ⟨i₂.1 + 1, by omega⟩
    obtain ⟨hes, hH⟩ := path_cwWalk_realizes hn u (by omega : 1 ≤ n + i₁.1 - i₂.1) (by omega)
    refine ⟨_, hH, (cwWalk_map_wrap hn _ hes.ne_nil hes.nodup (u := u) (k := n + i₁.1 - i₂.1)
      (by dsimp [u]; omega) (by dsimp [u]; omega) (by omega) (Or.inl rfl)).trans (by
      ext y; simp only [mem_wrapHyp_iff]
      rw [show (⟨u.1 + (n + i₁.1 - i₂.1) - n - 1, _⟩ : Fin n) = i₁ from Fin.ext (by
        dsimp [u]; omega), show (⟨u.1 - 1, by omega⟩ : Fin n) = i₂ from rfl])⟩
private lemma map_prefixAlt_matching_mem {n : ℕ} (hn : 3 ≤ n)
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    (hH : H ∈ matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn)) :
    (∃ i, coordHyp n i = H.map (prefixAltAffine n)) ∨
      (∃ i₁ i₂, ∃ h : i₁ < i₂, pairHyp n (-1) h = H.map (prefixAltAffine n)) ∨
      (∃ i₁ i₂, ∃ (h₁₂ : i₁ < i₂) (h₂ : i₂.1 < n - 1),
        wrapHyp n hn ((-1 : ℤ) ^ n) h₁₂ h₂ = H.map (prefixAltAffine n)) := by
  obtain ⟨es, hes, rfl⟩ := (mem_matchingArrangement_iff _ _).mp hH
  rcases (isMatchingSequence_iff _ _).mp hes with ⟨u, v, w, hp, hnil, heq⟩ | ⟨u, w, hcyc, hev, heq⟩
  · obtain rfl : es = w.edgeSeq :=
      List.map_injective_iff.mpr Subtype.val_injective (heq.trans w.map_val_edgeSeq.symm)
    obtain ⟨u₀, k, hk1, hkn, hcw⟩ := path_or_reverse_cwWalk hn hp hnil
    by_cases hu0 : u₀.1 = 0
    · exact Or.inl ⟨_, (cwWalk_map_coord hn _ hes.ne_nil hes.nodup hu0 hk1 (by omega) hcw).symm⟩
    · have hupos := Nat.pos_of_ne_zero hu0; by_cases huk : u₀.1 + k ≤ n
      exacts [Or.inr (Or.inl ⟨_, _, _, (cwWalk_map_pair hn _ hes.ne_nil hes.nodup hupos hk1 huk
        hcw).symm⟩), Or.inr (Or.inr ⟨_, _, _, _, (cwWalk_map_wrap hn _ hes.ne_nil hes.nodup hupos
        (Nat.lt_of_not_le huk) hkn hcw).symm⟩)]
  · obtain rfl : es = w.edgeSeq :=
      List.map_injective_iff.mpr Subtype.val_injective (heq.trans w.map_val_edgeSeq.symm)
    obtain ⟨hlen, hcw⟩ := cycle_length_eq_and_cwWalk hn hcyc
    refine Or.inl ⟨⟨n - 1, by omega⟩, (AffineHyperplane.ext fun y ↦ ?_).symm⟩
    rw [AffineHyperplane.mem_map_iff, mem_matchingHyperplane_iff_altEdgeSum, mem_coordHyp_iff,
      altEdgeSum_cwWalk_iff_reverse hn y w.edgeSeq hcw]
    by_cases hu0 : u.1 = 0
    · rw [altEdgeSum_cwWalk_le hn y u (by omega) (by omega)]; simp [hu0]
    · have hevn : Even n := hlen ▸ hev
      rw [altEdgeSum_cwWalk_wrap hn y (Nat.pos_of_ne_zero hu0) (by omega) le_rfl, hevn.neg_one_pow,
        show (⟨u.1 + n - n - 1, by omega⟩ : Fin n) = ⟨u.1 - 1, by omega⟩ from Fin.ext (by
          dsimp; omega)]
      simp [pow_ne_zero u.1 (by norm_num : (-1 : ℝ) ≠ 0)]
private lemma mapAffine_prefixAlt_even {n : ℕ} (hn : 3 ≤ n) (hev : Even n) :
    mapAffine (prefixAltAffine n) (matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn)) =
      evenReducedArr n hn := by
  obtain ⟨rc, rd, rw_⟩ := realize_coord_diff_wrap hn
  have hpow : (-1 : ℤ) ^ n = 1 := hev.neg_one_pow
  ext H'; rw [mem_mapAffine_iff_exists, evenReducedArr, mem_cycleReducedArr_iff]; constructor
  · rintro ⟨H, hH, rfl⟩; simpa [hpow] using map_prefixAlt_matching_mem hn hH
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, h, rfl⟩ | ⟨i₁, i₂, h₁₂, h₂, rfl⟩)
    · by_cases hi : i.1 < n - 1
      · exact rc i hi
      · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
        let w := (cwWalk hn ⟨0, by omega⟩ n).copy rfl (finAddNat_n hn ⟨0, by omega⟩)
        have hes := IsMatchingSequence.of_isCycle (isCycle_cwWalk hn ⟨0, by omega⟩)
          (by simpa [w, Walk.length_copy, length_cwWalk] using hev)
        refine ⟨matchingHyperplane (cycleEdgeIdx n hn) w.edgeSeq hes.ne_nil hes.nodup,
          (mem_matchingArrangement_iff _ _).mpr ⟨w.edgeSeq, hes, rfl⟩, ?_⟩
        simpa [← hieq] using cwWalk_map_coord hn w.edgeSeq hes.ne_nil hes.nodup
          (u := ⟨0, by omega⟩) rfl (by omega) le_rfl (Or.inl (by simp [w]))
    exacts [rd i₁ i₂ h, by simpa [hpow] using rw_ i₁ i₂ h₁₂ h₂]
private lemma cycleAllHyp_notMem_matchingArrangement {n : ℕ} (hn : 3 ≤ n) (hod : Odd n) :
    cycleAllHyp n hn ∉ matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn) := by
  intro hmem; obtain ⟨es, hes, heq⟩ := (mem_matchingArrangement_iff _ _).mp hmem
  have hp1 := isPrimitiveIntEq_matchingHyperplane (cycleEdgeIdx n hn) hes.ne_nil hes.nodup
  rw [heq] at hp1
  have hp2 := isPrim_of_entry_one (cycleAllVec_ne_zero n hn) ⟨0, by omega⟩ (by simp [cycleAllVec])
  have hall : ∀ e : (cycleGraph n).edgeSet, e ∈ es := fun e ↦ by_contra fun hnot ↦ by
    have h1 : (matchingVecIdx (cycleGraph n) (cycleEdgeIdx n hn) es
        (cycleEdgeIdx n hn e)).natAbs = 1 := by
      rcases hp1.eq_or_neg hp2 with ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv] <;> simp [cycleAllVec]
    rw [matchingVecIdx_apply, Equiv.symm_apply_apply, matchingVec_eq_zero_of_notMem _ hnot] at h1
    simp at h1
  have hcard : n ≤ es.length := by
    have hsub : Finset.univ ⊆ es.toFinset.image (cycleEdgeIdx n hn) := fun i _ ↦
      Finset.mem_image.mpr
        ⟨_, List.mem_toFinset.mpr (hall _), (cycleEdgeIdx n hn).apply_symm_apply i⟩
    simpa using (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (List.toFinset_card_le es))
  rcases (isMatchingSequence_iff _ _).mp hes with ⟨_, _, w, hp, _, hmap⟩ | ⟨_, w, hcyc, hev, _⟩
  · have hlen := (congrArg List.length hmap).trans (Walk.length_edges w)
    have hnod := hp.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hnod; rw [List.length_map] at hlen; omega
  · exact Nat.not_even_iff_odd.mpr hod ((cycle_length_eq_and_cwWalk hn hcyc).1 ▸ hev)
private lemma mapAffine_prefixAlt_odd {n : ℕ} (hn : 3 ≤ n) (hod : Odd n)
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))] : mapAffine (prefixAltAffine n)
      (insert (cycleAllHyp n hn) (matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn))) =
      oddReducedArr n hn := by
  obtain ⟨rc, rd, rw_⟩ := realize_coord_diff_wrap hn
  have hpow : (-1 : ℤ) ^ n = -1 := hod.neg_one_pow
  rw [mapAffine_insert, cycleAllHyp_map_prefixAlt n hn]
  ext H'; rw [Finset.mem_insert, mem_mapAffine_iff_exists, oddReducedArr, mem_cycleReducedArr_iff]
  constructor
  · rintro (rfl | ⟨H, hH, rfl⟩)
    exacts [Or.inl ⟨⟨n - 1, by omega⟩, rfl⟩, by simpa [hpow] using map_prefixAlt_matching_mem hn hH]
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, h, rfl⟩ | ⟨i₁, i₂, h₁₂, h₂, rfl⟩)
    · by_cases hi : i.1 < n - 1
      exacts [Or.inr (rc i hi),
        Or.inl (congrArg (coordHyp n) (Fin.ext (by have := i.2; dsimp; omega)))]
    · exact Or.inr (rd i₁ i₂ h)
    · obtain ⟨H, hH, heq⟩ := rw_ i₁ i₂ h₁₂ h₂; exact Or.inr ⟨H, hH, by rwa [hpow] at heq⟩
private noncomputable def omitLastEquiv (n : ℕ) (hn : 3 ≤ n) :
    ↥(coordHyp n ⟨n - 1, by omega⟩) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) where
  toFun x := WithLp.toLp 2 fun i : Fin (n - 1) ↦ (x.1 : EuclideanSpace ℝ (Fin n)) ⟨i.1, by omega⟩
  invFun z := ⟨WithLp.toLp 2 fun j : Fin n ↦ if h : j.1 < n - 1 then z ⟨j.1, h⟩ else 0,
    (mem_coordHyp_iff _).mpr (by simp)⟩
  left_inv x := Subtype.ext (PiLp.ext fun j ↦ by
    dsimp only; split_ifs with hj; exacts [rfl, (by rw [show j = ⟨n - 1, by omega⟩ from
      Fin.ext (by have := j.2; dsimp; omega), (mem_coordHyp_iff _).mp x.2])])
  right_inv z := PiLp.ext fun i ↦ by simp [i.isLt]
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin (n - 1) ↦ (v.1 : _) ⟨i.1, by omega⟩,
      invFun := fun w ↦ ⟨WithLp.toLp 2 fun j : Fin n ↦ if h : j.1 < n - 1 then w ⟨j.1, h⟩ else 0,
        (mem_direction_coordHyp_iff _).mpr (by simp)⟩,
      left_inv := fun v ↦ Subtype.ext (PiLp.ext fun j ↦ by
        dsimp only; split_ifs with hj; exacts [rfl, (by rw [show j = ⟨n - 1, by omega⟩ from
          Fin.ext (by have := j.2; dsimp; omega), (mem_direction_coordHyp_iff _).mp v.2])]),
      right_inv := fun w ↦ PiLp.ext fun i ↦ by simp [i.isLt],
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl, map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl }
  map_vadd' _ _ := PiLp.ext fun _ ↦ rfl
private lemma omitLastEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n) (z : EuclideanSpace ℝ (Fin (n - 1)))
    (j : Fin n) : (((omitLastEquiv n hn).symm z).1 : EuclideanSpace ℝ (Fin n)) j =
      if h : j.1 < n - 1 then z ⟨j.1, h⟩ else 0 := rfl
private lemma restrictAlong_oddReducedArr {n : ℕ} (hn : 3 ≤ n) :
    restrictAlong (oddReducedArr n hn) (coordHyp n ⟨n - 1, by omega⟩) (omitLastEquiv n hn) =
      oddRestrictedArr (n - 1) := by
  let Hhat := coordHyp n ⟨n - 1, by omega⟩
  let s (z : EuclideanSpace ℝ (Fin (n - 1))) := ((omitLastEquiv n hn).symm z).1
  have hzero : ∀ H ∈ oddReducedArr n hn,
      ((Hhat : Set (EuclideanSpace ℝ (Fin n))) ∩ (H : Set _)).Nonempty := fun H hH ↦
    ⟨0, (mem_coordHyp_iff _).mpr rfl, by
      rcases (mem_cycleReducedArr_iff hn (-1)).mp hH with
        ⟨_, rfl⟩ | ⟨_, _, h, rfl⟩ | ⟨_, _, h₁₂, h₂, rfl⟩
      exacts [(mem_coordHyp_iff _).mpr rfl, (mem_pairHyp_iff (-1) h).mpr (by simp),
        (mem_wrapHyp_iff hn (-1) h₁₂ h₂).mpr (by simp)]⟩
  have heq_ext : ∀ {H} (hne : H ≠ Hhat) (hint : _) K, (∀ z, s z ∈ H ↔ z ∈ K) →
      (restrictHyperplane hne hint).map (omitLastEquiv n hn) = K := fun hne hint K hiff ↦ by
    ext z; rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff]; exact hiff z
  have hcoord : ∀ (i : Fin (n - 1)) z, s z ∈ coordHyp n ⟨i.1, by omega⟩ ↔ z ∈ coordHyp (n - 1) i :=
    fun i z ↦ by simp [s, mem_coordHyp_iff, omitLastEquiv_symm_apply, i.isLt]
  have hdiff : ∀ (i₁ i₂ : Fin (n - 1)) (h : i₁ < i₂) z, s z ∈ pairHyp n (-1)
      (show (⟨i₁.1, by omega⟩ : Fin n) < ⟨i₂.1, by omega⟩ from h) ↔
      z ∈ pairHyp (n - 1) (-1) h := fun i₁ i₂ h z ↦ by
    simp [s, mem_pairHyp_iff, omitLastEquiv_symm_apply, i₁.isLt, i₂.isLt]
  have hsum : ∀ (i₁ i₂ : Fin (n - 1)) (h : i₁ < i₂) z, s z ∈ wrapHyp n hn (-1)
      (show (⟨i₁.1, by omega⟩ : Fin n) < ⟨i₂.1, by omega⟩ from h) i₂.2 ↔
      z ∈ pairHyp (n - 1) 1 h := fun i₁ i₂ h z ↦ by
    simp only [s, mem_wrapHyp_iff, mem_pairHyp_iff, omitLastEquiv_symm_apply, i₁.isLt, i₂.isLt,
      lt_self_iff_false, ↓reduceDIte, zero_sub, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul,
      ← sub_eq_add_neg]; exact ⟨fun h0 ↦ by linarith, fun h0 ↦ by linarith⟩
  ext K; rw [restrictAlong_def, mem_mapAffine_iff, mem_restrictAffine_iff,
    ← AffineHyperplane.map_symm, mem_oddRestrictedArr_iff]
  simp only [(AffineHyperplane.map (omitLastEquiv n hn)).eq_symm_apply]; constructor
  · rintro ⟨H, hH, hne, hint, rfl⟩
    rcases (mem_cycleReducedArr_iff hn (-1)).mp hH with
      ⟨i, rfl⟩ | ⟨i₁, i₂, h, rfl⟩ | ⟨i₁, i₂, h₁₂, h₂, rfl⟩
    · have hi : i.1 < n - 1 := by
        by_contra; exact hne (congrArg (coordHyp n) (Fin.ext (by have := i.2; dsimp; omega)))
      exact Or.inl ⟨⟨i.1, hi⟩, (heq_ext hne hint _ (hcoord ⟨i.1, hi⟩)).symm⟩
    · have hi₁ : i₁.1 < n - 1 := by change i₁.1 < i₂.1 at h; have := i₂.2; omega
      by_cases hi₂ : i₂.1 < n - 1
      · exact Or.inr (Or.inl ⟨⟨i₁.1, hi₁⟩, ⟨i₂.1, hi₂⟩, h,
          (heq_ext hne hint _ (hdiff ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ h)).symm⟩)
      · exact Or.inl ⟨⟨i₁.1, hi₁⟩, (heq_ext hne hint _ fun z ↦ by
          simp [s, mem_pairHyp_iff, mem_coordHyp_iff, omitLastEquiv_symm_apply, hi₁, hi₂]).symm⟩
    · exact Or.inr (Or.inr ⟨⟨i₁.1, lt_trans h₁₂ h₂⟩, ⟨i₂.1, h₂⟩, h₁₂,
        (heq_ext hne hint _ (hsum ⟨i₁.1, lt_trans h₁₂ h₂⟩ ⟨i₂.1, h₂⟩ h₁₂)).symm⟩)
  · have hback : ∀ H ∈ oddReducedArr n hn, ∀ K, (∀ z, s z ∈ H ↔ z ∈ K) →
        ∃ H' ∈ oddReducedArr n hn, ∃ (hne' : H' ≠ Hhat) (hint' : _),
          (restrictHyperplane hne' hint').map (omitLastEquiv n hn) = K := fun H hH K hiff ↦ by
      have hne : H ≠ Hhat := fun heq ↦ let ⟨p, hp⟩ := K.nonempty_set; K.direction_ne_top <|
        Submodule.eq_top_iff'.mpr fun v ↦ (K.1.vadd_mem_iff_mem_direction v hp).mp
          ((hiff _).mp (heq ▸ ((omitLastEquiv n hn).symm (v +ᵥ p)).2))
      exact ⟨H, hH, hne, hzero H hH, heq_ext hne (hzero H hH) K hiff⟩
    rintro (⟨i, rfl⟩ | ⟨i₁, i₂, h, rfl⟩ | ⟨i₁, i₂, h, rfl⟩)
    exacts [hback _ ((mem_cycleReducedArr_iff hn (-1)).mpr (Or.inl ⟨_, rfl⟩)) _ (hcoord i),
      hback _ ((mem_cycleReducedArr_iff hn (-1)).mpr (Or.inr (Or.inl
        ⟨_, _, (h : (⟨i₁.1, by omega⟩ : Fin n) < ⟨i₂.1, by omega⟩), rfl⟩))) _ (hdiff i₁ i₂ h),
      hback _ ((mem_cycleReducedArr_iff hn (-1)).mpr (Or.inr (Or.inr
        ⟨_, _, (h : (⟨i₁.1, by omega⟩ : Fin n) < ⟨i₂.1, by omega⟩), i₂.2, rfl⟩))) _ (hsum i₁ i₂ h)]

end ReducedArrangements

/-! ### 3. Finite-Field Complement Count for the Even-Cycle Arrangement -/

section EvenCycleCount

private def ValidPos (n p : ℕ) : Type :=
  {v : Fin (n - 1) → ℕ //
    (∀ i, 2 ≤ v i ∧ v i < p) ∧ Function.Injective v ∧ ∀ i₁ i₂, i₁ < i₂ → v i₂ ≠ v i₁ + 1}
private abbrev ltPart {n m : ℕ} (f : Fin (n - 1) → Fin m) (j i : Fin (n - 1)) : Prop :=
  f j < f i ∨ (f j = f i ∧ i < j)
private def posOfPart {n m : ℕ} (f : Fin (n - 1) → Fin m) (i : Fin (n - 1)) : ℕ :=
  2 + (f i).1 + (Finset.univ.filter (fun j ↦ ltPart f j i)).card
private lemma ltPart_irrefl {n m : ℕ} {f : Fin (n - 1) → Fin m} {i : Fin (n - 1)} :
    ¬ ltPart f i i := by rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
private lemma ltPart_trans {n m : ℕ} {f : Fin (n - 1) → Fin m} {a b c : Fin (n - 1)}
    (hab : ltPart f a b) (hbc : ltPart f b c) : ltPart f a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  exacts [Or.inl (lt_trans h1 h3), Or.inl (h3 ▸ h1), Or.inl (h1.symm ▸ h3),
    Or.inr ⟨h1.trans h3, lt_trans h4 h2⟩]
private lemma ltPart_total {n m : ℕ} (f : Fin (n - 1) → Fin m) {j i : Fin (n - 1)} (hji : j ≠ i) :
    ltPart f j i ∨ ltPart f i j := by
  rcases lt_trichotomy (f j) (f i) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy j i with hij | rfl | hij
    exacts [Or.inr (Or.inr ⟨h.symm, hij⟩), (hji rfl).elim, Or.inl (Or.inr ⟨h, hij⟩)]
  · exact Or.inr (Or.inl h)
private lemma filter_ltPart_card_lt {n m : ℕ} (f : Fin (n - 1) → Fin m) {j i : Fin (n - 1)}
    (h : ltPart f j i) : (Finset.univ.filter (fun k ↦ ltPart f k j)).card <
      (Finset.univ.filter (fun k ↦ ltPart f k i)).card :=
  Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ltPart_trans (Finset.mem_filter.mp hk).2 h⟩, fun heq ↦ by
        have hj := (Finset.mem_filter (p := fun k ↦ ltPart f k i)).mpr ⟨Finset.mem_univ _, h⟩
        rw [← heq, Finset.mem_filter] at hj; exact ltPart_irrefl hj.2⟩
private lemma ltPart_posOfPart_iff {n m : ℕ} (f : Fin (n - 1) → Fin m) {j i : Fin (n - 1)} :
    ltPart f j i ↔ posOfPart f j < posOfPart f i := ⟨fun h ↦ by
  have hc := filter_ltPart_card_lt f h
  have hle : (f j).1 ≤ (f i).1 := h.elim Nat.le_of_lt fun ⟨h, _⟩ ↦ h ▸ le_rfl
  dsimp only [posOfPart]; omega, fun hlt ↦ (ltPart_total f fun heq ↦ by
    subst heq; exact lt_irrefl _ hlt).resolve_right fun h ↦ by
  have hc := filter_ltPart_card_lt f h
  have hle : (f i).1 ≤ (f j).1 := h.elim Nat.le_of_lt fun ⟨h, _⟩ ↦ h ▸ le_rfl
  dsimp only [posOfPart] at hlt; omega⟩
private lemma posOfPart_valid {n p : ℕ} (hn : 3 ≤ n) (hnp : n < p) (f : Fin (n - 1) → Fin (p - n)) :
    (∀ i, 2 ≤ posOfPart f i ∧ posOfPart f i < p) ∧ Function.Injective (posOfPart f) ∧
      (∀ i₁ i₂, i₁ < i₂ → posOfPart f i₂ ≠ posOfPart f i₁ + 1) := by
  refine ⟨fun i ↦ ?_, fun j i heq ↦ by_contra fun hne ↦ ?_, fun i₁ i₂ h12 hgap ↦ ?_⟩
  · have hsub : Finset.univ.filter (fun j ↦ ltPart f j i) ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact ltPart_irrefl (Finset.mem_filter.mp hj).2,
        Finset.mem_univ _⟩
    have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ i))
    simp only [Finset.card_univ, Fintype.card_fin] at hc; have hfi := (f i).isLt
    dsimp only [posOfPart]; omega
  · rcases ltPart_total f hne with h | h <;> have hlt := (ltPart_posOfPart_iff f).mp h <;> omega
  · rcases lt_trichotomy (f i₁) (f i₂) with hlt | heq | hgt
    · have hc := filter_ltPart_card_lt f (Or.inl hlt); have hval : (f i₁).1 < (f i₂).1 := hlt
      dsimp only [posOfPart] at hgap; omega
    exacts [by have hlt := (ltPart_posOfPart_iff f).mp (Or.inr ⟨heq.symm, h12⟩); omega,
      by have hlt := (ltPart_posOfPart_iff f).mp (Or.inl hgt); omega]
private def Slt {n p : ℕ} (v : ValidPos n p) (i : Fin (n - 1)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun j ↦ v.1 j < v.1 i)
private lemma card_Slt_le {n p : ℕ} (v : ValidPos n p) (i : Fin (n - 1)) :
    (Slt v i).card ≤ v.1 i - 2 := by
  have h : (Slt v i).card ≤ (Finset.Ico 2 (v.1 i)).card :=
    Finset.card_le_card_of_injOn v.1 (fun j hj ↦ by
      simp only [Finset.mem_coe, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨(v.2.1 j).1, hj⟩)) v.2.2.1.injOn
  simpa [Nat.card_Ico] using h
private lemma partOfPos_lt {n p : ℕ} (hn : 3 ≤ n) (hnp : n < p) (v : ValidPos n p)
    (i : Fin (n - 1)) : v.1 i - 2 - (Slt v i).card < p - n := by
  let Sgt := Finset.univ.filter (fun j ↦ v.1 i < v.1 j)
  have hgt : Sgt.card ≤ p - (v.1 i + 1) := by
    have h : Sgt.card ≤ (Finset.Ico (v.1 i + 1) p).card :=
      Finset.card_le_card_of_injOn v.1 (fun j hj ↦ by
        simp only [Finset.mem_coe, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hj, (v.2.1 j).2⟩)) v.2.2.1.injOn
    simpa [Nat.card_Ico] using h
  have hun : Slt v i ∪ Sgt = Finset.univ.erase i := by
    ext j; simp only [Finset.mem_union, Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, ne_eq, ← v.2.2.1.eq_iff, ne_iff_lt_or_gt]
  have hdisj : Disjoint (Slt v i) Sgt := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hsum : (Slt v i).card + Sgt.card = n - 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]; omega
  have h1 := (v.2.1 i).1; have h2 := (v.2.1 i).2; have hle := card_Slt_le v i; omega
private def partOfPos {n p : ℕ} (hn : 3 ≤ n) (hnp : n < p) (v : ValidPos n p) (i : Fin (n - 1)) :
    Fin (p - n) := ⟨v.1 i - 2 - (Slt v i).card, partOfPos_lt hn hnp v i⟩
private lemma ltPart_partOfPos_iff {n p : ℕ} (hn : 3 ≤ n) (hnp : n < p) (v : ValidPos n p)
    (j i : Fin (n - 1)) : ltPart (partOfPos hn hnp v) j i ↔ v.1 j < v.1 i := by
  have hfwd : ∀ a b, v.1 a < v.1 b → ltPart (partOfPos hn hnp v) a b := fun a b hab ↦ by
    let B := Slt v b \ Slt v a
    have hBcard : B.card = (Slt v b).card - (Slt v a).card := Finset.card_sdiff_of_subset
      fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hab⟩
    have hBsub : B.image v.1 ⊆ Finset.Ico (v.1 a) (v.1 b) := fun m hm ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      simp only [B, Slt, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hk; exact Finset.mem_Ico.mpr ⟨hk.2, hk.1⟩
    have hBle : B.card ≤ v.1 b - v.1 a := by
      simpa [Finset.card_image_of_injective B v.2.2.1, Nat.card_Ico] using Finset.card_le_card hBsub
    have ha2 := (v.2.1 a).1; have hb2 := (v.2.1 b).1
    have hca := card_Slt_le v a; have hcb := card_Slt_le v b
    have hle : (partOfPos hn hnp v a).1 ≤ (partOfPos hn hnp v b).1 := by
      dsimp only [partOfPos]; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · have hBeq : Finset.Ico (v.1 a) (v.1 b) = B.image v.1 := (Finset.eq_of_subset_of_card_le hBsub
        (by rw [Finset.card_image_of_injective B v.2.2.1, Nat.card_Ico]
            dsimp only [partOfPos] at heq; omega)).symm
      have hhit : ∀ m, v.1 a ≤ m → m ≤ v.1 b → ∃ x, v.1 x = m := fun m hm1 hm2 ↦
        (eq_or_lt_of_le hm2).elim (fun h ↦ ⟨b, h.symm⟩) fun hmlt ↦
          let ⟨x, _, hx⟩ := Finset.mem_image.mp (hBeq ▸ Finset.mem_Ico.mpr ⟨hm1, hmlt⟩); ⟨x, hx⟩
      have hwalk : ∀ d, v.1 a + d ≤ v.1 b → ∃ y, v.1 y = v.1 a + d ∧ (0 < d → y < a) := by
        intro d; induction d with
        | zero => intro _; exact ⟨a, rfl, fun h0 ↦ (lt_irrefl 0 h0).elim⟩
        | succ d ih =>
          intro hd; obtain ⟨y, hy, hya⟩ := ih (by omega)
          obtain ⟨z, hz⟩ := hhit (v.1 y + 1) (by omega) (by omega)
          have hzy : z < y := by_contra fun hle' ↦
            (eq_or_lt_of_le (not_lt.mp hle')).elim (fun heq ↦ by subst heq; omega)
              (fun hgt' ↦ v.2.2.2 y z hgt' hz)
          refine ⟨z, by omega, fun _ ↦ ?_⟩
          cases d with
          | zero => obtain rfl : y = a := v.2.2.1 (by omega); exact hzy
          | succ _ => exact lt_trans hzy (hya (by omega))
      obtain ⟨y, hy, hya⟩ := hwalk (v.1 b - v.1 a) (by omega)
      exact Or.inr ⟨Fin.ext heq, (v.2.2.1 (by omega : v.1 y = v.1 b)) ▸ hya (by omega)⟩
  refine ⟨fun h ↦ ?_, hfwd j i⟩; rcases lt_trichotomy (v.1 j) (v.1 i) with hlt | heq | hgt
  exacts [hlt, (ltPart_irrefl (v.2.2.1 heq ▸ h)).elim,
    (ltPart_irrefl (ltPart_trans h (hfwd i j hgt))).elim]
private def validPosEquiv {n p : ℕ} (hn : 3 ≤ n) (hnp : n < p) :
    ValidPos n p ≃ (Fin (n - 1) → Fin (p - n)) where
  toFun := partOfPos hn hnp; invFun f := ⟨posOfPart f, posOfPart_valid hn hnp f⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    have hf : Finset.univ.filter (fun j ↦ ltPart (partOfPos hn hnp v) j i) = Slt v i := by
      ext j; simp [ltPart_partOfPos_iff hn hnp v j i, Slt]
    change 2 + (v.1 i - 2 - (Slt v i).card) + _ = v.1 i
    have h1 := (v.2.1 i).1; have h2 := card_Slt_le v i; rw [hf]; omega
  right_inv f := funext fun i ↦ Fin.ext <| by
    have hf : Slt ⟨posOfPart f, posOfPart_valid hn hnp f⟩ i =
        Finset.univ.filter (fun j ↦ ltPart f j i) := by ext j; simp [Slt, ltPart_posOfPart_iff f]
    change posOfPart f i - 2 - (Slt ⟨posOfPart f, posOfPart_valid hn hnp f⟩ i).card = (f i).1
    rw [hf]; dsimp only [posOfPart]; omega
private lemma natCard_zmod_ne_zero (p : ℕ) [NeZero p] : Nat.card {k : ZMod p // k ≠ 0} = p - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
private lemma natCard_modComplement_evenReducedArr {n p : ℕ} (hn : 3 ≤ n) [Fact p.Prime]
    (hnp : n < p) : Nat.card ↥(modComplement (ZMod p) (evenReducedArr n hn)) =
      (p - 1) * (p - n) ^ (n - 1) := by
  have hp2 : 2 < p := (by omega); have h1p : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hcast_eq : ∀ {a b : ℕ}, 2 ≤ a → a < p → b < p →
      ((a : ZMod p) = (b : ZMod p) + 1 ↔ a = b + 1) := fun {a b} _ hap hbp ↦ ⟨fun h ↦ by
    have hv := congrArg ZMod.val
      (h.trans (by push_cast; rfl : (b : ZMod p) + 1 = ((b + 1 : ℕ) : ZMod p)))
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hap] at hv
    rcases lt_or_eq_of_le (by omega : b + 1 ≤ p) with hb1 | hb1
    · rwa [Nat.mod_eq_of_lt hb1] at hv
    · rw [hb1, Nat.mod_self] at hv; omega, by rintro rfl; push_cast; rfl⟩
  let e : ↥(modComplement (ZMod p) (evenReducedArr n hn)) ≃
      {k : ZMod p // k ≠ 0} × ValidPos n p :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        rcases (mem_modComplement_cycleReducedArr_iff (ZMod p) hn 1).mp hy with ⟨h1, h2, h3⟩
        let k := y ⟨n - 1, by omega⟩; let q := fun i : Fin (n - 1) ↦ y ⟨i.1, by omega⟩ / k
        have hbd : ∀ i, 2 ≤ (q i).val ∧ (q i).val < p := fun i ↦ by
          have hz1 : q i ≠ 1 := fun hq ↦ h2 ⟨i.1, by omega⟩ ⟨n - 1, by omega⟩ i.2
            (sub_eq_zero.mpr (by rw [div_eq_one_iff_eq (h1 _)] at hq; exact hq.symm))
          have hq0 : q i ≠ 0 := div_ne_zero (h1 _) (h1 _)
          have hv0 : (q i).val ≠ 0 := fun hv ↦ hq0 (by rw [← ZMod.natCast_zmod_val (q i), hv]; simp)
          have hv1 : (q i).val ≠ 1 := fun hv ↦ hz1 (by rw [← ZMod.natCast_zmod_val (q i), hv]; simp)
          exact ⟨by have := ZMod.val_lt (q i); omega, ZMod.val_lt (q i)⟩
        have hinj : Function.Injective (fun i ↦ (q i).val) := fun i₁ i₂ heq ↦ by
          have hq : q i₁ = q i₂ := by
            rw [← ZMod.natCast_zmod_val (q i₁), ← ZMod.natCast_zmod_val (q i₂)]
            exact congrArg Nat.cast heq
          have heqy := ((div_left_inj₀ (h1 ⟨n - 1, by omega⟩)).mp hq).symm
          exact (lt_trichotomy i₁ i₂).elim (fun h ↦ (h2 _ _ h (sub_eq_zero.mpr heqy)).elim)
            fun h ↦ h.elim id fun h' ↦ (h2 _ _ h' (sub_eq_zero.mpr heqy.symm)).elim
        have hgap : ∀ i₁ i₂, i₁ < i₂ → (q i₂).val ≠ (q i₁).val + 1 := fun i₁ i₂ h12 heq ↦ by
          have hq : q i₂ = q i₁ + 1 := by
            rw [← ZMod.natCast_zmod_val (q i₂), ← ZMod.natCast_zmod_val (q i₁), heq]; push_cast; rfl
          have hmul := congrArg (· * k) hq; dsimp only [q] at hmul
          rw [div_mul_cancel₀ _ (h1 _), add_mul, div_mul_cancel₀ _ (h1 _), one_mul] at hmul
          exact h3 ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩ h12 i₂.2
            (by simp only [Int.cast_one, one_mul]; linear_combination -hmul)
        exact (⟨k, h1 _⟩, ⟨fun i ↦ (q i).val, hbd, hinj, hgap⟩),
      invFun := fun ⟨⟨k, hk⟩, ⟨v, hv⟩⟩ ↦
        ⟨fun r ↦ if h : r.1 < n - 1 then (v ⟨r.1, h⟩ : ZMod p) * k else k, by
          rw [evenReducedArr, mem_modComplement_cycleReducedArr_iff]
          have hvc : ∀ i, (v i : ZMod p).val = v i := fun i ↦ ZMod.val_cast_of_lt (hv.1 i).2
          have hvn0 : ∀ i, (v i : ZMod p) ≠ 0 := fun i h0 ↦ by
            have := hvc i; rw [h0, ZMod.val_zero] at this; have := (hv.1 i).1; omega
          have hvn1 : ∀ i, (v i : ZMod p) ≠ 1 := fun i h1 ↦ by
            have := hvc i; rw [h1, h1p] at this; have := (hv.1 i).1; omega
          refine ⟨fun r ↦ by split_ifs; exacts [mul_ne_zero (hvn0 _) hk, hk],
            fun i₁ i₂ hlt ↦ ?_, fun i₁ i₂ h12 hi₂ ↦ ?_⟩
          · have hlt' : i₁.1 < i₂.1 := hlt; have hi₁ : i₁.1 < n - 1 := by have := i₂.2; omega
            by_cases hi₂ : i₂.1 < n - 1
            · simp only [hi₁, hi₂, ↓reduceDIte, ← sub_mul]
              refine mul_ne_zero (sub_ne_zero.mpr fun heq ↦ ?_) hk
              have hval := (hvc _).symm.trans ((congrArg ZMod.val heq).trans (hvc _))
              exact absurd (congrArg Fin.val (hv.2.1 hval)) (by dsimp; omega)
            · simp only [hi₁, hi₂, ↓reduceDIte, show k - (v ⟨i₁.1, hi₁⟩ : ZMod p) * k =
                (1 - (v _ : ZMod p)) * k by ring]
              exact mul_ne_zero (sub_ne_zero.mpr (hvn1 _).symm) hk
          · have h12' : i₁.1 < i₂.1 := h12; have hi₁ : i₁.1 < n - 1 := by omega
            simp only [lt_self_iff_false, ↓reduceDIte, hi₂, hi₁, Int.cast_one, one_mul,
              show k - (v ⟨i₂.1, hi₂⟩ : ZMod p) * k + (v ⟨i₁.1, hi₁⟩ : ZMod p) * k =
                (1 + (v ⟨i₁.1, hi₁⟩ : ZMod p) - (v ⟨i₂.1, hi₂⟩ : ZMod p)) * k by ring]
            refine mul_ne_zero (fun h0 ↦ ?_) hk
            have heq : (v ⟨i₂.1, hi₂⟩ : ZMod p) = (v ⟨i₁.1, hi₁⟩ : ZMod p) + 1 := by
              linear_combination -h0
            rw [hcast_eq (hv.1 _).1 (hv.1 _).2 (hv.1 _).2] at heq
            exact hv.2.2 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ h12' heq⟩,
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| funext fun r ↦ by
        have h1 := ((mem_modComplement_cycleReducedArr_iff (ZMod p) hn 1).mp hy).1
        dsimp only; split_ifs with hr
        · rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (h1 _)]
        · rw [show r = ⟨n - 1, by omega⟩ from Fin.ext (by have := r.2; dsimp; omega)],
      right_inv := fun ⟨⟨k, hk⟩, ⟨v, hv⟩⟩ ↦ Prod.ext (Subtype.ext (by simp))
        (Subtype.ext <| funext fun i ↦ by simp [i.isLt, hk, ZMod.val_cast_of_lt (hv.1 i).2]) }
  rw [Nat.card_congr e, Nat.card_prod, natCard_zmod_ne_zero p,
    Nat.card_congr (validPosEquiv hn hnp), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

end EvenCycleCount

/-! ### 4. Finite-Field Complement Count for the Odd-Cycle Arrangement and Restriction -/

section OddCycleCount

private lemma odd_two_mul_add_one_le_and_two_ne_zero {n p : ℕ} (hn : 3 ≤ n) [hp : Fact p.Prime]
    (hnp : 2 * n ≤ p) : 2 * n + 1 ≤ p ∧ (2 : ZMod p) ≠ 0 := by
  have hne : p ≠ 2 * n := fun h ↦
    Nat.not_odd_iff_even.mpr (even_two_mul n) (h ▸ hp.out.odd_of_ne_two (by omega))
  refine ⟨by omega, fun h ↦ ?_⟩
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  omega
private abbrev ValidAvoid (p : ℕ) (c₀ : ZMod p) (B₀ : Finset (ZMod p)) (t : ℕ) : Type :=
  {z : Fin t → ZMod p // (∀ i, z i ∉ B₀) ∧ ∀ i₁ i₂, i₁ < i₂ → z i₂ ≠ z i₁ ∧ z i₂ ≠ c₀ - z i₁}
private lemma validAvoid_heq {p : ℕ} {c₁ c₂ : ZMod p} {B₁ B₂ : Finset (ZMod p)} {t : ℕ}
    {z₁ : ValidAvoid p c₁ B₁ t} {z₂ : ValidAvoid p c₂ B₂ t} (hc : c₁ = c₂) (hB : B₁ = B₂)
    (hz : z₁.1 = z₂.1) : HEq z₁ z₂ := by subst hc hB; exact heq_of_eq (Subtype.ext hz)
private def sigma_validAvoid_ext (p : ℕ) [NeZero p] (c₀ : ZMod p) (B₀ : Finset (ZMod p)) (t : ℕ) :
    ValidAvoid p c₀ B₀ (t + 1) ≃
      Σ x : ↥(Finset.univ \ B₀), ValidAvoid p c₀ (insert x.1 (insert (c₀ - x.1) B₀)) t where
  toFun z := ⟨⟨z.1 0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, z.2.1 0⟩⟩,
    ⟨Fin.tail z.1, fun j ↦ by
      have ⟨h1, h2⟩ := z.2.2 0 j.succ (Fin.succ_pos j)
      simp only [Finset.mem_insert, not_or, Fin.tail]; exact ⟨h1, h2, z.2.1 j.succ⟩,
    fun j₁ j₂ hlt ↦ z.2.2 j₁.succ j₂.succ (Fin.succ_lt_succ_iff.mpr hlt)⟩⟩
  invFun p_ := ⟨Fin.cons p_.1.1 p_.2.1, fun i ↦ Fin.cases (Finset.mem_sdiff.mp p_.1.2).2
    (fun j hmem ↦ (p_.2.2.1 j) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))) i,
    fun i₁ i₂ hlt ↦ by
      revert i₂ hlt; refine Fin.cases ?_ (fun j₁ i₂ ↦ ?_) i₁
      · refine Fin.cases (fun h ↦ (lt_irrefl 0 h).elim) (fun j₂ _ ↦ ?_)
        have hw := p_.2.2.1 j₂; simp only [Finset.mem_insert, not_or] at hw; exact ⟨hw.1, hw.2.1⟩
      · exact Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim)
          (fun j₂ h ↦ p_.2.2.2 j₁ j₂ (Fin.succ_lt_succ_iff.mp h)) i₂⟩
  left_inv z := Subtype.ext (Fin.cons_self_tail z.1)
  right_inv := fun ⟨⟨x, _⟩, ⟨w, _⟩⟩ ↦ Sigma.ext (Subtype.ext (by simp [Fin.cons_zero]))
    (validAvoid_heq rfl (by simp [Fin.cons_zero]) (by simp [Fin.tail_cons]))
private lemma natCard_validAvoid {p : ℕ} [Fact p.Prime] :
    ∀ (t : ℕ) (c₀ : ZMod p) (B₀ : Finset (ZMod p)),
      (∀ x, x ∉ B₀ → c₀ - x ∉ B₀ ∧ x ≠ c₀ - x) → B₀.card + 2 * t ≤ p →
      Nat.card (ValidAvoid p c₀ B₀ t) = ∏ r ∈ Finset.range t, (p - (B₀.card + 2 * r))
  | 0, c₀, B₀, _, _ => by
    have : Unique (ValidAvoid p c₀ B₀ 0) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩,
        fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩; simp
  | t + 1, c₀, B₀, hB, _ => by
    have ih : ∀ x : ↥(Finset.univ \ B₀),
        Nat.card (ValidAvoid p c₀ (insert x.1 (insert (c₀ - x.1) B₀)) t) =
          ∏ r ∈ Finset.range t, (p - (B₀.card + 2 * (r + 1))) := fun x ↦ by
      have hxB : x.1 ∉ B₀ := (Finset.mem_sdiff.mp x.2).2
      have ⟨hcxB, hxcx⟩ := hB x.1 hxB
      have hcard : (insert x.1 (insert (c₀ - x.1) B₀)).card = B₀.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hxB, hxcx]), Finset.card_insert_of_notMem hcxB]
      have hB' : ∀ y, y ∉ insert x.1 (insert (c₀ - x.1) B₀) →
          c₀ - y ∉ insert x.1 (insert (c₀ - x.1) B₀) ∧ y ≠ c₀ - y := fun y hy ↦ by
        simp only [Finset.mem_insert, not_or] at hy ⊢; have ⟨hcyB, hycy⟩ := hB y hy.2.2
        exact ⟨⟨fun h ↦ hy.2.1 (by linear_combination -h),
          fun h ↦ hy.1 (by linear_combination -h), hcyB⟩, hycy⟩
      rw [natCard_validAvoid t c₀ _ hB' (by rw [hcard]; omega), hcard]
      exact Finset.prod_congr rfl fun r _ ↦ by congr 1; omega
    rw [Nat.card_congr (sigma_validAvoid_ext p c₀ B₀ t), Nat.card_sigma]; simp_rw [ih]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_comm, Finset.prod_range_succ']; simp
private lemma natCard_modComplement_oddRestrictedArr {n p : ℕ} (hn : 3 ≤ n) [Fact p.Prime]
    (hnp : 2 * n ≤ p) : Nat.card ↥(modComplement (ZMod p) (oddRestrictedArr (n - 1))) =
      ∏ r ∈ Finset.range (n - 1), (p - (2 * r + 1)) := by
  have ⟨_, h2ne⟩ := odd_two_mul_add_one_le_and_two_ne_zero hn hnp
  let e : ↥(modComplement (ZMod p) (oddRestrictedArr (n - 1))) ≃ ValidAvoid p 0 {0} (n - 1) :=
    ⟨fun ⟨z, hz⟩ ↦ let ⟨h1, h2, h3⟩ := (mem_modComplement_oddRestrictedArr_iff (ZMod p)).mp hz
        ⟨z, fun i ↦ by simpa using h1 i, fun i₁ i₂ h ↦
          ⟨sub_ne_zero.mp (h2 i₁ i₂ h), fun heq ↦ h3 i₁ i₂ h (by linear_combination heq)⟩⟩,
      fun ⟨z, hz1, hz2⟩ ↦ ⟨z, (mem_modComplement_oddRestrictedArr_iff (ZMod p)).mpr
        ⟨fun i ↦ by simpa using hz1 i, fun i₁ i₂ h ↦ sub_ne_zero.mpr (hz2 i₁ i₂ h).1,
          fun i₁ i₂ h heq ↦ (hz2 i₁ i₂ h).2 (by linear_combination heq)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hB : ∀ x : ZMod p, x ∉ ({0} : Finset (ZMod p)) →
      (0 - x ∉ ({0} : Finset (ZMod p)) ∧ x ≠ 0 - x) := fun x hx ↦ by
    simp only [Finset.mem_singleton] at hx ⊢
    exact ⟨by simpa using hx, fun h ↦ mul_ne_zero h2ne hx (by linear_combination h)⟩
  rw [Nat.card_congr e, natCard_validAvoid (n - 1) 0 {0} hB (by simp; omega)]
  exact Finset.prod_congr rfl fun r _ ↦ by simp [add_comm]
private lemma natCard_modComplement_oddReducedArr {n p : ℕ} (hn : 3 ≤ n) [Fact p.Prime]
    (hnp : 2 * n ≤ p) : Nat.card ↥(modComplement (ZMod p) (oddReducedArr n hn)) =
      (p - 1) * (p - n) * ∏ r ∈ Finset.range (n - 2), (p - (2 * r + 3)) := by
  have ⟨h2np, h2ne⟩ := odd_two_mul_add_one_le_and_two_ne_zero hn hnp
  let e1 : ↥(modComplement (ZMod p) (oddReducedArr n hn)) ≃
      Σ k : {k : ZMod p // k ≠ 0}, ValidAvoid p k.1 {0, k.1} (n - 1) :=
    { toFun := fun ⟨y, hy⟩ ↦ by
        rcases (mem_modComplement_cycleReducedArr_iff (ZMod p) hn (-1)).mp hy with ⟨h1, h2, h3⟩
        refine ⟨⟨y ⟨n - 1, by omega⟩, h1 _⟩, ⟨fun i ↦ y ⟨i.1, by omega⟩, fun i ↦ by
          simpa [not_or] using ⟨h1 _, fun heq ↦ h2 ⟨i.1, by omega⟩ ⟨n - 1, by omega⟩ i.2
            (sub_eq_zero.mpr heq.symm)⟩, fun i₁ i₂ h ↦ ⟨sub_ne_zero.mp (h2 _ _ h), fun heq ↦
            h3 ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩ h i₂.2 (by simp; linear_combination -heq)⟩⟩⟩,
      invFun := fun ⟨⟨k, hk⟩, ⟨z, hz1, hz2⟩⟩ ↦
        ⟨fun r ↦ if h : r.1 < n - 1 then z ⟨r.1, h⟩ else k, by
          rw [oddReducedArr, mem_modComplement_cycleReducedArr_iff]
          have hzk : ∀ i, z i ≠ 0 ∧ z i ≠ k := fun i ↦ by
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hz1 i
          refine ⟨fun r ↦ by split_ifs; exacts [(hzk _).1, hk], fun i₁ i₂ h ↦ ?_,
            fun i₁ i₂ h hi₂ ↦ ?_⟩
          · have h' : i₁.1 < i₂.1 := h; have hi₁ : i₁.1 < n - 1 := by have := i₂.2; omega
            by_cases hi₂ : i₂.1 < n - 1
            · simp only [hi₁, hi₂, ↓reduceDIte, sub_ne_zero]; exact (hz2 _ _ h').1
            · simp only [hi₁, hi₂, ↓reduceDIte, sub_ne_zero]; exact (hzk _).2.symm
          · have h' : i₁.1 < i₂.1 := h; have hi₁ : i₁.1 < n - 1 := by omega
            simp only [lt_self_iff_false, ↓reduceDIte, hi₂, hi₁, Int.cast_neg, Int.cast_one,
              neg_one_mul]
            exact fun h0 ↦ (hz2 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ h').2 (by linear_combination -h0)⟩,
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| funext fun r ↦ by
        dsimp only; split_ifs with hr; exacts [rfl,
          by rw [show r = ⟨n - 1, by omega⟩ from Fin.ext (by have := r.2; dsimp; omega)]],
      right_inv := fun ⟨⟨k, _⟩, ⟨z, _⟩⟩ ↦ Sigma.ext (Subtype.ext (by simp))
        (validAvoid_heq (by simp) (by simp) (funext fun i ↦ by simp [i.isLt])) }
  have hfiber : ∀ k : {k : ZMod p // k ≠ 0}, Nat.card (ValidAvoid p k.1 {0, k.1} (n - 1)) =
      (p - n) * ∏ r ∈ Finset.range (n - 2), (p - (2 * r + 3)) := fun ⟨k, hk⟩ ↦ by
    let h : ZMod p := (2 : ZMod p)⁻¹ * k
    have hh2 : (2 : ZMod p) * h = k := by simp [h, h2ne]
    have hh2_eq : h + h = k := (two_mul h).symm.trans hh2
    have hh0 : h ≠ 0 := fun h0 ↦ hk (by rw [← hh2, h0, mul_zero])
    have hhk : h ≠ k := fun heq ↦ hk (by rw [heq] at hh2_eq; linear_combination hh2_eq)
    let B₃ : Finset (ZMod p) := insert h {0, k}
    have hB₃_card : B₃.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hh0, hhk]), Finset.card_pair hk.symm]
    have hB₃ : ∀ x, x ∉ B₃ → k - x ∉ B₃ ∧ x ≠ k - x := fun x hx ↦ by
      simp only [B₃, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
      refine ⟨⟨fun h1 ↦ hx.1 (by rw [← hh2_eq] at h1; linear_combination -h1),
        fun h1 ↦ hx.2.2 (by linear_combination -h1), fun h1 ↦ hx.2.1 (by linear_combination -h1)⟩,
        fun h1 ↦ hx.1 <| mul_left_cancel₀ h2ne <|
          (show (2 : ZMod p) * x = k by rw [two_mul]; linear_combination h1).trans hh2.symm⟩
    let split : ValidAvoid p k {0, k} (n - 1) ≃
        ValidAvoid p k B₃ (n - 1) ⊕ (Fin ((n - 2) + 1) × ValidAvoid p k B₃ (n - 2)) := by
      let eFin : Fin (n - 1) ≃ Fin ((n - 2) + 1) := finCongr (by omega)
      let c1 : {z : ValidAvoid p k {0, k} (n - 1) // ∀ i, z.1 i ≠ h} ≃ ValidAvoid p k B₃ (n - 1) :=
        ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, fun i ↦ Finset.mem_insert.not.mpr (not_or.mpr ⟨hz i, z.2.1 i⟩),
          z.2.2⟩, fun z ↦ ⟨⟨z.1, fun i hm ↦ z.2.1 i (Finset.mem_insert_of_mem hm), z.2.2⟩,
          fun i heq ↦ z.2.1 i (heq ▸ Finset.mem_insert_self _ _)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let chooseIdx (z : ValidAvoid p k {0, k} (n - 1)) (hz : ∃ i₀, z.1 i₀ = h) := eFin hz.choose
      have hchooseIdx : ∀ (z : ValidAvoid p k {0, k} (n - 1)) (hz : ∃ i₀, z.1 i₀ = h),
          z.1 (eFin.symm (chooseIdx z hz)) = h := fun z hz ↦ by simp [chooseIdx, hz.choose_spec]
      let c2Inv : (Fin ((n - 2) + 1) × ValidAvoid p k B₃ (n - 2)) →
          {z : ValidAvoid p k {0, k} (n - 1) // ∃ i₀, z.1 i₀ = h} := fun ⟨i₀, w⟩ ↦ by
        have hw : ∀ j, w.1 j ≠ h := fun j heq ↦ w.2.1 j (heq ▸ Finset.mem_insert_self _ _)
        refine ⟨⟨fun i ↦ Fin.insertNth (α := fun _ ↦ ZMod p) i₀ h w.1 (eFin i),
          fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩, ⟨eFin.symm i₀, by simp⟩⟩
        · dsimp only; by_cases heq : eFin i = i₀
          · rw [heq, Fin.insertNth_apply_same]; simp [hh0, hhk]
          · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq heq; rw [← hj, Fin.insertNth_apply_succAbove]
            exact fun hm ↦ w.2.1 j (Finset.mem_insert_of_mem hm)
        · dsimp only; have he : eFin i₁ < eFin i₂ := hi; rcases eq_or_ne (eFin i₁) i₀ with h1 | h1
          · obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq (ne_of_gt (h1 ▸ he))
            rw [h1, ← hj₂, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            exact ⟨hw j₂, fun eqk ↦ hw j₂ (by linear_combination eqk - hh2_eq)⟩
          · obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq h1
            rcases eq_or_ne (eFin i₂) i₀ with h2 | h2
            · rw [← hj₁, h2, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              exact ⟨(hw j₁).symm, fun eqk ↦ hw j₁ (by linear_combination eqk - hh2_eq)⟩
            · obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq h2
              rw [← hj₁, ← hj₂, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
              exact w.2.2 j₁ j₂ (Fin.succAbove_lt_succAbove_iff.mp (by rw [hj₁, hj₂]; exact he))
      let c2 : {z : ValidAvoid p k {0, k} (n - 1) // ∃ i₀, z.1 i₀ = h} ≃
          (Fin ((n - 2) + 1) × ValidAvoid p k B₃ (n - 2)) :=
        { toFun := fun ⟨z, hz⟩ ↦ by
            have huniq : ∀ i₁ i₂, z.1 i₁ = h → z.1 i₂ = h → i₁ = i₂ := fun i₁ i₂ h1 h2 ↦
              (lt_trichotomy i₁ i₂).elim (fun hlt ↦ ((z.2.2 i₁ i₂ hlt).1 (by rw [h1, h2])).elim)
                fun h' ↦ h'.elim id fun hgt ↦ ((z.2.2 i₂ i₁ hgt).1 (by rw [h1, h2])).elim
            let i₀ := chooseIdx z hz
            exact (i₀, ⟨fun j ↦ z.1 (eFin.symm (i₀.succAbove j)), fun j ↦
              Finset.mem_insert.not.mpr (not_or.mpr ⟨fun heq ↦ i₀.succAbove_ne j
                (eFin.symm.injective (huniq _ _ heq (hchooseIdx z hz))), z.2.1 _⟩),
              fun j₁ j₂ hj ↦ z.2.2 _ _ (Fin.succAbove_lt_succAbove_iff.mpr hj :
                i₀.succAbove j₁ < i₀.succAbove j₂)⟩),
          invFun := c2Inv,
          left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by
            dsimp only [c2Inv]; by_cases heq : eFin i = chooseIdx z hz
            · rw [heq, Fin.insertNth_apply_same, ← hchooseIdx z hz, ← heq, eFin.symm_apply_apply]
            · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq heq
              rw [← hj, Fin.insertNth_apply_succAbove, hj, eFin.symm_apply_apply],
          right_inv := fun ⟨i₀, ⟨w, hw⟩⟩ ↦ by
            have hj₀ : chooseIdx (c2Inv (i₀, ⟨w, hw⟩)).1 (c2Inv (i₀, ⟨w, hw⟩)).2 = i₀ := by
              by_contra hne; obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
              have hspec := hchooseIdx (c2Inv (i₀, ⟨w, hw⟩)).1 (c2Inv (i₀, ⟨w, hw⟩)).2
              dsimp only [c2Inv] at hspec
              rw [eFin.apply_symm_apply, ← hj, Fin.insertNth_apply_succAbove] at hspec
              exact hw.1 j (hspec ▸ Finset.mem_insert_self _ _)
            exact Prod.ext hj₀ (Subtype.ext <| funext fun j ↦ by
              dsimp only [c2Inv]; rw [hj₀, eFin.apply_symm_apply, Fin.insertNth_apply_succAbove]) }
      exact (Equiv.sumCompl (fun z : ValidAvoid p k {0, k} (n - 1) ↦ ∀ i, z.1 i ≠ h)).symm.trans
        (Equiv.sumCongr c1 ((Equiv.subtypeEquivRight fun _ ↦ not_forall_not).trans c2))
    have hc1 : Nat.card (ValidAvoid p k B₃ (n - 1)) =
        (p - (2 * n - 1)) * ∏ r ∈ Finset.range (n - 2), (p - (2 * r + 3)) := by
      rw [natCard_validAvoid (n - 1) k B₃ hB₃ (by rw [hB₃_card]; omega), hB₃_card,
        show n - 1 = (n - 2) + 1 by omega, Finset.prod_range_succ, mul_comm]
      exact congrArg₂ (· * ·) (by congr 1; omega) (Finset.prod_congr rfl fun r _ ↦ by ring_nf)
    have hc2 : Nat.card (Fin ((n - 2) + 1) × ValidAvoid p k B₃ (n - 2)) =
        (n - 1) * ∏ r ∈ Finset.range (n - 2), (p - (2 * r + 3)) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
        natCard_validAvoid (n - 2) k B₃ hB₃ (by rw [hB₃_card]; omega), hB₃_card]
      exact congrArg₂ (· * ·) (by omega) (Finset.prod_congr rfl fun r _ ↦ by ring_nf)
    rw [Nat.card_congr split, Nat.card_sum, hc1, hc2, ← add_mul]; congr 1; omega
  rw [Nat.card_congr e1, Nat.card_sigma]; simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_zmod_ne_zero p,
    smul_eq_mul, ← mul_assoc]

end OddCycleCount

/-! ### 5. Main Theorems: Proposition 1 for Even and Odd Cycles -/

section MainTheorems

/-- **Proposition 1 (Even Cycle, §2)**: for every even cycle `cycleGraph n` (`3 ≤ n`, `Even n`)
and edge indexing `edgeIdx : (cycleGraph n).edgeSet ≃ Fin n`,
`χ_{MA(C_n)}(x) = (x - 1)(x - n)^{n - 1}`. -/
theorem charPolySet_matchingArrangement_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (hev : Even n)
    (edgeIdx : (cycleGraph n).edgeSet ≃ Fin n) :
    charPolySet (matchingArrangement (cycleGraph n) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (n : ℤ)) ^ (n - 1) := by
  rw [charPolySet_matchingArrangement_congr (cycleGraph n) edgeIdx (cycleEdgeIdx n hn),
    ← charPolySet_mapAffine (prefixAltAffine n), mapAffine_prefixAlt_even hn hev]
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_cycleReducedArr n hn 1)
    (N₀ := n + 1) fun p _ hp ↦ ?_
  change (Nat.card ↥(modComplement (ZMod p) (evenReducedArr n hn)) : ℤ) = _
  rw [natCard_modComplement_evenReducedArr hn (by omega)]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : n ≤ p), Nat.cast_one]

/-- **Proposition 1 (Odd Cycle, §2)**: for every odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`) and
edge indexing `edgeIdx : (cycleGraph n).edgeSet ≃ Fin n`,
`χ_{MA(C_n)}(x) = (x - (n - 1)) * ∏ r ∈ range (n - 1), (x - (2 * r + 1))`. -/
theorem charPolySet_matchingArrangement_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hod : Odd n)
    (edgeIdx : (cycleGraph n).edgeSet ≃ Fin n) :
    charPolySet (matchingArrangement (cycleGraph n) edgeIdx) =
      (Polynomial.X - Polynomial.C ((n - 1 : ℕ) : ℤ)) *
        ∏ r ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C ((2 * r + 1 : ℕ) : ℤ)) := by
  classical
  have hHhat : coordHyp n ⟨n - 1, by omega⟩ ∈ oddReducedArr n hn :=
    (mem_cycleReducedArr_iff hn (-1)).mpr (Or.inl ⟨⟨n - 1, by omega⟩, rfl⟩)
  have herase : (oddReducedArr n hn).erase (coordHyp n ⟨n - 1, by omega⟩) =
      mapAffine (prefixAltAffine n) (matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn)) := by
    rw [← mapAffine_prefixAlt_odd hn hod, ← cycleAllHyp_map_prefixAlt n hn, ← mapAffine_erase,
      Finset.erase_insert (cycleAllHyp_notMem_matchingArrangement hn hod)]
  have hdel := charPolySet_eq_sub_restrictAlong hHhat (omitLastEquiv n hn)
  rw [herase, charPolySet_mapAffine, restrictAlong_oddReducedArr hn] at hdel
  have hMA : charPolySet (matchingArrangement (cycleGraph n) (cycleEdgeIdx n hn)) =
      charPolySet (oddReducedArr n hn) + charPolySet (oddRestrictedArr (n - 1)) := by
    linear_combination -hdel
  let Qmid : Polynomial ℤ := ∏ r ∈ Finset.range (n - 2), (X - C ((2 * r + 3 : ℕ) : ℤ))
  let Prest : Polynomial ℤ := ∏ r ∈ Finset.range (n - 1), (X - C ((2 * r + 1 : ℕ) : ℤ))
  have hS : charPolySet (oddReducedArr n hn) = (X - 1) * (X - C (n : ℤ)) * Qmid := by
    refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_cycleReducedArr n hn (-1))
      (N₀ := 2 * n) fun p _ hp ↦ ?_
    change (Nat.card ↥(modComplement (ZMod p) (oddReducedArr n hn)) : ℤ) = _
    rw [natCard_modComplement_oddReducedArr hn hp]
    simp only [Qmid, eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_prod, Nat.cast_mul,
      Nat.cast_prod, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : n ≤ p),
      Nat.cast_one]
    exact congrArg _ (Finset.prod_congr rfl fun r hr ↦ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hr; omega : 2 * r + 3 ≤ p)])
  have hR : charPolySet (oddRestrictedArr (n - 1)) = Prest := by
    refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_oddRestrictedArr (n - 1))
      (N₀ := 2 * n) fun p _ hp ↦ ?_
    rw [natCard_modComplement_oddRestrictedArr hn hp]; simp only [Prest, eval_prod, eval_sub,
      eval_X, eval_C, Nat.cast_prod]; exact Finset.prod_congr rfl fun r hr ↦ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hr; omega : 2 * r + 1 ≤ p)]
  have hPrest : Prest = Qmid * (X - 1) := by
    dsimp only [Prest, Qmid]; rw [show n - 1 = (n - 2) + 1 by omega, Finset.prod_range_succ']
    simp only [mul_zero, zero_add, Nat.cast_one, C_1]
    exact congrArg (· * (X - 1))
      (Finset.prod_congr rfl fun r _ ↦ by rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega])
  have hC : X - C ((n - 1 : ℕ) : ℤ) = X - C (n : ℤ) + 1 := by
    rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, map_sub, map_one]; ring
  change _ = (X - C ((n - 1 : ℕ) : ℤ)) * Prest
  rw [charPolySet_matchingArrangement_congr (cycleGraph n) edgeIdx (cycleEdgeIdx n hn),
    hMA, hS, hR, hPrest, hC]; ring

/-- Concrete witness for Proposition 1 (`n = 3`):
`χ_{MA(C_3)}(x) = (x - 1)(x - 2)(x - 3)`. -/
theorem charPolySet_matchingArrangement_cycleGraph_three
    (edgeIdx : (cycleGraph 3).edgeSet ≃ Fin 3) :
    charPolySet (matchingArrangement (cycleGraph 3) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) := by
  rw [charPolySet_matchingArrangement_cycleGraph_odd (by omega) (by decide : Odd 3) edgeIdx]
  norm_num [Finset.prod_range_succ]; ring

/-- Concrete witness for Proposition 1 (`n = 4`):
`χ_{MA(C_4)}(x) = (x - 1)(x - 4)^3`. -/
theorem charPolySet_matchingArrangement_cycleGraph_four
    (edgeIdx : (cycleGraph 4).edgeSet ≃ Fin 4) :
    charPolySet (matchingArrangement (cycleGraph 4) edgeIdx) =
      (Polynomial.X - 1) * (Polynomial.X - 4) ^ 3 := by
  rw [charPolySet_matchingArrangement_cycleGraph_even (by omega) (by decide : Even 4) edgeIdx]
  norm_num

end MainTheorems

end Papers.arxiv_2411_19351
