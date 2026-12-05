/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03113.SeparationFamilyBase

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Computability.Enumeration.Code

/-!
# Two-Ended Computable Trees Separating the Halting Problem

Formalizes Example 3.7 (`L367–395`) of *Paths, Ends and The Separation Problem for Infinite Graphs*
(`arXiv:2409.03113`, `main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `haltsWithin`, `haltsAt`: step-bounded halting predicates on `ℕ` shifted so stage `0` never halts.
* `tailTree`, `tailTreeEdge`, `isUniformlyHighlyComputable_tailTree`, `isTree_tailTree`,
  `isTree_toGraph_tailTree`, `connected_tailTree`, `ends_tailTree_eq_two`,
  `tailTree_sep_bound`, `tailTree_evaln_of_sep`, `tailTreeEdge_mem_sep_iff`.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-- `haltsWithin e s` holds iff `0 < s` and program `e` halts on `e` within `s - 1` steps. -/
def haltsWithin (e s : ℕ) : Bool :=
  decide (0 < s) && ((Nat.Partrec.Code.ofNatCode e).evaln (s - 1) e).isSome

/-- Unfolding characterization of `haltsWithin`. -/
theorem haltsWithin_def (e s : ℕ) :
    haltsWithin e s =
      (decide (0 < s) && ((Nat.Partrec.Code.ofNatCode e).evaln (s - 1) e).isSome) := by rfl

@[simp] theorem haltsWithin_zero (e : ℕ) : haltsWithin e 0 = false := by simp [haltsWithin]

@[simp] theorem haltsWithin_one (e : ℕ) : haltsWithin e 1 = false := by
  simp only [haltsWithin, Nat.lt_one_iff, decide_true, Bool.true_and, Nat.sub_self]
  cases h : (Nat.Partrec.Code.ofNatCode e).evaln 0 e with
  | none => rfl | some y => exact False.elim (Nat.not_lt_zero e (Nat.Partrec.Code.evaln_bound h))

theorem haltsWithin_mono {e s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (hs : haltsWithin e s₁ = true) :
    haltsWithin e s₂ = true := by
  simp only [haltsWithin, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hs ⊢
  exact ⟨lt_of_lt_of_le hs.1 hle, hs.2.choose,
    Nat.Partrec.Code.evaln_mono (Nat.sub_le_sub_right hle 1) hs.2.choose_spec⟩

theorem exists_haltsWithin_iff {e : ℕ} :
    (∃ s, haltsWithin e s = true) ↔ e ∈ Nat.Partrec.diagonalHaltingSet := by
  rw [Nat.Partrec.mem_diagonalHaltingSet, Part.dom_iff_mem]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · simp only [haltsWithin, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hs
    exact ⟨hs.2.choose, Nat.Partrec.Code.evaln_sound hs.2.choose_spec⟩
  · obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    refine ⟨k + 1, ?_⟩
    simp only [haltsWithin, Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_sub_cancel,
      Option.isSome_iff_exists]
    exact ⟨y, by simpa [Nat.Partrec.Code.ofNatCode_eq] using hk⟩

/-- `haltsAt e s` holds iff program `e` halts on `e` for the first time at step `s`. -/
def haltsAt (e s : ℕ) : Bool := !haltsWithin e (s - 1) && haltsWithin e s

/-- Unfolding characterization of `haltsAt`. -/
theorem haltsAt_def (e s : ℕ) :
    haltsAt e s = (!haltsWithin e (s - 1) && haltsWithin e s) := by rfl

theorem two_le_of_haltsAt {e s : ℕ} (hs : haltsAt e s = true) : 2 ≤ s := by
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_not_lt hlt) with rfl | rfl <;>
    simp [haltsAt] at hs

theorem haltsAt_unique {e s₁ s₂ : ℕ} (h₁ : haltsAt e s₁ = true) (h₂ : haltsAt e s₂ = true) :
    s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · have := haltsWithin_mono (by omega : s₁ ≤ s₂ - 1) ((Bool.and_eq_true ..).mp h₁).2
    simp [haltsAt, this] at h₂
  · rfl
  · have := haltsWithin_mono (by omega : s₂ ≤ s₁ - 1) ((Bool.and_eq_true ..).mp h₂).2
    simp [haltsAt, this] at h₁

theorem exists_haltsAt_iff {e : ℕ} :
    (∃ s, haltsAt e s = true) ↔ e ∈ Nat.Partrec.diagonalHaltingSet := by
  classical
  rw [← exists_haltsWithin_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, ((Bool.and_eq_true ..).mp hs).2⟩, fun hex ↦ ?_⟩
  let s₀ := Nat.find hex; have hs₀ : haltsWithin e s₀ = true := Nat.find_spec hex
  have h0 : 0 < s₀ := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, haltsWithin_zero] at hs₀; exact Bool.false_ne_true hs₀
  have hprev : haltsWithin e (s₀ - 1) = false :=
    Bool.eq_false_iff.mpr (Nat.find_min hex (Nat.sub_lt h0 Nat.one_pos))
  exact ⟨s₀, by simp [haltsAt, hprev, hs₀]⟩

theorem pos_of_haltsWithin {e s : ℕ} (hs : haltsWithin e s = true) : 0 < s := by
  rw [haltsWithin_def, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1

theorem haltsWithin_of_haltsAt {e s : ℕ} (hs : haltsAt e s = true) : haltsWithin e s = true := by
  rw [haltsAt_def, Bool.and_eq_true] at hs; exact hs.2

theorem haltsAt_eq_true_iff {e s : ℕ} :
    haltsAt e s = true ↔ haltsWithin e (s - 1) = false ∧ haltsWithin e s = true := by
  simp [haltsAt_def]

lemma primrec_haltsWithin : Primrec fun p : ℕ × ℕ ↦ haltsWithin p.1 p.2 :=
  (pAnd (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide
    (primrec_evaln_isSome.comp (Primrec.fst.pair
      ((Primrec.pred.comp Primrec.snd).pair Primrec.fst)))).of_eq
    fun p ↦ by simp [haltsWithin, Nat.pred_eq_sub_one]

lemma primrec_haltsAt : Primrec fun p : ℕ × ℕ ↦ haltsAt p.1 p.2 :=
  (pAnd (Primrec.not.comp (primrec_haltsWithin.comp
    (Primrec.fst.pair (Primrec.pred.comp Primrec.snd)))) primrec_haltsWithin).of_eq
    fun p ↦ by simp [haltsAt, Nat.pred_eq_sub_one]

private def tailTreeDirBool (e : ℕ) (x y : ℤ) : Bool :=
  (decide (0 ≤ x) && decide (y = x + 1)) ||
  (decide (0 ≤ y) && decide (x = -y - 1) && haltsAt e y.toNat) ||
  (decide (x ≤ 0) && decide (y = x - 1) && !haltsAt e (-x).toNat)

private def tailTreeAdjBool (e : ℕ) (x y : ℤ) : Bool :=
  tailTreeDirBool e x y || tailTreeDirBool e y x
private lemma tailTreeAdjBool_symm (e : ℕ) (x y : ℤ) :
    tailTreeAdjBool e x y = tailTreeAdjBool e y x := Bool.or_comm _ _
private lemma tailTreeAdjBool_irrefl (e : ℕ) (x : ℤ) : tailTreeAdjBool e x x = false := by
  by_cases hx : 0 ≤ x <;> simp [tailTreeAdjBool, tailTreeDirBool, hx] <;> omega
private def tailTreeℤ (e : ℕ) : SimpleGraph ℤ :=
  boolGraph (tailTreeAdjBool e) (tailTreeAdjBool_symm e) (tailTreeAdjBool_irrefl e)

private lemma tailTreeℤ_adj_mem_cands {e : ℕ} {x y : ℤ} (h : (tailTreeℤ e).Adj x y) :
    y ∈ [x - 1, x + 1, -x - 1] := by
  change tailTreeAdjBool e x y = true at h
  simp only [tailTreeAdjBool, tailTreeDirBool, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ((⟨_, rfl⟩ | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, _⟩) |
    ((⟨_, rfl⟩ | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, _⟩) <;> simp

private lemma primrec_tailTreeAdjBool :
    Primrec fun p : ℕ × ℤ × ℤ ↦ tailTreeAdjBool p.1 p.2.1 p.2.2 := by
  let hX : Primrec fun p : ℕ × ℤ × ℤ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  let hY : Primrec fun p : ℕ × ℤ × ℤ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  let had := Computability.primrec_int_add.comp Primrec.id (Primrec.const (1 : ℤ))
  let hsub := Computability.primrec_int_sub.comp Primrec.id (Primrec.const (1 : ℤ))
  let hdir := pOr (pOr (pAnd (primrec_int_le_bool.comp (Primrec.const 0) hX) (pEq hY (had.comp hX)))
    (pAnd (pAnd (primrec_int_le_bool.comp (Primrec.const 0) hY)
      (pEq hX ((hsub.comp Computability.primrec_int_neg).comp hY)))
      (primrec_haltsAt.comp (Primrec.fst.pair (primrec_int_toNat.comp hY)))))
    (pAnd (pAnd (primrec_int_le_bool.comp hX (Primrec.const 0)) (pEq hY (hsub.comp hX)))
      (Primrec.not.comp (primrec_haltsAt.comp (Primrec.fst.pair
        (primrec_int_toNat.comp (Computability.primrec_int_neg.comp hX))))))
  exact (pOr hdir (hdir.comp (Primrec.fst.pair (hY.pair hX)))).of_eq fun _ ↦ rfl

/-- Uniformly highly computable family of two-ended trees on `ℤ` (encoded in `ℕ`) whose branch
from the negative half-line attaches at the halting step `s` of program `e`. -/
def tailTree (e : ℕ) : SubNatSimpleGraph :=
  subNatOfBounded (Denumerable.eqv ℤ) (fun _ _ ↦ true) tailTreeAdjBool
    tailTreeAdjBool_symm tailTreeAdjBool_irrefl (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) e

@[simp] theorem tailTree_verts (e : ℕ) : (tailTree e).verts = Set.univ := by
  simp [tailTree]

private def tailTreeGraphIso (e : ℕ) : (tailTree e).graph ≃g tailTreeℤ e where
  toEquiv := (Denumerable.eqv ℤ).symm
  map_rel_iff' := by simp [tailTree, tailTreeℤ]

/-- `(tailTree e)_{e \in \mathbb{N}}` is uniformly highly computable. -/
theorem isUniformlyHighlyComputable_tailTree : IsUniformlyHighlyComputable tailTree := by
  let h1 := Computability.primrec_int_sub.comp Primrec.id (Primrec.const (1 : ℤ))
  have hF : tailTree = subNatOfBounded (Denumerable.eqv ℤ) (fun _ _ ↦ true) tailTreeAdjBool
      tailTreeAdjBool_symm tailTreeAdjBool_irrefl (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) := funext fun _ ↦ rfl
  rw [hF]
  exact isUniformlyHighlyComputable_subNatOfBounded (Denumerable.eqv ℤ) (Primrec.ofNat ℤ)
    (fun _ _ ↦ true) (Primrec.const true).to₂ tailTreeAdjBool primrec_tailTreeAdjBool
    tailTreeAdjBool_symm tailTreeAdjBool_irrefl (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun x ↦ [x - 1, x + 1, -x - 1])
    (pList3 h1 (Computability.primrec_int_add.comp Primrec.id (Primrec.const 1))
      (h1.comp Computability.primrec_int_neg))
    fun _ _ _ h ↦ tailTreeℤ_adj_mem_cands h

private lemma tailTreeℤ_adj_pos (e : ℕ) {z : ℤ} (hz : 0 ≤ z) : (tailTreeℤ e).Adj z (z + 1) := by
  change tailTreeAdjBool e z (z + 1) = true; simp [tailTreeAdjBool, tailTreeDirBool, hz]

private lemma tailTreeℤ_adj_neg {e s : ℕ} (h : haltsAt e s = false) :
    (tailTreeℤ e).Adj (-(s : ℤ)) (-((s + 1 : ℕ) : ℤ)) := by
  change tailTreeAdjBool e _ _ = true
  simp only [tailTreeAdjBool, tailTreeDirBool, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  exact .inl (.inr ⟨⟨by omega, by omega⟩, by simpa [show (-(-(s : ℤ))).toNat = s by omega] using h⟩)

private lemma tailTreeℤ_adj_bridge {e s : ℕ} (h : haltsAt e s = true) :
    (tailTreeℤ e).Adj (-((s + 1 : ℕ) : ℤ)) (s : ℤ) := by
  change tailTreeAdjBool e _ _ = true
  simp only [tailTreeAdjBool, tailTreeDirBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inl (.inl (.inr ⟨⟨by omega, by omega⟩, by simpa using h⟩))

private lemma connected_tailTreeℤ (e : ℕ) : (tailTreeℤ e).Connected := by
  have hpos : ∀ n : ℕ, (tailTreeℤ e).Reachable 0 (n : ℤ) := fun n ↦ by
    induction n with
    | zero => exact .refl 0
    | succ k ih => exact ih.trans (tailTreeℤ_adj_pos e (by omega)).reachable
  have hneg : ∀ n : ℕ, (tailTreeℤ e).Reachable 0 (-(n : ℤ)) := fun n ↦ by
    induction n with
    | zero => exact .refl 0
    | succ k ih =>
      by_cases hk : haltsAt e k = true
      · exact (hpos k).trans (tailTreeℤ_adj_bridge hk).symm.reachable
      · exact ih.trans (tailTreeℤ_adj_neg (Bool.eq_false_iff.mpr hk)).reachable
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ z : ℤ, (tailTreeℤ e).Reachable 0 z := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · simpa [Int.toNat_of_nonneg hz] using hpos z.toNat
    · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -z)] using hneg (-z).toNat
  exact (h0 u).symm.trans (h0 v)

private lemma tailTreeℤ_parent {e : ℕ} {m x : ℤ} (h : (tailTreeℤ e).Adj m x)
    (hle : x.natAbs ≤ m.natAbs) :
    (1 ≤ m ∧ x = m - 1) ∨ (m ≤ -1 ∧ ((x = -m - 1 ∧ haltsAt e (-m - 1).toNat = true) ∨
      (x = m + 1 ∧ haltsAt e (-m - 1).toNat = false))) := by
  change tailTreeAdjBool e m x = true at h
  simp only [tailTreeAdjBool, tailTreeDirBool, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ((⟨_, rfl⟩ | ⟨⟨_, rfl⟩, hf⟩) | ⟨⟨_, rfl⟩, _⟩) |
    ((⟨_, rfl⟩ | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, hf⟩)
  · omega
  · exact .inr ⟨by omega, .inl ⟨by omega, by convert hf using 2; omega⟩⟩
  · omega
  · exact .inl ⟨by omega, by omega⟩
  · omega
  · exact .inr ⟨by omega, .inr ⟨by omega, by convert hf using 2; omega⟩⟩

private lemma isTree_tailTreeℤ (e : ℕ) : (tailTreeℤ e).IsTree := by
  refine ⟨connected_tailTreeℤ e, SimpleGraph.isAcyclic_of_forall_adj_le_eq Int.natAbs
    fun m x y hx hy hxm hym ↦ ?_⟩
  rcases tailTreeℤ_parent hx hxm with ⟨_, rfl⟩ | ⟨_, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ <;>
    rcases tailTreeℤ_parent hy hym with ⟨_, rfl⟩ | ⟨_, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ <;>
    first | rfl | omega | (rw [h1] at h2; cases h2)

/-- Every `tailTree e` is a tree as a `SimpleGraph`. -/
theorem isTree_tailTree (e : ℕ) : (tailTree e).graph.IsTree :=
  ⟨(SimpleGraph.Iso.connected_iff (tailTreeGraphIso e).symm).mp (isTree_tailTreeℤ e).1, fun _ c hc ↦
    (isTree_tailTreeℤ e).2 (c.map (tailTreeGraphIso e).toHom)
      (hc.map (tailTreeGraphIso e).injective)⟩

/-- Every `tailTree e` is a tree as a `Graph`. -/
theorem isTree_toGraph_tailTree (e : ℕ) : (tailTree e).toGraph.IsTree := by
  let iso := totalInducedIso (tailTree_verts e) (tailTreeGraphIso e)
  exact graph_isTree_of_induced_isTree
    ⟨(SimpleGraph.Iso.connected_iff iso.symm).mp (connected_tailTreeℤ e),
      fun _ c hc ↦ (isTree_tailTreeℤ e).2 (c.map iso.toHom) (hc.map iso.injective)⟩

/-- Every `tailTree e` is connected as a `Graph`. -/
theorem connected_tailTree (e : ℕ) : (tailTree e).toGraph.Connected :=
  (isTree_toGraph_tailTree e).connected

/-- Every `tailTree e` has exactly `2` ends. -/
theorem ends_tailTree_eq_two (e : ℕ) : (tailTree e).ends = 2 := by
  have hloc := ((isUniformlyHighlyComputable_def tailTree).mp
    isUniformlyHighlyComputable_tailTree).2.2.2 e
  rw [subNat_ends_of_iso hloc (totalInducedIso (tailTree_verts e) (tailTreeGraphIso e))]
  have _ : (tailTreeℤ e).LocallyFinite := fun z ↦
    ((({z - 1, z + 1, -z - 1} : Finset ℤ).finite_toSet).subset fun w hw ↦ by
      simpa using tailTreeℤ_adj_mem_cands hw).fintype
  have _ : Fact (tailTreeℤ e).Preconnected := ⟨(connected_tailTreeℤ e).preconnected⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, ∀ s > s₀, haltsAt e s = false := by
    by_cases he : ∃ s, haltsAt e s = true
    · obtain ⟨s₁, hs₁⟩ := he
      exact ⟨s₁, fun s hgt ↦ by
        simp [haltsAt, haltsWithin_mono (by omega : s₁ ≤ s - 1) ((Bool.and_eq_true ..).mp hs₁).2]⟩
    · exact ⟨0, fun s _ ↦ Bool.eq_false_iff.mpr fun hs ↦ he ⟨s, hs⟩⟩
  let rP : (tailTreeℤ e).Ray := ⟨fun n ↦ ((s₀ + 1 + n : ℕ) : ℤ),
    fun _ _ h ↦ by have := Int.ofNat.inj h; omega, fun n ↦ by
      dsimp only; rw [show ((s₀ + 1 + (n + 1) : ℕ) : ℤ) = ((s₀ + 1 + n : ℕ) : ℤ) + 1 by omega]
      exact tailTreeℤ_adj_pos e (by omega)⟩
  let rN : (tailTreeℤ e).Ray := ⟨fun n ↦ -((s₀ + 1 + n : ℕ) : ℤ),
    fun _ _ h ↦ by have := Int.ofNat.inj (neg_inj.mp h); omega,
    fun n ↦ by simpa [Nat.add_assoc] using tailTreeℤ_adj_neg (hs₀ (s₀ + 1 + n) (by omega))⟩
  refine endCount_eq_two_of_rays (tailTreeℤ e) (Finset.Icc (-(s₀ : ℤ)) (s₀ : ℤ)) rP rN
    (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ ⟨m, hm⟩ ↦ by dsimp [rP, rN] at hn hm; omega)
    (by
      ext z; simp only [Finset.coe_Icc, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le,
        Set.mem_union, Set.mem_range]
      refine ⟨?_, fun h ↦ by rcases h with ⟨n, hb⟩ | ⟨n, hb⟩ <;> dsimp [rP, rN] at hb <;>
        [right; left] <;> omega⟩
      rintro (h | h)
      · exact .inr ⟨(-z - (s₀ + 1)).toNat, by dsimp [rN]; omega⟩
      · exact .inl ⟨(z - (s₀ + 1)).toNat, by dsimp [rP]; omega⟩)
    fun n m hadj ↦ by
      have h' : tailTreeAdjBool e ((s₀ + 1 + n : ℕ) : ℤ) (-((s₀ + 1 + m : ℕ) : ℤ)) = true := hadj
      simp only [tailTreeAdjBool, tailTreeDirBool, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with ((⟨_, _⟩ | ⟨⟨_, _⟩, h⟩) | ⟨_, _⟩) | ((⟨_, _⟩ | ⟨⟨_, _⟩, h⟩) | ⟨_, _⟩)
      all_goals try omega
      · rw [Int.toNat_natCast, hs₀ (s₀ + 1 + n) (by omega)] at h; exact Bool.false_ne_true h

/-- The distinguished edge joining `0` and `1` in `tailTree e`. -/
def tailTreeEdge : Sym2 ℕ := s(encode (0 : ℤ), encode (1 : ℤ))

/-- Unfolding characterization of `tailTreeEdge`. -/
theorem tailTreeEdge_def : tailTreeEdge = s(encode (0 : ℤ), encode (1 : ℤ)) := by rfl

theorem tailTreeEdge_mem_edgeSet (e : ℕ) : tailTreeEdge ∈ E((tailTree e).toGraph) := by
  rw [SubNatSimpleGraph.edgeSet_toGraph, tailTreeEdge, SimpleGraph.mem_edgeSet]
  change (tailTreeℤ e).Adj (ofNat ℤ (encode (0 : ℤ))) (ofNat ℤ (encode (1 : ℤ)))
  rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; exact tailTreeℤ_adj_pos e le_rfl

/-- Lower-bound separation property for `tailTree`: if `e` first halts at `s₀` and
`E ∈ (tailTree e).sep`, then some edge in `E` touches a vertex `z` with `|z| ≥ s₀`. -/
theorem tailTree_sep_bound {e : ℕ} {E : Set (Sym2 ℕ)} (hsep : E ∈ (tailTree e).sep)
    {s₀ : ℕ} (hhalts : haltsAt e s₀ = true) :
    ∃ g ∈ E, ∃ v ∈ g, s₀ ≤ (Denumerable.ofNat ℤ v).natAbs := by
  by_contra hnot; push Not at hnot
  have hs_gt : ∀ t > s₀, haltsAt e t = false := fun t ht ↦ by
    simp [haltsAt, haltsWithin_mono (by omega : s₀ ≤ t - 1) ((Bool.and_eq_true ..).mp hhalts).2]
  let U : Set ℤ := {z : ℤ | (s₀ : ℤ) ≤ z ∨ z ≤ -(s₀ : ℤ) - 1}
  let H := (tailTree e).toGraph.deleteEdges E
  have hlinkZ : ∀ {a b : ℤ}, (tailTreeℤ e).Adj a b → a ∈ U → b ∈ U →
      H.Reachable (encode a) (encode b) := fun {a b} hadj ha _ ↦ by
    have hadj' : (tailTreeℤ e).Adj (ofNat ℤ (encode a)) (ofNat ℤ (encode b)) := by
      rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]; exact hadj
    refine Graph.IsLink.reachable ((Graph.deleteEdges_isLink ..).mpr
      ⟨(SubNatSimpleGraph.toGraph_isLink _).mpr ⟨by simp, by simp, hadj', rfl⟩, fun hmem ↦ ?_⟩)
    have hlt := hnot s(encode a, encode b) hmem (encode a) (Sym2.mem_mk_left _ _)
    rw [Denumerable.ofNat_encode] at hlt; rcases ha with h | h <;> omega
  have hreach_pos : ∀ k : ℕ, H.Reachable (encode (s₀ : ℤ)) (encode ((s₀ + k : ℕ) : ℤ)) := fun k ↦ by
    induction k with
    | zero => exact Graph.Reachable.refl (by simp [H])
    | succ k ih =>
      rw [show ((s₀ + (k + 1) : ℕ) : ℤ) = ((s₀ + k : ℕ) : ℤ) + 1 by omega]
      exact ih.trans (hlinkZ (tailTreeℤ_adj_pos e (by omega)) (.inl (by omega)) (.inl (by omega)))
  have hreach_neg : ∀ k : ℕ,
      H.Reachable (encode (s₀ : ℤ)) (encode (-((s₀ + 1 + k : ℕ) : ℤ))) := fun k ↦ by
    induction k with
    | zero => exact (hlinkZ (tailTreeℤ_adj_bridge hhalts) (.inr (by omega)) (.inl (by omega))).symm
    | succ k ih => refine ih.trans (hlinkZ ?_ (.inr (by omega)) (.inr (by omega)))
                   simpa [Nat.add_assoc] using tailTreeℤ_adj_neg (hs_gt (s₀ + 1 + k) (by omega))
  have hloc := ((isUniformlyHighlyComputable_def tailTree).mp
    isUniformlyHighlyComputable_tailTree).2.2.2 e
  have hfin : (V(H) \ V((H.connectedComponentOf (encode (s₀ : ℤ)) (by simp [H])).1)).Finite := by
    refine ((Finset.Ico (-(s₀ : ℤ)) (s₀ : ℤ)).finite_toSet.image encode).subset fun v hv ↦ ?_
    refine ⟨ofNat ℤ v, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ?_), Denumerable.encode_ofNat v⟩
    by_contra hnotI; rw [not_and_or, not_le, not_lt] at hnotI
    have hrv : H.Reachable (encode (s₀ : ℤ)) (encode (ofNat ℤ v)) := by
      rcases hnotI with h | h
      · convert hreach_neg (-(ofNat ℤ v) - (s₀ + 1)).toNat using 3; omega
      · convert hreach_pos (ofNat ℤ v - s₀).toNat using 3; omega
    rw [Denumerable.encode_ofNat] at hrv
    exact hv.2 ((H.mem_vertexSet_connectedComponentOf_iff (by simp [H])).mpr hrv)
  have hle1 := infCompCount_le_one_of_cofinite_component hloc (F := E) (v₀ := encode (s₀ : ℤ))
    (by simp) hfin
  rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff] at hsep
  exact absurd (hsep.2.2.trans hle1) (by decide)

/-- Bounded separation witness implies bounded-step convergence of `e` on `e`. -/
theorem tailTree_evaln_of_sep {e : ℕ} {E : Set (Sym2 ℕ)} (hsep : E ∈ (tailTree e).sep)
    {S : ℕ} (hS : ∀ g ∈ E, ∀ v ∈ g, (Denumerable.ofNat ℤ v).natAbs ≤ S)
    (he : e ∈ Nat.Partrec.diagonalHaltingSet) :
    ((Nat.Partrec.Code.ofNatCode e).evaln S e).isSome = true := by
  obtain ⟨s₀, hs₀⟩ := exists_haltsAt_iff.mpr he
  obtain ⟨g, hgE, v, hvg, hle⟩ := tailTree_sep_bound hsep hs₀
  have hsS : s₀ ≤ S := hle.trans (hS g hgE v hvg)
  have hw := ((Bool.and_eq_true ..).mp hs₀).2
  simp only [haltsWithin, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hw
  exact Option.isSome_iff_exists.mpr ⟨hw.2.choose,
    Nat.Partrec.Code.evaln_mono (by omega) hw.2.choose_spec⟩

/-- `{tailTreeEdge}` separates `tailTree e` if and only if program `e` diverges on `e`. -/
theorem tailTreeEdge_mem_sep_iff (e : ℕ) :
    ({tailTreeEdge} : Set (Sym2 ℕ)) ∈ (tailTree e).sep ↔ e ∉ Nat.Partrec.diagonalHaltingSet := by
  refine ⟨fun hsep he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨s₀, hs₀⟩ := exists_haltsAt_iff.mpr he
    have h2 : 2 ≤ s₀ := two_le_of_haltsAt hs₀
    obtain ⟨g, hg, v, hv, hle⟩ := tailTree_sep_bound hsep hs₀
    rw [Set.mem_singleton_iff] at hg; subst hg; simp only [tailTreeEdge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> rw [Denumerable.ofNat_encode] at hle <;> omega
  · have hnh : ∀ s, haltsAt e s = false := fun s ↦
      Bool.eq_false_iff.mpr fun hs ↦ he (exists_haltsAt_iff.mp ⟨s, hs⟩)
    have hreach_neg : ∀ {u v : ℕ} (w : (tailTree e).graph.Walk u v),
        (∀ g ∈ w.edges, g ∉ ({tailTreeEdge} : Set (Sym2 ℕ))) →
        ofNat ℤ u ≤ 0 → ofNat ℤ v ≤ 0 := by
      intro u v w hw hu; induction w with
      | nil => exact hu
      | @cons a b c hadj _ ih =>
        have hb : ofNat ℤ b ≤ 0 := by
          have hne : s(a, b) ≠ tailTreeEdge := hw s(a, b) (by simp)
          change tailTreeAdjBool e (ofNat ℤ a) (ofNat ℤ b) = true at hadj
          simp only [tailTreeAdjBool, tailTreeDirBool, hnh, Bool.and_false, Bool.not_false,
            Bool.and_true, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hadj
          rcases hadj with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩)
          · exfalso; apply hne
            rw [← Denumerable.encode_ofNat (α := ℤ) a, ← Denumerable.encode_ofNat (α := ℤ) b,
              show ofNat ℤ a = 0 by omega, show ofNat ℤ b = 1 by omega, tailTreeEdge]
          all_goals omega
        exact ih (fun f hf ↦ hw f (List.mem_cons_of_mem _ hf)) hb
    rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff]
    refine ⟨Set.singleton_subset_iff.mpr (tailTreeEdge_mem_edgeSet e), Set.finite_singleton _,
      two_le_infCompCount_of_rays (fun n ↦ encode (-(n : ℤ))) (fun n ↦ encode ((n + 1 : ℕ) : ℤ))
        (fun _ _ h ↦ by have := Int.ofNat.inj (neg_inj.mp (encode_injective h)); omega)
        (fun _ _ h ↦ by have := Int.ofNat.inj (encode_injective h); omega)
        (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun n ↦ ⟨show (tailTreeℤ e).Adj (ofNat ℤ _) (ofNat ℤ _) by
            rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode]
            exact tailTreeℤ_adj_neg (hnh n),
          fun hmem ↦ by
            rw [Set.mem_singleton_iff, tailTreeEdge, Sym2.eq_iff] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> have := encode_injective h <;> omega⟩)
        (fun n ↦ ⟨show (tailTreeℤ e).Adj (ofNat ℤ _) (ofNat ℤ _) by
            rw [Denumerable.ofNat_encode, Denumerable.ofNat_encode,
              show ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 by omega]
            exact tailTreeℤ_adj_pos e (by omega),
          fun hmem ↦ by
            rw [Set.mem_singleton_iff, tailTreeEdge, Sym2.eq_iff] at hmem
            rcases hmem with ⟨h, _⟩ | ⟨_, h⟩ <;> have := encode_injective h <;> omega⟩)
        fun hr ↦ by
          obtain ⟨w, hw⟩ := walk_of_deleteEdges_reach hr
          have hle := hreach_neg w hw (by rw [Denumerable.ofNat_encode]; simp)
          rw [Denumerable.ofNat_encode] at hle; omega⟩

end Papers.arxiv_2409_03113
