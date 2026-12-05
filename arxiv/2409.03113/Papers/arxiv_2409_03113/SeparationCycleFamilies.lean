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

public import PaperLib.Computability.TuringDegree.ErshovCompleteness
public import Papers.arxiv_2409_03113.SeparationFamilyBase

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.RE

/-!
# Cycle-Ray Computable Graph Families Separating $\mathbf{Sepmax}$ and Ends

Formalizes the cycle-and-ray graph families and witnesses from Example 3.10 (`L410–529`),
Proposition 3.12 (`L535`), and Proposition 3.13 (`L548–553`) of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `stageNewDom`, `infinite_stageNewDom_iff`: stage predicate for new entries in `W_e`.
* `cycleGraphWithRays`, `isUniformlyHighlyComputable_cycleGraphWithRays`,
  `connected_cycleGraphWithRays`, `ends_cycleGraphWithRays_le_iff`: Proposition 3.13 (`L548–553`).
* `cycleGraph`, `isUniformlyHighlyComputable_cycleGraph`, `connected_cycleGraph`,
  `ends_cycleGraph_eq_one_iff`, `ends_cycleGraph_eq_one_or_two`: Example 3.10 (`L410–529`).
* `cycleGraphAttach`, `cycleAttachEdge`, `isUniformlyHighlyComputable_cycleGraphAttach`,
  `connected_cycleGraphAttach`, `ends_cycleGraphAttach_eq_two_or_three`,
  `cycleAttachEdge_mem_sepmax_iff`: Proposition 3.12 (`L535`).
-/

public section

open Encodable Denumerable Set PaperLib
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-- `stageNewDom e s` holds iff `0 < s` and a new element enters `W_e` at stage `s`. -/
def stageNewDom (e s : ℕ) : Bool :=
  decide (0 < s) && (List.range s).any fun x ↦
    ((Nat.Partrec.Code.ofNatCode e).evaln s x).isSome &&
      !((Nat.Partrec.Code.ofNatCode e).evaln (s - 1) x).isSome

/-- Unfolding characterization of `stageNewDom`. -/
theorem stageNewDom_def (e s : ℕ) :
    stageNewDom e s = (decide (0 < s) && (List.range s).any fun x ↦
      ((Nat.Partrec.Code.ofNatCode e).evaln s x).isSome &&
        !((Nat.Partrec.Code.ofNatCode e).evaln (s - 1) x).isSome) := by rfl

@[simp] theorem stageNewDom_zero (e : ℕ) : stageNewDom e 0 = false := by simp [stageNewDom]

private lemma stageNewDom_eq_true_iff {e s : ℕ} :
    stageNewDom e s = true ↔ 0 < s ∧ ∃ x, x ∈ (Nat.Partrec.Code.ofNatCode e).domStage s ∧
      x ∉ (Nat.Partrec.Code.ofNatCode e).domStage (s - 1) := by
  simp only [stageNewDom, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', Nat.Partrec.Code.mem_domStage, Option.isSome_iff_exists]
  exact ⟨fun ⟨hs, x, _, h1, h2⟩ ↦ ⟨hs, x, h1, fun ⟨y, hy⟩ ↦ by simp [hy] at h2⟩,
    fun ⟨hs, x, ⟨y, hy⟩, hx2⟩ ↦ ⟨hs, x, Nat.Partrec.Code.evaln_bound hy, ⟨y, hy⟩,
      Bool.eq_false_iff.mpr fun h ↦ hx2 (Option.isSome_iff_exists.mp h)⟩⟩

lemma primrec_stageNewDom : Primrec fun p : ℕ × ℕ ↦ stageNewDom p.1 p.2 := by
  let hev := primrec_evaln_isSome.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  let hev1 := primrec_evaln_isSome.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.pred.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  refine (pAnd (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide
    (primrec_listAny_bool (Primrec.list_range.comp Primrec.snd)
      (pAnd hev (Primrec.not.comp hev1)).to₂)).of_eq fun ⟨e, s⟩ ↦ ?_
  simp [stageNewDom, Nat.pred_eq_sub_one]

/-- `{s | stageNewDom e s = true}` is infinite iff `W_e` is infinite. -/
theorem infinite_stageNewDom_iff (e : ℕ) :
    {s : ℕ | stageNewDom e s = true}.Infinite ↔ e ∈ Computability.infiniteDomIndexSet := by
  rw [Computability.mem_infiniteDomIndexSet_iff, Nat.Partrec.Code.domSet_nat]
  let c := Nat.Partrec.Code.ofNatCode e
  have hlim : (⋃ s : ℕ, (c.domStage s : Set ℕ)) = {x : ℕ | (c.eval x).Dom} := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Nat.Partrec.Code.mem_domStage,
      Set.mem_ofPred_eq, Part.dom_iff_mem, Option.isSome_iff_exists]
    exact ⟨fun ⟨s, y, hy⟩ ↦ ⟨y, Nat.Partrec.Code.evaln_sound hy⟩,
      fun ⟨y, hy⟩ ↦ let ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy; ⟨k, y, hk⟩⟩
  rw [show {x : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval x).Dom} =
    {x : ℕ | (c.eval x).Dom} by simp [c, Nat.Partrec.Code.ofNatCode_eq]]
  refine ⟨fun hinf ↦ ?_, fun hdom hfin ↦ ?_⟩
  · classical
    let pick : {s : ℕ // stageNewDom e s = true} → ℕ :=
      fun s ↦ (stageNewDom_eq_true_iff.mp s.2).2.choose
    have hlt_abs : ∀ a b : {s : ℕ // stageNewDom e s = true}, a.1 < b.1 → pick a ≠ pick b := by
      intro a b hlt heq
      have ha := (stageNewDom_eq_true_iff.mp a.2).2.choose_spec.1
      have hb := (stageNewDom_eq_true_iff.mp b.2).2.choose_spec.2
      change pick a ∈ c.domStage a.1 at ha
      rw [heq] at ha
      exact hb (Nat.Partrec.Code.monotone_domStage c (by omega) ha)
    have hinj : Function.Injective pick := fun a b heq ↦ by
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · exact False.elim (hlt_abs a b h heq)
      · exact Subtype.ext h
      · exact False.elim (hlt_abs b a h heq.symm)
    have _ := hinf.to_subtype
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨s, rfl⟩
    exact hlim ▸ Set.mem_iUnion.mpr ⟨s.1, (stageNewDom_eq_true_iff.mp s.2).2.choose_spec.1⟩
  · obtain ⟨m, hm⟩ := hfin.bddAbove; let S := m + 1
    have hS : ∀ s ≥ S, stageNewDom e s = false := fun s hs ↦
      Bool.eq_false_iff.mpr fun (h : s ∈ {s | stageNewDom e s = true}) ↦ by have := hm h; omega
    have hconst : ∀ k, c.domStage (S + k) = c.domStage S := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        ext x; refine ⟨fun hx ↦ by_contra fun hxS ↦ Bool.false_ne_true
          ((hS (S + k + 1) (by omega)).symm.trans
            (stageNewDom_eq_true_iff.mpr ⟨by omega, x, hx, by rwa [Nat.add_sub_cancel, ih]⟩)),
          fun hx ↦ Nat.Partrec.Code.monotone_domStage c (by omega) hx⟩
    exact hdom ((c.domStage S).finite_toSet.subset fun x hx ↦ by
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hlim.symm ▸ hx)
      rcases le_or_gt t S with hle | hgt
      · exact Nat.Partrec.Code.monotone_domStage c hle ht
      · rw [show t = S + (t - S) by omega, hconst] at ht; exact ht)

private def cycleGraphDirBool (e : ℕ) (x y : ℤ) : Bool :=
  (decide (0 ≤ x) && decide (y = x + 1)) ||
  (decide (x ≤ 0) && decide (y = x - 1) && !stageNewDom e (-x).toNat) ||
  (decide (0 < x) && decide (y = -x) && stageNewDom e x.toNat) ||
  (decide (0 < x) && decide (y = -x - 1) && stageNewDom e x.toNat)
private def cycleGraphAdjBool (e : ℕ) (x y : ℤ) : Bool :=
  cycleGraphDirBool e x y || cycleGraphDirBool e y x
private lemma cycleGraphAdjBool_symm (e : ℕ) (x y : ℤ) :
    cycleGraphAdjBool e x y = cycleGraphAdjBool e y x := Bool.or_comm _ _
private lemma cycleGraphAdjBool_irrefl (e : ℕ) (x : ℤ) : cycleGraphAdjBool e x x = false := by
  by_cases hx : 0 ≤ x <;> simp [cycleGraphAdjBool, cycleGraphDirBool, hx] <;> omega

private lemma primrec_cycleGraphAdjBool :
    Primrec fun p : ℕ × ℤ × ℤ ↦ cycleGraphAdjBool p.1 p.2.1 p.2.2 := by
  let hX : Primrec fun p : ℕ × ℤ × ℤ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  let hY : Primrec fun p : ℕ × ℤ × ℤ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  let had := Computability.primrec_int_add.comp Primrec.id (Primrec.const (1 : ℤ))
  let hsub := Computability.primrec_int_sub.comp Primrec.id (Primrec.const (1 : ℤ))
  let hsX := primrec_stageNewDom.comp (Primrec.fst.pair (primrec_int_toNat.comp hX))
  let hsNX := primrec_stageNewDom.comp
    (Primrec.fst.pair (primrec_int_toNat.comp (Computability.primrec_int_neg.comp hX)))
  let hdir := pOr (pOr (pOr
    (pAnd (primrec_int_le_bool.comp (Primrec.const 0) hX) (pEq hY (had.comp hX)))
    (pAnd (pAnd (primrec_int_le_bool.comp hX (Primrec.const 0)) (pEq hY (hsub.comp hX)))
      (Primrec.not.comp hsNX)))
    (pAnd (pAnd (primrec_int_le_bool.comp (Primrec.const 1) hX)
      (pEq hY (Computability.primrec_int_neg.comp hX))) hsX))
    (pAnd (pAnd (primrec_int_le_bool.comp (Primrec.const 1) hX)
      (pEq hY (hsub.comp (Computability.primrec_int_neg.comp hX)))) hsX)
  exact (pOr hdir (hdir.comp (Primrec.fst.pair (hY.pair hX)))).of_eq fun ⟨e, x, y⟩ ↦ by
    have hlt : ∀ z : ℤ, decide ((0 : ℤ) < z) = decide ((1 : ℤ) ≤ z) := fun z ↦ by
      by_cases hz : 0 < z <;> simp [hz] <;> omega
    simp [cycleGraphAdjBool, cycleGraphDirBool, hlt]

private lemma cycleGraphAdjBool_mem_cands {e : ℕ} {x y : ℤ} (h : cycleGraphAdjBool e x y = true) :
    y ∈ [x - 1, x + 1, -x, -x - 1] := by
  simp only [cycleGraphAdjBool, cycleGraphDirBool, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((⟨_, rfl⟩ | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, _⟩) |
    (((⟨_, rfl⟩ | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, _⟩) | ⟨⟨_, rfl⟩, _⟩) <;> simp

private def cycleWithRaysAdjBool {I : Type} [DecidableEq I] (e : ℕ) :
    ℤ ⊕ (I × ℕ) → ℤ ⊕ (I × ℕ) → Bool
  | .inl z, .inl z' => cycleGraphAdjBool e z z'
  | .inl z, .inr p | .inr p, .inl z => decide (z = 0) && decide (p.2 = 0)
  | .inr (i, n), .inr (j, m) => decide (i = j) && (decide (m = n + 1) || decide (n = m + 1))

private lemma cycleWithRaysAdjBool_symm {I : Type} [DecidableEq I] (e : ℕ) (u v : ℤ ⊕ (I × ℕ)) :
    cycleWithRaysAdjBool e u v = cycleWithRaysAdjBool e v u := by
  rcases u with z | ⟨i, n⟩ <;> rcases v with z' | ⟨j, m⟩
  · exact cycleGraphAdjBool_symm e z z'
  · rfl
  · rfl
  · simp [cycleWithRaysAdjBool, eq_comm, Bool.or_comm]

private lemma cycleWithRaysAdjBool_irrefl {I : Type} [DecidableEq I] (e : ℕ) (u : ℤ ⊕ (I × ℕ)) :
    cycleWithRaysAdjBool e u u = false := by
  rcases u with z | ⟨i, n⟩
  · exact cycleGraphAdjBool_irrefl e z
  · simp [cycleWithRaysAdjBool]

private def cycleWithRaysℤ (I : Type) [DecidableEq I] (e : ℕ) : SimpleGraph (ℤ ⊕ (I × ℕ)) :=
  boolGraph (cycleWithRaysAdjBool e) (cycleWithRaysAdjBool_symm e) (cycleWithRaysAdjBool_irrefl e)

private lemma cycleWithRaysℤ_adj_pos {I : Type} [DecidableEq I] (e : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    (cycleWithRaysℤ I e).Adj (.inl z) (.inl (z + 1)) := by
  simp [cycleWithRaysℤ, cycleWithRaysAdjBool, cycleGraphAdjBool, cycleGraphDirBool, hz]

private lemma cycleWithRaysℤ_adj_neg {I : Type} [DecidableEq I] {e s : ℕ}
    (hs : stageNewDom e s = false) :
    (cycleWithRaysℤ I e).Adj (.inl (-(s : ℤ))) (.inl (-(s : ℤ) - 1)) := by
  simp [cycleWithRaysℤ, cycleWithRaysAdjBool, cycleGraphAdjBool, cycleGraphDirBool, hs]

private lemma cycleWithRaysℤ_adj_selfNeg {I : Type} [DecidableEq I] {e s : ℕ} (hspos : 0 < s)
    (hs : stageNewDom e s = true) :
    (cycleWithRaysℤ I e).Adj (.inl (s : ℤ)) (.inl (-(s : ℤ))) := by
  simp [cycleWithRaysℤ, cycleWithRaysAdjBool, cycleGraphAdjBool, cycleGraphDirBool,
    hspos, hs]

private lemma cycleWithRaysℤ_adj_ray {I : Type} [DecidableEq I] (e : ℕ) (i : I) (n : ℕ) :
    (cycleWithRaysℤ I e).Adj (.inr (i, n)) (.inr (i, n + 1)) := by
  change cycleWithRaysAdjBool (I := I) e (.inr (i, n)) (.inr (i, n + 1)) = true
  simp [cycleWithRaysAdjBool]

private lemma cycleWithRaysℤ_adj_crossNeg {I : Type} [DecidableEq I] {e s : ℕ} (hspos : 0 < s)
    (hs : stageNewDom e s = true) :
    (cycleWithRaysℤ I e).Adj (.inl (s : ℤ)) (.inl (-(s : ℤ) - 1)) := by
  simp [cycleWithRaysℤ, cycleWithRaysAdjBool, cycleGraphAdjBool, cycleGraphDirBool,
    hspos, hs]

private lemma cycleWithRaysℤ_not_adj_pos_neg {I : Type} [DecidableEq I] {e s₀ : ℕ}
    (hs₀ : ∀ s > s₀, stageNewDom e s = false) {n m : ℕ} :
    ¬ (cycleWithRaysℤ I e).Adj (.inl ((s₀ + 1 + n : ℕ) : ℤ)) (.inl (-((s₀ + 1 + m : ℕ) : ℤ))) := by
  intro h; change cycleGraphAdjBool e _ _ = true at h
  simp only [cycleGraphAdjBool, cycleGraphDirBool, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (((⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, h2⟩, h3⟩) | ⟨⟨_, h2⟩, h3⟩) |
    (((⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩)
  · omega
  · omega
  · have hm : s₀ + 1 + n = s₀ + 1 + m := by omega
    rw [Int.toNat_natCast, hs₀ (s₀ + 1 + n) (by omega)] at h3; exact Bool.false_ne_true h3
  · have hm : s₀ + 1 + m = s₀ + 1 + n + 1 := by omega
    rw [Int.toNat_natCast, hs₀ (s₀ + 1 + n) (by omega)] at h3; exact Bool.false_ne_true h3
  all_goals omega

private lemma connected_cycleWithRaysℤ {I : Type} [DecidableEq I] (e : ℕ) :
    (cycleWithRaysℤ I e).Connected := by
  have hpos : ∀ n : ℕ, (cycleWithRaysℤ I e).Reachable (.inl 0) (.inl (n : ℤ)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => exact ih.trans (cycleWithRaysℤ_adj_pos e (by omega)).reachable
  have hneg : ∀ n : ℕ, (cycleWithRaysℤ I e).Reachable (.inl 0) (.inl (-(n : ℤ))) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      by_cases hk : stageNewDom e k = true
      · cases k with
        | zero => simp at hk
        | succ m =>
          refine (hpos (m + 1)).trans ?_
          rw [show -((m + 1 + 1 : ℕ) : ℤ) = -(((m + 1 : ℕ) : ℤ)) - 1 by omega]
          exact (cycleWithRaysℤ_adj_crossNeg (I := I) (Nat.succ_pos m) hk).reachable
      · refine ih.trans ?_
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega]
        exact (cycleWithRaysℤ_adj_neg (I := I) (Bool.eq_false_iff.mpr hk)).reachable
  have hray : ∀ i n, (cycleWithRaysℤ I e).Reachable (.inl 0) (.inr (i, n)) := fun i n ↦ by
    induction n with
    | zero =>
      exact SimpleGraph.Adj.reachable (by simp [cycleWithRaysℤ, cycleWithRaysAdjBool])
    | succ k ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (by
        simp [cycleWithRaysℤ, cycleWithRaysAdjBool]))
  have h0 : ∀ v : ℤ ⊕ (I × ℕ), (cycleWithRaysℤ I e).Reachable (.inl 0) v := by
    rintro (z | ⟨i, n⟩)
    · cases z with
      | ofNat n => exact hpos n
      | negSucc n => simpa [Int.negSucc_eq] using hneg (n + 1)
    · exact hray i n
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma locallyFinite_cycleWithRaysℤ {I : Type} [Finite I] [DecidableEq I] (e : ℕ) :
    Nonempty (cycleWithRaysℤ I e).LocallyFinite := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  refine ⟨fun u ↦ ?_⟩
  let candsZ : ℤ → Finset (ℤ ⊕ (I × ℕ)) := fun z ↦
    ([z - 1, z + 1, -z, -z - 1].toFinset.image Sum.inl) ∪
      (Finset.univ.image fun i : I ↦ Sum.inr (i, 0))
  let S : Finset (ℤ ⊕ (I × ℕ)) := match u with
    | .inl z => candsZ z
    | .inr (i, n) => {Sum.inr (i, n - 1), Sum.inr (i, n + 1), Sum.inl 0}
  refine (S.finite_toSet.subset fun v hv ↦ ?_).fintype
  change cycleWithRaysAdjBool e u v = true at hv
  rcases u with z | ⟨i, n⟩ <;> rcases v with z' | ⟨j, m⟩ <;> simp only [Finset.mem_coe, S]
  · simp only [candsZ, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
      Sum.inl.injEq, exists_eq_right]
    left; simpa using cycleGraphAdjBool_mem_cands hv
  · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp [candsZ, hv.2]
  · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hv; simp [hv.1]
  · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨rfl, rfl | rfl⟩ <;> simp

private lemma endCount_cycleWithRaysℤ_of_mem {I : Type} [Fintype I] [DecidableEq I] {e : ℕ}
    (hInf : e ∈ Computability.infiniteDomIndexSet) :
    (cycleWithRaysℤ I e).endCount = (1 + Fintype.card I : ℕ) := by
  classical
  obtain ⟨_⟩ := locallyFinite_cycleWithRaysℤ (I := I) e
  have _ : Fact (cycleWithRaysℤ I e).Preconnected := ⟨(connected_cycleWithRaysℤ e).preconnected⟩
  have hstage_inf := (infinite_stageNewDom_iff e).mpr hInf
  apply le_antisymm
  · refine (endCount_le_of_finset_components (J := Option I) (cycleWithRaysℤ I e) fun K ↦ ?_).trans
      (by simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]; rw [add_comm])
    let K_Z : Finset ℤ := K.biUnion fun u ↦ match u with | .inl z => {z} | .inr _ => ∅
    let boundZ : ℕ := K_Z.sup Int.natAbs + 1
    obtain ⟨S, hSge, hS⟩ : ∃ S ≥ boundZ, stageNewDom e S = true := by
      by_contra hnot; push Not at hnot
      exact hstage_inf ((Set.finite_Iio boundZ).subset fun s hs ↦ lt_of_not_ge fun h ↦ hnot s h hs)
    have hSpos : 0 < S := (Nat.zero_lt_succ _).trans_le hSge
    let S_ray : I → Finset ℕ := fun i ↦ K.biUnion fun u ↦
      match u with | .inr (j, n) => if j = i then {n} else ∅ | .inl _ => ∅
    let M : I → ℕ := fun i ↦ (S_ray i).sup id + 1
    have hnotK_Z : ∀ z : ℤ, S ≤ z.natAbs → (Sum.inl z : ℤ ⊕ (I × ℕ)) ∉ K := fun z hz hK ↦ by
      have hm : z ∈ K_Z := Finset.mem_biUnion.mpr ⟨Sum.inl z, hK, by simp⟩
      have hle := Finset.le_sup (f := Int.natAbs) hm; omega
    have hnotK_R : ∀ i n, M i ≤ n → (Sum.inr (i, n) : ℤ ⊕ (I × ℕ)) ∉ K := fun i n hn hK ↦ by
      have hm : n ∈ S_ray i := Finset.mem_biUnion.mpr ⟨Sum.inr (i, n), hK, by simp⟩
      have hle := Finset.le_sup (f := id) hm; dsimp only [M, id_eq] at hn hle; omega
    let C_main := (cycleWithRaysℤ I e).componentComplMk (hnotK_Z S (by simp))
    let C_ray : I → (cycleWithRaysℤ I e).ComponentCompl (K : Set (ℤ ⊕ (I × ℕ))) :=
      fun i ↦ (cycleWithRaysℤ I e).componentComplMk (hnotK_R i (M i) le_rfl)
    let C : Option I → (cycleWithRaysℤ I e).ComponentCompl (K : Set (ℤ ⊕ (I × ℕ)))
      | none => C_main | some i => C_ray i
    have hZ_pos : ∀ k : ℕ, (Sum.inl ((S + k : ℕ) : ℤ) : ℤ ⊕ (I × ℕ)) ∈ C_main := by
      refine Nat.rec ?_ (fun k ih ↦ ?_)
      · rw [Nat.add_zero]; exact (cycleWithRaysℤ I e).componentComplMk_mem _
      · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hnotK_Z _ (by omega)) ?_
        rw [show ((S + (k + 1) : ℕ) : ℤ) = ((S + k : ℕ) : ℤ) + 1 by omega]
        exact cycleWithRaysℤ_adj_pos (I := I) e (by omega)
    have hZ_neg : ∀ k : ℕ, (Sum.inl (-((S + k : ℕ) : ℤ)) : ℤ ⊕ (I × ℕ)) ∈ C_main := by
      refine Nat.rec ?_ (fun k ih ↦ ?_)
      · exact SimpleGraph.ComponentCompl.mem_of_adj _ _ (hZ_pos 0) (hnotK_Z _ (by simp))
          (by simpa using cycleWithRaysℤ_adj_selfNeg (I := I) hSpos hS)
      · by_cases hk : stageNewDom e (S + k) = true
        · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ (hZ_pos k) (hnotK_Z _ (by omega)) ?_
          rw [show -((S + (k + 1) : ℕ) : ℤ) = -(((S + k : ℕ) : ℤ)) - 1 by omega]
          exact cycleWithRaysℤ_adj_crossNeg (I := I) (by omega) hk
        · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hnotK_Z _ (by omega)) ?_
          rw [show -((S + (k + 1) : ℕ) : ℤ) = -(((S + k : ℕ) : ℤ)) - 1 by omega]
          exact cycleWithRaysℤ_adj_neg (I := I) (Bool.eq_false_iff.mpr hk)
    have hR_mem : ∀ i k, (Sum.inr (i, M i + k) : ℤ ⊕ (I × ℕ)) ∈ C_ray i := by
      intro i; refine Nat.rec ?_ (fun k ih ↦ ?_)
      · rw [Nat.add_zero]; exact (cycleWithRaysℤ I e).componentComplMk_mem _
      · refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (hnotK_R i _ (by omega))
          (cycleWithRaysℤ_adj_ray e i (M i + k))
    refine ⟨C, ((Finset.Ioo (-(S : ℤ)) (S : ℤ)).image Sum.inl ∪ (Finset.univ.biUnion fun i : I ↦
      (Finset.range (M i)).image fun n ↦ .inr (i, n))).finite_toSet.subset fun v ⟨_, hvU⟩ ↦ ?_⟩
    rw [Set.mem_iUnion] at hvU; push Not at hvU
    rcases v with z | ⟨i, n⟩
    · have hlt : z.natAbs < S := by_contra fun hge ↦ hvU none <| by
        rcases le_or_gt 0 z with hz | hz
        · have hz1 := hZ_pos (z.toNat - S)
          rwa [show ((S + (z.toNat - S) : ℕ) : ℤ) = z by omega] at hz1
        · have hz1 := hZ_neg ((-z).toNat - S)
          rwa [show -((S + ((-z).toNat - S) : ℕ) : ℤ) = z by omega] at hz1
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨z, Finset.mem_Ioo.mpr (by omega), rfl⟩))
    · have hlt : n < M i := by_contra fun hge ↦ hvU (some i) <| by
        simpa [Nat.add_sub_cancel' (not_lt.mp hge)] using hR_mem i (n - M i)
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩⟩))
  · let K₀ : Finset (ℤ ⊕ (I × ℕ)) := {.inl 0}
    have h1 : (Sum.inl (1 : ℤ) : ℤ ⊕ (I × ℕ)) ∉ (K₀ : Set (ℤ ⊕ (I × ℕ))) := by simp [K₀]
    have h2 : ∀ i : I, (Sum.inr (i, 0) : ℤ ⊕ (I × ℕ)) ∉ (K₀ : Set (ℤ ⊕ (I × ℕ))) := by simp [K₀]
    let C_Z := (cycleWithRaysℤ I e).componentComplMk h1
    let C_I : I → (cycleWithRaysℤ I e).ComponentCompl (K₀ : Set (ℤ ⊕ (I × ℕ))) :=
      fun i ↦ (cycleWithRaysℤ I e).componentComplMk (h2 i)
    have hCZ_inf : (C_Z : Set (ℤ ⊕ (I × ℕ))).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ .inl ((n + 1 : ℕ) : ℤ))
        (fun _ _ h ↦ by injection h with h; omega) fun n ↦ by
        induction n with
        | zero => exact (cycleWithRaysℤ I e).componentComplMk_mem h1
        | succ k ih =>
          refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih
            (by
              simp only [K₀, Finset.coe_singleton, Set.mem_singleton_iff, Sum.inl.injEq]
              omega) ?_
          rw [show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 by omega]
          exact cycleWithRaysℤ_adj_pos e (by omega)
    have hCI_inf : ∀ i : I, (C_I i : Set (ℤ ⊕ (I × ℕ))).Infinite := fun i ↦
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (Sum.inr (i, n) : ℤ ⊕ (I × ℕ)))
        (fun _ _ h ↦ by injection h with h; exact (Prod.mk.inj h).2) fun n ↦ by
        induction n with
        | zero => exact (cycleWithRaysℤ I e).componentComplMk_mem (h2 i)
        | succ k ih =>
          refine SimpleGraph.ComponentCompl.mem_of_adj _ _ ih (by simp [K₀]) ?_
          change cycleWithRaysAdjBool (I := I) e (.inr (i, k)) (.inr (i, k + 1)) = true
          simp [cycleWithRaysAdjBool]
    have hstay_mem : ∀ i w, w ∈ (C_I i : Set (ℤ ⊕ (I × ℕ))) → ∃ m, w = .inr (i, m) :=
      fun i w hw ↦ by
        obtain ⟨p, hp⟩ :=
          (C_I i).exists_walk_mem ((cycleWithRaysℤ I e).componentComplMk_mem (h2 i)) hw
        have hwalk : ∀ {u v} (q : (cycleWithRaysℤ I e).Walk u v),
            (∀ z ∈ q.support, z ≠ Sum.inl (0 : ℤ)) → (∃ n, u = .inr (i, n)) →
            ∃ m, v = .inr (i, m) := fun q hq hu ↦ by
          induction q with
          | nil => exact hu
          | @cons a b c hadj _ ih =>
            refine ih (fun z hz ↦ hq z (by simp [hz])) ?_
            rcases hu with ⟨n, rfl⟩
            have hadj' : cycleWithRaysAdjBool e (.inr (i, n)) b = true := hadj
            rcases b with z | ⟨j, m⟩
            · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hadj'
              exact False.elim (hq (.inl z) (by simp) (congrArg Sum.inl hadj'.1))
            · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hadj'
              exact ⟨m, by rw [hadj'.1]⟩
        exact hwalk p
          (fun z hz h0 ↦ (C_I i).notMem_of_mem (hp z hz) (by simpa [K₀] using h0)) ⟨0, rfl⟩
    let f : Option I → {C : (cycleWithRaysℤ I e).ComponentCompl (K₀ : Set (ℤ ⊕ (I × ℕ))) //
        (C : Set (ℤ ⊕ (I × ℕ))).Infinite}
      | none => ⟨C_Z, hCZ_inf⟩ | some i => ⟨C_I i, hCI_inf i⟩
    have hinj : Function.Injective f := fun a b heq ↦ by
      have hC := congrArg (fun C : (cycleWithRaysℤ I e).ComponentCompl
        (K₀ : Set (ℤ ⊕ (I × ℕ))) ↦ (C : Set (ℤ ⊕ (I × ℕ)))) (congrArg Subtype.val heq)
      rcases a with _ | i <;> rcases b with _ | j
      · rfl
      · dsimp only [f] at hC
        obtain ⟨_, hm⟩ := hstay_mem j (.inl 1) (hC ▸ (cycleWithRaysℤ I e).componentComplMk_mem h1)
        cases hm
      · dsimp only [f] at hC
        obtain ⟨_, hm⟩ := hstay_mem i (.inl 1)
          (hC.symm ▸ (cycleWithRaysℤ I e).componentComplMk_mem h1)
        cases hm
      · dsimp only [f] at hC
        obtain ⟨_, hm⟩ := hstay_mem i (.inr (j, 0))
          (hC.symm ▸ (cycleWithRaysℤ I e).componentComplMk_mem (h2 j))
        injection hm with hm'; rw [(Prod.mk.inj hm').1]
    have hle := ENat.card_le_card_of_injective hinj
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_option] at hle
    rw [Nat.add_comm (Fintype.card I) 1] at hle
    exact hle.trans ((cycleWithRaysℤ I e).card_infinite_componentCompl_le_endCount K₀)

private lemma endCount_cycleWithRaysℤ_of_notMem {I : Type} [Fintype I] [DecidableEq I] {e : ℕ}
    (hFin : e ∉ Computability.infiniteDomIndexSet) :
    (cycleWithRaysℤ I e).endCount = (2 + Fintype.card I : ℕ) := by
  classical
  obtain ⟨_⟩ := locallyFinite_cycleWithRaysℤ (I := I) e
  have _ : Fact (cycleWithRaysℤ I e).Preconnected := ⟨(connected_cycleWithRaysℤ e).preconnected⟩
  obtain ⟨s₀, hs₀_b⟩ := (Set.not_infinite.mp ((infinite_stageNewDom_iff e).not.mpr hFin)).bddAbove
  have hs₀ : ∀ s > s₀, stageNewDom e s = false := fun s hs ↦
    Bool.eq_false_iff.mpr fun (h : s ∈ {s | stageNewDom e s = true}) ↦ by have := hs₀_b h; omega
  let K₀ : Finset (ℤ ⊕ (I × ℕ)) := (Finset.Icc (-(s₀ : ℤ)) (s₀ : ℤ)).image Sum.inl
  let r : Bool ⊕ I → (cycleWithRaysℤ I e).Ray
    | .inl true => ⟨fun n ↦ .inl ((s₀ + 1 + n : ℕ) : ℤ),
        fun _ _ h ↦ by injection h with h; have := Int.ofNat.inj h; omega,
        fun n ↦ by dsimp only; rw [show ((s₀ + 1 + (n + 1) : ℕ) : ℤ) =
          ((s₀ + 1 + n : ℕ) : ℤ) + 1 by omega]; exact cycleWithRaysℤ_adj_pos e (by omega)⟩
    | .inl false => ⟨fun n ↦ .inl (-((s₀ + 1 + n : ℕ) : ℤ)),
        fun _ _ h ↦ by injection h with h; have := Int.ofNat.inj (neg_inj.mp h); omega,
        fun n ↦ by
          dsimp only
          rw [show -((s₀ + 1 + (n + 1) : ℕ) : ℤ) = -((s₀ + 1 + n : ℕ) : ℤ) - 1 by omega]
          exact cycleWithRaysℤ_adj_neg (hs₀ (s₀ + 1 + n) (by omega))⟩
    | .inr i => ⟨fun n ↦ .inr (i, n), fun _ _ h ↦ by injection h with h; exact (Prod.mk.inj h).2,
        fun n ↦ cycleWithRaysℤ_adj_ray e i n⟩
  have hdisj : Pairwise fun a b : Bool ⊕ I ↦ Disjoint (Set.range (r a).1) (Set.range (r b).1) := by
    intro a b hab; rw [Set.disjoint_left]
    rcases a with ⟨_ | _⟩ | i <;> rcases b with ⟨_ | _⟩ | j <;>
      rintro _ ⟨n, rfl⟩ ⟨m', hm'⟩ <;> dsimp [r] at hm' <;>
      first | contradiction | (injection hm' with h; first | omega |
        exact hab (congrArg Sum.inr (Prod.mk.inj h).1.symm))
  have hpart : (K₀ : Set (ℤ ⊕ (I × ℕ)))ᶜ = ⋃ j : Bool ⊕ I, Set.range (r j).1 := by
    ext u; simp only [K₀, Finset.coe_image, Finset.coe_Icc, Set.mem_compl_iff, Set.mem_image,
      Set.mem_Icc, Set.mem_iUnion, Set.mem_range]
    refine ⟨fun hu ↦ ?_, fun ⟨j, n, hj⟩ ⟨z, hz, heq⟩ ↦ ?_⟩
    · rcases u with z | ⟨i, n⟩
      · have hz : z < -(s₀ : ℤ) ∨ (s₀ : ℤ) < z := by_contra fun hnot ↦
          hu ⟨z, by push Not at hnot; exact hnot, rfl⟩
        rcases hz with h | h
        · exact ⟨.inl false, (-z - (s₀ + 1)).toNat, by dsimp [r]; congr 1; omega⟩
        · exact ⟨.inl true, (z - (s₀ + 1)).toNat, by dsimp [r]; congr 1; omega⟩
      · exact ⟨.inr i, n, rfl⟩
    · subst hj; rcases j with ⟨_ | _⟩ | i <;> dsimp [r] at heq
      · cases heq; omega
      · cases heq; omega
      · cases heq
  have hnoedge : ∀ a b : Bool ⊕ I, a ≠ b → ∀ u ∈ Set.range (r a).1, ∀ v ∈ Set.range (r b).1,
      ¬ (cycleWithRaysℤ I e).Adj u v := fun a b hab u ⟨n, hn⟩ v ⟨m', hm'⟩ ↦ by
    subst hn hm'
    have h0 : ∀ z : ℤ, z ≠ 0 → ∀ i k,
        ¬ (cycleWithRaysℤ I e).Adj (.inl z) (.inr (i, k)) := fun z hz i k hadj ↦ by
      change cycleWithRaysAdjBool e _ _ = true at hadj
      simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hadj
      exact hz hadj.1
    rcases a with ⟨_ | _⟩ | i <;> rcases b with ⟨_ | _⟩ | j <;> dsimp [r]
    · exact fun _ ↦ hab rfl
    · exact fun h ↦ cycleWithRaysℤ_not_adj_pos_neg hs₀ h.symm
    · exact h0 _ (by omega) _ _
    · exact cycleWithRaysℤ_not_adj_pos_neg hs₀
    · exact fun _ ↦ hab rfl
    · exact h0 _ (by omega) _ _
    · exact fun h ↦ h0 _ (by omega) _ _ h.symm
    · exact fun h ↦ h0 _ (by omega) _ _ h.symm
    · intro hadj; change cycleWithRaysAdjBool e _ _ = true at hadj
      simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hadj
      exact hab (congrArg Sum.inr hadj.1)
  simpa [Fintype.card_sum, Fintype.card_bool] using
    SimpleGraph.endCount_eq_of_ray_decomposition (cycleWithRaysℤ I e) K₀ r hdisj hpart hnoedge

private def sumFinNatEquiv (m : ℕ) : ℤ ⊕ (Fin m × ℕ) ≃ ℕ := match m with
  | 0 => ⟨Sum.elim encode (fun p ↦ Fin.elim0 p.1), fun n ↦ .inl (ofNat ℤ n),
      fun x ↦ x.casesOn (fun z ↦ congrArg Sum.inl (ofNat_encode z)) (fun p ↦ Fin.elim0 p.1),
      encode_ofNat⟩
  | m' + 1 =>
    { toFun := Sum.elim (fun z ↦ 2 * encode z) (fun p ↦ 2 * ((m' + 1) * p.2 + p.1.1) + 1)
      invFun := fun n ↦ if n % 2 = 0 then .inl (ofNat ℤ (n / 2))
        else .inr (⟨(n / 2) % (m' + 1), Nat.mod_lt _ (Nat.succ_pos m')⟩, (n / 2) / (m' + 1))
      left_inv := fun x ↦ by
        rcases x with z | ⟨i, n⟩
        · dsimp only [Sum.elim_inl]
          have hmod : (2 * encode z) % 2 = 0 := by omega
          simp only [hmod, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
          exact congrArg Sum.inl (Denumerable.ofNat_encode z)
        · have hi := i.2; have h1 : (2 * ((m' + 1) * n + i.1) + 1) % 2 = 1 := by omega
          have h2 : (2 * ((m' + 1) * n + i.1) + 1) / 2 = (m' + 1) * n + i.1 := by omega
          simp [h1, h2, Nat.mul_add_div (Nat.succ_pos m'), Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
      right_inv := fun n ↦ by
        by_cases h : n % 2 = 0
        · simp only [h, ↓reduceIte, Sum.elim_inl, Denumerable.encode_ofNat]; omega
        · simp only [h, ↓reduceIte, Sum.elim_inr]
          have := Nat.div_add_mod (n / 2) (m' + 1); omega }

private lemma primrec_sumFinNatEquiv_symm (m : ℕ) : Primrec (sumFinNatEquiv m).symm := by
  cases m with
  | zero => exact (Primrec.sumInl (α := ℤ) (β := Fin 0 × ℕ)).comp (Primrec.ofNat ℤ)
  | succ m' =>
    let hhalf := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0))
      ((Primrec.sumInl (α := ℤ) (β := Fin (m' + 1) × ℕ)).comp ((Primrec.ofNat ℤ).comp hhalf))
      ((Primrec.sumInr (α := ℤ) (β := Fin (m' + 1) × ℕ)).comp (Primrec.pair
        (Primrec.fin_val_iff.mp (Primrec.nat_mod.comp hhalf (Primrec.const (m' + 1))))
        (Primrec.nat_div.comp hhalf (Primrec.const (m' + 1)))))

/-- Graph family obtained from the cycle-ray construction by attaching `k - 1` infinite rays at
vertex `0`. -/
def cycleGraphWithRays (k : ℕ) (_hk : 1 ≤ k) (e : ℕ) : SubNatSimpleGraph :=
  subNatOfBounded (sumFinNatEquiv (k - 1)) (fun _ _ ↦ true) cycleWithRaysAdjBool
    cycleWithRaysAdjBool_symm cycleWithRaysAdjBool_irrefl (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) e

@[simp] theorem cycleGraphWithRays_verts (k : ℕ) (hk : 1 ≤ k) (e : ℕ) :
    (cycleGraphWithRays k hk e).verts = Set.univ := by simp [cycleGraphWithRays]

private def cycleGraphWithRaysIso (k : ℕ) (hk : 1 ≤ k) (e : ℕ) :
    (cycleGraphWithRays k hk e).graph ≃g cycleWithRaysℤ (Fin (k - 1)) e where
  toEquiv := (sumFinNatEquiv (k - 1)).symm
  map_rel_iff' := by simp [cycleGraphWithRays, cycleWithRaysℤ]

/-- For every `k ≥ 1`, `(cycleGraphWithRays k hk e)_{e \in \mathbb{N}}` is uniformly highly
computable. -/
theorem isUniformlyHighlyComputable_cycleGraphWithRays (k : ℕ) (hk : 1 ≤ k) :
    IsUniformlyHighlyComputable (cycleGraphWithRays k hk) := by
  let m := k - 1; let allI := List.finRange m
  let cands : ℤ ⊕ (Fin m × ℕ) → List (ℤ ⊕ (Fin m × ℕ))
    | .inl z => [.inl (z - 1), .inl (z + 1), .inl (-z), .inl (-z - 1)] ++
        allI.map fun i ↦ .inr (i, 0)
    | .inr (i, n) => [.inr (i, n - 1), .inr (i, n + 1), .inl 0]
  have h12 : Primrec fun q : ℕ × ℤ × (Fin m × ℕ) ↦ decide (q.2.1 = 0) && decide (q.2.2.2 = 0) :=
    pAnd (pEq (Primrec.fst.comp Primrec.snd) (Primrec.const (0 : ℤ)))
      (pEq (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
  have h21 : Primrec fun q : ℕ × (Fin m × ℕ) × ℤ ↦ decide (q.2.2 = 0) && decide (q.2.1.2 = 0) :=
    pAnd (pEq (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ)))
      (pEq (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
  let p1 : ℕ × (Fin m × ℕ) × (Fin m × ℕ) → Fin m × ℕ := fun q ↦ q.2.1
  let p2 : ℕ × (Fin m × ℕ) × (Fin m × ℕ) → Fin m × ℕ := fun q ↦ q.2.2
  have hp1 : Primrec p1 := Primrec.fst.comp Primrec.snd
  have hp2 : Primrec p2 := Primrec.snd.comp Primrec.snd
  have h22 : Primrec fun q : ℕ × (Fin m × ℕ) × (Fin m × ℕ) ↦
      decide (q.2.1.1 = q.2.2.1) &&
        (decide (q.2.2.2 = q.2.1.2 + 1) || decide (q.2.1.2 = q.2.2.2 + 1)) :=
    pAnd (pEq (Primrec.fst.comp hp1) (Primrec.fst.comp hp2))
      (pOr (pEq (Primrec.snd.comp hp2) (Primrec.succ.comp (Primrec.snd.comp hp1)))
        (pEq (Primrec.snd.comp hp1) (Primrec.succ.comp (Primrec.snd.comp hp2))))
  have hadj : Primrec fun p : ℕ × (ℤ ⊕ (Fin m × ℕ)) × (ℤ ⊕ (Fin m × ℕ)) ↦
      cycleWithRaysAdjBool p.1 p.2.1 p.2.2 :=
    (primrec_sum2 cycleGraphAdjBool
      (fun _ (z : ℤ) (p : Fin m × ℕ) ↦ decide (z = 0) && decide (p.2 = 0))
      (fun _ (p : Fin m × ℕ) (z : ℤ) ↦ decide (z = 0) && decide (p.2 = 0))
      (fun _ (p q : Fin m × ℕ) ↦
        decide (p.1 = q.1) && (decide (q.2 = p.2 + 1) || decide (p.2 = q.2 + 1)))
      primrec_cycleGraphAdjBool h12 h21 h22).of_eq fun ⟨_, x, y⟩ ↦ by
      rcases x with z | ⟨i, n⟩ <;> rcases y with z' | ⟨j, n'⟩ <;> rfl
  let h1 := Computability.primrec_int_sub.comp Primrec.id (Primrec.const (1 : ℤ))
  let inl := Primrec.sumInl (α := ℤ) (β := Fin m × ℕ)
  let inr := Primrec.sumInr (α := ℤ) (β := Fin m × ℕ)
  have hL := Primrec.list_append.comp (pList4 (inl.comp h1)
    (inl.comp (Computability.primrec_int_add.comp Primrec.id (Primrec.const 1)))
    (inl.comp Computability.primrec_int_neg) (inl.comp (h1.comp Computability.primrec_int_neg)))
    (Primrec.const (allI.map fun i ↦ (.inr (i, 0) : ℤ ⊕ (Fin m × ℕ))))
  have hR := pList3 (inr.comp (Primrec.fst.pair (Primrec.pred.comp Primrec.snd)))
    (inr.comp (Primrec.fst.pair (Primrec.succ.comp Primrec.snd))) (Primrec.const (Sum.inl (0 : ℤ)))
  have hcands : Primrec cands :=
    (Primrec.sumCasesOn Primrec.id (hL.comp Primrec.snd).to₂ (hR.comp Primrec.snd).to₂).of_eq
      fun x ↦ by rcases x with z | ⟨i, n⟩ <;> simp [cands]
  have hF : cycleGraphWithRays k hk = subNatOfBounded (sumFinNatEquiv m) (fun _ _ ↦ true)
      cycleWithRaysAdjBool cycleWithRaysAdjBool_symm cycleWithRaysAdjBool_irrefl
      (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) := funext fun _ ↦ rfl
  rw [hF]
  refine isUniformlyHighlyComputable_subNatOfBounded (sumFinNatEquiv m)
    (primrec_sumFinNatEquiv_symm m) (fun _ _ ↦ true) (Primrec.const true).to₂
    cycleWithRaysAdjBool hadj cycleWithRaysAdjBool_symm cycleWithRaysAdjBool_irrefl
    (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) cands hcands fun _ u v huv ↦ ?_
  rcases u with z | ⟨i, n⟩ <;> rcases v with z' | ⟨j, m'⟩
  · rcases (by simpa using cycleGraphAdjBool_mem_cands huv :
        z' = z - 1 ∨ z' = z + 1 ∨ z' = -z ∨ z' = -z - 1) with rfl | rfl | rfl | rfl <;> simp [cands]
  · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at huv
    simp [cands, huv.2, allI, List.mem_finRange]
  · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at huv
    simp [cands, huv.1]
  · simp only [cycleWithRaysAdjBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at huv
    rcases huv with ⟨rfl, rfl | rfl⟩ <;> simp [cands]

/-- Every `cycleGraphWithRays k hk e` is connected. -/
theorem connected_cycleGraphWithRays (k : ℕ) (hk : 1 ≤ k) (e : ℕ) :
    (cycleGraphWithRays k hk e).toGraph.Connected :=
  subNat_connected_of_iso
    (totalInducedIso (cycleGraphWithRays_verts k hk e) (cycleGraphWithRaysIso k hk e))
    (connected_cycleWithRaysℤ e)

private lemma ends_cycleGraphWithRays_eq (k : ℕ) (hk : 1 ≤ k) (e : ℕ) :
    (e ∈ Computability.infiniteDomIndexSet → (cycleGraphWithRays k hk e).ends = (k : ℕ∞)) ∧
    (e ∉ Computability.infiniteDomIndexSet →
      (cycleGraphWithRays k hk e).ends = ((k + 1 : ℕ) : ℕ∞)) := by
  have hloc := ((isUniformlyHighlyComputable_def (cycleGraphWithRays k hk)).mp
    (isUniformlyHighlyComputable_cycleGraphWithRays k hk)).2.2.2 e
  rw [subNat_ends_of_iso hloc
    (totalInducedIso (cycleGraphWithRays_verts k hk e) (cycleGraphWithRaysIso k hk e))]
  exact ⟨fun h ↦ by rw [endCount_cycleWithRaysℤ_of_mem h, Fintype.card_fin,
      show 1 + (k - 1) = k by omega],
    fun h ↦ by rw [endCount_cycleWithRaysℤ_of_notMem h, Fintype.card_fin,
      show 2 + (k - 1) = k + 1 by omega]⟩

/-- `(cycleGraphWithRays k hk e).ends ≤ k` iff `e ∈ Computability.infiniteDomIndexSet`. -/
theorem ends_cycleGraphWithRays_le_iff (k : ℕ) (hk : 1 ≤ k) (e : ℕ) :
    (cycleGraphWithRays k hk e).ends ≤ k ↔ e ∈ Computability.infiniteDomIndexSet := by
  classical
  refine ⟨fun hle ↦ by_contra fun hnot ↦ ?_,
    fun h ↦ by rw [(ends_cycleGraphWithRays_eq k hk e).1 h]⟩
  rw [(ends_cycleGraphWithRays_eq k hk e).2 hnot] at hle
  exact absurd hle (by norm_cast; omega)

/-- Uniformly highly computable family of graphs on `ℤ` with `1` end iff `W_e` is infinite and
`2` ends otherwise. -/
def cycleGraph (e : ℕ) : SubNatSimpleGraph := cycleGraphWithRays 1 (le_refl 1) e

@[simp] theorem cycleGraph_verts (e : ℕ) : (cycleGraph e).verts = Set.univ :=
  cycleGraphWithRays_verts 1 (le_refl 1) e

/-- `(cycleGraph e)_{e \in \mathbb{N}}` is uniformly highly computable. -/
theorem isUniformlyHighlyComputable_cycleGraph : IsUniformlyHighlyComputable cycleGraph :=
  isUniformlyHighlyComputable_cycleGraphWithRays 1 (le_refl 1)

/-- Every `cycleGraph e` is connected. -/
theorem connected_cycleGraph (e : ℕ) : (cycleGraph e).toGraph.Connected :=
  connected_cycleGraphWithRays 1 (le_refl 1) e

/-- `(cycleGraph e).ends = 1` iff `e ∈ Computability.infiniteDomIndexSet`. -/
theorem ends_cycleGraph_eq_one_iff (e : ℕ) :
    (cycleGraph e).ends = 1 ↔ e ∈ Computability.infiniteDomIndexSet := by
  classical
  refine ⟨fun h1 ↦ by_contra fun hnot ↦ ?_, fun h ↦ by
    simpa [cycleGraph] using (ends_cycleGraphWithRays_eq 1 (le_refl 1) e).1 h⟩
  have h2 := (ends_cycleGraphWithRays_eq 1 (le_refl 1) e).2 hnot
  rw [← show (cycleGraph e) = cycleGraphWithRays 1 (le_refl 1) e from rfl, h1] at h2; norm_num at h2

/-- Every `cycleGraph e` has either `1` or `2` ends. -/
theorem ends_cycleGraph_eq_one_or_two (e : ℕ) :
    (cycleGraph e).ends = 1 ∨ (cycleGraph e).ends = 2 := by
  classical
  by_cases h : e ∈ Computability.infiniteDomIndexSet
  · exact .inl ((ends_cycleGraph_eq_one_iff e).mpr h)
  · exact .inr (by simpa [cycleGraph] using (ends_cycleGraphWithRays_eq 1 (le_refl 1) e).2 h)

/-- Graph family obtained from `cycleGraph e` by attaching a single infinite ray to vertex `0`
via a bridge edge. -/
def cycleGraphAttach (e : ℕ) : SubNatSimpleGraph := cycleGraphWithRays 2 (by decide) e

/-- Bridge edge joining `0` in the cycle component to `0'` on the attached ray in
`cycleGraphAttach e`. -/
def cycleAttachEdge : Sym2 ℕ := s(2 * encode (0 : ℤ), 1)

/-- Unfolding characterization of `cycleAttachEdge`. -/
theorem cycleAttachEdge_def : cycleAttachEdge = s(2 * encode (0 : ℤ), 1) := by rfl

@[simp] theorem cycleGraphAttach_verts (e : ℕ) : (cycleGraphAttach e).verts = Set.univ :=
  cycleGraphWithRays_verts 2 (by decide) e

theorem cycleAttachEdge_mem_edgeSet (e : ℕ) :
    cycleAttachEdge ∈ E((cycleGraphAttach e).toGraph) := by
  rw [SubNatSimpleGraph.edgeSet_toGraph, cycleAttachEdge, SimpleGraph.mem_edgeSet]
  change cycleWithRaysAdjBool e ((sumFinNatEquiv 1).symm (sumFinNatEquiv 1 (.inl 0)))
    ((sumFinNatEquiv 1).symm (sumFinNatEquiv 1 (.inr ((0 : Fin 1), 0)))) = true
  simp [cycleWithRaysAdjBool]

/-- `(cycleGraphAttach e)_{e \in \mathbb{N}}` is uniformly highly computable. -/
theorem isUniformlyHighlyComputable_cycleGraphAttach :
    IsUniformlyHighlyComputable cycleGraphAttach :=
  isUniformlyHighlyComputable_cycleGraphWithRays 2 (by decide)

/-- Every `cycleGraphAttach e` is connected. -/
theorem connected_cycleGraphAttach (e : ℕ) : (cycleGraphAttach e).toGraph.Connected :=
  connected_cycleGraphWithRays 2 (by decide) e

/-- Every `cycleGraphAttach e` has either `2` or `3` ends. -/
theorem ends_cycleGraphAttach_eq_two_or_three (e : ℕ) :
    (cycleGraphAttach e).ends = 2 ∨ (cycleGraphAttach e).ends = 3 := by
  classical
  by_cases h : e ∈ Computability.infiniteDomIndexSet
  · exact .inl (by simpa [cycleGraphAttach] using (ends_cycleGraphWithRays_eq 2 (by decide) e).1 h)
  · exact .inr (by simpa [cycleGraphAttach] using (ends_cycleGraphWithRays_eq 2 (by decide) e).2 h)

/-- `{cycleAttachEdge} ∈ (cycleGraphAttach e).sepmax` iff `e ∈ infiniteDomIndexSet`. -/
theorem cycleAttachEdge_mem_sepmax_iff (e : ℕ) :
    ({cycleAttachEdge} : Set (Sym2 ℕ)) ∈ (cycleGraphAttach e).sepmax ↔
      e ∈ Computability.infiniteDomIndexSet := by
  classical
  rw [SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff]
  have hle2 : (cycleGraphAttach e).toGraph.infCompCount {cycleAttachEdge} ≤ 2 := by
    refine (infCompCount_le_card_add_one (connected_cycleGraphAttach e)
      (Set.finite_singleton _)).trans ?_
    have hnc : ({cycleAttachEdge} ∩ E((cycleGraphAttach e).toGraph)).ncard + 1 ≤ 2 := by
      have h1 : ({cycleAttachEdge} ∩ E((cycleGraphAttach e).toGraph)).ncard ≤
          ({cycleAttachEdge} : Set (Sym2 ℕ)).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton _)
      rw [Set.ncard_singleton] at h1; omega
    exact_mod_cast hnc
  refine ⟨fun ⟨_, _, heq⟩ ↦ by_contra fun hnot ↦ ?_, fun hInf ↦ ?_⟩
  · have hE : (cycleGraphAttach e).ends = 3 := by
      simpa [cycleGraphAttach] using (ends_cycleGraphWithRays_eq 2 (by decide) e).2 hnot
    rw [← SubNatSimpleGraph.ends_def, hE] at heq; rw [heq] at hle2; exact absurd hle2 (by decide)
  refine ⟨Set.singleton_subset_iff.mpr (cycleAttachEdge_mem_edgeSet e), Set.finite_singleton _, ?_⟩
  have hE2 : (cycleGraphAttach e).ends = 2 := by
    simpa [cycleGraphAttach] using (ends_cycleGraphWithRays_eq 2 (by decide) e).1 hInf
  rw [← SubNatSimpleGraph.ends_def, hE2]
  have hneq : s(sumFinNatEquiv 1 (.inl 0), sumFinNatEquiv 1 (.inr (0, 0))) = cycleAttachEdge := rfl
  refine le_antisymm hle2 (two_le_infCompCount_of_rays
    (fun n ↦ sumFinNatEquiv 1 (.inl (n : ℤ))) (fun n ↦ sumFinNatEquiv 1 (.inr (0, n)))
    (fun _ _ h ↦ by have := (sumFinNatEquiv 1).injective h; injection this with h'; omega)
    (fun _ _ h ↦ by
      have := (sumFinNatEquiv 1).injective h; injection this with h'; exact (Prod.mk.inj h').2)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun n ↦ ⟨by
        change cycleWithRaysAdjBool e ((sumFinNatEquiv 1).symm _) ((sumFinNatEquiv 1).symm _) = true
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
        exact cycleWithRaysℤ_adj_pos (I := Fin 1) e (z := (n : ℤ)) (by omega),
      fun hmem ↦ by
        rw [Set.mem_singleton_iff, ← hneq, Sym2.eq_iff] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> have := (sumFinNatEquiv 1).injective h <;> cases this⟩)
    (fun n ↦ ⟨show cycleWithRaysAdjBool e ((sumFinNatEquiv 1).symm _) ((sumFinNatEquiv 1).symm _) =
        true by simp [cycleWithRaysAdjBool],
      fun hmem ↦ by
        rw [Set.mem_singleton_iff, ← hneq, Sym2.eq_iff] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨_, h⟩ <;> have := (sumFinNatEquiv 1).injective h <;> cases this⟩)
    fun hr ↦ ?_)
  obtain ⟨w, hw⟩ := walk_of_deleteEdges_reach hr
  have hstay : ∀ {u v : ℕ} (q : (cycleGraphAttach e).graph.Walk u v),
      (∀ g ∈ q.edges, g ∉ ({cycleAttachEdge} : Set (Sym2 ℕ))) →
      (∃ z, (sumFinNatEquiv 1).symm u = .inl z) → ∃ z', (sumFinNatEquiv 1).symm v = .inl z' :=
    fun q hq hu ↦ by
      induction q with
      | nil => exact hu
      | @cons a b c hadj _ ih =>
        refine ih (fun g hg ↦ hq g (List.mem_cons_of_mem _ hg)) ?_
        rcases hu with ⟨z, hz⟩
        have hadj' : cycleWithRaysAdjBool e ((sumFinNatEquiv 1).symm a)
          ((sumFinNatEquiv 1).symm b) = true := hadj
        rw [hz] at hadj'
        rcases hb' : (sumFinNatEquiv 1).symm b with z' | p
        · exact ⟨z', rfl⟩
        · rw [hb'] at hadj'
          simp only [cycleWithRaysAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hadj'
          exfalso; apply hq s(a, b) (by simp)
          have ha0 : a = 2 * encode (0 : ℤ) := by
            rw [← (sumFinNatEquiv 1).apply_symm_apply a, hz, hadj'.1]; rfl
          have hb0 : b = 1 := by
            rw [← (sumFinNatEquiv 1).apply_symm_apply b, hb',
              show p = (0, 0) from Prod.ext (Subsingleton.elim p.1 0) hadj'.2]; rfl
          rw [Set.mem_singleton_iff, cycleAttachEdge, ha0, hb0]
  obtain ⟨z, hz⟩ := hstay w hw ⟨0, by simp⟩; simp only [Equiv.symm_apply_apply] at hz; cases hz

end Papers.arxiv_2409_03113
