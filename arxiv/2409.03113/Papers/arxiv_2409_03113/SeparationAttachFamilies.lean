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

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Computability.BushyTree.KleeneTree
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2409_03113.SeparationTailFamilies

import PaperLib.Combinatorics.Graph.Degree
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Set.Finite.Basic
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Computability.Enumeration.Code

/-!
# Halting-Attachment Trees and One-Ended Kleene Products

Formalizes `haltAttachTree` (Proposition 3.17, `L607–612`) and `kleeneBoxProd` (Proposition 4.4,
`L676–682`) from *Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `haltAttachTree`, `isUniformlyHighlyComputable_haltAttachTree`, `isTree_induced_haltAttachTree`,
  `isTree_haltAttachTree`, `connected_haltAttachTree`, `haltAttachTree_sep_iff`,
  `computablePred_haltAttachTree_sep`, `ends_haltAttachTree_eq_two_of_notMem`,
  `ends_haltAttachTree_eq_three_iff`: Proposition 3.17 (`L607–612`).
* `kleeneBoxProd`, `kleeneBoxProd_iso`, `isHighlyComputable_kleeneBoxProd`,
  `connected_kleeneBoxProd`, `ends_kleeneBoxProd_eq_one`: Proposition 4.4 (`L676–682`).
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

section HaltAttachTree

private def haltAttachMemV (e : ℕ) : ℤ ⊕ ℕ → Bool
  | .inl _ => true | .inr s => haltsWithin e s

private def haltAttachAdjBool (e : ℕ) : (ℤ ⊕ ℕ) → (ℤ ⊕ ℕ) → Bool
  | .inl z, .inl z' => decide (z' = z + 1) || decide (z = z' + 1)
  | .inr s, .inr t => (haltsWithin e s && decide (t = s + 1)) ||
      (haltsWithin e t && decide (s = t + 1))
  | .inl z, .inr s | .inr s, .inl z => decide (z = (s : ℤ)) && haltsAt e s

private lemma haltAttachAdjBool_symm (e : ℕ) (u v : ℤ ⊕ ℕ) :
    haltAttachAdjBool e u v = haltAttachAdjBool e v u := by
  rcases u with z | s <;> rcases v with z' | t <;> simp [haltAttachAdjBool, Bool.or_comm]

private lemma haltAttachAdjBool_irrefl (e : ℕ) (u : ℤ ⊕ ℕ) : haltAttachAdjBool e u u = false := by
  rcases u with z | s <;> simp [haltAttachAdjBool]

private lemma haltAttachMem_of_adj (e : ℕ) (u v : ℤ ⊕ ℕ) (h : haltAttachAdjBool e u v = true) :
    haltAttachMemV e u = true ∧ haltAttachMemV e v = true := by
  rcases u with z | s <;> rcases v with z' | t <;>
    simp only [haltAttachAdjBool, haltAttachMemV, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, haltsWithin_of_haltsAt h.2⟩
  · exact ⟨haltsWithin_of_haltsAt h.2, trivial⟩
  · rcases h with ⟨hs, rfl⟩ | ⟨ht, rfl⟩
    · exact ⟨hs, haltsWithin_mono (Nat.le_succ s) hs⟩
    · exact ⟨haltsWithin_mono (Nat.le_succ t) ht, ht⟩

private def haltAttachℤ (e : ℕ) : SimpleGraph (ℤ ⊕ ℕ) :=
  boolGraph (haltAttachAdjBool e) (haltAttachAdjBool_symm e) (haltAttachAdjBool_irrefl e)

private lemma haltAttach_adj_mem_cands {e : ℕ} {u v : ℤ ⊕ ℕ}
    (h : haltAttachAdjBool e u v = true) :
    v ∈ match u with
      | .inl z => [Sum.inl (z - 1), Sum.inl (z + 1), Sum.inr z.toNat]
      | .inr s => [Sum.inr (s - 1), Sum.inr (s + 1), Sum.inl (s : ℤ)] := by
  rcases u with z | s <;> rcases v with z' | t <;>
    simp only [haltAttachAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  · rcases h with rfl | rfl <;> simp
  · rcases h with ⟨rfl, _⟩; simp
  · rcases h with ⟨rfl, _⟩; simp
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private lemma primrec_haltAttachAdjBool :
    Primrec fun p : ℕ × (ℤ ⊕ ℕ) × (ℤ ⊕ ℕ) ↦ haltAttachAdjBool p.1 p.2.1 p.2.2 := by
  have h1 : Primrec fun q : ℕ × ℤ × ℤ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have h2 : Primrec fun q : ℕ × ℤ × ℤ ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have h11 := pOr (pEq h2 (Computability.primrec_int_add.comp h1 (Primrec.const 1)))
    (pEq h1 (Computability.primrec_int_add.comp h2 (Primrec.const 1)))
  have h12 := pAnd (pEq (Primrec.fst.comp Primrec.snd)
      (Computability.primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_haltsAt.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  have h21 := pAnd (pEq (Primrec.snd.comp Primrec.snd)
      (Computability.primrec_int_ofNat.comp (Primrec.fst.comp Primrec.snd)))
    (primrec_haltsAt.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  have h22 := pOr
    (pAnd (primrec_haltsWithin.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (pEq (Primrec.snd.comp Primrec.snd) (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
    (pAnd (primrec_haltsWithin.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (pEq (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))
  exact (primrec_sum2 (fun _ (z z' : ℤ) ↦ decide (z' = z + 1) || decide (z = z' + 1))
    (fun e (z : ℤ) (s : ℕ) ↦ decide (z = (s : ℤ)) && haltsAt e s)
    (fun e (s : ℕ) (z : ℤ) ↦ decide (z = (s : ℤ)) && haltsAt e s)
    (fun e (s t : ℕ) ↦ (haltsWithin e s && decide (t = s + 1)) ||
      (haltsWithin e t && decide (s = t + 1))) h11 h12 h21 h22).of_eq fun ⟨_, x, y⟩ ↦ by
    rcases x with z | s <;> rcases y with z' | t <;> rfl

/-- Uniformly highly computable sequence of trees on `ℤ ⊕ ℕ` whose separation problem is uniformly
decidable while their number of ends is `3` iff `e ∈ ∅'` and `2` otherwise. -/
def haltAttachTree (e : ℕ) : SubNatSimpleGraph :=
  subNatOfBounded (Denumerable.eqv (ℤ ⊕ ℕ)) haltAttachMemV haltAttachAdjBool
    haltAttachAdjBool_symm haltAttachAdjBool_irrefl haltAttachMem_of_adj e

@[simp] theorem haltAttachTree_verts (e : ℕ) :
    (haltAttachTree e).verts =
      {v : ℕ | Sum.elim (fun _ ↦ true) (haltsWithin e) (ofNat (ℤ ⊕ ℕ) v) = true} := by
  ext v; change haltAttachMemV e (ofNat (ℤ ⊕ ℕ) v) = true ↔ _
  cases h : ofNat (ℤ ⊕ ℕ) v <;> simp [haltAttachMemV, h]

private def haltAttachInducedIso (e : ℕ) :
    (haltAttachTree e).inducedSimpleGraph ≃g
      (haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true} where
  toEquiv := ⟨fun v ↦ ⟨ofNat (ℤ ⊕ ℕ) v.1, v.2⟩,
    fun u ↦ ⟨encode u.1, by
      change haltAttachMemV e (ofNat _ (encode u.1)) = true
      rw [Denumerable.ofNat_encode]; exact u.2⟩,
    fun v ↦ Subtype.ext (Denumerable.encode_ofNat v.1),
    fun u ↦ Subtype.ext (Denumerable.ofNat_encode u.1)⟩
  map_rel_iff' := fun {_ _} ↦ by rw [SubNatSimpleGraph.inducedSimpleGraph_adj]; rfl

/-- `(haltAttachTree e)_{e \in \mathbb{N}}` is uniformly highly computable. -/
theorem isUniformlyHighlyComputable_haltAttachTree :
    IsUniformlyHighlyComputable haltAttachTree := by
  let cands : ℤ ⊕ ℕ → List (ℤ ⊕ ℕ)
    | .inl z => [.inl (z - 1), .inl (z + 1), .inr z.toNat]
    | .inr s => [.inr (s - 1), .inr (s + 1), .inl (s : ℤ)]
  have hmem : Primrec₂ haltAttachMemV := Primrec₂.mk <| (primrec_sum1 (fun _ (_ : ℤ) ↦ true)
    (fun e s ↦ haltsWithin e s) (Primrec.const true).to₂ primrec_haltsWithin.to₂).of_eq
    fun ⟨_, x⟩ ↦ by cases x <;> rfl
  let inl := Primrec.sumInl (α := ℤ) (β := ℕ); let inr := Primrec.sumInr (α := ℤ) (β := ℕ)
  have hL := pList3 (inl.comp (Computability.primrec_int_sub.comp Primrec.id (Primrec.const 1)))
    (inl.comp (Computability.primrec_int_add.comp Primrec.id (Primrec.const 1)))
    (inr.comp primrec_int_toNat)
  have hR := pList3 (inr.comp Primrec.pred) (inr.comp Primrec.succ)
    (inl.comp Computability.primrec_int_ofNat)
  have hcands : Primrec cands :=
    (Primrec.sumCasesOn Primrec.id (hL.comp Primrec.snd).to₂ (hR.comp Primrec.snd).to₂).of_eq
      fun x ↦ by rcases x with z | s <;> simp [cands]
  have hF : haltAttachTree = subNatOfBounded (Denumerable.eqv (ℤ ⊕ ℕ)) haltAttachMemV
      haltAttachAdjBool haltAttachAdjBool_symm haltAttachAdjBool_irrefl
      haltAttachMem_of_adj := funext fun _ ↦ rfl
  rw [hF]
  exact isUniformlyHighlyComputable_subNatOfBounded (Denumerable.eqv (ℤ ⊕ ℕ))
    (Primrec.ofNat (ℤ ⊕ ℕ)) haltAttachMemV hmem haltAttachAdjBool primrec_haltAttachAdjBool
    haltAttachAdjBool_symm haltAttachAdjBool_irrefl haltAttachMem_of_adj cands hcands
    fun _ _ _ h ↦ haltAttach_adj_mem_cands h

private lemma haltAttach_connected_induced (e : ℕ) :
    ((haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true}).Connected := by
  let H := (haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true}
  let root : {u : ℤ ⊕ ℕ // haltAttachMemV e u = true} := ⟨.inl 0, rfl⟩
  have _ : Nonempty {u : ℤ ⊕ ℕ // haltAttachMemV e u = true} := ⟨root⟩
  have hZ : ∀ z : ℤ, H.Reachable root ⟨.inl z, rfl⟩ := fun z ↦ by
    have hpos : ∀ n : ℕ, H.Reachable root ⟨.inl (n : ℤ), rfl⟩ := fun n ↦ by
      induction n with
      | zero => exact .refl root
      | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (by
          change haltAttachAdjBool e (.inl (k : ℤ)) (.inl ((k + 1 : ℕ) : ℤ)) = true
          simp [haltAttachAdjBool]))
    have hneg : ∀ n : ℕ, H.Reachable root ⟨.inl (-(n : ℤ)), rfl⟩ := fun n ↦ by
      induction n with
      | zero => exact .refl root
      | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (by
          change haltAttachAdjBool e (.inl (-(k : ℤ))) (.inl (-((k + 1 : ℕ) : ℤ))) = true
          simp only [haltAttachAdjBool, Bool.or_eq_true, decide_eq_true_eq]; right; omega))
    rcases le_or_gt 0 z with hz | hz
    · simpa [Int.toNat_of_nonneg hz] using hpos z.toNat
    · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -z)] using hneg (-z).toNat
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ w : {u : ℤ ⊕ ℕ // haltAttachMemV e u = true}, H.Reachable root w := fun w ↦ by
    rcases w with ⟨z | s, hw⟩
    · exact hZ z
    · obtain ⟨s₀, hs₀⟩ := exists_haltsAt_iff.mpr (exists_haltsWithin_iff.mp ⟨s, hw⟩)
      have hs0_w : haltsWithin e s₀ = true := haltsWithin_of_haltsAt hs₀
      have hle : s₀ ≤ s := by
        by_contra hlt
        have := haltsWithin_mono (by omega : s ≤ s₀ - 1) hw
        rw [haltsAt_eq_true_iff, this] at hs₀; cases hs₀.1
      have hsr : ∀ k : ℕ, H.Reachable root
          ⟨.inr (s₀ + k), haltsWithin_mono (by omega : s₀ ≤ s₀ + k) hs0_w⟩ := fun k ↦ by
        induction k with
        | zero => exact (hZ s₀).trans (SimpleGraph.Adj.reachable (by
            change haltAttachAdjBool e (.inl (s₀ : ℤ)) (.inr s₀) = true
            simp [haltAttachAdjBool, hs₀]))
        | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (by
            change haltAttachAdjBool e (.inr (s₀ + k)) (.inr (s₀ + k + 1)) = true
            simp [haltAttachAdjBool, haltsWithin_mono (by omega : s₀ ≤ s₀ + k) hs0_w]))
      simpa [Nat.add_sub_cancel' hle] using hsr (s - s₀)
  exact (hreach u).symm.trans (hreach v)

/-- Every `haltAttachTree e` is connected as a `Graph`. -/
theorem connected_haltAttachTree (e : ℕ) : (haltAttachTree e).toGraph.Connected :=
  subNat_connected_of_iso (haltAttachInducedIso e) (haltAttach_connected_induced e)

/-- The induced simple graph on `(haltAttachTree e).verts` is a tree. -/
theorem isTree_induced_haltAttachTree (e : ℕ) : (haltAttachTree e).inducedSimpleGraph.IsTree := by
  let H := (haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true}
  let ht : {u : ℤ ⊕ ℕ // haltAttachMemV e u = true} → ℕ
    | ⟨.inl z, _⟩ => z.natAbs | ⟨.inr s, _⟩ => s + 1
  have hparent : ∀ ⦃m x : {u : ℤ ⊕ ℕ // haltAttachMemV e u = true}⦄,
      H.Adj m x → ht x ≤ ht m →
      (∃ z : ℤ, m.1 = .inl z ∧ ((1 ≤ z ∧ x.1 = .inl (z - 1)) ∨ (z ≤ -1 ∧ x.1 = .inl (z + 1)))) ∨
      (∃ s : ℕ, m.1 = .inr s ∧ ((x.1 = .inl (s : ℤ) ∧ haltsAt e s = true) ∨
        (x.1 = .inr (s - 1) ∧ haltsAt e s = false))) := by
    intro ⟨m, _⟩ ⟨x, _⟩ hadj hle; have h' : haltAttachAdjBool e m x = true := hadj
    rcases m with mz | ms <;> rcases x with xz | xs <;> dsimp only [ht] at hle
    · simp only [haltAttachAdjBool, Bool.or_eq_true, decide_eq_true_eq] at h'
      left; refine ⟨mz, rfl, ?_⟩
      rcases h' with rfl | rfl
      · right; exact ⟨by omega, congrArg Sum.inl (by omega)⟩
      · left; exact ⟨by omega, congrArg Sum.inl (by omega)⟩
    · simp only [haltAttachAdjBool, Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [h'.1] at hle; simp at hle
    · simp only [haltAttachAdjBool, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact .inr ⟨ms, rfl, .inl ⟨congrArg Sum.inl h'.1, h'.2⟩⟩
    · simp only [haltAttachAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
      right; refine ⟨ms, rfl, .inr ?_⟩
      rcases h' with ⟨_, rfl⟩ | ⟨hxs, rfl⟩
      · omega
      · exact ⟨rfl, by
          rw [Bool.eq_false_iff]; intro ha
          rw [haltsAt_eq_true_iff] at ha; exact Bool.false_ne_true (ha.1.symm.trans hxs)⟩
  have hH : H.IsTree := by
    refine ⟨haltAttach_connected_induced e, SimpleGraph.isAcyclic_of_forall_adj_le_eq ht
      fun m x y hadjx hadjy hxm hym ↦ ?_⟩
    rcases hparent hadjx hxm with ⟨mz, hm, h1⟩ | ⟨ms, hm, h1⟩ <;>
      rcases hparent hadjy hym with ⟨mz', hm', h2⟩ | ⟨ms', hm', h2⟩
    · obtain rfl := Sum.inl.inj (hm.symm.trans hm'); apply Subtype.ext
      rcases h1 with ⟨_, hx⟩ | ⟨_, hx⟩ <;> rcases h2 with ⟨_, hy⟩ | ⟨_, hy⟩ <;>
        first | exact hx.trans hy.symm | omega
    · cases hm.symm.trans hm'
    · cases hm.symm.trans hm'
    · obtain rfl := Sum.inr.inj (hm.symm.trans hm'); apply Subtype.ext
      rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hy, h2⟩ | ⟨hy, h2⟩ <;>
        first | exact hx.trans hy.symm | (rw [h1] at h2; cases h2)
  exact ⟨(SimpleGraph.Iso.connected_iff (haltAttachInducedIso e).symm).mp hH.1, fun _ c hc ↦
    hH.2 (c.map (haltAttachInducedIso e).toHom) (hc.map (haltAttachInducedIso e).injective)⟩

/-- Every `haltAttachTree e` is a tree as a `Graph`. -/
theorem isTree_haltAttachTree (e : ℕ) : (haltAttachTree e).toGraph.IsTree :=
  graph_isTree_of_induced_isTree (isTree_induced_haltAttachTree e)

private lemma haltAttachTree_two_le_degree (e : ℕ) :
    ∀ v ∈ V((haltAttachTree e).toGraph), 2 ≤ (haltAttachTree e).toGraph.degree v := by
  intro v hv
  have hloc := ((isUniformlyHighlyComputable_def haltAttachTree).mp
    isUniformlyHighlyComputable_haltAttachTree).2.2.2 e v hv
  rw [SubNatSimpleGraph.vertexSet_toGraph] at hv; let u := ofNat (ℤ ⊕ ℕ) v
  have h2adj : ∀ a b : ℤ ⊕ ℕ, a ≠ b → haltAttachAdjBool e u a = true →
      haltAttachAdjBool e u b = true → 2 ≤ (haltAttachTree e).toGraph.degree v :=
    fun a b hab ha hb ↦ by
      have mkL : ∀ c, haltAttachAdjBool e u c = true →
          (haltAttachTree e).toGraph.IsLink s(v, encode c) v (encode c) := fun c hc ↦
        (SubNatSimpleGraph.toGraph_isLink _).mpr ⟨hv, by
          change haltAttachMemV e (ofNat _ (encode c)) = true; rw [Denumerable.ofNat_encode]
          exact (haltAttachMem_of_adj e u c hc).2,
          by change haltAttachAdjBool e u (ofNat _ (encode c)) = true
             rw [Denumerable.ofNat_encode]; exact hc, rfl⟩
      have hneE : s(v, encode a) ≠ s(v, encode b) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hab (encode_injective h')
        · have h1 := congrArg (ofNat (ℤ ⊕ ℕ)) h'; rw [Denumerable.ofNat_encode] at h1
          rw [← h1, haltAttachAdjBool_irrefl] at hb; cases hb
      have _ := (isTree_haltAttachTree e).loopless
      rw [(haltAttachTree e).toGraph.degree_eq_incidenceCount v, Graph.incidenceCount_def,
        ← Finset.card_pair hneE, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun g hg ↦ ?_) hloc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact (Graph.mem_incidenceSet _ _).mpr (mkL a ha).inc_left
      · exact (Graph.mem_incidenceSet _ _).mpr (mkL b hb).inc_left
  rcases h_u : ofNat (ℤ ⊕ ℕ) v with z | s
  · refine h2adj (.inl (z - 1)) (.inl (z + 1)) (fun h ↦ by injection h with h; omega) ?_ ?_ <;>
      rw [show u = .inl z from h_u] <;> simp [haltAttachAdjBool]
  · have hs : haltsWithin e s = true := by
      change haltAttachMemV e (ofNat (ℤ ⊕ ℕ) v) = true at hv; rw [h_u] at hv; exact hv
    by_cases ha : haltsAt e s = true
    · refine h2adj (.inl (s : ℤ)) (.inr (s + 1)) (fun h ↦ by cases h) ?_ ?_ <;>
        rw [show u = .inr s from h_u] <;> simp [haltAttachAdjBool, ha, hs]
    · have hprev : haltsWithin e (s - 1) = true := by
        by_contra hnp
        exact ha (haltsAt_eq_true_iff.mpr ⟨Bool.eq_false_iff.mpr hnp, hs⟩)
      have hs0 : 0 < s := pos_of_haltsWithin hs
      refine h2adj (.inr (s - 1)) (.inr (s + 1)) (fun h ↦ by injection h with h; omega) ?_ ?_ <;>
        rw [show u = .inr s from h_u] <;>
        simp only [haltAttachAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      · right; exact ⟨hprev, by omega⟩
      · left; exact ⟨hs, trivial⟩

/-- Every nonempty finite subset of edges of `haltAttachTree e` separates `haltAttachTree e`. -/
theorem haltAttachTree_sep_iff (e : ℕ) (E : Set (Sym2 ℕ)) :
    E ∈ (haltAttachTree e).sep ↔ E ⊆ E((haltAttachTree e).toGraph) ∧ E.Finite ∧ E.Nonempty := by
  rw [SubNatSimpleGraph.sep_def, Graph.mem_sepSet_iff]
  refine ⟨fun ⟨hsub, hfin, h2⟩ ↦ ⟨hsub, hfin, by_contra fun hne ↦ ?_⟩,
    fun ⟨hsub, hfin, hne⟩ ↦ ⟨hsub, hfin, two_le_infCompCount_of_isTree_of_two_le_degree
      (isTree_haltAttachTree e) (((isUniformlyHighlyComputable_def haltAttachTree).mp
        isUniformlyHighlyComputable_haltAttachTree).2.2.2 e)
      (haltAttachTree_two_le_degree e) hsub hfin hne⟩⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hne] at h2
  have hle1 := infCompCount_le_card_add_one (connected_haltAttachTree e) Set.finite_empty
  simp only [Set.empty_inter, Set.ncard_empty] at hle1
  exact absurd (h2.trans hle1) (by decide)

/-- The separation problem for `haltAttachTree` is uniformly decidable in `(e, E)`. -/
theorem computablePred_haltAttachTree_sep :
    ComputablePred fun p : ℕ × Sym2NatFinset ↦
      (p.2 : Set (Sym2 ℕ)) ∈ (haltAttachTree p.1).sep := by
  let edgeBool : ℕ → Sym2 ℕ → Bool := fun e g ↦
    let q := sym2NatEquiv g
    haltAttachAdjBool e (ofNat (ℤ ⊕ ℕ) q.1) (ofNat (ℤ ⊕ ℕ) (q.1 + q.2))
  have hq : Primrec fun p : ℕ × Sym2 ℕ ↦ sym2NatEquiv p.2 := primrec_sym2NatEquiv.comp Primrec.snd
  have hedgeBool : Primrec₂ edgeBool := Primrec₂.mk <| (primrec_haltAttachAdjBool.comp
    (Primrec.fst.pair (((Primrec.ofNat (ℤ ⊕ ℕ)).comp (Primrec.fst.comp hq)).pair
      ((Primrec.ofNat (ℤ ⊕ ℕ)).comp (Primrec.nat_add.comp (Primrec.fst.comp hq)
        (Primrec.snd.comp hq)))))).of_eq fun _ ↦ rfl
  have hedge_iff : ∀ e g, edgeBool e g = true ↔ g ∈ E((haltAttachTree e).toGraph) := fun e g ↦ by
    conv_rhs => rw [(sym2NatEquiv_eta g).symm, SubNatSimpleGraph.edgeSet_toGraph,
      SimpleGraph.mem_edgeSet]
    rfl
  let test : ℕ × Sym2NatFinset → Bool := fun p ↦
    decide (0 < (finsetToList p.2).length) && (finsetToList p.2).all (edgeBool p.1)
  have htest : Primrec test := pAnd ((Primrec.nat_lt.comp (Primrec.const 0)
      (Primrec.list_length.comp (primrec_finsetToList.comp Primrec.snd))).decide)
    (primrec_listAll_bool (primrec_finsetToList.comp Primrec.snd)
      (hedgeBool.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  refine ComputablePred.computable_iff.mpr ⟨test, htest.to_comp, funext fun ⟨e, E⟩ ↦ propext ?_⟩
  rw [haltAttachTree_sep_iff]
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_finsetToList]
  constructor
  · rintro ⟨hsub, _, x, hx⟩
    exact ⟨List.length_pos_of_mem (mem_finsetToList.mpr (Finset.mem_coe.mp hx)),
      fun g hg ↦ (hedge_iff e g).mpr (hsub (Finset.mem_coe.mp hg))⟩
  · rintro ⟨hlen, hall⟩
    refine ⟨fun g hg ↦ (hedge_iff e g).mp (hall g (Finset.mem_coe.mp hg)), E.finite_toSet, ?_⟩
    rcases h : finsetToList E with _ | ⟨x, _⟩
    · simp [h] at hlen
    · exact ⟨x, Finset.mem_coe.mpr (mem_finsetToList.mp (h ▸ List.mem_cons_self))⟩

private lemma locallyFinite_haltAttachInduce (e : ℕ) :
    Nonempty ((haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true}).LocallyFinite := by
  refine ⟨fun ⟨u, _⟩ ↦ ?_⟩
  let S : Finset (ℤ ⊕ ℕ) := match u with
    | .inl z => {.inl (z - 1), .inl (z + 1), .inr z.toNat}
    | .inr s => {.inr (s - 1), .inr (s + 1), .inl (s : ℤ)}
  refine ((S.finite_toSet.preimage Subtype.val_injective.injOn).subset fun ⟨v, _⟩ hadj ↦
    ?_).fintype
  cases u with
  | inl z =>
    have hadj' : haltAttachAdjBool e (.inl z) v = true := hadj
    simpa [S] using haltAttach_adj_mem_cands hadj'
  | inr s =>
    have hadj' : haltAttachAdjBool e (.inr s) v = true := hadj
    simpa [S] using haltAttach_adj_mem_cands hadj'

/-- When `e ∉ diagonalHaltingSet`, `haltAttachTree e` has `2` ends. -/
theorem ends_haltAttachTree_eq_two_of_notMem {e : ℕ}
    (he : e ∉ Nat.Partrec.diagonalHaltingSet) : (haltAttachTree e).ends = 2 := by
  have hloc := ((isUniformlyHighlyComputable_def haltAttachTree).mp
    isUniformlyHighlyComputable_haltAttachTree).2.2.2 e
  rw [subNat_ends_of_iso hloc (haltAttachInducedIso e)]
  have hnh : ∀ s, haltsWithin e s = false := fun s ↦
    Bool.eq_false_iff.mpr fun hs ↦ he (exists_haltsWithin_iff.mp ⟨s, hs⟩)
  let H := (haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true}
  obtain ⟨_⟩ := locallyFinite_haltAttachInduce e
  have _ : Fact H.Preconnected := ⟨(haltAttach_connected_induced e).preconnected⟩
  let rP : H.Ray := ⟨fun n ↦ ⟨.inl ((n + 1 : ℕ) : ℤ), rfl⟩,
    fun _ _ h ↦ by have := Int.ofNat.inj (Sum.inl.inj (congrArg Subtype.val h)); omega,
    fun n ↦ by change haltAttachAdjBool e (.inl ((n + 1 : ℕ) : ℤ))
                  (.inl ((n + 1 + 1 : ℕ) : ℤ)) = true
               simp [haltAttachAdjBool]⟩
  let rN : H.Ray := ⟨fun n ↦ ⟨.inl (-((n + 1 : ℕ) : ℤ)), rfl⟩,
    fun _ _ h ↦ by
      have := Int.ofNat.inj (neg_inj.mp (Sum.inl.inj (congrArg Subtype.val h))); omega,
    fun n ↦ by change haltAttachAdjBool e (.inl (-((n + 1 : ℕ) : ℤ)))
                  (.inl (-((n + 1 + 1 : ℕ) : ℤ))) = true
               simp [haltAttachAdjBool]⟩
  refine endCount_eq_two_of_rays H {⟨.inl 0, rfl⟩} rP rN
    (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ ⟨m, hm⟩ ↦ by
      have := Sum.inl.inj (congrArg Subtype.val (hn.trans hm.symm)); dsimp [rP, rN] at this; omega)
    (by
      ext ⟨u, hu⟩
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_range]
      rcases u with z | s
      · refine ⟨fun h0 ↦ ?_, fun h h0 ↦ ?_⟩
        · rcases lt_or_gt_of_ne (fun h ↦ h0 (Subtype.ext (congrArg Sum.inl h))) with h | h
          · exact .inr ⟨(-z - 1).toNat, Subtype.ext (by dsimp [rN]; congr 1; omega)⟩
          · exact .inl ⟨(z - 1).toNat, Subtype.ext (by dsimp [rP]; congr 1; omega)⟩
        · rcases h with ⟨n, hb⟩ | ⟨n, hb⟩ <;>
            have := congrArg Subtype.val (hb.trans h0) <;>
            dsimp [rP, rN] at this <;> injection this with h' <;> omega
      · simp [haltAttachMemV, hnh s] at hu)
    fun n m hadj ↦ by
      have h' : haltAttachAdjBool e (.inl ((n + 1 : ℕ) : ℤ))
        (.inl (-((m + 1 : ℕ) : ℤ))) = true := hadj
      simp only [haltAttachAdjBool, Bool.or_eq_true, decide_eq_true_eq] at h'; omega

/-- `(haltAttachTree e).ends = 3` if and only if `e ∈ Nat.Partrec.diagonalHaltingSet`. -/
theorem ends_haltAttachTree_eq_three_iff (e : ℕ) :
    (haltAttachTree e).ends = 3 ↔ e ∈ Nat.Partrec.diagonalHaltingSet := by
  refine ⟨fun h3 ↦ by_contra fun hnot ↦ ?_, fun he ↦ ?_⟩
  · rw [ends_haltAttachTree_eq_two_of_notMem hnot] at h3; exact absurd h3 (by decide)
  have hloc := ((isUniformlyHighlyComputable_def haltAttachTree).mp
    isUniformlyHighlyComputable_haltAttachTree).2.2.2 e
  rw [subNat_ends_of_iso hloc (haltAttachInducedIso e)]
  obtain ⟨s₀, hs₀⟩ := exists_haltsAt_iff.mpr he
  have hs0_w : haltsWithin e s₀ = true := haltsWithin_of_haltsAt hs₀
  let H := (haltAttachℤ e).induce {u : ℤ ⊕ ℕ | haltAttachMemV e u = true}
  obtain ⟨_⟩ := locallyFinite_haltAttachInduce e
  have _ : Fact H.Preconnected := ⟨(haltAttach_connected_induced e).preconnected⟩
  let K₀ : Finset {u : ℤ ⊕ ℕ // haltAttachMemV e u = true} :=
    (Finset.Icc (-(s₀ : ℤ)) (s₀ : ℤ)).image fun z ↦ ⟨.inl z, rfl⟩
  let r : Bool ⊕ Unit → H.Ray
    | .inl true => ⟨fun n ↦ ⟨.inl ((s₀ + 1 + n : ℕ) : ℤ), rfl⟩,
        fun _ _ h ↦ by have := Int.ofNat.inj (Sum.inl.inj (congrArg Subtype.val h)); omega,
        fun n ↦ by change haltAttachAdjBool e (.inl ((s₀ + 1 + n : ℕ) : ℤ))
                      (.inl ((s₀ + 1 + (n + 1) : ℕ) : ℤ)) = true
                   have hadd : ((s₀ + 1 + (n + 1) : ℕ) : ℤ) =
                       ((s₀ + 1 + n : ℕ) : ℤ) + 1 := by omega
                   rw [hadd]; simp [haltAttachAdjBool]⟩
    | .inl false => ⟨fun n ↦ ⟨.inl (-((s₀ + 1 + n : ℕ) : ℤ)), rfl⟩,
        fun _ _ h ↦ by
          have := Int.ofNat.inj (neg_inj.mp (Sum.inl.inj (congrArg Subtype.val h))); omega,
        fun n ↦ by change haltAttachAdjBool e (.inl (-((s₀ + 1 + n : ℕ) : ℤ)))
                      (.inl (-((s₀ + 1 + (n + 1) : ℕ) : ℤ))) = true
                   have hsub : -((s₀ + 1 + (n + 1) : ℕ) : ℤ) =
                       -((s₀ + 1 + n : ℕ) : ℤ) - 1 := by omega
                   rw [hsub]; simp only [haltAttachAdjBool, Bool.or_eq_true, decide_eq_true_eq]
                   right; omega⟩
    | .inr () => ⟨fun n ↦ ⟨.inr (s₀ + n), haltsWithin_mono (by omega) hs0_w⟩,
        fun _ _ h ↦ by have := Sum.inr.inj (congrArg Subtype.val h); omega,
        fun n ↦ by change haltAttachAdjBool e (.inr (s₀ + n)) (.inr (s₀ + (n + 1))) = true
                   simp [haltAttachAdjBool, haltsWithin_mono (by omega : s₀ ≤ s₀ + n) hs0_w,
                     Nat.add_assoc]⟩
  have hdisj : Pairwise fun i j : Bool ⊕ Unit ↦
      Disjoint (Set.range (r i).1) (Set.range (r j).1) := by
    intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have hv := congrArg Subtype.val hm
    rcases i with ⟨_ | _⟩ | ⟨⟩ <;> rcases j with ⟨_ | _⟩ | ⟨⟩ <;>
      dsimp [r] at hv <;> first | exact hij rfl | cases hv | (injection hv with h'; omega)
  have hpart : (K₀ : Set _)ᶜ = ⋃ i : Bool ⊕ Unit, Set.range (r i).1 := by
    ext ⟨u, hu⟩; simp only [K₀, Finset.coe_image, Finset.coe_Icc, Set.mem_compl_iff,
      Set.mem_image, Set.mem_Icc, Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hnotK; rcases u with z | s
      · have hz : z < -(s₀ : ℤ) ∨ (s₀ : ℤ) < z := by
          by_contra hnot; push Not at hnot; exact hnotK ⟨z, hnot, rfl⟩
        rcases hz with h | h
        · exact ⟨.inl false, (-z - (s₀ + 1)).toNat, Subtype.ext (by dsimp [r]; congr 1; omega)⟩
        · exact ⟨.inl true, (z - (s₀ + 1)).toNat, Subtype.ext (by dsimp [r]; congr 1; omega)⟩
      · have hle : s₀ ≤ s := by
          by_contra hlt
          have := haltsWithin_mono (by omega : s ≤ s₀ - 1) hu
          rw [haltsAt_eq_true_iff, this] at hs₀; cases hs₀.1
        exact ⟨.inr (), s - s₀, Subtype.ext (by dsimp [r]; congr 1; omega)⟩
    · rintro ⟨i, n, h⟩ ⟨z, hz, heq⟩
      have hv := congrArg Subtype.val (h.trans heq.symm)
      rcases i with ⟨_ | _⟩ | ⟨⟩ <;> dsimp [r] at hv <;> cases hv <;> omega
  have hnoedge : ∀ i j : Bool ⊕ Unit, i ≠ j → ∀ u ∈ Set.range (r i).1,
      ∀ v ∈ Set.range (r j).1, ¬ H.Adj u v := by
    have h12 : ∀ n m : ℕ, ¬ H.Adj ⟨.inl (-((s₀ + 1 + n : ℕ) : ℤ)), rfl⟩
        ⟨.inl ((s₀ + 1 + m : ℕ) : ℤ), rfl⟩ := fun n m h ↦ by
      have h' : haltAttachAdjBool e (.inl (-((s₀ + 1 + n : ℕ) : ℤ)))
          (.inl ((s₀ + 1 + m : ℕ) : ℤ)) = true := h
      simp only [haltAttachAdjBool, Bool.or_eq_true, decide_eq_true_eq] at h'; omega
    have h13 : ∀ n m : ℕ, ¬ H.Adj ⟨.inl (-((s₀ + 1 + n : ℕ) : ℤ)), rfl⟩
        ⟨.inr (s₀ + m), haltsWithin_mono (by omega) hs0_w⟩ := fun n m h ↦ by
      have h' : haltAttachAdjBool e (.inl (-((s₀ + 1 + n : ℕ) : ℤ)))
          (.inr (s₀ + m)) = true := h
      simp only [haltAttachAdjBool, Bool.and_eq_true, decide_eq_true_eq] at h'; omega
    have h23 : ∀ n m : ℕ, ¬ H.Adj ⟨.inl ((s₀ + 1 + n : ℕ) : ℤ), rfl⟩
        ⟨.inr (s₀ + m), haltsWithin_mono (by omega) hs0_w⟩ := fun n m h ↦ by
      have h' : haltAttachAdjBool e (.inl ((s₀ + 1 + n : ℕ) : ℤ))
          (.inr (s₀ + m)) = true := h
      simp only [haltAttachAdjBool, Bool.and_eq_true, decide_eq_true_eq] at h'
      have hlt := haltsAt_unique hs₀ h'.2; omega
    intro i j hij u ⟨n, hn⟩ v ⟨m, hm⟩; subst hn hm
    rcases i with ⟨_ | _⟩ | ⟨⟩ <;> rcases j with ⟨_ | _⟩ | ⟨⟩ <;> intro h
    · exact hij rfl
    · exact h12 n m h
    · exact h13 n m h
    · exact h12 m n h.symm
    · exact hij rfl
    · exact h23 n m h
    · exact h13 m n h.symm
    · exact h23 m n h.symm
    · exact hij rfl
  simpa [Fintype.card_sum, Fintype.card_bool] using
    SimpleGraph.endCount_eq_of_ray_decomposition H K₀ r hdisj hpart hnoedge

end HaltAttachTree

section KleeneBoxProd

/-- Highly computable one-ended graph formed by transporting the Cartesian box product
`kleeneTreeNatGraph □ kleeneTreeNatGraph` onto `ℕ` via `Nat.pair`/`Nat.unpair`. -/
noncomputable def kleeneBoxProd : SubNatSimpleGraph :=
  SubNatSimpleGraph.ofTotal
    ((Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).comap Nat.unpair)

@[simp] theorem kleeneBoxProd_verts : kleeneBoxProd.verts = Set.univ :=
  SubNatSimpleGraph.ofTotal_verts _

@[simp] theorem kleeneBoxProd_adj (u v : ℕ) :
    kleeneBoxProd.graph.Adj u v ↔
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).Adj
        u.unpair v.unpair := by rw [kleeneBoxProd, SubNatSimpleGraph.ofTotal_graph]; rfl

/-- Canonical graph isomorphism between `kleeneBoxProd.graph` and
`kleeneTreeNatGraph □ kleeneTreeNatGraph`. -/
noncomputable def kleeneBoxProd_iso :
    kleeneBoxProd.graph ≃g
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph) where
  toEquiv := ⟨Nat.unpair, fun p ↦ Nat.pair p.1 p.2, Nat.pair_unpair,
    fun p ↦ Nat.unpair_pair p.1 p.2⟩
  map_rel_iff' := by simp

@[simp] theorem kleeneBoxProd_iso_apply (v : ℕ) : kleeneBoxProd_iso v = Nat.unpair v := by rfl

@[simp] theorem kleeneBoxProd_iso_symm_apply (p : ℕ × ℕ) :
    kleeneBoxProd_iso.symm p = Nat.pair p.1 p.2 := by rfl

/-- Graph isomorphism between `kleeneBoxProd.inducedSimpleGraph` and
`kleeneTreeNatGraph □ kleeneTreeNatGraph`. -/
noncomputable def kleeneBoxProd_inducedIso :
    kleeneBoxProd.inducedSimpleGraph ≃g
      (Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph) :=
  totalInducedIso kleeneBoxProd_verts kleeneBoxProd_iso

/-- `kleeneBoxProd` is highly computable. -/
theorem isHighlyComputable_kleeneBoxProd : IsHighlyComputable kleeneBoxProd := by
  classical
  have hV : ComputablePred (· ∈ kleeneBoxProd.verts) :=
    ComputablePred.computable_iff.mpr ⟨_, Computable.const true, funext fun _ ↦ propext (by simp)⟩
  have hKc := Computability.computablePred_kleeneTreeNatGraph_adj.decide
  have hF := Computable.fst.comp Computable.unpair; have hS := Computable.snd.comp Computable.unpair
  have hEq : Computable fun p : ℕ × ℕ ↦ decide (p.1 = p.2) := Primrec.eq.decide.to_comp
  have hb1 := Primrec.and.to_comp.comp (hEq.comp ((hF.comp .fst).pair (hF.comp .snd)))
    (hKc.comp ((hS.comp .fst).pair (hS.comp .snd)))
  have hb2 := Primrec.and.to_comp.comp (hKc.comp ((hF.comp .fst).pair (hF.comp .snd)))
    (hEq.comp ((hS.comp .fst).pair (hS.comp .snd)))
  have hE : ComputablePred fun p : ℕ × ℕ ↦ kleeneBoxProd.graph.Adj p.1 p.2 :=
    ComputablePred.computable_iff.mpr ⟨_, Primrec.or.to_comp.comp hb1 hb2, funext fun _ ↦ propext
      (by simp only [kleeneBoxProd_adj, SimpleGraph.boxProd_adj, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; tauto)⟩
  have hG : kleeneBoxProd.toGraph = Graph.ofSimpleGraph kleeneBoxProd.graph := by
    simp [kleeneBoxProd, SubNatSimpleGraph.ofTotal_toGraph, SubNatSimpleGraph.ofTotal_graph]
  have hlocS : kleeneBoxProd.graph.LocallyFinite := fun v ↦
    (((Computability.kleeneTreeNatGraph □ Computability.kleeneTreeNatGraph).neighborFinset
      v.unpair |>.image fun p ↦ Nat.pair p.1 p.2).finite_toSet.subset fun w hw ↦
        Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨w.unpair, by simpa using (kleeneBoxProd_adj v w).mp hw, Nat.pair_unpair w⟩)).fintype
  have hloc : ∀ v ∈ V(kleeneBoxProd.toGraph), (kleeneBoxProd.toGraph.incidenceSet v).Finite := by
    intro v _; let _ := hlocS; rw [hG, Graph.incidenceSet_ofSimpleGraph]
    simpa [SimpleGraph.coe_incidenceFinset] using
      (kleeneBoxProd.graph.incidenceFinset v).finite_toSet
  have hdeg : Computable fun v : ℕ ↦ kleeneBoxProd.toGraph.degree v := by
    refine (Primrec.nat_add.to_comp.comp (Computability.computable_degree_kleeneTreeNatGraph.comp
      hF) (Computability.computable_degree_kleeneTreeNatGraph.comp hS)).of_eq fun v ↦ ?_
    let _ := hlocS
    let eN : kleeneBoxProd.graph.neighborSet v ≃ (Computability.kleeneTreeNatGraph □
        Computability.kleeneTreeNatGraph).neighborSet v.unpair :=
      ⟨fun ⟨w, hw⟩ ↦ ⟨w.unpair, kleeneBoxProd_iso.map_rel_iff.mpr hw⟩,
        fun ⟨p, hp⟩ ↦ ⟨Nat.pair p.1 p.2, kleeneBoxProd_iso.map_rel_iff.mp (by simpa using hp)⟩,
        fun ⟨w, _⟩ ↦ Subtype.ext (Nat.pair_unpair w), fun ⟨p, _⟩ ↦ Subtype.ext (Nat.unpair_pair ..)⟩
    have hcard : kleeneBoxProd.graph.degree v = (Computability.kleeneTreeNatGraph □
        Computability.kleeneTreeNatGraph).degree v.unpair := by
      simp only [← SimpleGraph.card_neighborSet_eq_degree]; convert Fintype.card_congr eN
    rw [hG, Graph.degree_ofSimpleGraph kleeneBoxProd.graph v, hcard, SimpleGraph.degree_boxProd]
  exact (isHighlyComputable_def _).mpr ⟨(isComputableGraph_def _).mpr ⟨hV, hE⟩, hloc, hdeg⟩

/-- `kleeneBoxProd` is connected. -/
theorem connected_kleeneBoxProd : kleeneBoxProd.toGraph.Connected :=
  subNat_connected_of_iso kleeneBoxProd_inducedIso
    (Computability.isTree_kleeneTreeNatGraph.connected.boxProd
      Computability.isTree_kleeneTreeNatGraph.connected)

/-- `kleeneBoxProd` has exactly `1` end. -/
theorem ends_kleeneBoxProd_eq_one : kleeneBoxProd.ends = 1 := by
  rw [subNat_ends_of_iso ((isHighlyComputable_def _).mp isHighlyComputable_kleeneBoxProd).2.1
    kleeneBoxProd_inducedIso]
  exact SimpleGraph.endCount_boxProd Computability.isTree_kleeneTreeNatGraph.connected
    Computability.isTree_kleeneTreeNatGraph.connected

end KleeneBoxProd

end Papers.arxiv_2409_03113
