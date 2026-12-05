module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.MinDegreeBounds
public import Papers.arxiv_2406_17820.NeighborhoodPartition
public import Papers.arxiv_2406_17820.Preliminaries

import PaperLib.Combinatorics.SpectralGraph.Nosal
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral Condition Implying Doubly Chorded Cycles (Theorem 1.1)

This module formalizes Section 3 (`\label{double3}`, lines 271–447) of Xu and Zhou
(`arXiv:2406.17820`): any `n`-vertex (`n ≥ 3`) graph containing no doubly chorded cycles has
adjacency spectral radius at most `1 / 2 + √(2 * n - 15 / 4)`, with equality if and only if it is
isomorphic to `K_{1, 1, n - 2}` (`graphK11 n`).

## Main declarations

* `adjSpectralRadius_le_dccSpectralBound_of_not_hasDoublyChordedCycle`: Theorem 1.1 spectral
  upper bound and equality characterization.
* `exists_not_hasDoublyChordedCycle_eq_dccSpectralBound`: joint non-vacuity witness at `n = 5`
  using `graphK11 5`.

## Source correspondence

* Section 3 (`\label{3cut}`,
  `\eqref{3eq}`, `\eqref{3eqx1}`, `\eqref{3eqx2}`, `\eqref{3eqx0}`, `\eqref{3e}`, `\eqref{bo}`,
  `\eqref{3ee}`, and Theorem 1.1 `\label{double3}`, lines 271–447).

## Formalization Notes

None (line 389's `e(X₀', Y₁ ∪ Y₂)` sum is proved via `e(X₀, Y₁²) = 0` from `\eqref{3eqx1}`).
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Isomorphism Helpers, Small Cases (`n = 3, 4`), Cycle Gadgets & Connectedness -/

private lemma fin_eq_zero_of_eq_one {n : ℕ} (hn : n = 1) (x : Fin n) :
    x = ⟨0, hn ▸ Nat.zero_lt_one⟩ := Fin.ext (by have := x.isLt; omega)

private lemma mem_Y_ne_u {V : Type*} [Fintype V] [DecidableEq V] {u w : V} {X Y : Finset V}
    (hY : Y = univ \ insert u X) (hw : w ∈ Y) : w ≠ u :=
  fun h ↦ (mem_sdiff.mp (hY ▸ hw)).2 (h ▸ mem_insert_self _ _)

private lemma mem_X_ne_mem_Y {V : Type*} [Fintype V] [DecidableEq V] {u a b : V} {X Y : Finset V}
    (hY : Y = univ \ insert u X) (ha : a ∈ X) (hb : b ∈ Y) : a ≠ b :=
  fun h ↦ (mem_sdiff.mp (hY ▸ hb)).2 (mem_insert_of_mem (h ▸ ha))

private lemma connected_graphK11 (n : ℕ) : (graphK11 n).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0, ⟨0, by simp⟩⟩, fun ⟨i, xi⟩ ↦ ?_⟩
  by_cases h0 : i = 0
  · subst h0; obtain rfl := fin_eq_zero_of_eq_one (by simp) xi; exact Reachable.refl _
  · exact Adj.reachable (graphK11_adj.mpr (Ne.symm h0))

private lemma nonempty_iso_graphK11_of_parts {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b : V} {S : Finset V} (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S)
    (hcard : S.card = Fintype.card V - 2) (hcover : ∀ x : V, x = a ∨ x = b ∨ x ∈ S)
    (hadj_ab : G.Adj a b) (hadj_aS : ∀ x ∈ S, G.Adj a x) (hadj_bS : ∀ x ∈ S, G.Adj b x)
    (hnot_SS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : Nonempty (G ≃g graphK11 (Fintype.card V)) := by
  classical
  let eS : S ≃ Fin (![1, 1, Fintype.card V - 2] 2) := Fintype.equivFinOfCardEq (by simp [hcard])
  have hxS : ∀ x : V, x ≠ a → x ≠ b → x ∈ S :=
    fun x hxa hxb ↦ ((hcover x).resolve_left hxa).resolve_left hxb
  have hneq : ∀ z ∈ S, z ≠ a ∧ z ≠ b := fun z hz ↦ ⟨fun h ↦ ha (h ▸ hz), fun h ↦ hb (h ▸ hz)⟩
  let f : V → Σ i : Fin 3, Fin (![1, 1, Fintype.card V - 2] i) := fun x ↦
    if hxa : x = a then ⟨0, ⟨0, by simp⟩⟩
    else if hxb : x = b then ⟨1, ⟨0, by simp⟩⟩ else ⟨2, eS ⟨x, hxS x hxa hxb⟩⟩
  have hf1 : ∀ z : V, (f z).1 = if z = a then 0 else if z = b then 1 else 2 := fun z ↦ by
    dsimp [f]; split_ifs <;> rfl
  refine ⟨{
    toFun := f, invFun := fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, j⟩ => (eS.symm j).1
    left_inv := fun x ↦ by
      dsimp [f]; split_ifs with hxa hxb
      exacts [hxa.symm, hxb.symm, congrArg Subtype.val (eS.symm_apply_apply ⟨x, _⟩)]
    right_inv := by
      rintro ⟨i, j⟩; fin_cases i
      · obtain rfl := fin_eq_zero_of_eq_one (by simp) j; simp [f]
      · obtain rfl := fin_eq_zero_of_eq_one (by simp) j; simp [f, hab.symm]
      · obtain ⟨hna, hnb⟩ := hneq _ (eS.symm j).2; change f (eS.symm j).1 = ⟨2, j⟩; dsimp [f]
        split_ifs with h1 h2
        exacts [absurd h1 hna, absurd h2 hnb, Sigma.ext rfl (heq_of_eq (eS.apply_symm_apply j))]
    map_rel_iff' := fun {x y} ↦ by
      rw [graphK11_adj]; change (f x).1 ≠ (f y).1 ↔ G.Adj x y; rw [hf1 x, hf1 y]
      rcases hcover x with rfl | rfl | hx <;> rcases hcover y with rfl | rfl | hy <;>
        simp [hab.symm, hadj_ab, hadj_ab.symm]
      · simp [hneq y hy, hadj_aS y hy]
      · simp [hneq y hy, hadj_bS y hy]
      · simp [hneq x hx, (hadj_aS x hx).symm]
      · simp [hneq x hx, (hadj_bS x hx).symm]
      · simp [hneq x hx, hneq y hy, hnot_SS x hx y hy] }⟩

private lemma hasDoublyChordedCycle_top_of_four_le {V : Type*} [Fintype V]
    (hn : 4 ≤ Fintype.card V) : HasDoublyChordedCycle (⊤ : SimpleGraph V) := by
  let e := (Fintype.equivFin V).symm; let v : Fin 4 → V := fun i ↦ e ⟨i.1, by omega⟩
  have hv : Function.Injective v := fun i j h ↦
    Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (e.injective h))
  have hnd : [v 0, v 1, v 2, v 3].Nodup := by simp [List.nodup_cons, hv.eq_iff, Fin.ext_iff]
  let q : (⊤ : SimpleGraph V).Walk (v 0) (v 3) := Walk.cons (hv.ne (by decide : (0 : Fin 4) ≠ 1))
    (Walk.cons (hv.ne (by decide : (1 : Fin 4) ≠ 2)) (Walk.cons (hv.ne (by decide)) .nil))
  exact hasDoublyChordedCycle_of_cons_isPath ((Walk.isPath_def (p := q)).mpr hnd) (by simp [q])
    (hv.ne (by decide : (3 : Fin 4) ≠ 0)) (i₁ := 0) (j₁ := 2) (i₂ := 1) (j₂ := 3) (by decide)
    (by decide) (by simp [q]) (by simp [q]) (by simpa [q] using hv.ne (by decide)) (by decide)
    (by simp [q]) (by simp [q]) (by simpa [q] using hv.ne (by decide))

private lemma theorem11_card_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 3) :
    G.adjSpectralRadius ≤ dccSpectralBound (Fintype.card V) ∧
      (G.adjSpectralRadius = dccSpectralBound (Fintype.card V) ↔
        Nonempty (G ≃g graphK11 (Fintype.card V))) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htop_eq : (⊤ : SimpleGraph V).adjSpectralRadius = dccSpectralBound (Fintype.card V) := by
    rw [adjSpectralRadius_top, hcard, dccSpectralBound_def,
      show (2 * ((3 : ℕ) : ℝ) - 15 / 4) = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hiso_top : Nonempty ((⊤ : SimpleGraph V) ≃g graphK11 (Fintype.card V)) := by
    let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    refine nonempty_iso_graphK11_of_parts (G := ⊤) (a := e 0) (b := e 1) (S := {e 2})
      (e.injective.ne (by decide)) (by simp [e.injective.eq_iff]) (by simp [e.injective.eq_iff])
      (by simp [hcard]) (fun x ↦ by obtain ⟨i, rfl⟩ := e.surjective x; fin_cases i <;> simp)
      (e.injective.ne (by decide)) (fun _ h ↦ (mem_singleton.mp h) ▸ e.injective.ne (by decide))
      (fun _ h ↦ (mem_singleton.mp h) ▸ e.injective.ne (by decide))
      fun _ hx _ hy ↦ by rw [mem_singleton] at hx hy; subst hx hy; simp
  refine ⟨(adjSpectralRadius_mono le_top).trans_eq htop_eq, fun heq ↦ ?_,
    fun ⟨iso⟩ ↦ by rw [iso.adjSpectralRadius_eq, adjSpectralRadius_graphK11 (by omega)]⟩
  rw [← htop_eq, (connected_top (V := V)).adjSpectralRadius_eq_iff_eq_of_le_right le_top] at heq
  subst heq; exact hiso_top

private lemma theorem11_card_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 4) (hG : ¬ HasDoublyChordedCycle G) :
    G.adjSpectralRadius ≤ dccSpectralBound (Fintype.card V) ∧
      (G.adjSpectralRadius = dccSpectralBound (Fintype.card V) ↔
        Nonempty (G ≃g graphK11 (Fintype.card V))) := by
  classical
  have hne_top : G ≠ ⊤ := fun heq ↦ hG (heq ▸ hasDoublyChordedCycle_top_of_four_le (by omega))
  obtain ⟨a, b, hab, hnadj⟩ : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! hall; exact hne_top (le_antisymm le_top fun x y hxy ↦ hall x y hxy)
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ x ≠ y ∧ s(x, y) ≠ s(a, b)
      symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hGH : G ≤ H := fun x y hxy ↦ ⟨hxy.ne, fun hs ↦ by
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hnadj hxy, hnadj hxy.symm]⟩
  obtain ⟨p, q, hpq, hSpq⟩ := card_eq_two.mp (show (univ \ ({a, b} : Finset V)).card = 2 by
    rw [card_sdiff, inter_univ, card_univ, card_pair hab, hcard])
  have hpS : p ∉ ({a, b} : Finset V) := (mem_sdiff.mp (hSpq ▸ mem_insert_self p {q})).2
  have hqS : q ∉ ({a, b} : Finset V) :=
    (mem_sdiff.mp (hSpq ▸ mem_insert_of_mem (mem_singleton_self q))).2
  have hnab : ∀ z ∉ ({a, b} : Finset V), ∀ w ∈ ({a, b} : Finset V), s(z, w) ≠ s(a, b) :=
    fun z hz w _ hs ↦ by rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hz
  obtain ⟨isoH⟩ := nonempty_iso_graphK11_of_parts (G := H) (a := p) (b := q) (S := {a, b})
    hpq hpS hqS (by rw [card_pair hab, hcard]) (fun x ↦ if hx : x ∈ ({a, b} : Finset V) then
      Or.inr (Or.inr hx) else (mem_insert.mp (hSpq ▸ mem_sdiff.mpr ⟨mem_univ x, hx⟩)).elim
      Or.inl (Or.inr ∘ Or.inl ∘ mem_singleton.mp))
    ⟨hpq, fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hpS hqS⟩
    (fun x hx ↦ ⟨fun h ↦ hpS (h ▸ hx), hnab p hpS x hx⟩)
    (fun x hx ↦ ⟨fun h ↦ hqS (h ▸ hx), hnab q hqS x hx⟩) fun x hx y hy hadj ↦ by
      rw [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hadj.1 rfl, hadj.2 rfl, hadj.2 Sym2.eq_swap, hadj.1 rfl]
  have hH_eq : H.adjSpectralRadius = dccSpectralBound (Fintype.card V) := by
    rw [isoH.adjSpectralRadius_eq, adjSpectralRadius_graphK11 (by omega)]
  refine ⟨(adjSpectralRadius_mono hGH).trans_eq hH_eq, fun heq ↦ ?_,
    fun ⟨iso⟩ ↦ by rw [iso.adjSpectralRadius_eq, adjSpectralRadius_graphK11 (by omega)]⟩
  have hHconn := isoH.connected_iff.mpr (connected_graphK11 _)
  rw [← hH_eq, hHconn.adjSpectralRadius_eq_iff_eq_of_le_right hGH] at heq; subst heq; exact ⟨isoH⟩

private lemma hasDCC_cycle6_02_04 {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hn : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup) (e₀₁ : G.Adj v₀ v₁) (e₁₂ : G.Adj v₁ v₂)
    (e₂₃ : G.Adj v₂ v₃) (e₃₄ : G.Adj v₃ v₄) (e₄₅ : G.Adj v₄ v₅) (e₅₀ : G.Adj v₅ v₀)
    (c₀₂ : G.Adj v₀ v₂) (c₀₄ : G.Adj v₀ v₄) : HasDoublyChordedCycle G :=
  let q := Walk.cons e₀₁ (Walk.cons e₁₂ (Walk.cons e₂₃ (Walk.cons e₃₄ (Walk.cons e₄₅ Walk.nil))))
  hasDoublyChordedCycle_of_cons_isPath ((Walk.isPath_def (p := q)).mpr hn) (by simp [q]) e₅₀
    (i₁ := 0) (j₁ := 2) (i₂ := 0) (j₂ := 4) (by decide) (by decide) (by simp [q]) (by simp [q])
    (by simpa [q] using c₀₂) (by decide) (by simp [q]) (by simp [q]) (by simpa [q] using c₀₄)

private lemma connected_of_max_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDoublyChordedCycle H → @adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius) :
    G.Connected := by
  classical
  by_contra hnot
  let r : V := Classical.arbitrary V; let c₀ := G.connectedComponentMk r
  let rep : G.ConnectedComponent → V := fun c ↦ (Quot.exists_rep c).choose
  have hrep : ∀ c, G.connectedComponentMk (rep c) = c := fun c ↦ (Quot.exists_rep c).choose_spec
  let bridges : SimpleGraph V :=
    { Adj := fun x y ↦ (x = r ∧ ∃ c ≠ c₀, y = rep c) ∨ (y = r ∧ ∃ c ≠ c₀, x = rep c)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.elim
        (fun ⟨hx, c, hc, hrc⟩ ↦ hc ((hrep c).symm.trans (congrArg _ (hx ▸ hrc).symm)))
        (fun ⟨hx, c, hc, hrc⟩ ↦ hc ((hrep c).symm.trans (congrArg _ (hx ▸ hrc).symm)))⟩ }
  let G' : SimpleGraph V := G ⊔ bridges
  have hG_lt : G < G' := lt_of_le_of_ne le_sup_left fun heq ↦ by
    obtain ⟨z, hz⟩ : ∃ z : V, ¬ G.Reachable r z := by
      by_contra! hall; exact hnot (G.connected_iff_exists_forall_reachable.mpr ⟨r, hall⟩)
    have hcz : G.connectedComponentMk z ≠ c₀ := fun h ↦ hz (ConnectedComponent.eq.mp h.symm)
    have hb : G'.Adj r (rep (G.connectedComponentMk z)) := Or.inr (Or.inl ⟨rfl, _, hcz, rfl⟩)
    rw [← heq] at hb
    exact hcz ((hrep _).symm.trans (ConnectedComponent.connectedComponentMk_eq_of_adj hb).symm)
  have hG'_conn : G'.Connected := G'.connected_iff_exists_forall_reachable.mpr ⟨r, fun x ↦ by
    by_cases hcx : G.connectedComponentMk x = c₀
    · exact (ConnectedComponent.eq.mp hcx.symm).mono le_sup_left
    · exact (Adj.reachable (G := G') (Or.inr (Or.inl ⟨rfl, _, hcx, rfl⟩))).trans
        ((ConnectedComponent.eq.mp (hrep _)).mono le_sup_left)⟩
  have hG'_notDCC : ¬ HasDoublyChordedCycle G' := fun hDCC ↦ by
    obtain ⟨u, p, hp⟩ := hasDoublyChordedCycle_iff.mp hDCC; rw [isDoublyChordedCycle_iff] at hp
    have hno_b : ∀ x ∈ p.support, ∀ y ∈ p.support, ¬ bridges.Adj x y := fun x hx y hy hbr ↦ by
      have hsplit : ∀ c ≠ c₀, (∀ z ∈ p.support, G.connectedComponentMk z ≠ c) ∨
          (∀ z ∈ p.support, G.connectedComponentMk z = c) := fun c hc ↦
        cycle_support_subset_of_at_most_one_bridge (A := {z : V | G.connectedComponentMk z ≠ c})
          (B := {z : V | G.connectedComponentMk z = c})
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2) (fun _ ↦ ne_or_eq _ c) r (rep c)
          (fun {a b} hadj ↦ by
            rcases hadj with ha | ⟨rfl, c', _, rfl⟩ | ⟨rfl, c', _, rfl⟩
            · have heq := ConnectedComponent.connectedComponentMk_eq_of_adj ha
              exact if hac : G.connectedComponentMk a = c
                then Or.inr (Or.inl ⟨hac, heq.symm.trans hac⟩)
                else Or.inl ⟨hac, fun h ↦ hac (heq.trans h)⟩
            · exact if hc' : c' = c then Or.inr (Or.inr (hc' ▸ rfl))
                else Or.inl ⟨hc.symm, fun h ↦ hc' ((hrep c').symm.trans h)⟩
            · exact if hc' : c' = c then Or.inr (Or.inr (hc' ▸ Sym2.eq_swap))
                else Or.inl ⟨fun h ↦ hc' ((hrep c').symm.trans h), hc.symm⟩) hp.1
      rcases hbr with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩
      · exact (hsplit c hc).elim (fun hA ↦ hA (rep c) hy (hrep c)) (fun hB ↦ hc.symm (hB r hx))
      · exact (hsplit c hc).elim (fun hA ↦ hA (rep c) hx (hrep c)) (fun hB ↦ hc.symm (hB r hy))
    let S : Set V := {z | z ∈ p.support}
    let iso : G'.induce S ≃g G.induce S := { toEquiv := Equiv.refl S, map_rel_iff' := fun {a b} ↦
      ⟨Or.inl, fun h ↦ (by exact h : G.Adj a.1 b.1 ∨ bridges.Adj a.1 b.1).elim id
        (fun hb ↦ absurd hb (hno_b a.1 a.2 b.1 b.2))⟩ }
    exact hG <| HasDoublyChordedCycle.of_embedding (.induce S) <|
      (Iso.hasDoublyChordedCycle_iff iso).mp <| hasDoublyChordedCycle_iff.mpr
        ⟨⟨u, p.start_mem_support⟩, p.induce S fun _ h ↦ h,
          (isDoublyChordedCycle_induce_iff fun _ h ↦ h).mpr (isDoublyChordedCycle_iff.mpr hp)⟩
  exact absurd (hmax G' inferInstance hG'_notDCC)
    (not_le_of_gt (hG'_conn.adjSpectralRadius_lt_of_lt_right hG_lt))

/-! ### 2. Neighborhood Structural Claims (Section 3, Claims 3.1–3.5) -/

private def partY1 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    Finset V := Y.filter (fun w ↦ 0 < degIn G (partX1 G X) w)
private def partY1One {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    Finset V := (partY1 G X Y).filter (fun w ↦ degIn G (partX1 G X) w = 1)
private def partY1Two {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    Finset V := (partY1 G X Y).filter (fun w ↦ degIn G (partX1 G X) w = 2)
private def partY2 {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset V := Y.filter (fun w ↦ 0 < degIn G (partX2 G X) w)
private def sharedX0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (v : V) : Finset V :=
  (partX0 G X).filter (fun z ↦ ¬ Disjoint (G.neighborFinset z ∩ Y) (G.neighborFinset v ∩ Y))
private def sharedY0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (v : V) : Finset V :=
  (Y \ (partY1 G X Y ∪ partY2 G X Y)).filter (fun z ↦ 0 < degIn G (sharedX0 G X Y v) z)
private def sharedX0Prime {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  (partX1 G X ∪ partX2Center G X).biUnion (sharedX0 G X Y)
private def sharedY0Prime {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  (partX1 G X ∪ partX2Center G X).biUnion (sharedY0 G X Y)
private def sharedX0Star {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Finset V := partX0 G X \ sharedX0Prime G X Y
private def sharedY0Rest {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  Y \ (partY1 G X Y ∪ partY2 G X Y ∪ sharedY0Prime G X Y)

private lemma mem_X_of_mem_partX12C {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {v : V} (hv : v ∈ partX1 G X ∪ partX2Center G X) :
    v ∈ X := (mem_union.mp hv).elim (fun h ↦ (mem_partX1_iff.mp h).1)
  (fun h ↦ (mem_partX2_iff.mp (mem_partX2Center_iff.mp h).1).1)

private lemma notMem_partX0_of_mem_partX12C {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} {v z : V} (hz : z ∈ partX0 G X)
    (hv : v ∈ partX1 G X ∪ partX2Center G X) : z ≠ v := fun h ↦ by
  subst h; exact (mem_union.mp hv).elim (disjoint_left.mp (disjoint_partX G X).1 hz) fun hv2 ↦
    disjoint_left.mp (disjoint_partX G X).2.2.2 (mem_union_left _ (mem_union_left _ hz))
      (mem_partX2Center_iff.mp hv2).1

private lemma partX3_empty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) {u : V} {X : Finset V}
    (hX : X = G.neighborFinset u) : partX3 G X = ∅ :=
  partX3_eq_empty_of_isTriangleFreeOn
    (hX ▸ isTriangleFreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u)

private lemma partX_union_eq_012 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) {u : V} {X : Finset V}
    (hX : X = G.neighborFinset u) : X = partX0 G X ∪ partX1 G X ∪ partX2 G X := by
  have hu := partX_union_eq G X; rw [partX3_empty hG hX, union_empty] at hu; exact hu.symm

private lemma partX2_eq_empty_of_partX2Center_eq_empty {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X)
    (h : partX2Center G X = ∅) : partX2 G X = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
  obtain ⟨_, c, ⟨hcC, _⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4
    (mem_sdiff.mpr ⟨hw, h ▸ notMem_empty w⟩); exact (h ▸ notMem_empty c) hcC

private lemma card_u_X_Y {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) : Fintype.card V = 1 + X.card + Y.card := by
  have huniv : insert u X ∪ Y = univ := hY ▸ union_sdiff_of_subset (subset_univ _)
  rw [← card_univ, ← huniv, hY, card_union_of_disjoint disjoint_sdiff,
    card_insert_of_notMem (hX ▸ G.notMem_neighborFinset_self u)]; omega

private lemma not_isCutVertex_of_max {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDoublyChordedCycle H → @adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {u : V} {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hx_max : ∀ v, x v ≤ x u)
    {v : V} (hvu : v ≠ u) : ¬ IsCutVertex G v := fun hcut ↦ by
  obtain ⟨G', dG', hDCC', _, hlt⟩ :=
    exists_rotateEdges_of_isCutVertex hcut hvu.symm hx_pos hx_eig (hx_max v)
  exact absurd (hmax G' dG' (fun h ↦ hG (hDCC' h))) (not_le_of_gt hlt)

private lemma claim32_partX1_neighbor {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) {u : V} {X Y : Finset V}
    (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) {v v' w : V}
    (hv : v ∈ partX1 G X) (hv' : v' ∈ X) (hvv' : G.Adj v v') (hw : w ∈ Y) (hvw : G.Adj v w) :
    ((G.neighborFinset w ∩ X) \ {v} ⊆ partX0 G X) ∨ G.neighborFinset w ∩ X = {v, v'} := by
  have hvX := (mem_partX1_iff.mp hv).1; have huv := (G.mem_neighborFinset u v).mp (hX ▸ hvX)
  have huv' := (G.mem_neighborFinset u v').mp (hX ▸ hv')
  have hv1' := mem_partX1_of_mem_partX1_adj hv hv' hvv'; have hwu := mem_Y_ne_u hY hw
  have hstep1 : (G.neighborFinset w ∩ X) \ {v, v'} ⊆ partX0 G X := fun v₁ hv₁ ↦ by
    simp only [mem_sdiff, mem_inter, mem_neighborFinset, mem_insert, mem_singleton, not_or] at hv₁
    rcases hv₁ with ⟨⟨hwv₁, hv₁X⟩, hv₁v, hv₁v'⟩; by_contra hv₁_not0
    obtain ⟨v₁', hv₁'X, hv₁v₁'⟩ := degIn_pos_iff.mp
      (Nat.pos_of_ne_zero fun h0 ↦ hv₁_not0 (mem_partX0_iff.mpr ⟨hv₁X, h0⟩))
    have huv₁ := (G.mem_neighborFinset u v₁).mp (hX ▸ hv₁X)
    have huv₁' := (G.mem_neighborFinset u v₁').mp (hX ▸ hv₁'X)
    have hv₁'_nev : v₁' ≠ v := fun h ↦
      hv₁v' (mem_singleton.mp (hv1'.2.1 ▸ mem_filter.mpr ⟨hv₁X, (h ▸ hv₁v₁').symm⟩))
    have hv₁'_nev' : v₁' ≠ v' := fun h ↦
      hv₁v (mem_singleton.mp (hv1'.2.2 ▸ mem_filter.mpr ⟨hv₁X, (h ▸ hv₁v₁').symm⟩))
    have hnd : [u, v', v, w, v₁, v₁'].Nodup := by
      simp [List.nodup_cons, huv'.ne, huv.ne, hwu.symm, huv₁.ne, huv₁'.ne, hvv'.ne.symm,
        mem_X_ne_mem_Y hY hv' hw, Ne.symm hv₁v', hv₁'_nev'.symm, hvw.ne, Ne.symm hv₁v,
        hv₁'_nev.symm, hwv₁.ne, (mem_X_ne_mem_Y hY hv₁'X hw).symm, hv₁v₁'.ne]
    exact hG (hasDCC_cycle6_02_04 hnd huv' hvv'.symm hvw hwv₁ hv₁v₁' huv₁'.symm huv huv₁)
  by_cases hwv' : G.Adj w v'
  · right; ext z; simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
    refine ⟨fun ⟨hwz, hzX⟩ ↦ ?_, fun h ↦ h.elim (· ▸ ⟨hvw.symm, hvX⟩) (· ▸ ⟨hwv', hv'⟩)⟩
    by_contra! hne
    have hz0 := hstep1 (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨(G.mem_neighborFinset w z).mpr hwz, hX ▸ hzX⟩, by simp [hne.1, hne.2]⟩)
    have huz := (G.mem_neighborFinset u z).mp (hX ▸ (mem_partX0_iff.mp hz0).1)
    have hzv : z ≠ v := fun h ↦ disjoint_left.mp (disjoint_partX G X).1 hz0 (h ▸ hv)
    have hzv' : z ≠ v' := fun h ↦ disjoint_left.mp (disjoint_partX G X).1 hz0 (h ▸ hv1'.1)
    have hnd : [u, v, v', w, z].Nodup := by
      simp [List.nodup_cons, huv.ne, huv'.ne, hwu.symm, huz.ne, hvv'.ne, hvw.ne, hzv.symm,
        hwv'.ne.symm, hzv'.symm, hwz.ne]
    let q := Walk.cons huv (Walk.cons hvv' (Walk.cons hwv'.symm (Walk.cons hwz Walk.nil)))
    exact hG (hasDoublyChordedCycle_of_cons_isPath ((Walk.isPath_def (p := q)).mpr hnd)
      (by simp [q]) huz.symm (i₁ := 0) (j₁ := 2) (i₂ := 1) (j₂ := 3) (by decide) (by decide)
      (by simp [q]) (by simp [q]) (by simpa [q] using huv') (by decide) (by simp [q])
      (by simp [q]) (by simpa [q] using hvw))
  · left; intro z hz; rw [mem_sdiff, mem_inter, mem_neighborFinset, mem_singleton] at hz
    exact hstep1 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hz.1.1, hz.1.2⟩,
      by simp [hz.2, show z ≠ v' from fun h ↦ hwv' (h ▸ hz.1.1)]⟩)

private lemma claim33_partX2_sdiff_degIn_Y {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v) {X Y : Finset V}
    (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) {v : V}
    (hv : v ∈ partX2 G X \ partX2Center G X) : degIn G Y v = 0 := by
  rw [degIn_eq_zero_iff]; intro w hw hvw
  have hP4 := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  obtain ⟨_, v₀, ⟨hv₀C, hvv₀⟩, _⟩ :=
    degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hv
  have hv₀X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv₀C).1).1
  have hvX := (mem_partX2_iff.mp (mem_sdiff.mp hv).1).1
  obtain ⟨v', hv'⟩ := card_pos.mp (show 0 < ((X.filter (G.Adj v₀)).erase v).card by
    have := (mem_partX2Center_iff.mp hv₀C).2
    rw [card_erase_of_mem (mem_filter.mpr ⟨hvX, hvv₀.symm⟩), ← degIn_apply]; omega)
  rw [mem_erase, mem_filter] at hv'; rcases hv' with ⟨hv'v, hv'X, hv₀v'⟩
  have hvu : v ≠ u := (G.mem_neighborFinset u v).mp (hX ▸ hvX) |>.ne.symm
  have hwu := mem_Y_ne_u hY hw; have hv'v₀ := hv₀v'.ne.symm
  obtain ⟨P, hP_path, hv_notP⟩ :=
    exists_path_avoiding_of_not_isCutVertex hconn (hcut v hvu) hvw.ne.symm hvu.symm
  let I := (range (P.length + 1)).filter (fun i ↦ P.getVert i = v₀ ∨ P.getVert i = v')
  have huv₀ := (G.mem_neighborFinset u v₀).mp (hX ▸ hv₀X)
  have huv' := (G.mem_neighborFinset u v').mp (hX ▸ hv'X)
  have huv := (G.mem_neighborFinset u v).mp (hX ▸ hvX); by_cases hI : I = ∅
  · have hP_pos := Nat.pos_of_ne_zero fun h0 ↦ hwu (Walk.eq_of_length_eq_zero (p := P) h0)
    have hnot : ∀ z, (z = v₀ ∨ z = v') → z ∉ P.support := fun z hz hm ↦ by
      obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hm
      exact eq_empty_iff_forall_notMem.mp hI i (mem_filter.mpr
        ⟨mem_range.mpr (by omega), hz.elim (Or.inl ∘ (hi ▸ ·)) (Or.inr ∘ (hi ▸ ·))⟩)
    let q : G.Walk v' u := Walk.cons hv₀v'.symm (Walk.cons hvv₀.symm (Walk.cons hvw P))
    have hq_path : q.IsPath := (Walk.isPath_def (p := q)).mpr <| by
      change (v' :: v₀ :: v :: P.support).Nodup
      simp [List.nodup_cons, hv'v₀, hv'v, hnot v' (Or.inr rfl), hvv₀.symm.ne,
        hnot v₀ (Or.inl rfl), hv_notP, (Walk.isPath_def (p := P)).mp hP_path]
    have hq_len : q.length = P.length + 3 := by simp [q]
    exact hG (hasDoublyChordedCycle_of_cons_isPath hq_path (by omega) huv' (i₁ := 1)
      (j₁ := q.length) (i₂ := 2) (j₂ := q.length) (by rw [ne_eq, Prod.ext_iff]; omega) (by omega)
      le_rfl (by omega) (by simp [q, hq_len, Walk.getVert_length, huv₀.symm]) (by omega)
      le_rfl (by omega) (by simp [q, hq_len, Walk.getVert_length, huv.symm]))
  · have hIne := nonempty_iff_ne_empty.mpr hI; let k := I.min' hIne; have hkI := I.min'_mem hIne
    have hk_le := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hkI).1)
    have hk_disj : P.getVert k = v₀ ∨ P.getVert k = v' := (mem_filter.mp hkI).2
    have hk_ne0 : k ≠ 0 := fun h0 ↦ by
      rw [h0, Walk.getVert_zero] at hk_disj; exact hk_disj.elim
        (fun h ↦ mem_X_ne_mem_Y hY hv₀X hw h.symm) (fun h ↦ mem_X_ne_mem_Y hY hv'X hw h.symm)
    have hk_neL : k ≠ P.length := fun hL ↦ by
      rw [hL, Walk.getVert_length] at hk_disj; exact hk_disj.elim huv₀.ne huv'.ne
    let z₁ := P.getVert k; let z₂ := if z₁ = v₀ then v' else v₀
    have hz₁ : z₁ = v₀ ∨ z₁ = v' := hk_disj
    have hz₁₂ : z₁ ≠ z₂ := by rcases hz₁ with h | h <;> simp [z₂, h, hv'v₀, hv'v₀.symm]
    have hadj₁₂ : G.Adj z₁ z₂ := by
      dsimp [z₂]; split_ifs with h; exacts [h ▸ hv₀v', (hz₁.resolve_left h) ▸ hv₀v'.symm]
    have huv_z₁ : G.Adj u z₁ := hz₁.elim (· ▸ huv₀) (· ▸ huv')
    have huv_z₂ : G.Adj u z₂ := by dsimp [z₂]; split_ifs <;> assumption
    let P₀ : G.Walk w z₁ := P.take k
    have hP₀_len : P₀.length = k := (P.take_length k).trans (Nat.min_eq_left hk_le)
    have hP₀_sub : ∀ x ∈ P₀.support, ∃ i ≤ k, P.getVert i = x := fun x hx ↦ by
      obtain ⟨i, hix, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx; rw [hP₀_len] at hile
      exact ⟨i, hile, ((P.take_getVert k i).trans (congrArg P.getVert
        (Nat.min_eq_right hile))).symm.trans hix⟩
    have hz₂_notP₀ : z₂ ∉ P₀.support := fun hm ↦ by
      obtain ⟨i, hi, hieq⟩ := hP₀_sub z₂ hm; rcases eq_or_lt_of_le hi with rfl | hilt
      · exact hz₁₂ hieq
      · have := I.min'_le i (mem_filter.mpr ⟨mem_range.mpr (by omega),
          by dsimp [z₂] at hieq; split_ifs at hieq <;> tauto⟩); omega
    let q1 : G.Walk w z₂ := P₀.concat hadj₁₂
    let q : G.Walk u z₂ := Walk.cons huv (Walk.cons hvw q1)
    have hq_path : q.IsPath := (Walk.isPath_def (p := q)).mpr <| by
      change (u :: v :: q1.support).Nodup
      have hnot_q1 : ∀ x, (x = u ∨ x = v) → x ∉ q1.support := fun x hx hmem ↦ by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
        rcases hx with rfl | rfl
        · exact hmem.elim (fun hm ↦ by
            obtain ⟨i, hi, hieq⟩ := hP₀_sub x hm
            have := hP_path.getVert_injOn (hi.trans hk_le) (le_rfl : P.length ≤ P.length)
              (hieq.trans (Walk.getVert_length P).symm); omega) huv_z₂.ne
        · exact hmem.elim (fun hm ↦ Exists.elim (hP₀_sub x hm) fun i ⟨_, hieq⟩ ↦
              hv_notP (hieq ▸ P.getVert_mem_support i))
            fun h ↦ by dsimp [z₂] at h; split_ifs at h; exacts [hv'v.symm h, hvv₀.ne h]
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hvu.symm, hnot_q1 u (Or.inl rfl)⟩, hnot_q1 v (Or.inr rfl), (Walk.isPath_def
        (p := q1)).mp ((Walk.isPath_concat hadj₁₂).mpr ⟨hP_path.take k, hz₂_notP₀⟩)⟩
    have hq_len : q.length = k + 3 := by simp [q, q1, Walk.length_concat, hP₀_len]
    have hq_k2 : q.getVert (k + 2) = z₁ := by
      change q1.getVert k = z₁; simp [q1, Walk.concat_eq_append, Walk.getVert_append, hP₀_len]
    have hq_k3 : q.getVert (k + 3) = z₂ := by
      change q1.getVert (k + 1) = z₂
      simp [q1, Walk.concat_eq_append, Walk.getVert_append, hP₀_len]
    let j₂ := if z₁ = v₀ then k + 2 else k + 3
    have hadj₂ : G.Adj (q.getVert 1) (q.getVert j₂) := by
      dsimp [j₂]; split_ifs with h
      exacts [by simpa [q, hq_k2, h] using hvv₀,
        by simpa [q, hq_k3, show z₂ = v₀ by simp [z₂, h]] using hvv₀]
    exact hG (hasDoublyChordedCycle_of_cons_isPath hq_path (by omega) huv_z₂.symm
      (i₁ := 0) (j₁ := k + 2) (i₂ := 1) (j₂ := j₂) (by simp) (by omega) (by omega) (by omega)
      (by simpa [q, hq_k2] using huv_z₁) (by dsimp [j₂]; split_ifs <;> omega)
      (by dsimp [j₂]; split_ifs <;> omega) (by omega) hadj₂)

private lemma claim34_partX2Center_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v) {X Y : Finset V}
    (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) {v w : V}
    (hv : v ∈ partX2Center G X) (hw : w ∈ Y) (hvw : G.Adj v w) :
    (G.neighborFinset w ∩ X) \ {v} ⊆ partX0 G X := by
  have hP4 := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  have hvX := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv).1).1
  intro v₀ hv₀; simp only [mem_sdiff, mem_inter, mem_neighborFinset, mem_singleton] at hv₀
  rcases hv₀ with ⟨⟨hwv₀, hv₀X⟩, hv₀v⟩; by_contra hv₀_not0
  have hv₀_not2s : v₀ ∉ partX2 G X \ partX2Center G X := fun hmem ↦
    (degIn_eq_zero_iff.mp (claim33_partX2_sdiff_degIn_Y hG hconn hcut hX hY hmem)) w hw hwv₀.symm
  have hnv_v₀ : ¬ G.Adj v v₀ := fun hadj ↦ not_adj_of_mem_partX2Center hP4 hv (not_not.mp
    fun hnotC ↦ hv₀_not2s (mem_sdiff.mpr ⟨mem_partX2_of_mem_partX2_adj hP4
      (mem_partX2Center_iff.mp hv).1 hv₀X hadj, hnotC⟩)) hadj
  obtain ⟨v₀', hv₀'X, hv₀v₀'⟩ := degIn_pos_iff.mp
    (Nat.pos_of_ne_zero fun h0 ↦ hv₀_not0 (mem_partX0_iff.mpr ⟨hv₀X, h0⟩))
  have hv₀'_nev : v₀' ≠ v := fun h ↦ hnv_v₀ (h ▸ hv₀v₀'.symm)
  obtain ⟨v', hv'⟩ := card_pos.mp (show 0 < ((X.filter (G.Adj v)).erase v₀').card by
    have := (mem_partX2Center_iff.mp hv).2
    have := pred_card_le_card_erase (a := v₀') (s := X.filter (G.Adj v))
    rw [← degIn_apply] at this; omega)
  rw [mem_erase, mem_filter] at hv'; rcases hv' with ⟨hv'v₀', hv'X, hvv'⟩
  have hwu := mem_Y_ne_u hY hw; have huv := (G.mem_neighborFinset u v).mp (hX ▸ hvX)
  have huv' := (G.mem_neighborFinset u v').mp (hX ▸ hv'X)
  have huv₀ := (G.mem_neighborFinset u v₀).mp (hX ▸ hv₀X)
  have huv₀' := (G.mem_neighborFinset u v₀').mp (hX ▸ hv₀'X)
  have hnd : [u, v', v, w, v₀, v₀'].Nodup := by
    simp [List.nodup_cons, huv'.ne, huv.ne, hwu.symm, huv₀.ne, huv₀'.ne, hvv'.ne.symm,
      mem_X_ne_mem_Y hY hv'X hw, (show v' ≠ v₀ from fun h ↦ hnv_v₀ (h ▸ hvv')), hv'v₀',
      hvw.ne, Ne.symm hv₀v, hv₀'_nev.symm, hwv₀.ne, (mem_X_ne_mem_Y hY hv₀'X hw).symm, hv₀v₀'.ne]
  exact hG (hasDCC_cycle6_02_04 hnd huv' hvv'.symm hvw hwv₀ hv₀v₀' huv₀'.symm huv huv₀)

private lemma claim35_sharedX0 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) {u : V} {X Y : Finset V}
    (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) {v v₀ w : V}
    (hv : v ∈ partX1 G X ∪ partX2Center G X) (hv₀ : v₀ ∈ sharedX0 G X Y v)
    (hw : w ∈ G.neighborFinset v ∩ G.neighborFinset v₀ ∩ Y) :
    (2 ≤ (G.neighborFinset v₀ ∩ Y).card →
      ∀ z ∈ (G.neighborFinset v₀ ∩ Y) \ {w}, G.neighborFinset z ∩ X ⊆ {v, v₀}) ∧
    (2 ≤ (G.neighborFinset v ∩ Y).card →
      (G.neighborFinset v ∩ G.neighborFinset v₀ ∩ Y).card = 1 ∨
        ∀ z ∈ G.neighborFinset v₀ ∩ Y, G.neighborFinset z ∩ X ⊆ {v, v₀}) := by
  have hv₀0 := (mem_filter.mp hv₀).1; have hv₀X := (mem_partX0_iff.mp hv₀0).1
  have hvX := mem_X_of_mem_partX12C hv; have hvv₀ := (notMem_partX0_of_mem_partX12C hv₀0 hv).symm
  have huv := (G.mem_neighborFinset u v).mp (hX ▸ hvX)
  have huv₀ := (G.mem_neighborFinset u v₀).mp (hX ▸ hv₀X)
  have hpart1 : ∀ w' ∈ G.neighborFinset v ∩ G.neighborFinset v₀ ∩ Y,
      2 ≤ (G.neighborFinset v₀ ∩ Y).card →
      ∀ z ∈ (G.neighborFinset v₀ ∩ Y) \ {w'}, G.neighborFinset z ∩ X ⊆ {v, v₀} := by
    intro w' hw' _ z hz v₁ hv₁
    simp only [mem_sdiff, mem_inter, mem_neighborFinset, mem_singleton] at hw' hz hv₁
    rcases hw' with ⟨⟨hvw', hv₀w'⟩, hw'Y⟩; rcases hz with ⟨⟨hv₀z, hzY⟩, hzw'⟩
    rcases hv₁ with ⟨hzv₁, hv₁X⟩; by_contra hv₁_not
    simp only [mem_insert, mem_singleton, not_or] at hv₁_not
    rcases hv₁_not with ⟨hv₁v, hv₁v₀⟩; have huv₁ := (G.mem_neighborFinset u v₁).mp (hX ▸ hv₁X)
    have hP4 := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
    have hw'u := mem_Y_ne_u hY hw'Y; have hzu := mem_Y_ne_u hY hzY
    by_cases hcase1 : v ∈ partX1 G X ∧ G.Adj v v₁
    · have hnd : [u, v₁, z, v₀, w', v].Nodup := by
        simp [List.nodup_cons, huv₁.ne, hzu.symm, huv₀.ne, hw'u.symm, huv.ne,
          mem_X_ne_mem_Y hY hv₁X hzY, hv₁v₀, mem_X_ne_mem_Y hY hv₁X hw'Y, hv₁v,
          (mem_X_ne_mem_Y hY hv₀X hzY).symm, hzw', (mem_X_ne_mem_Y hY hvX hzY).symm,
          hv₀w'.ne, hvv₀.symm, hvw'.ne.symm]
      let q := Walk.cons huv₁ (Walk.cons hzv₁.symm
        (Walk.cons hv₀z.symm (Walk.cons hv₀w' (Walk.cons hvw'.symm Walk.nil))))
      exact hG (hasDoublyChordedCycle_of_cons_isPath ((Walk.isPath_def (p := q)).mpr hnd)
        (by simp [q]) huv.symm (i₁ := 0) (j₁ := 3) (i₂ := 1) (j₂ := 5) (by decide) (by decide)
        (by simp [q]) (by simp [q]) (by simpa [q] using huv₀) (by decide) (by simp [q])
        (by simp [q]) (by simpa [q] using hcase1.2.symm))
    · obtain ⟨v', hv'X, hvv', hv'v₁, hv'v₀⟩ : ∃ v' ∈ X, G.Adj v v' ∧ v' ≠ v₁ ∧ v' ≠ v₀ := by
        rcases mem_union.mp hv with hv1 | hv2
        · obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
          exact ⟨v', hv'X, hvv', fun h ↦ hcase1 ⟨hv1, h ▸ hvv'⟩, fun h ↦
            disjoint_left.mp (disjoint_partX G X).1 hv₀0
              (h ▸ (mem_partX1_of_mem_partX1_adj hv1 hv'X hvv').1)⟩
        · have hv2_deg := (mem_partX2Center_iff.mp hv2).2
          obtain ⟨v', hv'⟩ := card_pos.mp (show 0 < ((X.filter (G.Adj v)).erase v₁).card by
            have := pred_card_le_card_erase (a := v₁) (s := X.filter (G.Adj v))
            rw [← degIn_apply] at this; omega)
          rw [mem_erase, mem_filter] at hv'
          exact ⟨v', hv'.2.1, hv'.2.2, hv'.1, fun h ↦ disjoint_left.mp
            (disjoint_partX G X).2.2.2 (mem_union_left _ (mem_union_left _ hv₀0))
            (h ▸ (mem_sdiff.mp (mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hv2
              hv'.2.1 hv'.2.2)).1)⟩
      have huv' := (G.mem_neighborFinset u v').mp (hX ▸ hv'X)
      have hnd : [u, v', v, w', v₀, z, v₁].Nodup := by
        simp [List.nodup_cons, huv'.ne, huv.ne, hw'u.symm, huv₀.ne, hzu.symm, huv₁.ne,
          hvv'.ne.symm, mem_X_ne_mem_Y hY hv'X hw'Y, hv'v₀, mem_X_ne_mem_Y hY hv'X hzY, hv'v₁,
          hvw'.ne, hvv₀, mem_X_ne_mem_Y hY hvX hzY, Ne.symm hv₁v, hv₀w'.ne.symm, Ne.symm hzw',
          (mem_X_ne_mem_Y hY hv₁X hw'Y).symm, hv₀z.ne, Ne.symm hv₁v₀, hzv₁.ne]
      let q := Walk.cons huv' (Walk.cons hvv'.symm (Walk.cons hvw'
        (Walk.cons hv₀w'.symm (Walk.cons hv₀z (Walk.cons hzv₁ Walk.nil)))))
      exact hG (hasDoublyChordedCycle_of_cons_isPath ((Walk.isPath_def (p := q)).mpr hnd)
        (by simp [q]) huv₁.symm (i₁ := 0) (j₁ := 2) (i₂ := 0) (j₂ := 4) (by decide) (by decide)
        (by simp [q]) (by simp [q]) (by simpa [q] using huv) (by decide) (by simp [q])
        (by simp [q]) (by simpa [q] using huv₀))
  refine ⟨fun h2 ↦ hpart1 w hw h2, fun _ ↦ ?_⟩
  by_cases h1 : (G.neighborFinset v ∩ G.neighborFinset v₀ ∩ Y).card = 1; · exact Or.inl h1
  right; have hpos := card_pos.mpr ⟨w, hw⟩
  have h2 : 2 ≤ (G.neighborFinset v ∩ G.neighborFinset v₀ ∩ Y).card := by omega
  have h2₀ : 2 ≤ (G.neighborFinset v₀ ∩ Y).card := h2.trans (card_le_card fun z hz ↦
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).2, (mem_inter.mp hz).2⟩)
  obtain ⟨w', hw'⟩ := card_pos.mp (show 0 < ((G.neighborFinset v ∩ G.neighborFinset v₀ ∩ Y).erase
    w).card by rw [card_erase_of_mem hw]; omega)
  rw [mem_erase] at hw'; exact fun z hz ↦ if hzw : z = w then
    hpart1 w' hw'.2 h2₀ z (mem_sdiff.mpr ⟨hz, by simp [hzw, hw'.1.symm]⟩)
  else hpart1 w hw h2₀ z (mem_sdiff.mpr ⟨hz, by simp [hzw]⟩)

/-! ### 3. Inequalities `\eqref{3eq}`–`\eqref{3ee}`, `X₀* = ∅`, and `n ≥ 5` Classification -/

private lemma eq3_ineq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hG : ¬ HasDoublyChordedCycle G)
    (hspec : dccSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {u : V} {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) :
    2 * (Fintype.card V : ℝ) - 4 ≤ (X.card : ℝ) + (partX2 G X).card -
      2 * (partX2Center G X).card + (crossEdgeCount G X Y : ℝ) -
      ∑ v ∈ partX0 G X, x v / x u := by
  have hP4 : IsP4FreeOn G X := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  have hX3 := partX3_empty hG hX; have hX_sp := partX_union_eq_012 hG hX
  have hsq := adjSpectralRadius_sq_sub_mul_eq_sum_degIn hx_eig u; dsimp only at hsq
  rw [← hX, ← hY] at hsq; have hXu : 0 < x u := hx_pos u
  have hρ_lb : 2 * (Fintype.card V : ℝ) - 4 ≤ G.adjSpectralRadius ^ 2 - G.adjSpectralRadius := by
    rw [dccSpectralBound_def] at hspec; have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    set s := Real.sqrt (2 * (Fintype.card V : ℝ) - 15 / 4)
    have : s ^ 2 = 2 * (Fintype.card V : ℝ) - 15 / 4 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (2 * (Fintype.card V : ℝ) - 15 / 4)]
  obtain ⟨d01, _, _, d2⟩ := disjoint_partX G X
  have hsum_X : (∑ v ∈ X, ((degIn G X v : ℝ) - 1) * x v) ≤
      ((partX2 G X).card - 2 * (partX2Center G X).card : ℝ) * x u - ∑ v ∈ partX0 G X, x v := by
    rw [sum_congr hX_sp fun _ _ ↦ rfl, sum_union (by simpa [hX3] using d2), sum_union d01]
    have s0 : (∑ v ∈ partX0 G X, ((degIn G X v : ℝ) - 1) * x v) = - ∑ v ∈ partX0 G X, x v := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun v hv ↦ ?_
      rw [(mem_partX0_iff.mp hv).2]; norm_num
    have s1 : (∑ v ∈ partX1 G X, ((degIn G X v : ℝ) - 1) * x v) = 0 :=
      sum_eq_zero fun v hv ↦ by rw [(mem_partX1_iff.mp hv).2.1]; norm_num
    have s2 : (∑ v ∈ partX2 G X, ((degIn G X v : ℝ) - 1) * x v) ≤
        ((partX2 G X).card - 2 * (partX2Center G X).card : ℝ) * x u := by
      rw [sum_congr (union_sdiff_of_subset (fun _ hx ↦ (mem_partX2Center_iff.mp hx).1)).symm
        fun _ _ ↦ rfl, sum_union disjoint_sdiff]
      have sl : (∑ v ∈ partX2 G X \ partX2Center G X, ((degIn G X v : ℝ) - 1) * x v) = 0 :=
        sum_eq_zero fun v hv ↦ by
          rw [(degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hv).1]; norm_num
      have sc : (∑ v ∈ partX2Center G X, ((degIn G X v : ℝ) - 1) * x v) ≤
          (∑ v ∈ partX2Center G X, ((degIn G X v : ℝ) - 1)) * x u := by
        rw [sum_mul]; exact sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hx_max v)
          (sub_nonneg.mpr (by exact_mod_cast (by
            have := (mem_partX2Center_iff.mp hv).2; omega : 1 ≤ degIn G X v)))
      have hcast : (∑ v ∈ partX2Center G X, ((degIn G X v : ℝ) - 1)) =
          (partX2 G X).card - 2 * (partX2Center G X).card := by
        have hnat : (∑ v ∈ partX2Center G X, ((degIn G X v : ℝ) - 1)) =
            ((∑ v ∈ partX2Center G X, (degIn G X v - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]; refine sum_congr rfl fun v hv ↦ ?_
          have := (mem_partX2Center_iff.mp hv).2; rw [Nat.cast_sub (by omega), Nat.cast_one]
        have := three_mul_card_partX2Center_le_card_partX2 hP4
        rw [hnat, sum_degIn_sub_one_partX2Center hP4, Nat.cast_sub (by omega)]; norm_num
      rw [hcast] at sc; linarith only [sl, sc]
    linarith only [s0, s1, s2]
  have hsum_Y : (∑ v ∈ Y, (degIn G X v : ℝ) * x v) ≤ (crossEdgeCount G X Y : ℝ) * x u := by
    rw [show (crossEdgeCount G X Y : ℝ) = ∑ v ∈ Y, (degIn G X v : ℝ) by
      exact_mod_cast crossEdgeCount_eq_sum_degIn_right G X Y, sum_mul]
    exact sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hx_max v) (Nat.cast_nonneg _)
  rw [show (G.degree u : ℝ) = (X.card : ℝ) by
    exact_mod_cast hX ▸ (G.card_neighborFinset_eq_degree u).symm] at hsq
  have hdiv : (∑ v ∈ partX0 G X, x v / x u) * x u = ∑ v ∈ partX0 G X, x v :=
    (sum_mul _ _ _).trans (sum_congr rfl fun _ _ ↦ div_mul_cancel₀ _ hXu.ne')
  refine le_of_mul_le_mul_right (by
    have h1 := mul_le_mul_of_nonneg_right hρ_lb hXu.le
    simp only [add_mul, sub_mul, hdiv] at h1 ⊢; linarith only [h1, hsq, hsum_X, hsum_Y]) hXu

private lemma eq3x1_and_disjoint {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) {u : V} {X Y : Finset V}
    (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) :
    partY1 G X Y = partY1One G X Y ∪ partY1Two G X Y ∧
      Disjoint (partY1One G X Y) (partY1Two G X Y) ∧
      crossEdgeCount G (partX1 G X) Y = (partY1One G X Y).card + 2 * (partY1Two G X Y).card ∧
      crossEdgeCount G (partX0 G X) (partY1Two G X Y) = 0 := by
  have hmem : ∀ w ∈ partY1 G X Y, degIn G (partX1 G X) w = 1 ∨
      (degIn G (partX1 G X) w = 2 ∧ ∀ z ∈ partX0 G X, ¬ G.Adj w z) := fun w hw ↦ by
    dsimp only [partY1] at hw; obtain ⟨hwY, hpos⟩ := mem_filter.mp hw
    obtain ⟨v, hv1, hvw⟩ := degIn_pos_iff.mp hpos
    obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
    have hv1' : v' ∈ partX1 G X := (mem_partX1_of_mem_partX1_adj hv1 hv'X hvv').1
    rcases claim32_partX1_neighbor hG hX hY hv1 hv'X hvv' hwY hvw.symm with hsub | heq
    · left; rw [degIn_apply, show (partX1 G X).filter (G.Adj w) = {v} by
        ext z; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hz1, hwz⟩ ↦ not_not.mp fun hzv ↦ disjoint_left.mp (disjoint_partX G X).1
          (hsub (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz,
            (mem_partX1_iff.mp hz1).1⟩, by simp [hzv]⟩)) hz1, fun h ↦ h ▸ ⟨hv1, hvw⟩⟩,
        card_singleton]
    · right; have hf : (partX1 G X).filter (G.Adj w) = {v, v'} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hz1, hwz⟩ ↦ (mem_insert.mp (heq ▸ mem_inter.mpr
          ⟨(G.mem_neighborFinset w z).mpr hwz, (mem_partX1_iff.mp hz1).1⟩)).imp id
          mem_singleton.mp, fun h ↦ h.elim (· ▸ ⟨hv1, hvw⟩) fun h ↦ h ▸ ⟨hv1',
            (G.mem_neighborFinset w _).mp (mem_inter.mp (heq ▸ mem_insert_of_mem
              (mem_singleton_self _))).1⟩⟩
      refine ⟨by rw [degIn_apply, hf, card_pair hvv'.ne], fun z hz0 hwz ↦ ?_⟩
      rcases mem_insert.mp (heq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz,
        (mem_partX0_iff.mp hz0).1⟩) with rfl | h
      exacts [Finset.disjoint_left.mp (disjoint_partX G X).1 hz0 hv1,
        Finset.disjoint_left.mp (disjoint_partX G X).1 hz0 ((mem_singleton.mp h).symm ▸ hv1')]
  have hunion : partY1 G X Y = partY1One G X Y ∪ partY1Two G X Y := by
    ext w; simp only [partY1One, partY1Two, mem_union, mem_filter]
    exact ⟨fun hw ↦ (hmem w hw).elim (fun h1 ↦ Or.inl ⟨hw, h1⟩) (fun h2 ↦ Or.inr ⟨hw, h2.1⟩),
      (·.elim (·.1) (·.1))⟩
  have hdisj : Disjoint (partY1One G X Y) (partY1Two G X Y) := disjoint_left.mpr fun _ h1 h2 ↦ by
    dsimp only [partY1One] at h1; dsimp only [partY1Two] at h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hcross1 : crossEdgeCount G (partX1 G X) Y =
      (partY1One G X Y).card + 2 * (partY1Two G X Y).card := by
    have hY_eq : Y = partY1 G X Y ∪ (Y \ partY1 G X Y) :=
      (union_sdiff_of_subset (filter_subset (fun w ↦ 0 < degIn G (partX1 G X) w) Y)).symm
    have hrest : ∑ w ∈ Y \ partY1 G X Y, degIn G (partX1 G X) w = 0 := sum_eq_zero fun w hw ↦
      by_contra fun hne ↦ (mem_sdiff.mp hw).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, Nat.pos_of_ne_zero hne⟩)
    have s1 : ∑ w ∈ partY1One G X Y, degIn G (partX1 G X) w = (partY1One G X Y).card :=
      (sum_congr rfl fun _ hw ↦ by dsimp only [partY1One] at hw; exact (mem_filter.mp hw).2).trans
        (by simp)
    have s2 : ∑ w ∈ partY1Two G X Y, degIn G (partX1 G X) w = 2 * (partY1Two G X Y).card :=
      (sum_congr rfl fun _ hw ↦ by dsimp only [partY1Two] at hw; exact (mem_filter.mp hw).2).trans
        (by simp [mul_comm])
    rw [crossEdgeCount_eq_sum_degIn_right, sum_congr hY_eq fun _ _ ↦ rfl, sum_union
      disjoint_sdiff, hrest, add_zero, sum_congr hunion fun _ _ ↦ rfl, sum_union hdisj, s1, s2]
  have hcross0 : crossEdgeCount G (partX0 G X) (partY1Two G X Y) = 0 := by
    rw [crossEdgeCount_eq_sum_degIn_right, sum_eq_zero]; intro w hw; rw [degIn_eq_zero_iff]
    intro z hz hwz; dsimp only [partY1Two] at hw; exact (hmem w (mem_filter.mp hw).1).elim
      (fun _ ↦ by have := (mem_filter.mp hw).2; omega) fun h ↦ h.2 z hz hwz
  exact ⟨hunion, hdisj, hcross1, hcross0⟩

private lemma eq3x2_partY2_deg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v) {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) {w : V} (hw : w ∈ partY2 G X Y) :
    degIn G (partX2 G X) w = 1 ∧ degIn G (partX2Center G X) w = 1 ∧ w ∉ partY1 G X Y := by
  dsimp only [partY2] at hw; obtain ⟨hwY, hpos⟩ := mem_filter.mp hw
  obtain ⟨v, hv2, hvw⟩ := degIn_pos_iff.mp hpos
  have hvC : v ∈ partX2Center G X := not_not.mp fun hn ↦ degIn_eq_zero_iff.mp
    (claim33_partX2_sdiff_degIn_Y hG hconn hcut hX hY (mem_sdiff.mpr ⟨hv2, hn⟩)) w hwY hvw.symm
  have hsub := claim34_partX2Center_neighbor hG hconn hcut hX hY hvC hwY hvw.symm
  have hf2 : (partX2 G X).filter (G.Adj w) = {v} := by
    ext z; simp only [mem_filter, mem_singleton]
    refine ⟨fun ⟨hz2, hwz⟩ ↦ not_not.mp fun hzv ↦ disjoint_left.mp (disjoint_partX G X).2.2.2
      (mem_union_left _ (mem_union_left _ (hsub (mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨(G.mem_neighborFinset w z).mpr hwz, (mem_partX2_iff.mp hz2).1⟩, by simpa using hzv⟩))))
      hz2, fun h ↦ h ▸ ⟨hv2, hvw⟩⟩
  have hfC : (partX2Center G X).filter (G.Adj w) = {v} := by
    ext z; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hzC, hwz⟩ ↦ mem_singleton.mp (hf2 ▸ mem_filter.mpr
      ⟨(mem_partX2Center_iff.mp hzC).1, hwz⟩), fun h ↦ h ▸ ⟨hvC, hvw⟩⟩
  have hnot1 : w ∉ partY1 G X Y := fun hw1 ↦ by
    obtain ⟨v₁, hv₁1, hwv₁⟩ := degIn_pos_iff.mp (mem_filter.mp hw1).2
    have hv₁v : v₁ ≠ v := fun h ↦ disjoint_left.mp (disjoint_partX G X).2.2.2
      (mem_union_left _ (mem_union_right _ hv₁1)) (h ▸ hv2)
    exact disjoint_left.mp (disjoint_partX G X).1 (hsub (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨(G.mem_neighborFinset w v₁).mpr hwv₁, (mem_partX1_iff.mp hv₁1).1⟩, by simp [hv₁v]⟩)) hv₁1
  exact ⟨by rw [degIn_apply, hf2, card_singleton],
    by rw [degIn_apply, hfC, card_singleton], hnot1⟩

private lemma eq3x2_and_disjoint {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G) (hconn : G.Connected) {u : V}
    (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v) {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) :
    crossEdgeCount G (partX2 G X) Y = (partY2 G X Y).card ∧
      crossEdgeCount G (partX2Center G X) Y = (partY2 G X Y).card ∧
      (∀ w ∈ partY2 G X Y, degIn G (partX2Center G X) w = 1) ∧
      Disjoint (partY1 G X Y) (partY2 G X Y) := by
  have hdeg2 := fun w hw ↦ eq3x2_partY2_deg hG hconn hcut hX hY (w := w) hw
  have hY_eq : Y = partY2 G X Y ∪ (Y \ partY2 G X Y) :=
    (union_sdiff_of_subset (filter_subset (fun w ↦ 0 < degIn G (partX2 G X) w) Y)).symm
  have hcount : ∀ {S : Finset V}, S ⊆ partX2 G X → (∀ w ∈ partY2 G X Y, degIn G S w = 1) →
      crossEdgeCount G S Y = (partY2 G X Y).card := fun {S} hS_sub hdegS ↦ by
    have sr : ∑ w ∈ Y \ partY2 G X Y, degIn G S w = 0 := sum_eq_zero fun w hw ↦
      degIn_eq_zero_iff.mpr fun v hv hwv ↦ (mem_sdiff.mp hw).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, degIn_pos_iff.mpr ⟨v, hS_sub hv, hwv⟩⟩)
    rw [crossEdgeCount_eq_sum_degIn_right, sum_congr hY_eq fun _ _ ↦ rfl,
      sum_union disjoint_sdiff, sr, add_zero, sum_congr rfl hdegS]; simp
  exact ⟨hcount Subset.rfl fun w hw ↦ (hdeg2 w hw).1,
    hcount (fun _ hx ↦ (mem_partX2Center_iff.mp hx).1) fun w hw ↦ (hdeg2 w hw).2.1,
    fun w hw ↦ (hdeg2 w hw).2.1, disjoint_right.mpr fun w hw ↦ (hdeg2 w hw).2.2⟩

private lemma sharedX0_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v)
    {X Y : Finset V} (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) :
    Set.PairwiseDisjoint ((partX1 G X ∪ partX2Center G X : Finset V) : Set V)
      (sharedX0 G X Y) := by
  intro v₁ hv₁ v₂ hv₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz₁ hz₂
  have hz₁' := mem_filter.mp hz₁; have hz₂' := mem_filter.mp hz₂
  obtain ⟨w₁, hw₁⟩ := not_disjoint_iff.mp hz₁'.2; obtain ⟨w₂, hw₂⟩ := not_disjoint_iff.mp hz₂'.2
  simp only [mem_inter, mem_neighborFinset] at hw₁ hw₂; have hv₂X := mem_X_of_mem_partX12C hv₂
  have hw₁_ne : w₁ ≠ w₂ := fun heq ↦ by
    subst heq; rcases mem_union.mp hv₁ with hv1 | hv2
    · obtain ⟨v₁', ⟨hv₁'X, hv₁v₁'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
      rcases claim32_partX1_neighbor hG hX hY hv1 hv₁'X hv₁v₁' hw₁.1.2 hw₁.2.1 with hsub | heq
      · exact notMem_partX0_of_mem_partX12C (hsub (mem_sdiff.mpr ⟨mem_inter.mpr
          ⟨(G.mem_neighborFinset w₁ v₂).mpr hw₂.2.1.symm, hv₂X⟩, by simp [hne.symm]⟩)) hv₂ rfl
      · rcases mem_insert.mp (heq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset w₁ z).mpr hw₁.1.1.symm,
          (mem_partX0_iff.mp hz₁'.1).1⟩) with rfl | h
        exacts [Finset.disjoint_left.mp (disjoint_partX G X).1 hz₁'.1 hv1,
          Finset.disjoint_left.mp (disjoint_partX G X).1 hz₁'.1
            ((mem_singleton.mp h).symm ▸ (mem_partX1_of_mem_partX1_adj hv1 hv₁'X hv₁v₁').1)]
    · exact notMem_partX0_of_mem_partX12C (claim34_partX2Center_neighbor hG hconn hcut hX hY hv2
        hw₁.1.2 hw₁.2.1 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset w₁ v₂).mpr
        hw₂.2.1.symm, hv₂X⟩, by simp [hne.symm]⟩)) hv₂ rfl
  have h2z : 2 ≤ (G.neighborFinset z ∩ Y).card := one_lt_card.mpr
    ⟨w₁, mem_inter.mpr ⟨(G.mem_neighborFinset z w₁).mpr hw₁.1.1, hw₁.1.2⟩,
      w₂, mem_inter.mpr ⟨(G.mem_neighborFinset z w₂).mpr hw₂.1.1, hw₂.1.2⟩, hw₁_ne⟩
  have hsub := (claim35_sharedX0 hG hX hY hv₁ hz₁ (mem_inter.mpr ⟨mem_inter.mpr
    ⟨(G.mem_neighborFinset v₁ w₁).mpr hw₁.2.1, (G.mem_neighborFinset z w₁).mpr hw₁.1.1⟩,
    hw₁.1.2⟩)).1 h2z w₂ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset z w₂).mpr hw₂.1.1,
    hw₂.1.2⟩, by simp [hw₁_ne.symm]⟩)
  exact (mem_insert.mp (hsub (mem_inter.mpr ⟨(G.mem_neighborFinset w₂ v₂).mpr hw₂.2.1.symm,
    hv₂X⟩))).elim (fun h21 ↦ hne h21.symm)
    fun hzv₂ ↦ notMem_partX0_of_mem_partX12C hz₁'.1 hv₂ (mem_singleton.mp hzv₂).symm

private lemma adj_of_mem_sharedX0_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hX_disj : Set.PairwiseDisjoint ((partX1 G X ∪ partX2Center G X : Finset V) : Set V)
      (sharedX0 G X Y))
    (hY2_degC : ∀ w ∈ partY2 G X Y, degIn G (partX2Center G X) w = 1) {v w : V}
    (hv : v ∈ partX1 G X ∪ partX2Center G X) (hw : w ∈ partY1 G X Y ∪ partY2 G X Y)
    (hex : ∃ z ∈ sharedX0 G X Y v, G.Adj z w) : G.Adj v w := by
  obtain ⟨z, hz, hzw⟩ := hex; have hz0 : z ∈ partX0 G X := (mem_filter.mp hz).1
  have hwY : w ∈ Y := (union_subset (filter_subset _ _) (filter_subset _ _)) hw
  have hv_other : ∀ v' ∈ partX1 G X ∪ partX2Center G X, G.Adj v' w → v' = v := fun v' hv' hwv' ↦
    not_not.mp fun hne ↦ disjoint_left.mp (hX_disj hv' hv hne) (mem_filter.mpr
      ⟨hz0, not_disjoint_iff.mpr ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hwY⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset v' w).mpr hwv', hwY⟩⟩⟩) hz
  rcases mem_union.mp hw with hw1 | hw2
  · obtain ⟨v₁, hv₁, hvw₁⟩ := degIn_pos_iff.mp (mem_filter.mp hw1).2
    exact hv_other v₁ (mem_union_left _ hv₁) hvw₁.symm ▸ hvw₁.symm
  · obtain ⟨v₂, hv₂, hvw₂⟩ := degIn_pos_iff.mp (by rw [hY2_degC w hw2]; decide)
    exact hv_other v₂ (mem_union_right _ hv₂) hvw₂.symm ▸ hvw₂.symm

private lemma crossEdgeCount_sharedX0_Mv_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    {u : V} {X Y : Finset V} (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X)
    {v : V} (hv : v ∈ partX1 G X ∪ partX2Center G X) (M_v : Finset V)
    (hM_sub : M_v ⊆ G.neighborFinset v ∩ (partY1One G X Y ∪ partY2 G X Y)) :
    crossEdgeCount G (sharedX0 G X Y v) M_v ≤ (sharedX0 G X Y v).card + M_v.card := by
  rcases le_or_gt M_v.card 1 with hle1 | hgt1
  · have hle : ∑ x ∈ sharedX0 G X Y v, degIn G M_v x ≤ ∑ _x ∈ sharedX0 G X Y v, 1 :=
      sum_le_sum fun _ _ ↦ by
        rw [degIn_apply]; exact (card_le_card (filter_subset _ _)).trans hle1
    rw [crossEdgeCount_eq_sum_degIn_left]; exact hle.trans (by simp)
  · let Xv1 := (sharedX0 G X Y v).filter (fun z ↦ (M_v ∩ G.neighborFinset z).card = 1)
    let Xv2 := sharedX0 G X Y v \ Xv1; have hXv1_sub : Xv1 ⊆ sharedX0 G X Y v := filter_subset _ _
    have hsplit := crossEdgeCount_union_left G (disjoint_sdiff : Disjoint Xv1 Xv2) M_v
    rw [union_sdiff_of_subset hXv1_sub] at hsplit
    have he1 : crossEdgeCount G Xv1 M_v ≤ (sharedX0 G X Y v).card := by
      have h1 : ∑ z ∈ Xv1, degIn G M_v z = ∑ _z ∈ Xv1, 1 := sum_congr rfl fun z hz ↦ by
        rw [degIn_apply, show M_v.filter (G.Adj z) = M_v ∩ G.neighborFinset z by
          ext w; simp [mem_neighborFinset]]; exact (mem_filter.mp hz).2
      rw [crossEdgeCount_eq_sum_degIn_left, h1]; simpa using card_le_card hXv1_sub
    have hM_subY : M_v ⊆ Y := hM_sub.trans (inter_subset_right.trans (union_subset
      ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)))
    have hM_subV : M_v ⊆ G.neighborFinset v := hM_sub.trans inter_subset_left
    have h2_v : 2 ≤ (G.neighborFinset v ∩ Y).card :=
      hgt1.trans_le (card_le_card fun y hy ↦ mem_inter.mpr ⟨hM_subV hy, hM_subY hy⟩)
    have he2 : crossEdgeCount G Xv2 M_v ≤ M_v.card := by
      have hs : ∑ w ∈ M_v, degIn G Xv2 w ≤ ∑ _w ∈ M_v, 1 := sum_le_sum fun w hw ↦ by
        rw [degIn_apply, card_le_one]; intro z₁ hz₁ z₂ hz₂; rw [mem_filter] at hz₁ hz₂
        have hz₁_sd := mem_sdiff.mp hz₁.1; have hz₂_sd := mem_sdiff.mp hz₂.1
        have hpos := card_pos.mpr
          ⟨w, mem_inter.mpr ⟨hw, (G.mem_neighborFinset z₁ w).mpr hz₁.2.symm⟩⟩
        have hne1 : (M_v ∩ G.neighborFinset z₁).card ≠ 1 :=
          fun h1 ↦ hz₁_sd.2 (mem_filter.mpr ⟨hz₁_sd.1, h1⟩)
        have hnot_one : (G.neighborFinset v ∩ G.neighborFinset z₁ ∩ Y).card ≠ 1 := by
          have := card_le_card (show M_v ∩ G.neighborFinset z₁ ⊆
            G.neighborFinset v ∩ G.neighborFinset z₁ ∩ Y from fun y hy ↦ mem_inter.mpr
              ⟨mem_inter.mpr ⟨hM_subV (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩,
                hM_subY (mem_inter.mp hy).1⟩); omega
        obtain ⟨w₀, hw₀⟩ := not_disjoint_iff.mp (mem_filter.mp hz₁_sd.1).2
        simp only [mem_inter] at hw₀
        have h35 := ((claim35_sharedX0 hG hX hY hv hz₁_sd.1 (mem_inter.mpr
          ⟨mem_inter.mpr ⟨hw₀.2.1, hw₀.1.1⟩, hw₀.1.2⟩)).2 h2_v).resolve_left hnot_one
        exact (mem_insert.mp (h35 w (mem_inter.mpr ⟨(G.mem_neighborFinset z₁ w).mpr hz₁.2.symm,
            hM_subY hw⟩) (mem_inter.mpr ⟨(G.mem_neighborFinset w z₂).mpr hz₂.2,
            (mem_partX0_iff.mp (mem_filter.mp hz₂_sd.1).1).1⟩))).elim
          (fun h ↦ absurd h (notMem_partX0_of_mem_partX12C (mem_filter.mp hz₂_sd.1).1 hv))
          fun h ↦ (mem_singleton.mp h).symm
      rw [crossEdgeCount_eq_sum_degIn_right]; exact hs.trans_eq (by simp)
    dsimp only [Xv2] at hsplit he2; omega

private lemma pairwiseDisjoint_sharedMv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hY2_degC : ∀ w ∈ partY2 G X Y, degIn G (partX2Center G X) w = 1)
    (hY12_d : Disjoint (partY1 G X Y) (partY2 G X Y)) :
    Set.PairwiseDisjoint ((partX1 G X ∪ partX2Center G X : Finset V) : Set V)
      (fun v ↦ G.neighborFinset v ∩ (partY1One G X Y ∪ partY2 G X Y)) := by
  have hY12_sub : partY1 G X Y ∪ partY2 G X Y ⊆ Y :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  intro v₁ hv₁ v₂ hv₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw₁ hw₂
  simp only [mem_inter, mem_neighborFinset] at hw₁ hw₂
  have hcontra : ∀ {S : Finset V}, degIn G S w = 1 → v₁ ∈ S → v₂ ∈ S → False :=
    fun hdeg h1 h2 ↦ by
      have := (card_pair hne).symm.trans_le (card_le_card (show ({v₁, v₂} : Finset V) ⊆ _ from
        fun z hz ↦ (mem_insert.mp hz).elim (· ▸ mem_filter.mpr ⟨h1, hw₁.1.symm⟩)
          fun h ↦ mem_singleton.mp h ▸ mem_filter.mpr ⟨h2, hw₂.1.symm⟩))
      rw [← degIn_apply] at this; omega
  rcases mem_union.mp hw₁.2 with hy1 | hy2
  · have hmem1 : ∀ {v}, v ∈ partX1 G X ∪ partX2Center G X → G.Adj v w → v ∈ partX1 G X :=
      fun hv hvw ↦ (mem_union.mp hv).elim id fun hb ↦ absurd (mem_filter.mp hy1).1
        (disjoint_right.mp hY12_d (mem_filter.mpr ⟨hY12_sub (mem_union_left _
          (mem_filter.mp hy1).1),
          degIn_pos_iff.mpr ⟨_, (mem_partX2Center_iff.mp hb).1, hvw.symm⟩⟩))
    exact hcontra (mem_filter.mp hy1).2 (hmem1 hv₁ hw₁.1) (hmem1 hv₂ hw₂.1)
  · have hmemC : ∀ {v}, v ∈ partX1 G X ∪ partX2Center G X → G.Adj v w → v ∈ partX2Center G X :=
      fun hv hvw ↦ (mem_union.mp hv).elim (fun ha ↦ absurd hy2 (disjoint_left.mp hY12_d
        (mem_filter.mpr ⟨hY12_sub (mem_union_right _ hy2),
          degIn_pos_iff.mpr ⟨_, ha, hvw.symm⟩⟩))) id
    exact hcontra (hY2_degC w hy2) (hmemC hv₁ hw₁.1) (hmemC hv₂ hw₂.1)

private lemma mem_sharedY0_neighbor_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    {u : V} {X Y : Finset V} (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X)
    {z : V} (hz : z ∈ sharedY0Prime G X Y) :
    ∃ v ∈ partX1 G X ∪ partX2Center G X, ∃ v₀ ∈ sharedX0 G X Y v,
      G.neighborFinset z ∩ X = {v₀} := by
  obtain ⟨v, hv, hz_mem⟩ := mem_biUnion.mp hz; obtain ⟨hz_sdiff, hpos⟩ := mem_filter.mp hz_mem
  obtain ⟨v₀, hv₀, hzv₀⟩ := degIn_pos_iff.mp hpos
  obtain ⟨w, hw⟩ := not_disjoint_iff.mp (mem_filter.mp hv₀).2
  simp only [mem_inter, mem_neighborFinset] at hw
  have hmemY12 : ∀ y ∈ Y, G.Adj v y → y ∈ partY1 G X Y ∪ partY2 G X Y := fun y hy hvy ↦
    (mem_union.mp hv).elim
      (fun hv1 ↦ mem_union_left _ (mem_filter.mpr ⟨hy, degIn_pos_iff.mpr ⟨v, hv1, hvy.symm⟩⟩))
      (fun hv2 ↦ mem_union_right _ (mem_filter.mpr
        ⟨hy, degIn_pos_iff.mpr ⟨v, (mem_partX2Center_iff.mp hv2).1, hvy.symm⟩⟩))
  have hzw : z ≠ w := fun heq ↦ (mem_sdiff.mp hz_sdiff).2 (heq ▸ hmemY12 w hw.1.2 hw.2.1)
  have hzY : z ∈ Y := (mem_sdiff.mp hz_sdiff).1
  have h2₀ : 2 ≤ (G.neighborFinset v₀ ∩ Y).card := one_lt_card.mpr
    ⟨w, mem_inter.mpr ⟨(G.mem_neighborFinset v₀ w).mpr hw.1.1, hw.1.2⟩,
      z, mem_inter.mpr ⟨(G.mem_neighborFinset v₀ z).mpr hzv₀.symm, hzY⟩, hzw.symm⟩
  have hsub := (claim35_sharedX0 hG hX hY hv hv₀ (mem_inter.mpr ⟨mem_inter.mpr
    ⟨(G.mem_neighborFinset v w).mpr hw.2.1, (G.mem_neighborFinset v₀ w).mpr hw.1.1⟩,
    hw.1.2⟩)).1 h2₀ z (mem_sdiff.mpr ⟨mem_inter.mpr
    ⟨(G.mem_neighborFinset v₀ z).mpr hzv₀.symm, hzY⟩, by simp [hzw]⟩)
  refine ⟨v, hv, v₀, hv₀, ?_⟩; ext x; simp only [mem_inter, mem_neighborFinset, mem_singleton]
  refine ⟨fun ⟨hzx, hxX⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzv₀, (mem_partX0_iff.mp (mem_filter.mp hv₀).1).1⟩⟩
  exact (mem_insert.mp (hsub (mem_inter.mpr ⟨(G.mem_neighborFinset z x).mpr hzx, hxX⟩))).elim
    (fun h ↦ absurd (h ▸ hzx.symm) fun hvz ↦ (mem_sdiff.mp hz_sdiff).2 (hmemY12 z hzY hvz))
    mem_singleton.mp

private lemma crossEdgeCount_X0prime_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v)
    {X Y : Finset V} (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) :
    crossEdgeCount G (sharedX0Prime G X Y) Y ≤
        (sharedX0Prime G X Y).card + (sharedY0Prime G X Y).card +
          (partY1One G X Y).card + (partY2 G X Y).card ∧
      sharedY0Prime G X Y ⊆ Y \ (partY1 G X Y ∪ partY2 G X Y) ∧
      (∀ z ∈ sharedY0Prime G X Y, G.neighborFinset z ∩ X ⊆ sharedX0Prime G X Y) := by
  obtain ⟨hY1_u, hY1_d, _, hX0_Y12⟩ := eq3x1_and_disjoint hG hX hY
  obtain ⟨_, _, hY2_degC, hY12_d⟩ := eq3x2_and_disjoint hG hconn hcut hX hY
  have hX_disj := sharedX0_pairwiseDisjoint hG hconn hcut hX hY
  have hY12_sub : partY1 G X Y ∪ partY2 G X Y ⊆ Y :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hX0'sub : sharedX0Prime G X Y ⊆ partX0 G X :=
    biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
  have hX0'Y12 : crossEdgeCount G (sharedX0Prime G X Y) (partY1Two G X Y) = 0 :=
    (crossEdgeCount_eq_sum_degIn_right G _ _).trans <| sum_eq_zero fun w hw ↦
      Nat.eq_zero_of_le_zero ((degIn_mono G hX0'sub w).trans_eq (sum_eq_zero_iff.mp
        ((crossEdgeCount_eq_sum_degIn_right G _ _).symm.trans hX0_Y12) w hw))
  have he_Y12 : crossEdgeCount G (sharedX0Prime G X Y) (partY1 G X Y ∪ partY2 G X Y) ≤
      (sharedX0Prime G X Y).card + (partY1One G X Y).card + (partY2 G X Y).card := by
    have hsplit_Y : partY1 G X Y ∪ partY2 G X Y =
        (partY1One G X Y ∪ partY2 G X Y) ∪ partY1Two G X Y := by
      rw [hY1_u]; ext w; simp only [mem_union]; tauto
    rw [hsplit_Y, crossEdgeCount_union_right G _ (disjoint_union_left.mpr
      ⟨hY1_d, hY12_d.symm.mono_right (filter_subset _ _)⟩), hX0'Y12, add_zero]
    let M : V → Finset V := fun v ↦ G.neighborFinset v ∩ (partY1One G X Y ∪ partY2 G X Y)
    have hsum_X0' : crossEdgeCount G (sharedX0Prime G X Y) (partY1One G X Y ∪ partY2 G X Y) =
        ∑ v ∈ partX1 G X ∪ partX2Center G X, crossEdgeCount G (sharedX0 G X Y v) (M v) := by
      rw [crossEdgeCount_eq_sum_degIn_left, sharedX0Prime, sum_biUnion hX_disj]
      refine sum_congr rfl fun v hv ↦ ?_
      simp only [crossEdgeCount_eq_sum_degIn_left]; refine sum_congr rfl fun z hz ↦ ?_
      rw [degIn_apply, degIn_apply]; congr 1; ext w
      simp only [mem_filter, mem_inter, mem_neighborFinset, M]
      exact ⟨fun ⟨hw, hzw⟩ ↦ ⟨⟨adj_of_mem_sharedX0_adj hX_disj hY2_degC hv
          (hsplit_Y ▸ mem_union_left _ hw) ⟨z, hz, hzw⟩, hw⟩, hzw⟩,
        fun ⟨⟨_, hw⟩, hzw⟩ ↦ ⟨hw, hzw⟩⟩
    have hM_sum : ∑ v ∈ partX1 G X ∪ partX2Center G X, (M v).card ≤
        (partY1One G X Y).card + (partY2 G X Y).card := by
      rw [← card_biUnion (pairwiseDisjoint_sharedMv hY2_degC hY12_d)]
      exact (card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)).trans_eq
        (card_union_of_disjoint (hY12_d.mono_left (filter_subset _ _)))
    have hle1 : ∑ v ∈ partX1 G X ∪ partX2Center G X, crossEdgeCount G (sharedX0 G X Y v) (M v) ≤
        ∑ v ∈ partX1 G X ∪ partX2Center G X, ((sharedX0 G X Y v).card + (M v).card) :=
      sum_le_sum fun v hv ↦ crossEdgeCount_sharedX0_Mv_le hG hX hY hv (M v) Subset.rfl
    rw [← hsum_X0', sum_add_distrib, ← card_biUnion hX_disj] at hle1
    change _ ≤ (sharedX0Prime G X Y).card + _ at hle1; omega
  have hY0'_sub : sharedY0Prime G X Y ⊆ Y \ (partY1 G X Y ∪ partY2 G X Y) :=
    biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
  have he_Y0' : crossEdgeCount G (sharedX0Prime G X Y) (sharedY0Prime G X Y) =
      (sharedY0Prime G X Y).card := by
    rw [crossEdgeCount_eq_sum_degIn_right, sum_congr rfl fun z hz ↦ by
      obtain ⟨v, hv, v₀, hv₀, heq⟩ := mem_sharedY0_neighbor_eq_singleton hG hX hY hz
      have hzv₀ := (G.mem_neighborFinset z v₀).mp (mem_inter.mp (heq ▸ mem_singleton_self v₀)).1
      rw [degIn_apply, show (sharedX0Prime G X Y).filter (G.Adj z) = {v₀} by
        ext x; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hx, hzx⟩ ↦ mem_singleton.mp (heq ▸ mem_inter.mpr
            ⟨(G.mem_neighborFinset z x).mpr hzx, (mem_partX0_iff.mp (hX0'sub hx)).1⟩),
          fun h ↦ h ▸ ⟨mem_biUnion.mpr ⟨v, hv, hv₀⟩, hzv₀⟩⟩, card_singleton]]
    simp
  have he_Y0 : crossEdgeCount G (sharedX0Prime G X Y) (sharedY0Rest G X Y) = 0 :=
    (crossEdgeCount_eq_sum_degIn_right G _ _).trans <| sum_eq_zero fun z hz ↦
      degIn_eq_zero_iff.mpr fun v₀ hv₀ hzv₀ ↦ by
        rw [sharedY0Rest, mem_sdiff, mem_union, mem_union, not_or, not_or] at hz
        obtain ⟨v, hv, hv₀_mem⟩ := mem_biUnion.mp hv₀
        exact hz.2.2 (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hz.1, by simp [hz.2.1]⟩, degIn_pos_iff.mpr ⟨v₀, hv₀_mem, hzv₀⟩⟩⟩)
  have htot : crossEdgeCount G (sharedX0Prime G X Y) Y ≤ (sharedX0Prime G X Y).card +
      (sharedY0Prime G X Y).card + (partY1One G X Y).card + (partY2 G X Y).card := by
    have hY_part : Y = (partY1 G X Y ∪ partY2 G X Y ∪ sharedY0Prime G X Y) ∪ sharedY0Rest G X Y :=
      (union_sdiff_of_subset (union_subset hY12_sub (hY0'_sub.trans sdiff_subset))).symm
    have hd_R : Disjoint (partY1 G X Y ∪ partY2 G X Y ∪ sharedY0Prime G X Y)
        (sharedY0Rest G X Y) := disjoint_sdiff
    conv_lhs => arg 3; rw [hY_part]
    rw [crossEdgeCount_union_right G _ hd_R, he_Y0, add_zero, crossEdgeCount_union_right G _
      (disjoint_right.mpr fun _ h ↦ (mem_sdiff.mp (hY0'_sub h)).2), he_Y0']; omega
  exact ⟨htot, hY0'_sub, fun z hz ↦
    let ⟨v, hv, v₀, hv₀, heq⟩ := mem_sharedY0_neighbor_eq_singleton hG hX hY hz
    heq ▸ singleton_subset_iff.mpr (mem_biUnion.mpr ⟨v, hv, hv₀⟩)⟩

private lemma eq3e_ineq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v)
    (hspec : dccSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) :
    ((sharedX0Star G X Y).card : ℝ) + (partX1 G X).card + 2 * (partX2Center G X).card +
        2 * (sharedY0Rest G X Y).card + (sharedY0Prime G X Y).card - 2 ≤
      (crossEdgeCount G (sharedX0Star G X Y) (sharedY0Rest G X Y) : ℝ) -
        ∑ v ∈ partX0 G X, x v / x u := by
  have hX3 := partX3_empty hG hX; have hX_sp := partX_union_eq_012 hG hX
  obtain ⟨hY1_u, hY1_d, hcross1, _⟩ := eq3x1_and_disjoint hG hX hY
  obtain ⟨hcross2, _, _, hY12_d⟩ := eq3x2_and_disjoint hG hconn hcut hX hY
  obtain ⟨_, hY0'_sub, hsub_Y0'⟩ := crossEdgeCount_X0prime_bound hG hconn hcut hX hY
  have hX0'sub : sharedX0Prime G X Y ⊆ partX0 G X :=
    biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
  have hY12_sub : partY1 G X Y ∪ partY2 G X Y ⊆ Y :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hX0s_cross : crossEdgeCount G (sharedX0Star G X Y) Y =
      crossEdgeCount G (sharedX0Star G X Y) (sharedY0Rest G X Y) := by
    have hY_part : Y = (partY1 G X Y ∪ partY2 G X Y ∪ sharedY0Prime G X Y) ∪ sharedY0Rest G X Y :=
      (union_sdiff_of_subset (union_subset hY12_sub (hY0'_sub.trans sdiff_subset))).symm
    have hd_R : Disjoint (partY1 G X Y ∪ partY2 G X Y ∪ sharedY0Prime G X Y)
        (sharedY0Rest G X Y) := disjoint_sdiff
    have h0 : crossEdgeCount G (sharedX0Star G X Y)
        (partY1 G X Y ∪ partY2 G X Y ∪ sharedY0Prime G X Y) = 0 :=
      (crossEdgeCount_eq_sum_degIn_right G _ _).trans <| sum_eq_zero fun w hw ↦
        degIn_eq_zero_iff.mpr fun z hz hwz ↦ by
          have hz_sd := mem_sdiff.mp hz
          have hsh : ∀ v ∈ partX1 G X ∪ partX2Center G X, w ∈ Y → G.Adj v w → False :=
            fun v hv hy e ↦ hz_sd.2 (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hz_sd.1,
              not_disjoint_iff.mpr ⟨w,
                mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz.symm, hy⟩,
                mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr e, hy⟩⟩⟩⟩)
          rcases mem_union.mp hw with hw12 | hw0'
          · rcases mem_union.mp hw12 with hw1 | hw2
            · obtain ⟨v, hv, e⟩ := degIn_pos_iff.mp (mem_filter.mp hw1).2
              exact hsh v (mem_union_left _ hv) (mem_filter.mp hw1).1 e.symm
            · obtain ⟨v, hv2, e⟩ := degIn_pos_iff.mp (mem_filter.mp hw2).2
              exact hsh v (mem_union_right _ (not_not.mp fun hn ↦ degIn_eq_zero_iff.mp
                (claim33_partX2_sdiff_degIn_Y hG hconn hcut hX hY (mem_sdiff.mpr ⟨hv2, hn⟩))
                w (mem_filter.mp hw2).1 e.symm)) (mem_filter.mp hw2).1 e.symm
          · exact hz_sd.2 (hsub_Y0' w hw0' (mem_inter.mpr
              ⟨(G.mem_neighborFinset w z).mpr hwz, (mem_partX0_iff.mp hz_sd.1).1⟩))
    conv_lhs => arg 3; rw [hY_part]
    rw [crossEdgeCount_union_right G _ hd_R, h0, zero_add]
  have hcross_XY : crossEdgeCount G X Y ≤
      crossEdgeCount G (sharedX0Star G X Y) (sharedY0Rest G X Y) +
        (sharedX0Prime G X Y).card + (sharedY0Prime G X Y).card +
        2 * (partY1 G X Y).card + 2 * (partY2 G X Y).card := by
    have := hY1_u ▸ card_union_of_disjoint hY1_d; obtain ⟨d01, _, _, d2⟩ := disjoint_partX G X
    have hX0_sp : partX0 G X = sharedX0Star G X Y ∪ sharedX0Prime G X Y :=
      (sdiff_union_of_subset hX0'sub).symm
    have hd_X0 : Disjoint (sharedX0Star G X Y) (sharedX0Prime G X Y) := disjoint_sdiff.symm
    conv_lhs => rw [hX_sp]
    rw [crossEdgeCount_union_left G (by simpa [hX3] using d2), crossEdgeCount_union_left G d01,
      hX0_sp, crossEdgeCount_union_left G hd_X0, hX0s_cross, hcross1, hcross2]; omega
  have heq3 := eq3_ineq hn hG hspec hx_pos hx_eig hx_max hX hY
  have hnR : (Fintype.card V : ℝ) = 1 + X.card + Y.card := by exact_mod_cast card_u_X_Y hX hY
  have hXR : (X.card : ℝ) = (sharedX0Star G X Y).card + (sharedX0Prime G X Y).card +
      (partX1 G X).card + (partX2 G X).card := by exact_mod_cast (show X.card = _ by
    have := card_eq_sum_card_partX G X; rw [hX3, card_empty, add_zero] at this
    have h0 := card_sdiff_add_card_eq_card hX0'sub
    change (sharedX0Star G X Y).card + (sharedX0Prime G X Y).card = (partX0 G X).card at h0
    omega)
  have hYR : (Y.card : ℝ) = (sharedY0Rest G X Y).card + (sharedY0Prime G X Y).card +
      (partY1 G X Y).card + (partY2 G X Y).card := by exact_mod_cast (show Y.card = _ by
    have h0 := card_sdiff_add_card_eq_card (union_subset hY12_sub (hY0'_sub.trans sdiff_subset))
    rw [card_union_of_disjoint (disjoint_right.mpr fun _ h ↦ (mem_sdiff.mp (hY0'_sub h)).2),
      card_union_of_disjoint hY12_d] at h0
    change (sharedY0Rest G X Y).card + _ = Y.card at h0; omega)
  have hcrossR : (crossEdgeCount G X Y : ℝ) ≤
      (crossEdgeCount G (sharedX0Star G X Y) (sharedY0Rest G X Y) : ℝ) +
        (sharedX0Prime G X Y).card + (sharedY0Prime G X Y).card +
        2 * (partY1 G X Y).card + 2 * (partY2 G X Y).card := by exact_mod_cast hcross_XY
  linarith only [heq3, hnR, hXR, hYR, hcrossR]

private lemma card_induce_u_X0s_Y0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} {X Y X0s Y0 : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) (hX0s_sub : X0s ⊆ partX0 G X) (hY0_sub : Y0 ⊆ Y) :
    (G.induce ((insert u (X0s ∪ Y0) : Finset V) : Set V)).edgeFinset.card =
      X0s.card + crossEdgeCount G X0s Y0 + inducedEdgeCount G Y0 := by
  have hdisj : Disjoint X0s Y0 := disjoint_left.mpr fun z hzX hzY ↦
    (mem_sdiff.mp (hY ▸ hY0_sub hzY)).2 (mem_insert_of_mem (mem_partX0_iff.mp (hX0s_sub hzX)).1)
  have hd_u : Disjoint ({u} : Finset V) (X0s ∪ Y0) := disjoint_singleton_left.mpr <|
    notMem_union.mpr ⟨fun h ↦ G.notMem_neighborFinset_self u
      (hX ▸ (mem_partX0_iff.mp (hX0s_sub h)).1),
      fun h ↦ (mem_sdiff.mp (hY ▸ hY0_sub h)).2 (mem_insert_self u X)⟩
  have huX : crossEdgeCount G {u} X0s = X0s.card := by
    rw [crossEdgeCount_eq_sum_degIn_left, sum_singleton, degIn_apply, filter_true_of_mem
      fun w hw ↦ (G.mem_neighborFinset u w).mp (hX ▸ (mem_partX0_iff.mp (hX0s_sub hw)).1)]
  have huY : crossEdgeCount G {u} Y0 = 0 := by
    rw [crossEdgeCount_eq_sum_degIn_left, sum_singleton, degIn_eq_zero_iff]
    exact fun w hw h ↦ (mem_sdiff.mp (hY ▸ hY0_sub hw)).2
      (mem_insert_of_mem (hX ▸ (G.mem_neighborFinset u w).mpr h))
  have hXX : crossEdgeCount G X0s X0s = 0 := by
    rw [crossEdgeCount_eq_sum_degIn_left, sum_eq_zero]; intro w hw; rw [degIn_eq_zero_iff]
    exact fun z hz hadj ↦ degIn_eq_zero_iff.mp (mem_partX0_iff.mp (hX0s_sub hw)).2 z
      (mem_partX0_iff.mp (hX0s_sub hz)).1 hadj
  apply Nat.mul_left_cancel (by omega : 0 < 2)
  rw [← inducedEdgeCount_eq_card_edgeFinset_induce,
    ← crossEdgeCount_self_eq_two_mul_inducedEdgeCount]; conv_lhs => rw [← singleton_union]
  rw [crossEdgeCount_union_left G hd_u, crossEdgeCount_union_right G {u} hd_u,
    crossEdgeCount_union_right G (X0s ∪ Y0) hd_u,
    show crossEdgeCount G {u} {u} = 0 by rw [crossEdgeCount_eq_sum_degIn_left]; simp,
    crossEdgeCount_union_right G {u} hdisj, huX, huY, crossEdgeCount_comm G (X0s ∪ Y0) {u},
    crossEdgeCount_union_right G {u} hdisj, huX, huY, crossEdgeCount_union_left G hdisj,
    crossEdgeCount_union_right G X0s hdisj, crossEdgeCount_union_right G Y0 hdisj, hXX,
    crossEdgeCount_comm G Y0 X0s, crossEdgeCount_self_eq_two_mul_inducedEdgeCount]; omega

private lemma X0_star_eq_empty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V) (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v)
    (hspec : dccSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) : sharedX0Star G X Y = ∅ := by
  by_contra hne; obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.mpr hne
  have hv₀_pos : 0 < (sharedX0Star G X Y).card := card_pos.mpr ⟨v₀, hv₀⟩
  have hbo_nat : (sharedX0Star G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      2 * (sharedY0Rest G X Y).card + (sharedY0Prime G X Y).card <
      crossEdgeCount G (sharedX0Star G X Y) (sharedY0Rest G X Y) + 2 := by
    have heq3e := eq3e_ineq (by omega) hG hconn hcut hspec hx_pos hx_eig hx_max hX hY
    have hsum_pos : 0 < ∑ v ∈ partX0 G X, x v / x u := lt_of_lt_of_le (div_pos (hx_pos v₀)
      (hx_pos u)) (single_le_sum (fun v _ ↦ div_nonneg (hx_pos v).le (hx_pos u).le)
        (mem_sdiff.mp hv₀).1)
    exact_mod_cast (by linarith only [heq3e, hsum_pos] : ((sharedX0Star G X Y).card : ℝ) +
      (partX1 G X).card + 2 * (partX2Center G X).card + 2 * (sharedY0Rest G X Y).card +
      (sharedY0Prime G X Y).card <
      (crossEdgeCount G (sharedX0Star G X Y) (sharedY0Rest G X Y) : ℝ) + 2)
  let S₁ : Finset V := insert u (sharedX0Star G X Y ∪ sharedY0Rest G X Y)
  let G₁ := G.induce (S₁ : Set V)
  have hS₁_card : S₁.card = 1 + (sharedX0Star G X Y).card + (sharedY0Rest G X Y).card := by
    have hd₁ : Disjoint (sharedX0Star G X Y) (sharedY0Rest G X Y) :=
      disjoint_left.mpr fun z hzX hzY ↦ (mem_sdiff.mp (hY ▸ (mem_sdiff.mp hzY).1)).2
        (mem_insert_of_mem (mem_partX0_iff.mp (mem_sdiff.mp hzX).1).1)
    have hu_nmem : u ∉ sharedX0Star G X Y ∪ sharedY0Rest G X Y := notMem_union.mpr
      ⟨fun h ↦ G.notMem_neighborFinset_self u (hX ▸ (mem_partX0_iff.mp (mem_sdiff.mp h).1).1),
        fun h ↦ (mem_sdiff.mp (hY ▸ (mem_sdiff.mp h).1)).2 (mem_insert_self _ _)⟩
    dsimp only [S₁]; rw [card_insert_of_notMem hu_nmem, card_union_of_disjoint hd₁]; omega
  have hG₁_le : G₁.edgeFinset.card ≤
      2 * (sharedX0Star G X Y).card + 2 * (sharedY0Rest G X Y).card - 1 := by
    have hcard_coe : Fintype.card (S₁ : Set V) = S₁.card := Fintype.card_coe S₁
    by_cases h2 : S₁.card = 2
    · have := G₁.card_edgeFinset_le_card_choose_two; rw [hcard_coe, h2] at this
      norm_num at this; omega
    · have hle3 := card_edgeFinset_le_of_not_hasDoublyChordedCycle (by omega)
        (fun h ↦ hG (h.of_embedding (.induce _)) : ¬ HasDoublyChordedCycle G₁)
      rw [hcard_coe] at hle3; omega
  have hG₁_eq : G₁.edgeFinset.card = _ := card_induce_u_X0s_Y0 G hX hY
    (X0s := sharedX0Star G X Y) (Y0 := sharedY0Rest G X Y) sdiff_subset sdiff_subset
  have hX1_e : partX1 G X = ∅ := card_eq_zero.mp (by omega)
  have hX2'_e : partX2Center G X = ∅ := card_eq_zero.mp (by omega)
  have hY0'_e : sharedY0Prime G X Y = ∅ := card_eq_zero.mp (by omega)
  have heY0_0 : inducedEdgeCount G (sharedY0Rest G X Y) = 0 := by omega
  have hP4 : IsP4FreeOn G X := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  have hX2_e : partX2 G X = ∅ := partX2_eq_empty_of_partX2Center_eq_empty hP4 hX2'_e
  have hX_eq : X = partX0 G X := by
    conv_lhs => rw [partX_union_eq_012 hG hX, hX1_e, hX2_e, union_empty, union_empty]
  have hY_eq : Y = sharedY0Rest G X Y := by
    simp [sharedY0Rest, partY1, partY2, degIn_apply, hX1_e, hX2_e, hY0'_e]
  have hcf : G.CliqueFree 3 := fun t ht ↦ by
    rw [isNClique_iff] at ht
    have hle_X : (t.filter (· ∈ X)).card ≤ 1 := card_le_one.mpr fun a ha b hb ↦ by
      rw [mem_filter] at ha hb; by_contra hne
      exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (hX_eq ▸ ha.2)).2 b hb.2 (ht.1 ha.1 hb.1 hne)
    have hle_notX : (t.filter (· ∉ X)).card ≤ 1 := card_le_one.mpr fun a ha b hb ↦ by
      rw [mem_filter] at ha hb; by_contra hne; have hadj := ht.1 ha.1 hb.1 hne
      have hmem : ∀ z, z ∉ X → z = u ∨ z ∈ Y := fun z hz ↦ if hzu : z = u then Or.inl hzu else
        Or.inr (hY ▸ mem_sdiff.mpr ⟨mem_univ z, by simp [hzu, hz]⟩)
      have hnuY : ∀ x ∈ Y, ¬ G.Adj u x := fun x hx h ↦
        (mem_sdiff.mp (hY ▸ hx)).2 (mem_insert_of_mem (hX ▸ (G.mem_neighborFinset u x).mpr h))
      rcases hmem a ha.2 with rfl | haY <;> rcases hmem b hb.2 with rfl | hbY
      exacts [hne rfl, hnuY b hbY hadj, hnuY a haY hadj.symm, by
        have hc := crossEdgeCount_self_eq_two_mul_inducedEdgeCount G Y
        rw [hY_eq, heY0_0, mul_zero, crossEdgeCount_eq_sum_degIn_left] at hc
        exact degIn_eq_zero_iff.mp (sum_eq_zero_iff.mp hc a (hY_eq ▸ haY)) b (hY_eq ▸ hbY) hadj]
    have := card_filter_add_card_filter_not (s := t) (p := (· ∈ X)); omega
  have hsqrt_le : Real.sqrt (G.edgeFinset.card : ℝ) ≤ Real.sqrt (2 * (Fintype.card V : ℝ) - 3) :=
    Real.sqrt_le_sqrt <| by
      have := card_edgeFinset_le_of_not_hasDoublyChordedCycle (by omega) hG
      exact_mod_cast (by omega : (G.edgeFinset.card : ℤ) ≤ 2 * Fintype.card V - 3)
  rw [dccSpectralBound_def] at hspec; have hn_5 : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  set a := Real.sqrt (2 * (Fintype.card V : ℝ) - 15 / 4)
  set b := Real.sqrt (2 * (Fintype.card V : ℝ) - 3)
  have ha_sq : a ^ 2 = 2 * (Fintype.card V : ℝ) - 15 / 4 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = 2 * (Fintype.card V : ℝ) - 3 := Real.sq_sqrt (by linarith)
  have hsq_le : (1 / 2 + a) ^ 2 ≤ b ^ 2 := by
    have := hspec.trans (hcf.adjSpectralRadius_le_sqrt_card_edgeFinset.trans hsqrt_le); nlinarith
  have ha_le : a ≤ 1 / 2 := by linarith only [hsq_le, ha_sq, hb_sq]
  nlinarith [Real.sqrt_nonneg (2 * (Fintype.card V : ℝ) - 15 / 4), ha_le, ha_sq, hn_5]

private lemma filter_adj_leaf_eq_singleton {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V} (hP4 : IsP4FreeOn G X) {c a : V}
    (hX2' : partX2Center G X = {c}) (ha : a ∈ partX2 G X \ {c}) : X.filter (G.Adj a) = {c} := by
  have ha_sd := mem_sdiff.mp ha
  obtain ⟨hdeg1, c', ⟨hc'C, hac'⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff
    hP4 (mem_sdiff.mpr ⟨ha_sd.1, fun h ↦ ha_sd.2 (hX2' ▸ h)⟩)
  have hcX := (mem_partX2_iff.mp (mem_partX2Center_iff.mp (hX2' ▸ mem_singleton_self c)).1).1
  obtain ⟨z, hz⟩ := card_eq_one.mp (degIn_apply G X a ▸ hdeg1)
  have hc_mem : c ∈ ({z} : Finset V) :=
    hz ▸ mem_filter.mpr ⟨hcX, (mem_singleton.mp (hX2' ▸ hc'C)) ▸ hac'⟩
  exact hz.trans (congrArg singleton (mem_singleton.mp hc_mem).symm)

private lemma iso_graphK11_of_case_center {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ¬ HasDoublyChordedCycle G)
    (hconn : G.Connected) {u : V} (hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v) {X Y : Finset V}
    (hX : X = G.neighborFinset u) (hY : Y = univ \ insert u X) (hX0_e : partX0 G X = ∅)
    (hX1_e : partX1 G X = ∅) (hX2'_1 : (partX2Center G X).card = 1)
    (hY0'_e : sharedY0Prime G X Y = ∅) (hY0_e : sharedY0Rest G X Y = ∅) :
    Nonempty (G ≃g graphK11 (Fintype.card V)) := by
  have hP4 : IsP4FreeOn G X := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  obtain ⟨c, hX2'_eq⟩ := card_eq_one.mp hX2'_1
  have hc2 : c ∈ partX2 G X := (mem_partX2Center_iff.mp (hX2'_eq ▸ mem_singleton_self c)).1
  have hcX := (mem_partX2_iff.mp hc2).1
  have hcu : c ≠ u := (hX ▸ G.mem_neighborFinset u c).mp hcX |>.ne.symm
  have hX_eq : X = partX2 G X := by
    conv_lhs => rw [partX_union_eq_012 hG hX, hX0_e, hX1_e, union_empty, empty_union]
  have hY2_e : partY2 G X Y = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
    have hwY := (mem_filter.mp hw).1
    have hwc : w ≠ c := fun h ↦ (mem_sdiff.mp (hY ▸ hwY)).2 (mem_insert_of_mem (h ▸ hcX))
    let S : Set V := (insert u (partX2 G X \ {c}) : Finset V)
    have hw_notS : w ∉ S := fun h ↦ (mem_sdiff.mp (hY ▸ hwY)).2 ((mem_insert.mp h).elim
      (· ▸ mem_insert_self u X) fun hm ↦
        mem_insert_of_mem (mem_partX2_iff.mp (mem_sdiff.mp hm).1).1)
    have hclosed : ∀ ⦃a b : V⦄, a ∈ S → b ≠ c → G.Adj a b → b ∈ S := fun a b ha hbc hadj ↦ by
      rcases mem_insert.mp ha with rfl | haX
      · exact mem_insert_of_mem (mem_sdiff.mpr
          ⟨hX_eq ▸ (hX ▸ (G.mem_neighborFinset a b).mpr hadj), by simpa using hbc⟩)
      · by_cases hbu : b = u; · exact hbu ▸ mem_insert_self u _
        by_cases hbX : b ∈ X
        · exact absurd (mem_singleton.mp (filter_adj_leaf_eq_singleton hP4 hX2'_eq haX ▸
            mem_filter.mpr ⟨hbX, hadj⟩)) hbc
        · exact absurd hadj (degIn_eq_zero_iff.mp
            (claim33_partX2_sdiff_degIn_Y hG hconn hcut hX hY (mem_sdiff.mpr
              ⟨(mem_sdiff.mp haX).1, fun h ↦ (mem_sdiff.mp haX).2 (hX2'_eq ▸ h)⟩))
            b (hY ▸ mem_sdiff.mpr ⟨mem_univ b, by simp [hbu, hbX]⟩))
    have hnr : ¬ (G.induce {z : V | z ≠ c}).Reachable ⟨u, hcu.symm⟩ ⟨w, hwc⟩ := fun ⟨p⟩ ↦
      let rec go : ∀ {a b : {z : V | z ≠ c}}, (G.induce {z : V | z ≠ c}).Walk a b →
          a.1 ∈ S → b.1 ∈ S
        | _, _, .nil, ha => ha
        | _, _, .cons (v := b) hab q', ha => go q' (hclosed ha b.2 hab)
      hw_notS (go p (mem_insert_self u _))
    exact hcut c hcu (isCutVertex_iff.mpr ⟨hconn, ⟨u, hcu.symm⟩, ⟨w, hwc⟩, hnr⟩)
  have hY_e : Y = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw ↦ (hY0_e ▸ notMem_empty w)
    (mem_sdiff.mpr ⟨hw, fun h1 ↦ by simp [partY1, hX1_e, hY2_e, hY0'_e] at h1⟩)
  let S : Finset V := partX2 G X \ {c}
  have hScard : S.card = Fintype.card V - 2 := by
    have := card_u_X_Y hX hY; rw [hY_e, card_empty] at this
    have hS := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hc2)
    change S.card + ({c} : Finset V).card = (partX2 G X).card at hS
    rw [card_singleton, ← hX_eq] at hS; omega
  have hcover : ∀ z : V, z = u ∨ z = c ∨ z ∈ S := fun z ↦
    if hzu : z = u then Or.inl hzu else if hzc : z = c then Or.inr (Or.inl hzc) else
    Or.inr (Or.inr (mem_sdiff.mpr ⟨hX_eq ▸ not_not.mp fun hnot ↦ (hY_e ▸ notMem_empty z)
      (hY ▸ mem_sdiff.mpr ⟨mem_univ z, by simp [hzu, hnot]⟩), by simpa using hzc⟩))
  exact nonempty_iso_graphK11_of_parts hcu.symm
    (fun h ↦ G.notMem_neighborFinset_self u (hX ▸ (mem_partX2_iff.mp (mem_sdiff.mp h).1).1))
    (fun h ↦ (mem_sdiff.mp h).2 (mem_singleton_self c)) hScard hcover
    ((hX ▸ G.mem_neighborFinset u c).mp hcX)
    (fun z hz ↦ (hX ▸ G.mem_neighborFinset u z).mp (hX_eq ▸ (mem_sdiff.mp hz).1))
    (fun z hz ↦ ((mem_filter.mp ((filter_adj_leaf_eq_singleton hP4 hX2'_eq hz) ▸
      mem_singleton_self c)).2).symm) fun z₁ hz₁ z₂ hz₂ hadj ↦ (mem_sdiff.mp hz₂).2
      (filter_adj_leaf_eq_singleton hP4 hX2'_eq hz₁ ▸
        mem_filter.mpr ⟨hX_eq ▸ (mem_sdiff.mp hz₂).1, hadj⟩)

private lemma iso_graphK11_of_case_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hG : ¬ HasDoublyChordedCycle G) {u : V}
    (hspec : dccSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) {X Y : Finset V} (hX : X = G.neighborFinset u)
    (hY : Y = univ \ insert u X) (hX0_e : partX0 G X = ∅) (hX1_2 : (partX1 G X).card = 2)
    (hX2'_0 : (partX2Center G X).card = 0) (hY0'_e : sharedY0Prime G X Y = ∅)
    (hY0_e : sharedY0Rest G X Y = ∅) : Nonempty (G ≃g graphK11 (Fintype.card V)) := by
  have hP4 : IsP4FreeOn G X := hX ▸ isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  have hX2_e := partX2_eq_empty_of_partX2Center_eq_empty hP4 (card_eq_zero.mp hX2'_0)
  have hX_eq : X = partX1 G X := by
    conv_lhs => rw [partX_union_eq_012 hG hX, hX0_e, hX2_e, union_empty, empty_union]
  obtain ⟨v₁, v₂, hv12, hX1_eq⟩ := card_eq_two.mp hX1_2
  have hv₁1 : v₁ ∈ partX1 G X := hX1_eq ▸ mem_insert_self v₁ {v₂}
  have hv₂1 : v₂ ∈ partX1 G X := hX1_eq ▸ mem_insert_of_mem (mem_singleton_self v₂)
  obtain ⟨v', ⟨hv'X, hv₁v'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv₁1
  have hv₁v₂ : G.Adj v₁ v₂ := ((mem_insert.mp (hX1_eq ▸ hX_eq ▸ hv'X)).elim
    (fun h ↦ absurd h hv₁v'.ne.symm) mem_singleton.mp) ▸ hv₁v'
  have hY_eq : Y = partY1 G X Y := ext fun w ↦
    ⟨fun hw ↦ not_not.mp fun hw1 ↦ (hY0_e ▸ notMem_empty w)
      (mem_sdiff.mpr ⟨hw, by simp [hw1, partY2, hX2_e, hY0'_e]⟩), fun hw ↦ (mem_filter.mp hw).1⟩
  obtain ⟨hY1_u, hY1_d, hcross1, _⟩ := eq3x1_and_disjoint hG hX hY
  have hX2c : X.card = 2 := by rw [hX_eq, hX1_2]
  have hY11_e : partY1One G X Y = ∅ := by
    have heq3 := eq3_ineq hn hG hspec hx_pos hx_eig hx_max hX hY
    have hcrossX : crossEdgeCount G X Y = (partY1One G X Y).card + 2 * (partY1Two G X Y).card :=
      (congrArg (crossEdgeCount G · Y) hX_eq).trans hcross1
    rw [hX0_e, sum_empty, sub_zero, hX2c, hX2_e, card_empty, Nat.cast_zero, add_zero, hX2'_0,
      Nat.cast_zero, mul_zero, sub_zero, hcrossX] at heq3
    have hcard_uXY := card_u_X_Y hX hY
    have hY_card : Y.card = (partY1One G X Y).card + (partY1Two G X Y).card := by
      conv_lhs => rw [hY_eq, hY1_u]; exact card_union_of_disjoint hY1_d
    rw [hX2c, hY_card] at hcard_uXY
    have hle_nat : 2 * Fintype.card V ≤
        2 + ((partY1One G X Y).card + 2 * (partY1Two G X Y).card) + 4 := by
      exact_mod_cast (by linarith only [heq3] : 2 * (Fintype.card V : ℝ) ≤
        ((2 : ℕ) + ((partY1One G X Y).card + 2 * (partY1Two G X Y).card : ℕ) : ℝ) + 4)
    exact card_eq_zero.mp (by omega)
  have hadj_Y : ∀ w ∈ Y, G.Adj v₁ w ∧ G.Adj v₂ w := fun w hw ↦ by
    have hw2 : w ∈ partY1Two G X Y := by rw [hY_eq, hY1_u, hY11_e, empty_union] at hw; exact hw
    dsimp only [partY1Two] at hw2
    have heq : (partX1 G X).filter (G.Adj w) = {v₁, v₂} := eq_of_subset_of_card_le
      (by rw [← hX1_eq]; exact filter_subset _ _)
      (by rw [← degIn_apply, (mem_filter.mp hw2).2, card_pair hv12])
    exact ⟨(mem_filter.mp (heq ▸ mem_insert_self v₁ {v₂})).2.symm,
      (mem_filter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v₂))).2.symm⟩
  have hXY : Disjoint X Y := hY ▸ disjoint_sdiff.mono_left (subset_insert u X)
  have hv₁X := (mem_partX1_iff.mp hv₁1).1; have hv₂X := (mem_partX1_iff.mp hv₂1).1
  have huv₁ := (hX ▸ G.mem_neighborFinset u v₁).mp hv₁X
  have huv₂ := (hX ▸ G.mem_neighborFinset u v₂).mp hv₂X
  have hindep_Y : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, ¬ G.Adj w₁ w₂ := fun w₁ hw₁ w₂ hw₂ hadj ↦ by
    have hnd : [u, v₁, w₁, w₂, v₂].Nodup := by
      simp [List.nodup_cons, huv₁.ne, (mem_Y_ne_u hY hw₁).symm, (mem_Y_ne_u hY hw₂).symm,
        huv₂.ne, mem_X_ne_mem_Y hY hv₁X hw₁, mem_X_ne_mem_Y hY hv₁X hw₂, hv12, hadj.ne,
        (mem_X_ne_mem_Y hY hv₂X hw₁).symm, (mem_X_ne_mem_Y hY hv₂X hw₂).symm]
    let q := Walk.cons huv₁ (Walk.cons (hadj_Y w₁ hw₁).1
      (Walk.cons hadj (Walk.cons (hadj_Y w₂ hw₂).2.symm Walk.nil)))
    exact hG (hasDoublyChordedCycle_of_cons_isPath ((Walk.isPath_def (p := q)).mpr hnd)
      (by simp [q]) huv₂.symm (i₁ := 1) (j₁ := 4) (i₂ := 1) (j₂ := 3) (by decide) (by decide)
      (by simp [q]) (by simp [q]) (by simpa [q] using hv₁v₂) (by decide) (by simp [q])
      (by simp [q]) (by simpa [q] using (hadj_Y w₂ hw₂).1))
  let S : Finset V := insert u Y
  have hScard : S.card = Fintype.card V - 2 := by
    have := card_u_X_Y hX hY; rw [hX2c] at this
    rw [card_insert_of_notMem fun h ↦ (mem_sdiff.mp (hY ▸ h)).2 (mem_insert_self u X)]; omega
  have hcover : ∀ z : V, z = v₁ ∨ z = v₂ ∨ z ∈ S := fun z ↦
    if hzu : z = u then Or.inr (Or.inr (hzu ▸ mem_insert_self u Y))
    else if hzX : z ∈ X then (mem_insert.mp (hX1_eq ▸ hX_eq ▸ hzX)).elim Or.inl
      (Or.inr ∘ Or.inl ∘ mem_singleton.mp)
    else Or.inr (Or.inr (mem_insert_of_mem (hY ▸ mem_sdiff.mpr ⟨mem_univ z, by simp [hzu, hzX]⟩)))
  have hnuY : ∀ w ∈ Y, ¬ G.Adj u w := fun w hw h ↦
    (mem_sdiff.mp (hY ▸ hw)).2 (mem_insert_of_mem (hX ▸ (G.mem_neighborFinset u w).mpr h))
  exact nonempty_iso_graphK11_of_parts hv12
    (fun h ↦ (mem_insert.mp h).elim huv₁.ne.symm (disjoint_left.mp hXY hv₁X))
    (fun h ↦ (mem_insert.mp h).elim huv₂.ne.symm (disjoint_left.mp hXY hv₂X)) hScard hcover hv₁v₂
    (fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ huv₁.symm) fun h ↦ (hadj_Y z h).1)
    (fun z hz ↦ (mem_insert.mp hz).elim (fun h ↦ h ▸ huv₂.symm) fun h ↦ (hadj_Y z h).2)
    fun z₁ hz₁ z₂ hz₂ hadj ↦ by
      rcases mem_insert.mp hz₁ with rfl | hz₁Y <;> rcases mem_insert.mp hz₂ with rfl | hz₂Y
      exacts [G.loopless.irrefl _ hadj, hnuY z₂ hz₂Y hadj, hnuY z₁ hz₁Y hadj.symm,
        hindep_Y _ hz₁Y _ hz₂Y hadj]

private lemma iso_graphK11_of_max_five_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V) (hG : ¬ HasDoublyChordedCycle G)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDoublyChordedCycle H → @adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dccSpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g graphK11 (Fintype.card V)) := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn := connected_of_max_adjSpectralRadius hG hmax
  obtain ⟨x, u, hx_pos, _, hx_eig, _, hx_max⟩ := exists_max_perron_vector hconn
  have hcut : ∀ v : V, v ≠ u → ¬ IsCutVertex G v :=
    fun v hvu ↦ not_isCutVertex_of_max hG hmax hx_pos hx_eig hx_max hvu
  set X := G.neighborFinset u; set Y := univ \ insert u X
  have hX0s_e := X0_star_eq_empty hn hG hconn hcut hspec hx_pos hx_eig hx_max rfl rfl
  have heq3e := eq3e_ineq (by omega) hG hconn hcut hspec hx_pos hx_eig hx_max rfl rfl
  rw [hX0s_e, card_empty, Nat.cast_zero, zero_add, crossEdgeCount_eq_sum_degIn_left,
    sum_empty, Nat.cast_zero, zero_sub] at heq3e
  have hsum_nn : 0 ≤ ∑ v ∈ partX0 G X, x v / x u :=
    sum_nonneg fun v _ ↦ div_nonneg (hx_pos v).le (hx_pos u).le
  have h3ee_nat : (partX1 G X).card + 2 * (partX2Center G X).card +
      2 * (sharedY0Rest G X Y).card + (sharedY0Prime G X Y).card ≤ 2 := by
    exact_mod_cast (by linarith only [heq3e, hsum_nn] : ((partX1 G X).card : ℝ) +
      2 * (partX2Center G X).card + 2 * (sharedY0Rest G X Y).card +
      (sharedY0Prime G X Y).card ≤ 2)
  have hP4 : IsP4FreeOn G X := isP4FreeOn_neighborFinset_of_not_hasDoublyChordedCycle hG u
  have hX1_or_X2' : (partX1 G X).Nonempty ∨ (partX2Center G X).Nonempty := by
    by_contra! hboth; rcases hboth with ⟨hX1_e, hX2'_e⟩
    have hX2_e := partX2_eq_empty_of_partX2Center_eq_empty hP4 hX2'_e
    have hX0_e : partX0 G X = ∅ := by
      have h0 := hX0s_e; rwa [sharedX0Star,
        show sharedX0Prime G X Y = ∅ by simp [sharedX0Prime, hX1_e, hX2'_e], sdiff_empty] at h0
    have hX_e : X = ∅ := by
      have hu : X = partX0 G X ∪ partX1 G X ∪ partX2 G X := partX_union_eq_012 hG rfl
      rw [hX0_e, hX1_e, hX2_e, union_empty, union_empty] at hu; exact hu
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdeg_pos := hconn.preconnected.degree_pos_of_nontrivial u
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset u = X from rfl, hX_e,
      card_empty] at hdeg_pos; omega
  have hdvd : 2 ∣ (partX1 G X).card := two_dvd_card_partX1 G X
  have hge2 : 2 ≤ (partX1 G X).card + 2 * (partX2Center G X).card := hX1_or_X2'.elim
    (fun h1 ↦ by obtain ⟨m, hm⟩ := hdvd; have := h1.card_pos; omega)
    (fun h2 ↦ by have := h2.card_pos; omega)
  have hX0_e : partX0 G X = ∅ := by
    have hge2R : (2 : ℝ) ≤ (partX1 G X).card + 2 * (partX2Center G X).card +
        2 * (sharedY0Rest G X Y).card + (sharedY0Prime G X Y).card := by
      exact_mod_cast (by omega : 2 ≤ _)
    refine eq_empty_iff_forall_notMem.mpr fun v hv ↦ (div_pos (hx_pos v) (hx_pos u)).ne' <|
      (sum_eq_zero_iff_of_nonneg fun w _ ↦ div_nonneg (hx_pos w).le (hx_pos u).le).mp
        (le_antisymm (by linarith only [heq3e, hge2R]) hsum_nn) v hv
  have hY0_e : sharedY0Rest G X Y = ∅ := card_eq_zero.mp (by omega)
  have hY0'_e : sharedY0Prime G X Y = ∅ := card_eq_zero.mp (by omega)
  rcases hX1_or_X2' with h1 | h2
  · obtain ⟨m, hm⟩ := hdvd; have := h1.card_pos
    exact iso_graphK11_of_case_edge (by omega) hG hspec hx_pos hx_eig hx_max (X := X) (Y := Y)
      rfl rfl hX0_e (by omega) (by omega) hY0'_e hY0_e
  · obtain ⟨m, hm⟩ := hdvd; have := h2.card_pos
    exact iso_graphK11_of_case_center hG hconn hcut (X := X) (Y := Y) rfl rfl hX0_e
      (card_eq_zero.mp (by omega)) (by omega) hY0'_e hY0_e

/-! ### 4. Main Theorem 1.1 and Joint Non-Vacuity Witness -/

/-- **Theorem 1.1**: If `G` is a finite simple graph on `n ≥ 3` vertices
containing no doubly chorded cycle (`¬ HasDoublyChordedCycle G`), then its adjacency spectral
radius satisfies `G.adjSpectralRadius ≤ 1 / 2 + √(2 * n - 15 / 4)`, with equality if and only if
`G` is isomorphic to $K_{1, 1, n - 2}$ (`graphK11 n`). -/
theorem adjSpectralRadius_le_dccSpectralBound_of_not_hasDoublyChordedCycle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hG : ¬ HasDoublyChordedCycle G) :
    G.adjSpectralRadius ≤ dccSpectralBound (Fintype.card V) ∧
      (G.adjSpectralRadius = dccSpectralBound (Fintype.card V) ↔
        Nonempty (G ≃g graphK11 (Fintype.card V))) := by
  classical
  rcases eq_or_lt_of_le hn with h3 | _; · exact theorem11_card_three h3.symm
  rcases eq_or_lt_of_le (by omega : 4 ≤ Fintype.card V) with h4 | h5_le
  · exact theorem11_card_four h4.symm hG
  let S : Finset (SimpleGraph V) := univ.filter (fun H ↦ ¬ HasDoublyChordedCycle H)
  have hGS : G ∈ S := mem_filter.mpr ⟨mem_univ G, hG⟩
  obtain ⟨M, hMS, hM_max⟩ :=
    S.exists_max_image (fun H : SimpleGraph V ↦ H.adjSpectralRadius) ⟨G, hGS⟩
  have hM_max' : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDoublyChordedCycle H → @adjSpectralRadius V _ H dH ≤ M.adjSpectralRadius :=
    fun H dH hH ↦
      (adjSpectralRadius_congr dH _).trans_le (hM_max H (mem_filter.mpr ⟨mem_univ H, hH⟩))
  have hM_spec : dccSpectralBound (Fintype.card V) ≤ M.adjSpectralRadius := by
    let e : (Σ i : Fin 3, Fin (![1, 1, Fintype.card V - 2] i)) ≃ V :=
      (Fintype.equivFinOfCardEq (card_graphK11_vertex (by omega))).trans (Fintype.equivFin V).symm
    let K : SimpleGraph V := (graphK11 (Fintype.card V)).map e.toEmbedding
    have hK_iso : K ≃g graphK11 (Fintype.card V) := (Iso.map e (graphK11 (Fintype.card V))).symm
    rw [← show K.adjSpectralRadius = dccSpectralBound (Fintype.card V) by
      rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ hK_iso,
        adjSpectralRadius_graphK11 (by omega)]]
    exact hM_max' K inferInstance fun h ↦
      not_hasDoublyChordedCycle_graphK11 _ ((Iso.hasDoublyChordedCycle_iff hK_iso).mp h)
  obtain ⟨isoM⟩ := @iso_graphK11_of_max_five_le V _ M inferInstance h5_le
    (mem_filter.mp hMS).2 hM_max' hM_spec
  have hM_eq : M.adjSpectralRadius = dccSpectralBound (Fintype.card V) := by
    rw [@Iso.adjSpectralRadius_eq _ _ _ _ _ _ inferInstance _ isoM,
      adjSpectralRadius_graphK11 (by omega)]
  have hGM : G.adjSpectralRadius ≤ M.adjSpectralRadius :=
    (adjSpectralRadius_congr _ (Classical.decRel G.Adj)).trans_le (hM_max G hGS)
  refine ⟨hGM.trans_eq hM_eq, fun heq ↦ iso_graphK11_of_max_five_le h5_le hG
    (fun H dH hH ↦ (hM_max' H dH hH).trans_eq (hM_eq.trans heq.symm)) heq.ge,
    fun ⟨iso⟩ ↦ by rw [iso.adjSpectralRadius_eq, adjSpectralRadius_graphK11 (by omega)]⟩

/-- Joint non-vacuity witness for Theorem 1.1 at `n = 5`: `graphK11 5` ($K_{1, 1, 3}$) is a
5-vertex connected graph containing no doubly chorded cycle and attaining equality
`G.adjSpectralRadius = dccSpectralBound 5`. -/
theorem exists_not_hasDoublyChordedCycle_eq_dccSpectralBound :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 5 ∧ G.Connected ∧ ¬ HasDoublyChordedCycle G ∧
        G.adjSpectralRadius = dccSpectralBound (Fintype.card V) ∧
        Nonempty (G ≃g graphK11 (Fintype.card V)) := by
  have hcard : Fintype.card (Σ i : Fin 3, Fin (![1, 1, 5 - 2] i)) = 5 :=
    card_graphK11_vertex (by omega)
  refine ⟨Σ i : Fin 3, Fin (![1, 1, 5 - 2] i), inferInstance, graphK11 5, inferInstance,
    hcard, connected_graphK11 5, not_hasDoublyChordedCycle_graphK11 5,
    by rw [hcard, adjSpectralRadius_graphK11 (by omega)], by rw [hcard]; exact ⟨Iso.refl⟩⟩

end Papers.arxiv_2406_17820

end
