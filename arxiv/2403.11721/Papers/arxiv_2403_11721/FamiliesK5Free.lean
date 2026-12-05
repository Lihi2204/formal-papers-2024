module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Grzelec, Tomáš Madaras, Alfréd
   Onderko, "On uniqueness of packing of three copies of 2-factors", arXiv:2403.11721,
   https://arxiv.org/abs/2403.11721v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11721.K5FreeSubdivision

import Mathlib.Tactic.FinCases

/-!
# K5-Free Three-Packings for Five 2-Factor Families

This module formalizes the `K₅`-free constructions from Section 4 (`main.tex:286-374`, Figures
`figa`–`figf`) of `arXiv:2403.11721`, constructing `K₅`-free three-copy packings for `C₃ ∪ C_x`,
`C₄ ∪ C_x`, `C₅ ∪ C_x`, `C₆ ∪ C_x`, and `2C₃ ∪ C_x` (`x ≥ 11`).

## Main declarations

- `Papers.arxiv_2403_11721.exists_k5Free_threePacking_C3_Cx`,
  `Papers.arxiv_2403_11721.exists_k5Free_threePacking_C4_Cx`,
  `Papers.arxiv_2403_11721.exists_k5Free_threePacking_C5_Cx`,
  `Papers.arxiv_2403_11721.exists_k5Free_threePacking_C6_Cx` (`main.tex:286-336`).
- `Papers.arxiv_2403_11721.exists_k5Free_threePacking_two_C3_Cx` (`main.tex:344-374`).

## Source correspondence

- `main.tex:286-336` (`figa`, `figb`, `fige`, `figf`): `exists_k5Free_threePacking_C3_Cx`,
  `exists_k5Free_threePacking_C4_Cx`, `exists_k5Free_threePacking_C5_Cx`,
  `exists_k5Free_threePacking_C6_Cx`.
- `main.tex:344-374` (`figc`, `figd`): `exists_k5Free_threePacking_two_C3_Cx`.

## Formalization Notes

Four discrepancies in `arXiv:2403.11721v1` (`main.tex`) are repaired here:
- `main.tex:295`: `v₃ (a_i)_{i=1}^t v₉` corrected to `v₃ (a_i)_{i=1}^t v₄` (matching `figb`).
- `main.tex:313`: `H - a₁` is not 3-degenerate for `t ≥ 3`; proved via periodic 4-coloring.
- `main.tex:356` (`figd`): blue paths repaired to `v₃ (a_i b_i)_{i=1}^t v₁₀` and
  `v₉ (d_i c_i)_{i=1}^t v₄` so no removed edges are reused.
- `main.tex:373`: absent red edge `v₉ v₁₇` replaced by `v₁₂ v₁₇`.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset
universe u

section CycleListMachinery

private lemma cycleGraph_adj_iff_mod {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    (SimpleGraph.cycleGraph m).Adj a b ↔
      ((a.val + 1) % m = b.val ∨ (b.val + 1) % m = a.val) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hlt : ∀ x y : Fin (k + 3),
      (y - x).val = 1 ↔ (x.val + 1) % (k + 3) = y.val := fun x y ↦ by
    have ho : (1 : Fin (k + 3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < k + 3)
    have h1 : (y - x).val = 1 ↔ y = x + 1 := ⟨fun h ↦ (eq_add_of_sub_eq
      (Fin.ext (h.trans ho.symm))).trans (add_comm _ _), fun h ↦ by subst h; simp⟩
    rw [h1, Fin.ext_iff, Fin.val_add, ho, eq_comm]
  rw [hlt a b, hlt b a, or_comm]

private def cycleAdj {V : Type*} (L : List V) (u v : V) : Prop :=
  ∃ (k : ℕ) (hk : k < L.length),
    let hnxt : (k + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    (u = L[k] ∧ v = L[(k + 1) % L.length]'hnxt) ∨ (v = L[k] ∧ u = L[(k + 1) % L.length]'hnxt)

private lemma cycleAdj_symm {V : Type*} {L : List V} {u v : V} (h : cycleAdj L u v) :
    cycleAdj L v u := let ⟨k, hk, h'⟩ := h; ⟨k, hk, h'.symm⟩

private lemma cycleAdj_mem_left {V : Type*} {L : List V} {u v : V} (h : cycleAdj L u v) :
    u ∈ L := by obtain ⟨k, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := h <;> exact List.getElem_mem _

private def cyclesGraph {V : Type*} (cs : List (List V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ L ∈ cs, cycleAdj L u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨L, hL, h'⟩ := h.2; ⟨L, hL, cycleAdj_symm h'⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma cycleAdj_nodup_iff {V : Type*} {L : List V} (hnd : L.Nodup) (hm : 3 ≤ L.length)
    (k₁ k₂ : Fin L.length) :
    L[k₁] ≠ L[k₂] ∧ cycleAdj L L[k₁] L[k₂] ↔ (SimpleGraph.cycleGraph L.length).Adj k₁ k₂ := by
  rw [cycleGraph_adj_iff_mod hm]; constructor
  · rintro ⟨_, k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      [exact Or.inl ((hnd.getElem_inj_iff.mp h1) ▸ (hnd.getElem_inj_iff.mp h2).symm);
       exact Or.inr ((hnd.getElem_inj_iff.mp h1) ▸ (hnd.getElem_inj_iff.mp h2).symm)]
  · intro h
    have hne : ∀ a b : Fin L.length, (a.val + 1) % L.length = b.val → a.val ≠ b.val := by
      intro a b hab
      rcases Nat.lt_or_eq_of_le (show a.val + 1 ≤ L.length from a.isLt) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at hab; omega
      · rw [h2, Nat.mod_self] at hab; omega
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hk := hnd.getElem_inj_iff.mp heq
      rcases h with h1 | h1 <;> [exact hne k₁ k₂ h1 hk; exact hne k₂ k₁ h1 hk.symm]
    · rcases h with h1 | h1 <;> [exact ⟨k₁.val, k₁.isLt, Or.inl ⟨rfl, by simp only [h1]; rfl⟩⟩;
        exact ⟨k₂.val, k₂.isLt, Or.inr ⟨rfl, by simp only [h1]; rfl⟩⟩]

private def evalVertex {V : Type*} : (cs : List (List V)) → TwoFactorVertex (cs.map List.length) → V
  | [], e => e.elim | L :: _, Sum.inl k => L[k] | _ :: ls, Sum.inr x => evalVertex ls x

private lemma evalVertex_mem {V : Type*} :
    ∀ (cs : List (List V)) (x : TwoFactorVertex (cs.map List.length)),
      evalVertex cs x ∈ cs.flatten
  | [], e => e.elim
  | L :: _, Sum.inl k => List.mem_flatten.mpr ⟨L, by simp, List.getElem_mem k.isLt⟩
  | _ :: ls, Sum.inr x => let ⟨M, hM, hxM⟩ := List.mem_flatten.mp (evalVertex_mem ls x)
      List.mem_flatten.mpr ⟨M, by simp [hM], hxM⟩

private lemma evalVertex_inj {V : Type*} :
    ∀ (cs : List (List V)), cs.flatten.Nodup → Function.Injective (evalVertex cs)
  | [], _ => fun e _ ↦ e.elim
  | L :: ls, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd; obtain ⟨hL, hls, hdisj⟩ := hnd
    rintro (k₁ | x₁) (k₂ | x₂) heq
    · exact congrArg Sum.inl (Fin.ext (hL.getElem_inj_iff.mp heq))
    · exact absurd heq (hdisj _ (List.getElem_mem k₁.isLt) _ (evalVertex_mem ls x₂))
    · exact absurd heq.symm (hdisj _ (List.getElem_mem k₂.isLt) _ (evalVertex_mem ls x₁))
    · exact congrArg Sum.inr (evalVertex_inj ls hls heq)

private lemma evalVertex_adj {V : Type*} :
    ∀ (cs : List (List V)), cs.flatten.Nodup → (∀ L ∈ cs, 3 ≤ L.length) →
      ∀ x y, (cyclesGraph cs).Adj (evalVertex cs x) (evalVertex cs y) ↔
        (twoFactor (cs.map List.length)).Adj x y
  | [], _, _, e, _ => e.elim
  | L :: ls, hnd, hlen, x, y => by
    have hnd' := hnd; rw [List.flatten_cons, List.nodup_append] at hnd'
    obtain ⟨hL, hls, hdisj⟩ := hnd'
    have ih := evalVertex_adj ls hls (fun M hM ↦ hlen M (by simp [hM]))
    have hcross : ∀ (k : Fin L.length) (z : TwoFactorVertex (ls.map List.length)),
        ¬ (cyclesGraph (L :: ls)).Adj L[k] (evalVertex ls z) := by
      rintro k z ⟨_, M, hM, hc⟩; rcases List.mem_cons.mp hM with rfl | hM
      · exact hdisj _ (cycleAdj_mem_left (cycleAdj_symm hc)) _ (evalVertex_mem ls z) rfl
      · exact hdisj _ (List.getElem_mem k.isLt) _
          (List.mem_flatten.mpr ⟨M, hM, cycleAdj_mem_left hc⟩) rfl
    rcases x with k₁ | x₁ <;> rcases y with k₂ | y₁
    · change (_ ∧ ∃ M ∈ L :: ls, _) ↔
        (SimpleGraph.cycleGraph L.length ⊕g twoFactor (ls.map List.length)).Adj
          (Sum.inl k₁) (Sum.inl k₂)
      rw [sum_adj_inl, ← cycleAdj_nodup_iff hL (hlen L (by simp))]
      refine ⟨fun ⟨hne, M, hM, hc⟩ ↦ ?_, fun ⟨hne, hc⟩ ↦ ⟨hne, L, by simp, hc⟩⟩
      rcases List.mem_cons.mp hM with rfl | hM
      · exact ⟨hne, hc⟩
      · exact absurd rfl (hdisj _ (List.getElem_mem k₁.isLt) _
          (List.mem_flatten.mpr ⟨M, hM, cycleAdj_mem_left hc⟩))
    · change (cyclesGraph (L :: ls)).Adj L[k₁] (evalVertex ls y₁) ↔
        (SimpleGraph.cycleGraph L.length ⊕g twoFactor (ls.map List.length)).Adj
          (Sum.inl k₁) (Sum.inr y₁)
      simp only [sum_adj, iff_false]; exact hcross k₁ y₁
    · change (cyclesGraph (L :: ls)).Adj (evalVertex ls x₁) L[k₂] ↔
        (SimpleGraph.cycleGraph L.length ⊕g twoFactor (ls.map List.length)).Adj
          (Sum.inr x₁) (Sum.inl k₂)
      simp only [sum_adj, iff_false]; exact fun h ↦ hcross k₂ x₁ h.symm
    · change (cyclesGraph (L :: ls)).Adj (evalVertex ls x₁) (evalVertex ls y₁) ↔
        (SimpleGraph.cycleGraph L.length ⊕g twoFactor (ls.map List.length)).Adj
          (Sum.inr x₁) (Sum.inr y₁)
      rw [sum_adj_inr, ← ih x₁ y₁]
      refine ⟨fun ⟨hne, M, hM, hc⟩ ↦ ?_, fun ⟨hne, M, hM, hc⟩ ↦ ⟨hne, M, by simp [hM], hc⟩⟩
      rcases List.mem_cons.mp hM with rfl | hM
      · exact absurd rfl (hdisj _ (cycleAdj_mem_left hc) _ (evalVertex_mem ls x₁))
      · exact ⟨hne, M, hM, hc⟩

private noncomputable def isoTwoFactorCyclesGraph {V : Type*} [Fintype V]
    (cs : List (List V)) (hnd : cs.flatten.Nodup)
    (hcard : cs.flatten.length = Fintype.card V) (hlen : ∀ L ∈ cs, 3 ≤ L.length) :
    twoFactor (cs.map List.length) ≃g cyclesGraph cs where
  toEquiv := Equiv.ofBijective (evalVertex cs) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨evalVertex_inj cs hnd, by rw [card_twoFactorVertex, ← List.length_flatten, hcard]⟩)
  map_rel_iff' {x y} := evalVertex_adj cs hnd hlen x y

private noncomputable def isoTwoFactorPair {V : Type*} [Fintype V] {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (t big : List V) (ht : t.length = a) (hbig : big.length = b)
    (hnd : [t, big].flatten.Nodup) (hcard : [t, big].flatten.length = Fintype.card V) :
    twoFactor [a, b] ≃g cyclesGraph [t, big] :=
  match a, b, ht, hbig with
  | _, _, rfl, rfl => isoTwoFactorCyclesGraph [t, big] hnd hcard (by simp [ha, hb])

private lemma isoTwoFactorPair_inl {V : Type*} [Fintype V] {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (t big : List V) (ht : t.length = a) (hbig : big.length = b)
    (hnd : [t, big].flatten.Nodup) (hcard : [t, big].flatten.length = Fintype.card V) (k : Fin a) :
    isoTwoFactorPair ha hb t big ht hbig hnd hcard (Sum.inl k) = t[k.val]'(ht ▸ k.isLt) := by
  subst ht; subst hbig; rfl

private lemma isoTwoFactorPair_end_inl {V : Type*} [Fintype V] {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (t big : List V) (ht : t.length = a) (hbig : big.length = b)
    (hnd : [t, big].flatten.Nodup) (hcard : [t, big].flatten.length = Fintype.card V)
    (x : TwoFactorVertex [a]) :
    isoTwoFactorPair ha hb t big ht hbig hnd hcard ((twoFactorEndIso [a] b).symm (Sum.inl x)) ∈
      [t].flatten := by
  subst ht; subst hbig
  rcases x with k | e <;>
    [exact List.mem_flatten.mpr ⟨t, by simp, List.getElem_mem k.isLt⟩; exact e.elim]

private noncomputable def isoTwoFactorTriple {V : Type*} [Fintype V]
    {a₁ a₂ b : ℕ} (ha₁ : 3 ≤ a₁) (ha₂ : 3 ≤ a₂) (hb : 3 ≤ b) (t₁ t₂ big : List V)
    (ht₁ : t₁.length = a₁) (ht₂ : t₂.length = a₂) (hbig : big.length = b)
    (hnd : [t₁, t₂, big].flatten.Nodup) (hcard : [t₁, t₂, big].flatten.length = Fintype.card V) :
    twoFactor [a₁, a₂, b] ≃g cyclesGraph [t₁, t₂, big] :=
  match a₁, a₂, b, ht₁, ht₂, hbig with
  | _, _, _, rfl, rfl, rfl =>
      isoTwoFactorCyclesGraph [t₁, t₂, big] hnd hcard (by simp [ha₁, ha₂, hb])

private lemma isoTwoFactorTriple_end_inl {V : Type*} [Fintype V]
    {a₁ a₂ b : ℕ} (ha₁ : 3 ≤ a₁) (ha₂ : 3 ≤ a₂) (hb : 3 ≤ b) (t₁ t₂ big : List V)
    (ht₁ : t₁.length = a₁) (ht₂ : t₂.length = a₂) (hbig : big.length = b)
    (hnd : [t₁, t₂, big].flatten.Nodup) (hcard : [t₁, t₂, big].flatten.length = Fintype.card V)
    (x : TwoFactorVertex [a₁, a₂]) :
    isoTwoFactorTriple ha₁ ha₂ hb t₁ t₂ big ht₁ ht₂ hbig hnd hcard
      ((twoFactorEndIso [a₁, a₂] b).symm (Sum.inl x)) ∈ [t₁, t₂].flatten := by
  subst ht₁; subst ht₂; subst hbig
  rcases x with k | k | e
  · exact List.mem_flatten.mpr ⟨t₁, by simp, List.getElem_mem k.isLt⟩
  · exact List.mem_flatten.mpr ⟨t₂, by simp, List.getElem_mem k.isLt⟩
  · exact e.elim

private def adjPairs {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest) | _ => []

private def cycPs {α : Type*} (L : List α) : List (α × α) :=
  match L, L.getLast? with | a :: _, some b => (b, a) :: adjPairs L | _, _ => []

private lemma mem_adjPairs_map {α β : Type*} (f : α → β) :
    ∀ {L : List α} {u v : α}, (u, v) ∈ adjPairs L → (f u, f v) ∈ adjPairs (L.map f)
  | _ :: _ :: _, _, _, h => by
    rcases List.mem_cons.mp h with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; simp [adjPairs]
    · exact List.mem_cons_of_mem _ (mem_adjPairs_map f h1)

private lemma mem_adjPairs_append {α : Type*} :
    ∀ {L₁ L₂ : List α} {x : α × α}, x ∈ adjPairs L₁ ∨ x ∈ adjPairs L₂ → x ∈ adjPairs (L₁ ++ L₂)
  | [], _, _, h => h.resolve_left (by simp [adjPairs])
  | [a], [], _, h => by simp [adjPairs] at h
  | [a], b :: _, _, h => by
    rcases h with h1 | h2; · simp [adjPairs] at h1
    · exact List.mem_cons_of_mem _ h2
  | a :: b :: r, L₂, x, h => by
    rcases h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_adjPairs_append (Or.inl h1'))
    · exact List.mem_cons_of_mem _ (mem_adjPairs_append (L₁ := b :: r) (Or.inr h2))

private lemma mem_adjPairs_flatten {α : Type*} :
    ∀ {segs : List (List α)} {s : List α} {x : α × α},
      s ∈ segs → x ∈ adjPairs s → x ∈ adjPairs segs.flatten
  | _ :: _, _, _, hs, hx => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact mem_adjPairs_append (Or.inl hx)
    · exact mem_adjPairs_append (Or.inr (mem_adjPairs_flatten hs' hx))

private lemma mem_cycPs_of_adjPairs {α : Type*} :
    ∀ {L : List α} {x : α × α}, x ∈ adjPairs L → x ∈ cycPs L
  | [], _, h => by simp [adjPairs] at h
  | a :: r, x, h => by
    have hb : (a :: r).getLast? = some ((a :: r).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    dsimp only [cycPs]; rw [hb]; exact List.mem_cons_of_mem _ h

private lemma mem_cycPs_of_ends {α : Type*} {L : List α} {u v : α}
    (hh : L.head? = some v) (hl : L.getLast? = some u) : (u, v) ∈ cycPs L := by
  cases L with | nil => simp at hh | cons a r =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    simp only [cycPs, hl, List.mem_cons, true_or]

private lemma adjPairs_getElem {V : Type*} :
    ∀ {L : List V} {u v : V}, (u, v) ∈ adjPairs L →
      ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = u ∧ L[k + 1] = v
  | _ :: _ :: _, _, _, h => by
    rcases List.mem_cons.mp h with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨0, by simp, rfl, rfl⟩
    · obtain ⟨k, hk, h1, h2⟩ := adjPairs_getElem h1; exact ⟨k + 1, by simp at hk ⊢; omega, h1, h2⟩

private lemma lastCycleEdge_of_adj {V : Type*} {B : List ℕ} (ts : List (List V)) (big : List V)
    (hnd : (ts ++ [big]).flatten.Nodup)
    (φ : twoFactor (B ++ [big.length]) ≃g cyclesGraph (ts ++ [big]))
    (hφ_inl : ∀ x, φ ((twoFactorEndIso B big.length).symm (Sum.inl x)) ∈ ts.flatten)
    {u v : V} (hadj : (cyclesGraph (ts ++ [big])).Adj u v) (hu : u ∈ big) (hv : v ∈ big) :
    ∃ a b : Fin big.length, (SimpleGraph.cycleGraph big.length).Adj a b ∧
      u = φ ((twoFactorEndIso B big.length).symm (Sum.inr a)) ∧
      v = φ ((twoFactorEndIso B big.length).symm (Sum.inr b)) := by
  have hdisj : ∀ a ∈ ts.flatten, ∀ b ∈ big, a ≠ b := by
    rw [List.flatten_append, List.flatten_singleton, List.nodup_append] at hnd; exact hnd.2.2
  have hnot : ∀ w ∈ big, ∀ x, twoFactorEndIso B big.length (φ.symm w) ≠ Sum.inl x := fun w hw x h ↦
    hdisj _ (hφ_inl x) _ hw (by
      have h1 := congrArg (fun z ↦ φ ((twoFactorEndIso B big.length).symm z)) h
      simpa only [RelIso.apply_symm_apply, RelIso.symm_apply_apply] using h1.symm)
  rcases ha : twoFactorEndIso B big.length (φ.symm u) with x | a
  · exact (hnot u hu x ha).elim
  · rcases hb : twoFactorEndIso B big.length (φ.symm v) with y | b
    · exact (hnot v hv y hb).elim
    · refine ⟨a, b, ?_, ?_, ?_⟩
      · have h2 := φ.symm.map_rel_iff.mpr hadj
        rw [← (twoFactorEndIso B big.length).map_rel_iff] at h2
        change (twoFactor B ⊕g SimpleGraph.cycleGraph big.length).Adj _ _ at h2
        rw [ha, hb] at h2; exact h2
      · simpa using congrArg (fun z ↦ φ ((twoFactorEndIso B big.length).symm z)) ha
      · simpa using congrArg (fun z ↦ φ ((twoFactorEndIso B big.length).symm z)) hb

private lemma mem_cycPs_elim {α : Type*} :
    ∀ {L : List α} (hne : L ≠ []) {x : α × α}, x ∈ cycPs L →
      x = (L.getLast hne, L.head hne) ∨ x ∈ adjPairs L
  | x :: xs, _, _, h => by
    have hb : (x :: xs).getLast? = some ((x :: xs).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    dsimp only [cycPs] at h; rw [hb] at h; exact List.mem_cons.mp h

private lemma lastCycleEdge_of_mem_cycPs {V : Type*} {B : List ℕ} (ts : List (List V))
    (big : List V) (hnd : (ts ++ [big]).flatten.Nodup) (h3 : 3 ≤ big.length)
    (φ : twoFactor (B ++ [big.length]) ≃g cyclesGraph (ts ++ [big]))
    (hφ_inl : ∀ x, φ ((twoFactorEndIso B big.length).symm (Sum.inl x)) ∈ ts.flatten)
    {u v : V} (hmem : (u, v) ∈ cycPs big) :
    ∃ a b : Fin big.length, (SimpleGraph.cycleGraph big.length).Adj a b ∧
      u = φ ((twoFactorEndIso B big.length).symm (Sum.inr a)) ∧
      v = φ ((twoFactorEndIso B big.length).symm (Sum.inr b)) := by
  have hbig_nd : big.Nodup := by
    rw [List.flatten_append, List.flatten_singleton, List.nodup_append] at hnd; exact hnd.2.1
  have hne : big ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hca : u ∈ big ∧ v ∈ big ∧ cycleAdj big u v := by
    rcases mem_cycPs_elim hne hmem with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      refine ⟨List.getLast_mem hne, List.head_mem hne, big.length - 1, by omega, Or.inl ⟨?_, ?_⟩⟩
      · exact List.getLast_eq_getElem hne
      · simp only [show big.length - 1 + 1 = big.length by omega, Nat.mod_self]
        exact List.head_eq_getElem hne
    · obtain ⟨k, hk, h1', h2'⟩ := adjPairs_getElem h1
      refine ⟨h1' ▸ List.getElem_mem _, h2' ▸ List.getElem_mem _, k, by omega,
        Or.inl ⟨h1'.symm, ?_⟩⟩
      simpa [Nat.mod_eq_of_lt hk] using h2'.symm
  rcases hca with ⟨hu, hv, k, hk, hpair⟩
  have hnxt : k ≠ (k + 1) % big.length := by
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [← heq, Nat.mod_self]; omega
  have huv : u ≠ v := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbig_nd.getElem_inj_iff.ne.mpr hnxt
    · exact (hbig_nd.getElem_inj_iff.ne.mpr hnxt).symm
  exact lastCycleEdge_of_adj ts big hnd φ hφ_inl ⟨huv, big, by simp, k, hk, hpair⟩ hu hv

private def PathPairs {V : Type*} (P : V → V → Prop) : List V → Prop
  | [] => True | [_] => True | x :: y :: rest => P x y ∧ PathPairs P (y :: rest)

private lemma pathPairs_append {V : Type*} {P : V → V → Prop} :
    ∀ {L₁ L₂ : List V}, PathPairs P L₁ → PathPairs P L₂ →
      (∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, P a b) → PathPairs P (L₁ ++ L₂)
  | [], _, _, h₂, _ => h₂ | [_], [], h₁, _, _ => by simpa using h₁
  | [_], _ :: _, _, h₂, hlink => ⟨hlink _ (by simp) _ (by simp), h₂⟩
  | _ :: _ :: _, _, ⟨hxy, hrest⟩, h₂, hlink =>
      ⟨hxy, pathPairs_append hrest h₂ (by simpa using hlink)⟩

private lemma pathPairs_reverse {V : Type*} {P : V → V → Prop}
    (hsymm : ∀ u v, P u v → P v u) : ∀ {L : List V}, PathPairs P L → PathPairs P L.reverse
  | [], _ => trivial | [_], _ => trivial
  | x :: y :: rest, ⟨hxy, hrest⟩ => by
    rw [List.reverse_cons]
    refine pathPairs_append (pathPairs_reverse hsymm hrest) trivial fun a ha b hb ↦ ?_
    rw [List.getLast?_reverse, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha hb; exact hsymm x y hxy

private lemma pathPairs_getElem_succ {V : Type*} {P : V → V → Prop} :
    ∀ {L : List V}, PathPairs P L → ∀ (k : ℕ) (hk : k + 1 < L.length), P L[k] L[k + 1]
  | [], _, _, hk => by simp at hk | [_], _, _, hk => by simp at hk
  | _ :: _ :: _, ⟨hxy, _⟩, 0, _ => hxy
  | _ :: _ :: _, ⟨_, hrest⟩, k + 1, hk =>
      pathPairs_getElem_succ hrest k (by simp at hk ⊢; omega)

private lemma pathPairs_of_forall_getElem {V : Type*} {P : V → V → Prop} :
    ∀ (L : List V), (∀ m (hm : m + 1 < L.length), P L[m] L[m + 1]) → PathPairs P L
  | [], _ => trivial | [_], _ => trivial
  | _ :: y :: rest, h => ⟨h 0 (by simp),
      pathPairs_of_forall_getElem (y :: rest) fun m hm ↦ h (m + 1) (by simpa using hm)⟩

private lemma pathPairs_cycleAdj {V : Type*} {P : V → V → Prop}
    (hsymm : ∀ u v, P u v → P v u) {L : List V} (hP : PathPairs P L)
    (hwrap : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, P a b) {u v : V} (h : cycleAdj L u v) : P u v := by
  obtain ⟨k, hk_lt, h⟩ := h
  have hmodlt : (k + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)
  have hstep : P L[k] (L[(k + 1) % L.length]'hmodlt) := by
    by_cases hk : k + 1 < L.length
    · simp only [Nat.mod_eq_of_lt hk]; exact pathPairs_getElem_succ hP k hk
    · have hk' : k + 1 = L.length := by omega
      have hne : L ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hk_lt)
      have h1 : L.getLast? = some L[k] := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; congr 2; omega
      have h2 : L.head? = some L[0] := by
        cases L with | nil => exact (hne rfl).elim | cons _ _ => rfl
      simp only [hk', Nat.mod_self]; exact hwrap _ h1 _ h2
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hstep; exact hsymm _ _ hstep]

private def hasUndirPair {α : Type*} [DecidableEq α] (ps : List (α × α)) (x y : α) : Bool :=
  ps.any fun p ↦ (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)
private lemma hasUndirPair_symm {α : Type*} [DecidableEq α] (ps : List (α × α)) (x y : α) :
    hasUndirPair ps x y = hasUndirPair ps y x := by simp [hasUndirPair, or_comm]
private lemma disjoint_hasUndirPair_of_all {α : Type*} [DecidableEq α]
    (ps qs : List (α × α)) (h : (ps.all fun p ↦ !hasUndirPair qs p.1 p.2) = true) :
    ∀ x y : α, ¬ (hasUndirPair ps x y = true ∧ hasUndirPair qs x y = true) := by
  intro x y ⟨hx, hy⟩
  simp only [hasUndirPair, List.any_eq_true, Bool.decide_or, Bool.decide_and,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨p, hp, hxy⟩ := hx
  have hq : hasUndirPair qs p.1 p.2 = false := by simpa using List.all_eq_true.mp h p hp
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hq] at hy
  · rw [hasUndirPair_symm] at hy; simp [hq] at hy

private def pathPairsBool {α : Type*} (f : α → α → Bool) : List α → Bool
  | [] => true | [_] => true | x :: y :: rest => f x y && pathPairsBool f (y :: rest)
private lemma pathPairsBool_iff {α : Type*} (f : α → α → Bool) :
    ∀ (L : List α), pathPairsBool f L = true ↔ PathPairs (fun x y ↦ f x y = true) L
  | [] => by simp [pathPairsBool, PathPairs] | [_] => by simp [pathPairsBool, PathPairs]
  | _ :: y :: rest => by simp [pathPairsBool, PathPairs, pathPairsBool_iff f (y :: rest)]

private def cyclePairsBool {α : Type*} (f : α → α → Bool) (L : List α) : Bool :=
  pathPairsBool f L && match L.getLast?, L.head? with | some a, some b => f a b | _, _ => true
private lemma cyclePairsBool_spec {α : Type*} {f : α → α → Bool} {L : List α}
    (h : cyclePairsBool f L = true) :
    PathPairs (fun a b ↦ f a b = true) L ∧ ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, f a b = true := by
  simp only [cyclePairsBool, Bool.and_eq_true] at h
  refine ⟨(pathPairsBool_iff f L).mp h.1, fun a ha b hb ↦ ?_⟩
  have h2 := h.2; rw [Option.mem_def.mp ha, Option.mem_def.mp hb] at h2; exact h2

private lemma packing_of_baseCycles {N : ℕ} (cs : Fin 3 → List (List (Fin N)))
    (ps : Fin 3 → List (Fin N × Fin N)) (col : Fin N → Fin 4)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ((ps i).all fun p ↦ !hasUndirPair (ps j) p.1 p.2) = true)
    (hvalid : ∀ i : Fin 3, (cs i).all
      (cyclePairsBool fun a b ↦ hasUndirPair (ps i) a b && decide (col a ≠ col b)) = true) :
    Pairwise (fun i j ↦ Disjoint (cyclesGraph (cs i)) (cyclesGraph (cs j))) ∧
    (packingGraph (fun i ↦ cyclesGraph (cs i))).CliqueFree 5 := by
  have hedge : ∀ i : Fin 3, ∀ u v : Fin N, (cyclesGraph (cs i)).Adj u v →
      hasUndirPair (ps i) u v = true ∧ col u ≠ col v := fun i u v ⟨_, L, hL, hc⟩ ↦ by
    obtain ⟨hp1, hp2⟩ := cyclePairsBool_spec (List.all_eq_true.mp (hvalid i) L hL)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1 hp2
    exact pathPairs_cycleAdj
      (fun a b ⟨hp, h⟩ ↦ ⟨(hasUndirPair_symm (ps i) a b) ▸ hp, h.symm⟩) hp1 hp2 hc
  refine ⟨fun i j hij ↦ SimpleGraph.disjoint_left.mpr fun u v hi hj ↦
    disjoint_hasUndirPair_of_all (ps i) (ps j) (hdisj i j hij) u v
      ⟨(hedge i u v hi).1, (hedge j u v hj).1⟩, SimpleGraph.Colorable.cliqueFree
    ⟨SimpleGraph.Coloring.mk col fun {u v} h ↦ by
      rw [packingGraph_adj] at h; obtain ⟨i, hi⟩ := h; exact (hedge i u v hi).2⟩ (by decide)⟩

private def proj4 {N t : ℕ} : Fin N ⊕ (Fin 4 × Fin t) → Fin N ⊕ Fin 4
  | Sum.inl a => Sum.inl a | Sum.inr (k, _) => Sum.inr k
private def newCol0 (k : Fin 4) : Fin 4 := if k = 0 ∨ k = 3 then 0 else 2
private def newCol1 (k : Fin 4) : Fin 4 := if k = 0 ∨ k = 3 then 1 else 3
private def figCol {N t : ℕ} (oldCol : Fin N → Fin 4) : Fin N ⊕ (Fin 4 × Fin t) → Fin 4
  | Sum.inl a => oldCol a
  | Sum.inr (k, i) => if k = 0 ∨ k = 3 then ⟨i.val % 2, by omega⟩ else ⟨2 + i.val % 2, by omega⟩

private lemma figCol_zero {N t : ℕ} (ht : 0 < t) (oldCol : Fin N → Fin 4) (k : Fin 4) :
    figCol oldCol (Sum.inr (k, ⟨0, ht⟩) : Fin N ⊕ (Fin 4 × Fin t)) = newCol0 k := by
  dsimp only [figCol, newCol0]; split_ifs <;> rfl
private lemma figCol_last {N t : ℕ} (ht : 0 < t) (oldCol : Fin N → Fin 4) (k : Fin 4) :
    figCol oldCol (Sum.inr (k, ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩) : Fin N ⊕ (Fin 4 × Fin t)) =
      if t % 2 = 0 then newCol1 k else newCol0 k := by
  dsimp only [figCol, newCol0, newCol1]
  by_cases he : t % 2 = 0
  · have hm : (t - 1) % 2 = 1 := by omega
    split_ifs <;> simp [hm]
  · have hm : (t - 1) % 2 = 0 := by omega
    split_ifs <;> simp [hm]

private def validExtEdge {N t : ℕ} (ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4)))
    (oldCol : Fin N → Fin 4) (u v : Fin N ⊕ (Fin 4 × Fin t)) : Prop :=
  hasUndirPair ps (proj4 u) (proj4 v) = true ∧ figCol oldCol u ≠ figCol oldCol v
private lemma validExtEdge_symm {N t : ℕ} (ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4)))
    (oldCol : Fin N → Fin 4) (u v : Fin N ⊕ (Fin 4 × Fin t)) :
    validExtEdge ps oldCol u v → validExtEdge ps oldCol v u := fun ⟨hp, hc⟩ ↦
  ⟨(hasUndirPair_symm ps (proj4 u) (proj4 v)) ▸ hp, hc.symm⟩

private def singlePath (N t : ℕ) (k : Fin 4) : List (Fin N ⊕ (Fin 4 × Fin t)) :=
  (List.finRange t).map fun i ↦ Sum.inr (k, i)
private def pairPath (N t : ℕ) (k₁ k₂ : Fin 4) : List (Fin N ⊕ (Fin 4 × Fin t)) :=
  (List.finRange t).flatMap fun i ↦ [Sum.inr (k₁, i), Sum.inr (k₂, i)]
private lemma singlePath_length (N t : ℕ) (k : Fin 4) : (singlePath N t k).length = t := by
  simp [singlePath]
private lemma pairPath_length (N t : ℕ) (k₁ k₂ : Fin 4) : (pairPath N t k₁ k₂).length = 2 * t := by
  simp [pairPath, List.length_flatMap, Nat.mul_comm]

private lemma finRange_succ_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [⟨m, Nat.lt_succ_self m⟩] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  by_cases hm : i < m
  · rw [List.getElem_append_left (by simp [hm]), List.getElem_map, List.getElem_finRange]; simp
  · have him : i = m := by simp at hi; omega
    subst him; rw [List.getElem_append_right (by simp)]; simp

private lemma head?_singlePath {N t : ℕ} (ht : 0 < t) (k : Fin 4) :
    (singlePath N t k).head? = some (Sum.inr (k, ⟨0, ht⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'; simp [singlePath, List.finRange_succ]
private lemma getLast?_singlePath {N t : ℕ} (ht : 0 < t) (k : Fin 4) :
    (singlePath N t k).getLast? = some (Sum.inr (k, ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'; simp [singlePath, finRange_succ_last]
private lemma head?_pairPath {N t : ℕ} (ht : 0 < t) (k₁ k₂ : Fin 4) :
    (pairPath N t k₁ k₂).head? = some (Sum.inr (k₁, ⟨0, ht⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'; simp [pairPath, List.finRange_succ]
private lemma getLast?_pairPath {N t : ℕ} (ht : 0 < t) (k₁ k₂ : Fin 4) :
    (pairPath N t k₁ k₂).getLast? = some (Sum.inr (k₂, ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'; simp [pairPath, finRange_succ_last]

private def lefts {A B : Type*} (L : List (A ⊕ B)) : List A :=
  L.filterMap fun | Sum.inl a => some a | Sum.inr _ => none
private def projK {N t : ℕ} (k : Fin 4) (L : List (Fin N ⊕ (Fin 4 × Fin t))) : List (Fin t) :=
  L.filterMap fun | Sum.inr (k', i) => if k' = k then some i else none | Sum.inl _ => none
@[simp] private lemma lefts_append {A B : Type*} (L₁ L₂ : List (A ⊕ B)) :
    lefts (L₁ ++ L₂) = lefts L₁ ++ lefts L₂ := List.filterMap_append
@[simp] private lemma lefts_reverse {A B : Type*} (L : List (A ⊕ B)) :
    lefts L.reverse = (lefts L).reverse := List.filterMap_reverse
@[simp] private lemma lefts_map_inl {A B : Type*} (xs : List A) :
    lefts (xs.map Sum.inl : List (A ⊕ B)) = xs := by induction xs <;> simp [lefts, *]
@[simp] private lemma lefts_singlePath (N t : ℕ) (k : Fin 4) : lefts (singlePath N t k) = [] := by
  unfold singlePath lefts; induction List.finRange t <;> simp [*]
@[simp] private lemma lefts_pairPath (N t : ℕ) (k₁ k₂ : Fin 4) :
    lefts (pairPath N t k₁ k₂) = [] := by
  unfold pairPath lefts; induction List.finRange t <;> simp [*]
@[simp] private lemma projK_append {N t : ℕ} (k : Fin 4) (L₁ L₂ : List (Fin N ⊕ (Fin 4 × Fin t))) :
    projK k (L₁ ++ L₂) = projK k L₁ ++ projK k L₂ := List.filterMap_append
@[simp] private lemma projK_reverse {N t : ℕ} (k : Fin 4) (L : List (Fin N ⊕ (Fin 4 × Fin t))) :
    projK k L.reverse = (projK k L).reverse := List.filterMap_reverse
@[simp] private lemma projK_map_inl {N t : ℕ} (k : Fin 4) (xs : List (Fin N)) :
    projK k (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t))) = [] := by
  induction xs <;> simp [projK, *]
@[simp] private lemma projK_singlePath (N t : ℕ) (k k' : Fin 4) :
    projK k (singlePath N t k') = if k' = k then List.finRange t else [] := by
  unfold singlePath projK; induction List.finRange t with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.filterMap_cons]; split_ifs <;> simp_all
@[simp] private lemma projK_pairPath (N t : ℕ) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) (k : Fin 4) :
    projK k (pairPath N t k₁ k₂) = if k = k₁ ∨ k = k₂ then List.finRange t else [] := by
  unfold pairPath projK; induction List.finRange t with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      ih]
    fin_cases k <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all

@[simp] private lemma lefts_nil {A B : Type*} : lefts ([] : List (A ⊕ B)) = [] := rfl
@[simp] private lemma lefts_cons_inl {A B : Type*} (a : A) (L : List (A ⊕ B)) :
    lefts (Sum.inl a :: L) = a :: lefts L := rfl
@[simp] private lemma lefts_cons_inr {A B : Type*} (b : B) (L : List (A ⊕ B)) :
    lefts (Sum.inr b :: L) = lefts L := rfl
@[simp] private lemma projK_nil {N t : ℕ} (k : Fin 4) :
    projK k ([] : List (Fin N ⊕ (Fin 4 × Fin t))) = [] := rfl
@[simp] private lemma projK_cons_inl {N t : ℕ} (k : Fin 4) (a : Fin N)
    (L : List (Fin N ⊕ (Fin 4 × Fin t))) : projK k (Sum.inl a :: L) = projK k L := rfl

private lemma nodup_of_lefts_projK {N t : ℕ} :
    ∀ (L : List (Fin N ⊕ (Fin 4 × Fin t))),
      (lefts L).Nodup → (∀ k : Fin 4, (projK k L).Nodup) → L.Nodup
  | [], _, _ => List.nodup_nil
  | Sum.inl a :: xs, hl, hr => by
    simp only [lefts, List.filterMap_cons, List.nodup_cons] at hl
    exact List.nodup_cons.mpr ⟨fun hm ↦ hl.1 (List.mem_filterMap.mpr ⟨Sum.inl a, hm, rfl⟩),
      nodup_of_lefts_projK xs hl.2 hr⟩
  | Sum.inr (k, i) :: xs, hl, hr => by
    have hk := hr k; simp only [projK, List.filterMap_cons, ↓reduceIte, List.nodup_cons] at hk
    refine List.nodup_cons.mpr
      ⟨fun hm ↦ hk.1 (List.mem_filterMap.mpr ⟨Sum.inr (k, i), hm, by simp⟩),
       nodup_of_lefts_projK xs hl fun k' ↦ ?_⟩
    by_cases h : k = k' <;> [exact h ▸ hk.2; simpa [projK, h] using hr k']

private lemma figCol_pair_ne {N t : ℕ} (oldCol : Fin N → Fin 4) {k₁ k₂ : Fin 4}
    (hk : (k₁ = 0 ∨ k₁ = 3) ↔ ¬ (k₂ = 0 ∨ k₂ = 3)) (i j : Fin t) :
    figCol oldCol (Sum.inr (k₁, i)) ≠ figCol oldCol (Sum.inr (k₂, j)) := by
  dsimp only [figCol]; split_ifs
  all_goals first | (exfalso; tauto) | (simp only [ne_eq, Fin.ext_iff]; omega)

private lemma pathPairs_map_inl {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    {oldCol : Fin N → Fin 4} : ∀ {xs : List (Fin N)},
      PathPairs (fun a b ↦ hasUndirPair ps (Sum.inl a) (Sum.inl b) = true ∧
        oldCol a ≠ oldCol b) xs →
      PathPairs (validExtEdge ps oldCol) (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t)))
  | [], _ => trivial | [_], _ => trivial | _ :: _ :: _, ⟨h, hr⟩ => ⟨h, pathPairs_map_inl hr⟩

private lemma pathPairs_singlePath {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    (oldCol : Fin N → Fin 4) (k : Fin 4) (hp : hasUndirPair ps (Sum.inr k) (Sum.inr k) = true) :
    PathPairs (validExtEdge ps oldCol) (singlePath N t k) := by
  apply pathPairs_of_forall_getElem; intro m hm; rw [singlePath_length] at hm
  have h1 : (singlePath N t k)[m] = Sum.inr (k, ⟨m, by omega⟩) := by simp [singlePath]
  have h2 : (singlePath N t k)[m + 1] = Sum.inr (k, ⟨m + 1, by omega⟩) := by simp [singlePath]
  rw [h1, h2]; refine ⟨hp, ?_⟩
  dsimp only [figCol]; split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

private lemma pathPairs_pairList {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    (oldCol : Fin N → Fin 4) {k₁ k₂ : Fin 4}
    (hp : hasUndirPair ps (Sum.inr k₁) (Sum.inr k₂) = true)
    (hk : (k₁ = 0 ∨ k₁ = 3) ↔ ¬ (k₂ = 0 ∨ k₂ = 3)) :
    ∀ {xs : List (Fin t)}, PathPairs (fun a b ↦ a.val + 1 = b.val) xs →
      PathPairs (validExtEdge ps oldCol)
        (xs.flatMap fun i ↦ [Sum.inr (k₁, i), Sum.inr (k₂, i)] : List (Fin N ⊕ (Fin 4 × Fin t)))
  | [], _ => trivial | [i], _ => ⟨⟨hp, figCol_pair_ne oldCol hk i i⟩, trivial⟩
  | i :: j :: _, ⟨_, hrest⟩ =>
      ⟨⟨hp, figCol_pair_ne oldCol hk i i⟩,
       ⟨(hasUndirPair_symm ps _ _) ▸ hp, (figCol_pair_ne oldCol hk j i).symm⟩,
       pathPairs_pairList oldCol hp hk hrest⟩

private lemma pathPairs_pairPath {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    (oldCol : Fin N → Fin 4) {k₁ k₂ : Fin 4}
    (hp : hasUndirPair ps (Sum.inr k₁) (Sum.inr k₂) = true)
    (hk : (k₁ = 0 ∨ k₁ = 3) ↔ ¬ (k₂ = 0 ∨ k₂ = 3)) :
    PathPairs (validExtEdge ps oldCol) (pairPath N t k₁ k₂) :=
  pathPairs_pairList oldCol hp hk (pathPairs_of_forall_getElem (List.finRange t) (by simp))

private abbrev Bd (N : ℕ) := ((Fin N ⊕ Fin 4) × Fin 4) × ((Fin N ⊕ Fin 4) × Fin 4)
private def SegOk {N t : ℕ} (ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4)))
    (oldCol : Fin N → Fin 4) (s : List (Fin N ⊕ (Fin 4 × Fin t))) (bd : Bd N) : Prop :=
  s ≠ [] ∧ PathPairs (validExtEdge ps oldCol) s ∧
    (∀ a ∈ s.head?, (proj4 a, figCol oldCol a) = bd.1) ∧
    (∀ b ∈ s.getLast?, (proj4 b, figCol oldCol b) = bd.2)

private lemma segOk_rev {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    {oldCol : Fin N → Fin 4} {s : List (Fin N ⊕ (Fin 4 × Fin t))} {h l : (Fin N ⊕ Fin 4) × Fin 4}
    (hs : SegOk ps oldCol s (h, l)) : SegOk ps oldCol s.reverse (l, h) :=
  ⟨by simp [hs.1], pathPairs_reverse (validExtEdge_symm ps oldCol) hs.2.1,
    fun a ha ↦ hs.2.2.2 a (by simpa [List.head?_reverse] using ha),
    fun b hb ↦ hs.2.2.1 b (by simpa [List.getLast?_reverse] using hb)⟩

private lemma segOk_inl {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    (oldCol : Fin N → Fin 4) (xs : List (Fin N)) {h₀ l₀ : Fin N}
    (hh : xs.head? = some h₀) (hl : xs.getLast? = some l₀)
    (hp : pathPairsBool (fun a b ↦ hasUndirPair ps (Sum.inl a) (Sum.inl b) &&
      decide (oldCol a ≠ oldCol b)) xs = true) :
    SegOk ps oldCol (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t)))
      ((Sum.inl h₀, oldCol h₀), (Sum.inl l₀, oldCol l₀)) := by
  have hne : xs ≠ [] := fun h ↦ by subst h; simp at hh
  refine ⟨by simp [hne], pathPairs_map_inl ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simpa [Bool.and_eq_true, decide_eq_true_eq] using (pathPairsBool_iff _ xs).mp hp
  · rw [List.head?_map, hh] at ha; obtain rfl := Option.some.inj (Option.mem_def.mp ha); rfl
  · rw [List.getLast?_map, hl] at hb; obtain rfl := Option.some.inj (Option.mem_def.mp hb); rfl

private lemma segOk_single {N t : ℕ} (ht : 0 < t)
    {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))} (oldCol : Fin N → Fin 4) (even : Bool)
    (ht2 : (t % 2 == 0) = even) (k : Fin 4)
    (hp : hasUndirPair ps (Sum.inr k) (Sum.inr k) = true) :
    SegOk ps oldCol (singlePath N t k)
      ((Sum.inr k, newCol0 k), (Sum.inr k, if even then newCol1 k else newCol0 k)) :=
  ⟨fun h ↦ absurd (by simpa [singlePath_length] using congrArg List.length h) ht.ne',
    pathPairs_singlePath oldCol k hp,
    fun a ha ↦ by rw [head?_singlePath ht, Option.mem_def, Option.some.injEq] at ha; subst ha
                  simp [proj4, figCol_zero],
    fun b hb ↦ by rw [getLast?_singlePath ht, Option.mem_def, Option.some.injEq] at hb; subst hb
                  simp only [proj4, figCol_last ht]
                  have heq : (t % 2 = 0) ↔ even = true := by rw [← ht2, beq_iff_eq]
                  rw [if_congr heq rfl rfl]⟩

private lemma segOk_spRev {N t : ℕ} (ht : 0 < t)
    {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))} (oldCol : Fin N → Fin 4) (even : Bool)
    (ht2 : (t % 2 == 0) = even) (k : Fin 4)
    (hp : hasUndirPair ps (Sum.inr k) (Sum.inr k) = true) :
    SegOk ps oldCol (singlePath N t k).reverse
      ((Sum.inr k, if even then newCol1 k else newCol0 k), (Sum.inr k, newCol0 k)) :=
  segOk_rev (segOk_single ht oldCol even ht2 k hp)

private lemma segOk_pair {N t : ℕ} (ht : 0 < t)
    {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))} (oldCol : Fin N → Fin 4) (even : Bool)
    (ht2 : (t % 2 == 0) = even) {k₁ k₂ : Fin 4}
    (hp : hasUndirPair ps (Sum.inr k₁) (Sum.inr k₂) = true)
    (hk : (k₁ = 0 ∨ k₁ = 3) ↔ ¬ (k₂ = 0 ∨ k₂ = 3)) :
    SegOk ps oldCol (pairPath N t k₁ k₂)
      ((Sum.inr k₁, newCol0 k₁), (Sum.inr k₂, if even then newCol1 k₂ else newCol0 k₂)) :=
  ⟨fun h ↦ by have hl := congrArg List.length h; simp [pairPath_length] at hl; omega,
    pathPairs_pairPath oldCol hp hk,
    fun a ha ↦ by rw [head?_pairPath ht, Option.mem_def, Option.some.injEq] at ha; subst ha
                  simp [proj4, figCol_zero],
    fun b hb ↦ by rw [getLast?_pairPath ht, Option.mem_def, Option.some.injEq] at hb; subst hb
                  simp only [proj4, figCol_last ht]
                  have heq : (t % 2 = 0) ↔ even = true := by rw [← ht2, beq_iff_eq]
                  rw [if_congr heq rfl rfl]⟩

private lemma segOk_ppRev {N t : ℕ} (ht : 0 < t)
    {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))} (oldCol : Fin N → Fin 4) (even : Bool)
    (ht2 : (t % 2 == 0) = even) {k₁ k₂ : Fin 4}
    (hp : hasUndirPair ps (Sum.inr k₁) (Sum.inr k₂) = true)
    (hk : (k₁ = 0 ∨ k₁ = 3) ↔ ¬ (k₂ = 0 ∨ k₂ = 3)) :
    SegOk ps oldCol (pairPath N t k₁ k₂).reverse
      ((Sum.inr k₂, if even then newCol1 k₂ else newCol0 k₂), (Sum.inr k₁, newCol0 k₁)) :=
  segOk_rev (segOk_pair ht oldCol even ht2 hp hk)

private lemma validExt_map_inl {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    {oldCol : Fin N → Fin 4} {xs : List (Fin N)}
    (h : cyclePairsBool (fun a b ↦ hasUndirPair ps (Sum.inl a) (Sum.inl b) &&
      decide (oldCol a ≠ oldCol b)) xs = true) :
    PathPairs (validExtEdge ps oldCol) (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t))) ∧
    ∀ a ∈ (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t))).getLast?,
      ∀ b ∈ (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t))).head?,
      validExtEdge ps oldCol a b := by
  obtain ⟨hp1, hp2⟩ := cyclePairsBool_spec h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1 hp2
  refine ⟨pathPairs_map_inl hp1, fun a ha b hb ↦ ?_⟩
  rw [List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ha
  rw [List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hb
  obtain ⟨a₀, ha₀, rfl⟩ := ha; obtain ⟨b₀, hb₀, rfl⟩ := hb
  exact hp2 a₀ (Option.mem_def.mpr ha₀) b₀ (Option.mem_def.mpr hb₀)

private def bdOk {N : ℕ} (ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))) (x y : Bd N) : Bool :=
  hasUndirPair ps x.2.1 y.1.1 && decide (x.2.2 ≠ y.1.2)

private lemma segs_append_ok {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    {oldCol : Fin N → Fin 4} {s₁ s₂ : List (Fin N ⊕ (Fin 4 × Fin t))}
    {h₁ l₁ h₂ l₂ : (Fin N ⊕ Fin 4) × Fin 4} (hs₁ : SegOk ps oldCol s₁ (h₁, l₁))
    (hs₂ : SegOk ps oldCol s₂ (h₂, l₂)) (hlink : bdOk ps (h₁, l₁) (h₂, l₂) = true) :
    SegOk ps oldCol (s₁ ++ s₂) (h₁, l₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hs₁.1 _, pathPairs_append hs₁.2.1 hs₂.2.1 ?_,
    fun a ha ↦ hs₁.2.2.1 a (by rwa [List.head?_append_of_ne_nil _ hs₁.1] at ha),
    fun b hb ↦ hs₂.2.2.2 b (by rwa [List.getLast?_append_of_ne_nil _ hs₂.1] at hb)⟩
  intro a ha b hb
  have h1 := Prod.ext_iff.mp (hs₁.2.2.2 a ha); have h2 := Prod.ext_iff.mp (hs₂.2.2.1 b hb)
  dsimp only at h1 h2; simp only [bdOk, Bool.and_eq_true, decide_eq_true_eq] at hlink
  exact ⟨h1.1.symm ▸ h2.1.symm ▸ hlink.1, h1.2.symm ▸ h2.2.symm ▸ hlink.2⟩

private lemma chainSegOk {N t : ℕ} {ps : List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))}
    {oldCol : Fin N → Fin 4} :
    ∀ {segs : List (List (Fin N ⊕ (Fin 4 × Fin t)))} {bds : List (Bd N)},
      segs ≠ [] → List.Forall₂ (SegOk ps oldCol) segs bds →
      cyclePairsBool (bdOk ps) bds = true →
      PathPairs (validExtEdge ps oldCol) segs.flatten ∧
      ∀ a ∈ segs.flatten.getLast?, ∀ b ∈ segs.flatten.head?, validExtEdge ps oldCol a b := by
  have go : ∀ {segs : List (List (Fin N ⊕ (Fin 4 × Fin t)))} {bds : List (Bd N)},
      segs ≠ [] → List.Forall₂ (SegOk ps oldCol) segs bds → pathPairsBool (bdOk ps) bds = true →
      ∃ bd₁ bd₂ : Bd N, bds.head? = some bd₁ ∧ bds.getLast? = some bd₂ ∧
        SegOk ps oldCol segs.flatten (bd₁.1, bd₂.2) := by
    intro segs
    induction segs with
    | nil => intro _ hne; exact (hne rfl).elim
    | cons s rest ih =>
      intro bds _ hf2 hpp
      cases hf2 with
      | cons hs hrest =>
        cases hrest with
        | nil => exact ⟨_, _, rfl, rfl, by simpa using hs⟩
        | cons hs₂ hrest₂ =>
          simp only [pathPairsBool, Bool.and_eq_true] at hpp
          obtain ⟨bd₂, bdL, hh₂, hl₂, hflat⟩ := ih (by simp) (List.Forall₂.cons hs₂ hrest₂) hpp.2
          simp only [List.head?_cons, Option.some.injEq] at hh₂; subst hh₂
          refine ⟨_, bdL, rfl, ?_, by simpa [List.flatten_cons] using segs_append_ok hs hflat hpp.1⟩
          simpa using hl₂
  intro segs bds hne hf2 hcyc
  have hspec := cyclePairsBool_spec hcyc
  have hpp : pathPairsBool (bdOk ps) bds = true :=
    ((Bool.and_eq_true _ _).mp (by simpa [cyclePairsBool] using hcyc)).1
  obtain ⟨bd₁, bd₂, hh, hl, hseg⟩ := go hne hf2 hpp
  refine ⟨hseg.2.1, fun a ha b hb ↦ ?_⟩
  have h1 := Prod.ext_iff.mp (hseg.2.2.2 a ha); have h2 := Prod.ext_iff.mp (hseg.2.2.1 b hb)
  have hlink := hspec.2 bd₂ hl bd₁ hh
  dsimp only at h1 h2; simp only [bdOk, Bool.and_eq_true, decide_eq_true_eq] at hlink
  exact ⟨h1.1.symm ▸ h2.1.symm ▸ hlink.1, h1.2.symm ▸ h2.2.symm ▸ hlink.2⟩

private lemma packing_of_extCycles {N t : ℕ} (cs : Fin 3 → List (List (Fin N ⊕ (Fin 4 × Fin t))))
    (ps : Fin 3 → List ((Fin N ⊕ Fin 4) × (Fin N ⊕ Fin 4))) (oldCol : Fin N → Fin 4)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ((ps i).all fun p ↦ !hasUndirPair (ps j) p.1 p.2) = true)
    (hvalid : ∀ i : Fin 3, ∀ L ∈ cs i, PathPairs (validExtEdge (ps i) oldCol) L ∧
      ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, validExtEdge (ps i) oldCol a b) :
    Pairwise (fun i j ↦ Disjoint (cyclesGraph (cs i)) (cyclesGraph (cs j))) ∧
    (packingGraph (fun i ↦ cyclesGraph (cs i))).CliqueFree 5 := by
  have hedge : ∀ i : Fin 3, ∀ u v, (cyclesGraph (cs i)).Adj u v →
      validExtEdge (ps i) oldCol u v := fun i u v ⟨_, L, hL, hc⟩ ↦
    pathPairs_cycleAdj (validExtEdge_symm (ps i) oldCol) (hvalid i L hL).1 (hvalid i L hL).2 hc
  refine ⟨fun i j hij ↦ SimpleGraph.disjoint_left.mpr fun u v hi hj ↦
    disjoint_hasUndirPair_of_all (ps i) (ps j) (hdisj i j hij) (proj4 u) (proj4 v)
      ⟨(hedge i u v hi).1, (hedge j u v hj).1⟩, SimpleGraph.Colorable.cliqueFree
    ⟨SimpleGraph.Coloring.mk (figCol oldCol) fun {u v} h ↦ by
      rw [packingGraph_adj] at h; obtain ⟨i, hi⟩ := h; exact (hedge i u v hi).2⟩ (by decide)⟩

end CycleListMachinery

section FiveK5FreeFamilies

private lemma nodup_inl6 {N t : ℕ} (a₁ a₂ b₁ b₂ c₁ c₂ : Fin N)
    (h : [a₁, a₂, b₁, b₂, c₁, c₂].Nodup) :
    ([Sum.inl a₁, Sum.inl a₂, Sum.inl b₁, Sum.inl b₂, Sum.inl c₁, Sum.inl c₂] :
      List (Fin N ⊕ (Fin 4 × Fin t))).Nodup := by
  have h' := h.map (Sum.inl_injective (α := Fin N) (β := Fin 4 × Fin t))
  simpa only [List.map_cons, List.map_nil] using h'

private lemma mem_cycPs_inl_seg {N t : ℕ} {segs : List (List (Fin N ⊕ (Fin 4 × Fin t)))}
    (xs : List (Fin N)) (hseg : (xs.map Sum.inl : List (Fin N ⊕ (Fin 4 × Fin t))) ∈ segs)
    {u v : Fin N} (huv : (u, v) ∈ adjPairs xs) :
    ((Sum.inl u, Sum.inl v) : (Fin N ⊕ (Fin 4 × Fin t)) × (Fin N ⊕ (Fin 4 × Fin t))) ∈
      cycPs segs.flatten :=
  mem_cycPs_of_adjPairs (mem_adjPairs_flatten hseg (mem_adjPairs_map Sum.inl huv))

private lemma k5Free_subdivide_three_matchings {V₀ : Type u} (B : List ℕ)
    (ts : Fin 3 → List (List V₀)) (big : Fin 3 → List V₀)
    {q₀ : ℕ} (hq₀ : 3 ≤ q₀) (hbig : ∀ i, (big i).length = q₀)
    (hnd : ∀ i, (ts i ++ [big i]).flatten.Nodup)
    (hH₀ : IsThreePacking (twoFactor (B ++ [q₀])) (fun i ↦ cyclesGraph (ts i ++ [big i])))
    (hk5₀ : (packingGraph (fun i ↦ cyclesGraph (ts i ++ [big i]))).CliqueFree 5)
    (φ₀ : ∀ i : Fin 3, twoFactor (B ++ [q₀]) ≃g cyclesGraph (ts i ++ [big i]))
    (hφ_inl : ∀ i x, φ₀ i ((twoFactorEndIso B q₀).symm (Sum.inl x)) ∈ (ts i).flatten)
    (m : Fin 3 → (Fin 3 → V₀ × V₀))
    (hm_nd : ∀ r : Fin 3, [(m r 0).1, (m r 0).2, (m r 1).1, (m r 1).2,
      (m r 2).1, (m r 2).2].Nodup)
    (hm_mem : ∀ r i : Fin 3, m r i ∈ cycPs (big i))
    (hm_diff : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → ∀ i : Fin 3,
      s((m r₁ i).1, (m r₁ i).2) ≠ s((m r₂ i).1, (m r₂ i).2))
    {q : ℕ} (hq : q < 4) :
    ∃ (V : Type u) (emb : V₀ ↪ V) (H : Fin 3 → SimpleGraph V)
      (φ : ∀ i : Fin 3, twoFactor (B ++ [q₀ + q]) ≃g H i),
      IsThreePacking (twoFactor (B ++ [q₀ + q])) H ∧ (packingGraph H).CliqueFree 5 ∧
      ∀ i x, φ i ((twoFactorEndIso B (q₀ + q)).symm (Sum.inl x)) =
        emb (φ₀ i ((twoFactorEndIso B q₀).symm (Sum.inl x))) := by
  let edges := ([m 0, m 1, m 2] : List (Fin 3 → V₀ × V₀)).take q
  have hlen : edges.length = q := by dsimp only [edges]; rw [List.length_take]; simp; omega
  have hnodup : ∀ e ∈ edges, [(e 0).1, (e 0).2, (e 1).1, (e 1).2, (e 2).1, (e 2).2].Nodup := by
    intro e he; have hmem := List.mem_of_mem_take he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> exact hm_nd _
  have hedges : ∀ e ∈ edges, ∀ i : Fin 3, ∃ a b : Fin q₀,
      (SimpleGraph.cycleGraph q₀).Adj a b ∧
      (e i).1 = φ₀ i ((twoFactorEndIso B q₀).symm (Sum.inr a)) ∧
      (e i).2 = φ₀ i ((twoFactorEndIso B q₀).symm (Sum.inr b)) := by
    intro e he i; have hmem := List.mem_of_mem_take he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hq' := hbig i; subst hq'
    rcases hmem with rfl | rfl | rfl <;>
      exact lastCycleEdge_of_mem_cycPs (ts i) (big i) (hnd i) hq₀ (φ₀ i)
        (hφ_inl i) (hm_mem _ i)
  have hdiff : edges.Pairwise fun e₁ e₂ ↦
      ∀ i, s((e₁ i).1, (e₁ i).2) ≠ s((e₂ i).1, (e₂ i).2) := by
    dsimp only [edges]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · change ([m 0, m 1] : List (Fin 3 → V₀ × V₀)).Pairwise _
      refine List.pairwise_cons.mpr ⟨fun _ h ↦ ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; exact hm_diff 0 1 (by decide)
    · change ([m 0, m 1, m 2] : List (Fin 3 → V₀ × V₀)).Pairwise _
      refine List.pairwise_cons.mpr ⟨fun _ h ↦ ?_,
        List.pairwise_cons.mpr ⟨fun _ h ↦ ?_, List.pairwise_singleton _ _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> [exact hm_diff 0 1 (by decide); exact hm_diff 0 2 (by decide)]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact hm_diff 1 2 (by decide)
  exact extendLastCycleList (q₀ + q) q edges hlen hq₀ rfl hH₀ hk5₀ φ₀ hnodup hedges hdiff

private def figaTri : Fin 3 → List (Fin 14) := ![[11, 12, 13], [1, 11, 10], [1, 13, 3]]
private def figaBig0 : Fin 3 → List (Fin 14) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 3, 8, 4, 7, 5, 12, 6, 13, 0, 2],
    [2, 11, 8, 12, 7, 9, 6, 10, 5, 0, 4]]
private def figaColBase : Fin 14 → Fin 4 := ![0, 1, 2, 0, 1, 2, 0, 3, 2, 1, 3, 0, 1, 2]
private def figaColOdd : Fin 14 → Fin 4 := ![2, 0, 3, 1, 1, 0, 2, 3, 3, 1, 3, 2, 1, 3]
private def figaColEven : Fin 14 → Fin 4 := ![0, 2, 3, 0, 1, 2, 0, 3, 2, 1, 3, 0, 3, 1]
private def figaMatches : Fin 3 → Fin 3 → Fin 14 × Fin 14 :=
  ![![(6, 7), (0, 2), (10, 5)], ![(9, 10), (5, 12), (0, 4)], ![(10, 0), (2, 9), (11, 8)]]

private def figaExtSegs (t : ℕ) : Fin 3 → List (List (Fin 14 ⊕ (Fin 4 × Fin t)))
  | 0 => [[9, 10, 0, 1, 2].map Sum.inl, singlePath 14 t 0, [3].map Sum.inl,
      (singlePath 14 t 1).reverse, [4, 5, 6, 7].map Sum.inl, singlePath 14 t 3,
      [8].map Sum.inl, (singlePath 14 t 2).reverse]
  | 1 => [[9].map Sum.inl, pairPath 14 t 0 2, [3, 8].map Sum.inl,
      (pairPath 14 t 3 1).reverse, [4, 7, 5, 12, 6, 13, 0, 2].map Sum.inl]
  | 2 => [[2].map Sum.inl, pairPath 14 t 1 0, [11, 8, 12].map Sum.inl,
      (pairPath 14 t 2 3).reverse, [7, 9, 6, 10, 5, 0, 4].map Sum.inl]

private def figaExtPs : Fin 3 → List ((Fin 14 ⊕ Fin 4) × (Fin 14 ⊕ Fin 4)) := fun i ↦
  [(figaTri i).map Sum.inl, ((figaExtSegs 2 i).flatten).map proj4].flatMap cycPs

private lemma exists_k5Free_C3_Cx_witness {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V) (φ : ∀ i : Fin 3, twoFactor [3, x] ≃g H i)
      (p : Fin 14 → V), Function.Injective p ∧
      (∀ a : Fin 3, φ 0 (Sum.inl a) = p (![11, 12, 13] a)) ∧
      (∀ a : Fin 3, φ 1 (Sum.inl a) = p (![1, 11, 10] a)) ∧
      (∀ a : Fin 3, φ 2 (Sum.inl a) = p (![1, 13, 3] a)) ∧
      IsThreePacking (twoFactor [3, x]) H ∧ (packingGraph H).CliqueFree 5 := by
  have hbase : ∃ (V₀ : Type 0) (H₀ : Fin 3 → SimpleGraph V₀)
      (φ₀ : ∀ i : Fin 3, twoFactor [3, x] ≃g H₀ i) (p₀ : Fin 14 → V₀),
      Function.Injective p₀ ∧
      (∀ a : Fin 3, φ₀ 0 (Sum.inl a) = p₀ (![11, 12, 13] a)) ∧
      (∀ a : Fin 3, φ₀ 1 (Sum.inl a) = p₀ (![1, 11, 10] a)) ∧
      (∀ a : Fin 3, φ₀ 2 (Sum.inl a) = p₀ (![1, 13, 3] a)) ∧
      IsThreePacking (twoFactor [3, x]) H₀ ∧ (packingGraph H₀).CliqueFree 5 := by
    have hxq : ∃ t q, q < 4 ∧ x = 11 + 4 * t + q :=
      ⟨(x - 11) / 4, (x - 11) % 4, Nat.mod_lt _ (by omega), by omega⟩
    rcases hxq with ⟨t, q, hq, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.mul_zero, Nat.add_zero]
      let ts : Fin 3 → List (List (Fin 14)) := fun i ↦ [figaTri i]
      let cs : Fin 3 → List (List (Fin 14)) := fun i ↦ ts i ++ [figaBig0 i]
      let ps : Fin 3 → List (Fin 14 × Fin 14) := fun i ↦ (cs i).flatMap cycPs
      have hnd : ∀ i : Fin 3, (ts i ++ [figaBig0 i]).flatten.Nodup := by decide
      have hcard : ∀ i : Fin 3,
          (ts i ++ [figaBig0 i]).flatten.length = Fintype.card (Fin 14) := by decide
      have htri : ∀ i : Fin 3, (figaTri i).length = 3 := by decide
      have hbig : ∀ i : Fin 3, (figaBig0 i).length = 11 := by decide
      obtain ⟨hdisj, hk5⟩ := packing_of_baseCycles cs ps figaColBase (by decide) (by decide)
      let φ₀ : ∀ i : Fin 3, twoFactor ([3] ++ [11]) ≃g cyclesGraph (ts i ++ [figaBig0 i]) :=
        fun i ↦ isoTwoFactorPair (by decide) (by decide) (figaTri i) (figaBig0 i)
          (htri i) (hbig i) (hnd i) (hcard i)
      obtain ⟨V, emb, H, φ, hH, hk5', hemb⟩ := k5Free_subdivide_three_matchings.{0} [3] ts
        figaBig0 (by decide) hbig hnd (isThreePacking_iff.mpr ⟨fun i ↦ ⟨φ₀ i⟩, hdisj⟩) hk5 φ₀
        (fun i x ↦ isoTwoFactorPair_end_inl (by decide) (by decide) _ _ (htri i) (hbig i)
          (hnd i) (hcard i) x)
        figaMatches (by decide) (by decide)
        (fun r₁ r₂ hr i h ↦ by revert r₁ r₂ hr i h; decide) hq
      have hev : ∀ i (a : Fin 3),
          φ i (Sum.inl a) = emb ((figaTri i)[a.val]'(by rw [htri]; exact a.isLt)) := by
        intro i a
        have h2 := hemb i (Sum.inl a)
        change φ i (Sum.inl a) = emb (φ₀ i (Sum.inl a)) at h2
        rw [h2, isoTwoFactorPair_inl]
      exact ⟨V, H, φ, emb, emb.injective,
        fun a ↦ by rw [hev 0 a]; fin_cases a <;> rfl,
        fun a ↦ by rw [hev 1 a]; fin_cases a <;> rfl,
        fun a ↦ by rw [hev 2 a]; fin_cases a <;> rfl, hH, hk5'⟩
    · have ht : 0 < t := Nat.pos_of_ne_zero ht0
      let ts : Fin 3 → List (List (Fin 14 ⊕ (Fin 4 × Fin t))) :=
        fun i ↦ [(figaTri i).map Sum.inl]
      let big : Fin 3 → List (Fin 14 ⊕ (Fin 4 × Fin t)) := fun i ↦ (figaExtSegs t i).flatten
      have htri : ∀ i : Fin 3,
          ((figaTri i).map Sum.inl : List (Fin 14 ⊕ (Fin 4 × Fin t))).length = 3 := by
        intro i; fin_cases i <;> rfl
      have hbig : ∀ i : Fin 3, (big i).length = 11 + 4 * t := fun i ↦ by
        fin_cases i <;> dsimp only [big, figaExtSegs] <;>
          simp [singlePath_length, pairPath_length] <;> omega
      have hnd : ∀ i : Fin 3, (ts i ++ [big i]).flatten.Nodup := fun i ↦ by
        refine nodup_of_lefts_projK _ ?_ fun k ↦ ?_
        · fin_cases i <;> dsimp only [ts, big, figaExtSegs, figaTri] <;> simp
        · fin_cases i <;> fin_cases k <;>
            dsimp only [ts, big, figaExtSegs, figaTri] <;> simp [List.nodup_finRange]
      have hcard : ∀ i : Fin 3,
          (ts i ++ [big i]).flatten.length = Fintype.card (Fin 14 ⊕ (Fin 4 × Fin t)) := fun i ↦ by
        simp [ts, htri i, hbig i]; omega
      have hpack : ∀ (ev : Bool) (hev : (t % 2 == 0) = ev) (oldCol : Fin 14 → Fin 4),
          oldCol = (if ev then figaColEven else figaColOdd) →
          Pairwise (fun i j ↦ Disjoint (cyclesGraph (ts i ++ [big i]))
            (cyclesGraph (ts j ++ [big j]))) ∧
          (packingGraph (fun i ↦ cyclesGraph (ts i ++ [big i]))).CliqueFree 5 := by
        intro ev hev oldCol rfl
        refine packing_of_extCycles (fun i ↦ ts i ++ [big i]) figaExtPs
          (if ev then figaColEven else figaColOdd) (by decide) fun i L hL ↦ ?_
        simp only [List.mem_append, List.mem_singleton, ts] at hL
        rcases hL with rfl | rfl
        · fin_cases i <;> cases ev <;> exact validExt_map_inl (by decide)
        · cases ev <;> fin_cases i
          · refine chainSegOk (by simp [figaExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ false hev 0 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_spRev ht _ false hev 1 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ false hev 3 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_spRev ht _ false hev 2 (by decide)) .nil)))))))) (by decide)
          · refine chainSegOk (by simp [figaExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
          · refine chainSegOk (by simp [figaExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
          · refine chainSegOk (by simp [figaExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ true hev 0 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_spRev ht _ true hev 1 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ true hev 3 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_spRev ht _ true hev 2 (by decide)) .nil)))))))) (by decide)
          · refine chainSegOk (by simp [figaExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
          · refine chainSegOk (by simp [figaExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
      obtain ⟨hdisj, hk5⟩ := by
        cases hev : (t % 2 == 0)
        · exact hpack false hev figaColOdd rfl
        · exact hpack true hev figaColEven rfl
      let φ₀ : ∀ i : Fin 3,
          twoFactor ([3] ++ [11 + 4 * t]) ≃g cyclesGraph (ts i ++ [big i]) :=
        fun i ↦ isoTwoFactorPair (by decide) (by omega) ((figaTri i).map Sum.inl) (big i)
          (htri i) (hbig i) (hnd i) (hcard i)
      let m : Fin 3 → Fin 3 → (Fin 14 ⊕ (Fin 4 × Fin t)) × (Fin 14 ⊕ (Fin 4 × Fin t)) :=
        fun r i ↦ (Sum.inl (figaMatches r i).1, Sum.inl (figaMatches r i).2)
      have hm_mem : ∀ r i : Fin 3, m r i ∈ cycPs (big i) := fun r i ↦ by
        fin_cases r <;> fin_cases i
        · exact mem_cycPs_inl_seg [4, 5, 6, 7] (by simp [figaExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [4, 7, 5, 12, 6, 13, 0, 2] (by simp [figaExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [7, 9, 6, 10, 5, 0, 4] (by simp [figaExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [9, 10, 0, 1, 2] (by simp [figaExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [4, 7, 5, 12, 6, 13, 0, 2] (by simp [figaExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [7, 9, 6, 10, 5, 0, 4] (by simp [figaExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [9, 10, 0, 1, 2] (by simp [figaExtSegs]) (by decide)
        · dsimp only [m, figaMatches]
          refine mem_cycPs_of_ends (by simp [big, figaExtSegs]) ?_
          dsimp only [big, figaExtSegs]
          rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ (by simp),
            List.flatten_cons, List.getLast?_append_of_ne_nil _ (by simp),
            List.flatten_cons, List.getLast?_append_of_ne_nil _ (by simp),
            List.flatten_cons, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        · exact mem_cycPs_inl_seg [11, 8, 12] (by simp [figaExtSegs]) (by decide)
      obtain ⟨V, emb, H, φ, hH, hk5', hemb⟩ := k5Free_subdivide_three_matchings.{0} [3] ts big
        (by omega) hbig hnd (isThreePacking_iff.mpr ⟨fun i ↦ ⟨φ₀ i⟩, hdisj⟩) hk5 φ₀
        (fun i x ↦ isoTwoFactorPair_end_inl (by decide) (by omega) _ _ (htri i) (hbig i)
          (hnd i) (hcard i) x)
        m (fun r ↦ by
          fin_cases r <;> dsimp only [m, figaMatches] <;> exact nodup_inl6 _ _ _ _ _ _ (by decide))
        hm_mem
        (fun r₁ r₂ hr i h ↦ by
          dsimp only [m] at h
          have h' : s((figaMatches r₁ i).1, (figaMatches r₁ i).2) =
              s((figaMatches r₂ i).1, (figaMatches r₂ i).2) :=
            Sym2.map.injective (Sum.inl_injective (α := Fin 14) (β := Fin 4 × Fin t)) h
          clear h; revert r₁ r₂ hr i h'; decide) hq
      have hev : ∀ i (a : Fin 3),
          φ i (Sum.inl a) = emb (Sum.inl ((figaTri i)[a.val]'(by
            have : (figaTri i).length = 3 := by fin_cases i <;> rfl
            omega))) := fun i a ↦ by
        have h2 := hemb i (Sum.inl a)
        change φ i (Sum.inl a) = emb (φ₀ i (Sum.inl a)) at h2
        rw [h2, isoTwoFactorPair_inl]; simp
      exact ⟨V, H, φ, fun k ↦ emb (Sum.inl k), emb.injective.comp Sum.inl_injective,
        fun a ↦ by rw [hev 0 a]; fin_cases a <;> rfl,
        fun a ↦ by rw [hev 1 a]; fin_cases a <;> rfl,
        fun a ↦ by rw [hev 2 a]; fin_cases a <;> rfl, hH, hk5'⟩
  obtain ⟨V₀, H₀, φ₀, p₀, hp₀, h0₀, h1₀, h2₀, hH₀, hk5₀⟩ := hbase
  let e : V₀ ≃ ULift.{u, 0} V₀ := Equiv.ulift.symm
  refine ⟨ULift.{u, 0} V₀, fun i ↦ (H₀ i).map e.toEmbedding,
    fun i ↦ (φ₀ i).trans (isoMapEquiv (H₀ i) e), fun k ↦ e (p₀ k),
    e.injective.comp hp₀, ?_, ?_, ?_, hH₀.congr_right e, fun S hS ↦ ?_⟩
  · intro a
    exact (RelIso.trans_apply _ _ _).trans ((isoMapEquiv_apply _ _ _).trans (congrArg e (h0₀ a)))
  · intro a
    exact (RelIso.trans_apply _ _ _).trans ((isoMapEquiv_apply _ _ _).trans (congrArg e (h1₀ a)))
  · intro a
    exact (RelIso.trans_apply _ _ _).trans ((isoMapEquiv_apply _ _ _).trans (congrArg e (h2₀ a)))
  · let iso := packingGraphMapIso H₀ e
    refine hk5₀ (S.map iso.symm.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simp [hS.card_eq]⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact iso.symm.map_rel_iff.mpr (hS.1 ha' hb' fun h ↦ hab (congrArg iso.symm h))

public section

/-- `K_5`-free three-packing for `C_3 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5Free_threePacking_C3_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [3, x]) H ∧ (packingGraph H).CliqueFree 5 :=
  let ⟨V, H, _, _, _, _, _, _, hH, hk5⟩ := exists_k5Free_C3_Cx_witness.{u} hx; ⟨V, H, hH, hk5⟩

/-- `K_5`-free three-packing for `C_4 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5Free_threePacking_C4_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [4, x]) H ∧ (packingGraph H).CliqueFree 5 :=
  let ⟨_, _, φ, p, hp, h0, h1, h2, hH, hk5⟩ := exists_k5Free_C3_Cx_witness.{u} hx
  (extendC3CxToC456 hH hk5 φ p hp h0 h1 h2).1

/-- `K_5`-free three-packing for `C_5 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5Free_threePacking_C5_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [5, x]) H ∧ (packingGraph H).CliqueFree 5 :=
  let ⟨_, _, φ, p, hp, h0, h1, h2, hH, hk5⟩ := exists_k5Free_C3_Cx_witness.{u} hx
  (extendC3CxToC456 hH hk5 φ p hp h0 h1 h2).2.1

/-- `K_5`-free three-packing for `C_6 ∪ C_x` (`x ≥ 11`). -/
theorem exists_k5Free_threePacking_C6_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [6, x]) H ∧ (packingGraph H).CliqueFree 5 :=
  let ⟨_, _, φ, p, hp, h0, h1, h2, hH, hk5⟩ := exists_k5Free_C3_Cx_witness.{u} hx
  (extendC3CxToC456 hH hk5 φ p hp h0 h1 h2).2.2

end

private def figcTri1 : Fin 3 → List (Fin 17) := ![[11, 12, 13], [0, 11, 15], [3, 13, 15]]
private def figcTri2 : Fin 3 → List (Fin 17) := ![[14, 15, 16], [6, 12, 16], [9, 12, 14]]
private def figcBig0 : Fin 3 → List (Fin 17) :=
  ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [1, 10, 2, 9, 3, 8, 4, 7, 5, 14, 13],
    [0, 6, 1, 5, 2, 4, 11, 16, 8, 10, 7]]
private def figcColBase : Fin 17 → Fin 4 :=
  ![0, 1, 0, 1, 2, 3, 2, 1, 0, 2, 3, 1, 0, 3, 1, 2, 3]
private def figcColOdd : Fin 17 → Fin 4 :=
  ![0, 2, 1, 1, 3, 0, 1, 2, 1, 3, 3, 1, 0, 3, 1, 2, 3]
private def figcColEven : Fin 17 → Fin 4 :=
  ![0, 1, 3, 1, 0, 2, 3, 1, 3, 0, 2, 3, 1, 0, 3, 2, 0]
private def figcMatches : Fin 3 → Fin 3 → Fin 17 × Fin 17 :=
  ![![(0, 1), (14, 13), (2, 4)], ![(1, 2), (5, 14), (8, 10)], ![(5, 6), (4, 7), (11, 16)]]

private def figcExtSegs (t : ℕ) : Fin 3 → List (List (Fin 17 ⊕ (Fin 4 × Fin t)))
  | 0 => [[0, 1, 2].map Sum.inl, singlePath 17 t 1, [3].map Sum.inl, singlePath 17 t 3,
      [4, 5, 6, 7, 8].map Sum.inl, singlePath 17 t 2, [9].map Sum.inl,
      (singlePath 17 t 0).reverse, [10].map Sum.inl]
  | 1 => [[1, 10, 2].map Sum.inl, pairPath 17 t 0 1, [9, 3].map Sum.inl,
      (pairPath 17 t 3 2).reverse, [8, 4, 7, 5, 14, 13].map Sum.inl]
  | 2 => [[0, 6, 1, 5, 2, 4].map Sum.inl, pairPath 17 t 1 3, [11, 16].map Sum.inl,
      (pairPath 17 t 0 2).reverse, [8, 10, 7].map Sum.inl]

private def figcExtPs : Fin 3 → List ((Fin 17 ⊕ Fin 4) × (Fin 17 ⊕ Fin 4)) := fun i ↦
  [(figcTri1 i).map Sum.inl, (figcTri2 i).map Sum.inl,
    ((figcExtSegs 2 i).flatten).map proj4].flatMap cycPs

/-- `K₅`-free three-packing for `2C₃ ∪ C_x` (`x ≥ 11`). -/
public theorem exists_k5Free_threePacking_two_C3_Cx {x : ℕ} (hx : 11 ≤ x) :
    ∃ (V : Type u) (H : Fin 3 → SimpleGraph V),
      IsThreePacking (twoFactor [3, 3, x]) H ∧ (packingGraph H).CliqueFree 5 := by
  have hbase : ∃ (V₀ : Type 0) (H₀ : Fin 3 → SimpleGraph V₀),
      IsThreePacking (twoFactor [3, 3, x]) H₀ ∧ (packingGraph H₀).CliqueFree 5 := by
    have hxq : ∃ t q, q < 4 ∧ x = 11 + 4 * t + q :=
      ⟨(x - 11) / 4, (x - 11) % 4, Nat.mod_lt _ (by omega), by omega⟩
    rcases hxq with ⟨t, q, hq, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.mul_zero, Nat.add_zero]
      let ts : Fin 3 → List (List (Fin 17)) := fun i ↦ [figcTri1 i, figcTri2 i]
      let cs : Fin 3 → List (List (Fin 17)) := fun i ↦ ts i ++ [figcBig0 i]
      let ps : Fin 3 → List (Fin 17 × Fin 17) := fun i ↦ (cs i).flatMap cycPs
      have hnd : ∀ i : Fin 3, (ts i ++ [figcBig0 i]).flatten.Nodup := by decide
      have hcard : ∀ i : Fin 3,
          (ts i ++ [figcBig0 i]).flatten.length = Fintype.card (Fin 17) := by decide
      have h1 : ∀ i : Fin 3, (figcTri1 i).length = 3 := by decide
      have h2 : ∀ i : Fin 3, (figcTri2 i).length = 3 := by decide
      have hb : ∀ i : Fin 3, (figcBig0 i).length = 11 := by decide
      obtain ⟨hdisj, hk5⟩ := packing_of_baseCycles cs ps figcColBase (by decide) (by decide)
      let φ₀ : ∀ i : Fin 3, twoFactor ([3, 3] ++ [11]) ≃g cyclesGraph (ts i ++ [figcBig0 i]) :=
        fun i ↦ isoTwoFactorTriple (by decide) (by decide) (by decide)
          (figcTri1 i) (figcTri2 i) (figcBig0 i) (h1 i) (h2 i) (hb i) (hnd i) (hcard i)
      obtain ⟨V, _, H, _, hH, hk5', _⟩ := k5Free_subdivide_three_matchings.{0} [3, 3] ts figcBig0
        (by decide) hb hnd (isThreePacking_iff.mpr ⟨fun i ↦ ⟨φ₀ i⟩, hdisj⟩) hk5 φ₀
        (fun i x ↦ isoTwoFactorTriple_end_inl (by decide) (by decide) (by decide) _ _ _
          (h1 i) (h2 i) (hb i) (hnd i) (hcard i) x)
        figcMatches (by decide) (by decide)
        (fun r₁ r₂ hr i h ↦ by revert r₁ r₂ hr i h; decide) hq
      exact ⟨V, H, hH, hk5'⟩
    · have ht : 0 < t := Nat.pos_of_ne_zero ht0
      let ts : Fin 3 → List (List (Fin 17 ⊕ (Fin 4 × Fin t))) :=
        fun i ↦ [(figcTri1 i).map Sum.inl, (figcTri2 i).map Sum.inl]
      let big : Fin 3 → List (Fin 17 ⊕ (Fin 4 × Fin t)) := fun i ↦ (figcExtSegs t i).flatten
      have h1 : ∀ i : Fin 3,
          ((figcTri1 i).map Sum.inl : List (Fin 17 ⊕ (Fin 4 × Fin t))).length = 3 := by
        intro i; fin_cases i <;> rfl
      have h2 : ∀ i : Fin 3,
          ((figcTri2 i).map Sum.inl : List (Fin 17 ⊕ (Fin 4 × Fin t))).length = 3 := by
        intro i; fin_cases i <;> rfl
      have hbig : ∀ i : Fin 3, (big i).length = 11 + 4 * t := fun i ↦ by
        fin_cases i <;> dsimp only [big, figcExtSegs] <;>
          simp [singlePath_length, pairPath_length] <;> omega
      have hnd : ∀ i : Fin 3, (ts i ++ [big i]).flatten.Nodup := fun i ↦ by
        refine nodup_of_lefts_projK _ ?_ fun k ↦ ?_
        · fin_cases i <;> dsimp only [ts, big, figcExtSegs, figcTri1, figcTri2] <;> simp
        · fin_cases i <;> fin_cases k <;>
            dsimp only [ts, big, figcExtSegs, figcTri1, figcTri2] <;> simp [List.nodup_finRange]
      have hcard : ∀ i : Fin 3,
          (ts i ++ [big i]).flatten.length = Fintype.card (Fin 17 ⊕ (Fin 4 × Fin t)) := fun i ↦ by
        simp [ts, h1 i, h2 i, hbig i]; omega
      have hpack : ∀ (ev : Bool) (hev : (t % 2 == 0) = ev) (oldCol : Fin 17 → Fin 4),
          oldCol = (if ev then figcColEven else figcColOdd) →
          Pairwise (fun i j ↦ Disjoint (cyclesGraph (ts i ++ [big i]))
            (cyclesGraph (ts j ++ [big j]))) ∧
          (packingGraph (fun i ↦ cyclesGraph (ts i ++ [big i]))).CliqueFree 5 := by
        intro ev hev oldCol rfl
        refine packing_of_extCycles (fun i ↦ ts i ++ [big i]) figcExtPs
          (if ev then figcColEven else figcColOdd) (by decide) fun i L hL ↦ ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ts] at hL
        rcases hL with (rfl | rfl) | rfl
        · fin_cases i <;> cases ev <;> exact validExt_map_inl (by decide)
        · fin_cases i <;> cases ev <;> exact validExt_map_inl (by decide)
        · cases ev <;> fin_cases i
          · refine chainSegOk (by simp [figcExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ false hev 1 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ false hev 3 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ false hev 2 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_spRev ht _ false hev 0 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))))))) (by decide)
          · refine chainSegOk (by simp [figcExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
          · refine chainSegOk (by simp [figcExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ false hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
          · refine chainSegOk (by simp [figcExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ true hev 1 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ true hev 3 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_single ht _ true hev 2 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_spRev ht _ true hev 0 (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))))))) (by decide)
          · refine chainSegOk (by simp [figcExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
          · refine chainSegOk (by simp [figcExtSegs]) (by
              refine .cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_pair ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide))
                (.cons (segOk_ppRev ht _ true hev (by decide) (by decide))
                (.cons (segOk_inl _ _ rfl rfl (by decide)) .nil))))) (by decide)
      obtain ⟨hdisj, hk5⟩ := by
        cases hev : (t % 2 == 0)
        · exact hpack false hev figcColOdd rfl
        · exact hpack true hev figcColEven rfl
      let φ₀ : ∀ i : Fin 3,
          twoFactor ([3, 3] ++ [11 + 4 * t]) ≃g cyclesGraph (ts i ++ [big i]) :=
        fun i ↦ isoTwoFactorTriple (by decide) (by decide) (by omega)
          ((figcTri1 i).map Sum.inl) ((figcTri2 i).map Sum.inl) (big i) (h1 i) (h2 i) (hbig i)
          (hnd i) (hcard i)
      let m : Fin 3 → Fin 3 → (Fin 17 ⊕ (Fin 4 × Fin t)) × (Fin 17 ⊕ (Fin 4 × Fin t)) :=
        fun r i ↦ (Sum.inl (figcMatches r i).1, Sum.inl (figcMatches r i).2)
      have hm_mem : ∀ r i : Fin 3, m r i ∈ cycPs (big i) := fun r i ↦ by
        fin_cases r <;> fin_cases i
        · exact mem_cycPs_inl_seg [0, 1, 2] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [8, 4, 7, 5, 14, 13] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [0, 6, 1, 5, 2, 4] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [0, 1, 2] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [8, 4, 7, 5, 14, 13] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [8, 10, 7] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [4, 5, 6, 7, 8] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [8, 4, 7, 5, 14, 13] (by simp [figcExtSegs]) (by decide)
        · exact mem_cycPs_inl_seg [11, 16] (by simp [figcExtSegs]) (by decide)
      obtain ⟨V, _, H, _, hH, hk5', _⟩ := k5Free_subdivide_three_matchings.{0} [3, 3] ts big
        (by omega) hbig hnd (isThreePacking_iff.mpr ⟨fun i ↦ ⟨φ₀ i⟩, hdisj⟩) hk5 φ₀
        (fun i x ↦ isoTwoFactorTriple_end_inl (by decide) (by decide) (by omega) _ _ _
          (h1 i) (h2 i) (hbig i) (hnd i) (hcard i) x)
        m (fun r ↦ by
          fin_cases r <;> dsimp only [m, figcMatches] <;> exact nodup_inl6 _ _ _ _ _ _ (by decide))
        hm_mem
        (fun r₁ r₂ hr i h ↦ by
          dsimp only [m] at h
          have h' : s((figcMatches r₁ i).1, (figcMatches r₁ i).2) =
              s((figcMatches r₂ i).1, (figcMatches r₂ i).2) :=
            Sym2.map.injective (Sum.inl_injective (α := Fin 17) (β := Fin 4 × Fin t)) h
          clear h; revert r₁ r₂ hr i h'; decide) hq
      exact ⟨V, H, hH, hk5'⟩
  obtain ⟨V₀, H₀, hH₀, hk5₀⟩ := hbase
  let e : V₀ ≃ ULift.{u, 0} V₀ := Equiv.ulift.symm
  refine ⟨ULift.{u, 0} V₀, fun i ↦ (H₀ i).map e.toEmbedding, hH₀.congr_right e, fun S hS ↦ ?_⟩
  let φ := packingGraphMapIso H₀ e
  refine hk5₀ (S.map φ.symm.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simp [hS.card_eq]⟩
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  exact φ.symm.map_rel_iff.mpr (hS.1 ha' hb' fun h ↦ hab (congrArg φ.symm h))

end FiveK5FreeFamilies

end Papers.arxiv_2403_11721
