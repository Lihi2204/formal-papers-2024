module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Set.Card

/-!
# Fournier's Edge-Coloring Theorem for Graphs with Acyclic Maximum-Degree Subgraphs

Formalization of Fournier's sufficient condition for Class 1 edge-colorability, as used in Luis
Chahua and Juan Gutiérrez, *On Tuza's Conjecture in Dense Graphs* (`arXiv:2405.11409`), proved in
standard Lean axioms on `SimpleGraph` via Vizing fans and Kempe alternating chains.

## Main declarations

- `Papers.arxiv_2405_11409.colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree`: if the subgraph
  induced by the vertices of maximum degree in a finite simple graph `G` is acyclic, then
  `G.lineGraph` is `G.maxDegree`-colorable.
- `Papers.arxiv_2405_11409.chromaticNumber_lineGraph_eq_maxDegree_of_isAcyclic_maxDegree`: if the
  subgraph induced by the vertices of maximum degree in a finite simple graph `G` is acyclic, then
  `G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)`.

## Source correspondence

- `\label{prop:chi(G)=Delta(G)}` (`4partite.tex`, lines 226–229):
  `colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree`,
  `chromaticNumber_lineGraph_eq_maxDegree_of_isAcyclic_maxDegree`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### Partial proper edge colorings, Vizing fans, and Kempe chains -/

section FournierHelpers

variable {V κ : Type*}

private def IsProperPartial (G : SimpleGraph V) (c : Sym2 V → Option κ) : Prop :=
  (∀ e, (c e).isSome → e ∈ G.edgeSet) ∧
    ∀ v w₁ w₂ a, c s(v, w₁) = some a → c s(v, w₂) = some a → w₁ = w₂

private def IsFree (c : Sym2 V → Option κ) (v : V) (a : κ) : Prop :=
  ∀ w, c s(v, w) ≠ some a

private lemma isProperPartial_adj {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsProperPartial G c) {u v : V} {a : κ} (h : c s(u, v) = some a) : G.Adj u v :=
  hc.1 s(u, v) (by simp [h])

private lemma isProperPartial_update_none [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsProperPartial G c) (e₀ : Sym2 V) :
    IsProperPartial G (Function.update c e₀ none) := by
  refine ⟨fun e he ↦ by by_cases h : e = e₀ <;> simp_all [hc.1], fun v w₁ w₂ a h₁ h₂ ↦ ?_⟩
  by_cases h₁' : s(v, w₁) = e₀
  · simp [h₁'] at h₁
  · by_cases h₂' : s(v, w₂) = e₀
    · simp [h₂'] at h₂
    · exact hc.2 v w₁ w₂ a (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

private lemma isProperPartial_update_some [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsProperPartial G c) {x y : V} {a : κ}
    (hxy : G.Adj x y) (hx : IsFree c x a) (hy : IsFree c y a) :
    IsProperPartial G (Function.update c s(x, y) (some a)) := by
  have hfree_end : ∀ v w, s(v, w) = s(x, y) → ∀ w', c s(v, w') ≠ some a := fun v w hvw w' ↦
    (Sym2.mem_iff.mp (hvw ▸ Sym2.mem_mk_left v w : v ∈ s(x, y))).elim
      (fun h ↦ h ▸ hx w') (fun h ↦ h ▸ hy w')
  refine ⟨fun e he ↦ ?_, fun v w₁ w₂ b h₁ h₂ ↦ ?_⟩
  · by_cases h : e = s(x, y)
    · simpa [h] using hxy
    · exact hc.1 e (by simpa [h] using he)
  · by_cases h₁' : s(v, w₁) = s(x, y) <;> by_cases h₂' : s(v, w₂) = s(x, y)
    · refine (Sym2.eq_iff.mp (h₁'.trans h₂'.symm)).elim (fun h ↦ h.2) fun ⟨_, hw⟩ ↦ ?_
      have hdiag : s(x, y).IsDiag := by
        rw [← h₁', hw]
        exact Sym2.mk_isDiag_iff.mpr rfl
      exact (G.not_isDiag_of_mem_edgeSet (G.mem_edgeSet.mpr hxy) hdiag).elim
    · rw [h₁', Function.update_self] at h₁
      rw [Function.update_of_ne h₂'] at h₂
      exact (hfree_end v w₁ h₁' w₂ ((Option.some.inj h₁).symm ▸ h₂)).elim
    · rw [Function.update_of_ne h₁'] at h₁
      rw [h₂', Function.update_self] at h₂
      exact (hfree_end v w₂ h₂' w₁ ((Option.some.inj h₂).symm ▸ h₁)).elim
    · exact hc.2 v w₁ w₂ b (by simpa [h₁'] using h₁) (by simpa [h₂'] using h₂)

private lemma exists_isFree_of_sub {M : ℕ} {G : SimpleGraph V} {c : Sym2 V → Option (Fin M)}
    (_hc : IsProperPartial G c) {v : V} {U : Finset V} (hU : #U < M)
    (hmem : ∀ w a, c s(v, w) = some a → w ∈ U) : ∃ a : Fin M, IsFree c v a := by
  classical
  let used : Finset (Fin M) := Finset.univ.filter fun a ↦ ∃ w, c s(v, w) = some a
  have hle : #used ≤ #U := Finset.card_le_card_of_injOn
    (fun a ↦ if h : ∃ w, c s(v, w) = some a then h.choose else v)
    (fun a ha ↦ by
      have h := (Finset.mem_filter.mp ha).2
      simp only [h, ↓reduceDIte, Finset.mem_coe]
      exact hmem h.choose a h.choose_spec)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      have h₁ := (Finset.mem_filter.mp ha₁).2
      have h₂ := (Finset.mem_filter.mp ha₂).2
      simp only [h₁, h₂, ↓reduceDIte] at heq
      exact Option.some.inj (by rw [← h₁.choose_spec, heq, h₂.choose_spec]))
  have hlt : #used < #(Finset.univ : Finset (Fin M)) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hle hU
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, fun w hw ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, w, hw⟩)⟩

private def IsFan (G : SimpleGraph V) (c : Sym2 V → Option κ) (x : V) (F : List V) : Prop :=
  F.Nodup ∧ (∀ y ∈ F, G.Adj x y) ∧ F ≠ [] ∧
    (∀ h0 : F ≠ [], c s(x, F[0]'(List.length_pos_of_ne_nil h0)) = none) ∧
    ∀ (i : ℕ) (hi : i + 1 < F.length),
      ∃ a : κ, c s(x, F[i + 1]) = some a ∧ IsFree c (F[i]'(Nat.lt_of_succ_lt hi)) a

private lemma shiftFan_and_color {G : SimpleGraph V} (x : V) (β : κ) :
    ∀ (F : List V) (c : Sym2 V → Option κ) (hF : F ≠ []),
      IsProperPartial G c → IsFan G c x F → IsFree c x β → IsFree c (F.getLast hF) β →
      ∃ c' : Sym2 V → Option κ, IsProperPartial G c' ∧
        ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF)) ∨ (c e).isSome
  | [], _, hF, _, _, _, _ => (hF rfl).elim
  | [y₀], c, _, hc, hfan, hxβ, hyβ => by
    classical
    refine ⟨Function.update c s(x, y₀) (some β),
      isProperPartial_update_some hc (hfan.2.1 y₀ (by simp)) hxβ hyβ,
      fun e ↦ by by_cases he : e = s(x, y₀) <;> simp [he]⟩
  | y₀ :: y₁ :: rest, c, _, hc, hfan, hxβ, hyβ => by
    classical
    obtain ⟨hnodup, hadj, _, _, hstep⟩ := hfan
    obtain ⟨a₁, ha₁_col, ha₁_free⟩ := hstep 0 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ha₁_col ha₁_free
    have hy₀_notMem : y₀ ∉ y₁ :: rest := (List.nodup_cons.mp hnodup).1
    have hpair_ne : ∀ y ∈ y₁ :: rest, s(x, y) ≠ s(x, y₀) := fun y hy heq ↦
      (Sym2.eq_iff.mp heq).elim (fun ⟨_, h⟩ ↦ hy₀_notMem (h ▸ hy))
        fun ⟨h, _⟩ ↦ G.loopless.irrefl x (by simpa [← h] using hadj y₀ (by simp))
    let c₀ := Function.update c s(x, y₁) none
    have hc₀ : IsProperPartial G c₀ := isProperPartial_update_none hc s(x, y₁)
    have hc₀_x : IsFree c₀ x a₁ := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact h (by rw [hc.2 x w y₁ a₁ (by simpa [c₀, h] using hw) ha₁_col])
    have hc₀_y₀ : IsFree c₀ y₀ a₁ := fun w hw ↦ by
      by_cases h : s(y₀, w) = s(x, y₁)
      · simp [c₀, h] at hw
      · exact ha₁_free w (by simpa [c₀, h] using hw)
    let c₁ := Function.update c₀ s(x, y₀) (some a₁)
    have hc₁ : IsProperPartial G c₁ :=
      isProperPartial_update_some hc₀ (hadj y₀ (by simp)) hc₀_x hc₀_y₀
    have hc₁_free_of_ne : ∀ v, v ≠ x → v ≠ y₀ → ∀ γ, IsFree c v γ → IsFree c₁ v γ :=
      fun v hvx hvy₀ γ hfree w hw ↦ by
        have hne0 : s(v, w) ≠ s(x, y₀) := fun heq ↦
          (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left v w)).elim hvx hvy₀
        have hw0 : c₀ s(v, w) = some γ := by simpa [c₁, hne0] using hw
        by_cases hne1 : s(v, w) = s(x, y₁)
        · simp [c₀, hne1] at hw0
        · exact hfree w (by simpa [c₀, hne1] using hw0)
    have hxβ₁ : IsFree c₁ x β := fun w hw ↦ by
      by_cases h : s(x, w) = s(x, y₀)
      · exact hxβ y₁ ((Option.some.inj (by simpa [c₁, h] using hw)) ▸ ha₁_col)
      · have hw0 : c₀ s(x, w) = some β := by simpa [c₁, h] using hw
        by_cases h1 : s(x, w) = s(x, y₁)
        · simp [c₀, h1] at hw0
        · exact hxβ w (by simpa [c₀, h1] using hw0)
    have hfan₁ : IsFan G c₁ x (y₁ :: rest) := by
      refine ⟨(List.nodup_cons.mp hnodup).2, fun y hy ↦ hadj y (by simp [hy]),
        List.cons_ne_nil _ _, fun _ ↦ by simp [c₁, c₀, hpair_ne y₁ (by simp)], fun i hi ↦ ?_⟩
      obtain ⟨a, ha_col, ha_free⟩ := hstep (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at ha_col ha_free
      have hy_mem : rest[i]'(by simpa using hi) ∈ rest := List.getElem_mem _
      have he0 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₀) :=
        hpair_ne _ (List.mem_cons_of_mem y₁ hy_mem)
      have he1 : s(x, rest[i]'(by simpa using hi)) ≠ s(x, y₁) := fun heq ↦
        (Sym2.eq_iff.mp heq).elim
          (fun ⟨_, h⟩ ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ hy_mem))
          fun ⟨h, _⟩ ↦ G.loopless.irrefl x (by simpa [← h] using hadj y₁ (by simp))
      have hmem : (y₁ :: rest)[i]'(Nat.lt_of_succ_lt hi) ∈ y₁ :: rest := List.getElem_mem _
      exact ⟨a, by simp only [List.getElem_cons_succ]; simpa [c₁, c₀, he0, he1] using ha_col,
        hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hmem]))).symm
          (fun h ↦ hy₀_notMem (h ▸ hmem)) a ha_free⟩
    have hlast_mem : (y₁ :: rest).getLast (List.cons_ne_nil _ _) ∈ y₁ :: rest :=
      List.getLast_mem _
    have hyβ₁ : IsFree c₁ ((y₁ :: rest).getLast (List.cons_ne_nil _ _)) β :=
      hc₁_free_of_ne _ (G.ne_of_adj (hadj _ (by simp [hlast_mem]))).symm
        (fun h ↦ hy₀_notMem (h ▸ hlast_mem)) β
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hyβ)
    obtain ⟨c', hc', hsupp⟩ :=
      shiftFan_and_color x β (y₁ :: rest) c₁ (List.cons_ne_nil _ _) hc₁ hfan₁ hxβ₁ hyβ₁
    refine ⟨c', hc', fun e ↦ ?_⟩
    rw [hsupp e]
    simp only [List.getElem_cons_zero]
    by_cases he0 : e = s(x, y₀)
    · simp [he0, c₁]
    · by_cases he1 : e = s(x, y₁) <;> simp [c₁, c₀, he0, he1, ha₁_col]

private def kempeGraph (c : Sym2 V → Option κ) (α β : κ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (c s(u, v) = some α ∨ c s(u, v) = some β)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma kempeGraph_deg_le_two {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsProperPartial G c) (α β : κ) (z w₁ w₂ w₃ : V)
    (h₁ : (kempeGraph c α β).Adj z w₁) (h₂ : (kempeGraph c α β).Adj z w₂)
    (h₃ : (kempeGraph c α β).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂ <;> rcases h₃.2 with h₃ | h₃ <;> first
    | exact Or.inl (hc.2 z w₁ w₂ _ h₁ h₂)
    | exact Or.inr (Or.inl (hc.2 z w₁ w₃ _ h₁ h₃))
    | exact Or.inr (Or.inr (hc.2 z w₂ w₃ _ h₂ h₃))

private lemma eq_of_isPath_of_deg_le_two_aux {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : V} (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : V} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, _, .nil, .cons h₂ q', _, _, hr, _, hrq =>
    (hrq (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (ha _ _ h₂ hr ▸ q'.start_mem_support))).elim
  | u, _, .cons h₁ p', .nil, _, _, hr, hrp, _ =>
    (hrp (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (hb _ _ h₁ hr ▸ p'.start_mem_support))).elim
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦ hrp (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support))
    have hv₂r : r ≠ v₂ := fun h ↦ hrq (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support))
    have hv : v₁ = v₂ := (hdeg2 u r v₁ v₂ hr h₁ h₂).elim (fun h ↦ (hv₁r h).elim)
      fun h ↦ h.elim (fun h' ↦ (hv₂r h').elim) id
    subst hv
    exact eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1

private lemma not_reachable_both_of_deg_le_two {H : SimpleGraph V}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : V} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, H.Adj x w₁ → H.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ¬ H.Reachable x a ∨ ¬ H.Reachable x b := by
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath
  obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' =>
    cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv := hx _ _ h₁ h₂
      subst hv
      exact hab (eq_of_isPath_of_deg_le_two_aux hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.mp hp.support_nodup).1 (List.nodup_cons.mp hq.support_nodup).1)

private noncomputable def swapKempe [DecidableEq κ] (c : Sym2 V → Option κ) (α β : κ) (x : V)
    (e : Sym2 V) : Option κ := by
  classical
  exact if ∃ u ∈ e, (kempeGraph c α β).Reachable x u then (c e).map (Equiv.swap α β) else c e

private lemma swapKempe_apply_mk [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsProperPartial G c) (α β : κ) (x v w : V) :
    swapKempe c α β x s(v, w) = (c s(v, w)).map (by
      classical
      exact if (kempeGraph c α β).Reachable x v then (Equiv.swap α β : κ → κ) else id) := by
  classical
  unfold swapKempe
  by_cases hrv : (kempeGraph c α β).Reachable x v
  · simp [hrv]
  · simp only [hrv, ↓reduceIte, Option.map_id]
    split_ifs with hex
    · cases hcvw : c s(v, w) with
      | none => rfl
      | some γ =>
        by_cases hγ : γ = α ∨ γ = β
        · obtain ⟨u, hu, hru⟩ := hex
          have hadj : (kempeGraph c α β).Adj v w :=
            ⟨G.ne_of_adj (isProperPartial_adj hc hcvw),
              hγ.elim (fun h ↦ Or.inl (h ▸ hcvw)) (fun h ↦ Or.inr (h ▸ hcvw))⟩
          exact False.elim ((Sym2.mem_iff.mp hu).elim (fun h ↦ hrv (h ▸ hru))
            (fun h ↦ hrv ((h ▸ hru).trans hadj.symm.reachable)))
        · push Not at hγ
          simp [Equiv.swap_apply_of_ne_of_ne hγ.1 hγ.2]
    · rfl

private lemma swapKempe_isSome [DecidableEq κ] (c : Sym2 V → Option κ) (α β : κ) (x : V)
    (e : Sym2 V) : (swapKempe c α β x e).isSome ↔ (c e).isSome := by
  unfold swapKempe
  split_ifs <;> simp

private lemma isProperPartial_swapKempe [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsProperPartial G c) (α β : κ) (x : V) :
    IsProperPartial G (swapKempe c α β x) := by
  refine ⟨fun e he ↦ hc.1 e ((swapKempe_isSome c α β x e).mp he), fun v w₁ w₂ γ h₁ h₂ ↦ ?_⟩
  rw [swapKempe_apply_mk hc] at h₁ h₂
  cases hc₁ : c s(v, w₁) with
  | none => simp [hc₁] at h₁
  | some γ₁ =>
    cases hc₂ : c s(v, w₂) with
    | none => simp [hc₂] at h₂
    | some γ₂ =>
      simp only [hc₁, hc₂, Option.map_some, Option.some.injEq] at h₁ h₂
      have hinj : Function.Injective (by
          classical
          exact if (kempeGraph c α β).Reachable x v then (Equiv.swap α β : κ → κ) else id) := by
        split_ifs
        · exact (Equiv.swap α β).injective
        · exact Function.injective_id
      exact hc.2 v w₁ w₂ γ₁ hc₁ ((hinj (h₁.trans h₂.symm)) ▸ hc₂)

private lemma isFree_swapKempe_of_ne [DecidableEq κ] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    (hc : IsProperPartial G c) {α β γ : κ} (hγα : γ ≠ α) (hγβ : γ ≠ β) (x v : V)
    (hfree : IsFree c v γ) : IsFree (swapKempe c α β x) v γ := fun w hw ↦ by
  rw [swapKempe_apply_mk hc] at hw
  cases hcvw : c s(v, w) with
  | none => simp [hcvw] at hw
  | some δ =>
    simp only [hcvw, Option.map_some, Option.some.injEq] at hw
    split_ifs at hw
    · have hδ : δ = γ := by
        rw [← Equiv.swap_apply_self α β δ, hw, Equiv.swap_apply_of_ne_of_ne hγα hγβ]
      exact hfree w (hδ ▸ hcvw)
    · exact hfree w (hw ▸ hcvw)

private lemma isFree_swapKempe_of_not_reachable [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsProperPartial G c) {α β : κ} {x v : V}
    (hnot : ¬ (kempeGraph c α β).Reachable x v) {γ : κ} (hfree : IsFree c v γ) :
    IsFree (swapKempe c α β x) v γ := fun w hw ↦ by
  rw [swapKempe_apply_mk hc] at hw
  simp only [hnot, ↓reduceIte, Option.map_id] at hw
  exact hfree w hw

private lemma isFree_swapKempe_swap_of_reachable [DecidableEq κ] {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsProperPartial G c) {α β : κ} {x v : V}
    (hreach : (kempeGraph c α β).Reachable x v) {γ : κ} (hfree : IsFree c v γ) :
    IsFree (swapKempe c α β x) v (Equiv.swap α β γ) := fun w hw ↦ by
  rw [swapKempe_apply_mk hc] at hw
  simp only [hreach, ↓reduceIte] at hw
  cases hcvw : c s(v, w) with
  | none => simp [hcvw] at hw
  | some δ =>
    simp only [hcvw, Option.map_some, Option.some.injEq] at hw
    exact hfree w ((Equiv.swap α β).injective hw ▸ hcvw)

private lemma isFan_take {G : SimpleGraph V} {c : Sym2 V → Option κ} {x : V} {F : List V}
    (hF : IsFan G c x F) {m : ℕ} (hm : m < F.length) : IsFan G c x (F.take (m + 1)) := by
  obtain ⟨hnodup, hadj, hne, h0, hstep⟩ := hF
  have hlen : (F.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  refine ⟨hnodup.take, fun y hy ↦ hadj y (List.mem_of_mem_take hy), fun h ↦ by simp [h] at hlen,
    fun _ ↦ by simpa [List.getElem_take] using h0 hne, fun i hi ↦ ?_⟩
  simpa [List.getElem_take] using hstep i (lt_of_lt_of_le (by omega) hm)

private lemma exists_max_isFan [Finite V] {G : SimpleGraph V} {c : Sym2 V → Option κ}
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none) :
    ∃ F : List V, ∃ hF : IsFan G c x F, F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀ ∧
      ∀ F' : List V, ∀ hF' : IsFan G c x F',
        F'[0]'(List.length_pos_of_ne_nil hF'.2.2.1) = y₀ → F'.length ≤ F.length := by
  cases nonempty_fintype V
  classical
  let P : ℕ → Prop := fun n ↦ ∃ F : List V, ∃ hF : IsFan G c x F,
    F.length = n ∧ F[0]'(List.length_pos_of_ne_nil hF.2.2.1) = y₀
  have hP1 : P 1 :=
    ⟨[y₀], ⟨List.nodup_singleton y₀, fun y hy ↦ by simpa [List.mem_singleton.mp hy] using hxy₀,
      List.cons_ne_nil _ _, fun _ ↦ hnone, fun i hi ↦ by simp at hi⟩, rfl, rfl⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_lt_succ (Fintype.card_pos_iff.mpr ⟨x⟩)), hP1⟩⟩
  obtain ⟨F, hF, hFlen, hF0⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  exact ⟨F, hF, hF0, fun F' hF' hF'0 ↦ hFlen ▸ Finset.le_max' S F'.length (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hF'.1.length_le_card), F', hF', rfl, hF'0⟩)⟩

private lemma recolor_via_kempe {G : SimpleGraph V}
    {c : Sym2 V → Option κ} (hc : IsProperPartial G c) {x : V} {F : List V} (hF : IsFan G c x F)
    {α β : κ} (hα : IsFree c x α) (hβ : IsFree c (F.getLast hF.2.2.1) β)
    {j' : ℕ} (hj : j' + 1 < F.length) (hz_col : c s(x, F[j' + 1]) = some β) :
    ∃ c' : Sym2 V → Option κ, IsProperPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = s(x, F[0]'(List.length_pos_of_ne_nil hF.2.2.1)) ∨ (c e).isSome := by
  classical
  have hFne : F ≠ [] := hF.2.2.1
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  have hj'_lt : j' < F.length := Nat.lt_of_succ_lt hj
  let yj := F[j']'hj'_lt
  let yk := F.getLast hFne
  have hyj_free_β : IsFree c yj β := by
    obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 j' hj
    exact (Option.some.inj (ha_col.symm.trans hz_col)) ▸ ha_free
  let c' := swapKempe c α β x
  have hc' : IsProperPartial G c' := isProperPartial_swapKempe hc α β x
  have hc'_supp : ∀ e, (c' e).isSome ↔ (c e).isSome := swapKempe_isSome c α β x
  have hxβ' : IsFree c' x β := by
    simpa [c'] using isFree_swapKempe_swap_of_reachable hc
      (SimpleGraph.Reachable.refl (G := kempeGraph c α β) (u := x)) hα
  have hc'_at_x_ne : ∀ i (hi : i < F.length), i ≠ j' + 1 → ∀ a, c s(x, F[i]) = some a →
      a ≠ α ∧ a ≠ β ∧ c' s(x, F[i]) = some a := fun i hi hne a ha ↦ by
    have haα : a ≠ α := fun h ↦ hα F[i] (h ▸ ha)
    have haβ : a ≠ β := fun h ↦
      hne ((List.Nodup.getElem_inj_iff hF.1).mp (hc.2 x F[i] F[j' + 1] β (h ▸ ha) hz_col))
    refine ⟨haα, haβ, ?_⟩
    dsimp only [c']
    rw [swapKempe_apply_mk hc α β x x F[i]]
    simp [ha, Equiv.swap_apply_of_ne_of_ne haα haβ]
  by_cases hreach : (kempeGraph c α β).Reachable x yj
  · have hyj_ne_yk : yj ≠ yk := by
      have hyk_eq : yk = F[F.length - 1]'(Nat.sub_lt hFpos Nat.one_pos) :=
        List.getLast_eq_getElem hFne
      rw [hyk_eq]
      intro heq
      have := (List.Nodup.getElem_inj_iff hF.1).mp heq
      omega
    have hnot_reach_yk : ¬ (kempeGraph c α β).Reachable x yk :=
      (not_reachable_both_of_deg_le_two (kempeGraph_deg_le_two hc α β)
        (G.ne_of_adj (hF.2.1 yj (List.getElem_mem _)))
        (G.ne_of_adj (hF.2.1 yk (List.getLast_mem _))) hyj_ne_yk
        (fun w₁ w₂ h₁ h₂ ↦ hc.2 x w₁ w₂ β (h₁.2.resolve_left (hα w₁)) (h₂.2.resolve_left (hα w₂)))
        (fun w₁ w₂ h₁ h₂ ↦ hc.2 yj w₁ w₂ α
          (h₁.2.resolve_right (hyj_free_β w₁)) (h₂.2.resolve_right (hyj_free_β w₂)))
        (fun w₁ w₂ h₁ h₂ ↦ hc.2 yk w₁ w₂ α
          (h₁.2.resolve_right (hβ w₁)) (h₂.2.resolve_right (hβ w₂)))).resolve_left
        (not_not.mpr hreach)
    have hF' : IsFan G c' x F := by
      refine ⟨hF.1, hF.2.1, hFne, fun _ ↦ ?_, fun i hi ↦ ?_⟩
      · dsimp only [c']
        rw [swapKempe_apply_mk hc α β x x (F[0]'hFpos)]
        simp [hF.2.2.2.1 hFne]
      · by_cases hij : i + 1 = j' + 1
        · have hi_eq : i = j' := Nat.succ.inj hij
          refine ⟨α, ?_, ?_⟩
          · dsimp only [c']
            rw [swapKempe_apply_mk hc α β x x F[i + 1]]
            have hcol : c s(x, F[i + 1]) = some β := by simpa [hi_eq] using hz_col
            simp [hcol]
          · have hfi : F[i]'(Nat.lt_of_succ_lt hi) = yj := by congr 1
            simpa [c', hfi] using isFree_swapKempe_swap_of_reachable hc hreach hyj_free_β
        · obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 i hi
          obtain ⟨haα, haβ, ha_col'⟩ := hc'_at_x_ne (i + 1) hi hij a ha_col
          exact ⟨a, ha_col', isFree_swapKempe_of_ne hc haα haβ x _ ha_free⟩
    obtain ⟨c'', hc'', hsupp''⟩ := shiftFan_and_color x β F c' hFne hc' hF' hxβ'
      (isFree_swapKempe_of_not_reachable hc hnot_reach_yk hβ)
    exact ⟨c'', hc'', fun e ↦ by simpa [hc'_supp e] using hsupp'' e⟩
  · let F₁ := F.take (j' + 1)
    have hF₁_len : F₁.length = j' + 1 := List.length_take_of_le (Nat.le_of_lt hj)
    have hF₁_ne : F₁ ≠ [] := fun h ↦ by simp [h] at hF₁_len
    have hF₁_0 : F₁[0]'(List.length_pos_of_ne_nil hF₁_ne) = F[0]'hFpos := by
      simp [F₁, List.getElem_take]
    have hF₁_last : F₁.getLast hF₁_ne = yj := by
      rw [List.getLast_eq_getElem]
      simp only [F₁, List.getElem_take]
      congr 1
      rw [List.length_take_of_le (Nat.le_of_lt hj)]
      omega
    have hF₁_fan : IsFan G c' x F₁ := by
      have hF₁_orig := isFan_take hF hj'_lt
      refine ⟨hF₁_orig.1, hF₁_orig.2.1, hF₁_ne, fun _ ↦ ?_, fun i hi ↦ ?_⟩
      · have hnone₁ := hF₁_orig.2.2.2.1 hF₁_ne
        dsimp only [c']
        rw [swapKempe_apply_mk hc α β x x _, hnone₁]
        rfl
      · have hi_lt : i + 1 < j' + 1 := by omega
        obtain ⟨a, ha_col, ha_free⟩ := hF.2.2.2.2 i (lt_trans hi_lt hj)
        obtain ⟨haα, haβ, ha_col'⟩ := hc'_at_x_ne (i + 1) (lt_trans hi_lt hj) (ne_of_lt hi_lt) a
          ha_col
        exact ⟨a, by simpa [F₁, List.getElem_take] using ha_col',
          by simpa [F₁, List.getElem_take] using isFree_swapKempe_of_ne hc haα haβ x _ ha_free⟩
    obtain ⟨c'', hc'', hsupp''⟩ := shiftFan_and_color x β F₁ c' hF₁_ne hc' hF₁_fan hxβ'
      (hF₁_last ▸ isFree_swapKempe_of_not_reachable hc hreach hyj_free_β)
    exact ⟨c'', hc'', fun e ↦ by simpa [hF₁_0, hc'_supp e] using hsupp'' e⟩

private lemma extend_leaf_edge [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ}
    (hdeg : ∀ v, G.degree v ≤ M) {c : Sym2 V → Option (Fin M)} (hc : IsProperPartial G c)
    {x y₀ : V} (hxy₀ : G.Adj x y₀) (hnone : c s(x, y₀) = none)
    (hnei : ∀ y, G.Adj x y → y ≠ y₀ → G.degree y < M) :
    ∃ c' : Sym2 V → Option (Fin M), IsProperPartial G c' ∧
      ∀ e, (c' e).isSome ↔ e = s(x, y₀) ∨ (c e).isSome := by
  classical
  have hfree_uncol : ∀ {u w₀ : V}, G.Adj u w₀ → c s(u, w₀) = none →
      ∃ a : Fin M, IsFree c u a := by
    intro u w₀ huw₀ hnone'
    have hmem : w₀ ∈ G.neighborFinset u := (G.mem_neighborFinset u w₀).mpr huw₀
    have hpos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w₀, hmem⟩
    have hlt : #((G.neighborFinset u).erase w₀) < M := by
      rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      have := hdeg u
      omega
    exact exists_isFree_of_sub hc hlt fun w a hw ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ by simp [h, hnone'] at hw,
        (G.mem_neighborFinset u w).mpr (isProperPartial_adj hc hw)⟩
  obtain ⟨F, hF, hF0, hFmax⟩ := exists_max_isFan hxy₀ hnone
  have hFne : F ≠ [] := hF.2.2.1
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  obtain ⟨α, hα⟩ := hfree_uncol hxy₀ hnone
  have hyk_adj : G.Adj x (F.getLast hFne) := hF.2.1 _ (List.getLast_mem hFne)
  obtain ⟨β, hβ⟩ : ∃ β : Fin M, IsFree c (F.getLast hFne) β := by
    by_cases heq : F.getLast hFne = y₀
    · exact heq.symm ▸ hfree_uncol hxy₀.symm (by simpa [Sym2.eq_swap] using hnone)
    · refine exists_isFree_of_sub hc ?_
        fun w a hw ↦ (G.mem_neighborFinset _ w).mpr (isProperPartial_adj hc hw)
      rw [G.card_neighborFinset_eq_degree]
      exact hnei _ hyk_adj heq
  by_cases hxβ : IsFree c x β
  · obtain ⟨c', hc', hsupp⟩ := shiftFan_and_color x β F c hFne hc hF hxβ hβ
    exact ⟨c', hc', fun e ↦ by simpa [hF0] using hsupp e⟩
  · simp only [IsFree, not_forall, Classical.not_not] at hxβ
    obtain ⟨z, hz_col⟩ := hxβ
    have hz_mem : z ∈ F := by
      by_contra hz_not
      have hF' : IsFan G c x (F ++ [z]) := by
        refine ⟨List.nodup_append.mpr ⟨hF.1, List.nodup_singleton z,
          fun v hv w hw ↦ by rw [List.mem_singleton.mp hw]; exact fun h ↦ hz_not (h ▸ hv)⟩,
          fun y hy ↦ (List.mem_append.mp hy).elim (hF.2.1 y)
            (fun h ↦ (List.mem_singleton.mp h) ▸ isProperPartial_adj hc hz_col),
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          fun _ ↦ by simpa [List.getElem_append_left hFpos] using hF.2.2.2.1 hFne, fun i hi ↦ ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < F.length
        · simp only [List.getElem_append_left hil, List.getElem_append_left (Nat.lt_of_succ_lt hil)]
          exact hF.2.2.2.2 i hil
        · have hieq : i + 1 = F.length := by omega
          have hi_lt : i < F.length := by omega
          have hlast : F[i]'hi_lt = F.getLast hFne := by
            rw [List.getLast_eq_getElem]
            congr 1
            omega
          exact ⟨β, by simp [hieq, hz_col],
            by simpa [List.getElem_append_left hi_lt, hlast] using hβ⟩
      have hle := hFmax (F ++ [z]) hF' (by simpa [List.getElem_append_left hFpos] using hF0)
      simp at hle
    obtain ⟨j, hj, hFj⟩ := List.getElem_of_mem hz_mem
    have hj_ne : j ≠ 0 := fun h0 ↦ by
      subst h0
      have hnone_z : c s(x, z) = none := hFj ▸ hF.2.2.2.1 hFne
      simp [hz_col] at hnone_z
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
    obtain ⟨c', hc', hsupp⟩ := recolor_via_kempe hc hF hα hβ hj (hFj.symm ▸ hz_col)
    exact ⟨c', hc', fun e ↦ by simpa [hF0] using hsupp e⟩

private lemma exists_degree_le_one_of_isAcyclic {W : Type*} [Fintype W] [Nonempty W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : F.IsAcyclic) : ∃ v : W, F.degree v ≤ 1 := by
  classical
  by_contra! hgt
  have hsum : 2 * Fintype.card W ≤ ∑ v : W, F.degree v := by
    simpa [mul_comm] using Finset.card_nsmul_le_sum Finset.univ (fun v ↦ F.degree v) 2
      (fun v _ ↦ hgt v)
  rw [F.sum_degrees_eq_twice_card_edges] at hsum
  have : Nonempty F.ConnectedComponent := ⟨F.connectedComponentMk (Classical.arbitrary W)⟩
  have hcc_pos : 0 < Nat.card F.ConnectedComponent := Nat.card_pos
  have hncard := hF.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card (α := W), ← F.coe_edgeFinset, Set.ncard_coe_finset] at hncard
  omega

private lemma colorable_lineGraph_of_degree_le_of_isAcyclic {V : Type*} [Fintype V] {M : ℕ}
    (hM : 0 < M) : ∀ (n : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = n → (∀ v, H.degree v ≤ M) →
      (H.induce {v : V | H.degree v = M}).IsAcyclic → H.lineGraph.Colorable M := by
  intro n
  refine Nat.strongRecOn n fun n ih H _ hn hdeg hacyc ↦ ?_
  classical
  by_cases hS : ∃ v : V, H.degree v = M
  · let S : Set V := {v : V | H.degree v = M}
    have _ : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    obtain ⟨x, hxdeg⟩ := exists_degree_le_one_of_isAcyclic (H.induce S) hacyc
    have huniq : ∀ y₁ y₂, H.degree y₁ = M → H.degree y₂ = M →
        H.Adj x.1 y₁ → H.Adj x.1 y₂ → y₁ = y₂ := fun y₁ y₂ hy₁ hy₂ hadj₁ hadj₂ ↦
      congrArg Subtype.val (Finset.card_le_one.mp hxdeg ⟨y₁, hy₁⟩
        (((H.induce S).mem_neighborFinset x ⟨y₁, hy₁⟩).mpr hadj₁) ⟨y₂, hy₂⟩
        (((H.induce S).mem_neighborFinset x ⟨y₂, hy₂⟩).mpr hadj₂))
    obtain ⟨y₀, hxy₀, hnei⟩ :
        ∃ y₀, H.Adj x.1 y₀ ∧ ∀ y, H.Adj x.1 y → y ≠ y₀ → H.degree y < M := by
      by_cases hexM : ∃ y₀, H.Adj x.1 y₀ ∧ H.degree y₀ = M
      · obtain ⟨y₀, hy₀_adj, hy₀_deg⟩ := hexM
        exact ⟨y₀, hy₀_adj, fun y hy hne ↦ lt_of_le_of_ne (hdeg y) fun hyM ↦
          hne (huniq y y₀ hyM hy₀_deg hy hy₀_adj)⟩
      · have hpos : 0 < #(H.neighborFinset x.1) := by
          rw [H.card_neighborFinset_eq_degree, x.2]
          exact hM
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
        exact ⟨y₀, (H.mem_neighborFinset x.1 y₀).mp hy₀, fun y hy _ ↦
          lt_of_le_of_ne (hdeg y) fun hyM ↦ hexM ⟨y, hy, hyM⟩⟩
    let H' : SimpleGraph V := H.deleteEdges {s(x.1, y₀)}
    have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
    have hdeg' : ∀ v, H'.degree v ≤ H.degree v := fun v ↦ by
      rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦
        (H.mem_neighborFinset v w).mpr (hle ((H'.mem_neighborFinset v w).mp hw))
    have hlt_edges : #H'.edgeFinset < n := by
      rw [← hn]
      refine Finset.card_lt_card
        ⟨fun e he ↦ H.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (H'.mem_edgeFinset.mp he)),
          fun hsub ↦ ?_⟩
      have hmem : s(x.1, y₀) ∈ H'.edgeFinset := hsub (H.mem_edgeFinset.mpr hxy₀)
      simpa [H', SimpleGraph.deleteEdges] using H'.mem_edgeFinset.mp hmem
    have hacyc' : (H'.induce {v : V | H'.degree v = M}).IsAcyclic := by
      let f : H'.induce {v : V | H'.degree v = M} →g H.induce S :=
        { toFun := fun u ↦ ⟨u.1, le_antisymm (hdeg u.1) (by
            have hd := hdeg' u.1
            rw [u.2] at hd
            exact hd)⟩
          map_rel' := fun hadj ↦ hle hadj }
      exact hacyc.comap f (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → V) h))
    obtain ⟨lab', hlab'⟩ := H'.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
      (ih #H'.edgeFinset hlt_edges H' rfl (fun v ↦ (hdeg' v).trans (hdeg v)) hacyc')
    let c : Sym2 V → Option (Fin M) := fun e ↦
      if he : e ∈ H'.edgeSet then some (lab' ⟨e, he⟩) else none
    have hc : IsProperPartial H c := by
      refine ⟨fun e he ↦ ?_, fun v w₁ w₂ a h₁ h₂ ↦ ?_⟩
      · by_cases hmem : e ∈ H'.edgeSet
        · exact SimpleGraph.edgeSet_mono hle hmem
        · simp [c, hmem] at he
      · by_cases hm₁ : s(v, w₁) ∈ H'.edgeSet <;> by_cases hm₂ : s(v, w₂) ∈ H'.edgeSet
        · simp only [c, hm₁, hm₂, ↓reduceDIte, Option.some.injEq] at h₁ h₂
          exact (H'.isProperEdgeColoring_iff_forall_adj.mp hlab') v w₁ w₂ hm₁ hm₂
            (h₁.trans h₂.symm)
        · simp [c, hm₂] at h₂
        · simp [c, hm₁] at h₁
        · simp [c, hm₁] at h₁
    obtain ⟨c', hc', hsupp⟩ := extend_leaf_edge hdeg hc hxy₀ (by simp [c, H']) hnei
    have htot : ∀ e ∈ H.edgeSet, (c' e).isSome := fun e he ↦ by
      rw [hsupp]
      by_cases heq : e = s(x.1, y₀)
      · exact Or.inl heq
      · have he' : e ∈ H'.edgeSet := by simp [H', he, heq]
        exact Or.inr (by simp [c, he'])
    refine H.colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
      ⟨fun e ↦ (c' e.1).get (htot e.1 e.2), H.isProperEdgeColoring_iff_forall_adj.mpr ?_⟩
    intro v w₁ w₂ h₁ h₂ hcol
    exact hc'.2 v w₁ w₂ ((c' s(v, w₁)).get (htot s(v, w₁) h₁))
      (Option.some_get _).symm (hcol ▸ (Option.some_get _).symm)
  · push Not at hS
    have hcol := H.colorable_lineGraph_add_one_of_forall_degree_le (M - 1) fun v ↦ by
      have := lt_of_le_of_ne (hdeg v) (hS v)
      omega
    rwa [Nat.sub_add_cancel hM] at hcol

end FournierHelpers

/-! ### Main theorems -/

/-- **Fournier's Edge-Coloring Theorem**: if the subgraph induced by the vertices of maximum degree
in a finite simple graph `G` is acyclic, then `G.lineGraph` is `G.maxDegree`-colorable. -/
theorem colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : (G.induce {v : V | G.degree v = G.maxDegree}).IsAcyclic) :
    G.lineGraph.Colorable G.maxDegree := by
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · have hbot : G = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have h1 : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have h2 : G.degree u ≤ 0 := h0 ▸ G.degree_le_maxDegree u
      omega
    subst hbot
    rw [h0]
    exact ⟨SimpleGraph.Coloring.mk (fun e ↦ False.elim (by simpa using e.2)) fun {e₁ _} _ ↦
      False.elim (by simpa using e₁.2)⟩
  · classical
    exact colorable_lineGraph_of_degree_le_of_isAcyclic hpos #G.edgeFinset G rfl
      G.degree_le_maxDegree hacyc

/-- **Fournier's Chromatic Index Formula**: if the subgraph induced by the vertices of maximum
degree in a finite simple graph `G` is acyclic, then
`G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)`. -/
theorem chromaticNumber_lineGraph_eq_maxDegree_of_isAcyclic_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : (G.induce {v : V | G.degree v = G.maxDegree}).IsAcyclic) :
    G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) :=
  le_antisymm (colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree G hacyc).chromaticNumber_le
    G.maxDegree_le_chromaticNumber_lineGraph

end Papers.arxiv_2405_11409
