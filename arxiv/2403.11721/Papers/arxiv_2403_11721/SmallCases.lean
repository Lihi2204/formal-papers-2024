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

public import Papers.arxiv_2403_11721.Basic

import Mathlib.Tactic.FinCases

/-!
# Non-Uniqueness for the 46 Small 2-Factors

This module formalizes Section 5 (`Remaining_small_cases`) of `arXiv:2403.11721` (`main.tex`,
lines 379–581), establishing `HasTwoDistinctThreePackings (twoFactor L)` for all 46 small
2-factors in Tables 1 and 2 (including the three non-Oberwolfach cases `C₄ ∪ C₅`, `2C₃ ∪ C₅`, and
`4C₃` illustrated in Figures 4, 5, and 6), together with the four additional `k = 3` small
2-factors (`C₃ ∪ 2C₅`, `C₃ ∪ C₅ ∪ C₆`, `C₃ ∪ 2C₆`, `C₄ ∪ 2C₆`) omitted from `main.tex:205-212`
and Table 2, and the corresponding `HasThreePacking` corollaries used in `Lemma eg`.

## Main declarations

- `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C3_C6` ..
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_five_C3`: explicit pairs of
  non-isomorphic three-copy packings for all 46 small 2-factors from Tables 1–2, distinguished by
  vertex triangle multiplicities (45 cases) and codegree-4 neighbor counts (`C₅ ∪ C₆`).
- `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C3_two_C5`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C3_C5_C6`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C3_two_C6`,
  `Papers.arxiv_2403_11721.hasTwoDistinctThreePackings_C4_two_C6`: explicit pairs of
  non-isomorphic three-copy packings for the four `k = 3` cases omitted from `main.tex:205-212`
  and Table 2.
- `Papers.arxiv_2403_11721.hasThreePacking_C4_C5`,
  `Papers.arxiv_2403_11721.hasThreePacking_two_C3_C5`,
  `Papers.arxiv_2403_11721.hasThreePacking_four_C3`: existence of three-copy packings for the
  three small non-Oberwolfach cases.

## Source correspondence

- `main.tex:409-494` (Table 1) and `fig4.eps`, `fig5.eps`: first 24 small 2-factors.
- `main.tex:496-581` (Table 2) and `fig6.eps`: remaining 22 small 2-factors.
- `main.tex:205-212, 496-581`: four additional `k = 3` cases omitted from the Section 3 list and
  Table 2.

## Formalization Notes

See `README.md#formalization-notes` item 7 (`main.tex:205-212` and Table 2) regarding the four
omitted `k = 3` cases.
-/

namespace Papers.arxiv_2403_11721

open SimpleGraph Finset

section CycleListInfrastructure

private def cyclePairsAux (first : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [x] => [(x, first)]
  | x :: y :: rest => (x, y) :: cyclePairsAux first (y :: rest)

private def cycleEdges : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: rest => cyclePairsAux a (a :: rest)

private def cyclesEdges (cs : List (List ℕ)) : List (ℕ × ℕ) :=
  cs.flatMap cycleEdges

private def edgesOfPacking (p : Fin 3 → List (List ℕ)) : List (ℕ × ℕ) :=
  cyclesEdges (p 0) ++ cyclesEdges (p 1) ++ cyclesEdges (p 2)

private def hasEdgeBool (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  es.any fun p ↦ (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

private lemma hasEdgeBool_symm (es : List (ℕ × ℕ)) (a b : ℕ) :
    hasEdgeBool es a b = hasEdgeBool es b a := by
  simp only [hasEdgeBool, Bool.or_comm]

private lemma hasEdgeBool_iff (es : List (ℕ × ℕ)) (a b : ℕ) :
    hasEdgeBool es a b = true ↔ (a, b) ∈ es ∨ (b, a) ∈ es := by
  simp only [hasEdgeBool, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(a, b), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), h, Or.inr ⟨rfl, rfl⟩⟩

private lemma hasEdgeBool_append (es₁ es₂ : List (ℕ × ℕ)) (a b : ℕ) :
    hasEdgeBool (es₁ ++ es₂) a b = (hasEdgeBool es₁ a b || hasEdgeBool es₂ a b) := by
  simp [hasEdgeBool, List.any_append]

private lemma mem_cyclePairsAux_mem :
    ∀ (l : List ℕ) (first x y : ℕ),
      (x, y) ∈ cyclePairsAux first l → x ∈ l ∧ (y ∈ l ∨ y = first)
  | [], _, _, _, h => by simp [cyclePairsAux] at h
  | [z], first, x, y, h => by
    simp only [cyclePairsAux, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simp, Or.inr rfl⟩
  | z :: w :: rest, first, x, y, h => by
    simp only [cyclePairsAux, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨by simp, Or.inl (by simp)⟩
    · obtain ⟨hx, hy⟩ := mem_cyclePairsAux_mem (w :: rest) first x y h
      exact ⟨List.mem_cons_of_mem _ hx, hy.imp (List.mem_cons_of_mem _) id⟩

private lemma mem_cycleEdges_mem {c : List ℕ} {x y : ℕ} (h : (x, y) ∈ cycleEdges c) :
    x ∈ c ∧ y ∈ c := by
  cases c with
  | nil => simp [cycleEdges] at h
  | cons a rest =>
    obtain ⟨hx, hy⟩ := mem_cyclePairsAux_mem (a :: rest) a x y h
    exact ⟨hx, hy.elim id (fun hy ↦ hy ▸ List.mem_cons_self)⟩

private lemma mem_cyclePairsAux_iff :
    ∀ (l : List ℕ) (hl : l ≠ []) (first x y : ℕ),
      (x, y) ∈ cyclePairsAux first l ↔
        (∃ (i : ℕ) (hi : i + 1 < l.length), x = l[i] ∧ y = l[i + 1]) ∨
          (x = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl) Nat.one_pos) ∧
            y = first)
  | [], hl, _, _, _ => (hl rfl).elim
  | [z], _, first, x, y => by
    simp only [cyclePairsAux, List.mem_singleton, Prod.mk.injEq, List.length_singleton]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨i, hi, _⟩ | ⟨rfl, rfl⟩)
      · omega
      · exact ⟨rfl, rfl⟩
  | z :: w :: rest, _, first, x, y => by
    have hne : w :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := mem_cyclePairsAux_iff (w :: rest) hne first x y
    simp only [cyclePairsAux, List.mem_cons, Prod.mk.injEq]
    rw [ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨0, by simp, rfl, rfl⟩
      · exact Or.inl ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, rfl, rfl⟩
      · refine Or.inr ⟨?_, rfl⟩
        simp
    · rintro (⟨i, hi, hx, hy⟩ | ⟨hx, hy⟩)
      · cases i with
        | zero => exact Or.inl ⟨hx, hy⟩
        | succ j => exact Or.inr (Or.inl ⟨j, by simpa using hi, hx, hy⟩)
      · refine Or.inr (Or.inr ⟨?_, hy⟩)
        simpa using hx

private lemma mem_cycleEdges_iff {c : List ℕ} (hc : c ≠ []) (x y : ℕ) :
    (x, y) ∈ cycleEdges c ↔
      ∃ i : Fin c.length, x = c[i.val] ∧ y = c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos) := by
  cases c with
  | nil => exact (hc rfl).elim
  | cons a rest =>
    change (x, y) ∈ cyclePairsAux a (a :: rest) ↔ _
    rw [mem_cyclePairsAux_iff (a :: rest) (List.cons_ne_nil _ _) a x y]
    constructor
    · rintro (⟨i, hi, rfl, rfl⟩ | ⟨hx, hy⟩)
      · refine ⟨⟨i, by omega⟩, rfl, ?_⟩
        congr 1
        exact (Nat.mod_eq_of_lt hi).symm
      · refine ⟨⟨(a :: rest).length - 1, by simp⟩, hx, ?_⟩
        simp [hy]
    · rintro ⟨i, rfl, rfl⟩
      by_cases hlast : i.val + 1 < (a :: rest).length
      · refine Or.inl ⟨i.val, hlast, rfl, ?_⟩
        congr 1
        exact Nat.mod_eq_of_lt hlast
      · have hi_eq : i.val = (a :: rest).length - 1 := by omega
        refine Or.inr ⟨by simp [hi_eq], ?_⟩
        have hmod : (i.val + 1) % (a :: rest).length = 0 := by
          rw [hi_eq, Nat.sub_add_cancel (by simp), Nat.mod_self]
        simp only [List.length_cons] at hmod ⊢
        simp [hmod]

private lemma cyclesEdges_cons (c : List ℕ) (rest : List (List ℕ)) :
    cyclesEdges (c :: rest) = cycleEdges c ++ cyclesEdges rest :=
  rfl

private def adjInCyclesBool (n : ℕ) (cs : List (List ℕ)) (u v : Fin n) : Bool :=
  u.val != v.val && hasEdgeBool (cyclesEdges cs) (u.val + 1) (v.val + 1)

private def graphFromCycles (n : ℕ) (cs : List (List ℕ)) : SimpleGraph (Fin n) where
  Adj u v := adjInCyclesBool n cs u v = true
  symm.symm _ _ h := by
    simpa [adjInCyclesBool, hasEdgeBool_symm, bne_comm] using h
  loopless := ⟨fun u h ↦ by simp [adjInCyclesBool] at h⟩

private instance instDecidableRelGraphFromCyclesAdj (n : ℕ) (cs : List (List ℕ)) :
    DecidableRel (graphFromCycles n cs).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjInCyclesBool n cs u v = true))

private def allDistinctBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinctBool xs

private lemma allDistinctBool_eq_true_iff (l : List ℕ) :
    allDistinctBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [allDistinctBool]
  | cons x xs ih =>
    simp [allDistinctBool, List.nodup_cons, ih]

private def validCyclesBool (n : ℕ) (cs : List (List ℕ)) : Bool :=
  cs.all (fun c ↦ 3 ≤ c.length) &&
  (let vs := cs.flatten
   vs.length == n && allDistinctBool vs && vs.all (fun x ↦ 1 ≤ x && x ≤ n))

private def vertexOfCycleList :
    (cs : List (List ℕ)) → TwoFactorVertex (cs.map List.length) → ℕ
  | [], v => v.elim
  | c :: _, Sum.inl i => c[i.val]'(i.isLt)
  | _ :: rest, Sum.inr v => vertexOfCycleList rest v

private lemma vertexOfCycleList_mem :
    ∀ (cs : List (List ℕ)) (v : TwoFactorVertex (cs.map List.length)),
      vertexOfCycleList cs v ∈ cs.flatten
  | [], v => v.elim
  | _ :: _, Sum.inl i => List.mem_append_left _ (List.getElem_mem i.isLt)
  | _ :: rest, Sum.inr v => List.mem_append_right _ (vertexOfCycleList_mem rest v)

private lemma vertexOfCycleList_injective :
    ∀ (cs : List (List ℕ)), cs.flatten.Nodup → Function.Injective (vertexOfCycleList cs)
  | [], _, u, _ => u.elim
  | c :: rest, hnodup, u, v => by
    rw [List.flatten_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨hc, hrest, hdisj⟩
    intro heq
    rcases u with i | u' <;> rcases v with j | v'
    · congr 1
      exact Fin.ext ((hc.getElem_inj_iff).mp heq)
    · exfalso
      exact hdisj _ (List.getElem_mem i.isLt) _ (vertexOfCycleList_mem rest v') heq
    · exfalso
      exact hdisj _ (List.getElem_mem j.isLt) _ (vertexOfCycleList_mem rest u') heq.symm
    · congr 1
      exact vertexOfCycleList_injective rest hrest heq

private lemma twoFactor_cons_adj (m : ℕ) (ms : List ℕ) (u v : TwoFactorVertex (m :: ms)) :
    (twoFactor (m :: ms)).Adj u v ↔
      (SimpleGraph.cycleGraph m ⊕g twoFactor ms).Adj u v :=
  Iff.rfl

private lemma cycleGraph_adj_iff_mod {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (SimpleGraph.cycleGraph m).Adj i j ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  have h1 : ∀ a b : Fin (k + 2), a - b = 1 ↔ (b.val + 1) % (k + 2) = a.val := by
    intro a b
    rw [sub_eq_iff_eq_add', eq_comm, Fin.ext_iff, Fin.val_add, Fin.val_one']
    simp
  rw [h1 j i, h1 i j, or_comm]

private lemma adj_vertexOfCycleList_iff :
    ∀ (cs : List (List ℕ)),
      (∀ c ∈ cs, 3 ≤ c.length) →
      cs.flatten.Nodup →
      ∀ u v : TwoFactorVertex (cs.map List.length),
        (vertexOfCycleList cs u ≠ vertexOfCycleList cs v ∧
          hasEdgeBool (cyclesEdges cs) (vertexOfCycleList cs u) (vertexOfCycleList cs v) = true) ↔
          (twoFactor (cs.map List.length)).Adj u v
  | [], _, _, u, _ => u.elim
  | c :: rest, hlen, hnodup, u, v => by
    have hc3 : 3 ≤ c.length := hlen c (by simp)
    have hrest_len : ∀ c' ∈ rest, 3 ≤ c'.length := fun c' hc' ↦ hlen c' (by simp [hc'])
    rw [List.flatten_cons, List.nodup_append] at hnodup
    rcases hnodup with ⟨hc_nodup, hrest_nodup, hdisj⟩
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
    have ih := adj_vertexOfCycleList_iff rest hrest_len hrest_nodup
    change _ ↔ (twoFactor (c.length :: rest.map List.length)).Adj u v
    rw [twoFactor_cons_adj]
    have hmem_edges : ∀ {l : List (List ℕ)} {a b : ℕ},
        (a, b) ∈ cyclesEdges l → a ∈ l.flatten ∧ b ∈ l.flatten := by
      intro l a b hab
      simp only [cyclesEdges, List.mem_flatMap] at hab
      obtain ⟨c', hc', he⟩ := hab
      obtain ⟨ha, hb⟩ := mem_cycleEdges_mem he
      exact ⟨List.mem_flatten.mpr ⟨c', hc', ha⟩, List.mem_flatten.mpr ⟨c', hc', hb⟩⟩
    rcases u with i | u' <;> rcases v with j | v'
    · rw [sum_adj_inl]
      simp only [vertexOfCycleList, cyclesEdges_cons, hasEdgeBool_append, Bool.or_eq_true]
      have hnone : hasEdgeBool (cyclesEdges rest) c[i.val] c[j.val] = false := by
        rw [Bool.eq_false_iff, ne_eq, hasEdgeBool_iff]
        rintro (h | h)
        · exact hdisj _ (List.getElem_mem i.isLt) _ (hmem_edges h).1 rfl
        · exact hdisj _ (List.getElem_mem i.isLt) _ (hmem_edges h).2 rfl
      change _ ↔ (SimpleGraph.cycleGraph c.length).Adj i j
      simp only [hnone, Bool.false_eq_true, or_false, hasEdgeBool_iff]
      rw [mem_cycleEdges_iff hc_ne, mem_cycleEdges_iff hc_ne, cycleGraph_adj_iff_mod hc3]
      constructor
      · rintro ⟨_, h | h⟩
        · obtain ⟨k, hk1, hk2⟩ := h
          have hik : i.val = k.val := (hc_nodup.getElem_inj_iff).mp hk1
          have hkj : j.val = (k.val + 1) % c.length := (hc_nodup.getElem_inj_iff).mp hk2
          exact Or.inl (hik.symm ▸ hkj.symm)
        · obtain ⟨k, hk1, hk2⟩ := h
          have hjk : j.val = k.val := (hc_nodup.getElem_inj_iff).mp hk1
          have hki : i.val = (k.val + 1) % c.length := (hc_nodup.getElem_inj_iff).mp hk2
          exact Or.inr (hjk.symm ▸ hki.symm)
      · rintro (h | h)
        · refine ⟨fun heq ↦ ?_, Or.inl ⟨i, rfl, by simp [h]⟩⟩
          have hij : i.val = j.val := (hc_nodup.getElem_inj_iff).mp heq
          have hself : (i.val + 1) % c.length = i.val := by rw [← hij] at h; exact h
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq'
          · rw [Nat.mod_eq_of_lt hlt] at hself; omega
          · have h0 : i.val + 1 = c.length := heq'
            rw [h0, Nat.mod_self] at hself; omega
        · refine ⟨fun heq ↦ ?_, Or.inr ⟨j, rfl, by simp [h]⟩⟩
          have hij : i.val = j.val := (hc_nodup.getElem_inj_iff).mp heq
          have hself : (j.val + 1) % c.length = j.val := by rw [hij] at h; exact h
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq'
          · rw [Nat.mod_eq_of_lt hlt] at hself; omega
          · have h0 : j.val + 1 = c.length := heq'
            rw [h0, Nat.mod_self] at hself; omega
    · simp only [sum_adj, iff_false, not_and]
      intro _
      rw [Bool.not_eq_true, Bool.eq_false_iff, ne_eq, hasEdgeBool_iff]
      rintro (h | h)
      · simp only [cyclesEdges_cons, List.mem_append] at h
        rcases h with h | h
        · exact hdisj _ (mem_cycleEdges_mem h).2 _ (vertexOfCycleList_mem rest v') rfl
        · exact hdisj _ (List.getElem_mem i.isLt) _ (hmem_edges h).1 rfl
      · simp only [cyclesEdges_cons, List.mem_append] at h
        rcases h with h | h
        · exact hdisj _ (mem_cycleEdges_mem h).1 _ (vertexOfCycleList_mem rest v') rfl
        · exact hdisj _ (List.getElem_mem i.isLt) _ (hmem_edges h).2 rfl
    · simp only [sum_adj, iff_false, not_and]
      intro _
      rw [Bool.not_eq_true, Bool.eq_false_iff, ne_eq, hasEdgeBool_iff]
      rintro (h | h)
      · simp only [cyclesEdges_cons, List.mem_append] at h
        rcases h with h | h
        · exact hdisj _ (mem_cycleEdges_mem h).1 _ (vertexOfCycleList_mem rest u') rfl
        · exact hdisj _ (List.getElem_mem j.isLt) _ (hmem_edges h).2 rfl
      · simp only [cyclesEdges_cons, List.mem_append] at h
        rcases h with h | h
        · exact hdisj _ (mem_cycleEdges_mem h).2 _ (vertexOfCycleList_mem rest u') rfl
        · exact hdisj _ (List.getElem_mem j.isLt) _ (hmem_edges h).1 rfl
    · rw [sum_adj_inr, ← ih u' v']
      simp only [vertexOfCycleList, cyclesEdges_cons, hasEdgeBool_append, Bool.or_eq_true]
      have hnone : hasEdgeBool (cycleEdges c) (vertexOfCycleList rest u')
          (vertexOfCycleList rest v') = false := by
        rw [Bool.eq_false_iff, ne_eq, hasEdgeBool_iff]
        rintro (h | h)
        · exact hdisj _ (mem_cycleEdges_mem h).1 _ (vertexOfCycleList_mem rest u') rfl
        · exact hdisj _ (mem_cycleEdges_mem h).2 _ (vertexOfCycleList_mem rest u') rfl
      simp [hnone]

private lemma iso_twoFactor_of_validCyclesBool {n : ℕ} {cs : List (List ℕ)}
    (hv : validCyclesBool n cs = true) :
    Nonempty (twoFactor (cs.map List.length) ≃g graphFromCycles n cs) := by
  simp only [validCyclesBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, allDistinctBool_eq_true_iff] at hv
  rcases hv with ⟨hlen, ⟨⟨hlen_flat, hnodup⟩, hbounds⟩⟩
  have hsum : (cs.map List.length).sum = n := by
    rw [← List.length_flatten, hlen_flat]
  let toFin : TwoFactorVertex (cs.map List.length) → Fin n := fun v ↦
    let x := vertexOfCycleList cs v
    have hx := hbounds x (vertexOfCycleList_mem cs v)
    ⟨x - 1, by omega⟩
  have hinj : Function.Injective toFin := by
    intro u v huv
    have hu := hbounds _ (vertexOfCycleList_mem cs u)
    have hv' := hbounds _ (vertexOfCycleList_mem cs v)
    have hval : vertexOfCycleList cs u - 1 = vertexOfCycleList cs v - 1 := by
      simpa [toFin] using congrArg Fin.val huv
    exact vertexOfCycleList_injective cs hnodup (by omega)
  have hcard : Fintype.card (TwoFactorVertex (cs.map List.length)) = Fintype.card (Fin n) := by
    rw [card_twoFactorVertex, hsum, Fintype.card_fin]
  have hbij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).mpr ⟨hinj, hcard⟩
  refine ⟨⟨Equiv.ofBijective toFin hbij, fun {u v} ↦ ?_⟩⟩
  change (graphFromCycles n cs).Adj (toFin u) (toFin v) ↔
    (twoFactor (cs.map List.length)).Adj u v
  have hu := hbounds _ (vertexOfCycleList_mem cs u)
  have hv' := hbounds _ (vertexOfCycleList_mem cs v)
  have hu_eq : (toFin u).val + 1 = vertexOfCycleList cs u := by
    dsimp [toFin]; omega
  have hv_eq : (toFin v).val + 1 = vertexOfCycleList cs v := by
    dsimp [toFin]; omega
  change (adjInCyclesBool n cs (toFin u) (toFin v) = true) ↔ _
  simp only [adjInCyclesBool, Bool.and_eq_true, bne_iff_ne, ne_eq]
  rw [← adj_vertexOfCycleList_iff cs hlen hnodup u v]
  constructor
  · rintro ⟨hne, hadj⟩
    refine ⟨fun heq ↦ hne (by omega), ?_⟩
    simpa [hu_eq, hv_eq] using hadj
  · rintro ⟨hne, hadj⟩
    refine ⟨fun heq ↦ hne (by omega), ?_⟩
    simpa [hu_eq, hv_eq] using hadj

private def validPackingBool (L : List ℕ) (p : Fin 3 → List (List ℕ)) : Bool :=
  L.all (fun m ↦ 3 ≤ m) &&
  (List.finRange 3).all (fun i ↦
    (p i).map List.length == L && validCyclesBool L.sum (p i)) &&
  (cyclesEdges (p 0)).all (fun e ↦
    !hasEdgeBool (cyclesEdges (p 1)) e.1 e.2 && !hasEdgeBool (cyclesEdges (p 2)) e.1 e.2) &&
  (cyclesEdges (p 1)).all (fun e ↦ !hasEdgeBool (cyclesEdges (p 2)) e.1 e.2)

private lemma disjoint_graphFromCycles_of_all {n : ℕ} {cs₁ cs₂ : List (List ℕ)}
    (hd : (cyclesEdges cs₁).all (fun e ↦ !hasEdgeBool (cyclesEdges cs₂) e.1 e.2) = true) :
    Disjoint (graphFromCycles n cs₁) (graphFromCycles n cs₂) := by
  rw [List.all_eq_true] at hd
  rw [SimpleGraph.disjoint_left]
  intro u v h1 h2
  change adjInCyclesBool n cs₁ u v = true at h1
  change adjInCyclesBool n cs₂ u v = true at h2
  simp only [adjInCyclesBool, Bool.and_eq_true, hasEdgeBool_iff] at h1 h2
  rcases h1.2 with he | he
  · have hno := hd _ he
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hasEdgeBool_iff] at hno
    exact hno h2.2
  · have hno := hd _ he
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hasEdgeBool_iff] at hno
    exact hno h2.2.symm

private lemma isThreePacking_of_validPackingBool {L : List ℕ} {p : Fin 3 → List (List ℕ)}
    (hv : validPackingBool L p = true) :
    IsThreePacking (twoFactor L) (fun i ↦ graphFromCycles L.sum (p i)) := by
  simp only [validPackingBool, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨_, hcols⟩, he0⟩, he1⟩
  rw [isThreePacking_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨hlen, hval⟩ := hcols i (List.mem_finRange i)
    have hiso := iso_twoFactor_of_validCyclesBool hval
    rwa [hlen] at hiso
  · have h01 : Disjoint (graphFromCycles L.sum (p 0)) (graphFromCycles L.sum (p 1)) :=
      disjoint_graphFromCycles_of_all (List.all_eq_true.mpr fun e he ↦ (he0 e he).1)
    have h02 : Disjoint (graphFromCycles L.sum (p 0)) (graphFromCycles L.sum (p 2)) :=
      disjoint_graphFromCycles_of_all (List.all_eq_true.mpr fun e he ↦ (he0 e he).2)
    have h12 : Disjoint (graphFromCycles L.sum (p 1)) (graphFromCycles L.sum (p 2)) :=
      disjoint_graphFromCycles_of_all (List.all_eq_true.mpr he1)
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hij rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hij rfl).elim

end CycleListInfrastructure

section GraphInvariants

private def orderedTriAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj u p.1 ∧ G.Adj u p.2 ∧ G.Adj p.1 p.2).card

private def triCountEq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ orderedTriAt G u = t).card

private lemma orderedTriAt_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (u : Fin n) :
    orderedTriAt G₁ u = orderedTriAt G₂ (e u) := by
  refine Finset.card_nbij' (fun p ↦ (e p.1, e p.2)) (fun q ↦ (e.symm q.1, e.symm q.2))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨e.map_rel_iff.mpr hp.1, e.map_rel_iff.mpr hp.2.1, e.map_rel_iff.mpr hp.2.2⟩
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨e.symm_apply_apply u ▸ e.symm.map_rel_iff.mpr hq.1,
      e.symm_apply_apply u ▸ e.symm.map_rel_iff.mpr hq.2.1, e.symm.map_rel_iff.mpr hq.2.2⟩
  · intro p _; ext <;> simp
  · intro q _; ext <;> simp

private lemma triCountEq_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (t : ℕ) :
    triCountEq G₁ t = triCountEq G₂ t := by
  refine Finset.card_nbij' (fun u ↦ e u) (fun v ↦ e.symm v) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (orderedTriAt_eq_of_iso e u).symm.trans hu
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have heq := orderedTriAt_eq_of_iso e (e.symm v)
    rw [e.apply_symm_apply] at heq
    exact heq.trans hv
  · intro u _; simp
  · intro v _; simp

private def commonNbrCard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n ↦ G.Adj u w ∧ G.Adj v w).card

private def codegFourNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ G.Adj u v ∧ commonNbrCard G u v = 4).card

private def countVertCodegFourEq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ codegFourNeighbors G u = k).card

private lemma commonNbrCard_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (u v : Fin n) :
    commonNbrCard G₁ u v = commonNbrCard G₂ (e u) (e v) := by
  refine Finset.card_nbij' (fun w ↦ e w) (fun w' ↦ e.symm w') ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨e.map_rel_iff.mpr hw.1, e.map_rel_iff.mpr hw.2⟩
  · intro w' hw'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    exact ⟨e.symm_apply_apply u ▸ e.symm.map_rel_iff.mpr hw'.1,
      e.symm_apply_apply v ▸ e.symm.map_rel_iff.mpr hw'.2⟩
  · intro w _; simp
  · intro w' _; simp

private lemma codegFourNeighbors_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (u : Fin n) :
    codegFourNeighbors G₁ u = codegFourNeighbors G₂ (e u) := by
  refine Finset.card_nbij' (fun v ↦ e v) (fun v' ↦ e.symm v') ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨e.map_rel_iff.mpr hv.1, (commonNbrCard_eq_of_iso e u v).symm.trans hv.2⟩
  · intro v' hv'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv' ⊢
    refine ⟨e.symm_apply_apply u ▸ e.symm.map_rel_iff.mpr hv'.1, ?_⟩
    have := commonNbrCard_eq_of_iso e u (e.symm v')
    rw [e.apply_symm_apply] at this
    exact this.trans hv'.2
  · intro v _; simp
  · intro v' _; simp

private lemma countVertCodegFourEq_eq_of_iso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (k : ℕ) :
    countVertCodegFourEq G₁ k = countVertCodegFourEq G₂ k := by
  refine Finset.card_nbij' (fun u ↦ e u) (fun v ↦ e.symm v) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (codegFourNeighbors_eq_of_iso e u).symm.trans hu
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have heq := codegFourNeighbors_eq_of_iso e (e.symm v)
    rw [e.apply_symm_apply] at heq
    exact heq.trans hv
  · intro u _; simp
  · intro v _; simp

private def adjRow (n : ℕ) (es : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  let raw := es.filterMap fun p ↦
    if p.1 == u + 1 && 0 < p.2 then some (p.2 - 1)
    else if p.2 == u + 1 && 0 < p.1 then some (p.1 - 1)
    else none
  (raw.filter (fun v ↦ v < n && v != u)).dedup

private def adjTable (n : ℕ) (p : Fin 3 → List (List ℕ)) : List (List ℕ) :=
  (List.range n).map (adjRow n (edgesOfPacking p))

private def tblGet (tbl : List (List ℕ)) (u : ℕ) : List ℕ :=
  tbl[u]?.getD []

private lemma tblGet_adjTable {n : ℕ} (p : Fin 3 → List (List ℕ)) {u : ℕ} (hu : u < n) :
    tblGet (adjTable n p) u = adjRow n (edgesOfPacking p) u := by
  simp [tblGet, adjTable, hu]

private lemma adjRow_nodup (n : ℕ) (es : List (ℕ × ℕ)) (u : ℕ) :
    (adjRow n es u).Nodup :=
  List.nodup_dedup _

private lemma adjRow_lt {n : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ} (hv : v ∈ adjRow n es u) :
    v < n := by
  simp only [adjRow, List.mem_dedup, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.2.1

private lemma packingGraph_adj_iff_edges {n : ℕ} (p : Fin 3 → List (List ℕ)) (u v : Fin n) :
    (packingGraph (fun i ↦ graphFromCycles n (p i))).Adj u v ↔
      u.val ≠ v.val ∧ hasEdgeBool (edgesOfPacking p) (u.val + 1) (v.val + 1) = true := by
  rw [packingGraph_adj]
  simp only [edgesOfPacking, hasEdgeBool_append, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi⟩
    change adjInCyclesBool n (p i) u v = true at hi
    simp only [adjInCyclesBool, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    refine ⟨hi.1, ?_⟩
    fin_cases i
    · exact Or.inl (Or.inl hi.2)
    · exact Or.inl (Or.inr hi.2)
    · exact Or.inr hi.2
  · rintro ⟨hne, (h0 | h1) | h2⟩
    · exact ⟨0, by simp [graphFromCycles, adjInCyclesBool, hne, h0]⟩
    · exact ⟨1, by simp [graphFromCycles, adjInCyclesBool, hne, h1]⟩
    · exact ⟨2, by simp [graphFromCycles, adjInCyclesBool, hne, h2]⟩

private lemma mem_adjRow_iff {n : ℕ} (p : Fin 3 → List (List ℕ)) (u v : Fin n) :
    v.val ∈ adjRow n (edgesOfPacking p) u.val ↔
      (packingGraph (fun i ↦ graphFromCycles n (p i))).Adj u v := by
  rw [packingGraph_adj_iff_edges]
  simp only [adjRow, List.mem_dedup, List.mem_filter, List.mem_filterMap, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq, v.isLt, true_and, hasEdgeBool_iff]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hmem, hres⟩, hvne⟩
    refine ⟨Ne.symm hvne, ?_⟩
    split_ifs at hres with h1 h2
    · simp only [Option.some.injEq] at hres
      dsimp only at h1 hres
      have ha : a = u.val + 1 := beq_iff_eq.mp h1.1
      have hab : (a, b) = (u.val + 1, v.val + 1) := Prod.ext ha (by omega)
      exact Or.inl (hab ▸ hmem)
    · simp only [Option.some.injEq] at hres
      dsimp only at h2 hres
      have hb : b = u.val + 1 := beq_iff_eq.mp h2.1
      have hab : (a, b) = (v.val + 1, u.val + 1) := Prod.ext (by omega) hb
      exact Or.inr (hab ▸ hmem)
  · rintro ⟨hne, h | h⟩
    · refine ⟨⟨(u.val + 1, v.val + 1), h, ?_⟩, Ne.symm hne⟩
      simp
    · refine ⟨⟨(v.val + 1, u.val + 1), h, ?_⟩, Ne.symm hne⟩
      have huv : v.val ≠ u.val := Ne.symm hne
      simp [huv]

private lemma filter_length_eq_card {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hb : ∀ x ∈ l, x < n)
    (q : ℕ → Bool) :
    (l.filter q).length = (Finset.univ.filter fun x : Fin n ↦ x.val ∈ l ∧ q x.val = true).card := by
  rw [← List.toFinset_card_of_nodup (hl.filter q),
    ← Finset.card_image_of_injective _ Fin.val_injective]
  refine congrArg Finset.card ?_
  ext a
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨ha, hq⟩ ↦ ⟨⟨a, hb a ha⟩, ⟨ha, hq⟩, rfl⟩,
    fun ⟨_, ⟨hx, hq⟩, hxa⟩ ↦ hxa ▸ ⟨hx, hq⟩⟩

private lemma orderedTriAt_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) :
    orderedTriAt G u =
      ∑ x : Fin n, if G.Adj u x then
        (Finset.univ.filter fun y : Fin n ↦ G.Adj u y ∧ G.Adj x y).card else 0 := by
  classical
  simp only [orderedTriAt, Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hux : G.Adj u x
  · simp [hux]
  · simp [hux]

private def triCountList (tbl : List (List ℕ)) (u : ℕ) : ℕ :=
  let nu := tblGet tbl u
  (nu.map fun x ↦
    let nx := tblGet tbl x
    (nu.filter fun y ↦ nx.contains y).length).sum

private def triCounts (n : ℕ) (p : Fin 3 → List (List ℕ)) : List ℕ :=
  let tbl := adjTable n p
  (List.range n).map (triCountList tbl)

private def codeg4List (tbl : List (List ℕ)) (u : ℕ) : ℕ :=
  let nu := tblGet tbl u
  (nu.filter fun v ↦
    let nv := tblGet tbl v
    (nv.filter fun w ↦ nu.contains w).length == 4).length

private def codeg4Counts (n : ℕ) (p : Fin 3 → List (List ℕ)) : List ℕ :=
  let tbl := adjTable n p
  (List.range n).map (codeg4List tbl)

private def countEq (xs : List ℕ) (t : ℕ) : ℕ :=
  (xs.filter (· == t)).length

private def separatedBool (n : ℕ) (p₁ p₂ : Fin 3 → List (List ℕ)) : Bool :=
  (let c1 := triCounts n p₁
   let c2 := triCounts n p₂
   (c1 ++ c2).dedup.any fun t ↦ countEq c1 t != countEq c2 t) ||
  (let d1 := codeg4Counts n p₁
   let d2 := codeg4Counts n p₂
   (d1 ++ d2).dedup.any fun k ↦ countEq d1 k != countEq d2 k)

private lemma list_sum_eq_fin_sum {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hb : ∀ x ∈ l, x < n)
    (f : ℕ → ℕ) :
    (l.map f).sum = ∑ x : Fin n, if x.val ∈ l then f x.val else 0 := by
  rw [← List.sum_toFinset f hl]
  have himg : (Finset.univ.filter fun x : Fin n ↦ x.val ∈ l).image Fin.val = l.toFinset := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha; exact ⟨⟨a, hb a ha⟩, ha, rfl⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h), Finset.sum_filter]

private lemma triCountList_eq_orderedTriAt {n : ℕ} (p : Fin 3 → List (List ℕ)) (u : Fin n) :
    triCountList (adjTable n p) u.val =
      orderedTriAt (packingGraph (fun i ↦ graphFromCycles n (p i))) u := by
  let G := packingGraph (fun i ↦ graphFromCycles n (p i))
  let nu := adjRow n (edgesOfPacking p) u.val
  have hnu_eq : tblGet (adjTable n p) u.val = nu := tblGet_adjTable p u.isLt
  have hnodup : nu.Nodup := adjRow_nodup n (edgesOfPacking p) u.val
  have hlt : ∀ x ∈ nu, x < n := fun x hx ↦ adjRow_lt hx
  rw [triCountList, hnu_eq, list_sum_eq_fin_sum hnodup hlt, orderedTriAt_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hux : G.Adj u x
  · have hxmem : x.val ∈ nu := (mem_adjRow_iff p u x).mpr hux
    dsimp only [G] at hux ⊢
    simp only [hxmem, ↓reduceIte, hux]
    have hnx_eq : tblGet (adjTable n p) x.val = adjRow n (edgesOfPacking p) x.val :=
      tblGet_adjTable p x.isLt
    rw [hnx_eq, filter_length_eq_card hnodup hlt]
    refine congrArg Finset.card ?_
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_eq_mem,
      decide_eq_true_eq]
    exact and_congr (mem_adjRow_iff p u y) (mem_adjRow_iff p x y)
  · have hxmem : x.val ∉ nu := fun hm ↦ hux ((mem_adjRow_iff p u x).mp hm)
    dsimp only [G] at hux ⊢
    simp only [hxmem, ↓reduceIte, hux]

private lemma countEq_triCounts {n : ℕ} (p : Fin 3 → List (List ℕ)) (t : ℕ) :
    countEq (triCounts n p) t =
      triCountEq (packingGraph (fun i ↦ graphFromCycles n (p i))) t := by
  rw [countEq, triCounts, List.filter_map, List.length_map]
  rw [filter_length_eq_card List.nodup_range (fun x hx ↦ List.mem_range.mp hx)]
  refine congrArg Finset.card ?_
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, List.mem_range, u.isLt, true_and,
    Function.comp_apply, beq_iff_eq, triCountList_eq_orderedTriAt]

private lemma codeg4List_eq_codegFourNeighbors {n : ℕ} (p : Fin 3 → List (List ℕ)) (u : Fin n) :
    codeg4List (adjTable n p) u.val =
      codegFourNeighbors (packingGraph (fun i ↦ graphFromCycles n (p i))) u := by
  let G := packingGraph (fun i ↦ graphFromCycles n (p i))
  let nu := adjRow n (edgesOfPacking p) u.val
  have hnu_eq : tblGet (adjTable n p) u.val = nu := tblGet_adjTable p u.isLt
  have hnodup : nu.Nodup := adjRow_nodup n (edgesOfPacking p) u.val
  have hlt : ∀ x ∈ nu, x < n := fun x hx ↦ adjRow_lt hx
  rw [codeg4List, hnu_eq, filter_length_eq_card hnodup hlt]
  refine congrArg Finset.card ?_
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  refine and_congr (mem_adjRow_iff p u v) ?_
  have hnv_eq : tblGet (adjTable n p) v.val = adjRow n (edgesOfPacking p) v.val :=
    tblGet_adjTable p v.isLt
  rw [hnv_eq, filter_length_eq_card (adjRow_nodup n (edgesOfPacking p) v.val)
    (fun w hw ↦ adjRow_lt hw)]
  suffices hcard :
      (Finset.univ.filter fun w : Fin n ↦
        w.val ∈ adjRow n (edgesOfPacking p) v.val ∧ nu.contains w.val = true).card =
      commonNbrCard (packingGraph (fun i ↦ graphFromCycles n (p i))) u v by
    rw [hcard]
  refine congrArg Finset.card ?_
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_eq_mem,
    decide_eq_true_eq]
  rw [mem_adjRow_iff p v w, mem_adjRow_iff p u w, and_comm]

private lemma countEq_codeg4Counts {n : ℕ} (p : Fin 3 → List (List ℕ)) (k : ℕ) :
    countEq (codeg4Counts n p) k =
      countVertCodegFourEq (packingGraph (fun i ↦ graphFromCycles n (p i))) k := by
  rw [countEq, codeg4Counts, List.filter_map, List.length_map]
  rw [filter_length_eq_card List.nodup_range (fun x hx ↦ List.mem_range.mp hx)]
  refine congrArg Finset.card ?_
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, List.mem_range, u.isLt, true_and,
    Function.comp_apply, beq_iff_eq, codeg4List_eq_codegFourNeighbors]

private lemma not_iso_of_separatedBool {n : ℕ} {p₁ p₂ : Fin 3 → List (List ℕ)}
    (hsep : separatedBool n p₁ p₂ = true) :
    IsEmpty (packingGraph (fun i ↦ graphFromCycles n (p₁ i)) ≃g
      packingGraph (fun i ↦ graphFromCycles n (p₂ i))) := by
  refine ⟨fun iso ↦ ?_⟩
  simp only [separatedBool, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at hsep
  rcases hsep with ⟨t, _, ht⟩ | ⟨k, _, hk⟩
  · rw [countEq_triCounts, countEq_triCounts] at ht
    exact ht (triCountEq_eq_of_iso iso t)
  · rw [countEq_codeg4Counts, countEq_codeg4Counts] at hk
    exact hk (countVertCodegFourEq_eq_of_iso iso k)

private lemma hasTwoDistinctThreePackings_of_bools
    {L : List ℕ} (p₁ p₂ : Fin 3 → List (List ℕ))
    (hv₁ : validPackingBool L p₁ = true)
    (hv₂ : validPackingBool L p₂ = true)
    (hsep : separatedBool L.sum p₁ p₂ = true) :
    HasTwoDistinctThreePackings (twoFactor L) :=
  HasTwoDistinctThreePackings.of_packings
    (isThreePacking_of_validPackingBool hv₁)
    (isThreePacking_of_validPackingBool hv₂)
    (not_iso_of_separatedBool hsep)

end GraphInvariants

private def pack3 (a b c : List (List ℕ)) : Fin 3 → List (List ℕ)
  | 0 => a
  | 1 => b
  | _ => c

section SmallCasesTheorems

public section

/-- `C₃ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C6 :
    HasTwoDistinctThreePackings (twoFactor [3, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9]]
      [[3, 4, 6], [1, 8, 2, 5, 7, 9]]
      [[2, 6, 9], [1, 4, 8, 5, 3, 7]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9]]
      [[3, 4, 6], [1, 5, 9, 7, 2, 8]]
      [[2, 6, 9], [1, 4, 8, 5, 3, 7]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₇` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C7 :
    HasTwoDistinctThreePackings (twoFactor [3, 7]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10]]
      [[1, 4, 6], [2, 5, 3, 8, 10, 7, 9]]
      [[1, 5, 7], [2, 4, 8, 6, 9, 3, 10]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10]]
      [[1, 4, 6], [2, 5, 7, 9, 3, 8, 10]]
      [[1, 5, 8], [2, 4, 3, 7, 10, 6, 9]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₈` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C8 :
    HasTwoDistinctThreePackings (twoFactor [3, 8]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]]
      [[1, 4, 6], [2, 5, 3, 7, 9, 11, 8, 10]]
      [[1, 5, 7], [2, 8, 3, 9, 4, 10, 6, 11]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]]
      [[1, 4, 6], [2, 5, 3, 8, 10, 7, 11, 9]]
      [[1, 5, 7], [2, 4, 8, 11, 3, 9, 6, 10]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₉` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C9 :
    HasTwoDistinctThreePackings (twoFactor [3, 9]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12]]
      [[1, 4, 6], [2, 5, 3, 7, 9, 11, 8, 10, 12]]
      [[1, 5, 7], [2, 4, 8, 12, 9, 3, 10, 6, 11]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12]]
      [[1, 4, 6], [2, 5, 3, 7, 9, 11, 8, 12, 10]]
      [[1, 5, 7], [2, 4, 8, 10, 3, 9, 12, 6, 11]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₁₀` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C10 :
    HasTwoDistinctThreePackings (twoFactor [3, 10]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]]
      [[1, 4, 6], [2, 5, 3, 7, 9, 11, 8, 12, 10, 13]]
      [[1, 5, 7], [2, 4, 3, 8, 10, 6, 11, 13, 9, 12]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]]
      [[1, 4, 6], [2, 5, 3, 7, 9, 11, 8, 13, 10, 12]]
      [[1, 5, 7], [2, 4, 3, 6, 10, 8, 12, 9, 13, 11]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C5 :
    HasTwoDistinctThreePackings (twoFactor [4, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9]]
      [[1, 3, 5, 7], [2, 4, 8, 6, 9]]
      [[1, 5, 2, 8], [3, 6, 4, 7, 9]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9]]
      [[1, 3, 5, 7], [2, 6, 8, 4, 9]]
      [[1, 5, 2, 8], [3, 6, 4, 7, 9]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C6 :
    HasTwoDistinctThreePackings (twoFactor [4, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10]]
      [[1, 3, 5, 7], [2, 4, 8, 10, 6, 9]]
      [[1, 5, 2, 8], [3, 6, 4, 9, 7, 10]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10]]
      [[1, 3, 5, 7], [2, 6, 8, 10, 4, 9]]
      [[1, 5, 2, 8], [3, 9, 6, 4, 7, 10]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₇` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C7 :
    HasTwoDistinctThreePackings (twoFactor [4, 7]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11]]
      [[1, 3, 5, 7], [2, 4, 6, 9, 11, 8, 10]]
      [[1, 5, 2, 8], [3, 6, 10, 4, 9, 7, 11]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11]]
      [[1, 3, 5, 7], [2, 4, 8, 10, 6, 9, 11]]
      [[1, 5, 2, 6], [3, 8, 11, 4, 9, 7, 10]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₈` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C8 :
    HasTwoDistinctThreePackings (twoFactor [4, 8]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 10, 12, 9, 11]]
      [[1, 5, 2, 6], [3, 9, 4, 10, 7, 11, 8, 12]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12]]
      [[1, 3, 5, 7], [2, 4, 6, 9, 11, 8, 10, 12]]
      [[1, 5, 2, 6], [3, 8, 12, 9, 4, 10, 7, 11]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₉` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C9 :
    HasTwoDistinctThreePackings (twoFactor [4, 9]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 10, 12, 9, 11, 13]]
      [[1, 5, 2, 6], [3, 7, 9, 13, 10, 4, 11, 8, 12]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 10, 12, 9, 13, 11]]
      [[1, 5, 2, 6], [3, 7, 9, 11, 4, 10, 13, 8, 12]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₁₀` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C10 :
    HasTwoDistinctThreePackings (twoFactor [4, 10]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 10, 12, 9, 13, 11, 14]]
      [[1, 5, 2, 6], [3, 7, 4, 9, 11, 8, 12, 14, 10, 13]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 10, 12, 9, 14, 11, 13]]
      [[1, 5, 2, 6], [3, 7, 4, 8, 11, 9, 13, 10, 14, 12]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_C5 :
    HasTwoDistinctThreePackings (twoFactor [5, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10]]
      [[1, 3, 5, 6, 8], [2, 4, 9, 7, 10]]
      [[1, 4, 6, 2, 7], [3, 8, 10, 5, 9]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10]]
      [[1, 3, 5, 2, 6], [4, 8, 10, 7, 9]]
      [[1, 4, 7, 2, 10], [3, 6, 8, 5, 9]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_C6 :
    HasTwoDistinctThreePackings (twoFactor [5, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 11, 9]]
      [[1, 6, 2, 7, 9], [3, 8, 4, 10, 5, 11]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]]
      [[1, 3, 5, 2, 6], [4, 7, 9, 11, 8, 10]]
      [[1, 4, 2, 7, 11], [3, 8, 5, 9, 6, 10]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ C₇` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_C7 :
    HasTwoDistinctThreePackings (twoFactor [5, 7]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 12, 9, 11]]
      [[1, 6, 2, 7, 9], [3, 8, 4, 10, 12, 5, 11]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]]
      [[1, 3, 5, 2, 4], [6, 8, 11, 7, 9, 12, 10]]
      [[1, 6, 2, 7, 10], [3, 8, 4, 9, 11, 5, 12]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ C₈` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_C8 :
    HasTwoDistinctThreePackings (twoFactor [5, 8]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 11, 13, 9, 12]]
      [[1, 6, 2, 7, 9], [3, 8, 4, 11, 5, 12, 10, 13]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 12, 9, 13, 11]]
      [[1, 6, 2, 7, 9], [3, 8, 4, 11, 5, 12, 10, 13]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ C₉` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_C9 :
    HasTwoDistinctThreePackings (twoFactor [5, 9]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 9, 12, 14, 11, 13]]
      [[1, 6, 2, 7, 11], [3, 8, 4, 9, 13, 5, 12, 10, 14]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 11, 13, 9, 14, 12]]
      [[1, 6, 2, 7, 9], [3, 8, 4, 11, 14, 5, 12, 10, 13]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ C₁₀` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_C10 :
    HasTwoDistinctThreePackings (twoFactor [5, 10]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 9, 11, 13, 15, 12, 14]]
      [[1, 6, 2, 7, 11], [3, 8, 4, 12, 5, 13, 9, 14, 10, 15]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]
      [[1, 3, 5, 2, 4], [6, 8, 10, 7, 9, 12, 14, 11, 15, 13]]
      [[1, 6, 2, 7, 11], [3, 8, 4, 9, 13, 5, 12, 15, 10, 14]])
    (by decide) (by decide) (by decide)

/-- `C₆ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C6_C6 :
    HasTwoDistinctThreePackings (twoFactor [6, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 11]]
      [[1, 4, 6, 2, 7, 9], [3, 10, 5, 11, 8, 12]])
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]]
      [[1, 3, 5, 2, 4, 7], [6, 9, 11, 8, 12, 10]]
      [[1, 4, 6, 2, 7, 11], [3, 8, 10, 5, 9, 12]])
    (by decide) (by decide) (by decide)

/-- `C₆ ∪ C₇` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C6_C7 :
    HasTwoDistinctThreePackings (twoFactor [6, 7]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 11, 13]]
      [[1, 4, 6, 2, 7, 9], [3, 10, 13, 5, 11, 8, 12]])
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 13, 11]]
      [[1, 4, 6, 2, 7, 9], [3, 10, 13, 5, 11, 8, 12]])
    (by decide) (by decide) (by decide)

/-- `C₆ ∪ C₈` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C6_C8 :
    HasTwoDistinctThreePackings (twoFactor [6, 8]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 13, 11, 14]]
      [[1, 4, 6, 2, 7, 5], [3, 9, 11, 8, 12, 14, 10, 13]])
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 14, 11, 13]]
      [[1, 4, 6, 2, 7, 5], [3, 8, 11, 9, 13, 10, 14, 12]])
    (by decide) (by decide) (by decide)

/-- `C₆ ∪ C₉` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C6_C9 :
    HasTwoDistinctThreePackings (twoFactor [6, 9]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 13, 15, 11, 14]]
      [[1, 4, 6, 2, 7, 5], [3, 8, 11, 9, 14, 12, 15, 10, 13]])
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 14, 11, 13, 15]]
      [[1, 4, 6, 2, 7, 5], [3, 8, 11, 9, 13, 10, 14, 12, 15]])
    (by decide) (by decide) (by decide)

/-- `C₆ ∪ C₁₀` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C6_C10 :
    HasTwoDistinctThreePackings (twoFactor [6, 10]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 11, 14, 16, 13, 15]]
      [[1, 4, 6, 2, 7, 5], [3, 8, 11, 13, 9, 14, 10, 15, 12, 16]])
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 13, 15, 11, 14, 16]]
      [[1, 4, 6, 2, 7, 5], [3, 8, 11, 9, 14, 12, 15, 10, 13, 16]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₄` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C4 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 4]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10]]
      [[1, 4, 7], [2, 5, 8], [3, 9, 6, 10]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 8]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10]]
      [[1, 4, 7], [2, 5, 9], [3, 8, 6, 10]]
      [[1, 5, 8], [2, 4, 10], [3, 7, 6, 9]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C5 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11]]
      [[1, 4, 7], [2, 5, 8], [3, 9, 11, 6, 10]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 8, 11]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11]]
      [[1, 4, 7], [2, 5, 9], [3, 8, 10, 6, 11]]
      [[1, 5, 8], [2, 4, 11], [3, 9, 6, 7, 10]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C6 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 10, 12, 9, 11]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 11, 8, 12]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12]]
      [[1, 4, 7], [2, 5, 8], [3, 9, 11, 6, 10, 12]]
      [[1, 5, 9], [2, 4, 10], [3, 6, 12, 8, 11, 7]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₇` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C7 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 7]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 12]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 11, 6, 12, 8, 13]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 10, 12, 9, 13, 11]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 11, 6, 12, 8, 13]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₈` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C8 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 8]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 12, 14]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 11, 14, 6, 12, 8, 13]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 14, 12]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 11, 14, 6, 12, 8, 13]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₉` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C9 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 9]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 14, 12, 15]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 12, 8, 13, 15, 11, 14]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 15, 12, 14]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 12, 8, 14, 11, 15, 13]])
    (by decide) (by decide) (by decide)

/-- `2C₃ ∪ C₁₀` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C3_C10 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 10]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 14, 16, 12, 15]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 8, 12, 14, 11, 15, 13, 16]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 9, 11, 13, 10, 15, 12, 14, 16]]
      [[1, 5, 9], [2, 4, 10], [3, 7, 6, 11, 14, 8, 12, 16, 13, 15]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ 2C₄` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_two_C4 :
    HasTwoDistinctThreePackings (twoFactor [3, 4, 4]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]]
      [[1, 4, 6], [2, 5, 8, 10], [3, 7, 9, 11]]
      [[1, 5, 7], [2, 8, 3, 9], [4, 10, 6, 11]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]]
      [[1, 4, 6], [2, 5, 8, 10], [3, 9, 7, 11]]
      [[1, 5, 7], [2, 4, 9, 11], [3, 8, 6, 10]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₄ ∪ C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C4_C5 :
    HasTwoDistinctThreePackings (twoFactor [3, 4, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11, 12]]
      [[1, 4, 6], [2, 5, 3, 7], [8, 10, 12, 9, 11]]
      [[1, 5, 8], [2, 9, 4, 10], [3, 6, 11, 7, 12]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11, 12]]
      [[1, 4, 6], [2, 5, 3, 8], [7, 10, 12, 9, 11]]
      [[1, 5, 7], [2, 9, 3, 10], [4, 8, 11, 6, 12]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₄ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C4_C6 :
    HasTwoDistinctThreePackings (twoFactor [3, 4, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11, 12, 13]]
      [[1, 5, 7], [2, 4, 8, 12], [3, 9, 11, 6, 10, 13]]
      [[1, 4, 6], [2, 5, 3, 7], [8, 10, 12, 9, 13, 11]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11, 12, 13]]
      [[1, 5, 7], [2, 8, 3, 11], [4, 9, 13, 6, 10, 12]]
      [[1, 4, 6], [2, 5, 3, 7], [8, 10, 13, 11, 9, 12]])
    (by decide) (by decide) (by decide)

/-- `3C₄` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_three_C4 :
    HasTwoDistinctThreePackings (twoFactor [4, 4, 4]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]
      [[1, 3, 5, 7], [2, 4, 9, 11], [6, 8, 10, 12]]
      [[1, 5, 2, 6], [3, 9, 7, 10], [4, 11, 8, 12]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]
      [[1, 3, 5, 7], [2, 4, 9, 11], [6, 10, 8, 12]]
      [[1, 5, 2, 6], [3, 9, 8, 11], [4, 7, 10, 12]])
    (by decide) (by decide) (by decide)

/-- `2C₄ ∪ C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C4_C5 :
    HasTwoDistinctThreePackings (twoFactor [4, 4, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12, 13]]
      [[1, 3, 5, 7], [2, 4, 6, 8], [9, 11, 13, 10, 12]]
      [[1, 5, 2, 9], [3, 10, 6, 11], [4, 7, 12, 8, 13]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12, 13]]
      [[1, 3, 5, 7], [2, 4, 6, 8], [9, 11, 13, 10, 12]]
      [[1, 5, 2, 9], [3, 10, 7, 11], [4, 8, 12, 6, 13]])
    (by decide) (by decide) (by decide)

/-- `2C₄ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C4_C6 :
    HasTwoDistinctThreePackings (twoFactor [4, 4, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]]
      [[1, 6, 9, 12], [4, 11, 8, 14], [2, 5, 3, 13, 10, 7]]
      [[1, 3, 6, 8], [2, 4, 5, 9], [7, 12, 10, 14, 11, 13]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]]
      [[2, 12, 3, 13], [4, 6, 10, 7], [1, 5, 14, 11, 9, 8]]
      [[1, 3, 5, 7], [2, 4, 8, 10], [6, 11, 13, 9, 12, 14]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ 2C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_two_C5 :
    HasTwoDistinctThreePackings (twoFactor [4, 5, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11, 12, 13, 14]]
      [[2, 9, 4, 14], [1, 3, 12, 8, 5], [6, 10, 7, 13, 11]]
      [[1, 6, 2, 7], [3, 5, 4, 8, 11], [9, 13, 10, 12, 14]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11, 12, 13, 14]]
      [[1, 3, 9, 11], [2, 5, 14, 7, 12], [4, 6, 10, 8, 13]]
      [[1, 5, 3, 6], [2, 4, 7, 9, 14], [8, 11, 13, 10, 12]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₅ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_C5_C6 :
    HasTwoDistinctThreePackings (twoFactor [4, 5, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]]
      [[3, 14, 8, 15], [1, 10, 2, 7, 13], [4, 5, 11, 6, 9, 12]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 11], [9, 10, 13, 15, 12, 14]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]]
      [[2, 6, 12, 7], [1, 10, 14, 5, 13], [3, 9, 15, 8, 4, 11]]
      [[1, 3, 5, 7], [2, 4, 6, 8, 10], [9, 11, 13, 15, 12, 14]])
    (by decide) (by decide) (by decide)

/-- `3C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_three_C5 :
    HasTwoDistinctThreePackings (twoFactor [5, 5, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10], [11, 12, 13, 14, 15]]
      [[1, 7, 11, 2, 14], [3, 5, 9, 6, 15], [4, 10, 12, 8, 13]]
      [[1, 3, 6, 2, 4], [5, 7, 9, 11, 8], [10, 13, 15, 12, 14]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10], [11, 12, 13, 14, 15]]
      [[1, 7, 5, 2, 15], [3, 6, 13, 4, 8], [9, 12, 10, 11, 14]]
      [[1, 3, 5, 6, 4], [2, 7, 9, 11, 8], [10, 13, 15, 12, 14]])
    (by decide) (by decide) (by decide)

/-- `2C₅ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_two_C5_C6 :
    HasTwoDistinctThreePackings (twoFactor [5, 5, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]]
      [[1, 4, 16, 10, 12], [2, 7, 9, 5, 8], [3, 14, 6, 13, 11, 15]]
      [[1, 3, 5, 2, 6], [4, 7, 10, 8, 11], [9, 12, 14, 16, 13, 15]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]]
      [[1, 10, 15, 6, 12], [2, 7, 4, 14, 16], [3, 5, 13, 9, 11, 8]]
      [[1, 3, 6, 2, 4], [5, 7, 9, 12, 8], [10, 14, 11, 15, 13, 16]])
    (by decide) (by decide) (by decide)

/-- `C₅ ∪ 2C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C5_two_C6 :
    HasTwoDistinctThreePackings (twoFactor [5, 6, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]]
      [[4, 10, 14, 16, 13], [1, 8, 6, 15, 9, 17], [2, 7, 12, 3, 5, 11]]
      [[1, 3, 6, 2, 4], [5, 7, 9, 11, 8, 13], [10, 15, 17, 14, 12, 16]])
    (pack3 [[1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]]
      [[1, 10, 2, 6, 15], [3, 7, 16, 14, 11, 9], [4, 8, 13, 17, 5, 12]]
      [[1, 4, 2, 5, 3], [6, 8, 10, 7, 9, 13], [11, 15, 17, 14, 12, 16]])
    (by decide) (by decide) (by decide)

/-- `3C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_three_C6 :
    HasTwoDistinctThreePackings (twoFactor [6, 6, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18]]
      [[1, 5, 14, 7, 3, 13], [2, 12, 18, 10, 6, 16], [4, 8, 11, 17, 9, 15]]
      [[1, 3, 5, 2, 4, 7], [6, 8, 10, 12, 9, 11], [13, 15, 17, 14, 18, 16]])
    (pack3 [[1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18]]
      [[1, 4, 2, 17, 10, 12], [3, 5, 8, 18, 16, 13], [6, 9, 11, 15, 7, 14]]
      [[1, 3, 6, 2, 5, 7], [4, 8, 10, 13, 9, 12], [11, 16, 14, 17, 15, 18]])
    (by decide) (by decide) (by decide)

/-- `4C₃` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_four_C3 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 3, 3]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12]]
      [[1, 5, 8], [2, 4, 12], [3, 9, 10], [6, 7, 11]]
      [[1, 4, 7], [2, 5, 10], [3, 8, 11], [6, 9, 12]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12]]
      [[1, 5, 8], [2, 7, 12], [3, 6, 10], [4, 9, 11]]
      [[1, 4, 7], [2, 5, 10], [3, 8, 11], [6, 9, 12]])
    (by decide) (by decide) (by decide)

/-- `3C₃ ∪ C₄` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_three_C3_C4 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 3, 4]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 13]]
      [[1, 5, 9], [2, 4, 10], [3, 6, 11], [7, 12, 8, 13]]
      [[1, 4, 7], [2, 5, 8], [3, 10, 12], [6, 9, 11, 13]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 13]]
      [[1, 5, 9], [2, 4, 10], [3, 11, 13], [6, 7, 12, 8]]
      [[1, 4, 7], [2, 5, 8], [3, 10, 12], [6, 11, 9, 13]])
    (by decide) (by decide) (by decide)

/-- `3C₃ ∪ C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_three_C3_C5 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 3, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 13, 14]]
      [[2, 9, 10], [3, 6, 12], [4, 7, 14], [1, 5, 13, 8, 11]]
      [[1, 4, 8], [2, 5, 7], [3, 9, 11], [6, 13, 10, 12, 14]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 13, 14]]
      [[1, 4, 12], [2, 7, 10], [5, 9, 11], [3, 8, 14, 6, 13]]
      [[1, 5, 7], [2, 4, 8], [3, 6, 9], [10, 12, 14, 11, 13]])
    (by decide) (by decide) (by decide)

/-- `3C₃ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_three_C3_C6 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 3, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 13, 14, 15]]
      [[1, 9, 11], [3, 5, 7], [8, 12, 15], [2, 4, 14, 6, 10, 13]]
      [[1, 4, 7], [2, 5, 8], [3, 6, 12], [9, 10, 14, 11, 13, 15]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12, 13, 14, 15]]
      [[2, 4, 8], [6, 13, 15], [10, 12, 14], [1, 9, 3, 7, 5, 11]]
      [[1, 4, 7], [2, 5, 9], [3, 6, 14], [8, 10, 13, 11, 15, 12]])
    (by decide) (by decide) (by decide)

/-- `5C₃` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_five_C3 :
    HasTwoDistinctThreePackings (twoFactor [3, 3, 3, 3, 3]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15]]
      [[1, 4, 7], [2, 10, 13], [3, 6, 14], [5, 8, 11], [9, 12, 15]]
      [[1, 5, 9], [2, 4, 8], [3, 10, 15], [6, 11, 13], [7, 12, 14]])
    (pack3 [[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12], [13, 14, 15]]
      [[1, 4, 7], [2, 5, 8], [3, 12, 15], [6, 10, 13], [9, 11, 14]]
      [[1, 5, 9], [2, 4, 10], [3, 6, 14], [7, 11, 15], [8, 12, 13]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ C₅` admits a packing of three copies. -/
theorem hasThreePacking_C4_C5 : HasThreePacking (twoFactor [4, 5]) :=
  hasTwoDistinctThreePackings_C4_C5.hasThreePacking

/-- `2C₃ ∪ C₅` admits a packing of three copies. -/
theorem hasThreePacking_two_C3_C5 : HasThreePacking (twoFactor [3, 3, 5]) :=
  hasTwoDistinctThreePackings_two_C3_C5.hasThreePacking

/-- `4C₃` admits a packing of three copies. -/
theorem hasThreePacking_four_C3 : HasThreePacking (twoFactor [3, 3, 3, 3]) :=
  hasTwoDistinctThreePackings_four_C3.hasThreePacking

/-- `C₃ ∪ 2C₅` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_two_C5 :
    HasTwoDistinctThreePackings (twoFactor [3, 5, 5]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8], [9, 10, 11, 12, 13]]
      [[11, 13, 4], [9, 3, 10, 7, 5], [2, 6, 12, 1, 8]]
      [[4, 6, 10], [9, 1, 7, 11, 2], [3, 13, 8, 12, 5]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8], [9, 10, 11, 12, 13]]
      [[7, 12, 2], [5, 10, 13, 8, 11], [9, 1, 4, 3, 6]]
      [[13, 4, 11], [9, 5, 2, 6, 8], [12, 3, 7, 10, 1]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ C₅ ∪ C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_C5_C6 :
    HasTwoDistinctThreePackings (twoFactor [3, 5, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]]
      [[4, 9, 3], [7, 13, 10, 14, 2], [5, 1, 11, 8, 6, 12]]
      [[6, 4, 10], [5, 3, 11, 13, 8], [7, 12, 2, 9, 1, 14]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]]
      [[3, 6, 4], [8, 12, 1, 14, 10], [5, 11, 7, 2, 9, 13]]
      [[4, 14, 11], [9, 3, 10, 12, 6], [13, 8, 1, 7, 5, 2]])
    (by decide) (by decide) (by decide)

/-- `C₃ ∪ 2C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C3_two_C6 :
    HasTwoDistinctThreePackings (twoFactor [3, 6, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]]
      [[12, 14, 2], [11, 9, 7, 10, 4, 3], [5, 15, 6, 1, 13, 8]]
      [[14, 6, 3], [13, 5, 2, 11, 15, 9], [7, 12, 8, 10, 1, 4]])
    (pack3 [[1, 2, 3], [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]]
      [[14, 12, 10], [11, 8, 1, 15, 5, 9], [4, 7, 3, 6, 2, 13]]
      [[3, 5, 12], [6, 11, 4, 2, 8, 14], [13, 15, 7, 1, 9, 10]])
    (by decide) (by decide) (by decide)

/-- `C₄ ∪ 2C₆` admits two distinct packings of three copies. -/
theorem hasTwoDistinctThreePackings_C4_two_C6 :
    HasTwoDistinctThreePackings (twoFactor [4, 6, 6]) :=
  hasTwoDistinctThreePackings_of_bools
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]]
      [[9, 1, 16, 6], [8, 10, 14, 3, 7, 12], [4, 5, 2, 13, 15, 11]]
      [[7, 14, 5, 16], [9, 15, 4, 13, 6, 11], [2, 8, 3, 10, 1, 12]])
    (pack3 [[1, 2, 3, 4], [5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]]
      [[14, 12, 15, 9], [16, 1, 10, 4, 11, 6], [5, 2, 7, 3, 13, 8]]
      [[15, 5, 14, 11], [9, 2, 8, 4, 16, 13], [12, 6, 10, 3, 1, 7]])
    (by decide) (by decide) (by decide)

end

end SmallCasesTheorems

end Papers.arxiv_2403_11721
