module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.BlockGraphsIso

import Mathlib.Tactic.Linarith

/-!
# Remark 1: `2`-Clique-Sums of Cliques are GI-Hard under LogSpace Reductions (§4.1)

This module completes Remark 1 (`main.tex:550-560`):

* `IsTwoCliqueSumOfCliques` and `twoCliqueSumGraph_isTwoCliqueSumOfCliques`: `G*` is a
  `2`-clique-sum of `K_n` and `|E(G)|` copies of `K_3`.
* `remark1_unpadded_of_four_le`: direct unpadded equivalence `G₁ ≅ G₂ ↔ G₁* ≅ G₂*` for graphs of
  order `≥ 4`.
* `remark1_GI_logSpaceReducible`: universal deterministic logarithmic-space reduction
  `LogSpaceReducible encGraphIsomorphism encGraphIsomorphism GraphIsomorphism
  TwoCliqueSumIsomorphism` via `G ↦ (G ⊕ K̄_4)*`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity
open SimpleGraph Set

/-! ### Remark 1 — `2`-Clique-Sums of Cliques are GI-Hard under `≤_L` (`main.tex:550-560`) -/

/-- A simple graph `H` is a *`2`-clique-sum of cliques* (`main.tex:546-559`) if it admits a finite
tree decomposition `(T, B)` whose bags are cliques of `H` and whose adjacent bags intersect in at
most `2` vertices (adhesion `≤ 2`). -/
@[expose]
def IsTwoCliqueSumOfCliques {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ (I : Type) (_ : Finite I) (T : SimpleGraph I) (B : I → Set V),
    T.IsTree ∧
    (∀ i, H.IsClique (B i)) ∧
    (∀ v : V, ∃ i, v ∈ B i) ∧
    (∀ u v : V, H.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
    (∀ v : V, (T.induce {i | v ∈ B i}).Connected) ∧
    (∀ i j, T.Adj i j → (B i ∩ B j).ncard ≤ 2)

/-- Every graph `twoCliqueSumGraph G` is a `2`-clique-sum of `K_n` and `|E(G)|` copies of `K_3`
(`main.tex:558-559`). -/
theorem twoCliqueSumGraph_isTwoCliqueSumOfCliques {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsTwoCliqueSumOfCliques (twoCliqueSumGraph G) := by
  classical
  obtain ⟨m, ⟨eEdge⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  -- Star tree on `I := Option (Fin m)`, with center `none` (bag `K_n`) and leaves `some idx`
  -- (bag `{a, b, v_e} ≅ K_3` where `e = eEdge.symm idx`).
  let T : SimpleGraph (Option (Fin m)) :=
    { Adj := fun x y => (x = none ∧ y.isSome) ∨ (x.isSome ∧ y = none)
      symm := ⟨fun x y h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun x h => by cases x <;> simp at h⟩ }
  let B : Option (Fin m) → Set (V ⊕ G.edgeSet) := fun i =>
    match i with
    | none => {x | ∃ v : V, x = .inl v}
    | some idx =>
      let e := eEdge.symm idx
      {x | x = .inr e ∨ ∃ v : V, x = .inl v ∧ v ∈ (e : Sym2 V)}
  have hT_conn : T.Connected := by
    refine ⟨fun x y => ?_⟩
    have hto : ∀ z : Option (Fin m), T.Reachable none z := fun z => by
      cases z with
      | none => rfl
      | some idx => exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    exact (hto x).symm.trans (hto y)
  have hT_acyc : T.IsAcyclic := by
    intro v p hp
    have hlen3 : 3 ≤ p.length := hp.three_le_length
    cases p with
    | nil => simp at hlen3
    | @cons _ w _ hvw q =>
      cases q with
      | nil => simp at hlen3
      | @cons _ u _ hwu r =>
        cases r with
        | nil => simp at hlen3
        | @cons _ z _ huz s =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
            List.mem_cons, not_or] at hnodup
          cases v with
          | none =>
            cases w with
            | none => exact hvw.ne rfl
            | some ew =>
              cases u with
              | some eu => simp [T] at hwu
              | none => exact hnodup.2.1 (SimpleGraph.Walk.end_mem_support s)
          | some ev =>
            cases w with
            | some ew => simp [T] at hvw
            | none =>
              cases u with
              | none => exact hwu.ne rfl
              | some eu =>
                cases z with
                | some ez => simp [T] at huz
                | none => exact hnodup.1.2 (SimpleGraph.Walk.start_mem_support s)
  refine ⟨Option (Fin m), inferInstance, T, B, ⟨hT_conn, hT_acyc⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- Each bag is a clique
    intro i x hx y hy hxy
    cases i with
    | none =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact fun h => hxy (congrArg Sum.inl h)
    | some idx =>
      rcases hx with rfl | ⟨a, rfl, ha⟩ <;> rcases hy with rfl | ⟨b, rfl, hb⟩
      · exact absurd rfl hxy
      · exact hb
      · exact ha
      · exact fun h => hxy (congrArg Sum.inl h)
  · -- Vertex cover
    rintro (a | e)
    · exact ⟨none, a, rfl⟩
    · exact ⟨some (eEdge e), Or.inl (by simp [eEdge.symm_apply_apply])⟩
  · -- Edge cover
    rintro (a | e) (b | f) hab
    · exact ⟨none, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · change a ∈ (f : Sym2 V) at hab
      exact ⟨some (eEdge f), Or.inr ⟨a, rfl, by simpa [eEdge.symm_apply_apply] using hab⟩,
        Or.inl (by simp [eEdge.symm_apply_apply])⟩
    · change b ∈ (e : Sym2 V) at hab
      exact ⟨some (eEdge e), Or.inl (by simp [eEdge.symm_apply_apply]),
        Or.inr ⟨b, rfl, by simpa [eEdge.symm_apply_apply] using hab⟩⟩
    · exact False.elim hab
  · -- Fiber connectedness
    rintro (a | e)
    · refine (SimpleGraph.connected_iff _).mpr ⟨fun x y => ?_, ⟨⟨none, a, rfl⟩⟩⟩
      have hto : ∀ z : {i | (.inl a : V ⊕ G.edgeSet) ∈ B i},
          (T.induce {i | (.inl a : V ⊕ G.edgeSet) ∈ B i}).Reachable ⟨none, a, rfl⟩ z := fun z => by
        rcases z with ⟨i, hi⟩
        cases i with
        | none => rfl
        | some idx => exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
      exact (hto x).symm.trans (hto y)
    · refine (SimpleGraph.connected_iff _).mpr
        ⟨fun x y => ?_, ⟨⟨some (eEdge e), Or.inl (by simp [eEdge.symm_apply_apply])⟩⟩⟩
      have huniq : ∀ z : {i | (.inr e : V ⊕ G.edgeSet) ∈ B i}, z.1 = some (eEdge e) := by
        rintro ⟨i, hi⟩
        cases i with
        | none => obtain ⟨_, h⟩ := hi; cases h
        | some idx =>
          rcases hi with h | ⟨_, h, _⟩
          · injection h with hf
            exact congrArg some
              (eEdge.symm.injective (by simpa [eEdge.symm_apply_apply] using hf.symm))
          · cases h
      have hxy : x = y := Subtype.ext ((huniq x).trans (huniq y).symm)
      rw [hxy]
  · -- Adhesion `≤ 2`
    intro i j hij
    have hcase : ∀ idx : Fin m, (B none ∩ B (some idx)).ncard ≤ 2 := fun idx => by
      rcases he_eq : eEdge.symm idx with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hsub : B none ∩ B (some idx) ⊆ {.inl u, .inl v} := by
          rintro x ⟨⟨a, rfl⟩, h2⟩
          dsimp only [B] at h2
          rw [he_eq] at h2
          rcases h2 with h | ⟨b, hb, hmem⟩
          · cases h
          · injection hb with hab; subst hab
            rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    rcases hij with ⟨rfl, hjs⟩ | ⟨his, rfl⟩
    · cases j with
      | none => simp at hjs
      | some idx => exact hcase idx
    · cases i with
      | none => simp at his
      | some idx => rw [Set.inter_comm]; exact hcase idx

/-- Exact graph isomorphism between `(twoCliqueSumGraphOf G).induced` and
`twoCliqueSumGraph G.induced`. -/
theorem twoCliqueSumGraphOf_iso (G : Graph) :
    Nonempty ((twoCliqueSumGraphOf G).induced ≃g twoCliqueSumGraph G.induced) := by
  classical
  set L := G.vertices.length
  let vs := (List.range (L + L * L)).filterMap (twoCliqueSumVertAt G)
  let es := (List.range (L * L + 2 * (L * L))).filterMap (twoCliqueSumEdgeAt G)
  have hdef : twoCliqueSumGraphOf G = ⟨vs, es⟩ := rfl
  rw [hdef]
  have hmem_vs (x : ℕ) : x ∈ vs ↔
      (∃ u < L, graphIsFirstVert G u = true ∧ x = 2 * u) ∨
      (∃ u < L, ∃ v < L, graphIsFirstVert G u = true ∧ graphIsFirstVert G v = true ∧
        u < v ∧ graphAdjIdx G u v = true ∧ x = 2 * (u * L + v) + 1) := by
    simp only [vs, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, hvk⟩
      rw [twoCliqueSumVertAt_eq] at hvk
      rw [show G.vertices.length = L from rfl] at hvk
      by_cases hkL : k < L
      · simp only [hkL, ↓reduceIte] at hvk
        split_ifs at hvk with hf
        injection hvk with hx; exact Or.inl ⟨k, hkL, hf, hx.symm⟩
      · simp only [hkL, ↓reduceIte] at hvk
        split_ifs at hvk with hcond
        injection hvk with hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (graphIsFirstVert_lt hcond.1.1.1)
        set idx := k - L
        have huL : idx / L < L := (Nat.div_lt_iff_lt_mul hLpos).mpr (by omega)
        have hvL : idx % L < L := Nat.mod_lt _ hLpos
        have hdm : (idx / L) * L + idx % L = idx := by
          have := Nat.div_add_mod idx L; rw [Nat.mul_comm] at this; exact this
        exact Or.inr ⟨idx / L, huL, idx % L, hvL, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2,
          by rw [hdm]; exact hx.symm⟩
    · rintro (⟨u, huL, hf, rfl⟩ | ⟨u, huL, v, hvL, hu, hv, hlt, hadj, rfl⟩)
      · exact ⟨u, by omega, by
          rw [twoCliqueSumVertAt_eq]; rw [show G.vertices.length = L from rfl]; simp [huL, hf]⟩
      · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) huL
        have hidx_lt : u * L + v < L * L := by
          have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL; nlinarith
        have hdiv : (u * L + v) / L = u := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
        have hmod : (u * L + v) % L = v := by
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
        exact ⟨L + (u * L + v), by omega, by
          rw [twoCliqueSumVertAt_eq]
          rw [show G.vertices.length = L from rfl]
          simp [show ¬(L + (u * L + v) < L) by omega, hdiv, hmod, hu, hv, hlt, hadj]⟩
  have hmem_es (a b : ℕ) : (a, b) ∈ es ↔
      (∃ u < L, ∃ v < L, graphIsFirstVert G u = true ∧ graphIsFirstVert G v = true ∧
        u < v ∧ a = 2 * u ∧ b = 2 * v) ∨
      (∃ u < L, ∃ v < L, graphIsFirstVert G u = true ∧ graphIsFirstVert G v = true ∧
        u < v ∧ graphAdjIdx G u v = true ∧ a = 2 * (u * L + v) + 1 ∧
        (b = 2 * u ∨ b = 2 * v)) := by
    simp only [es, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, he⟩
      rw [twoCliqueSumEdgeAt_eq] at he; dsimp only at he
      rw [show G.vertices.length = L from rfl] at he
      by_cases hkL2 : k < L * L
      · simp only [hkL2, ↓reduceIte] at he
        split_ifs at he with hcond
        injection he with hpair
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (graphIsFirstVert_lt hcond.1.1)
        exact Or.inl ⟨k / L, (Nat.div_lt_iff_lt_mul hLpos).mpr hkL2, k % L, Nat.mod_lt _ hLpos,
          hcond.1.1, hcond.1.2, hcond.2, (congrArg Prod.fst hpair).symm,
          (congrArg Prod.snd hpair).symm⟩
      · simp only [hkL2, ↓reduceIte] at he
        set eidx := k - L * L
        set idx := eidx / 2
        by_cases hcond : (graphIsFirstVert G (idx / L) && graphIsFirstVert G (idx % L) &&
            decide (idx / L < idx % L) && graphAdjIdx G (idx / L) (idx % L)) = true
        · simp only [hcond, ↓reduceIte] at he
          injection he with hpair
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (graphIsFirstVert_lt hcond.1.1.1)
          have hidx_lt : idx < L * L := by omega
          have huL : idx / L < L := (Nat.div_lt_iff_lt_mul hLpos).mpr hidx_lt
          have hvL : idx % L < L := Nat.mod_lt _ hLpos
          have hdm : (idx / L) * L + idx % L = idx := by
            have := Nat.div_add_mod idx L; rw [Nat.mul_comm] at this; exact this
          have ha := congrArg Prod.fst hpair
          have hb := congrArg Prod.snd hpair
          refine Or.inr ⟨idx / L, huL, idx % L, hvL, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2,
            by rw [hdm]; exact ha.symm, ?_⟩
          by_cases hev : eidx % 2 = 0
          · simp only [hev, ↓reduceIte] at hb; exact Or.inl hb.symm
          · simp only [hev, ↓reduceIte] at hb; exact Or.inr hb.symm
        · simp only [hcond] at he; cases he
    · rintro (⟨u, huL, v, hvL, hu, hv, hlt, rfl, rfl⟩ |
        ⟨u, huL, v, hvL, hu, hv, hlt, hadj, rfl, hside⟩)
      · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) huL
        have hidx_lt : u * L + v < L * L := by
          have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL; nlinarith
        have hdiv : (u * L + v) / L = u := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
        have hmod : (u * L + v) % L = v := by
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
        exact ⟨u * L + v, by omega, by
          rw [twoCliqueSumEdgeAt_eq]
          rw [show G.vertices.length = L from rfl]
          simp [hidx_lt, hdiv, hmod, hu, hv, hlt]⟩
      · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) huL
        have hidx_lt : u * L + v < L * L := by
          have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL; nlinarith
        have hdiv : (u * L + v) / L = u := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
        have hmod : (u * L + v) % L = v := by
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
        rcases hside with rfl | rfl
        · refine ⟨L * L + 2 * (u * L + v), by omega, ?_⟩
          rw [twoCliqueSumEdgeAt_eq]
          rw [show G.vertices.length = L from rfl]
          simp [show ¬(L * L + 2 * (u * L + v) < L * L) by omega,
            Nat.mul_div_cancel_left _ (by omega : 0 < 2), hdiv, hmod, hu, hv, hlt, hadj]
        · refine ⟨L * L + (2 * (u * L + v) + 1), by omega, ?_⟩
          rw [twoCliqueSumEdgeAt_eq]
          rw [show G.vertices.length = L from rfl]
          have hd : (2 * (u * L + v) + 1) / 2 = u * L + v := by omega
          have hm : (2 * (u * L + v) + 1) % 2 = 1 := by omega
          simp [show ¬(L * L + (2 * (u * L + v) + 1) < L * L) by omega,
            hd, hm, hdiv, hmod, hu, hv, hlt, hadj]
  -- Canonical ordered-pair representation of every edge `e ∈ G.induced.edgeSet`
  have hedge_ord (e : G.induced.edgeSet) :
      ∃! p : ℕ × ℕ, p.1 < L ∧ p.2 < L ∧ graphIsFirstVert G p.1 = true ∧
        graphIsFirstVert G p.2 = true ∧ p.1 < p.2 ∧ graphAdjIdx G p.1 p.2 = true ∧
        ∃ (hu : graphIsFirstVert G p.1 = true) (hv : graphIsFirstVert G p.2 = true),
          (e : Sym2 _) = s(vertOfFirstIdx G hu, vertOfFirstIdx G hv) := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.induced.Adj a b := he
      have hne : firstVertOf G a ≠ firstVertOf G b := (firstVertOf_injective G).ne hab.ne
      have hpair : ∃ u v : {x // x ∈ G.vertices},
          G.induced.Adj u v ∧ firstVertOf G u < firstVertOf G v ∧ s(u, v) = s(a, b) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨a, b, hab, hlt, rfl⟩
        · exact ⟨b, a, hab.symm, hgt, Sym2.eq_swap⟩
      obtain ⟨u, v, huv, hlt, hseq⟩ := hpair
      refine ⟨(firstVertOf G u, firstVertOf G v), ⟨firstVertOf_lt G u, firstVertOf_lt G v,
        graphIsFirstVert_firstVertOf G u, graphIsFirstVert_firstVertOf G v, hlt,
        (graphAdjIdx_firstVertOf G u v).mpr huv, graphIsFirstVert_firstVertOf G u,
        graphIsFirstVert_firstVertOf G v, by
          simp [vertOfFirstIdx_firstVertOf, hseq]⟩, ?_⟩
      rintro ⟨u', v'⟩ ⟨_, _, _, _, hlt', _, hu', hv', heq⟩
      have hsym : s(vertOfFirstIdx G hu', vertOfFirstIdx G hv') = s(u, v) :=
        heq.symm.trans hseq.symm
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := congrArg (firstVertOf G) h1
        have e2 := congrArg (firstVertOf G) h2
        rw [firstVertOf_vertOfFirstIdx] at e1 e2
        exact Prod.ext e1 e2
      · have e1 := congrArg (firstVertOf G) h1
        have e2 := congrArg (firstVertOf G) h2
        rw [firstVertOf_vertOfFirstIdx] at e1 e2
        omega
  let toVert : ({x // x ∈ G.vertices} ⊕ G.induced.edgeSet) → {x // x ∈ vs} := fun z =>
    match z with
    | .inl v => ⟨2 * firstVertOf G v,
        (hmem_vs _).mpr (Or.inl ⟨firstVertOf G v, firstVertOf_lt G v,
          graphIsFirstVert_firstVertOf G v, rfl⟩)⟩
    | .inr e =>
      let p := (hedge_ord e).choose
      let hp := (hedge_ord e).choose_spec.1
      ⟨2 * (p.1 * L + p.2) + 1,
        (hmem_vs _).mpr (Or.inr ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
          hp.2.2.2.2.2.1, rfl⟩)⟩
  have hfromVert : ∀ x : {x // x ∈ vs}, ∃! z, toVert z = x := by
    intro ⟨x, hx⟩
    rcases (hmem_vs x).mp hx with ⟨u, huL, hu, rfl⟩ | ⟨u, huL, v, hvL, hu, hv, hlt, hadj, rfl⟩
    · refine ⟨.inl (vertOfFirstIdx G hu), Subtype.ext (by
          simp only [toVert, firstVertOf_vertOfFirstIdx]), fun z hz => ?_⟩
      cases z with
      | inr e => have := congrArg Subtype.val hz; simp only [toVert] at this; omega
      | inl w =>
        have := congrArg Subtype.val hz; simp only [toVert] at this
        exact congrArg Sum.inl (firstVertOf_injective G
          (by rw [firstVertOf_vertOfFirstIdx]; omega))
    · have hadj' : G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
        (graphAdjIdx_iff_induced G hu hv).mp hadj
      let e : G.induced.edgeSet := ⟨s(vertOfFirstIdx G hu, vertOfFirstIdx G hv), hadj'⟩
      have hp_eq : (hedge_ord e).choose = (u, v) :=
        (hedge_ord e).unique (hedge_ord e).choose_spec.1
          ⟨huL, hvL, hu, hv, hlt, hadj, hu, hv, rfl⟩
      refine ⟨.inr e, Subtype.ext (by simp only [toVert, hp_eq]), fun z hz => ?_⟩
      cases z with
      | inl w => have := congrArg Subtype.val hz; simp only [toVert] at this; omega
      | inr e' =>
        have hval := congrArg Subtype.val hz; simp only [toVert] at hval
        set p' := (hedge_ord e').choose
        have hp' := (hedge_ord e').choose_spec.1
        have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) huL
        have hidx_eq : p'.1 * L + p'.2 = u * L + v := by omega
        have hp1 : p'.1 = u := by
          have h1 := congrArg (· / L) hidx_eq
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp'.2.1, Nat.add_zero,
            Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero] at h1
          exact h1
        have hp2 : p'.2 = v := by
          have h2 := congrArg (· % L) hidx_eq
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp'.2.1,
            Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL] at h2
          exact h2
        obtain ⟨hu', hv', he'eq⟩ := hp'.2.2.2.2.2.2
        have hu_eq : vertOfFirstIdx G hu' = vertOfFirstIdx G hu :=
          firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx,
            firstVertOf_vertOfFirstIdx, hp1])
        have hv_eq : vertOfFirstIdx G hv' = vertOfFirstIdx G hv :=
          firstVertOf_injective G (by rw [firstVertOf_vertOfFirstIdx,
            firstVertOf_vertOfFirstIdx, hp2])
        exact congrArg Sum.inr (Subtype.ext (by rw [he'eq, hu_eq, hv_eq]))
  let invVert : {x // x ∈ vs} → ({x // x ∈ G.vertices} ⊕ G.induced.edgeSet) :=
    fun x => (hfromVert x).choose
  let e : {x // x ∈ vs} ≃ ({x // x ∈ G.vertices} ⊕ G.induced.edgeSet) :=
    ⟨invVert, toVert, fun x => (hfromVert x).choose_spec.1,
      fun z => (hfromVert (toVert z)).unique (hfromVert (toVert z)).choose_spec.1 rfl⟩
  have hadj_to : ∀ z₁ z₂,
      (⟨vs, es⟩ : Graph).induced.Adj (toVert z₁) (toVert z₂) ↔
        (twoCliqueSumGraph G.induced).Adj z₁ z₂ := by
    intro z₁ z₂
    change ((toVert z₁).1 ≠ (toVert z₂).1 ∧
        (((toVert z₁).1, (toVert z₂).1) ∈ es ∨ ((toVert z₂).1, (toVert z₁).1) ∈ es)) ↔ _
    rcases z₁ with a | e₁ <;> rcases z₂ with b | e₂
    · simp only [twoCliqueSumGraph_adj_inl_inl, toVert]
      constructor
      · rintro ⟨hne, _⟩ heq; subst heq; exact hne rfl
      · intro hne
        have hne_i : firstVertOf G a ≠ firstVertOf G b := (firstVertOf_injective G).ne hne
        refine ⟨by omega, ?_⟩
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · exact Or.inl ((hmem_es _ _).mpr (Or.inl ⟨firstVertOf G a, firstVertOf_lt G a,
            firstVertOf G b, firstVertOf_lt G b, graphIsFirstVert_firstVertOf G a,
            graphIsFirstVert_firstVertOf G b, hlt, rfl, rfl⟩))
        · exact Or.inr ((hmem_es _ _).mpr (Or.inl ⟨firstVertOf G b, firstVertOf_lt G b,
            firstVertOf G a, firstVertOf_lt G a, graphIsFirstVert_firstVertOf G b,
            graphIsFirstVert_firstVertOf G a, hgt, rfl, rfl⟩))
    · set p := (hedge_ord e₂).choose
      have hp := (hedge_ord e₂).choose_spec.1
      obtain ⟨hu, hv, he₂eq⟩ := hp.2.2.2.2.2.2
      rw [twoCliqueSumGraph_adj_inl_inr]; dsimp only [toVert]
      change (2 * firstVertOf G a ≠ 2 * (p.1 * L + p.2) + 1 ∧
        ((2 * firstVertOf G a, 2 * (p.1 * L + p.2) + 1) ∈ es ∨
          (2 * (p.1 * L + p.2) + 1, 2 * firstVertOf G a) ∈ es)) ↔ a ∈ (e₂ : Sym2 _)
      conv_rhs => rw [he₂eq, Sym2.mem_iff]
      have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (firstVertOf_lt G a)
      constructor
      · rintro ⟨_, hm | hm⟩
        · rcases (hmem_es _ _).mp hm with ⟨_, _, _, _, _, _, _, _, hb⟩ | ⟨_, _, _, _, _, _, _, _,
          ha, _⟩
          · omega
          · omega
        · rcases (hmem_es _ _).mp hm with ⟨_, _, _, _, _, _, _, ha, _⟩ |
            ⟨u', hu'L, v', hv'L, _, _, _, _, ha, hb⟩
          · omega
          · have hidx_eq : u' * L + v' = p.1 * L + p.2 := by omega
            have hu_eq : u' = p.1 := by
              have h1 := congrArg (· / L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hv'L, Nat.add_zero,
                Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp.2.1,
                  Nat.add_zero] at h1
              exact h1
            have hv_eq : v' = p.2 := by
              have h2 := congrArg (· % L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hv'L,
                Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.1] at h2
              exact h2
            rcases hb with hb | hb
            · exact Or.inl (firstVertOf_injective G
                (by rw [firstVertOf_vertOfFirstIdx]; change firstVertOf G a = p.1; omega))
            · exact Or.inr (firstVertOf_injective G
                (by rw [firstVertOf_vertOfFirstIdx]; change firstVertOf G a = p.2; omega))
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inr ((hmem_es _ _).mpr (Or.inr ⟨p.1, hp.1, p.2, hp.2.1,
            hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, rfl,
            Or.inl (by rw [firstVertOf_vertOfFirstIdx])⟩))⟩
        · exact ⟨by omega, Or.inr ((hmem_es _ _).mpr (Or.inr ⟨p.1, hp.1, p.2, hp.2.1,
            hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, rfl,
            Or.inr (by rw [firstVertOf_vertOfFirstIdx])⟩))⟩
    · set p := (hedge_ord e₁).choose
      have hp := (hedge_ord e₁).choose_spec.1
      obtain ⟨hu, hv, he₁eq⟩ := hp.2.2.2.2.2.2
      rw [twoCliqueSumGraph_adj_inr_inl]; dsimp only [toVert]
      change (2 * (p.1 * L + p.2) + 1 ≠ 2 * firstVertOf G b ∧
        ((2 * (p.1 * L + p.2) + 1, 2 * firstVertOf G b) ∈ es ∨
          (2 * firstVertOf G b, 2 * (p.1 * L + p.2) + 1) ∈ es)) ↔ b ∈ (e₁ : Sym2 _)
      conv_rhs => rw [he₁eq, Sym2.mem_iff]
      have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (firstVertOf_lt G b)
      constructor
      · rintro ⟨_, hm | hm⟩
        · rcases (hmem_es _ _).mp hm with ⟨_, _, _, _, _, _, _, ha, _⟩ |
            ⟨u', hu'L, v', hv'L, _, _, _, _, ha, hb⟩
          · omega
          · have hidx_eq : u' * L + v' = p.1 * L + p.2 := by omega
            have hu_eq : u' = p.1 := by
              have h1 := congrArg (· / L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hv'L, Nat.add_zero,
                Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp.2.1,
                  Nat.add_zero] at h1
              exact h1
            have hv_eq : v' = p.2 := by
              have h2 := congrArg (· % L) hidx_eq
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hv'L,
                Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2.1] at h2
              exact h2
            rcases hb with hb | hb
            · exact Or.inl (firstVertOf_injective G
                (by rw [firstVertOf_vertOfFirstIdx]; change firstVertOf G b = p.1; omega))
            · exact Or.inr (firstVertOf_injective G
                (by rw [firstVertOf_vertOfFirstIdx]; change firstVertOf G b = p.2; omega))
        · rcases (hmem_es _ _).mp hm with ⟨_, _, _, _, _, _, _, _, hb⟩ | ⟨_, _, _, _, _, _, _, _,
          ha, _⟩
          · omega
          · omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl ((hmem_es _ _).mpr (Or.inr ⟨p.1, hp.1, p.2, hp.2.1,
            hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, rfl,
            Or.inl (by rw [firstVertOf_vertOfFirstIdx])⟩))⟩
        · exact ⟨by omega, Or.inl ((hmem_es _ _).mpr (Or.inr ⟨p.1, hp.1, p.2, hp.2.1,
            hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, rfl,
            Or.inr (by rw [firstVertOf_vertOfFirstIdx])⟩))⟩
    · simp only [twoCliqueSumGraph_adj_inr_inr, toVert, iff_false, not_and, not_or]
      intro _
      constructor <;> intro hm <;>
        (rcases (hmem_es _ _).mp hm with ⟨_, _, _, _, _, _, _, _, hb⟩ | ⟨_, _, _, _, _, _, _, _, _,
          hb⟩
         · omega
         · rcases hb with hb | hb <;> omega)
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  have := hadj_to (e x) (e y)
  rw [show toVert (e x) = x from e.symm_apply_apply x,
    show toVert (e y) = y from e.symm_apply_apply y] at this
  exact this.symm

/-- Disjoint union of `G` with 4 isolated vertices (`Fin 4`). -/
private def padFourSimple {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin 4 ⊕ V) where
  Adj x y :=
    match x, y with
    | .inr a, .inr b => G.Adj a b
    | _, _ => False
  symm := ⟨fun x y h => by
    rcases x with _ | a <;> rcases y with _ | b
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact h.symm⟩
  loopless := ⟨fun x => by rcases x with _ | a <;> simp⟩

private theorem padFourGraph_iso (G : Graph) :
    Nonempty ((padFourGraph G).induced ≃g padFourSimple G.induced) := by
  classical
  set L := G.vertices.length
  let vs := (List.range (L + 4)).filterMap (padFourVertAt G)
  let es := (List.range (L * L)).filterMap (padFourEdgeAt G)
  have hdef : padFourGraph G = ⟨vs, es⟩ := rfl
  rw [hdef]
  have hmem_vs (x : ℕ) : x ∈ vs ↔
      x < 4 ∨ (4 ≤ x ∧ graphIsFirstVert G (x - 4) = true) := by
    simp only [vs, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k, _, hvk⟩
      rw [padFourVertAt_eq] at hvk
      by_cases hk4 : k < 4
      · simp only [hk4, ↓reduceIte, Option.some.injEq] at hvk; subst hvk; exact Or.inl hk4
      · simp only [hk4, ↓reduceIte] at hvk
        split_ifs at hvk with hf
        injection hvk with hx; subst hx; exact Or.inr ⟨by omega, hf⟩
    · rintro (hx4 | ⟨hx4, hf⟩)
      · exact ⟨x, by omega, by rw [padFourVertAt_eq]; simp [hx4]⟩
      · have hlt := graphIsFirstVert_lt hf
        exact ⟨x, by omega, by rw [padFourVertAt_eq]; simp [show ¬(x < 4) by omega, hf]⟩
  have hmem_es (a b : ℕ) : (a, b) ∈ es ↔
      ∃ i < L, ∃ j < L, graphIsFirstVert G i = true ∧ graphIsFirstVert G j = true ∧
        i < j ∧ graphAdjIdx G i j = true ∧ a = i + 4 ∧ b = j + 4 := by
    simp only [es, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨idx, hidx, he⟩
      rw [padFourEdgeAt_eq] at he; dsimp only at he
      split_ifs at he with hcond
      injection he with hpair
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (graphIsFirstVert_lt hcond.1.1.1)
      exact ⟨idx / L, (Nat.div_lt_iff_lt_mul hLpos).mpr hidx, idx % L, Nat.mod_lt _ hLpos,
        hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2,
        (congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
    · rintro ⟨i, hiL, j, hjL, hi, hj, hlt, hadj, rfl, rfl⟩
      have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hiL
      have hidx_lt : i * L + j < L * L := by
        have : (i + 1) * L ≤ L * L := Nat.mul_le_mul_right L hiL; nlinarith
      have hdiv : (i * L + j) / L = i := by
        rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hjL, Nat.add_zero]
      have hmod : (i * L + j) % L = j := by
        rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hjL]
      exact ⟨i * L + j, hidx_lt, by
        rw [padFourEdgeAt_eq]
        rw [show G.vertices.length = L from rfl]
        simp [hdiv, hmod, hi, hj, hlt, hadj]⟩
  let toVert : (Fin 4 ⊕ {x // x ∈ G.vertices}) → {x // x ∈ vs} := fun z =>
    match z with
    | .inl i => ⟨i.1, (hmem_vs _).mpr (Or.inl i.isLt)⟩
    | .inr v => ⟨firstVertOf G v + 4, (hmem_vs _).mpr
        (Or.inr ⟨by omega, by simp [graphIsFirstVert_firstVertOf G v]⟩)⟩
  let invVert : {x // x ∈ vs} → (Fin 4 ⊕ {x // x ∈ G.vertices}) := fun ⟨x, hx⟩ =>
    if h4 : x < 4 then .inl ⟨x, h4⟩
    else .inr (vertOfFirstIdx G (((hmem_vs x).mp hx).resolve_left h4).2)
  let e : {x // x ∈ vs} ≃ (Fin 4 ⊕ {x // x ∈ G.vertices}) :=
    ⟨invVert, toVert,
      fun ⟨x, hx⟩ => by
        dsimp only [invVert, toVert]
        by_cases h4 : x < 4
        · simp [h4]
        · simp only [h4, ↓reduceDIte, Subtype.mk.injEq, firstVertOf_vertOfFirstIdx]; omega,
      fun z => by
        cases z with
        | inl i => simp [toVert, invVert, i.isLt]
        | inr v =>
          simp only [toVert, invVert, show ¬(firstVertOf G v + 4 < 4) by omega, ↓reduceDIte,
            Sum.inr.injEq]
          apply firstVertOf_injective G
          rw [firstVertOf_vertOfFirstIdx]; omega⟩
  refine ⟨⟨e, fun {x y} => ?_⟩⟩
  have hadj_to : ∀ z₁ z₂,
      (⟨vs, es⟩ : Graph).induced.Adj (toVert z₁) (toVert z₂) ↔
        (padFourSimple G.induced).Adj z₁ z₂ := by
    intro z₁ z₂
    change ((toVert z₁).1 ≠ (toVert z₂).1 ∧
        (((toVert z₁).1, (toVert z₂).1) ∈ es ∨ ((toVert z₂).1, (toVert z₁).1) ∈ es)) ↔ _
    rcases z₁ with i | a <;> rcases z₂ with j | b
    · simp only [padFourSimple, toVert, iff_false, not_and, not_or]
      intro _
      constructor <;> intro hm <;>
        (obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := (hmem_es _ _).mp hm; have := i.isLt;
         have := j.isLt; omega)
    · simp only [padFourSimple, toVert, iff_false, not_and, not_or]
      intro _
      constructor <;> intro hm <;>
        (obtain ⟨_, _, _, _, _, _, _, _, ha, hb⟩ := (hmem_es _ _).mp hm; have := i.isLt; omega)
    · simp only [padFourSimple, toVert, iff_false, not_and, not_or]
      intro _
      constructor <;> intro hm <;>
        (obtain ⟨_, _, _, _, _, _, _, _, ha, hb⟩ := (hmem_es _ _).mp hm; have := j.isLt; omega)
    · simp only [padFourSimple, toVert]
      constructor
      · rintro ⟨_, hm | hm⟩
        · obtain ⟨i, _, j, _, hi, hj, _, hadj, ha, hb⟩ := (hmem_es _ _).mp hm
          have ha' : i = firstVertOf G a := by omega
          have hb' : j = firstVertOf G b := by omega
          exact (graphAdjIdx_firstVertOf G a b).mp (by rwa [← ha', ← hb'])
        · obtain ⟨i, _, j, _, hi, hj, _, hadj, ha, hb⟩ := (hmem_es _ _).mp hm
          have ha' : i = firstVertOf G b := by omega
          have hb' : j = firstVertOf G a := by omega
          exact ((graphAdjIdx_firstVertOf G b a).mp (by rwa [← ha', ← hb'])).symm
      · intro hab
        have hne : firstVertOf G a ≠ firstVertOf G b := (firstVertOf_injective G).ne hab.ne
        refine ⟨by omega, ?_⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ((hmem_es _ _).mpr ⟨firstVertOf G a, firstVertOf_lt G a,
            firstVertOf G b, firstVertOf_lt G b, graphIsFirstVert_firstVertOf G a,
            graphIsFirstVert_firstVertOf G b, hlt, (graphAdjIdx_firstVertOf G a b).mpr hab,
            rfl, rfl⟩)
        · exact Or.inr ((hmem_es _ _).mpr ⟨firstVertOf G b, firstVertOf_lt G b,
            firstVertOf G a, firstVertOf_lt G a, graphIsFirstVert_firstVertOf G b,
            graphIsFirstVert_firstVertOf G a, hgt, (graphAdjIdx_firstVertOf G b a).mpr hab.symm,
            rfl, rfl⟩)
  have := hadj_to (e x) (e y)
  rw [show toVert (e x) = x from e.symm_apply_apply x,
    show toVert (e y) = y from e.symm_apply_apply y] at this
  exact this.symm

private theorem padFourSimple_iso_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    Nonempty (padFourSimple G₁ ≃g padFourSimple G₂) ↔ Nonempty (G₁ ≃g G₂) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  constructor
  · rintro ⟨ψ⟩
    -- Non-isolated vertices of `padFourSimple G₁` are `Sum.inr v` with `∃ u, G₁.Adj v u`!
    let hasNb₁ (v : V₁) : Prop := ∃ u : V₁, G₁.Adj v u
    let hasNb₂ (w : V₂) : Prop := ∃ u : V₂, G₂.Adj w u
    have hψ_nb : ∀ v : V₁, hasNb₁ v → ∃ w : V₂, ψ (.inr v) = .inr w ∧ hasNb₂ w := by
      rintro v ⟨u, hvu⟩
      have hadj : (padFourSimple G₂).Adj (ψ (.inr v)) (ψ (.inr u)) :=
        ψ.map_rel_iff.mpr hvu
      cases h1 : ψ (.inr v) with
      | inl i => rw [h1] at hadj; cases ψ (.inr u) <;> simp [padFourSimple] at hadj
      | inr w =>
        cases h2 : ψ (.inr u) with
        | inl j => rw [h1, h2] at hadj; simp [padFourSimple] at hadj
        | inr w' => rw [h1, h2] at hadj; exact ⟨w, rfl, w', hadj⟩
    have hψs_nb : ∀ w : V₂, hasNb₂ w → ∃ v : V₁, ψ.symm (.inr w) = .inr v ∧ hasNb₁ v := by
      rintro w ⟨u, hwu⟩
      have hadj : (padFourSimple G₁).Adj (ψ.symm (.inr w)) (ψ.symm (.inr u)) :=
        ψ.symm.map_rel_iff.mpr hwu
      cases h1 : ψ.symm (.inr w) with
      | inl i => rw [h1] at hadj; cases ψ.symm (.inr u) <;> simp [padFourSimple] at hadj
      | inr v =>
        cases h2 : ψ.symm (.inr u) with
        | inl j => rw [h1, h2] at hadj; simp [padFourSimple] at hadj
        | inr v' => rw [h1, h2] at hadj; exact ⟨v, rfl, v', hadj⟩
    have hcard_all : Fintype.card (Fin 4 ⊕ V₁) = Fintype.card (Fin 4 ⊕ V₂) :=
      Fintype.card_congr ψ.toEquiv
    have hcard_V : Fintype.card V₁ = Fintype.card V₂ := by
      simp only [Fintype.card_sum, Fintype.card_fin] at hcard_all; omega
    let eNB : {v : V₁ // hasNb₁ v} ≃ {w : V₂ // hasNb₂ w} :=
      ⟨fun ⟨v, hv⟩ => ⟨(hψ_nb v hv).choose, (hψ_nb v hv).choose_spec.2⟩,
       fun ⟨w, hw⟩ => ⟨(hψs_nb w hw).choose, (hψs_nb w hw).choose_spec.2⟩,
       fun ⟨v, hv⟩ => Subtype.ext (Sum.inr.inj (by
         have h1 := (hψ_nb v hv).choose_spec.1
         have h2 := (hψs_nb _ (hψ_nb v hv).choose_spec.2).choose_spec.1
         rw [← h2, ← h1, ψ.symm_apply_apply])),
       fun ⟨w, hw⟩ => Subtype.ext (Sum.inr.inj (by
         have h1 := (hψs_nb w hw).choose_spec.1
         have h2 := (hψ_nb _ (hψs_nb w hw).choose_spec.2).choose_spec.1
         rw [← h2, ← h1, ψ.apply_symm_apply]))⟩
    have hcard_nb : Fintype.card {v : V₁ // hasNb₁ v} = Fintype.card {w : V₂ // hasNb₂ w} :=
      Fintype.card_congr eNB
    have hpart₁ := Fintype.card_subtype_compl hasNb₁
    have hpart₂ := Fintype.card_subtype_compl hasNb₂
    have hcard_iso : Fintype.card {v : V₁ // ¬hasNb₁ v} = Fintype.card {w : V₂ // ¬hasNb₂ w} := by
      omega
    let eIso : {v : V₁ // ¬hasNb₁ v} ≃ {w : V₂ // ¬hasNb₂ w} := Fintype.equivOfCardEq hcard_iso
    let toFun : V₁ → V₂ := fun v =>
      if hv : hasNb₁ v then (eNB ⟨v, hv⟩).1 else (eIso ⟨v, hv⟩).1
    let invFun : V₂ → V₁ := fun w =>
      if hw : hasNb₂ w then (eNB.symm ⟨w, hw⟩).1 else (eIso.symm ⟨w, hw⟩).1
    have hleft : Function.LeftInverse invFun toFun := fun v => by
      by_cases hv : hasNb₁ v
      · have hto : toFun v = (eNB ⟨v, hv⟩).1 := by simp [toFun, hv]
        rw [hto]; simp only [invFun, (eNB ⟨v, hv⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (eNB.symm_apply_apply ⟨v, hv⟩)
      · have hto : toFun v = (eIso ⟨v, hv⟩).1 := by simp [toFun, hv]
        rw [hto]; simp only [invFun, (eIso ⟨v, hv⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (eIso.symm_apply_apply ⟨v, hv⟩)
    have hright : Function.RightInverse invFun toFun := fun w => by
      by_cases hw : hasNb₂ w
      · have hinv : invFun w = (eNB.symm ⟨w, hw⟩).1 := by simp [invFun, hw]
        rw [hinv]; simp only [toFun, (eNB.symm ⟨w, hw⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (eNB.apply_symm_apply ⟨w, hw⟩)
      · have hinv : invFun w = (eIso.symm ⟨w, hw⟩).1 := by simp [invFun, hw]
        rw [hinv]; simp only [toFun, (eIso.symm ⟨w, hw⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (eIso.apply_symm_apply ⟨w, hw⟩)
    refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {a b} => ?_⟩⟩
    constructor
    · intro hab
      have ha2 : hasNb₂ (toFun a) := ⟨toFun b, hab⟩
      have hb2 : hasNb₂ (toFun b) := ⟨toFun a, hab.symm⟩
      have ha1 : hasNb₁ a := by
        by_contra hno
        have : ¬hasNb₂ (toFun a) := by simp only [toFun, hno, ↓reduceDIte]; exact (eIso ⟨a, hno⟩).2
        exact this ha2
      have hb1 : hasNb₁ b := by
        by_contra hno
        have : ¬hasNb₂ (toFun b) := by simp only [toFun, hno, ↓reduceDIte]; exact (eIso ⟨b, hno⟩).2
        exact this hb2
      have ha_eq : ψ (.inr a) = .inr (toFun a) := by
        simp only [toFun, ha1, ↓reduceDIte]; exact (hψ_nb a ha1).choose_spec.1
      have hb_eq : ψ (.inr b) = .inr (toFun b) := by
        simp only [toFun, hb1, ↓reduceDIte]; exact (hψ_nb b hb1).choose_spec.1
      have : (padFourSimple G₂).Adj (ψ (.inr a)) (ψ (.inr b)) := by rw [ha_eq, hb_eq]; exact hab
      exact ψ.map_rel_iff.mp this
    · intro hab
      have ha1 : hasNb₁ a := ⟨b, hab⟩
      have hb1 : hasNb₁ b := ⟨a, hab.symm⟩
      have ha_eq : ψ (.inr a) = .inr (toFun a) := by
        simp only [toFun, ha1, ↓reduceDIte]; exact (hψ_nb a ha1).choose_spec.1
      have hb_eq : ψ (.inr b) = .inr (toFun b) := by
        simp only [toFun, hb1, ↓reduceDIte]; exact (hψ_nb b hb1).choose_spec.1
      have h2 : (padFourSimple G₂).Adj (ψ (.inr a)) (ψ (.inr b)) := ψ.map_rel_iff.mpr hab
      rw [ha_eq, hb_eq] at h2
      exact h2
  · rintro ⟨φ⟩
    refine ⟨⟨Equiv.sumCongr (Equiv.refl (Fin 4)) φ.toEquiv, fun {x y} => ?_⟩⟩
    rcases x with i | a <;> rcases y with j | b <;> simp [padFourSimple, φ.map_rel_iff]

/-- **Isomorphism of `2`-Clique-Sums of Cliques** (`main.tex:550-560`). -/
@[expose]
def TwoCliqueSumIsomorphism : Set GraphIsomorphismInstance :=
  {x | IsTwoCliqueSumOfCliques x.first.induced ∧ IsTwoCliqueSumOfCliques x.second.induced ∧
    Nonempty (x.first.induced ≃g x.second.induced)}

private theorem isTwoCliqueSumOfCliques_of_iso {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (h : IsTwoCliqueSumOfCliques H₁) :
    IsTwoCliqueSumOfCliques H₂ := by
  obtain ⟨I, hfin, T, B, hT, hcl, hcov, hedge, hfib, hadh⟩ := h
  refine ⟨I, hfin, T, fun i => φ '' B i, hT, fun i => ?_, fun v => ?_, fun u v huv => ?_,
    fun v => ?_, fun i j hij => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact φ.map_rel_iff.mpr (hcl i ha hb (fun h => hne (congrArg φ h)))
  · obtain ⟨i, hi⟩ := hcov (φ.symm v)
    exact ⟨i, φ.symm v, hi, φ.apply_symm_apply v⟩
  · obtain ⟨i, hu, hv⟩ := hedge (φ.symm u) (φ.symm v) (φ.symm.map_rel_iff.mpr huv)
    exact ⟨i, ⟨φ.symm u, hu, φ.apply_symm_apply u⟩, ⟨φ.symm v, hv, φ.apply_symm_apply v⟩⟩
  · have hset : {i | v ∈ φ '' B i} = {i | φ.symm v ∈ B i} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [φ.symm_apply_apply]
      · intro h; exact ⟨φ.symm v, h, φ.apply_symm_apply v⟩
    rw [hset]; exact hfib (φ.symm v)
  · rw [← Set.image_inter φ.injective, Set.ncard_image_of_injective _ φ.injective]
    exact hadh i j hij

/-- **Remark 1 (Direct Unpadded Reduction on Graphs of Order `≥ 4`, `main.tex:555-560`)**:
for any two graphs `G₁, G₂` with at least `4` vertices, `G₁ ≅ G₂ ↔ G₁* ≅ G₂*` inside
`TwoCliqueSumIsomorphism`. -/
theorem remark1_unpadded_of_four_le {G₁ G₂ : Graph}
    (h₁ : 4 ≤ Nat.card {x // x ∈ G₁.vertices}) (h₂ : 4 ≤ Nat.card {x // x ∈ G₂.vertices}) :
    Nonempty (G₁.induced ≃g G₂.induced) ↔
      (⟨twoCliqueSumGraphOf G₁, twoCliqueSumGraphOf G₂⟩ : GraphIsomorphismInstance) ∈
        TwoCliqueSumIsomorphism := by
  obtain ⟨φ₁⟩ := twoCliqueSumGraphOf_iso G₁
  obtain ⟨φ₂⟩ := twoCliqueSumGraphOf_iso G₂
  have hc₁ : IsTwoCliqueSumOfCliques (twoCliqueSumGraphOf G₁).induced :=
    isTwoCliqueSumOfCliques_of_iso φ₁.symm (twoCliqueSumGraph_isTwoCliqueSumOfCliques G₁.induced)
  have hc₂ : IsTwoCliqueSumOfCliques (twoCliqueSumGraphOf G₂).induced :=
    isTwoCliqueSumOfCliques_of_iso φ₂.symm (twoCliqueSumGraph_isTwoCliqueSumOfCliques G₂.induced)
  simp only [TwoCliqueSumIsomorphism, Set.mem_ofPred_eq, hc₁, hc₂, true_and]
  rw [twoCliqueSumGraph_iso_iff_of_four_le h₁ h₂]
  constructor
  · rintro ⟨ψ⟩; exact ⟨(φ₁.trans ψ).trans φ₂.symm⟩
  · rintro ⟨ψ⟩; exact ⟨(φ₁.symm.trans ψ).trans φ₂⟩

/-- **Remark 1 (`main.tex:550-560`, Universal LogSpace Reduction)**:
General `GraphIsomorphism` is logarithmic-space reducible to `TwoCliqueSumIsomorphism` via
`G ↦ (G ⊕ K̄_4)*` (padding by `4` isolated vertices handles the `|V| < 4` counterexample
`twoCliqueSum_counterexample_K2_empty3` uniformly). -/
theorem remark1_GI_logSpaceReducible :
    LogSpaceReducible encGraphIsomorphism encGraphIsomorphism
      GraphIsomorphism TwoCliqueSumIsomorphism := by
  refine ⟨fun x => ⟨paddedTwoCliqueSum x.first, paddedTwoCliqueSum x.second⟩,
    graphIso_mk_logSpace
      (paddedTwoCliqueSum_computableInLogSpace.comp' graphIso_first_logSpace)
      (paddedTwoCliqueSum_computableInLogSpace.comp' graphIso_second_logSpace),
    fun x => ?_⟩
  simp only [GraphIsomorphism, Set.mem_ofPred_eq, paddedTwoCliqueSum_eq]
  obtain ⟨p₁⟩ := padFourGraph_iso x.first
  obtain ⟨p₂⟩ := padFourGraph_iso x.second
  have h4₁ : 4 ≤ Nat.card {v // v ∈ (padFourGraph x.first).vertices} := by
    rw [Nat.card_congr p₁.toEquiv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  have h4₂ : 4 ≤ Nat.card {v // v ∈ (padFourGraph x.second).vertices} := by
    rw [Nat.card_congr p₂.toEquiv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [← remark1_unpadded_of_four_le h4₁ h4₂]
  have hpad : Nonempty ((padFourGraph x.first).induced ≃g (padFourGraph x.second).induced) ↔
      Nonempty (padFourSimple x.first.induced ≃g padFourSimple x.second.induced) :=
    ⟨fun ⟨ψ⟩ => ⟨(p₁.symm.trans ψ).trans p₂⟩, fun ⟨ψ⟩ => ⟨(p₁.trans ψ).trans p₂.symm⟩⟩
  rw [hpad, padFourSimple_iso_iff]

end Papers.arxiv_2408_10338
