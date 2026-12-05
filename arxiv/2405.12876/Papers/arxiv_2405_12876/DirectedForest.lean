module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12876.EdmondsArborescence
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Bidirected Cut Polyhedron Integrality and Lemma 2 (`lem:mcdsf`)

Lifts Edmonds's primal-dual theorem (`EdmondsArborescence`) to $T$-rooted directed spanning
forests, proves full extreme-point integrality of the bidirected cut polyhedron $\mathcal{P}_T$
(Lemma 2 / `lem:mcdsf`, `main.tex:231-234`), and provides a counterexample showing that the
cost-bound consequence requires nonnegative arc costs.

## Main results

- `exists_directedRootedSpanningForest_cost_le`: for any `x ∈ bidirectedCutPolyhedron D T` and
  nonnegative arc costs `c`, there exists a `T`-rooted directed spanning forest `F` of `D` with
  `digraphArcCost c F ≤ arcVecCost D c x` (Lemma 2, cost-bound consequence).
- `bidirectedCutPolyhedron_extremePoint_eq_indicator`: every extreme point of
  `bidirectedCutPolyhedron D T` is the `{0, 1}`-indicator vector of a `T`-rooted directed spanning
  forest (Lemma 2, polyhedral integrality).
- `lem_mcdsf_false_for_negative_costs`: explicit 2-vertex counterexample showing that the cost
  upper bound in Lemma 2 fails if negative arc costs are permitted.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators

section LemmaTwo

variable {V : Type*} [Fintype V]

/-- **Lemma 2 (`lem:mcdsf`, cost-bound consequence, `main.tex:231-234`)**: For any terminal set `T`,
any `x ∈ bidirectedCutPolyhedron D T`, and any nonnegative arc costs `c`, there exists a
`T`-rooted directed spanning forest `F` of `D` with `digraphArcCost c F ≤ arcVecCost D c x`. -/
theorem exists_directedRootedSpanningForest_cost_le {D : Digraph V} {T : Finset V}
    {x : V × V → ℝ} (hx : x ∈ bidirectedCutPolyhedron D T)
    {c : V → V → ℝ} (hc : ∀ u v, 0 ≤ c u v) :
    ∃ F : Digraph V, IsDirectedRootedSpanningForest D T F ∧
      digraphArcCost c F ≤ arcVecCost D c x := by
  classical
  rw [mem_bidirectedCutPolyhedron] at hx
  -- Contract `T` to a single super-root `none` on `W := Option {v : V // v ∉ T}`.
  let W := Option {v : V // v ∉ T}
  let q : V → W := fun v ↦ if hv : v ∈ T then none else some ⟨v, hv⟩
  let Dw : Digraph W :=
    { Adj := fun a b ↦
        match a, b with
        | none, none => False
        | some _, none => False
        | none, some v => ∃ t ∈ T, D.Adj t v.1
        | some u, some v => D.Adj u.1 v.1 }
  have hex_best_t : ∀ v : {v : V // v ∉ T}, (∃ t ∈ T, D.Adj t v.1) →
      ∃ t ∈ T, D.Adj t v.1 ∧ ∀ t' ∈ T, D.Adj t' v.1 → c t v.1 ≤ c t' v.1 := by
    intro v ⟨t₀, ht₀, hD₀⟩
    let S := T.filter fun t ↦ D.Adj t v.1
    have hne : S.Nonempty := ⟨t₀, Finset.mem_filter.2 ⟨ht₀, hD₀⟩⟩
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image S (fun t ↦ c t v.1) hne
    have ht' := Finset.mem_filter.1 ht
    exact ⟨t, ht'.1, ht'.2, fun t' ht'T hDt' ↦
      hmin t' (Finset.mem_filter.2 ⟨ht'T, hDt'⟩)⟩
  let cw : W → W → ℝ := fun a b ↦
    match a, b with
    | none, none => 0
    | some _, none => 0
    | none, some v => if h : ∃ t ∈ T, D.Adj t v.1 then c (hex_best_t v h).choose v.1 else 0
    | some u, some v => c u.1 v.1
  have hcw_nonneg : ∀ a b, 0 ≤ cw a b := by
    intro a b
    cases a <;> cases b <;> dsimp [cw]
    · exact le_rfl
    · split_ifs <;> [exact hc _ _; exact le_rfl]
    · exact le_rfl
    · exact hc _ _
  let xw : W × W → ℝ := fun p ↦
    match p.1, p.2 with
    | none, none => 0
    | some _, none => 0
    | none, some v => ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1)
    | some u, some v => x (u.1, v.1)
  have hxw_mem : xw ∈ bidirectedCutPolyhedron Dw {none} := by
    rw [mem_bidirectedCutPolyhedron]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩
      cases a <;> cases b <;> dsimp [xw]
      · exact le_rfl
      · exact Finset.sum_nonneg fun t _ ↦ hx.1 (t, _)
      · exact le_rfl
      · exact hx.1 _
    · rintro ⟨a, b⟩ hnot
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some v =>
          dsimp [xw]
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have ht' := Finset.mem_filter.1 ht
          exact (hnot ⟨t, ht'.1, ht'.2⟩).elim
      | some u =>
        cases b with
        | none => rfl
        | some v => exact hx.2.1 _ hnot
    · intro Uw hUw_ne hdisj
      have hnone : none ∉ Uw := Finset.disjoint_singleton_right.1 hdisj
      let U : Finset V := Finset.univ.filter fun v ↦ q v ∈ Uw
      have hU_disj : Disjoint U T := by
        rw [Finset.disjoint_left]
        intro v hvU hvT
        have hqv : q v ∈ Uw := (Finset.mem_filter.1 hvU).2
        simp only [q, hvT, ↓reduceDIte] at hqv
        exact hnone hqv
      have hU_ne : U.Nonempty := by
        obtain ⟨a, ha⟩ := hUw_ne
        cases a with
        | none => exact (hnone ha).elim
        | some v =>
          refine ⟨v.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          simpa [q, v.2] using ha
      have hcut_U := hx.2.2 U hU_ne hU_disj
      have hcut_eq : inCutSum D x U = inCutSum Dw xw Uw := by
        rw [inCutSum_eq_sum, inCutSum_eq_sum]
        have hsplit :
            (∑ p ∈ (Finset.univ : Finset (V × V)).filter
                (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U), x p) =
            (∑ p ∈ (Finset.univ : Finset (V × V)).filter
                (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∈ T ∧ p.2 ∈ U), x p) +
            (∑ p ∈ (Finset.univ : Finset (V × V)).filter
                (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ T ∧ p.1 ∉ U ∧ p.2 ∈ U), x p) := by
          rw [← Finset.sum_union]
          · congr 1
            ext p
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hD, hp1, hp2⟩
              by_cases hT : p.1 ∈ T
              · exact Or.inl ⟨hD, hT, hp2⟩
              · exact Or.inr ⟨hD, hT, hp1, hp2⟩
            · rintro (⟨hD, hT, hp2⟩ | ⟨hD, _, hp1, hp2⟩)
              · exact ⟨hD, fun hp1 ↦ Finset.disjoint_left.1 hU_disj hp1 hT, hp2⟩
              · exact ⟨hD, hp1, hp2⟩
          · rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact (Finset.mem_filter.1 hp2).2.2.1 (Finset.mem_filter.1 hp1).2.2.1
        have hsplit_w :
            (∑ p ∈ (Finset.univ : Finset (W × W)).filter
                (fun p ↦ Dw.Adj p.1 p.2 ∧ p.1 ∉ Uw ∧ p.2 ∈ Uw), xw p) =
            (∑ p ∈ (Finset.univ : Finset (W × W)).filter
                (fun p ↦ Dw.Adj p.1 p.2 ∧ p.1 = none ∧ p.2 ∈ Uw), xw p) +
            (∑ p ∈ (Finset.univ : Finset (W × W)).filter
                (fun p ↦ Dw.Adj p.1 p.2 ∧ p.1 ≠ none ∧ p.1 ∉ Uw ∧ p.2 ∈ Uw), xw p) := by
          rw [← Finset.sum_union]
          · congr 1
            ext p
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hD, hp1, hp2⟩
              by_cases h0 : p.1 = none
              · exact Or.inl ⟨hD, h0, hp2⟩
              · exact Or.inr ⟨hD, h0, hp1, hp2⟩
            · rintro (⟨hD, h0, hp2⟩ | ⟨hD, _, hp1, hp2⟩)
              · exact ⟨hD, h0.symm ▸ hnone, hp2⟩
              · exact ⟨hD, hp1, hp2⟩
          · rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact (Finset.mem_filter.1 hp2).2.2.1 (Finset.mem_filter.1 hp1).2.2.1
        rw [hsplit, hsplit_w]
        congr 1
        · have hLHS :
              (∑ p ∈ (Finset.univ : Finset (V × V)).filter
                  (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∈ T ∧ p.2 ∈ U), x p) =
              ∑ v : {v : V // v ∉ T},
                if some v ∈ Uw then ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1) else 0 := by
            calc
              _ = ∑ v : V, ∑ t : V,
                    if D.Adj t v ∧ t ∈ T ∧ v ∈ U then x (t, v) else 0 := by
                  rw [Finset.sum_filter, Fintype.sum_prod_type_right]
              _ = ∑ v : V,
                    if hv : v ∉ T then
                      if some ⟨v, hv⟩ ∈ Uw then
                        ∑ t ∈ T.filter (fun t ↦ D.Adj t v), x (t, v)
                      else 0
                    else 0 := by
                  refine Finset.sum_congr rfl fun v _ ↦ ?_
                  by_cases hvT : v ∈ T
                  · have hvU : v ∉ U := fun h ↦ Finset.disjoint_left.1 hU_disj h hvT
                    simp [hvT, hvU]
                  · have hiff : v ∈ U ↔ some ⟨v, hvT⟩ ∈ Uw := by
                      simp [U, q, hvT]
                    simp only [hvT, not_false_eq_true, ↓reduceDIte]
                    by_cases hmem : some ⟨v, hvT⟩ ∈ Uw
                    · have hvU : v ∈ U := hiff.2 hmem
                      simp only [hmem, ↓reduceIte, Finset.sum_filter]
                      rw [← Finset.sum_subset (Finset.subset_univ T)]
                      · refine Finset.sum_congr rfl fun t ht ↦ by simp [ht, hvU]
                      · intro t _ htT; simp [htT]
                    · have hvU : v ∉ U := fun h ↦ hmem (hiff.1 h)
                      simp [hmem, hvU]
              _ = ∑ v : {v : V // v ∉ T},
                    if some v ∈ Uw then ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t,
                      v.1) else 0 := by
                  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : V ↦ v ∉ T)]
                  have hz : (∑ v : {v : V // ¬ v ∉ T},
                      if hv : v.1 ∉ T then
                        if some ⟨v.1, hv⟩ ∈ Uw then
                          ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1)
                        else 0
                      else 0) = 0 :=
                    Finset.sum_eq_zero fun v _ ↦ by simp [v.2]
                  rw [hz, add_zero]
                  refine Finset.sum_congr rfl fun v _ ↦ by simp [v.2]
          have hRHS :
              (∑ p ∈ (Finset.univ : Finset (W × W)).filter
                  (fun p ↦ Dw.Adj p.1 p.2 ∧ p.1 = none ∧ p.2 ∈ Uw), xw p) =
              ∑ v : {v : V // v ∉ T},
                if some v ∈ Uw then ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1) else 0 := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
            rw [Fintype.sum_option]
            have hz : (∑ a : {v : V // v ∉ T}, ∑ b : W,
                if Dw.Adj (some a) b ∧ (some a : W) = none ∧ b ∈ Uw then xw (some a, b)
                else 0) = 0 :=
              Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp
            rw [hz, add_zero, Fintype.sum_option]
            simp only [Dw, false_and, ↓reduceIte, zero_add, true_and]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hmem : some v ∈ Uw
            · by_cases hex : ∃ t ∈ T, D.Adj t v.1
              · simp [hmem, hex, xw]
              · simp only [hmem, hex, false_and, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun t ht ↦ ?_
                have ht' := Finset.mem_filter.1 ht
                exact (hex ⟨t, ht'.1, ht'.2⟩).elim
            · simp [hmem]
          rw [hLHS, hRHS]
        · refine Finset.sum_bij
            (fun p hp ↦
              (some ⟨p.1, (Finset.mem_filter.1 hp).2.2.1⟩,
               some ⟨p.2, fun h ↦ Finset.disjoint_left.1 hU_disj
                 (Finset.mem_filter.1 hp).2.2.2.2 h⟩))
            ?_ ?_ ?_ ?_
          · intro p hp
            have h := (Finset.mem_filter.1 hp).2
            have hp2T : p.2 ∉ T := fun hT ↦ Finset.disjoint_left.1 hU_disj h.2.2.2 hT
            have hp1Uw : some ⟨p.1, h.2.1⟩ ∉ Uw := by
              intro hmem
              apply h.2.2.1
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [q, h.2.1] using hmem⟩
            have hp2Uw : some ⟨p.2, hp2T⟩ ∈ Uw := by
              have hq2 := (Finset.mem_filter.1 h.2.2.2).2
              simpa [q, hp2T] using hq2
            exact Finset.mem_filter.2
              ⟨Finset.mem_univ _, h.1, Option.some_ne_none _, hp1Uw, hp2Uw⟩
          · intro p₁ _ p₂ _ heq
            have h1 := congrArg Subtype.val (Option.some.inj (congrArg Prod.fst heq))
            have h2 := congrArg Subtype.val (Option.some.inj (congrArg Prod.snd heq))
            exact Prod.ext h1 h2
          · intro p hp
            have h := (Finset.mem_filter.1 hp).2
            rcases p with ⟨a, b⟩
            cases a with
            | none => exact (h.2.1 rfl).elim
            | some u =>
              cases b with
              | none => exact (hnone h.2.2.2).elim
              | some v =>
                refine ⟨(u.1, v.1), ?_, rfl⟩
                have huU : u.1 ∉ U := by
                  intro huU'
                  have hqu := (Finset.mem_filter.1 huU').2
                  simp only [q, u.2, ↓reduceDIte] at hqu
                  exact h.2.2.1 hqu
                have hvU : v.1 ∈ U :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [q, v.2] using h.2.2.2⟩
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1, u.2, huU, hvU⟩
          · intro p _; rfl
      linarith
  have hreach_w : ∀ w : W, Relation.ReflTransGen Dw.Adj none w := by
    intro w
    by_contra hnot
    let Uw : Finset W := Finset.univ.filter fun z ↦ ¬ Relation.ReflTransGen Dw.Adj none z
    have hUw_ne : Uw.Nonempty := ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩⟩
    have hUw_disj : Disjoint Uw {none} :=
      Finset.disjoint_singleton_right.2 (by simp [Uw, Relation.ReflTransGen.refl])
    have hcut_ge := (mem_bidirectedCutPolyhedron.1 hxw_mem).2.2 Uw hUw_ne hUw_disj
    have hcut_zero : inCutSum Dw xw Uw = 0 := by
      rw [inCutSum_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have h := (Finset.mem_filter.1 hp).2
      have hreach1 : Relation.ReflTransGen Dw.Adj none p.1 := by
        by_contra h1
        exact h.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
      have hnot2 : ¬ Relation.ReflTransGen Dw.Adj none p.2 := (Finset.mem_filter.1 h.2.2).2
      exact (hnot2 (hreach1.tail h.1)).elim
    linarith
  obtain ⟨Tw, yw, hTw_le, hTw_arb, hyw_nn, hyw_supp, hyw_feas, hTw_cost⟩ :=
    edmonds_outArborescence_primal_dual hcw_nonneg hreach_w
  have hTw_le_xw : digraphArcCost cw Tw ≤ arcVecCost Dw cw xw := by
    rw [hTw_cost]
    exact weak_duality_single_root hxw_mem hyw_nn hyw_supp hyw_feas
  have hxw_le_x : arcVecCost Dw cw xw ≤ arcVecCost D c x := by
    rw [arcVecCost_eq_sum, arcVecCost_eq_sum]
    have hLHS :
        (∑ p ∈ (Finset.univ : Finset (W × W)).filter (fun p ↦ Dw.Adj p.1 p.2),
          cw p.1 p.2 * xw p) =
        (∑ v : {v : V // v ∉ T},
          if h : ∃ t ∈ T, D.Adj t v.1 then
            c (hex_best_t v h).choose v.1 * ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1)
          else 0) +
        (∑ u : {v : V // v ∉ T}, ∑ v : {v : V // v ∉ T},
          if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
      congr 1
      · rw [Fintype.sum_option]
        simp only [Dw, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : ∃ t ∈ T, D.Adj t v.1
        · simp [cw, xw, h]
        · simp [h]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Fintype.sum_option]
        simp [Dw, cw, xw]
    have hRHS_ge :
        (∑ v : {v : V // v ∉ T},
          if h : ∃ t ∈ T, D.Adj t v.1 then
            c (hex_best_t v h).choose v.1 * ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1)
          else 0) +
        (∑ u : {v : V // v ∉ T}, ∑ v : {v : V // v ∉ T},
          if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0) ≤
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2), c p.1 p.2 * x p := by
      have h1 :
          (∑ v : {v : V // v ∉ T},
            if h : ∃ t ∈ T, D.Adj t v.1 then
              c (hex_best_t v h).choose v.1 * ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), x (t, v.1)
            else 0) ≤
          ∑ u : {v : V // v ∈ T}, ∑ v : {v : V // v ∉ T},
            if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases h : ∃ t ∈ T, D.Adj t v.1
        · simp only [h, ↓reduceDIte, Finset.mul_sum]
          have hsub :
              (∑ t ∈ T.filter (fun t ↦ D.Adj t v.1),
                c (hex_best_t v h).choose v.1 * x (t, v.1)) ≤
              ∑ t ∈ T.filter (fun t ↦ D.Adj t v.1), c t v.1 * x (t, v.1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht' := Finset.mem_filter.1 ht
            exact mul_le_mul_of_nonneg_right ((hex_best_t v h).choose_spec.2.2 t ht'.1 ht'.2)
              (hx.1 _)
          refine hsub.trans_eq ?_
          rw [Finset.sum_filter]
          exact (Finset.sum_coe_sort T (fun t ↦
            if D.Adj t v.1 then c t v.1 * x (t, v.1) else 0)).symm
        · simp only [h, ↓reduceDIte]
          exact Finset.sum_nonneg fun u _ ↦ by
            split_ifs
            · exact mul_nonneg (hc _ _) (hx.1 _)
            · exact le_rfl
      have h2 :
          (∑ u : {v : V // v ∈ T}, ∑ v : {v : V // v ∉ T},
            if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0) +
          (∑ u : {v : V // v ∉ T}, ∑ v : {v : V // v ∉ T},
            if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0) ≤
          ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2), c p.1 p.2 * x p := by
        have hinner : ∀ u : V,
            (∑ v : {v : V // v ∉ T}, if D.Adj u v.1 then c u v.1 * x (u, v.1) else 0) ≤
            ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0 := by
          intro u
          have heq : (∑ v : {v : V // v ∉ T}, if D.Adj u v.1 then c u v.1 * x (u, v.1) else 0) =
              ∑ v ∈ (Finset.univ : Finset V) \ T, if D.Adj u v then c u v * x (u, v) else 0 := by
            refine (Finset.sum_subtype ((Finset.univ : Finset V) \ T) (by simp)
              (fun v ↦ if D.Adj u v then c u v * x (u, v) else 0)).symm
          rw [heq]
          exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ by
            split_ifs <;> [exact mul_nonneg (hc _ _) (hx.1 _); exact le_rfl]
        have hsum_in :
            (∑ u : {v : V // v ∈ T}, ∑ v : {v : V // v ∉ T},
              if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0) ≤
            ∑ u ∈ T, ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0 := by
          rw [← Finset.sum_coe_sort T (fun u ↦ ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0)]
          exact Finset.sum_le_sum fun u _ ↦ hinner u.1
        have hsum_out :
            (∑ u : {v : V // v ∉ T}, ∑ v : {v : V // v ∉ T},
              if D.Adj u.1 v.1 then c u.1 v.1 * x (u.1, v.1) else 0) ≤
            ∑ u ∈ (Finset.univ : Finset V) \ T,
              ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0 := by
          have heq : (∑ u : {v : V // v ∉ T},
              ∑ v : V, if D.Adj u.1 v then c u.1 v * x (u.1, v) else 0) =
              ∑ u ∈ (Finset.univ : Finset V) \ T,
                ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0 :=
            (Finset.sum_subtype ((Finset.univ : Finset V) \ T) (by simp)
              (fun u ↦ ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0)).symm
          rw [← heq]
          exact Finset.sum_le_sum fun u _ ↦ hinner u.1
        have htot :
            (∑ u ∈ T, ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0) +
            (∑ u ∈ (Finset.univ : Finset V) \ T,
              ∑ v : V, if D.Adj u v then c u v * x (u, v) else 0) =
            ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2),
              c p.1 p.2 * x p := by
          rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T), Finset.sum_filter,
            Fintype.sum_prod_type]
        linarith
      linarith
    linarith
  obtain ⟨pw, hpw_none, hpw_eq⟩ := hTw_arb.exists_outParentDigraph_eq
  have hpw_reach : ∀ w : W, ∃ k : ℕ, pw^[k] w = none :=
    Digraph.isOutArborescence_outParentDigraph_iff.1 (hpw_eq.symm ▸ hTw_arb)
  let pV : V → V := fun v ↦
    if hvT : v ∈ T then v
    else
      match hpw : pw (some ⟨v, hvT⟩) with
      | none =>
        have hDw : Dw.Adj none (some ⟨v, hvT⟩) := by
          have hTw : Tw.Adj none (some ⟨v, hvT⟩) := by
            rw [← hpw_eq]
            exact Digraph.outParentDigraph_adj.2 ⟨Option.some_ne_none _, hpw⟩
          exact hTw_le hTw
        (hex_best_t ⟨v, hvT⟩ hDw).choose
      | some u => u.1
  let F : Digraph V := Digraph.branchingDigraph pV
  have hpV_T : ∀ t ∈ T, pV t = t := fun t ht ↦ by simp [pV, ht]
  have hpV_notT : ∀ (v : {v : V // v ∉ T}),
      D.Adj (pV v.1) v.1 ∧ pV v.1 ≠ v.1 ∧ q (pV v.1) = pw (some v) ∧
      c (pV v.1) v.1 = cw (pw (some v)) (some v) := by
    intro v
    have hTw : Tw.Adj (pw (some v)) (some v) := by
      rw [← hpw_eq]
      exact Digraph.outParentDigraph_adj.2 ⟨Option.some_ne_none _, rfl⟩
    have hDw : Dw.Adj (pw (some v)) (some v) := hTw_le hTw
    have hne_self : pw (some v) ≠ some v := by
      intro hself
      obtain ⟨k, hk⟩ := hpw_reach (some v)
      have hfix : ∀ m : ℕ, pw^[m] (some v) = some v := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hself]
      rw [hfix k] at hk
      exact Option.some_ne_none _ hk
    cases hpw : pw (some v) with
    | none =>
      rw [hpw] at hDw
      have hspec := (hex_best_t v hDw).choose_spec
      have hpv : pV v.1 = (hex_best_t v hDw).choose := by
        dsimp only [pV]
        simp only [v.2, ↓reduceDIte]
        split
        · rfl
        · rename_i u heq
          exact (Option.some_ne_none u (heq.symm.trans hpw)).elim
      rw [hpv]
      refine ⟨hspec.2.1, fun heq ↦ v.2 (heq ▸ hspec.1), ?_, ?_⟩
      · simp [q, hspec.1]
      · dsimp [cw]
        have hDw' : ∃ t ∈ T, D.Adj t v.1 := hDw
        simp only [hDw', ↓reduceDIte]
    | some u =>
      rw [hpw] at hDw hne_self
      have hpv : pV v.1 = u.1 := by
        dsimp only [pV]
        simp only [v.2, ↓reduceDIte]
        split
        · rename_i heq
          exact (Option.some_ne_none u (hpw.symm.trans heq)).elim
        · rename_i u' heq
          have hu' : u' = u := Option.some.inj (heq.symm.trans hpw)
          rw [hu']
      rw [hpv]
      refine ⟨hDw, fun heq ↦ hne_self (congrArg some (Subtype.ext heq)), ?_, rfl⟩
      simp [q, u.2]
  have hpV_reach_T : ∀ v : V, ∃ k : ℕ, pV^[k] v ∈ T := by
    intro v
    obtain ⟨k, hk⟩ := hpw_reach (q v)
    have haux : ∀ k : ℕ, ∀ x : V, pw^[k] (q x) = none → ∃ m : ℕ, pV^[m] x ∈ T := by
      intro k
      induction k with
      | zero =>
        intro x hqx
        by_cases hxT : x ∈ T
        · exact ⟨0, hxT⟩
        · simp [q, hxT] at hqx
      | succ k ih =>
        intro x hqx
        by_cases hxT : x ∈ T
        · exact ⟨0, hxT⟩
        · have hqx' : q x = some ⟨x, hxT⟩ := by simp [q, hxT]
          have hqpx : q (pV x) = pw (q x) := by
            rw [hqx']; exact (hpV_notT ⟨x, hxT⟩).2.2.1
          have hnext : pw^[k] (q (pV x)) = none := by
            rw [hqpx, ← Function.iterate_succ_apply]; exact hqx
          obtain ⟨m, hm⟩ := ih (pV x) hnext
          exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
    exact haux k v hk
  have hF_forest : IsDirectedRootedSpanningForest D T F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v huv
      obtain ⟨hne, rfl⟩ := Digraph.branchingDigraph_adj.1 huv
      by_cases hvT : v ∈ T
      · exact (hne (hpV_T v hvT)).elim
      · exact (hpV_notT ⟨v, hvT⟩).1
    · rw [Digraph.isBranching_branchingDigraph_iff]
      intro v
      obtain ⟨k, hk⟩ := hpV_reach_T v
      exact ⟨k, hpV_T _ hk⟩
    · intro t ht u hut
      obtain ⟨hne, _⟩ := Digraph.branchingDigraph_adj.1 hut
      exact hne (hpV_T t ht)
    · intro v
      obtain ⟨k, hk⟩ := hpV_reach_T v
      refine ⟨pV^[k] v, hk, ?_⟩
      clear hk
      induction k generalizing v with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        by_cases hvT : v ∈ T
        · rw [hpV_T v hvT]; exact ih v
        · have hadj : F.Adj (pV v) v :=
            Digraph.branchingDigraph_adj.2 ⟨(hpV_notT ⟨v, hvT⟩).2.1, rfl⟩
          exact (ih (pV v)).tail hadj
  have hF_cost : digraphArcCost c F = digraphArcCost cw Tw := by
    rw [← hpw_eq, digraphArcCost_outParentDigraph, digraphArcCost_eq_sum]
    refine Finset.sum_bij
      (fun e he ↦ some ⟨e.2, fun hT ↦
        (Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 he).2).1 (hpV_T e.2 hT)⟩)
      ?_ ?_ ?_ ?_
    · intro e _
      exact Finset.mem_erase.2 ⟨Option.some_ne_none _, Finset.mem_univ _⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 he₁).2
      have h2 := Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 he₂).2
      have h2eq : e₁.2 = e₂.2 := congrArg Subtype.val (Option.some.inj heq)
      exact Prod.ext (by rw [← h1.2, ← h2.2, h2eq]) h2eq
    · intro w hw
      have hwn : w ≠ none := (Finset.mem_erase.1 hw).1
      cases w with
      | none => exact (hwn rfl).elim
      | some v =>
        refine ⟨(pV v.1, v.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact Digraph.branchingDigraph_adj.2 ⟨(hpV_notT v).2.1, rfl⟩
    · intro e he
      have h1 := Digraph.branchingDigraph_adj.1 (Finset.mem_filter.1 he).2
      have hvT : e.2 ∉ T := fun hT ↦ h1.1 (hpV_T e.2 hT)
      have hval := (hpV_notT ⟨e.2, hvT⟩).2.2.2
      rwa [h1.2] at hval
  exact ⟨F, hF_forest, hF_cost.le.trans (hTw_le_xw.trans hxw_le_x)⟩

/-- Indicator vector of a digraph `F` on `V × V`. -/
noncomputable def digraphIndicator (F : Digraph V) : V × V → ℝ := by
  classical
  exact fun p ↦ if F.Adj p.1 p.2 then 1 else 0

theorem digraphIndicator_mem_bidirectedCutPolyhedron {D F : Digraph V} {T : Finset V}
    (hF : IsDirectedRootedSpanningForest D T F) :
    digraphIndicator F ∈ bidirectedCutPolyhedron D T := by
  classical
  rw [mem_bidirectedCutPolyhedron]
  refine ⟨fun p ↦ by unfold digraphIndicator; split_ifs <;> norm_num,
    fun p hnot ↦ by
      unfold digraphIndicator
      have hnotF : ¬ F.Adj p.1 p.2 := fun h ↦ hnot (hF.le h)
      simp [hnotF], ?_⟩
  intro U hUne hdisj
  obtain ⟨v, hvU⟩ := hUne
  obtain ⟨t, htT, htv⟩ := hF.reachable v
  have htU : t ∉ U := fun htU' ↦ Finset.disjoint_left.1 hdisj htU' htT
  have hex : ∀ {a : V}, Relation.ReflTransGen F.Adj a v → a ∉ U →
      ∃ x y : V, F.Adj x y ∧ x ∉ U ∧ y ∈ U := by
    intro a hav haU
    induction hav using Relation.ReflTransGen.head_induction_on with
    | refl => exact (haU hvU).elim
    | @head x y hxy _ ih =>
      by_cases hyU : y ∈ U
      · exact ⟨x, y, hxy, haU, hyU⟩
      · exact ih hyU
  obtain ⟨a, b, habF, haU, hbU⟩ := hex htv htU
  rw [inCutSum_eq_sum]
  have hmem : (a, b) ∈ (Finset.univ : Finset (V × V)).filter
      (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hF.le habF, haU, hbU⟩
  have hle := Finset.single_le_sum
    (f := digraphIndicator F)
    (fun p _ ↦ by unfold digraphIndicator; split_ifs <;> norm_num) hmem
  have hval : digraphIndicator F (a, b) = 1 := by unfold digraphIndicator; simp [habF]
  linarith

theorem arcVecCost_digraphIndicator {D F : Digraph V} (hFD : F ≤ D) (c : V → V → ℝ) :
    arcVecCost D c (digraphIndicator F) = digraphArcCost c F := by
  classical
  rw [arcVecCost_eq_sum, digraphArcCost_eq_sum]
  have hsub : (Finset.univ : Finset (V × V)).filter (fun p ↦ F.Adj p.1 p.2) ⊆
      (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2) := fun p hp ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hFD (Finset.mem_filter.1 hp).2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hF : F.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    unfold digraphIndicator
    simp [hF]
  · intro p _ hnot
    have hnotF : ¬ F.Adj p.1 p.2 := fun h ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    unfold digraphIndicator
    simp [hnotF]

/-- **Lemma 2 (`lem:mcdsf`, polyhedral integrality, `main.tex:231-234`)**: Every extreme point of
the bidirected cut polyhedron $\mathcal{P}_T$ is the `{0, 1}`-indicator vector of a `T`-rooted
directed spanning forest of `D` (in particular, every extreme point is integral). -/
theorem bidirectedCutPolyhedron_extremePoint_eq_indicator {D : Digraph V} {T : Finset V}
    {x : V × V → ℝ} (hx : x ∈ (bidirectedCutPolyhedron D T).extremePoints ℝ) :
    ∃ F : Digraph V, IsDirectedRootedSpanningForest D T F ∧ x = digraphIndicator F := by
  classical
  have hxP : x ∈ bidirectedCutPolyhedron D T := hx.1
  have hxP' := mem_bidirectedCutPolyhedron.1 hxP
  let activeArcs : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ x p = 0
  let activeCuts : Finset (Finset V) :=
    Finset.univ.filter fun U ↦ U.Nonempty ∧ Disjoint U T ∧ inCutSum D x U = 1
  let c : V → V → ℝ := fun u v ↦
    (if (u, v) ∈ activeArcs then 1 else 0) +
    ∑ U ∈ activeCuts.filter (fun U ↦ u ∉ U ∧ v ∈ U), (1 : ℝ)
  have hc_nonneg : ∀ u v, 0 ≤ c u v := fun u v ↦
    add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _ ↦ zero_le_one)
  have hcost_formula : ∀ y : V × V → ℝ,
      arcVecCost D c y =
        (∑ p ∈ activeArcs, y p) + ∑ U ∈ activeCuts, inCutSum D y U := by
    intro y
    rw [arcVecCost_eq_sum]
    have hsplit :
        (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2), c p.1 p.2 * y p) =
        (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2),
          (if p ∈ activeArcs then 1 else 0) * y p) +
        (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2),
          (∑ U ∈ activeCuts.filter (fun U ↦ p.1 ∉ U ∧ p.2 ∈ U), (1 : ℝ)) * y p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by dsimp [c]; ring
    rw [hsplit]
    congr 1
    · have hsub : activeArcs ⊆ (Finset.univ : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2) :=
        fun p hp ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2.1⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp ↦ by simp [hp]
      · intro p _ hnot; simp [hnot]
    · calc
        _ = ∑ p : V × V, ∑ U ∈ activeCuts,
              if D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then y p else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hD : D.Adj p.1 p.2
            · simp only [hD, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
              refine Finset.sum_congr rfl fun U _ ↦ by simp
            · simp [hD]
        _ = ∑ U ∈ activeCuts, ∑ p : V × V,
              if D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U then y p else 0 := Finset.sum_comm
        _ = ∑ U ∈ activeCuts, inCutSum D y U := by
            refine Finset.sum_congr rfl fun U _ ↦ ?_
            rw [inCutSum_eq_sum, Finset.sum_filter]
  obtain ⟨F, hF, hFcost⟩ := exists_directedRootedSpanningForest_cost_le hxP hc_nonneg
  let y := digraphIndicator F
  have hyP : y ∈ bidirectedCutPolyhedron D T := digraphIndicator_mem_bidirectedCutPolyhedron hF
  have hyP' := mem_bidirectedCutPolyhedron.1 hyP
  have hy_le : arcVecCost D c y ≤ arcVecCost D c x := by
    rw [arcVecCost_digraphIndicator hF.le]; exact hFcost
  have hx_val : arcVecCost D c x = (activeCuts.card : ℝ) := by
    rw [hcost_formula]
    have h1 : ∑ p ∈ activeArcs, x p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ (Finset.mem_filter.1 hp).2.2
    have h2 : ∑ U ∈ activeCuts, inCutSum D x U = (activeCuts.card : ℝ) := by
      rw [Finset.sum_congr rfl fun U hU ↦ (Finset.mem_filter.1 hU).2.2.2]
      simp
    rw [h1, h2, zero_add]
  have hy_arcs_ge : 0 ≤ ∑ p ∈ activeArcs, y p := Finset.sum_nonneg fun p _ ↦ hyP'.1 p
  have hy_cuts_ge : (activeCuts.card : ℝ) ≤ ∑ U ∈ activeCuts, inCutSum D y U := by
    have h := Finset.sum_le_sum (s := activeCuts) (f := fun _ ↦ (1 : ℝ)) (g := inCutSum D y)
      fun U hU ↦ hyP'.2.2 U (Finset.mem_filter.1 hU).2.1 (Finset.mem_filter.1 hU).2.2.1
    simpa using h
  rw [hcost_formula, hx_val] at hy_le
  have hy_arcs_zero : ∀ p ∈ activeArcs, y p = 0 := by
    have hsum0 : ∑ p ∈ activeArcs, y p = 0 := by linarith
    exact fun p hp ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ hyP'.1 q)).1 hsum0 p hp
  have hy_cuts_one : ∀ U ∈ activeCuts, inCutSum D y U = 1 := by
    have hsum_eq : ∑ U ∈ activeCuts, inCutSum D y U = ∑ _U ∈ activeCuts, (1 : ℝ) := by
      simpa using (le_antisymm (by linarith) hy_cuts_ge)
    have hdiff0 : ∑ U ∈ activeCuts, (inCutSum D y U - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    intro U hU
    have hnn : ∀ W ∈ activeCuts, 0 ≤ inCutSum D y W - 1 := fun W hW ↦
      sub_nonneg.2 (hyP'.2.2 W (Finset.mem_filter.1 hW).2.1 (Finset.mem_filter.1 hW).2.2.1)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff0 U hU
    linarith
  let d : V × V → ℝ := fun p ↦ y p - x p
  have hcut_linear : ∀ (α : ℝ) (U : Finset V),
      inCutSum D (fun p ↦ x p + α * d p) U =
        inCutSum D x U + α * (inCutSum D y U - inCutSum D x U) := by
    intro α U
    rw [inCutSum_eq_sum, inCutSum_eq_sum, inCutSum_eq_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧
      (∀ p, D.Adj p.1 p.2 → x p ≠ 0 → ε * |d p| ≤ x p) ∧
      (∀ U : Finset V, U.Nonempty → Disjoint U T → inCutSum D x U ≠ 1 →
        ε * |inCutSum D y U - inCutSum D x U| ≤ inCutSum D x U - 1) := by
    let S₁ : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2 ∧ x p ≠ 0
    let S₂ : Finset (Finset V) :=
      Finset.univ.filter fun U ↦ U.Nonempty ∧ Disjoint U T ∧ inCutSum D x U ≠ 1
    let M : ℝ := 1 + (∑ p : V × V, |d p|) + ∑ U : Finset V, |inCutSum D y U - inCutSum D x U|
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ ∑ p : V × V, |d p| := Finset.sum_nonneg fun p _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ U : Finset V, |inCutSum D y U - inCutSum D x U| :=
        Finset.sum_nonneg fun U _ ↦ abs_nonneg _
      linarith
    have hex_m : ∃ m : ℝ, 0 < m ∧ (∀ p ∈ S₁, m ≤ x p) ∧ (∀ U ∈ S₂, m ≤ inCutSum D x U - 1) := by
      let vals : Finset ℝ :=
        insert 1 ((S₁.image x) ∪ (S₂.image fun U ↦ inCutSum D x U - 1))
      have hne : vals.Nonempty := Finset.insert_nonempty _ _
      refine ⟨vals.min' hne, ?_, ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro r hr
        simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hr
        rcases hr with rfl | ⟨p, hp, rfl⟩ | ⟨U, hU, rfl⟩
        · norm_num
        · have hp' := (Finset.mem_filter.1 hp).2
          exact lt_of_le_of_ne (hxP'.1 p) hp'.2.symm
        · have hU' := (Finset.mem_filter.1 hU).2
          have hge := hxP'.2.2 U hU'.1 hU'.2.1
          have hgt : 1 < inCutSum D x U := lt_of_le_of_ne hge hU'.2.2.symm
          linarith
      · intro p hp
        exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem x hp)))
      · intro U hU
        exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hU)))
    obtain ⟨m, hm_pos, hm1, hm2⟩ := hex_m
    refine ⟨m / M, div_pos hm_pos hM_pos, ?_, ?_⟩
    · intro p hD hx0
      have hle_M : |d p| ≤ M := by
        have h1 : |d p| ≤ ∑ q : V × V, |d q| :=
          Finset.single_le_sum (f := fun q ↦ |d q|) (fun q _ ↦ abs_nonneg (d q)) (Finset.mem_univ p)
        have h2 : 0 ≤ ∑ U : Finset V, |inCutSum D y U - inCutSum D x U| :=
          Finset.sum_nonneg fun U _ ↦ abs_nonneg _
        linarith
      have hdiv : m / M * |d p| ≤ m := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        exact mul_le_mul_of_nonneg_left hle_M hm_pos.le
      exact hdiv.trans (hm1 p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hD, hx0⟩))
    · intro U hUne hdisj hne1
      have hle_M : |inCutSum D y U - inCutSum D x U| ≤ M := by
        have h1 : 0 ≤ ∑ q : V × V, |d q| := Finset.sum_nonneg fun q _ ↦ abs_nonneg _
        have h2 : |inCutSum D y U - inCutSum D x U| ≤
            ∑ W : Finset V, |inCutSum D y W - inCutSum D x W| :=
          Finset.single_le_sum (f := fun W ↦ |inCutSum D y W - inCutSum D x W|)
            (fun W _ ↦ abs_nonneg _) (Finset.mem_univ U)
        linarith
      have hdiv : m / M * |inCutSum D y U - inCutSum D x U| ≤ m := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        exact mul_le_mul_of_nonneg_left hle_M hm_pos.le
      exact hdiv.trans (hm2 U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hUne, hdisj, hne1⟩))
  obtain ⟨ε, hε_pos, hε1, hε2⟩ := hex_eps
  have hmem_pm : ∀ s : ℝ, |s| = ε → (fun p ↦ x p + s * d p) ∈ bidirectedCutPolyhedron D T := by
    intro s hs
    rw [mem_bidirectedCutPolyhedron]
    refine ⟨?_, ?_, ?_⟩
    · intro p
      by_cases hD : D.Adj p.1 p.2
      · by_cases hx0 : x p = 0
        · have hy0 : y p = 0 := hy_arcs_zero p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hD, hx0⟩)
          simp [d, hx0, hy0]
        · have hle := hε1 p hD hx0
          have habs : |s * d p| ≤ x p := by rw [abs_mul, hs]; exact hle
          linarith [(abs_le.1 habs).1]
      · simp [d, hxP'.2.1 p hD, hyP'.2.1 p hD]
    · intro p hnot
      simp [d, hxP'.2.1 p hnot, hyP'.2.1 p hnot]
    · intro U hUne hdisj
      rw [hcut_linear]
      by_cases h1 : inCutSum D x U = 1
      · have hy1 : inCutSum D y U = 1 :=
          hy_cuts_one U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hUne, hdisj, h1⟩)
        rw [h1, hy1]; linarith
      · have hle := hε2 U hUne hdisj h1
        have habs : |s * (inCutSum D y U - inCutSum D x U)| ≤ inCutSum D x U - 1 := by
          rw [abs_mul, hs]; exact hle
        linarith [(abs_le.1 habs).1]
  have hplus : (fun p ↦ x p + ε * d p) ∈ bidirectedCutPolyhedron D T :=
    hmem_pm ε (abs_of_pos hε_pos)
  have hminus : (fun p ↦ x p + (-ε) * d p) ∈ bidirectedCutPolyhedron D T :=
    hmem_pm (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hopen : x ∈ openSegment ℝ (fun p ↦ x p + ε * d p) (fun p ↦ x p + (-ε) * d p) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext p; simp; ring
  have heq_plus : (fun p ↦ x p + ε * d p) = x := hx.2 hplus hminus hopen
  refine ⟨F, hF, ?_⟩
  ext p
  have hp := congrFun heq_plus p
  have hd0 : d p = 0 := by
    have : ε * d p = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hε_pos.ne'
  dsimp [d] at hd0
  linarith

/-- **Counterexample for Lemma 2 (`lem:mcdsf`, `main.tex:232-233`) under negative arc costs**:
The literal second sentence of Lemma 2 does not restrict arc costs to be nonnegative. When
negative arc costs are allowed, `x ∈ bidirectedCutPolyhedron D T` can have `arcVecCost D c x`
strictly below every `T`-rooted directed spanning forest cost (since `bidirectedCutPolyhedron` is
unbounded above). -/
theorem lem_mcdsf_false_for_negative_costs :
    let D : Digraph (Fin 2) := bidirectedComplete (Fin 2)
    let T : Finset (Fin 2) := {0}
    let c : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 1 then -1 else 0
    let x : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 2 else 0
    x ∈ bidirectedCutPolyhedron D T ∧
      ∀ F : Digraph (Fin 2), IsDirectedRootedSpanningForest D T F →
        arcVecCost D c x < digraphArcCost c F := by
  intro D T c x
  classical
  have hx_mem : x ∈ bidirectedCutPolyhedron D T := by
    rw [mem_bidirectedCutPolyhedron]
    refine ⟨fun p ↦ by dsimp [x]; split_ifs <;> norm_num,
      fun p hnot ↦ by
        dsimp [x]
        split_ifs with hp
        · subst hp; exact (hnot (by simp [D, bidirectedComplete_adj])).elim
        · rfl, ?_⟩
    intro U hUne hdisj
    have h0not : (0 : Fin 2) ∉ U := Finset.disjoint_singleton_right.1 hdisj
    have h1in : (1 : Fin 2) ∈ U := by
      obtain ⟨v, hv⟩ := hUne
      fin_cases v
      · exact (h0not hv).elim
      · exact hv
    rw [inCutSum_eq_sum]
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈
        (Finset.univ : Finset (Fin 2 × Fin 2)).filter
          (fun p ↦ D.Adj p.1 p.2 ∧ p.1 ∉ U ∧ p.2 ∈ U) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [D, bidirectedComplete_adj], h0not, h1in⟩
    have hle := Finset.single_le_sum (f := x)
      (fun p _ ↦ by dsimp [x]; split_ifs <;> norm_num) hmem
    have hx01 : x (0, 1) = 2 := by simp [x]
    linarith
  refine ⟨hx_mem, fun F hF ↦ ?_⟩
  have hcost_x : arcVecCost D c x = -2 := by
    rw [arcVecCost_eq_sum]
    have hsum :
        (∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ D.Adj p.1 p.2),
          c p.1 p.2 * x p) = c 0 1 * x (0, 1) := by
      refine Finset.sum_eq_single (0, 1) ?_ ?_
      · intro p _ hne
        simp [x, hne]
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simp [D, bidirectedComplete_adj]⟩)).elim
    rw [hsum]
    simp [c, x]
  have hcost_F : -1 ≤ digraphArcCost c F := by
    rw [digraphArcCost_eq_sum]
    have hle : (∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ F.Adj p.1 p.2),
        if p = (0, 1) then (-1 : ℝ) else 0) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ F.Adj p.1 p.2), c p.1 p.2 := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rcases p with ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [c]
    have hval : (∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ F.Adj p.1 p.2),
        if p = (0, 1) then (-1 : ℝ) else 0) = if F.Adj 0 1 then -1 else 0 := by
      by_cases h01 : F.Adj 0 1
      · simp only [h01, ↓reduceIte]
        rw [Finset.sum_eq_single (0, 1)]
        · simp
        · intro p _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h01⟩)).elim
      · simp only [h01, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hF' := (Finset.mem_filter.1 hp).2
        split_ifs with hpeq
        · subst hpeq; exact (h01 hF').elim
        · rfl
    rw [hval] at hle
    split_ifs at hle <;> linarith
  linarith

end LemmaTwo

end Papers.arxiv_2405_12876
