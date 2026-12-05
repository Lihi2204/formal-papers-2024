module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill V. Kaymakov, Dmitry S. Malyshev,
   "Efficient Online Sensitivity Analysis For The Injective Bottleneck Path Problem",
   arXiv:2408.09443, https://arxiv.org/abs/2408.09443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09443.OnlineBPPTolerances
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample and Non-Degenerate Branch Witnesses for Online BPP Sensitivity

This module provides concrete finite-graph witnesses accompanying `OnlineBPPTolerances`:

## Main results

* `arbitrary_maxMin_path_counterexample`: 4-vertex injective-capacity graph showing that the prose
  statement at `main.tex:313-314` (`u_{P*}(e) = +∞` for all `e ∈ E_T` and `l_{P*}(e) = +∞` for all
  `e ∈ E_G \ E_T` for an *arbitrary* max-min path `P*`) fails for non-MST max-min paths, confirming
  that choosing the MST path `P* = T(s, t)` (as in Algorithm 3) is necessary.
* `alg3_nondegenerate_witness`: unconditional 6-vertex injective-capacity connected graph
  simultaneously inhabiting all six control-flow branches of Algorithm 3 (`main.tex:331-392`).

## References

* Kirill V. Kaymakov, Dmitry S. Malyshev, *Efficient Online Sensitivity Analysis For The Injective
  Bottleneck Path Problem*, `arXiv:2408.09443`.
-/

public section

namespace Papers.arxiv_2408_09443

open SimpleGraph

section ArbitraryPathCounterexample

/-- Concrete 4-vertex graph refuting the prose claim at `main.tex:313-314` for an *arbitrary*
max-min `s`-`t` path `P*`: with `s = 0`, `t = 3`, edges `{01, 13, 23, 12}` and injective
capacities `c(0,1)=1, c(1,3)=2, c(2,3)=4, c(1,2)=5`, the unique MST is `T = {01, 12, 23}`.
The non-MST path `P* = {01, 13}` is max-min optimal (bottleneck `1`), yet:
* `s(0, 1) ∈ E_T` has `u_{P*}(s(0, 1)) = 1 ≠ +∞`, and
* `s(1, 3) ∈ E_G \ E_T` has `l_{P*}(s(1, 3)) = 1 ≠ +∞`. -/
theorem arbitrary_maxMin_path_counterexample :
    let G : SimpleGraph (Fin 4) :=
      SimpleGraph.fromEdgeSet {s(0, 1), s(1, 3), s(2, 3), s(1, 2)}
    let T : SimpleGraph (Fin 4) :=
      SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}
    let c : Sym2 (Fin 4) → ℝ := fun e ↦
      if e = s(0, 1) then 1
      else if e = s(1, 3) then 2
      else if e = s(2, 3) then 4
      else 5
    let Pstar : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 3)}
    G.Connected ∧ Set.InjOn c G.edgeSet ∧ IsMaxST G c T ∧
      IsMaxOpt minObj (stPathEdges G 0 3) c Pstar ∧
      s((0 : Fin 4), (1 : Fin 4)) ∈ T.edgeSet ∧
      bppUpperTolerance G c 0 3 Pstar s(0, 1) = (1 : EReal) ∧
      bppUpperTolerance G c 0 3 Pstar s(0, 1) ≠ ⊤ ∧
      s((1 : Fin 4), (3 : Fin 4)) ∈ G.edgeSet ∧
      s((1 : Fin 4), (3 : Fin 4)) ∉ T.edgeSet ∧
      bppLowerTolerance G c 0 3 Pstar s(1, 3) = (1 : EReal) ∧
      bppLowerTolerance G c 0 3 Pstar s(1, 3) ≠ ⊤ := by
  classical
  intro G T c Pstar
  have hT01 : T.Adj 0 1 := by simp [T]
  have hT12 : T.Adj 1 2 := by simp [T]
  have hT23 : T.Adj 2 3 := by simp [T]
  have hTG : T ≤ G := by
    intro u v huv
    simp only [T, G, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at huv ⊢
    rcases huv with ⟨h1 | h2 | h3, hne⟩
    · exact ⟨Or.inl h1, hne⟩
    · exact ⟨Or.inr (Or.inr (Or.inr h2)), hne⟩
    · exact ⟨Or.inr (Or.inr (Or.inl h3)), hne⟩
  have hTconn : T.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 4, T.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl _
      · exact hT01.reachable
      · exact hT01.reachable.trans hT12.reachable
      · exact (hT01.reachable.trans hT12.reachable).trans hT23.reachable
    exact (h0 u).symm.trans (h0 v)
  have hGconn : G.Connected := hTconn.mono hTG
  have hinj : Set.InjOn c G.edgeSet := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      at he₁ he₂
    rcases he₁.1 with rfl | rfl | rfl | rfl <;>
      rcases he₂.1 with rfl | rfl | rfl | rfl <;>
      simp [c] at heq ⊢
  have hinj_neg : Set.InjOn (fun e ↦ -c e) G.edgeSet := fun e₁ he₁ e₂ he₂ heq ↦
    hinj he₁ he₂ (neg_inj.mp heq)
  have hTmax : IsMaxST G c T := by
    rw [isMaxST_iff_isMST_neg]
    refine SimpleGraph.isMST_of_forall_isMOE_of_connected_of_injOn hGconn hinj_neg hTconn
      fun e he ↦ ?_
    simp only [T, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      at he
    rcases he.1 with rfl | rfl | rfl
    · refine ⟨{0}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT01), 0, by simp, 1, by simp, rfl⟩,
        fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [Finset.mem_singleton] at hu hv
      subst hu
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases v <;> simp [c] at he'G hv ⊢
    · refine ⟨{0, 1}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT12), 1, by simp, 2, by simp, rfl⟩,
        fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases u <;> fin_cases v <;> simp [c] at hu hv he'G ⊢; norm_num
    · refine ⟨{0, 1, 2}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT23), 2, by simp, 3, by simp, rfl⟩,
        fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases u <;> fin_cases v <;> simp [c] at hu hv he'G ⊢; norm_num
  have hG01 : G.Adj 0 1 := hTG hT01
  have hG13 : G.Adj 1 3 := by simp [G]
  have hG12 : G.Adj 1 2 := hTG hT12
  have hG23 : G.Adj 2 3 := hTG hT23
  let p1 : G.Walk (0 : Fin 4) 3 := Walk.cons hG01 (Walk.cons hG13 Walk.nil)
  have hp1 : p1.IsPath := by
    rw [Walk.isPath_def]; simp only [p1, Walk.support_cons, Walk.support_nil]; decide
  have hp1_edges : p1.edges.toFinset = Pstar := by
    ext e; simp [p1, Pstar]
  let p2 : G.Walk (0 : Fin 4) 3 := Walk.cons hG01 (Walk.cons hG12 (Walk.cons hG23 Walk.nil))
  have hp2 : p2.IsPath := by
    rw [Walk.isPath_def]; simp only [p2, Walk.support_cons, Walk.support_nil]; decide
  let Q2 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
  have hp2_edges : p2.edges.toFinset = Q2 := by
    ext e; simp [p2, Q2]
  have hPstar_mem : Pstar ∈ stPathEdges G 0 3 := mem_stPathEdges.mpr ⟨⟨p1, hp1⟩, hp1_edges⟩
  have hQ2_mem : Q2 ∈ stPathEdges G 0 3 := mem_stPathEdges.mpr ⟨⟨p2, hp2⟩, hp2_edges⟩
  have h01_on_all : ∀ Q ∈ stPathEdges G 0 3, s((0 : Fin 4), (1 : Fin 4)) ∈ Q := by
    intro Q hQ
    obtain ⟨⟨q, _⟩, rfl⟩ := mem_stPathEdges.mp hQ
    cases q with
    | @cons _ w _ hadj rest =>
      have hw : w = 1 := by
        simp only [G, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
        fin_cases w <;> simp at hadj ⊢
      subst hw
      exact List.mem_toFinset.mpr (by simp)
  have hPstar_opt : IsMaxOpt minObj (stPathEdges G 0 3) c Pstar := by
    rw [isMaxOpt_iff]
    refine ⟨hPstar_mem, fun Q hQ ↦ ?_⟩
    have hle1 : minObj c Q ≤ (1 : EReal) := by
      calc minObj c Q ≤ (c s(0, 1) : EReal) := minObj_le_of_mem (h01_on_all Q hQ)
        _ = (1 : EReal) := by simp [c]
    have hge1 : (1 : EReal) ≤ minObj c Pstar := by
      rw [le_minObj_iff]
      intro e he
      simp only [Pstar, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [c]
      · simp only [c, Sym2.eq_iff, Fin.reduceEq, and_self, ↓reduceIte]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
    exact hle1.trans hge1
  have hu_eq : bppUpperTolerance G c 0 3 Pstar s(0, 1) = (1 : EReal) := by
    rw [bppUpperTolerance_eq]
    refine upperToleranceMax_eq_coe_of_iff (by norm_num) fun α hα ↦ ?_
    have hP_val : minObj (perturbCost c s(0, 1) α) Pstar = ((min (1 + α) 2 : ℝ) : EReal) := by
      apply le_antisymm
      · rw [coe_min_ereal]
        apply le_min
        · calc minObj (perturbCost c s(0, 1) α) Pstar
              ≤ (perturbCost c s(0, 1) α s(0, 1) : EReal) :=
                minObj_le_of_mem (by simp [Pstar])
            _ = ((1 + α : ℝ) : EReal) := by rw [perturbCost_same]; simp [c]
        · calc minObj (perturbCost c s(0, 1) α) Pstar
              ≤ (perturbCost c s(0, 1) α s(1, 3) : EReal) :=
                minObj_le_of_mem (by simp [Pstar])
            _ = (2 : EReal) := by
                rw [perturbCost_ne c (by decide) α]; simp [c]; rfl
      · rw [le_minObj_iff]
        intro e he
        simp only [Pstar, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rw [perturbCost_same, EReal.coe_le_coe_iff]; simp [c]
        · rw [perturbCost_ne c (by decide) α, EReal.coe_le_coe_iff]; simp [c]
    have hQ2_val : minObj (perturbCost c s(0, 1) α) Q2 = ((min (1 + α) 4 : ℝ) : EReal) := by
      apply le_antisymm
      · rw [coe_min_ereal]
        apply le_min
        · calc minObj (perturbCost c s(0, 1) α) Q2
              ≤ (perturbCost c s(0, 1) α s(0, 1) : EReal) :=
                minObj_le_of_mem (by simp [Q2])
            _ = ((1 + α : ℝ) : EReal) := by rw [perturbCost_same]; simp [c]
        · calc minObj (perturbCost c s(0, 1) α) Q2
              ≤ (perturbCost c s(0, 1) α s(2, 3) : EReal) :=
                minObj_le_of_mem (by simp [Q2])
            _ = (4 : EReal) := by rw [perturbCost_ne c (by decide) α]; simp [c]; rfl
      · rw [le_minObj_iff]
        intro e he
        simp only [Q2, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rw [perturbCost_same, EReal.coe_le_coe_iff]; simp [c]
        · rw [perturbCost_ne c (by decide) α, EReal.coe_le_coe_iff]
          have hc12 : c s((1 : Fin 4), (2 : Fin 4)) = 5 := by simp [c]
          rw [hc12]
          exact (min_le_right _ _).trans (by norm_num)
        · rw [perturbCost_ne c (by decide) α, EReal.coe_le_coe_iff]; simp [c]
    constructor
    · intro hopt
      have hle := (isMaxOpt_iff.mp hopt).2 Q2 hQ2_mem
      rw [hQ2_val, hP_val, EReal.coe_le_coe_iff] at hle
      by_contra hgt
      have h1 : min (1 + α) 2 = 2 := min_eq_right (by linarith)
      have h2 : 2 < min (1 + α) 4 := lt_min (by linarith) (by norm_num)
      linarith
    · intro hle
      rw [isMaxOpt_iff]
      refine ⟨hPstar_mem, fun Q hQ ↦ ?_⟩
      rw [hP_val]
      have hm : min (1 + α) 2 = 1 + α := min_eq_left (by linarith)
      rw [hm]
      calc minObj (perturbCost c s(0, 1) α) Q
          ≤ (perturbCost c s(0, 1) α s(0, 1) : EReal) := minObj_le_of_mem (h01_on_all Q hQ)
        _ = ((1 + α : ℝ) : EReal) := by rw [perturbCost_same]; simp [c]
  have hl_eq : bppLowerTolerance G c 0 3 Pstar s(1, 3) = (1 : EReal) := by
    rw [bppLowerTolerance_eq]
    refine lowerToleranceMax_eq_coe_of_iff (by norm_num) fun α hα ↦ ?_
    have hP_val : minObj (perturbCost c s(1, 3) (-α)) Pstar =
        ((min 1 (2 - α) : ℝ) : EReal) := by
      apply le_antisymm
      · rw [coe_min_ereal]
        apply le_min
        · calc minObj (perturbCost c s(1, 3) (-α)) Pstar
              ≤ (perturbCost c s(1, 3) (-α) s(0, 1) : EReal) :=
                minObj_le_of_mem (by simp [Pstar])
            _ = (1 : EReal) := by rw [perturbCost_ne c (by decide) (-α)]; simp [c]
        · calc minObj (perturbCost c s(1, 3) (-α)) Pstar
              ≤ (perturbCost c s(1, 3) (-α) s(1, 3) : EReal) :=
                minObj_le_of_mem (by simp [Pstar])
            _ = ((2 - α : ℝ) : EReal) := by
                rw [perturbCost_same, show c s((1 : Fin 4), (3 : Fin 4)) = 2 by simp [c],
                  sub_eq_add_neg]
      · rw [le_minObj_iff]
        intro e he
        simp only [Pstar, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rw [perturbCost_ne c (by decide) (-α), EReal.coe_le_coe_iff]; simp [c]
        · rw [perturbCost_same, EReal.coe_le_coe_iff]; simp [c]
          linarith [min_le_right (1 : ℝ) (2 - α)]
    have hQ2_val : minObj (perturbCost c s(1, 3) (-α)) Q2 = (1 : EReal) := by
      have hnot : s((1 : Fin 4), (3 : Fin 4)) ∉ Q2 := by simp [Q2]
      rw [minObj_perturbCost_of_notMem c hnot (-α)]
      apply le_antisymm
      · calc minObj c Q2 ≤ (c s(0, 1) : EReal) := minObj_le_of_mem (by simp [Q2])
          _ = (1 : EReal) := by simp [c]
      · rw [le_minObj_iff]
        intro e he
        simp only [Q2, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · simp [c]
        · have hc12 : c s((1 : Fin 4), (2 : Fin 4)) = 5 := by simp [c]
          rw [hc12]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)
        · have hc23 : c s((2 : Fin 4), (3 : Fin 4)) = 4 := by simp [c]
          rw [hc23]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)
    constructor
    · intro hopt
      have hle := (isMaxOpt_iff.mp hopt).2 Q2 hQ2_mem
      rw [hQ2_val, hP_val] at hle
      have hle' : (1 : ℝ) ≤ min 1 (2 - α) := EReal.coe_le_coe_iff.mp hle
      linarith [min_le_right (1 : ℝ) (2 - α)]
    · intro hle
      rw [isMaxOpt_iff]
      refine ⟨hPstar_mem, fun Q hQ ↦ ?_⟩
      rw [hP_val]
      have hm : min (1 : ℝ) (2 - α) = 1 := min_eq_left (by linarith)
      rw [hm]
      calc minObj (perturbCost c s(1, 3) (-α)) Q
          ≤ (perturbCost c s(1, 3) (-α) s(0, 1) : EReal) := minObj_le_of_mem (h01_on_all Q hQ)
        _ = (1 : EReal) := by rw [perturbCost_ne c (by decide) (-α)]; simp [c]
  refine ⟨hGconn, hinj, hTmax, hPstar_opt, T.mem_edgeSet.mpr hT01, hu_eq,
    by rw [hu_eq]; exact EReal.coe_ne_top 1, G.mem_edgeSet.mpr hG13, by simp [T],
    hl_eq, by rw [hl_eq]; exact EReal.coe_ne_top 1⟩

end ArbitraryPathCounterexample

section NonDegenerateWitness

/-- Unconditional **non-degenerate joint-hypothesis witness** exercising every control-flow branch
of Algorithm 3 simultaneously on a connected 6-vertex graph `G` with injective capacities:
* MST `T` has edges `{01(15), 12(10), 23(30), 14(18), 45(12)}`;
* Non-tree edges are `{02(4), 04(6), 15(8)}`;
* For `(s, t) = (0, 3)`, `T(0, 3) = {01(15), 12(10), 23(30)}` with unique bottleneck edge
  `e* = s(1, 2)` (`c(e*) = 10`);
* Every branch of `alg3Query` is simultaneously inhabited:
  1. bridge on `T(0, 3)`: `s(2, 3)` → `(⊤, ⊤)`,
  2. covered edge on `T(0, 3)` with `L = some s(0, 4)`: `s(0, 1)` → `(9, ⊤)`,
  3. tree edge off `T(0, 3)` (`U = none`): `s(1, 4)` → `(⊤, ⊤)`,
  4. non-tree edge with `U = some s(4, 5) ∉ T(0, 3)`: `s(1, 5)` → `(⊤, ⊤)`,
  5. non-tree edge with `U = some s(0, 1) ∈ T(0, 3)` and `c ≠ c(e*)`: `s(0, 4)` → `(⊤, ⊤)`,
  6. non-tree edge with `U = some s(1, 2) = e*`: `s(0, 2)` → `(⊤, 6)`. -/
theorem alg3_nondegenerate_witness :
    let G : SimpleGraph (Fin 6) :=
      SimpleGraph.fromEdgeSet
        {s(0, 1), s(1, 2), s(2, 3), s(1, 4), s(4, 5), s(0, 2), s(0, 4), s(1, 5)}
    let T : SimpleGraph (Fin 6) :=
      SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(1, 4), s(4, 5)}
    let c : Sym2 (Fin 6) → ℝ := fun e ↦
      if e = s(0, 1) then 15
      else if e = s(1, 2) then 10
      else if e = s(2, 3) then 30
      else if e = s(1, 4) then 18
      else if e = s(4, 5) then 12
      else if e = s(0, 2) then 4
      else if e = s(0, 4) then 6
      else 8
    ∃ hT : IsMaxST G c T,
      G.Connected ∧ Set.InjOn c G.edgeSet ∧
      IsBottleneckEdge hT.isTree c 0 3 s(1, 2) ∧
      let Pstar := (treePath hT.isTree 0 3).edges.toFinset
      (bppLowerTolerance G c 0 3 Pstar s(2, 3), bppUpperTolerance G c 0 3 Pstar s(2, 3)) =
        (⊤, ⊤) ∧
      (bppLowerTolerance G c 0 3 Pstar s(0, 1), bppUpperTolerance G c 0 3 Pstar s(0, 1)) =
        ((9 : EReal), ⊤) ∧
      (bppLowerTolerance G c 0 3 Pstar s(1, 4), bppUpperTolerance G c 0 3 Pstar s(1, 4)) =
        (⊤, ⊤) ∧
      (bppLowerTolerance G c 0 3 Pstar s(1, 5), bppUpperTolerance G c 0 3 Pstar s(1, 5)) =
        (⊤, ⊤) ∧
      (bppLowerTolerance G c 0 3 Pstar s(0, 4), bppUpperTolerance G c 0 3 Pstar s(0, 4)) =
        (⊤, ⊤) ∧
      (bppLowerTolerance G c 0 3 Pstar s(0, 2), bppUpperTolerance G c 0 3 Pstar s(0, 2)) =
        (⊤, (6 : EReal)) := by
  classical
  intro G T c
  have hT01 : T.Adj 0 1 := by simp [T]
  have hT12 : T.Adj 1 2 := by simp [T]
  have hT23 : T.Adj 2 3 := by simp [T]
  have hT14 : T.Adj 1 4 := by simp [T]
  have hT45 : T.Adj 4 5 := by simp [T]
  have hTG : T ≤ G := by
    intro u v huv
    simp only [T, G, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at huv ⊢
    rcases huv with ⟨h1 | h2 | h3 | h4 | h5, hne⟩
    · exact ⟨Or.inl h1, hne⟩
    · exact ⟨Or.inr (Or.inl h2), hne⟩
    · exact ⟨Or.inr (Or.inr (Or.inl h3)), hne⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h4))), hne⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))), hne⟩
  have hTconn : T.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 6, T.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl _
      · exact hT01.reachable
      · exact hT01.reachable.trans hT12.reachable
      · exact (hT01.reachable.trans hT12.reachable).trans hT23.reachable
      · exact hT01.reachable.trans hT14.reachable
      · exact (hT01.reachable.trans hT14.reachable).trans hT45.reachable
    exact (h0 u).symm.trans (h0 v)
  have hGconn : G.Connected := hTconn.mono hTG
  have hinj : Set.InjOn c G.edgeSet := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      at he₁ he₂
    rcases he₁.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases he₂.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [c] at heq ⊢
  have hinj_neg : Set.InjOn (fun e ↦ -c e) G.edgeSet := fun e₁ he₁ e₂ he₂ heq ↦
    hinj he₁ he₂ (neg_inj.mp heq)
  have hTmax : IsMaxST G c T := by
    rw [isMaxST_iff_isMST_neg]
    refine SimpleGraph.isMST_of_forall_isMOE_of_connected_of_injOn hGconn hinj_neg hTconn
      fun e he ↦ ?_
    simp only [T, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      at he
    rcases he.1 with rfl | rfl | rfl | rfl | rfl
    · refine ⟨{0}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT01), 0, by simp, 1, by simp, rfl⟩,
        fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [Finset.mem_singleton] at hu hv; subst hu
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases v <;> simp [c] at he'G hv ⊢ <;> norm_num
    · refine ⟨{0, 1, 4, 5},
        ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT12), 1, by simp, 2, by simp, rfl⟩,
        fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases u <;> fin_cases v <;> simp [c] at hu hv he'G ⊢; norm_num
    · refine ⟨{3}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT23), 3, by simp, 2, by simp,
        Sym2.eq_swap⟩, fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [Finset.mem_singleton] at hu hv; subst hu
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases v <;> simp [c] at he'G hv ⊢
    · refine ⟨{4, 5}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT14), 4, by simp, 1, by simp,
        Sym2.eq_swap⟩, fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases u <;> fin_cases v <;> simp [c] at hu hv he'G ⊢ <;> norm_num
    · refine ⟨{5}, ⟨edgeSet_mono hTG (T.mem_edgeSet.mpr hT45), 5, by simp, 4, by simp,
        Sym2.eq_swap⟩, fun e' he' ↦ ?_⟩
      obtain ⟨he'G, u, hu, v, hv, rfl⟩ := he'
      simp only [Finset.mem_singleton] at hu hv; subst hu
      simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        at he'G
      fin_cases v <;> simp [c] at he'G hv ⊢; norm_num
  have hp03_edges : (treePath hTmax.isTree 0 3).edges = [s(0, 1), s(1, 2), s(2, 3)] := by
    let p : T.Walk (0 : Fin 6) 3 := Walk.cons hT01 (Walk.cons hT12 (Walk.cons hT23 Walk.nil))
    have hp : p.IsPath := by
      rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
    rw [← eq_treePath hTmax.isTree hp]; rfl
  have hp02_edges : (treePath hTmax.isTree 0 2).edges = [s(0, 1), s(1, 2)] := by
    let p : T.Walk (0 : Fin 6) 2 := Walk.cons hT01 (Walk.cons hT12 Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
    rw [← eq_treePath hTmax.isTree hp]; rfl
  have hp04_edges : (treePath hTmax.isTree 0 4).edges = [s(0, 1), s(1, 4)] := by
    let p : T.Walk (0 : Fin 6) 4 := Walk.cons hT01 (Walk.cons hT14 Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
    rw [← eq_treePath hTmax.isTree hp]; rfl
  have hp15_edges : (treePath hTmax.isTree 1 5).edges = [s(1, 4), s(4, 5)] := by
    let p : T.Walk (1 : Fin 6) 5 := Walk.cons hT14 (Walk.cons hT45 Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]; simp only [p, Walk.support_cons, Walk.support_nil]; decide
    rw [← eq_treePath hTmax.isTree hp]; rfl
  have heStar : IsBottleneckEdge hTmax.isTree c 0 3 s(1, 2) := by
    rw [isBottleneckEdge_iff, hp03_edges]
    refine ⟨by simp, fun e' he' ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> simp [c] <;> norm_num
  have hnonTree : ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet →
      e' = s(0, 2) ∨ e' = s(0, 4) ∨ e' = s(1, 5) := by
    intro e' he'G he'T
    simp only [G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      at he'G
    rcases he'G.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (T.mem_edgeSet.mpr hT01) he'T
    · exact absurd (T.mem_edgeSet.mpr hT12) he'T
    · exact absurd (T.mem_edgeSet.mpr hT23) he'T
    · exact absurd (T.mem_edgeSet.mpr hT14) he'T
    · exact absurd (T.mem_edgeSet.mpr hT45) he'T
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hbridge23 : ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet →
      s((2 : Fin 6), (3 : Fin 6)) ∉ treePathEdgeSet hTmax.isTree e' := by
    intro e' he'G he'T
    rcases hnonTree e' he'G he'T with rfl | rfl | rfl <;>
      rw [mem_treePathEdgeSet_mk] <;> simp [hp02_edges, hp04_edges, hp15_edges]
  have hL01 : IsLowerReplacement G c hTmax.isTree s(0, 1) s(0, 4) := by
    rw [isLowerReplacement_iff]
    refine ⟨T.mem_edgeSet.mpr hT01, by simp [G], by simp [T],
      (mem_treePathEdgeSet_mk hTmax.isTree).mpr (by simp [hp04_edges]),
      fun e'' he''G he''T he''in ↦ ?_⟩
    rcases hnonTree e'' he''G he''T with rfl | rfl | rfl
    · simp [c]; norm_num
    · exact le_rfl
    · rw [mem_treePathEdgeSet_mk, hp15_edges] at he''in; simp at he''in
  have hU15 : IsUpperReplacement G c hTmax.isTree s(1, 5) s(4, 5) := by
    rw [isUpperReplacement_iff]
    refine ⟨by simp [G], by simp [T],
      (mem_treePathEdgeSet_mk hTmax.isTree).mpr (by simp [hp15_edges]), fun e'' he'' ↦ ?_⟩
    rw [mem_treePathEdgeSet_mk, hp15_edges] at he''
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
    rcases he'' with rfl | rfl <;> simp [c]; norm_num
  have hU04 : IsUpperReplacement G c hTmax.isTree s(0, 4) s(0, 1) := by
    rw [isUpperReplacement_iff]
    refine ⟨by simp [G], by simp [T],
      (mem_treePathEdgeSet_mk hTmax.isTree).mpr (by simp [hp04_edges]), fun e'' he'' ↦ ?_⟩
    rw [mem_treePathEdgeSet_mk, hp04_edges] at he''
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
    rcases he'' with rfl | rfl <;> simp [c]; norm_num
  have hU02 : IsUpperReplacement G c hTmax.isTree s(0, 2) s(1, 2) := by
    rw [isUpperReplacement_iff]
    refine ⟨by simp [G], by simp [T],
      (mem_treePathEdgeSet_mk hTmax.isTree).mpr (by simp [hp02_edges]), fun e'' he'' ↦ ?_⟩
    rw [mem_treePathEdgeSet_mk, hp02_edges] at he''
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he''
    rcases he'' with rfl | rfl <;> simp [c]; norm_num
  refine ⟨hTmax, hGconn, hinj, heStar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext
    · exact bppLowerTolerance_of_mem_treePath_bridge hTmax (by decide)
        (by simp [hp03_edges]) hbridge23
    · exact bppUpperTolerance_of_mem_treePath hTmax (by decide) (by simp [hp03_edges])
  · ext
    · rw [bppLowerTolerance_of_mem_treePath_replacement hTmax (by decide)
        (by simp [hp03_edges]) hL01 heStar]
      have h1 : c s((0 : Fin 6), (1 : Fin 6)) = 15 := by simp [c]
      have h2 : c s((0 : Fin 6), (4 : Fin 6)) = 6 := by simp [c]
      have h3 : c s((1 : Fin 6), (2 : Fin 6)) = 10 := by simp [c]
      rw [h1, h2, h3, ← coe_min_ereal, ← EReal.coe_sub]
      norm_num
      rfl
    · exact bppUpperTolerance_of_mem_treePath hTmax (by decide) (by simp [hp03_edges])
  · ext
    · exact bppLowerTolerance_of_notMem_treePath hTmax (by decide) (by simp [hp03_edges])
    · exact bppUpperTolerance_of_mem_mst hTmax (by decide) (T.mem_edgeSet.mpr hT14)
  · ext
    · exact bppLowerTolerance_of_notMem_treePath hTmax (by decide) (by simp [hp03_edges])
    · exact bppUpperTolerance_of_notMem_treePath_rep_notMem hTmax (by decide) hU15
        (by simp [hp03_edges])
  · ext
    · exact bppLowerTolerance_of_notMem_treePath hTmax (by decide) (by simp [hp03_edges])
    · exact bppUpperTolerance_of_notMem_treePath_rep_ne hTmax (by decide) hU04
        (by simp [hp03_edges]) heStar (by simp [c])
  · ext
    · exact bppLowerTolerance_of_notMem_treePath hTmax (by decide) (by simp [hp03_edges])
    · rw [bppUpperTolerance_of_notMem_treePath_rep_eq hTmax hinj (by decide) hU02
        (by simp [hp03_edges]) heStar rfl]
      have h1 : c s((1 : Fin 6), (2 : Fin 6)) = 10 := by simp [c]
      have h2 : c s((0 : Fin 6), (2 : Fin 6)) = 4 := by simp [c]
      rw [h1, h2, ← EReal.coe_sub]
      norm_num
      rfl

end NonDegenerateWitness

end Papers.arxiv_2408_09443
