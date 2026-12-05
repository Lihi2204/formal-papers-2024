module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10638.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrality Gap of the LP Relaxation

This module formalizes Section 6 of Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the
Capacitated Tree Cover Problem with Edge Loads"* (`arXiv:2404.10638v1`), proving that the
integrality gap of the LP relaxation from Section 3 is at least `3` and remains at least `3`
when replacing the star center by a `K_l` hub (`l ≥ 2`) of total load `1 - ε`.

## Main declarations

* `Papers.arxiv_2404_10638.gapInstance`: the `(k + 1)`-vertex star instance `I_{k, ε}` on
  `Fin (k + 1)`.
* `Papers.arxiv_2404_10638.optVal_gapInstance`: proof that `optVal` equals `k + 1`.
* `Papers.arxiv_2404_10638.gapLPX`, `Papers.arxiv_2404_10638.isLPFeasibleX_gapLPX`,
  `Papers.arxiv_2404_10638.lpObjX_gapLPX`: explicit LP solution on `⊤` with objective
  `k / 3 + 2 * (k - 1) * ε / 3 + 1`.
* `Papers.arxiv_2404_10638.lpOptVal`, `Papers.arxiv_2404_10638.lpOptVal_gapInstance`:
  optimal LP value on `⊤` and exact attainment on `gapInstance`.
* `Papers.arxiv_2404_10638.integrality_gap_at_least_three`,
  `Papers.arxiv_2404_10638.exists_gapInstance_ratio_gt`: asymptotic ratio
  `optVal / lpOptVal → 3` for `ε = 1 / k ^ 2`, and `∀ r < 3, ∃ k ≥ 3, ...`.
* `Papers.arxiv_2404_10638.gapHubInstance`, `Papers.arxiv_2404_10638.IsIntegrallyUsableEdge`,
  `Papers.arxiv_2404_10638.lpOptValUsable`, `Papers.arxiv_2404_10638.gapHubLPX`,
  `Papers.arxiv_2404_10638.remark_hub_integrality_gap_tendsto`,
  `Papers.arxiv_2404_10638.remark_hub_integrality_gap_gt`: `K_l`-hub Remark formalization
  where every active LP edge is integrally usable and `optVal / lpOptValUsable → 3`.

## Source correspondence

* Section 6, Theorem 9 (`TreeCover.tex:716-755`): `gapInstance`,
  `optVal_gapInstance`, `gapLPX`, `isLPFeasibleX_gapLPX`, `lpObjX_gapLPX`,
  `lpOptVal_gapInstance`, `integrality_gap_at_least_three`.
* Section 6, Remark (`TreeCover.tex:756-758`): `gapHubInstance`, `IsIntegrallyUsableEdge`,
  `lpOptValUsable`, `gapHubLPX`, `remark_hub_integrality_gap_tendsto`.

## Formalization Notes

* In `TreeCover.tex:751`, the LP edge value for `i ≥ 2` is `x(e_i) = 2/3 - 2ε/3`, whereas
  `TreeCover.tex:752` drops the factor `2` in `(k - 1)(2/3 - ε/3)` and prints
  `k/3 + (k - 1)ε/3 + 1` instead of the exact value `k/3 + 2(k - 1)ε/3 + 1` formalized here.
* In the Remark (`TreeCover.tex:757`), taking total spanning-tree hub load `1 - ε` (instead of
  `1`) yields exact LP value `k/3 + 2(k - 1)ε/3 + 1` while `k ≤ optVal ≤ l + k`, so ratio `→ 3`.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2404_10638

section LPOptimum

/-- Optimal LP objective value over LP-feasible `x`-solutions on the complete graph `⊤`. -/
@[expose] noncomputable def lpOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) : ℝ :=
  sInf { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧ lpObjX I ⊤ x = v }

theorem lpOptVal_def {V : Type*} [Fintype V] [DecidableEq V] (I : TreeCoverInstance V) :
    lpOptVal I =
      sInf { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧ lpObjX I ⊤ x = v } := rfl

private lemma lpObjX_nonneg_of_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {x : Sym2 V → ℝ} (hx : IsLPFeasibleX I ⊤ x) :
    0 ≤ lpObjX I ⊤ x := by
  rw [lpObjX_def]
  refine add_nonneg (Finset.sum_nonneg fun e _ ↦ mul_nonneg (I.c_nonneg e) (hx.nonneg e)) ?_
  refine mul_nonneg I.gamma_nonneg ?_
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · have hf := hx.forest Finset.univ hne
    rw [inducedEdges_univ] at hf
    have hcard : ((Finset.univ : Finset V).card : ℝ) = (Fintype.card V : ℝ) := by simp
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : IsEmpty V := ⟨fun v ↦ by simpa [hne] using Finset.mem_univ v⟩
    have he0 : (⊤ : SimpleGraph V).edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun e _ ↦ Sym2.inductionOn e fun u _ ↦ hempty.false u
    simp [he0]

private lemma lpObjSet_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) :
    { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧ lpObjX I ⊤ x = v }.Nonempty := by
  classical
  exact ⟨_, indicatorOfForest (⊥ : SimpleGraph V),
    integral_forest_isLPFeasibleX I bot_le (isFeasibleForest_bot I), rfl⟩

private lemma lpObjSet_bddBelow {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) :
    BddBelow { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧ lpObjX I ⊤ x = v } :=
  ⟨0, by rintro v ⟨x, hx, rfl⟩; exact lpObjX_nonneg_of_feasible I hx⟩

theorem lpOptVal_le_lpObjX {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {x : Sym2 V → ℝ} (hx : IsLPFeasibleX I ⊤ x) :
    lpOptVal I ≤ lpObjX I ⊤ x := by
  rw [lpOptVal_def]
  exact csInf_le (lpObjSet_bddBelow I) ⟨x, hx, rfl⟩

theorem le_lpOptVal_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {v : ℝ}
    (hv : ∀ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x → v ≤ lpObjX I ⊤ x) :
    v ≤ lpOptVal I := by
  rw [lpOptVal_def]
  refine le_csInf (lpObjSet_nonempty I) ?_
  rintro w ⟨x, hx, rfl⟩
  exact hv x hx

theorem lpOptVal_nonneg {V : Type*} [Fintype V] [DecidableEq V] (I : TreeCoverInstance V) :
    0 ≤ lpOptVal I :=
  le_lpOptVal_of_forall I fun _ hx ↦ lpObjX_nonneg_of_feasible I hx

end LPOptimum

section SharedHelpers

private lemma forestCost_bot {V : Type*} [Fintype V] (I : TreeCoverInstance V) :
    forestCost I (⊥ : SimpleGraph V) = I.gamma * (Fintype.card V : ℝ) := by
  classical
  have h := integral_forest_lpObjX_eq I (bot_le : (⊥ : SimpleGraph V) ≤ ⊥)
    (isFeasibleForest_bot I)
  rw [← h, lpObjX_def]
  have hbot : ∀ (inst : Fintype (⊥ : SimpleGraph V).edgeSet),
      @SimpleGraph.edgeFinset V (⊥ : SimpleGraph V) inst = ∅ := fun inst ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | _ u v => exact he
  simp [hbot _]

private lemma gamma_mul_card_le_forestCost {V : Type*} [Fintype V]
    (I : TreeCoverInstance V) (F : SimpleGraph V) :
    I.gamma * (Nat.card F.ConnectedComponent : ℝ) ≤ forestCost I F := by
  classical
  rw [forestCost_eq_forestCostWith]
  calc
    I.gamma * (Nat.card F.ConnectedComponent : ℝ)
      ≤ (∑ e ∈ F.edgeFinset, I.c e) + I.gamma * (Nat.card F.ConnectedComponent : ℝ) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun e _ ↦ I.c_nonneg e)
    _ = forestCostWith I F := rfl

private lemma pair_sum_b_le_componentLoad {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (F : SimpleGraph V) [DecidableRel F.Adj] {x y : V}
    (hxy : F.Adj x y) :
    I.b x + I.b y + I.u s(x, y) ≤
      componentLoad I F (componentVerts F (F.connectedComponentMk x)) := by
  let C := F.connectedComponentMk x
  have hxS : x ∈ componentVerts F C := mem_componentVerts_iff.mpr rfl
  have hyS : y ∈ componentVerts F C :=
    mem_componentVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm
  have hsub : ({x, y} : Finset V) ⊆ componentVerts F C := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hbv : I.b x + I.b y ≤ ∑ v ∈ componentVerts F C, I.b v := by
    calc
      I.b x + I.b y = ∑ v ∈ ({x, y} : Finset V), I.b v := (Finset.sum_pair hxy.ne).symm
      _ ≤ ∑ v ∈ componentVerts F C, I.b v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ I.b_nonneg _
  have hue : I.u s(x, y) ≤ ∑ e ∈ inducedEdges F (componentVerts F C), I.u e :=
    Finset.single_le_sum (fun e _ ↦ I.u_nonneg e)
      (mem_inducedEdges_mk_iff.mpr ⟨hxy, hxS, hyS⟩)
  rw [componentLoad_def]
  linarith

private lemma top_not_mem_edgeFinset_isDiag {V : Type*} [Fintype V] [DecidableEq V]
    {e : Sym2 V} (he : e ∉ (⊤ : SimpleGraph V).edgeFinset) : e.IsDiag := by
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, not_not] at he
    exact Sym2.mk_isDiag_iff.mpr he

private lemma sum_inducedEdges_star_center {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (f : Sym2 V → ℝ) (hf_diag : ∀ e : Sym2 V, e.IsDiag → f e = 0)
    (hf_nc : ∀ e : Sym2 V, c ∉ e → f e = 0) (A : Finset V) :
    ∑ e ∈ inducedEdges (⊤ : SimpleGraph V) A, f e =
      if c ∈ A then ∑ v ∈ A.erase c, f s(c, v) else 0 := by
  split_ifs with hcA
  · have hsub : (A.erase c).image (fun v ↦ s(c, v)) ⊆ inducedEdges (⊤ : SimpleGraph V) A := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_erase] at hv
      exact mem_inducedEdges_mk_iff.mpr ⟨hv.1.symm, hcA, hv.2⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      intro u _ v _ huv
      simp only [Sym2.eq_iff] at huv
      rcases huv with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he heimg
      by_cases hdiag : e.IsDiag
      · exact hf_diag e hdiag
      · by_cases hc : c ∈ e
        · exfalso
          induction e using Sym2.inductionOn with
          | _ u v =>
            rw [mem_inducedEdges_mk_iff] at he
            simp only [Sym2.mem_iff] at hc
            rcases hc with rfl | rfl
            · exact heimg (Finset.mem_image.mpr
                ⟨v, Finset.mem_erase.mpr ⟨he.1.symm, he.2.2⟩, rfl⟩)
            · exact heimg (Finset.mem_image.mpr
                ⟨u, Finset.mem_erase.mpr ⟨he.1, he.2.1⟩, Sym2.eq_swap⟩)
        · exact hf_nc e hc
  · exact Finset.sum_eq_zero fun e he ↦ hf_nc e fun hc ↦ hcA ((mem_inducedEdges_iff.mp he).2 c hc)

private lemma star_x_isLPFeasible_forest {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (x : Sym2 V → ℝ) (hx_diag : ∀ e : Sym2 V, e.IsDiag → x e = 0)
    (hx_nc : ∀ e : Sym2 V, c ∉ e → x e = 0) (hx_le : ∀ e : Sym2 V, x e ≤ 1)
    {A : Finset V} (hA : A.Nonempty) :
    ∑ e ∈ inducedEdges (⊤ : SimpleGraph V) A, x e ≤ (A.card : ℝ) - 1 := by
  rw [sum_inducedEdges_star_center c x hx_diag hx_nc A]
  split_ifs with hc
  · have hle : ∑ v ∈ A.erase c, x s(c, v) ≤ ∑ _v ∈ A.erase c, (1 : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ hx_le _
    have hcard : ((A.erase c).card : ℝ) = (A.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hc, Nat.cast_sub (Finset.card_pos.mpr ⟨c, hc⟩), Nat.cast_one]
    simpa [hcard] using hle
  · have hpos : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hA
    linarith

private lemma sum_ite_one_sub_eps_le {α : Type*} [DecidableEq α] (S : Finset α) (v₀ : α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ w ∈ S, (if w = v₀ then (1 : ℝ) else 1 - ε) ≤ ε + (S.card : ℝ) * (1 - ε) := by
  by_cases hv : v₀ ∈ S
  · rw [← Finset.add_sum_erase S _ hv]
    simp only [↓reduceIte]
    have hrest : ∑ w ∈ S.erase v₀, (if w = v₀ then (1 : ℝ) else 1 - ε) =
        ∑ _w ∈ S.erase v₀, (1 - ε) := Finset.sum_congr rfl fun w hw ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hw).1
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) = 1 + ((S.erase v₀).card : ℝ) := by
      have := Finset.card_erase_add_one hv
      exact_mod_cast (show S.card = 1 + (S.erase v₀).card by omega)
    rw [hcard]
    linarith
  · have hrest : ∑ w ∈ S, (if w = v₀ then (1 : ℝ) else 1 - ε) = ∑ _w ∈ S, (1 - ε) :=
      Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hw) hv
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    linarith

end SharedHelpers

section StarGapInstance

private lemma starEdgeLoad_mk (ε : ℝ) {k : ℕ} (x y : Fin (k + 1)) :
    (if (s(x, y) : Sym2 (Fin (k + 1))).IsDiag then 0
      else if (0 : Fin (k + 1)) ∈ s(x, y) then 1 / 2 else 1 - ε) =
      if x = y then 0 else if x = 0 ∨ y = 0 then 1 / 2 else 1 - ε := by
  simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff, eq_comm]

/-- The integrality-gap instance `I_{k, ε}` on `Fin (k + 1)` (`TreeCover.tex:722-748`), with
center `0` of load `1 - ε`, leaves `i.succ` of load `ε`, star edge loads `1 / 2`, leaf-leaf
edge loads `1 - ε`, edge costs `c ≡ 0`, and opening cost `γ = 1`. -/
@[expose] noncomputable def gapInstance (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    TreeCoverInstance (Fin (k + 1)) where
  b v := if v = 0 then 1 - ε else ε
  c _ := 0
  u e := if e.IsDiag then 0 else if (0 : Fin (k + 1)) ∈ e then 1 / 2 else 1 - ε
  gamma := 1
  b_nonneg v := by split_ifs <;> linarith
  b_le_one v := by split_ifs <;> linarith
  c_metric := ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  u_metric :=
    { nonneg := fun e ↦ by split_ifs <;> linarith
      diag_zero := fun v ↦ by simp
      tri := fun x y z ↦ by
        rw [starEdgeLoad_mk, starEdgeLoad_mk, starEdgeLoad_mk]
        by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]; split_ifs <;> linarith
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · by_cases hyz : y = z
            · subst hyz; simp [hxz]
            · simp only [hxz, hxy, hyz, ↓reduceIte]; split_ifs <;> linarith }
  u_lt_imp_c_le _ _ _ := le_rfl
  gamma_nonneg := zero_le_one

theorem gapInstance_b_def (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (v : Fin (k + 1)) :
    (gapInstance k ε hε0 hε1).b v = if v = 0 then 1 - ε else ε := rfl

@[simp]
theorem gapInstance_b_zero (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapInstance k ε hε0 hε1).b 0 = 1 - ε := by
  simp [gapInstance_b_def]

@[simp]
theorem gapInstance_b_succ (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (i : Fin k) :
    (gapInstance k ε hε0 hε1).b i.succ = ε := by
  simp [gapInstance_b_def, Fin.succ_ne_zero]

@[simp]
theorem gapInstance_c (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (e : Sym2 (Fin (k + 1))) :
    (gapInstance k ε hε0 hε1).c e = 0 := rfl

@[simp]
theorem gapInstance_gamma (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapInstance k ε hε0 hε1).gamma = 1 := rfl

theorem gapInstance_u_def (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (e : Sym2 (Fin (k + 1))) :
    (gapInstance k ε hε0 hε1).u e =
      if e.IsDiag then 0 else if (0 : Fin (k + 1)) ∈ e then 1 / 2 else 1 - ε := rfl

lemma gapInstance_u_ge_half {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {e : Sym2 (Fin (k + 1))} (he : ¬ e.IsDiag) :
    1 / 2 ≤ (gapInstance k ε hε0 hε1).u e := by
  rw [gapInstance_u_def]
  simp only [he, ↓reduceIte]
  split_ifs <;> linarith

theorem gapInstance_hasStrictVertexLoads (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapInstance k ε hε0 hε1).HasStrictVertexLoads := by
  intro v; rw [gapInstance_b_def]; split_ifs <;> linarith

theorem gapInstance_hasBoundedEdgeCosts (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapInstance k ε hε0 hε1).HasBoundedEdgeCosts := by
  intro e; simp

/-- No edge can appear in an integral feasible forest for `gapInstance` (`TreeCover.tex:750`). -/
theorem feasible_forest_gapInstance_eq_bot {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {F : SimpleGraph (Fin (k + 1))} (hF : IsFeasibleForest (gapInstance k ε hε0 hε1) F) :
    F = ⊥ := by
  classical
  rw [isFeasibleForest_iff] at hF
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hxy
  have hld := hF.2 (F.connectedComponentMk x)
  have hbound := pair_sum_b_le_componentLoad (gapInstance k ε hε0 hε1) F hxy
  rw [gapInstance_b_def, gapInstance_b_def, gapInstance_u_def, starEdgeLoad_mk] at hbound
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · exact hxy.ne (hx.trans hy.symm)
  · subst hx
    simp [hy, hxy.ne] at hbound
    linarith
  · subst hy
    simp [hx] at hbound
    linarith
  · simp [hx, hy, hxy.ne] at hbound
    linarith

/-- Exact integral optimum `OPT(I_{k, ε}) = k + 1` (`TreeCover.tex:750`). -/
theorem optVal_gapInstance (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    optVal (gapInstance k ε hε0 hε1) = (k : ℝ) + 1 := by
  obtain ⟨F, hF, hcost⟩ := exists_optimal_forest (gapInstance k ε hε0 hε1)
  have hbot : F = ⊥ := feasible_forest_gapInstance_eq_bot hε0 hε1 hF
  subst hbot
  rw [← hcost, forestCost_bot, gapInstance_gamma, one_mul, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one]

end StarGapInstance

section StarGapLP

/-- Explicit LP-feasible solution `x` on `gapInstance` (`TreeCover.tex:750-752`), fixing the
`ε / 3` typo in `TreeCover.tex:752` to the exact `x(e_i) = 2 / 3 - 2 * ε / 3` from line 751. -/
@[expose] noncomputable def gapLPX (k : ℕ) (hk : 3 ≤ k) (ε : ℝ)
    (e : Sym2 (Fin (k + 1))) : ℝ :=
  if e.IsDiag then 0
  else if (0 : Fin (k + 1)) ∈ e then
    if (⟨1, by omega⟩ : Fin (k + 1)) ∈ e then 2 / 3 else 2 / 3 - 2 * ε / 3
  else 0

theorem gapLPX_def (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (e : Sym2 (Fin (k + 1))) :
    gapLPX k hk ε e =
      if e.IsDiag then 0
      else if (0 : Fin (k + 1)) ∈ e then
        if (⟨1, by omega⟩ : Fin (k + 1)) ∈ e then 2 / 3 else 2 / 3 - 2 * ε / 3
      else 0 := rfl

private lemma gapLPX_zero_succ (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (v : Fin (k + 1)) (hv : v ≠ 0) :
    gapLPX k hk ε s(0, v) = if v = ⟨1, by omega⟩ then 2 / 3 else 2 / 3 - 2 * ε / 3 := by
  have hdiag : ¬ (s((0 : Fin (k + 1)), v) : Sym2 (Fin (k + 1))).IsDiag :=
    fun h ↦ hv (Sym2.mk_isDiag_iff.mp h).symm
  have h01 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by simp [Fin.ext_iff]
  rw [gapLPX_def]
  simp only [hdiag, ↓reduceIte, Sym2.mem_iff, true_or]
  by_cases hv1 : v = ⟨1, by omega⟩
  · subst hv1; simp
  · simp only [hv1, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h ↦ h.elim (absurd · h01) (absurd · (Ne.symm hv1))

/-- `gapLPX` is LP-feasible for `gapInstance` on `⊤` (`TreeCover.tex:750-752`). -/
theorem isLPFeasibleX_gapLPX (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsLPFeasibleX (gapInstance k ε hε0 hε1) ⊤ (gapLPX k hk ε) := by
  refine ⟨fun e he ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun _ hA ↦ ?_, fun A ↦ ?_⟩
  · simp [gapLPX_def, top_not_mem_edgeFinset_isDiag he]
  · rw [gapLPX_def]; split_ifs <;> linarith
  · rw [gapLPX_def]; split_ifs <;> linarith
  · exact star_x_isLPFeasible_forest 0 (gapLPX k hk ε)
      (fun e h ↦ by simp [gapLPX_def, h])
      (fun e h ↦ by simp only [gapLPX_def, h, ↓reduceIte]; split_ifs <;> rfl)
      (fun e ↦ by rw [gapLPX_def]; split_ifs <;> linarith) hA
  · let I := gapInstance k ε hε0 hε1
    let y : Sym2 (Fin (k + 1)) → ℝ := fun e ↦ (1 + I.u e) * gapLPX k hk ε e
    have hsum := sum_inducedEdges_star_center (0 : Fin (k + 1)) y
      (fun e h ↦ by simp [y, gapLPX_def, h])
      (fun e h ↦ by simp only [y, gapLPX_def, h, ↓reduceIte]; split_ifs <;> simp) A
    change ∑ e ∈ inducedEdges ⊤ A, y e ≤ (A.card : ℝ) - ∑ v ∈ A, I.b v
    rw [hsum]
    split_ifs with h0
    · let v₁ : Fin (k + 1) := ⟨1, by omega⟩
      have hy_val : ∀ v ∈ A.erase 0, y s(0, v) = if v = v₁ then 1 else 1 - ε := by
        intro v hv
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        have hu : I.u s(0, v) = 1 / 2 := by
          rw [gapInstance_u_def, starEdgeLoad_mk]
          simp [hv0.symm]
        rw [show y s(0, v) = (1 + I.u s(0, v)) * gapLPX k hk ε s(0, v) from rfl, hu,
          gapLPX_zero_succ k hk ε v hv0]
        split_ifs <;> ring
      have hb_sum : ∑ v ∈ A, I.b v = (1 - ε) + ((A.erase 0).card : ℝ) * ε := by
        rw [← Finset.add_sum_erase A I.b h0, gapInstance_b_zero]
        have hsub : ∑ v ∈ A.erase 0, I.b v = ∑ _v ∈ A.erase 0, ε := Finset.sum_congr rfl
          fun v hv ↦ by
            rw [gapInstance_b_def, ite_eq_right_iff]
            exact fun h ↦ absurd h (Finset.mem_erase.mp hv).1
        rw [hsub, Finset.sum_const, nsmul_eq_mul]
      have hcardA : (A.card : ℝ) = 1 + ((A.erase 0).card : ℝ) := by
        have := Finset.card_erase_add_one h0
        exact_mod_cast (show A.card = 1 + (A.erase 0).card by omega)
      have hite := sum_ite_one_sub_eps_le (A.erase 0) v₁ hε0.le
      rw [Finset.sum_congr rfl hy_val, hb_sum, hcardA]
      linarith
    · have hble : ∑ v ∈ A, I.b v ≤ ∑ _v ∈ A, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ I.b_le_one v
      simpa using hble

/-- Exact LP objective of `gapLPX` (`TreeCover.tex:751-752` corrected for `2 * ε / 3`). -/
theorem lpObjX_gapLPX (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    lpObjX (gapInstance k ε hε0 hε1) ⊤ (gapLPX k hk ε) =
      (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * ε / 3 + 1 := by
  rw [lpObjX_def]
  have hc0 : ∑ e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset,
      (gapInstance k ε hε0 hε1).c e * gapLPX k hk ε e = 0 := by
    simp only [gapInstance_c, zero_mul, Finset.sum_const_zero]
  have hsum : ∑ e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset, gapLPX k hk ε e =
      2 / 3 + ((k : ℝ) - 1) * (2 / 3 - 2 * ε / 3) := by
    rw [← inducedEdges_univ, sum_inducedEdges_star_center (0 : Fin (k + 1)) (gapLPX k hk ε)
      (fun e h ↦ by simp [gapLPX_def, h])
      (fun e h ↦ by simp only [gapLPX_def, h, ↓reduceIte]; split_ifs <;> rfl) Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    let v₁ : Fin (k + 1) := ⟨1, by omega⟩
    have hv1 : v₁ ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0 := by simp [v₁, Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ hv1, gapLPX_zero_succ k hk ε v₁ (by simp [v₁, Fin.ext_iff])]
    simp only [v₁, ↓reduceIte]
    have hrest : ∑ v ∈ ((Finset.univ : Finset (Fin (k + 1))).erase 0).erase v₁,
        gapLPX k hk ε s(0, v) =
        ∑ _v ∈ ((Finset.univ : Finset (Fin (k + 1))).erase 0).erase v₁, (2 / 3 - 2 * ε / 3) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [gapLPX_zero_succ k hk ε v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,
        ite_eq_right_iff]
      exact fun h ↦ absurd h (Finset.mem_erase.mp hv).1
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.univ : Finset (Fin (k + 1))).erase 0).erase v₁).card = k - 1 := by
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_fin]
      omega
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc0, zero_add, gapInstance_gamma, one_mul, hsum, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one]
  ring

/-- Exact LP optimum `OPT_LP(I_{k, ε}) = k / 3 + 2 * (k - 1) * ε / 3 + 1`. -/
theorem lpOptVal_gapInstance (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    lpOptVal (gapInstance k ε hε0 hε1) = (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * ε / 3 + 1 := by
  let I := gapInstance k ε hε0 hε1
  refine le_antisymm ?_ ?_
  · rw [← lpObjX_gapLPX k hk ε hε0 hε1]
    exact lpOptVal_le_lpObjX I (isLPFeasibleX_gapLPX k hk ε hε0 hε1)
  · refine le_lpOptVal_of_forall I fun x hx ↦ ?_
    have hload := hx.load Finset.univ
    rw [inducedEdges_univ] at hload
    have hb_univ : ∑ v : Fin (k + 1), I.b v = (1 - ε) + (k : ℝ) * ε := by
      rw [← Finset.add_sum_erase Finset.univ I.b (Finset.mem_univ 0), gapInstance_b_zero]
      have hsub : ∑ v ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, I.b v =
          ∑ _v ∈ (Finset.univ : Finset (Fin (k + 1))).erase 0, ε := Finset.sum_congr rfl
        fun v hv ↦ by
          rw [gapInstance_b_def, ite_eq_right_iff]
          exact fun h ↦ absurd h (Finset.mem_erase.mp hv).1
      rw [hsub, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_fin, Nat.add_sub_cancel]
    have hcard : ((Finset.univ : Finset (Fin (k + 1))).card : ℝ) = (k : ℝ) + 1 := by
      simp [Nat.cast_add]
    have h32 : (3 / 2 : ℝ) * ∑ e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset, x e ≤
        ∑ e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset, (1 + I.u e) * x e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [SimpleGraph.mem_edgeFinset] at he
      have hnd : ¬ e.IsDiag := by
        induction e using Sym2.inductionOn with
        | _ u v => rw [Sym2.mk_isDiag_iff]; exact (SimpleGraph.top_adj u v).mp he
      exact mul_le_mul_of_nonneg_right (by linarith [gapInstance_u_ge_half hε0 hε1 hnd])
        (hx.nonneg e)
    have hsum_le : ∑ e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset, x e ≤
        (2 / 3 : ℝ) * ((k : ℝ) - ((k : ℝ) - 1) * ε) := by
      rw [hb_univ, hcard] at hload; linarith
    rw [lpObjX_def, gapInstance_gamma, one_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hc_nonneg : 0 ≤ ∑ e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeFinset, I.c e * x e :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (I.c_nonneg e) (hx.nonneg e)
    linarith

end StarGapLP

section AsymptoticGap

private lemma tendsto_gap_ratio (c : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) + c) / ((k : ℝ) / 3 + 2 * ((k : ℝ) - 1) / (3 * (k : ℝ) ^ 2) + 1))
      Filter.atTop (𝓝 3) := by
  have hk1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hkc : Filter.Tendsto (fun k : ℕ ↦ c / (k : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have hk2 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) Filter.atTop (𝓝 0) := by
    simpa [one_div] using hk1.pow 2
  have hk3 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 3) Filter.atTop (𝓝 0) := by
    simpa [one_div] using hk1.pow 3
  have hnum : Filter.Tendsto (fun k : ℕ ↦ 1 + c / (k : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hkc
  have hden : Filter.Tendsto
      (fun k : ℕ ↦ 1 / 3 + (2 / 3) * (1 / (k : ℝ) ^ 2 - 1 / (k : ℝ) ^ 3) + 1 / (k : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
    have hdiff : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 - 1 / (k : ℝ) ^ 3)
        Filter.atTop (𝓝 0) := by
      simpa using hk2.sub hk3
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hdiff)).add hk1
  have hdiv : Filter.Tendsto
      (fun k : ℕ ↦ (1 + c / (k : ℝ)) /
        (1 / 3 + (2 / 3) * (1 / (k : ℝ) ^ 2 - 1 / (k : ℝ) ^ 3) + 1 / (k : ℝ)))
      Filter.atTop (𝓝 3) := by
    have h := hnum.div hden (by norm_num)
    rw [show (1 / (1 / 3 : ℝ) : ℝ) = 3 by norm_num] at h
    exact h
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hkpos]

lemma eps_inv_sq_pos {k : ℕ} (hk : 3 ≤ k) : 0 < 1 / (k : ℝ) ^ 2 := by
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  positivity

lemma eps_inv_sq_lt_half {k : ℕ} (hk : 3 ≤ k) : 1 / (k : ℝ) ^ 2 < 1 / 2 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Theorem 9 (`TreeCover.tex:716-718, 753-755`): setting `ε = 1 / k ^ 2`, the integrality gap
ratio `optVal (I_{k, ε}) / lpOptVal (I_{k, ε})` tends to `3` as `k → ∞`. -/
theorem integrality_gap_at_least_three :
    Filter.Tendsto
      (fun k : ℕ ↦
        if hk : 3 ≤ k then
          let I := gapInstance k (1 / (k : ℝ) ^ 2) (eps_inv_sq_pos hk) (eps_inv_sq_lt_half hk)
          optVal I / lpOptVal I
        else 0)
      Filter.atTop (𝓝 3) := by
  refine (tendsto_gap_ratio 1).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  simp only [hk, ↓reduceDIte]
  rw [optVal_gapInstance, lpOptVal_gapInstance k hk]
  ring_nf

/-- For every `r < 3`, there is a strict-load, bounded-cost instance `I_{k, ε}` whose
integrality gap exceeds `r` (`TreeCover.tex:716-718`). -/
theorem exists_gapInstance_ratio_gt (r : ℝ) (hr : r < 3) :
    ∃ (k : ℕ), 3 ≤ k ∧ ∃ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2),
      let I := gapInstance k ε hε0 hε1
      I.HasStrictVertexLoads ∧ I.HasBoundedEdgeCosts ∧ r < optVal I / lpOptVal I := by
  have hev := (integrality_gap_at_least_three.eventually (Ioi_mem_nhds hr)).and
    (Filter.eventually_ge_atTop 3)
  obtain ⟨k, hratio, hk⟩ := hev.exists
  simp only [hk, ↓reduceDIte] at hratio
  exact ⟨k, hk, 1 / (k : ℝ) ^ 2, eps_inv_sq_pos hk, eps_inv_sq_lt_half hk,
    gapInstance_hasStrictVertexLoads _ _ _ _, gapInstance_hasBoundedEdgeCosts _ _ _ _, hratio⟩

end AsymptoticGap

section HubRemark

/-- An edge `e` is integrally usable in `I` if it appears in some integral feasible forest
(`TreeCover.tex:756`). -/
@[expose] def IsIntegrallyUsableEdge {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (e : Sym2 V) : Prop :=
  ∃ F : SimpleGraph V, IsFeasibleForest I F ∧ e ∈ F.edgeSet

theorem isIntegrallyUsableEdge_def {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (e : Sym2 V) :
    IsIntegrallyUsableEdge I e ↔ ∃ F : SimpleGraph V, IsFeasibleForest I F ∧ e ∈ F.edgeSet :=
  Iff.rfl

/-- LP optimum restricted to LP-feasible `x`-solutions vanishing on integrally unusable edges
(`TreeCover.tex:756`). -/
@[expose] noncomputable def lpOptValUsable {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) : ℝ :=
  sInf { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧
    (∀ e : Sym2 V, ¬ IsIntegrallyUsableEdge I e → x e = 0) ∧ lpObjX I ⊤ x = v }

theorem lpOptValUsable_def {V : Type*} [Fintype V] [DecidableEq V] (I : TreeCoverInstance V) :
    lpOptValUsable I =
      sInf { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧
        (∀ e : Sym2 V, ¬ IsIntegrallyUsableEdge I e → x e = 0) ∧ lpObjX I ⊤ x = v } := rfl

theorem lpOptVal_le_lpOptValUsable {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) :
    lpOptVal I ≤ lpOptValUsable I := by
  classical
  have hne : { v : ℝ | ∃ x : Sym2 V → ℝ, IsLPFeasibleX I ⊤ x ∧
      (∀ e : Sym2 V, ¬ IsIntegrallyUsableEdge I e → x e = 0) ∧ lpObjX I ⊤ x = v }.Nonempty :=
    ⟨_, indicatorOfForest (⊥ : SimpleGraph V),
      integral_forest_isLPFeasibleX I bot_le (isFeasibleForest_bot I),
      fun e _ ↦ by simp [indicatorOfForest_apply], rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨x, hx, _, rfl⟩
  exact lpOptVal_le_lpObjX I hx

theorem lpOptValUsable_le_of_usable {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) {x : Sym2 V → ℝ} (hx : IsLPFeasibleX I ⊤ x)
    (hu : ∀ e : Sym2 V, 0 < x e → IsIntegrallyUsableEdge I e) :
    lpOptValUsable I ≤ lpObjX I ⊤ x := by
  rw [lpOptValUsable_def]
  refine csInf_le ⟨0, by rintro v ⟨x', hx', _, rfl⟩; exact lpObjX_nonneg_of_feasible I hx'⟩ ?_
  exact ⟨x, hx, fun e he ↦ le_antisymm (not_lt.mp fun hlt ↦ he (hu e hlt)) (hx.nonneg e), rfl⟩

/-- The `K_l`-hub instance replacing center `C` of `gapInstance` by an `l`-clique (`l ≥ 2`)
with small vertex loads `(1 - 2ε) / (2l)` and hub edge loads `1 / (2(l - 1))` summing to
spanning-tree load `1 - ε` (`TreeCover.tex:756-758`). -/
@[expose] noncomputable def gapHubInstance (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : TreeCoverInstance (Fin l ⊕ Fin k) where
  b := Sum.elim (fun _ ↦ (1 - 2 * ε) / (2 * (l : ℝ))) (fun _ ↦ ε)
  c _ := 0
  u := Sym2.lift ⟨fun x y : Fin l ⊕ Fin k ↦
    if x = y then 0
    else match x, y with
    | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
    | Sum.inr _, Sum.inr _ => 1 - ε
    | _, _ => 1 / 2,
    fun a b ↦ by cases a <;> cases b <;> simp [eq_comm]⟩
  gamma := 1
  b_nonneg v := by
    have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    cases v <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact div_nonneg (by linarith) (by positivity)
    · linarith
  b_le_one v := by
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    cases v <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [div_le_one (by positivity)]; linarith
    · linarith
  c_metric := ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  u_metric :=
    { nonneg := fun e ↦ by
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by linarith
        have hu_pos : 0 < 1 / (2 * ((l : ℝ) - 1)) := by positivity
        induction e using Sym2.inductionOn with
        | _ x y =>
          change 0 ≤ if x = y then 0 else match x, y with
            | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
            | Sum.inr _, Sum.inr _ => 1 - ε
            | _, _ => 1 / 2
          rcases x with _ | _ <;> rcases y with _ | _ <;> simp only [] <;> split_ifs <;> linarith
      diag_zero := fun v ↦ by cases v <;> simp
      tri := fun x y z ↦ by
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by linarith
        have hu_pos : 0 < 1 / (2 * ((l : ℝ) - 1)) := by positivity
        have hu_le : 1 / (2 * ((l : ℝ) - 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        change (if x = z then 0 else match x, z with
          | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
          | Sum.inr _, Sum.inr _ => 1 - ε | _, _ => 1 / 2) ≤
          (if x = y then 0 else match x, y with
            | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
            | Sum.inr _, Sum.inr _ => 1 - ε | _, _ => 1 / 2) +
          (if y = z then 0 else match y, z with
            | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
            | Sum.inr _, Sum.inr _ => 1 - ε | _, _ => 1 / 2)
        rcases x with a | i <;> rcases y with b | j <;> rcases z with c | m <;>
          split_ifs <;> simp_all <;> linarith }
  u_lt_imp_c_le _ _ _ := le_rfl
  gamma_nonneg := zero_le_one

theorem gapHubInstance_b_def (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (v : Fin l ⊕ Fin k) :
    (gapHubInstance l hl k ε hε0 hε1).b v =
      Sum.elim (fun _ ↦ (1 - 2 * ε) / (2 * (l : ℝ))) (fun _ ↦ ε) v := rfl

@[simp]
theorem gapHubInstance_b_inl (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (a : Fin l) :
    (gapHubInstance l hl k ε hε0 hε1).b (Sum.inl a) = (1 - 2 * ε) / (2 * (l : ℝ)) := rfl

@[simp]
theorem gapHubInstance_b_inr (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (i : Fin k) :
    (gapHubInstance l hl k ε hε0 hε1).b (Sum.inr i) = ε := rfl

@[simp]
theorem gapHubInstance_c (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (e : Sym2 (Fin l ⊕ Fin k)) :
    (gapHubInstance l hl k ε hε0 hε1).c e = 0 := rfl

@[simp]
theorem gapHubInstance_gamma (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapHubInstance l hl k ε hε0 hε1).gamma = 1 := rfl

theorem gapHubInstance_u_def (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (e : Sym2 (Fin l ⊕ Fin k)) :
    (gapHubInstance l hl k ε hε0 hε1).u e =
      Sym2.lift ⟨fun x y : Fin l ⊕ Fin k ↦
        if x = y then 0
        else match x, y with
        | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
        | Sum.inr _, Sum.inr _ => 1 - ε
        | _, _ => 1 / 2,
        fun a b ↦ by cases a <;> cases b <;> simp [eq_comm]⟩ e := rfl

theorem gapHubInstance_u_mk (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (x y : Fin l ⊕ Fin k) :
    (gapHubInstance l hl k ε hε0 hε1).u s(x, y) =
      if x = y then 0
      else match x, y with
      | Sum.inl _, Sum.inl _ => 1 / (2 * ((l : ℝ) - 1))
      | Sum.inr _, Sum.inr _ => 1 - ε
      | _, _ => 1 / 2 := rfl

theorem gapHubInstance_hasStrictVertexLoads (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapHubInstance l hl k ε hε0 hε1).HasStrictVertexLoads := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  intro v; cases v
  · rw [gapHubInstance_b_inl, div_lt_one (by positivity)]; linarith
  · rw [gapHubInstance_b_inr]; linarith

theorem gapHubInstance_hasBoundedEdgeCosts (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (gapHubInstance l hl k ε hε0 hε1).HasBoundedEdgeCosts := by
  intro e; simp

private lemma isFeasibleForest_singleEdge {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    {u v : V} (huv : u ≠ v) (hload : I.b u + I.b v + I.u s(u, v) ≤ 1) :
    ∃ F : SimpleGraph V, IsFeasibleForest I F ∧ s(u, v) ∈ F.edgeSet := by
  classical
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet {s(u, v)}
  have hadj : ∀ a b : V, F.Adj a b → s(a, b) = s(u, v) := fun a b hab ↦ by
    have hm := (SimpleGraph.mem_edgeSet F).mpr hab
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    simpa using hm.1
  have hAcyc : F.IsAcyclic := fun w c hc ↦ by
    have h3 := hc.three_le_length
    have hedges : ∀ d ∈ c.edges, d = s(u, v) := fun d hd ↦ by
      have hm := c.edges_subset_edgeSet hd
      induction d using Sym2.inductionOn with
      | _ a b => exact hadj a b ((SimpleGraph.mem_edgeSet F).mp hm)
    have hlen : c.length = c.edges.length := (SimpleGraph.Walk.length_edges c).symm
    have hnodup : c.edges.Nodup := hc.edges_nodup
    have hle : c.edges.length ≤ 1 := by
      rcases he : c.edges with _ | ⟨e, _ | ⟨e', l⟩⟩
      · simp
      · simp
      · exfalso
        have h1 := hedges e (by simp [he]); have h2 := hedges e' (by simp [he])
        subst h1 h2; rw [he] at hnodup; simp at hnodup
    omega
  have hreach_sub : ∀ {a b : V}, F.Reachable a b → a ∈ ({u, v} : Finset V) ∨ a = b := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact Or.inr rfl
    | cons hab _ _ =>
      left; have heq := hadj _ _ hab; simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  refine ⟨F, (isFeasibleForest_iff I F).mpr ⟨hAcyc, fun C ↦ ?_⟩, ?_⟩
  · refine SimpleGraph.ConnectedComponent.ind (fun r ↦ ?_) C
    by_cases hr : r ∈ ({u, v} : Finset V)
    · have hsubV : componentVerts F (F.connectedComponentMk r) ⊆ ({u, v} : Finset V) :=
        fun w hw ↦ by
          rw [mem_componentVerts_iff, SimpleGraph.ConnectedComponent.eq] at hw
          rcases hreach_sub hw with hwu | rfl <;> [exact hwu; exact hr]
      have hsubE : inducedEdges F (componentVerts F (F.connectedComponentMk r)) ⊆ {s(u, v)} := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [mem_inducedEdges_mk_iff] at he
          exact Finset.mem_singleton.mpr (hadj a b he.1)
      have hbv : ∑ w ∈ componentVerts F (F.connectedComponentMk r), I.b w ≤ I.b u + I.b v := by
        rw [← Finset.sum_pair huv]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubV fun _ _ _ ↦ I.b_nonneg _
      have hue : ∑ e ∈ inducedEdges F (componentVerts F (F.connectedComponentMk r)), I.u e ≤
          I.u s(u, v) := by
        rw [← Finset.sum_singleton I.u s(u, v)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun _ _ _ ↦ I.u_nonneg _
      rw [componentLoad_def]; linarith
    · have heqV : componentVerts F (F.connectedComponentMk r) = {r} := by
        ext w; simp only [mem_componentVerts_iff, Finset.mem_singleton]
        refine ⟨fun hw ↦ ?_, fun h ↦ by subst h; rfl⟩
        rw [SimpleGraph.ConnectedComponent.eq] at hw
        rcases hreach_sub hw.symm with hwuv | rfl
        · exfalso; rcases hreach_sub hw with hw' | rfl <;> exact hr (by simp_all)
        · rfl
      rw [componentLoad_def, heqV, inducedEdges_singleton]; simpa using I.b_le_one r
  · rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Set.mem_singleton _, by simpa [Sym2.mk_isDiag_iff] using huv⟩

/-- Explicit LP-feasible solution on `gapHubInstance` using only integrally usable star edges
centered at `Sum.inl ⟨0, _⟩` (`TreeCover.tex:756-758`). -/
@[expose] noncomputable def gapHubLPX (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k) (ε : ℝ)
    (e : Sym2 (Fin l ⊕ Fin k)) : ℝ :=
  Sym2.lift ⟨fun x y ↦
    let c0 : Fin l ⊕ Fin k := Sum.inl ⟨0, by omega⟩
    let v0 : Fin l ⊕ Fin k := Sum.inr ⟨0, by omega⟩
    let w : Fin l ⊕ Fin k → ℝ := fun z ↦
      match z with
      | Sum.inl _ => 1
      | Sum.inr _ => if z = v0 then 2 / 3 else 2 / 3 - 2 * ε / 3
    if x = y then 0 else if x = c0 then w y else if y = c0 then w x else 0,
    fun x y ↦ by
      dsimp only
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hxy, hyx, ↓reduceIte]
        by_cases hx : x = Sum.inl ⟨0, by omega⟩ <;> by_cases hy : y = Sum.inl ⟨0, by omega⟩
        · exact absurd (hx.trans hy.symm) hxy
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]⟩ e

theorem gapHubLPX_def (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k) (ε : ℝ)
    (e : Sym2 (Fin l ⊕ Fin k)) :
    gapHubLPX l hl k hk ε e =
      Sym2.lift ⟨fun x y ↦
        let c0 : Fin l ⊕ Fin k := Sum.inl ⟨0, by omega⟩
        let v0 : Fin l ⊕ Fin k := Sum.inr ⟨0, by omega⟩
        let w : Fin l ⊕ Fin k → ℝ := fun z ↦
          match z with
          | Sum.inl _ => 1
          | Sum.inr _ => if z = v0 then 2 / 3 else 2 / 3 - 2 * ε / 3
        if x = y then 0 else if x = c0 then w y else if y = c0 then w x else 0,
        fun x y ↦ by
          dsimp only
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            simp only [hxy, hyx, ↓reduceIte]
            by_cases hx : x = Sum.inl ⟨0, by omega⟩ <;> by_cases hy : y = Sum.inl ⟨0, by omega⟩
            · exact absurd (hx.trans hy.symm) hxy
            · simp [hx, hy]
            · simp [hx, hy]
            · simp [hx, hy]⟩ e := rfl

theorem gapHubLPX_mk (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k) (ε : ℝ)
    (x y : Fin l ⊕ Fin k) :
    gapHubLPX l hl k hk ε s(x, y) =
      let c0 : Fin l ⊕ Fin k := Sum.inl ⟨0, by omega⟩
      let v0 : Fin l ⊕ Fin k := Sum.inr ⟨0, by omega⟩
      let w : Fin l ⊕ Fin k → ℝ := fun z ↦
        match z with
        | Sum.inl _ => 1
        | Sum.inr _ => if z = v0 then 2 / 3 else 2 / 3 - 2 * ε / 3
      if x = y then 0 else if x = c0 then w y else if y = c0 then w x else 0 := rfl

private lemma gapHubLPX_nonc (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k) (ε : ℝ)
    {e : Sym2 (Fin l ⊕ Fin k)} (he : (Sum.inl ⟨0, by omega⟩ : Fin l ⊕ Fin k) ∉ e) :
    gapHubLPX l hl k hk ε e = 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Sym2.mem_iff, not_or] at he
    rw [gapHubLPX_mk]
    simp [Ne.symm he.1, Ne.symm he.2]

private lemma gapHubLPX_nonneg (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k) {ε : ℝ}
    (hε1 : ε < 1 / 2) (e : Sym2 (Fin l ⊕ Fin k)) : 0 ≤ gapHubLPX l hl k hk ε e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [gapHubLPX_mk]
    rcases x with a | i <;> rcases y with b | j <;> dsimp only <;> split_ifs <;> linarith

private lemma gapHubLPX_le_one (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (e : Sym2 (Fin l ⊕ Fin k)) : gapHubLPX l hl k hk ε e ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [gapHubLPX_mk]
    rcases x with a | i <;> rcases y with b | j <;> dsimp only <;> split_ifs <;> linarith

/-- Every edge with positive value in `gapHubLPX` is integrally usable (`TreeCover.tex:756`). -/
theorem gapHubLPX_pos_imp_usable (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (e : Sym2 (Fin l ⊕ Fin k))
    (he : 0 < gapHubLPX l hl k hk ε e) :
    IsIntegrallyUsableEdge (gapHubInstance l hl k ε hε0 hε1) e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [gapHubLPX_mk] at he
    have hxy : x ≠ y := by intro h; subst h; simp at he
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hl1 : (1 : ℝ) ≤ (l : ℝ) - 1 := by linarith
    let I := gapHubInstance l hl k ε hε0 hε1
    have hload : I.b x + I.b y + I.u s(x, y) ≤ 1 := by
      rcases x with a | i <;> rcases y with b | j
      · simp only [I, gapHubInstance_b_inl, gapHubInstance_u_mk, hxy, ↓reduceIte]
        have h1 : (1 - 2 * ε) / (2 * (l : ℝ)) + (1 - 2 * ε) / (2 * (l : ℝ)) ≤ 1 / 2 := by
          have : (1 - 2 * ε) / (2 * (l : ℝ)) + (1 - 2 * ε) / (2 * (l : ℝ)) =
              (1 - 2 * ε) / (l : ℝ) := by ring
          rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h2 : 1 / (2 * ((l : ℝ) - 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · simp only [I, gapHubInstance_b_inl, gapHubInstance_b_inr, gapHubInstance_u_mk,
          hxy, ↓reduceIte]
        have h1 : (1 - 2 * ε) / (2 * (l : ℝ)) ≤ (1 - 2 * ε) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      · simp only [I, gapHubInstance_b_inl, gapHubInstance_b_inr, gapHubInstance_u_mk,
          hxy, ↓reduceIte]
        have h1 : (1 - 2 * ε) / (2 * (l : ℝ)) ≤ (1 - 2 * ε) / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      · exfalso; simp only [hxy, ↓reduceIte, reduceCtorEq] at he; linarith
    exact isFeasibleForest_singleEdge I hxy hload

/-- `gapHubLPX` is LP-feasible for `gapHubInstance` on `⊤` (`TreeCover.tex:756-758`). -/
theorem isLPFeasibleX_gapHubLPX (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsLPFeasibleX (gapHubInstance l hl k ε hε0 hε1) ⊤ (gapHubLPX l hl k hk ε) := by
  let c0 : Fin l ⊕ Fin k := Sum.inl ⟨0, by omega⟩
  let v0 : Fin l ⊕ Fin k := Sum.inr ⟨0, by omega⟩
  refine ⟨fun e he ↦ ?_, gapHubLPX_nonneg l hl k hk hε1, gapHubLPX_le_one l hl k hk hε0,
    fun _ hA ↦ ?_, fun A ↦ ?_⟩
  · induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : x = y := Sym2.mk_isDiag_iff.mp (top_not_mem_edgeFinset_isDiag he)
      subst hxy; simp [gapHubLPX_mk]
  · refine star_x_isLPFeasible_forest c0 (gapHubLPX l hl k hk ε) (fun e h ↦ ?_)
      (fun e h ↦ gapHubLPX_nonc l hl k hk ε h) (gapHubLPX_le_one l hl k hk hε0) hA
    induction e using Sym2.inductionOn with
    | _ x y => rw [Sym2.mk_isDiag_iff] at h; subst h; simp [gapHubLPX_mk]
  · let I := gapHubInstance l hl k ε hε0 hε1
    let y : Sym2 (Fin l ⊕ Fin k) → ℝ := fun e ↦ (1 + I.u e) * gapHubLPX l hl k hk ε e
    have hdiag : ∀ e : Sym2 (Fin l ⊕ Fin k), e.IsDiag → y e = 0 := fun e h ↦ by
      induction e using Sym2.inductionOn with
      | _ x y' => rw [Sym2.mk_isDiag_iff] at h; subst h; simp [y, gapHubLPX_mk]
    have hsum := sum_inducedEdges_star_center c0 y hdiag
      (fun e h ↦ by simp [y, gapHubLPX_nonc l hl k hk ε h]) A
    change ∑ e ∈ inducedEdges ⊤ A, y e ≤ (A.card : ℝ) - ∑ v ∈ A, I.b v
    rw [hsum]
    split_ifs with hc0
    · let HA := (A.erase c0).filter (fun w : Fin l ⊕ Fin k ↦ w.isLeft = true)
      let LA := (A.erase c0).filter (fun w : Fin l ⊕ Fin k ↦ ¬ (w.isLeft = true))
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      let bHub : ℝ := (1 - 2 * ε) / (2 * (l : ℝ))
      let uHub : ℝ := 1 / (2 * ((l : ℝ) - 1))
      have hy_HA : ∑ w ∈ HA, y s(c0, w) = (HA.card : ℝ) * (1 + uHub) := by
        have hc : ∑ w ∈ HA, y s(c0, w) = ∑ _w ∈ HA, (1 + uHub) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hmem := Finset.mem_filter.mp hw
          have hne : c0 ≠ w := (Finset.mem_erase.mp hmem.1).1.symm
          rcases w with b | _
          · simp only [y, I, gapHubInstance_u_mk, gapHubLPX_mk, c0, hne, ↓reduceIte, mul_one]
            rfl
          · simp at hmem
        rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hy_LA : ∑ w ∈ LA, y s(c0, w) = ∑ w ∈ LA, (if w = v0 then (1 : ℝ) else 1 - ε) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hmem := Finset.mem_filter.mp hw
        rcases w with _ | i
        · simp at hmem
        · simp only [y, I, gapHubInstance_u_mk, gapHubLPX_mk, c0, reduceCtorEq, ↓reduceIte]
          split_ifs <;> ring
      have hb_sum : ∑ v ∈ A, I.b v = (1 + (HA.card : ℝ)) * bHub + (LA.card : ℝ) * ε := by
        rw [← Finset.add_sum_erase A I.b hc0,
          ← Finset.sum_filter_add_sum_filter_not (A.erase c0) (fun w ↦ w.isLeft = true) I.b]
        have hbH : ∑ w ∈ HA, I.b w = (HA.card : ℝ) * bHub := by
          have hc : ∑ w ∈ HA, I.b w = ∑ _w ∈ HA, bHub :=
            Finset.sum_congr rfl fun w hw ↦ by rcases w with _ | _ <;> [rfl; simp [HA] at hw]
          rw [hc, Finset.sum_const, nsmul_eq_mul]
        have hbL : ∑ w ∈ LA, I.b w = (LA.card : ℝ) * ε := by
          have hc : ∑ w ∈ LA, I.b w = ∑ _w ∈ LA, ε :=
            Finset.sum_congr rfl fun w hw ↦ by rcases w with _ | _ <;> [simp [LA] at hw; rfl]
          rw [hc, Finset.sum_const, nsmul_eq_mul]
        change I.b c0 + ((∑ w ∈ HA, I.b w) + ∑ w ∈ LA, I.b w) = _
        rw [show I.b c0 = bHub from rfl, hbH, hbL]; ring
      have hcardA : (A.card : ℝ) = 1 + (HA.card : ℝ) + (LA.card : ℝ) := by
        have h1 := Finset.card_erase_add_one hc0
        have h2 := Finset.sum_filter_add_sum_filter_not (A.erase c0)
          (fun w : Fin l ⊕ Fin k ↦ w.isLeft = true) (fun _ ↦ (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
        change HA.card + LA.card = (A.erase c0).card at h2
        exact_mod_cast (show A.card = 1 + HA.card + LA.card by omega)
      have hHA_le : (HA.card : ℝ) ≤ (l : ℝ) - 1 := by
        let H_all : Finset (Fin l ⊕ Fin k) :=
          (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).erase c0
        have hsub : HA ⊆ H_all := fun w hw ↦ by
          have hmem := Finset.mem_filter.mp hw
          rcases w with b | _
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem.1).1,
              Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
          · simp at hmem
        have hc0_in : c0 ∈ Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :=
          Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        have hcard_H : H_all.card = l - 1 := by
          rw [Finset.card_erase_of_mem hc0_in, Finset.card_map, Finset.card_fin]
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ l)]
        exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq hcard_H)
      have hhub_budget : (1 + (HA.card : ℝ)) * bHub + (HA.card : ℝ) * uHub ≤ 1 - ε := by
        have h1 := mul_le_mul_of_nonneg_right (show 1 + (HA.card : ℝ) ≤ (l : ℝ) by linarith)
          (div_nonneg (by linarith) (by positivity) : 0 ≤ bHub)
        have h2 := mul_le_mul_of_nonneg_right hHA_le
          (div_nonneg zero_le_one (by linarith) : 0 ≤ uHub)
        have hl0 : (l : ℝ) ≠ 0 := by linarith
        have hl1 : (l : ℝ) - 1 ≠ 0 := by linarith
        have hex : (l : ℝ) * bHub + ((l : ℝ) - 1) * uHub = 1 - ε := by
          simp only [bHub, uHub]; field_simp [hl0, hl1]; ring
        linarith
      rw [← Finset.sum_filter_add_sum_filter_not (A.erase c0) (fun w ↦ w.isLeft = true)]
      change (∑ w ∈ HA, y s(c0, w)) + (∑ w ∈ LA, y s(c0, w)) ≤ _
      have hLA_le := sum_ite_one_sub_eps_le LA v0 hε0.le
      rw [hy_HA, hy_LA, hb_sum, hcardA]
      linarith
    · have hble : ∑ v ∈ A, I.b v ≤ ∑ _v ∈ A, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ I.b_le_one v
      simpa using hble

/-- Exact LP objective of `gapHubLPX` equals `k / 3 + 2 * (k - 1) * ε / 3 + 1`. -/
theorem lpObjX_gapHubLPX (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    lpObjX (gapHubInstance l hl k ε hε0 hε1) ⊤ (gapHubLPX l hl k hk ε) =
      (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * ε / 3 + 1 := by
  rw [lpObjX_def]
  have hc0 : ∑ e ∈ (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset,
      (gapHubInstance l hl k ε hε0 hε1).c e * gapHubLPX l hl k hk ε e = 0 := by
    simp only [gapHubInstance_c, zero_mul, Finset.sum_const_zero]
  let c0 : Fin l ⊕ Fin k := Sum.inl ⟨0, by omega⟩
  have hsum : ∑ e ∈ (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset, gapHubLPX l hl k hk ε e =
      ((l : ℝ) - 1) + 2 / 3 + ((k : ℝ) - 1) * (2 / 3 - 2 * ε / 3) := by
    have hdiag : ∀ e : Sym2 (Fin l ⊕ Fin k), e.IsDiag →
        gapHubLPX l hl k hk ε e = 0 := fun e h ↦ by
      induction e using Sym2.inductionOn with
      | _ x y => rw [Sym2.mk_isDiag_iff] at h; subst h; simp [gapHubLPX_mk]
    rw [← inducedEdges_univ, sum_inducedEdges_star_center c0 (gapHubLPX l hl k hk ε) hdiag
      (fun e h ↦ gapHubLPX_nonc l hl k hk ε h) Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdiag0 : gapHubLPX l hl k hk ε s(c0, c0) = 0 := by simp [gapHubLPX_mk]
    have huniv := Finset.add_sum_erase (Finset.univ : Finset (Fin l ⊕ Fin k))
      (fun w ↦ gapHubLPX l hl k hk ε s(c0, w)) (Finset.mem_univ c0)
    rw [hdiag0, zero_add] at huniv
    rw [huniv, Fintype.sum_sum_type]
    have hL : ∑ a : Fin l, gapHubLPX l hl k hk ε s(c0, Sum.inl a) = (l : ℝ) - 1 := by
      let a0 : Fin l := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
      have h0 : gapHubLPX l hl k hk ε s(c0, Sum.inl a0) = 0 := by simp [c0, a0, gapHubLPX_mk]
      have hrest : ∑ a ∈ Finset.univ.erase a0, gapHubLPX l hl k hk ε s(c0, Sum.inl a) =
          ∑ _a ∈ Finset.univ.erase a0, (1 : ℝ) := Finset.sum_congr rfl fun a ha ↦ by
        have hne : c0 ≠ Sum.inl a := fun h ↦ (Finset.mem_erase.mp ha).1 (Sum.inl.inj h).symm
        simp [gapHubLPX_mk, c0, hne]
      rw [h0, zero_add, hrest, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hR : ∑ i : Fin k, gapHubLPX l hl k hk ε s(c0, Sum.inr i) =
        2 / 3 + ((k : ℝ) - 1) * (2 / 3 - 2 * ε / 3) := by
      let i0 : Fin k := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h0 : gapHubLPX l hl k hk ε s(c0, Sum.inr i0) = 2 / 3 := by
        simp [gapHubLPX_mk, c0, i0]
      have hrest : ∑ i ∈ Finset.univ.erase i0, gapHubLPX l hl k hk ε s(c0, Sum.inr i) =
          ∑ _i ∈ Finset.univ.erase i0, (2 / 3 - 2 * ε / 3) := Finset.sum_congr rfl
        fun i hi ↦ by simp [gapHubLPX_mk, c0, i0, (Finset.mem_erase.mp hi).1]
      rw [h0, hrest, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hL, hR]
    ring
  rw [hc0, zero_add, gapHubInstance_gamma, one_mul, hsum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_add]
  ring

/-- Optimal LP value `lpOptVal` on `gapHubInstance` equals `k / 3 + 2 * (k - 1) * ε / 3 + 1`. -/
theorem lpOptVal_gapHubInstance (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    lpOptVal (gapHubInstance l hl k ε hε0 hε1) =
      (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * ε / 3 + 1 := by
  let I := gapHubInstance l hl k ε hε0 hε1
  refine le_antisymm ?_ ?_
  · rw [← lpObjX_gapHubLPX l hl k hk ε hε0 hε1]
    exact lpOptVal_le_lpObjX I (isLPFeasibleX_gapHubLPX l hl k hk ε hε0 hε1)
  · refine le_lpOptVal_of_forall I fun x hx ↦ ?_
    let Hset : Finset (Fin l ⊕ Fin k) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let EH := inducedEdges (⊤ : SimpleGraph (Fin l ⊕ Fin k)) Hset
    let EL := (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset \ EH
    have hsub : EH ⊆ (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset := fun _ h ↦
      (mem_inducedEdges_iff.mp h).1
    have hsplit : ∑ e ∈ (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset, x e =
        (∑ e ∈ EH, x e) + ∑ e ∈ EL, x e := by rw [← Finset.sum_sdiff hsub, add_comm]
    have hfor : ∑ e ∈ EH, x e ≤ (l : ℝ) - 1 := by
      have hne : Hset.Nonempty :=
        ⟨Sum.inl ⟨0, by omega⟩, Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      simpa [EH, Hset] using hx.forest Hset hne
    have hload := hx.load Finset.univ
    rw [inducedEdges_univ, ← Finset.sum_sdiff hsub, add_comm] at hload
    let uHub : ℝ := 1 / (2 * ((l : ℝ) - 1))
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hEH_eq : ∑ e ∈ EH, (1 + I.u e) * x e = (1 + uHub) * ∑ e ∈ EH, x e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [mem_inducedEdges_mk_iff] at he
        rcases Finset.mem_map.mp he.2.1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp he.2.2 with ⟨b, _, rfl⟩
        have hne : (Sum.inl a : Fin l ⊕ Fin k) ≠ Sum.inl b := he.1
        simp [I, gapHubInstance_u_mk, hne, uHub]
    have hEL_le : (3 / 2 : ℝ) * ∑ e ∈ EL, x e ≤ ∑ e ∈ EL, (1 + I.u e) * x e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he
      have hu_ge : 1 / 2 ≤ I.u e := by
        induction e using Sym2.inductionOn with
        | _ u v =>
          have huv : u ≠ v := (SimpleGraph.top_adj u v).mp he.1
          cases u <;> cases v
          · exact absurd (mem_inducedEdges_mk_iff.mpr ⟨huv,
              Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩,
              Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩) he.2
          · simp [I, gapHubInstance_u_mk]
          · simp [I, gapHubInstance_u_mk]
          · simp only [I, gapHubInstance_u_mk, huv, ↓reduceIte]; linarith
      exact mul_le_mul_of_nonneg_right (by linarith) (hx.nonneg e)
    have hb_univ : ∑ v : Fin l ⊕ Fin k, I.b v = (1 - 2 * ε) / 2 + (k : ℝ) * ε := by
      rw [Fintype.sum_sum_type]
      have hl0 : (l : ℝ) ≠ 0 := by linarith
      have hL : ∑ _a : Fin l, (1 - 2 * ε) / (2 * (l : ℝ)) = (1 - 2 * ε) / 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hl0]
      simp only [I, gapHubInstance_b_inl, gapHubInstance_b_inr, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul] at hL ⊢
      rw [hL]
    have hcard_univ : ((Finset.univ : Finset (Fin l ⊕ Fin k)).card : ℝ) = (l : ℝ) + (k : ℝ) := by
      simp [Nat.cast_add]
    have huHub_le : uHub ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hcomb1 : (2 / 3 : ℝ) * ((1 + uHub) * ∑ e ∈ EH, x e + (3 / 2 : ℝ) * ∑ e ∈ EL, x e) ≤
        (2 / 3 : ℝ) * ((l : ℝ) + (k : ℝ) - ((1 - 2 * ε) / 2 + (k : ℝ) * ε)) :=
      mul_le_mul_of_nonneg_left (by rw [hb_univ, hcard_univ, hEH_eq] at hload; linarith)
        (by norm_num)
    have hcomb2 := mul_le_mul_of_nonneg_left hfor (by linarith : 0 ≤ 1 - (2 / 3 : ℝ) * (1 + uHub))
    have hl1 : (l : ℝ) - 1 ≠ 0 := by linarith
    have halg : (2 / 3 : ℝ) * ((l : ℝ) + (k : ℝ) - ((1 - 2 * ε) / 2 + (k : ℝ) * ε)) +
        (1 - (2 / 3 : ℝ) * (1 + uHub)) * ((l : ℝ) - 1) =
        ((l : ℝ) - 1) + (2 / 3 : ℝ) * ((k : ℝ) - ((k : ℝ) - 1) * ε) := by
      simp only [uHub]; field_simp [hl1]; ring
    have hX_le : ∑ e ∈ (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset, x e ≤
        ((l : ℝ) - 1) + (2 / 3 : ℝ) * ((k : ℝ) - ((k : ℝ) - 1) * ε) := by rw [hsplit]; linarith
    rw [lpObjX_def, gapHubInstance_gamma, one_mul, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_add]
    have hc_nonneg : 0 ≤ ∑ e ∈ (⊤ : SimpleGraph (Fin l ⊕ Fin k)).edgeFinset, I.c e * x e :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (I.c_nonneg e) (hx.nonneg e)
    linarith

/-- Optimal LP value `lpOptValUsable` (forbidding integrally unusable edges) equals `lpOptVal`
on `gapHubInstance` (`TreeCover.tex:756-758`). -/
theorem lpOptValUsable_gapHubInstance (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : 3 ≤ k)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    lpOptValUsable (gapHubInstance l hl k ε hε0 hε1) =
      (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * ε / 3 + 1 := by
  refine le_antisymm ?_ ?_
  · rw [← lpObjX_gapHubLPX l hl k hk ε hε0 hε1]
    exact lpOptValUsable_le_of_usable _ (isLPFeasibleX_gapHubLPX l hl k hk ε hε0 hε1)
      (gapHubLPX_pos_imp_usable l hl k hk ε hε0 hε1)
  · rw [← lpOptVal_gapHubInstance l hl k hk ε hε0 hε1]
    exact lpOptVal_le_lpOptValUsable _

/-- Integral optimum bounds `k ≤ optVal (gapHubInstance ...) ≤ l + k` (`TreeCover.tex:757`). -/
theorem optVal_gapHubInstance_bounds (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (k : ℝ) ≤ optVal (gapHubInstance l hl k ε hε0 hε1) ∧
      optVal (gapHubInstance l hl k ε hε0 hε1) ≤ (l : ℝ) + (k : ℝ) := by
  classical
  let I := gapHubInstance l hl k ε hε0 hε1
  constructor
  · obtain ⟨F, hF, hcost⟩ := exists_optimal_forest I
    have hge := gamma_mul_card_le_forestCost I F
    rw [hcost, gapHubInstance_gamma, one_mul] at hge
    have hinj : Function.Injective (fun i : Fin k ↦ F.connectedComponentMk (Sum.inr i)) := by
      intro i j hij
      by_contra hne
      have hF' := (isFeasibleForest_iff I F).mp hF
      let C := F.connectedComponentMk (Sum.inr i)
      let S := componentVerts F C
      have hadj_of : ∀ m n : Fin k, m ≠ n → F.Reachable (Sum.inr m) (Sum.inr n) →
          ∃ a : Fin l, F.Adj (Sum.inr m) (Sum.inl a) := fun m n hmn ⟨p⟩ ↦ by
        rcases p with _ | ⟨hab, _⟩
        · exact absurd rfl hmn
        · cases ‹Fin l ⊕ Fin k› with
          | inl a => exact ⟨a, hab⟩
          | inr r =>
            exfalso
            have hld := hF'.2 (F.connectedComponentMk (Sum.inr m))
            have hpair := pair_sum_b_le_componentLoad I F hab
            simp only [I, gapHubInstance_b_inr, gapHubInstance_u_mk, hab.ne, ↓reduceIte] at hpair
            linarith
      have hreach := SimpleGraph.ConnectedComponent.eq.mp hij
      obtain ⟨a, hw₁⟩ := hadj_of i j hne hreach
      obtain ⟨b, hw₂⟩ := hadj_of j i (Ne.symm hne) hreach.symm
      have hiS : (Sum.inr i : Fin l ⊕ Fin k) ∈ S := mem_componentVerts_iff.mpr rfl
      have hjS : (Sum.inr j : Fin l ⊕ Fin k) ∈ S := mem_componentVerts_iff.mpr hij.symm
      have haS : (Sum.inl a : Fin l ⊕ Fin k) ∈ S :=
        mem_componentVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr hw₁.reachable).symm
      have hbS : (Sum.inl b : Fin l ⊕ Fin k) ∈ S :=
        mem_componentVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hw₂.reachable).symm.trans hij.symm)
      have hene : s(Sum.inr i, Sum.inl a) ≠ s(Sum.inr j, Sum.inl b) := by
        intro h; simp only [Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq] at h
        rcases h with ⟨hij', _⟩ | ⟨h', _⟩ <;> [exact hne hij'; exact h']
      have hbv := Finset.single_le_sum (fun v _ ↦ I.b_nonneg v) hiS
      have hue : I.u s(Sum.inr i, Sum.inl a) + I.u s(Sum.inr j, Sum.inl b) ≤
          ∑ e ∈ inducedEdges F S, I.u e := by
        rw [← Finset.sum_pair hene]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset
          (mem_inducedEdges_mk_iff.mpr ⟨hw₁, hiS, haS⟩)
          (Finset.singleton_subset_iff.mpr (mem_inducedEdges_mk_iff.mpr ⟨hw₂, hjS, hbS⟩)))
          fun _ _ _ ↦ I.u_nonneg _
      have hcomp := hF'.2 C
      rw [componentLoad_def] at hcomp
      simp only [I, gapHubInstance_b_inr, gapHubInstance_u_mk, reduceCtorEq, ↓reduceIte]
        at hbv hue
      linarith
    have hrcard : (k : ℝ) ≤ (Nat.card F.ConnectedComponent : ℝ) := by
      exact_mod_cast (by simpa using Nat.card_le_card_of_injective _ hinj)
    linarith
  · have hle := optVal_le_forestCost I (isFeasibleForest_bot I)
    rw [forestCost_bot, gapHubInstance_gamma, one_mul, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_add] at hle
    exact hle

/-- Remark (`TreeCover.tex:756-758`): replacing center `C` by a `K_l` hub (`l ≥ 2`) of total
load `1 - ε` keeps `optVal / lpOptValUsable → 3` (and `optVal / lpOptVal → 3`) as `k → ∞`. -/
theorem remark_hub_integrality_gap_tendsto (l : ℕ) (hl : 2 ≤ l) :
    Filter.Tendsto
      (fun k : ℕ ↦
        if hk : 3 ≤ k then
          let I := gapHubInstance l hl k (1 / (k : ℝ) ^ 2)
            (eps_inv_sq_pos hk) (eps_inv_sq_lt_half hk)
          optVal I / lpOptValUsable I
        else 0)
      Filter.atTop (𝓝 3) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_gap_ratio 0)
    (tendsto_gap_ratio (l : ℝ)) ?_ ?_ <;>
  · filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    simp only [hk, ↓reduceDIte]
    have hbounds := optVal_gapHubInstance_bounds l hl k (1 / (k : ℝ) ^ 2)
      (eps_inv_sq_pos hk) (eps_inv_sq_lt_half hk)
    rw [lpOptValUsable_gapHubInstance l hl k hk]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hden_pos : 0 < (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * (1 / (k : ℝ) ^ 2) / 3 + 1 := by
      positivity
    have hden_eq : (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) / (3 * (k : ℝ) ^ 2) + 1 =
        (k : ℝ) / 3 + 2 * ((k : ℝ) - 1) * (1 / (k : ℝ) ^ 2) / 3 + 1 := by ring
    rw [hden_eq]
    try rw [add_zero]
    first
    | exact div_le_div_of_nonneg_right hbounds.1 hden_pos.le
    | exact div_le_div_of_nonneg_right (hbounds.2.trans_eq (add_comm _ _)) hden_pos.le

/-- Remark (`TreeCover.tex:756-758`), existential form: for every `l ≥ 2` and `r < 3`, there
exists `k ≥ 3` and `0 < ε < 1 / 2` where `gapHubInstance` achieves `r < optVal / lpOptValUsable`
and `optVal / lpOptValUsable = optVal / lpOptVal`. -/
theorem remark_hub_integrality_gap_gt (l : ℕ) (hl : 2 ≤ l) (r : ℝ) (hr : r < 3) :
    ∃ (k : ℕ), 3 ≤ k ∧ ∃ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2),
      let I := gapHubInstance l hl k ε hε0 hε1
      I.HasStrictVertexLoads ∧ I.HasBoundedEdgeCosts ∧
        r < optVal I / lpOptValUsable I ∧
        optVal I / lpOptValUsable I = optVal I / lpOptVal I := by
  have hev := ((remark_hub_integrality_gap_tendsto l hl).eventually
    (Ioi_mem_nhds hr)).and (Filter.eventually_ge_atTop 3)
  obtain ⟨k, hratio, hk⟩ := hev.exists
  simp only [hk, ↓reduceDIte] at hratio
  refine ⟨k, hk, 1 / (k : ℝ) ^ 2, eps_inv_sq_pos hk, eps_inv_sq_lt_half hk,
    gapHubInstance_hasStrictVertexLoads _ _ _ _ _ _,
    gapHubInstance_hasBoundedEdgeCosts _ _ _ _ _ _, hratio, ?_⟩
  rw [lpOptValUsable_gapHubInstance l hl k hk, lpOptVal_gapHubInstance l hl k hk]

end HubRemark

end Papers.arxiv_2404_10638
