module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, "Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random
   Function", arXiv:2410.10189, https://arxiv.org/abs/2410.10189. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10189.Defs
public import Papers.arxiv_2410_10189.GraphCleaning
public import CslibFrontier.Foundations.Data.BitString.Parity
import Papers.arxiv_2410_10189.GraphLemmas
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure Switching and Logarithmic-Depth Strong-Composition Bound

Formalizes the second half of Section 3.3 of Chukhin, Kulikov, and Mihajlin (`arXiv:2410.10189`):

* `changing_measure` and `changing_measure_right` (Lemma `lemma:changing_measure`,
  `inverse-andreev.tex:744-798`).
* `base_andreev` (Lemma `lemma:base_andreev`, `inverse-andreev.tex:800-822`).
* `andreev_bound_l_k` (Theorem `theorem:andreev_bound_l_k`, `inverse-andreev.tex:827-847`).
-/

public section

namespace Papers.arxiv_2410_10189

open Cslib Cslib.Circuits Cslib.Communication Finset

/-! ### Lemma `lemma:changing_measure` and Lemma `lemma:base_andreev` -/

/-- Core measure-switching bound (`lemma:changing_measure`) for any heavy-edged bipartite graph
whose edges lie at Hamming distance `1`. Factored so left and right vertex versions follow by
`BipartiteGraph.swap` and `Protocol.swap`. -/
private theorem changing_measure_core {r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin (2 ^ r) → BitString r))
    (G_S : BipartiteGraph (BitString (2 ^ r)) (BitString (2 ^ r)))
    (hG_dist : ∀ e ∈ G_S.edges, hammingDist e.1 e.2 = 1)
    (hheavy : ∀ e ∈ G_S.edges, IsHeavyEdge f X_S Y_S e.1 e.2)
    (u : BitString (2 ^ r))
    {p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) × Fin r)}
    (hp : StronglySeparates f p (X_S : Set _) (Y_S : Set _)) :
    G_S.degLeft u * approxFormulaSize (3 / 4) f ≤ p.leafCount := by
  classical
  let m := 2 ^ r
  have hm_pos : 0 < m := Nat.pow_pos (by norm_num)
  set star := G_S.edges.filter fun e => e.1 = u
  have hstar_card : star.card = G_S.degLeft u := (BipartiteGraph.degLeft_eq_card_filter G_S u).symm
  have hstar_dist : ∀ e ∈ star, hammingDist e.1 e.2 = 1 := fun e he =>
    hG_dist e (mem_filter.1 he).1
  let edgeIdx (e : BitString m × BitString m) : Fin m :=
    if h : e ∈ star then (eq_update_of_hammingDist_one (hstar_dist e h)).choose else ⟨0, hm_pos⟩
  have hedgeIdx_ne : ∀ e ∈ star, e.1 (edgeIdx e) ≠ e.2 (edgeIdx e) := by
    intro e he
    simp only [edgeIdx, he, ↓reduceDIte]
    exact (eq_update_of_hammingDist_one (hstar_dist e he)).choose_spec.1.1
  have hedgeIdx_upd : ∀ e ∈ star, e.2 = Function.update e.1 (edgeIdx e) (!e.1 (edgeIdx e)) := by
    intro e he
    simp only [edgeIdx, he, ↓reduceDIte]
    exact (eq_update_of_hammingDist_one (hstar_dist e he)).choose_spec.1.2
  have hedgeIdx_inj : Set.InjOn edgeIdx (star : Set (BitString m × BitString m)) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁.1 = u := (mem_filter.1 he₁).2
    have h2 : e₂.1 = u := (mem_filter.1 he₂).2
    exact Prod.ext (h1.trans h2.symm)
      ((hedgeIdx_upd e₁ he₁).trans (by rw [h1, ← h2, heq]; exact (hedgeIdx_upd e₂ he₂).symm))
  let xi (X Y : Finset (Fin m → BitString r)) : ℕ :=
    ∑ e ∈ star,
      rectFormulaSize
        ((rowProj (edgeIdx e) (X ∩ blockOf f X_S u) : Finset (BitString r)) : Set (BitString r))
        ((rowProj (edgeIdx e) (Y ∩ blockOf f Y_S e.2) : Finset (BitString r)) : Set (BitString r))
  have hproj_disj (e : BitString m × BitString m) (he : e ∈ star)
      (X Y : Finset (Fin m → BitString r)) :
      Disjoint
        ((rowProj (edgeIdx e) (X ∩ blockOf f X_S u) : Finset (BitString r)) : Set (BitString r))
        ((rowProj (edgeIdx e) (Y ∩ blockOf f Y_S e.2) : Finset (BitString r)) : Set (BitString r))
          := by
    rw [Set.disjoint_left]
    intro a ha hb
    rcases mem_rowProj.1 (mem_coe.1 ha) with ⟨X₀, hX₀, rfl⟩
    rcases mem_rowProj.1 (mem_coe.1 hb) with ⟨Y₀, hY₀, hXY⟩
    have h1 : f (X₀ (edgeIdx e)) = u (edgeIdx e) := by
      simpa only [rowApply_apply] using congrFun (mem_blockOf.1 (mem_inter.1 hX₀).2).2 (edgeIdx e)
    have h2 : f (Y₀ (edgeIdx e)) = e.2 (edgeIdx e) := by
      simpa only [rowApply_apply] using congrFun (mem_blockOf.1 (mem_inter.1 hY₀).2).2 (edgeIdx e)
    have hu_eq : e.1 = u := (mem_filter.1 he).2
    rw [hXY, h1] at h2
    exact hedgeIdx_ne e he (hu_eq ▸ h2)
  have hxi_le : ∀ (q : Protocol (Fin m → BitString r) (Fin m → BitString r) (Fin m × Fin r))
      (X Y : Finset (Fin m → BitString r)),
      StronglySeparates f q (X : Set _) (Y : Set _) → xi X Y ≤ q.leafCount := by
    intro q
    induction q with
    | output ij =>
      intro X Y hq
      simp only [Protocol.leafCount_output]
      by_cases hBu : (X ∩ blockOf f X_S u).Nonempty
      · obtain ⟨X₀, hX₀⟩ := hBu
        have hX₀_X : X₀ ∈ X := (mem_inter.1 hX₀).1
        have hX₀_u : rowApply f X₀ = u := (mem_blockOf.1 (mem_inter.1 hX₀).2).2
        have hzero_of_ne : ∀ e ∈ star, edgeIdx e ≠ ij.1 →
            rectFormulaSize
              ((rowProj (edgeIdx e) (X ∩ blockOf f X_S u) : Finset (BitString r)) :
                Set (BitString r))
              ((rowProj (edgeIdx e) (Y ∩ blockOf f Y_S e.2) : Finset (BitString r)) :
                Set (BitString r)) = 0 := by
          intro e he hne
          have hempty : Y ∩ blockOf f Y_S e.2 = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro Y₀ hY₀
            have hrel := hq X₀ hX₀_X Y₀ (mem_inter.1 hY₀).1
            simp only [Protocol.run_output, strongCompRel_iff] at hrel
            have hfu : f (X₀ ij.1) = u ij.1 := by
              simpa only [rowApply_apply] using congrFun hX₀_u ij.1
            have hfv : f (Y₀ ij.1) = e.2 ij.1 := by
              simpa only [rowApply_apply] using
                congrFun (mem_blockOf.1 (mem_inter.1 hY₀).2).2 ij.1
            have hne_uv : u ij.1 ≠ e.2 ij.1 := by rw [← hfu, ← hfv]; exact hrel.2
            have he1 : e.1 = u := (mem_filter.1 he).2
            have hupd := hedgeIdx_upd e he
            have hsame : e.2 ij.1 = e.1 ij.1 := by
              rw [hupd, Function.update_of_ne (Ne.symm hne)]
            exact hne_uv (he1 ▸ hsame.symm)
          have hproj_e : rowProj (edgeIdx e) (Y ∩ blockOf f Y_S e.2) = ∅ := by
            rw [hempty, rowProj_empty]
          simp [hproj_e, rectFormulaSize_eq_zero_of_empty_right]
        have hle_one : ∀ e ∈ star, edgeIdx e = ij.1 →
            rectFormulaSize
              ((rowProj (edgeIdx e) (X ∩ blockOf f X_S u) : Finset (BitString r)) :
                Set (BitString r))
              ((rowProj (edgeIdx e) (Y ∩ blockOf f Y_S e.2) : Finset (BitString r)) :
                Set (BitString r)) ≤ 1 := by
          intro e he hidx
          refine rectFormulaSize_le_one_of_differsAt (j := ij.2) fun a ha b hb => ?_
          rcases mem_rowProj.1 (mem_coe.1 ha) with ⟨X₁, hX₁, rfl⟩
          rcases mem_rowProj.1 (mem_coe.1 hb) with ⟨Y₁, hY₁, rfl⟩
          have hrel := hq X₁ (mem_inter.1 hX₁).1 Y₁ (mem_inter.1 hY₁).1
          simp only [Protocol.run_output, strongCompRel_iff] at hrel
          rw [hidx]
          exact hrel.1
        by_cases hex : ∃ e ∈ star, edgeIdx e = ij.1
        · obtain ⟨e₀, he₀, hidx₀⟩ := hex
          rw [show xi X Y = ∑ e ∈ star, _ from rfl,
            sum_eq_single e₀
              (fun e he hne =>
                hzero_of_ne e he (fun h => hne (hedgeIdx_inj he he₀ (h.trans hidx₀.symm))))
              (fun h => absurd he₀ h)]
          exact hle_one e₀ he₀ hidx₀
        · push Not at hex
          have h0 : xi X Y = 0 := sum_eq_zero fun e he => hzero_of_ne e he (hex e he)
          omega
      · rw [not_nonempty_iff_eq_empty] at hBu
        have h0 : xi X Y = 0 := sum_eq_zero fun e _ => by
          have : rowProj (edgeIdx e) (X ∩ blockOf f X_S u) = ∅ := by rw [hBu, rowProj_empty]
          simp [this, rectFormulaSize_eq_zero_of_empty_left]
        omega
    | alice send q₀ q₁ ih₀ ih₁ =>
      intro X Y hq
      let X₀ := X.filter fun x => send x = false
      let X₁ := X.filter fun x => send x = true
      have hq₀ : StronglySeparates f q₀ (X₀ : Set _) (Y : Set _) := fun x hx y hy => by
        have hx' := mem_filter.1 (mem_coe.1 hx)
        simpa [hx'.2] using hq x hx'.1 y hy
      have hq₁ : StronglySeparates f q₁ (X₁ : Set _) (Y : Set _) := fun x hx y hy => by
        have hx' := mem_filter.1 (mem_coe.1 hx)
        simpa [hx'.2] using hq x hx'.1 y hy
      have hX_union : X = X₀ ∪ X₁ := by
        ext x; simp only [X₀, X₁, mem_union, mem_filter]
        cases send x <;> simp
      have hxi_sub : xi X Y ≤ xi X₀ Y + xi X₁ Y := by
        simp only [xi, ← sum_add_distrib]
        refine sum_le_sum fun e he => ?_
        have hset_eq :
            ((rowProj (edgeIdx e) (X ∩ blockOf f X_S u) : Finset (BitString r)) :
              Set (BitString r)) =
              ((rowProj (edgeIdx e) (X₀ ∩ blockOf f X_S u) : Finset (BitString r)) :
                Set (BitString r)) ∪
                ((rowProj (edgeIdx e) (X₁ ∩ blockOf f X_S u) : Finset (BitString r)) :
                  Set (BitString r)) := by
          rw [hX_union, union_inter_distrib_right, rowProj_union, coe_union]
        rw [hset_eq]
        exact rectFormulaSize_union_left (hproj_disj e he X₀ Y) (hproj_disj e he X₁ Y)
      calc xi X Y ≤ xi X₀ Y + xi X₁ Y := hxi_sub
        _ ≤ q₀.leafCount + q₁.leafCount := Nat.add_le_add (ih₀ X₀ Y hq₀) (ih₁ X₁ Y hq₁)
        _ = (Protocol.alice send q₀ q₁).leafCount := rfl
    | bob send q₀ q₁ ih₀ ih₁ =>
      intro X Y hq
      let Y₀ := Y.filter fun y => send y = false
      let Y₁ := Y.filter fun y => send y = true
      have hq₀ : StronglySeparates f q₀ (X : Set _) (Y₀ : Set _) := fun x hx y hy => by
        have hy' := mem_filter.1 (mem_coe.1 hy)
        simpa [hy'.2] using hq x hx y hy'.1
      have hq₁ : StronglySeparates f q₁ (X : Set _) (Y₁ : Set _) := fun x hx y hy => by
        have hy' := mem_filter.1 (mem_coe.1 hy)
        simpa [hy'.2] using hq x hx y hy'.1
      have hY_union : Y = Y₀ ∪ Y₁ := by
        ext y; simp only [Y₀, Y₁, mem_union, mem_filter]
        cases send y <;> simp
      have hxi_sub : xi X Y ≤ xi X Y₀ + xi X Y₁ := by
        simp only [xi, ← sum_add_distrib]
        refine sum_le_sum fun e he => ?_
        have hset_eq :
            ((rowProj (edgeIdx e) (Y ∩ blockOf f Y_S e.2) : Finset (BitString r)) :
              Set (BitString r)) =
              ((rowProj (edgeIdx e) (Y₀ ∩ blockOf f Y_S e.2) : Finset (BitString r)) :
                Set (BitString r)) ∪
                ((rowProj (edgeIdx e) (Y₁ ∩ blockOf f Y_S e.2) : Finset (BitString r)) :
                  Set (BitString r)) := by
          rw [hY_union, union_inter_distrib_right, rowProj_union, coe_union]
        rw [hset_eq]
        exact rectFormulaSize_union_right (hproj_disj e he X Y₀) (hproj_disj e he X Y₁)
      calc xi X Y ≤ xi X Y₀ + xi X Y₁ := hxi_sub
        _ ≤ q₀.leafCount + q₁.leafCount := Nat.add_le_add (ih₀ X Y₀ hq₀) (ih₁ X Y₁ hq₁)
        _ = (Protocol.bob send q₀ q₁).leafCount := rfl
  have hterm_ge : ∀ e ∈ star,
      approxFormulaSize (3 / 4) f ≤
        rectFormulaSize
          ((rowProj (edgeIdx e) (X_S ∩ blockOf f X_S u) : Finset (BitString r)) : Set (BitString r))
          ((rowProj (edgeIdx e) (Y_S ∩ blockOf f Y_S e.2) : Finset (BitString r))
            : Set (BitString r)) := by
    intro e he
    have hX_inter : X_S ∩ blockOf f X_S u = blockOf f X_S u :=
      inter_eq_right.2 (blockOf_subset f X_S u)
    have hY_inter : Y_S ∩ blockOf f Y_S e.2 = blockOf f Y_S e.2 :=
      inter_eq_right.2 (blockOf_subset f Y_S e.2)
    rw [hX_inter, hY_inter]
    have he1 : e.1 = u := (mem_filter.1 he).2
    have hne : e.1 (edgeIdx e) ≠ e.2 (edgeIdx e) := hedgeIdx_ne e he
    have hhv := hheavy e (mem_filter.1 he).1 (edgeIdx e) hne
    rw [he1] at hhv hne
    have hcard_sum : (3 / 4 : ℝ) * (2 ^ r : ℝ) ≤
        ((rowProj (edgeIdx e) (blockOf f X_S u)).card : ℝ) +
          ((rowProj (edgeIdx e) (blockOf f Y_S e.2)).card : ℝ) := by
      have h1 : (3 / 8 : ℝ) * (2 ^ r : ℝ) ≤
          ((rowProj (edgeIdx e) (blockOf f X_S u)).card : ℝ) := by
        simpa [isDenseProj_iff, m] using hhv.1
      have h2 : (3 / 8 : ℝ) * (2 ^ r : ℝ) ≤
          ((rowProj (edgeIdx e) (blockOf f Y_S e.2)).card : ℝ) := by
        simpa [isDenseProj_iff, m] using hhv.2
      linarith
    refine approxFormulaSize_le_rectFormulaSize (b := u (edgeIdx e)) ?_ ?_ hcard_sum
    · intro a ha
      rcases mem_rowProj.1 ha with ⟨X₀, hX₀, rfl⟩
      simpa only [rowApply_apply] using congrFun (mem_blockOf.1 hX₀).2 (edgeIdx e)
    · intro b hb
      rcases mem_rowProj.1 hb with ⟨Y₀, hY₀, rfl⟩
      have hfb : f (Y₀ (edgeIdx e)) = e.2 (edgeIdx e) := by
        simpa only [rowApply_apply] using congrFun (mem_blockOf.1 hY₀).2 (edgeIdx e)
      rw [hfb]
      cases hu : u (edgeIdx e) <;> cases hv : e.2 (edgeIdx e) <;> simp_all
  calc G_S.degLeft u * approxFormulaSize (3 / 4) f
      = ∑ _e ∈ star, approxFormulaSize (3 / 4) f := by rw [sum_const, smul_eq_mul, hstar_card]
    _ ≤ xi X_S Y_S := sum_le_sum fun e he => hterm_ge e he
    _ ≤ p.leafCount := hxi_le p X_S Y_S hp

/-- **Lemma `lemma:changing_measure` (`inverse-andreev.tex:744-798`)** (for a left vertex `u`):
If `G_S` is a heavy-edged subgraph of `hypercubeGraph (2^r)` and `u ∈ G_S.left` has degree `d`,
then any protocol strongly separating `X_S × Y_S` has at least `d * L_{3/4}(f)` leaves. -/
theorem changing_measure {r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin (2 ^ r) → BitString r))
    (G_S : BipartiteGraph (BitString (2 ^ r)) (BitString (2 ^ r)))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph (2 ^ r)))
    (hheavy : ∀ e ∈ G_S.edges, IsHeavyEdge f X_S Y_S e.1 e.2)
    (u : BitString (2 ^ r))
    {p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) × Fin r)}
    (hp : StronglySeparates f p (X_S : Set _) (Y_S : Set _)) :
    G_S.degLeft u * approxFormulaSize (3 / 4) f ≤ p.leafCount :=
  changing_measure_core f X_S Y_S G_S
    (fun _ he => hammingDist_eq_one_of_mem_hypercubeGraph_edges (hG_sub.2.2 he)) hheavy u hp

/-- Symmetric version of `changing_measure` for a right vertex `v ∈ G_S.right`. -/
theorem changing_measure_right {r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin (2 ^ r) → BitString r))
    (G_S : BipartiteGraph (BitString (2 ^ r)) (BitString (2 ^ r)))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph (2 ^ r)))
    (hheavy : ∀ e ∈ G_S.edges, IsHeavyEdge f X_S Y_S e.1 e.2)
    (v : BitString (2 ^ r))
    {p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) × Fin r)}
    (hp : StronglySeparates f p (X_S : Set _) (Y_S : Set _)) :
    G_S.degRight v * approxFormulaSize (3 / 4) f ≤ p.leafCount := by
  have hdist : ∀ e ∈ G_S.swap.edges, hammingDist e.1 e.2 = 1 := fun e he => by
    rw [hammingDist_comm]
    exact hammingDist_eq_one_of_mem_hypercubeGraph_edges
      (hG_sub.2.2 (BipartiteGraph.mem_swap_edges.1 he))
  have hheavy_swap : ∀ e ∈ G_S.swap.edges, IsHeavyEdge f Y_S X_S e.1 e.2 := fun e he =>
    (isHeavyEdge_swap f X_S Y_S e.2 e.1).2 (hheavy e.swap (BipartiteGraph.mem_swap_edges.1 he))
  have h := changing_measure_core f Y_S X_S G_S.swap hdist hheavy_swap v (stronglySeparates_swap hp)
  rwa [BipartiteGraph.swap_degLeft, protocol_leafCount_swap] at h

/-- **Lemma `lemma:base_andreev` (`inverse-andreev.tex:800-822`)**:
For any special heavy-edged subgraph `G_S` of `hypercubeGraph (2^r)` (`r ≥ 1`, `α > 0`),
any protocol strongly separating `X_S × Y_S` has at least
`ψ(G_S) * L_{3/4}(f) / (12 * α * r²)` leaves. -/
theorem base_andreev {r : ℕ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin (2 ^ r) → BitString r))
    (G_S : BipartiteGraph (BitString (2 ^ r)) (BitString (2 ^ r)))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph (2 ^ r)))
    (hheavy : ∀ e ∈ G_S.edges, IsHeavyEdge f X_S Y_S e.1 e.2)
    (hspec : IsSpecial α (2 ^ r) G_S)
    {p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) × Fin r)}
    (hp : StronglySeparates f p (X_S : Set _) (Y_S : Set _)) :
    G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) ≤
      (p.leafCount : ℝ) := by
  have hlogm : Real.logb 2 ((2 ^ r : ℕ) : ℝ) = (r : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [isSpecial_iff, hlogm] at hspec
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  have hden_pos : 0 < 12 * α * (r : ℝ) ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos G_S.edges.card with hE0 | hEpos
  · have hpsi0 : G_S.graphMeasure = 0 := by simp [BipartiteGraph.graphMeasure_eq_sq_div, hE0]
    rw [hpsi0, zero_mul, zero_div]
    exact Nat.cast_nonneg _
  have hL_ne : G_S.left.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.1 hEpos
    exact ⟨e.1, G_S.mem_left_of_mem_edges he⟩
  have hR_ne : G_S.right.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.1 hEpos
    exact ⟨e.2, G_S.mem_right_of_mem_edges he⟩
  rcases min_le_iff.1 hspec with hdL | hdR
  · obtain ⟨v, hv, hv_max⟩ := exists_max_image G_S.right (fun v => G_S.degRight v) hR_ne
    have hdeg_ge : G_S.avgDegRight ≤ (G_S.degRight v : ℝ) := by
      rw [BipartiteGraph.avgDegRight_eq_sum_degRight,
        div_le_iff₀ (Nat.cast_pos.2 (card_pos.2 hR_ne))]
      have hsum : ∑ b ∈ G_S.right, (G_S.degRight b : ℝ) ≤
          ∑ _b ∈ G_S.right, (G_S.degRight v : ℝ) :=
        sum_le_sum fun b hb => Nat.cast_le.2 (hv_max b hb)
      simpa [sum_const, nsmul_eq_mul, mul_comm] using hsum
    have hch : (G_S.degRight v : ℝ) * (approxFormulaSize (3 / 4) f : ℝ) ≤ (p.leafCount : ℝ) := by
      exact_mod_cast changing_measure_right f X_S Y_S G_S hG_sub hheavy v hp
    have hpsi_le : G_S.graphMeasure / (12 * α * (r : ℝ) ^ 2) ≤ G_S.avgDegRight := by
      rw [BipartiteGraph.graphMeasure_eq_mul, div_le_iff₀ hden_pos, mul_comm G_S.avgDegRight]
      exact mul_le_mul_of_nonneg_right hdL G_S.avgDegRight_nonneg
    calc G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2)
        = (G_S.graphMeasure / (12 * α * (r : ℝ) ^ 2)) * (approxFormulaSize (3 / 4) f : ℝ) := by
          ring
      _ ≤ G_S.avgDegRight * (approxFormulaSize (3 / 4) f : ℝ) :=
          mul_le_mul_of_nonneg_right hpsi_le (Nat.cast_nonneg _)
      _ ≤ (G_S.degRight v : ℝ) * (approxFormulaSize (3 / 4) f : ℝ) :=
          mul_le_mul_of_nonneg_right hdeg_ge (Nat.cast_nonneg _)
      _ ≤ (p.leafCount : ℝ) := hch
  · obtain ⟨u, hu, hu_max⟩ := exists_max_image G_S.left (fun u => G_S.degLeft u) hL_ne
    have hdeg_ge : G_S.avgDegLeft ≤ (G_S.degLeft u : ℝ) := by
      rw [BipartiteGraph.avgDegLeft_eq_sum_degLeft,
        div_le_iff₀ (Nat.cast_pos.2 (card_pos.2 hL_ne))]
      have hsum : ∑ a ∈ G_S.left, (G_S.degLeft a : ℝ) ≤
          ∑ _a ∈ G_S.left, (G_S.degLeft u : ℝ) :=
        sum_le_sum fun a ha => Nat.cast_le.2 (hu_max a ha)
      simpa [sum_const, nsmul_eq_mul, mul_comm] using hsum
    have hch : (G_S.degLeft u : ℝ) * (approxFormulaSize (3 / 4) f : ℝ) ≤ (p.leafCount : ℝ) := by
      exact_mod_cast changing_measure f X_S Y_S G_S hG_sub hheavy u hp
    have hpsi_le : G_S.graphMeasure / (12 * α * (r : ℝ) ^ 2) ≤ G_S.avgDegLeft := by
      rw [BipartiteGraph.graphMeasure_eq_mul, div_le_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left hdR G_S.avgDegLeft_nonneg
    calc G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2)
        = (G_S.graphMeasure / (12 * α * (r : ℝ) ^ 2)) * (approxFormulaSize (3 / 4) f : ℝ) := by
          ring
      _ ≤ G_S.avgDegLeft * (approxFormulaSize (3 / 4) f : ℝ) :=
          mul_le_mul_of_nonneg_right hpsi_le (Nat.cast_nonneg _)
      _ ≤ (G_S.degLeft u : ℝ) * (approxFormulaSize (3 / 4) f : ℝ) :=
          mul_le_mul_of_nonneg_right hdeg_ge (Nat.cast_nonneg _)
      _ ≤ (p.leafCount : ℝ) := hch

/-! ### Theorem `theorem:andreev_bound_l_k`: logarithmic-depth protocol lower bound -/

/-- At a leaf of a strongly separating protocol, every vertex of a heavy-edged hypercube
subgraph has degree at most `1`. -/
private theorem degLeft_le_one_at_leaf {r : ℕ} (f : BooleanFunction r)
    (X_S Y_S : Finset (Fin (2 ^ r) → BitString r))
    (G_S : BipartiteGraph (BitString (2 ^ r)) (BitString (2 ^ r)))
    (hG_sub : G_S.IsSubgraph (hypercubeGraph (2 ^ r)))
    (hheavy : ∀ e ∈ G_S.edges, IsHeavyEdge f X_S Y_S e.1 e.2)
    (ij : Fin (2 ^ r) × Fin r)
    (hp : StronglySeparates f (Protocol.output ij) (X_S : Set _) (Y_S : Set _))
    (u : BitString (2 ^ r)) :
    G_S.degLeft u ≤ 1 := by
  classical
  rw [BipartiteGraph.degLeft_eq_card_filter]
  refine Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => ?_
  have he₁G := (mem_filter.1 he₁).1
  have he₂G := (mem_filter.1 he₂).1
  have he₁1 : e₁.1 = u := (mem_filter.1 he₁).2
  have he₂1 : e₂.1 = u := (mem_filter.1 he₂).2
  have hdist₁ : hammingDist e₁.1 e₁.2 = 1 :=
    hammingDist_eq_one_of_mem_hypercubeGraph_edges (hG_sub.2.2 he₁G)
  have hdist₂ : hammingDist e₂.1 e₂.2 = 1 :=
    hammingDist_eq_one_of_mem_hypercubeGraph_edges (hG_sub.2.2 he₂G)
  obtain ⟨i₁, ⟨hi₁_ne, he₁_upd⟩, _⟩ := eq_update_of_hammingDist_one hdist₁
  obtain ⟨i₂, ⟨hi₂_ne, he₂_upd⟩, _⟩ := eq_update_of_hammingDist_one hdist₂
  have hm_pos : (0 : ℝ) < (2 ^ r : ℕ) := by positivity
  have hX_ne : (blockOf f X_S u).Nonempty := by
    have hdense := (hheavy e₁ he₁G i₁ hi₁_ne).1
    rw [he₁1, isDenseProj_iff] at hdense
    have hpos : 0 < (rowProj i₁ (blockOf f X_S u)).card := by
      have : (0 : ℝ) < ((rowProj i₁ (blockOf f X_S u)).card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨t, ht⟩ := card_pos.1 hpos
    obtain ⟨X₀, hX₀, _⟩ := mem_rowProj.1 ht
    exact ⟨X₀, hX₀⟩
  have hY_ne (e : BitString (2 ^ r) × BitString (2 ^ r)) (heG : e ∈ G_S.edges)
      (i : Fin (2 ^ r)) (hi : e.1 i ≠ e.2 i) : (blockOf f Y_S e.2).Nonempty := by
    have hdense := (hheavy e heG i hi).2
    rw [isDenseProj_iff] at hdense
    have hpos : 0 < (rowProj i (blockOf f Y_S e.2)).card := by
      have : (0 : ℝ) < ((rowProj i (blockOf f Y_S e.2)).card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨t, ht⟩ := card_pos.1 hpos
    obtain ⟨Y₀, hY₀, _⟩ := mem_rowProj.1 ht
    exact ⟨Y₀, hY₀⟩
  obtain ⟨X₀, hX₀⟩ := hX_ne
  obtain ⟨Y₁, hY₁⟩ := hY_ne e₁ he₁G i₁ hi₁_ne
  obtain ⟨Y₂, hY₂⟩ := hY_ne e₂ he₂G i₂ hi₂_ne
  have hrel₁ := hp X₀ (mem_blockOf.1 hX₀).1 Y₁ (mem_blockOf.1 hY₁).1
  have hrel₂ := hp X₀ (mem_blockOf.1 hX₀).1 Y₂ (mem_blockOf.1 hY₂).1
  simp only [Protocol.run_output, strongCompRel_iff] at hrel₁ hrel₂
  have hfi₁ : u ij.1 ≠ e₁.2 ij.1 := by
    have hX := congrFun (mem_blockOf.1 hX₀).2 ij.1
    have hY := congrFun (mem_blockOf.1 hY₁).2 ij.1
    simp only [rowApply_apply] at hX hY
    rw [← hX, ← hY]
    exact hrel₁.2
  have hfi₂ : u ij.1 ≠ e₂.2 ij.1 := by
    have hX := congrFun (mem_blockOf.1 hX₀).2 ij.1
    have hY := congrFun (mem_blockOf.1 hY₂).2 ij.1
    simp only [rowApply_apply] at hX hY
    rw [← hX, ← hY]
    exact hrel₂.2
  have hi₁_eq : i₁ = ij.1 := by
    by_contra hne
    have : e₁.2 ij.1 = e₁.1 ij.1 := by rw [he₁_upd, Function.update_of_ne (Ne.symm hne)]
    exact hfi₁ (he₁1 ▸ this.symm)
  have hi₂_eq : i₂ = ij.1 := by
    by_contra hne
    have : e₂.2 ij.1 = e₂.1 ij.1 := by rw [he₂_upd, Function.update_of_ne (Ne.symm hne)]
    exact hfi₂ (he₂1 ▸ this.symm)
  exact Prod.ext (he₁1.trans he₂1.symm)
    (he₁_upd.trans (by rw [he₁1, ← he₂1, hi₁_eq, ← hi₂_eq]; exact he₂_upd.symm))

/-- Inductive core for `andreev_bound_l_k`: bounds `p.leafCount` from below at any node `S`
of depth `k` with `k + p.depth ≤ α * r`. -/
private theorem andreev_bound_inductive {r : ℕ} (hr : 2 ≤ r) {α β : ℝ}
    (hα : 0 < α) (hαr : 1 ≤ 12 * α * (r : ℝ) ^ 2) (hβ_lo : (49 / 100 : ℝ) ≤ β)
    (f : BooleanFunction r)
    (p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) × Fin r)) :
    ∀ (k : ℕ) (X_S Y_S : Finset (Fin (2 ^ r) → BitString r))
      (G_S : BipartiteGraph (BitString (2 ^ r)) (BitString (2 ^ r))),
      (k : ℝ) + (p.depth : ℝ) ≤ α * (r : ℝ) →
      G_S.IsSubgraph (hypercubeGraph (2 ^ r)) →
      IsAdjusted f X_S Y_S G_S →
      (∀ u ∈ G_S.left, IsAlphaBounded β (blockOf f X_S u)) →
      (∀ v ∈ G_S.right, IsAlphaBounded β (blockOf f Y_S v)) →
      (∀ u ∈ G_S.left,
        β ^ (2 ^ r) * ((2 ^ r : ℕ) : ℝ) ^ (2 ^ r) / (2 : ℝ) ^ (k : ℝ) ≤
          ((blockOf f X_S u).card : ℝ)) →
      (∀ v ∈ G_S.right,
        β ^ (2 ^ r) * ((2 ^ r : ℕ) : ℝ) ^ (2 ^ r) / (2 : ℝ) ^ (k : ℝ) ≤
          ((blockOf f Y_S v).card : ℝ)) →
      StronglySeparates f p (X_S : Set _) (Y_S : Set _) →
      G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
        (1 - 1 / (r : ℝ)) ^ p.depth ≤ (p.leafCount : ℝ) := by
  classical
  let m := 2 ^ r
  have hm2 : 2 ≤ m := Nat.le_self_pow (by omega) 2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogm : Real.logb 2 (m : ℝ) = (r : ℝ) := by
    rw [show (m : ℝ) = (2 : ℝ) ^ r by simp [m], Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  have hfac_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).2 (by exact_mod_cast (by omega : 1 ≤ r))
    linarith
  have hfac_le_one : 1 - 1 / (r : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hden_pos : 0 < 12 * α * (r : ℝ) ^ 2 := by positivity
  induction p with
  | output ij =>
    intro k X_S Y_S G_S _ hG_sub hG_adj _ _ _ _ hp
    have hspec : IsSpecial α m G_S := by
      rw [isSpecial_iff, hlogm, min_le_iff]
      left
      refine le_trans ?_ hαr
      rcases Nat.eq_zero_or_pos G_S.left.card with hA0 | hApos
      · simp [BipartiteGraph.avgDegLeft_eq_div, hA0]
      · rw [BipartiteGraph.avgDegLeft_eq_sum_degLeft, div_le_one (Nat.cast_pos.2 hApos)]
        have hsum : ∑ u ∈ G_S.left, (G_S.degLeft u : ℝ) ≤ ∑ _u ∈ G_S.left, (1 : ℝ) :=
          sum_le_sum fun u _ => by
            exact_mod_cast degLeft_le_one_at_leaf f X_S Y_S G_S hG_sub hG_adj.1 ij hp u
        simpa [sum_const, nsmul_eq_mul] using hsum
    have hbase := base_andreev (by omega : 1 ≤ r) hα f X_S Y_S G_S hG_sub hG_adj.1 hspec hp
    simpa [Protocol.depth_output] using hbase
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro k X_S Y_S G_S hk_depth hG_sub hG_adj hbddX hbddY hsizeX hsizeY hp
    by_cases hspec : IsSpecial α m G_S
    · have hbase := base_andreev (by omega : 1 ≤ r) hα f X_S Y_S G_S hG_sub hG_adj.1 hspec hp
      have hpow_le : (1 - 1 / (r : ℝ)) ^ (Protocol.alice send p₀ p₁).depth ≤ 1 :=
        pow_le_one₀ hfac_nonneg hfac_le_one
      have hbase_nn : 0 ≤ G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) /
          (12 * α * (r : ℝ) ^ 2) :=
        div_nonneg (mul_nonneg G_S.graphMeasure_nonneg (Nat.cast_nonneg _)) hden_pos.le
      calc G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
            (1 - 1 / (r : ℝ)) ^ (Protocol.alice send p₀ p₁).depth
          ≤ G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le hbase_nn
        _ ≤ _ := by simpa only [mul_one] using hbase
    · have hk_le : (k : ℝ) ≤ α * (r : ℝ) - 1 := by
        simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one] at hk_depth
        have : (0 : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hsizeX' : ∀ u ∈ G_S.left,
          β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m - 1) ≤
            ((blockOf f X_S u).card : ℝ) := by
        intro u hu
        rw [hlogm]
        have hpow_mono : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (α * (r : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
        exact (div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by norm_num) _) hpow_mono).trans (hsizeX u hu)
      obtain ⟨G_L, G_R, hGL_sub, hGR_sub, hGL_adj, hGR_adj, hGL_half, hGR_half, hsemi⟩ :=
        semi_subadditivity_alice hm2 hα hβ_lo f X_S Y_S send G_S hG_sub hG_adj hspec hbddX hsizeX'
      let X_L := X_S.filter fun X => send X = false
      let X_R := X_S.filter fun X => send X = true
      have hp₀ : StronglySeparates f p₀ (X_L : Set _) (Y_S : Set _) := fun x hx y hy => by
        have hx' := mem_filter.1 (mem_coe.1 hx); simpa [hx'.2] using hp x hx'.1 y hy
      have hp₁ : StronglySeparates f p₁ (X_R : Set _) (Y_S : Set _) := fun x hx y hy => by
        have hx' := mem_filter.1 (mem_coe.1 hx); simpa [hx'.2] using hp x hx'.1 y hy
      have hstep_size (X_C : Finset (Fin m → BitString r))
          (G_C : BipartiteGraph (BitString m) (BitString m))
          (hGC_sub : G_C.IsSubgraph G_S) (hXC_sub : X_C ⊆ X_S)
          (hhalf : ∀ u ∈ G_C.left, (blockOf f X_S u).card ≤ 2 * (blockOf f X_C u).card) :
          (∀ u ∈ G_C.left, IsAlphaBounded β (blockOf f X_C u)) ∧
          (∀ u ∈ G_C.left,
            β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ ((blockOf f X_C u).card : ℝ)) ∧
          (∀ v ∈ G_C.right,
            β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ ((blockOf f Y_S v).card : ℝ)) := by
        refine ⟨fun u hu i => ?_, fun u hu => ?_, fun v hv => ?_⟩
        · have hle : ((rowProj i (blockOf f X_C u)).card : ℝ) ≤
              ((rowProj i (blockOf f X_S u)).card : ℝ) := by
            exact_mod_cast card_le_card (rowProj_mono i (blockOf_mono f hXC_sub u))
          exact hle.trans (hbddX u (hGC_sub.1 hu) i)
        · have hS := hsizeX u (hGC_sub.1 hu)
          have h2 : ((blockOf f X_S u).card : ℝ) ≤ 2 * ((blockOf f X_C u).card : ℝ) := by
            exact_mod_cast hhalf u hu
          have hpow : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) * 2 := by
            rw [Nat.cast_add, Nat.cast_one, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          rw [hpow, ← div_div]
          linarith
        · have hS := hsizeY v (hGC_sub.2.1 hv)
          have hpow : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp)
          exact (div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (by norm_num) _) hpow).trans hS
      have hL_st := hstep_size X_L G_L hGL_sub (filter_subset _ _) hGL_half
      have hR_st := hstep_size X_R G_R hGR_sub (filter_subset _ _) hGR_half
      have hd₀ : ((k + 1 : ℕ) : ℝ) + (p₀.depth : ℝ) ≤ α * (r : ℝ) := by
        simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one] at hk_depth ⊢
        have : (p₀.depth : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
          exact_mod_cast le_max_left p₀.depth p₁.depth
        linarith
      have hd₁ : ((k + 1 : ℕ) : ℝ) + (p₁.depth : ℝ) ≤ α * (r : ℝ) := by
        simp only [Protocol.depth_alice, Nat.cast_add, Nat.cast_one] at hk_depth ⊢
        have : (p₁.depth : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
          exact_mod_cast le_max_right p₀.depth p₁.depth
        linarith
      have hrec₀ := ih₀ (k + 1) X_L Y_S G_L hd₀ (hGL_sub.trans hG_sub) hGL_adj
        hL_st.1 (fun v hv => hbddY v (hGL_sub.2.1 hv)) hL_st.2.1 hL_st.2.2 hp₀
      have hrec₁ := ih₁ (k + 1) X_R Y_S G_R hd₁ (hGR_sub.trans hG_sub) hGR_adj
        hR_st.1 (fun v hv => hbddY v (hGR_sub.2.1 hv)) hR_st.2.1 hR_st.2.2 hp₁
      have hpow₀ : (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth ≤ (1 - 1 / (r : ℝ)) ^ p₀.depth :=
        pow_le_pow_of_le_one hfac_nonneg hfac_le_one (le_max_left _ _)
      have hpow₁ : (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth ≤ (1 - 1 / (r : ℝ)) ^ p₁.depth :=
        pow_le_pow_of_le_one hfac_nonneg hfac_le_one (le_max_right _ _)
      rw [hlogm] at hsemi
      simp only [Protocol.depth_alice, Protocol.leafCount_alice, Nat.cast_add, pow_succ]
      calc G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
            ((1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth * (1 - 1 / (r : ℝ)))
          = (G_S.graphMeasure * (1 - 1 / (r : ℝ))) * (approxFormulaSize (3 / 4) f : ℝ) /
              (12 * α * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth := by ring
        _ ≤ (G_L.graphMeasure + G_R.graphMeasure) * (approxFormulaSize (3 / 4) f : ℝ) /
              (12 * α * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth := by
            gcongr
        _ = G_L.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth +
            G_R.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth := by ring
        _ ≤ G_L.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ p₀.depth +
            G_R.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ p₁.depth := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left hpow₀
                (div_nonneg (mul_nonneg G_L.graphMeasure_nonneg (Nat.cast_nonneg _)) hden_pos.le)
            · exact mul_le_mul_of_nonneg_left hpow₁
                (div_nonneg (mul_nonneg G_R.graphMeasure_nonneg (Nat.cast_nonneg _)) hden_pos.le)
        _ ≤ (p₀.leafCount : ℝ) + (p₁.leafCount : ℝ) := add_le_add hrec₀ hrec₁
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro k X_S Y_S G_S hk_depth hG_sub hG_adj hbddX hbddY hsizeX hsizeY hp
    by_cases hspec : IsSpecial α m G_S
    · have hbase := base_andreev (by omega : 1 ≤ r) hα f X_S Y_S G_S hG_sub hG_adj.1 hspec hp
      have hpow_le : (1 - 1 / (r : ℝ)) ^ (Protocol.bob send p₀ p₁).depth ≤ 1 :=
        pow_le_one₀ hfac_nonneg hfac_le_one
      have hbase_nn : 0 ≤ G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) /
          (12 * α * (r : ℝ) ^ 2) :=
        div_nonneg (mul_nonneg G_S.graphMeasure_nonneg (Nat.cast_nonneg _)) hden_pos.le
      calc G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
            (1 - 1 / (r : ℝ)) ^ (Protocol.bob send p₀ p₁).depth
          ≤ G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le hbase_nn
        _ ≤ _ := by simpa only [mul_one] using hbase
    · have hk_le : (k : ℝ) ≤ α * (r : ℝ) - 1 := by
        simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one] at hk_depth
        have : (0 : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hsizeY' : ∀ v ∈ G_S.right,
          β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (α * Real.logb 2 m - 1) ≤
            ((blockOf f Y_S v).card : ℝ) := by
        intro v hv
        rw [hlogm]
        have hpow_mono : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (α * (r : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
        exact (div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos (by norm_num) _) hpow_mono).trans (hsizeY v hv)
      obtain ⟨G_L, G_R, hGL_sub, hGR_sub, hGL_adj, hGR_adj, hGL_half, hGR_half, hsemi⟩ :=
        semi_subadditivity_bob hm2 hα hβ_lo f X_S Y_S send G_S hG_sub hG_adj hspec hbddY hsizeY'
      let Y_L := Y_S.filter fun Y => send Y = false
      let Y_R := Y_S.filter fun Y => send Y = true
      have hp₀ : StronglySeparates f p₀ (X_S : Set _) (Y_L : Set _) := fun x hx y hy => by
        have hy' := mem_filter.1 (mem_coe.1 hy); simpa [hy'.2] using hp x hx y hy'.1
      have hp₁ : StronglySeparates f p₁ (X_S : Set _) (Y_R : Set _) := fun x hx y hy => by
        have hy' := mem_filter.1 (mem_coe.1 hy); simpa [hy'.2] using hp x hx y hy'.1
      have hstep_size (Y_C : Finset (Fin m → BitString r))
          (G_C : BipartiteGraph (BitString m) (BitString m))
          (hGC_sub : G_C.IsSubgraph G_S) (hYC_sub : Y_C ⊆ Y_S)
          (hhalf : ∀ v ∈ G_C.right, (blockOf f Y_S v).card ≤ 2 * (blockOf f Y_C v).card) :
          (∀ v ∈ G_C.right, IsAlphaBounded β (blockOf f Y_C v)) ∧
          (∀ u ∈ G_C.left,
            β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ ((blockOf f X_S u).card : ℝ)) ∧
          (∀ v ∈ G_C.right,
            β ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) ≤ ((blockOf f Y_C v).card : ℝ)) := by
        refine ⟨fun v hv i => ?_, fun u hu => ?_, fun v hv => ?_⟩
        · have hle : ((rowProj i (blockOf f Y_C v)).card : ℝ) ≤
              ((rowProj i (blockOf f Y_S v)).card : ℝ) := by
            exact_mod_cast card_le_card (rowProj_mono i (blockOf_mono f hYC_sub v))
          exact hle.trans (hbddY v (hGC_sub.2.1 hv) i)
        · have hS := hsizeX u (hGC_sub.1 hu)
          have hpow : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simp)
          exact (div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (by norm_num) _) hpow).trans hS
        · have hS := hsizeY v (hGC_sub.2.1 hv)
          have h2 : ((blockOf f Y_S v).card : ℝ) ≤ 2 * ((blockOf f Y_C v).card : ℝ) := by
            exact_mod_cast hhalf v hv
          have hpow : (2 : ℝ) ^ ((k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) * 2 := by
            rw [Nat.cast_add, Nat.cast_one, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
          rw [hpow, ← div_div]
          linarith
      have hL_st := hstep_size Y_L G_L hGL_sub (filter_subset _ _) hGL_half
      have hR_st := hstep_size Y_R G_R hGR_sub (filter_subset _ _) hGR_half
      have hd₀ : ((k + 1 : ℕ) : ℝ) + (p₀.depth : ℝ) ≤ α * (r : ℝ) := by
        simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one] at hk_depth ⊢
        have : (p₀.depth : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
          exact_mod_cast le_max_left p₀.depth p₁.depth
        linarith
      have hd₁ : ((k + 1 : ℕ) : ℝ) + (p₁.depth : ℝ) ≤ α * (r : ℝ) := by
        simp only [Protocol.depth_bob, Nat.cast_add, Nat.cast_one] at hk_depth ⊢
        have : (p₁.depth : ℝ) ≤ ((max p₀.depth p₁.depth : ℕ) : ℝ) := by
          exact_mod_cast le_max_right p₀.depth p₁.depth
        linarith
      have hrec₀ := ih₀ (k + 1) X_S Y_L G_L hd₀ (hGL_sub.trans hG_sub) hGL_adj
        (fun u hu => hbddX u (hGL_sub.1 hu)) hL_st.1 hL_st.2.1 hL_st.2.2 hp₀
      have hrec₁ := ih₁ (k + 1) X_S Y_R G_R hd₁ (hGR_sub.trans hG_sub) hGR_adj
        (fun u hu => hbddX u (hGR_sub.1 hu)) hR_st.1 hR_st.2.1 hR_st.2.2 hp₁
      have hpow₀ : (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth ≤ (1 - 1 / (r : ℝ)) ^ p₀.depth :=
        pow_le_pow_of_le_one hfac_nonneg hfac_le_one (le_max_left _ _)
      have hpow₁ : (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth ≤ (1 - 1 / (r : ℝ)) ^ p₁.depth :=
        pow_le_pow_of_le_one hfac_nonneg hfac_le_one (le_max_right _ _)
      rw [hlogm] at hsemi
      simp only [Protocol.depth_bob, Protocol.leafCount_bob, Nat.cast_add, pow_succ]
      calc G_S.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
            ((1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth * (1 - 1 / (r : ℝ)))
          = (G_S.graphMeasure * (1 - 1 / (r : ℝ))) * (approxFormulaSize (3 / 4) f : ℝ) /
              (12 * α * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth := by ring
        _ ≤ (G_L.graphMeasure + G_R.graphMeasure) * (approxFormulaSize (3 / 4) f : ℝ) /
              (12 * α * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth := by
            gcongr
        _ = G_L.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth +
            G_R.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ max p₀.depth p₁.depth := by ring
        _ ≤ G_L.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ p₀.depth +
            G_R.graphMeasure * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ p₁.depth := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left hpow₀
                (div_nonneg (mul_nonneg G_L.graphMeasure_nonneg (Nat.cast_nonneg _)) hden_pos.le)
            · exact mul_le_mul_of_nonneg_left hpow₁
                (div_nonneg (mul_nonneg G_R.graphMeasure_nonneg (Nat.cast_nonneg _)) hden_pos.le)
        _ ≤ (p₀.leafCount : ℝ) + (p₁.leafCount : ℝ) := add_le_add hrec₀ hrec₁

/-- **Theorem `theorem:andreev_bound_l_k` (`inverse-andreev.tex:827-847`)**:
For any `r ≥ 2` (`m = 2^r`), `α > 0` with `12 * α * r² ≥ 1`, any `0.49`-balanced `f ∈ B_r`,
and any protocol `p` of depth at most `α * r = α * log₂ m` solving `KW_{XOR_m} ⊛ KW_f`,
`p.leafCount ≥ (m² * L_{3/4}(f) / (12 * α * r²)) * (1 - 1 / r)^(α * r)`. -/
theorem andreev_bound_l_k {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα : 0 < α) (hαr : 1 ≤ 12 * α * (r : ℝ) ^ 2)
    {f : BooleanFunction r} (hf : IsAlphaBalanced (49 / 100) f)
    {p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) × Fin r)}
    (hp : SolvesStrongKW (parity (2 ^ r)) f p)
    (hdepth : (p.depth : ℝ) ≤ α * (r : ℝ)) :
    ((2 ^ r : ℕ) : ℝ) ^ 2 * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
      (1 - 1 / (r : ℝ)) ^ (α * (r : ℝ)) ≤ (p.leafCount : ℝ) := by
  classical
  let m := 2 ^ r
  obtain ⟨s, X₀, Y₀, hs_lo, h2s, hs_pos, hcardX₀, hcardY₀, hX₀, hY₀⟩ :=
    exists_balanced_subsets (by omega : 1 ≤ r) hf
  have hprops := block_graph_properties hs_pos f X₀ Y₀ hX₀ hY₀ hcardX₀ hcardY₀
  obtain ⟨hdegL, hdegR, hpsi, hblock⟩ := hprops
  let X_T := rootX f X₀ Y₀ m
  let Y_T := rootY f X₀ Y₀ m
  have hp_sub : StronglySeparates f p (X_T : Set _) (Y_T : Set _) :=
    hp.mono (fun X hX => (mem_rootX.1 (mem_coe.1 hX)).2)
      (fun Y hY => (mem_rootY.1 (mem_coe.1 hY)).2)
  set β : ℝ := (s : ℝ) / (m : ℝ)
  have hm_eq : (m : ℝ) = (2 ^ r : ℝ) := by simp [m]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hβ_lo : (49 / 100 : ℝ) ≤ β := by
    rw [le_div_iff₀ hm_pos, hm_eq]; exact hs_lo
  have hβm : β * (m : ℝ) = (s : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
  have hblockX_eq (u : BitString m) (hu : u ∈ (hypercubeGraph m).left) :
      blockOf f X_T u = (rootMatrices X₀ Y₀ m).filter fun X => rowApply f X = u :=
    blockOf_rootX_eq f X₀ Y₀ hu
  have hblockY_eq (v : BitString m) (hv : v ∈ (hypercubeGraph m).right) :
      blockOf f Y_T v = (rootMatrices X₀ Y₀ m).filter fun Y => rowApply f Y = v :=
    blockOf_rootY_eq f X₀ Y₀ hv
  have hGT_adj : IsAdjusted f X_T Y_T (hypercubeGraph m) := by
    refine ⟨fun e he i _ => ?_, fun u hu => ?_, fun v hv => ?_⟩
    · have hu := (hypercubeGraph m).mem_left_of_mem_edges he
      have hv := (hypercubeGraph m).mem_right_of_mem_edges he
      rw [hblockX_eq e.1 hu, hblockY_eq e.2 hv]
      have h1 := (hblock e.1).1 i
      have h2 := (hblock e.2).1 i
      exact ⟨by rw [isDenseProj_iff, h1, hm_eq]; linarith,
        by rw [isDenseProj_iff, h2, hm_eq]; linarith⟩
    · have hA_ne : ((hypercubeGraph m).left.card : ℝ) ≠ 0 := by
        have hleft : (hypercubeGraph m).left = univ.filter fun u : BitString m => parity m u =
          true := by
          ext u; simp [mem_hypercubeGraph_left]
        rw [hleft, card_filter_parity_eq_true (Nat.one_le_pow r 2 (by norm_num))]
        positivity
      have havg : (hypercubeGraph m).avgDegLeft = (m : ℝ) := by
        rw [BipartiteGraph.avgDegLeft_eq_sum_degLeft,
          sum_congr rfl (fun a ha => by rw [hdegL a ha]), sum_const, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hA_ne]
      rw [havg, hdegL u hu]; linarith
    · have hB_ne : ((hypercubeGraph m).right.card : ℝ) ≠ 0 := by
        have hright : (hypercubeGraph m).right = univ.filter fun v : BitString m => parity m v =
          false := by
          ext v; simp [mem_hypercubeGraph_right]
        rw [hright, card_filter_parity_eq_false (Nat.one_le_pow r 2 (by norm_num))]
        positivity
      have havg : (hypercubeGraph m).avgDegRight = (m : ℝ) := by
        rw [BipartiteGraph.avgDegRight_eq_sum_degRight,
          sum_congr rfl (fun b hb => by rw [hdegR b hb]), sum_const, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hB_ne]
      rw [havg, hdegR v hv]; linarith
  have hbound := andreev_bound_inductive hr hα hαr hβ_lo f p 0 X_T Y_T (hypercubeGraph m)
    (by simpa using hdepth) (BipartiteGraph.IsSubgraph.refl _) hGT_adj
    (fun u hu i => by rw [hblockX_eq u hu, (hblock u).1 i, hβm])
    (fun v hv i => by rw [hblockY_eq v hv, (hblock v).1 i, hβm])
    (fun u hu => by
      rw [hblockX_eq u hu, (hblock u).2.1, Nat.cast_zero, Real.rpow_zero, div_one,
        ← mul_pow, hβm, Nat.cast_pow])
    (fun v hv => by
      rw [hblockY_eq v hv, (hblock v).2.1, Nat.cast_zero, Real.rpow_zero, div_one,
        ← mul_pow, hβm, Nat.cast_pow])
    hp_sub
  rw [hpsi] at hbound
  have hfac_pos : 0 < 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    linarith
  have hfac_le1 : 1 - 1 / (r : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hpow_le : (1 - 1 / (r : ℝ)) ^ (α * (r : ℝ)) ≤ (1 - 1 / (r : ℝ)) ^ p.depth := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hfac_pos hfac_le1 hdepth
  calc ((2 ^ r : ℕ) : ℝ) ^ 2 * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
        (1 - 1 / (r : ℝ)) ^ (α * (r : ℝ))
      ≤ ((2 ^ r : ℕ) : ℝ) ^ 2 * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
          (1 - 1 / (r : ℝ)) ^ p.depth :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (p.leafCount : ℝ) := hbound

end Papers.arxiv_2410_10189
