module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.TreeComparison

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Pearl's Minimax Tree Threshold (`\eqref{Pearl}`)

Formalizes Pearl's classical threshold theorem (`minmax.tex` §1.1, `\eqref{Pearl}`) for the
binary-tree min-max game ${\rm AB}_n(p)$ (`gameAB n`, $G_{2n}(\mathbb{T} \ltimes \mathbb{T})$):

1. **Exact two-step recurrence** (`probAB_zero`, `probAB_succ`): splitting $\partial G_{2(n+1)}$
   at depth $2$ into four independent height-$2n$ subgames yields $P^{\rm AB}_0(p) = p$ and
   $$P^{\rm AB}_{n+1}(p) = \bigl(1 - (1 - P^{\rm AB}_n(p))^2\bigr)^2.$$
2. **Critical threshold and limit law** (`pearlCrit`, `probAB_tendsto_zero_of_lt`,
   `probAB_eq_pearlCrit`, `probAB_tendsto_one_of_gt`): at $p^{\rm AB}_{\rm c} =
   \frac{1}{2}(3 - \sqrt{5})$, $P^{\rm AB}_n(p) \to 0$ for $p < p^{\rm AB}_{\rm c}$,
   $P^{\rm AB}_n(p^{\rm AB}_{\rm c}) = p^{\rm AB}_{\rm c}$, and $P^{\rm AB}_n(p) \to 1$ for
   $p > p^{\rm AB}_{\rm c}$.

## Main declarations

- `Papers.arxiv_2409_02660.pearlCrit`: critical value $p^{\rm AB}_{\rm c} =
  \frac{1}{2}(3 - \sqrt{5})$.
- `Papers.arxiv_2409_02660.probAB_zero`, `Papers.arxiv_2409_02660.probAB_succ`: exact
  recurrence for $P^{\rm AB}_n(p)$.
- `Papers.arxiv_2409_02660.probAB_tendsto_zero_of_lt`,
  `Papers.arxiv_2409_02660.probAB_eq_pearlCrit`,
  `Papers.arxiv_2409_02660.probAB_tendsto_one_of_gt`: Pearl's threshold law (`\eqref{Pearl}`).

## Source correspondence

- `minmax.tex` §1.1 (`\eqref{Pearl}`, L354–362).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open ProbabilityTheory Filter
open scoped Topology

/-- Critical probability $p^{\rm AB}_{\rm c} := \frac{1}{2}(3 - \sqrt{5}) \approx 0.382$
(`\eqref{Pearl}`). -/
def pearlCrit : ℝ := (3 - Real.sqrt 5) / 2

lemma pearlCrit_def : pearlCrit = (3 - Real.sqrt 5) / 2 := rfl

lemma pearlCrit_pos : 0 < pearlCrit := by
  have h5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [pearlCrit_def]; linarith

lemma pearlCrit_lt_one : pearlCrit < 1 := by
  have h1 : 1 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [pearlCrit_def]; linarith

lemma pearlCrit_sq_eq : (1 - (1 - pearlCrit) ^ 2) ^ 2 = pearlCrit := by
  rw [pearlCrit_def]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

private def pearlPoly (q : ℝ) : ℝ := (1 - (1 - q) ^ 2) ^ 2

private lemma pearlPoly_eq_factor (q : ℝ) :
    pearlPoly q - q = q * (q - 1) * (q ^ 2 - 3 * q + 1) := by
  dsimp [pearlPoly]; ring

private lemma pearlPoly_mono_Icc : MonotoneOn pearlPoly (Set.Icc 0 1) := by
  intro x hx y hy hxy
  dsimp [pearlPoly]
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1 : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - (1 - x) ^ 2 := by nlinarith [hx.1, hx.2]
  have h3 : 1 - (1 - x) ^ 2 ≤ 1 - (1 - y) ^ 2 := by linarith
  nlinarith

private lemma pearlPoly_mem_Icc {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    pearlPoly q ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [pearlPoly]
  have h1 : 0 ≤ 1 - (1 - q) ^ 2 := by nlinarith [hq.1, hq.2]
  have h2 : 1 - (1 - q) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - q)]
  exact ⟨sq_nonneg _, by nlinarith⟩

private lemma quad_factor_pearl (q : ℝ) :
    q ^ 2 - 3 * q + 1 = (q - pearlCrit) * (q - (3 + Real.sqrt 5) / 2) := by
  rw [pearlCrit_def]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show (q - (3 - Real.sqrt 5) / 2) * (q - (3 + Real.sqrt 5) / 2) =
    q ^ 2 - 3 * q + (9 - Real.sqrt 5 ^ 2) / 4 by ring, hsq]

private lemma list_eq_head_cons_tail {α : Type*} {l : List α} {n : ℕ} (h : l.length = n + 1) :
    ∃ (c : α) (t : List α), t.length = n ∧ l = c :: t := by
  cases l with
  | nil => simp at h
  | cons c t => exact ⟨c, t, by simpa using h, rfl⟩

private def gameABSplitEquiv (n : ℕ) :
    (gameAB (n + 1)).boundary ≃ (Fin 2 × Fin 2) × (gameAB n).boundary where
  toFun v :=
    let q := gameABBoundaryEquiv (n + 1) v
    have h1 : q.1.1 ≠ [] := List.ne_nil_of_length_eq_add_one q.1.2
    have h2 : q.2.1 ≠ [] := List.ne_nil_of_length_eq_add_one q.2.2
    ((q.1.1.head h1, q.2.1.head h2),
      (gameABBoundaryEquiv n).symm
        (⟨q.1.1.tail, by
            have := q.1.2
            simp only [binTreeGraph_depth] at this ⊢
            rw [List.length_tail, this]
            omega⟩,
         ⟨q.2.1.tail, by
            have := q.2.2
            simp only [binTreeGraph_depth] at this ⊢
            rw [List.length_tail, this]
            omega⟩))
  invFun p :=
    let q := gameABBoundaryEquiv n p.2
    (gameABBoundaryEquiv (n + 1)).symm
      (⟨p.1.1 :: q.1.1, by have := q.1.2; simp only [binTreeGraph_depth] at *; simp [this]⟩,
       ⟨p.1.2 :: q.2.1, by have := q.2.2; simp only [binTreeGraph_depth] at *; simp [this]⟩)
  left_inv v := by
    dsimp only
    apply (gameABBoundaryEquiv (n + 1)).injective
    apply Prod.ext <;> apply Subtype.ext <;> simp
  right_inv p := by
    rcases p with ⟨⟨c1, c2⟩, w⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · exact (gameABBoundaryEquiv n).symm_apply_apply w

private def prefixTreeVert (n : ℕ) (c1 c2 : Fin 2) (v : treeTree.LeDepth (2 * n)) :
    treeTree.LeDepth (2 * (n + 1)) :=
  let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
    ⟨(c1 :: v.1.1.1, c2 :: v.1.1.2), by
      have hV := v.1.2
      simp only [binTreeGraph_depth, List.length_cons] at hV ⊢
      omega⟩
  have hLe : treeTree.depth vert ≤ 2 * (n + 1) := by
    have hD := v.2
    rw [treeTree_depth] at hD ⊢
    dsimp only [vert]
    simp only [List.length_cons]
    omega
  ⟨vert, hLe⟩

private lemma prefixTreeVert_depth (n : ℕ) (c1 c2 : Fin 2) (v : treeTree.LeDepth (2 * n)) :
    treeTree.depth (prefixTreeVert n c1 c2 v).1 = treeTree.depth v.1 + 2 := by
  rw [treeTree_depth, treeTree_depth]
  dsimp only [prefixTreeVert]
  simp only [List.length_cons]
  omega

private lemma evalExtend_prefixTreeVert (n : ℕ) (c1 c2 : Fin 2)
    (x : (gameAB (n + 1)).boundary → Bool) :
    ∀ (k : ℕ) (v : treeTree.LeDepth (2 * n)), 2 * n - treeTree.depth v.1 = k →
      (gameAB (n + 1)).evalExtend x (prefixTreeVert n c1 c2 v) =
        (gameAB n).evalExtend (fun w ↦ x ((gameABSplitEquiv n).symm ((c1, c2), w))) v := by
  intro k
  induction k with
  | zero =>
    intro v hk
    have hvDepth : treeTree.depth v.1 = 2 * n := by have := v.2; omega
    have hvB : v ∈ (gameAB n).boundary :=
      (treeTree.mem_boundary_truncateGraph_iff (2 * n) v).mpr hvDepth
    have hv'B : prefixTreeVert n c1 c2 v ∈ (gameAB (n + 1)).boundary := by
      rw [gameAB_def, treeTree.mem_boundary_truncateGraph_iff, prefixTreeVert_depth, hvDepth]
      omega
    rw [(gameAB (n + 1)).evalExtend_boundary x hv'B, (gameAB n).evalExtend_boundary _ hvB]
    rfl
  | succ r ih =>
    intro v hk
    have hvLt : treeTree.depth v.1 < 2 * n := by omega
    have hvNotB : v ∉ (gameAB n).boundary := by
      rw [gameAB_def, treeTree.mem_boundary_truncateGraph_iff]; omega
    have hvInt := (GameGraph.not_mem_boundary_iff_mem_interior (gameAB n)).mp hvNotB
    have hv'Depth : treeTree.depth (prefixTreeVert n c1 c2 v).1 = treeTree.depth v.1 + 2 :=
      prefixTreeVert_depth n c1 c2 v
    have hv'NotB : prefixTreeVert n c1 c2 v ∉ (gameAB (n + 1)).boundary := by
      rw [gameAB_def, treeTree.mem_boundary_truncateGraph_iff, hv'Depth]; omega
    have hv'Int := (GameGraph.not_mem_boundary_iff_mem_interior (gameAB (n + 1))).mp hv'NotB
    have hTurn : (gameAB (n + 1)).turn (prefixTreeVert n c1 c2 v) = (gameAB n).turn v := by
      rw [gameAB_def, gameAB_def, DecisionGraph.truncateGraph_turn,
        DecisionGraph.truncateGraph_turn, hv'Depth]
      simp [Nat.add_mod]
    have hAdjFwd : ∀ w : treeTree.LeDepth (2 * n),
        (gameAB n).graph.Adj v w →
          (gameAB (n + 1)).graph.Adj (prefixTreeVert n c1 c2 v) (prefixTreeVert n c1 c2 w) := by
      intro w hvw
      have hvw' : treeTree.graph.Adj v.1 w.1 := hvw
      rcases hvw' with ⟨hEq, ⟨c, hc⟩, hb⟩ | ⟨hS, ha, ⟨c, hc⟩⟩
      · refine Or.inl ⟨?_, ⟨c, ?_⟩, ?_⟩
        · simp only [binTreeGraph_depth] at hEq ⊢
          change (c1 :: v.1.1.1).length = (c2 :: v.1.1.2).length
          simp [hEq]
        · change c1 :: w.1.1.1 = c1 :: v.1.1.1 ++ [c]
          rw [hc, List.cons_append]
        · exact congrArg (c2 :: ·) hb
      · refine Or.inr ⟨?_, ?_, ⟨c, ?_⟩⟩
        · simp only [binTreeGraph_depth] at hS
          change (c1 :: v.1.1.1).length = (c2 :: v.1.1.2).length + 1
          simp [hS]
        · exact congrArg (c1 :: ·) ha
        · change c2 :: w.1.1.2 = c2 :: v.1.1.2 ++ [c]
          rw [hc, List.cons_append]
    have hAdjBwd : ∀ w' : treeTree.LeDepth (2 * (n + 1)),
        (gameAB (n + 1)).graph.Adj (prefixTreeVert n c1 c2 v) w' →
          ∃ w : treeTree.LeDepth (2 * n),
            (gameAB n).graph.Adj v w ∧ prefixTreeVert n c1 c2 w = w' := by
      intro w' hvw'
      have hvw'' : treeTree.graph.Adj (prefixTreeVert n c1 c2 v).1 w'.1 := hvw'
      rcases hvw'' with ⟨hEq, ⟨c, hc⟩, hb⟩ | ⟨hS, ha, ⟨c, hc⟩⟩
      · simp only [prefixTreeVert, binTreeGraph_depth, List.length_cons] at hEq hc hb
        let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
          ⟨(v.1.1.1 ++ [c], v.1.1.2),
            Or.inr (by simp [show v.1.1.1.length = v.1.1.2.length by omega])⟩
        have hLe : treeTree.depth vert ≤ 2 * n := by
          rw [treeTree_depth] at hvLt ⊢
          dsimp only [vert]
          simp only [List.length_append, List.length_singleton]
          omega
        refine ⟨⟨vert, hLe⟩, Or.inl ⟨by simp; omega, ⟨c, rfl⟩, rfl⟩,
          Subtype.ext (Subtype.ext (Prod.ext ?_ hb))⟩
        change c1 :: (v.1.1.1 ++ [c]) = w'.1.1.1
        rw [hc, List.cons_append]
      · simp only [prefixTreeVert, binTreeGraph_depth, List.length_cons] at hS ha hc
        let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
          ⟨(v.1.1.1, v.1.1.2 ++ [c]), Or.inl (by simp; omega)⟩
        have hLe : treeTree.depth vert ≤ 2 * n := by
          rw [treeTree_depth] at hvLt ⊢
          dsimp only [vert]
          simp only [List.length_append, List.length_singleton]
          omega
        refine ⟨⟨vert, hLe⟩, Or.inr ⟨by simp; omega, rfl, ⟨c, rfl⟩⟩,
          Subtype.ext (Subtype.ext (Prod.ext ha ?_))⟩
        change c2 :: (v.1.1.2 ++ [c]) = w'.1.1.2
        rw [hc, List.cons_append]
    by_cases hPar : treeTree.depth v.1 % 2 = 0
    · have ht : (gameAB n).turn v = .alice := by
        rw [gameAB_def, DecisionGraph.truncateGraph_turn,
          ite_eq_left_iff.mpr (fun h ↦ absurd hPar h)]
      have ht' : (gameAB (n + 1)).turn (prefixTreeVert n c1 c2 v) = .alice := hTurn.trans ht
      rw [Bool.eq_iff_iff, (gameAB (n + 1)).evalExtend_alice_eq_true_iff x hv'Int ht',
        (gameAB n).evalExtend_alice_eq_true_iff _ hvInt ht]
      constructor
      · intro hAll w hvw
        have hStep := hAll _ (hAdjFwd w hvw)
        have hAdj : treeTree.graph.Adj v.1 w.1 := hvw
        have hwD : 2 * n - treeTree.depth w.1 = r := by
          have := instIsDecisionGraphTreeTree.depth_adj hAdj; omega
        rwa [ih w hwD] at hStep
      · intro hAll w' hvw'
        obtain ⟨w, hvw, rfl⟩ := hAdjBwd w' hvw'
        have hStep := hAll w hvw
        have hAdj : treeTree.graph.Adj v.1 w.1 := hvw
        have hwD : 2 * n - treeTree.depth w.1 = r := by
          have := instIsDecisionGraphTreeTree.depth_adj hAdj; omega
        rwa [← ih w hwD] at hStep
    · have ht : (gameAB n).turn v = .bob := by
        rw [gameAB_def, DecisionGraph.truncateGraph_turn,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hPar)]
      have ht' : (gameAB (n + 1)).turn (prefixTreeVert n c1 c2 v) = .bob := hTurn.trans ht
      rw [Bool.eq_iff_iff, (gameAB (n + 1)).evalExtend_bob_eq_true_iff x hv'Int ht',
        (gameAB n).evalExtend_bob_eq_true_iff _ hvInt ht]
      constructor
      · rintro ⟨w', hvw', hw'T⟩
        obtain ⟨w, hvw, rfl⟩ := hAdjBwd w' hvw'
        refine ⟨w, hvw, ?_⟩
        have hAdj : treeTree.graph.Adj v.1 w.1 := hvw
        have hwD : 2 * n - treeTree.depth w.1 = r := by
          have := instIsDecisionGraphTreeTree.depth_adj hAdj; omega
        rwa [← ih w hwD]
      · rintro ⟨w, hvw, hwT⟩
        refine ⟨prefixTreeVert n c1 c2 w, hAdjFwd w hvw, ?_⟩
        have hAdj : treeTree.graph.Adj v.1 w.1 := hvw
        have hwD : 2 * n - treeTree.depth w.1 = r := by
          have := instIsDecisionGraphTreeTree.depth_adj hAdj; omega
        rwa [ih w hwD]

private lemma booleanFn_gameAB_succ (n : ℕ) (x : (gameAB (n + 1)).boundary → Bool) :
    (gameAB (n + 1)).booleanFn x =
      (((gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((0, 0), w))) ||
          (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((0, 1), w)))) &&
        ((gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((1, 0), w))) ||
          (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((1, 1), w))))) := by
  have hSub : ∀ c1 c2 : Fin 2,
      (gameAB (n + 1)).evalExtend x (prefixTreeVert n c1 c2 (gameAB n).root) =
        (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((c1, c2), w))) :=
    fun c1 c2 ↦ evalExtend_prefixTreeVert n c1 c2 x (2 * n) (gameAB n).root (by simp [gameAB_def])
  let v1 (c1 : Fin 2) : treeTree.LeDepth (2 * (n + 1)) :=
    let vert : DecisionGraph.LtimesVert binTreeGraph binTreeGraph :=
      ⟨([c1], []), Or.inr (by simp)⟩
    have hLe : treeTree.depth vert ≤ 2 * (n + 1) := by
      rw [treeTree_depth]; dsimp only [vert]; simp; omega
    ⟨vert, hLe⟩
  have hv1Depth (c1 : Fin 2) : treeTree.depth (v1 c1).1 = 1 := by
    rw [treeTree_depth]; dsimp only [v1]; simp
  have hv1Int (c1 : Fin 2) : v1 c1 ∈ (gameAB (n + 1)).interior := by
    rw [← GameGraph.not_mem_boundary_iff_mem_interior, gameAB_def,
      treeTree.mem_boundary_truncateGraph_iff, hv1Depth]
    omega
  have hv1Turn (c1 : Fin 2) : (gameAB (n + 1)).turn (v1 c1) = .bob := by
    rw [gameAB_def, DecisionGraph.truncateGraph_turn, hv1Depth]
    simp
  have hv1Eval (c1 : Fin 2) : (gameAB (n + 1)).evalExtend x (v1 c1) =
      ((gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((c1, 0), w))) ||
        (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((c1, 1), w)))) := by
    rw [Bool.eq_iff_iff, (gameAB (n + 1)).evalExtend_bob_eq_true_iff x (hv1Int c1) (hv1Turn c1),
      Bool.or_eq_true]
    constructor
    · rintro ⟨w, hvw, hwT⟩
      have hvw' : treeTree.graph.Adj (v1 c1).1 w.1 := hvw
      rcases hvw' with ⟨hE, _, _⟩ | ⟨_, ha, ⟨c2, hc2⟩⟩
      · simp [v1] at hE
      · have hwEq : w = prefixTreeVert n c1 c2 (gameAB n).root := by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · simpa [v1, prefixTreeVert, gameAB_def] using ha.symm
          · simpa [v1, prefixTreeVert, gameAB_def] using hc2
        rw [hwEq, hSub c1 c2] at hwT
        fin_cases c2
        · exact Or.inl hwT
        · exact Or.inr hwT
    · rintro (h0 | h1)
      · refine ⟨prefixTreeVert n c1 0 (gameAB n).root,
          Or.inr ⟨by simp [v1], by simp [v1, prefixTreeVert, gameAB_def],
            ⟨0, by simp [v1, prefixTreeVert, gameAB_def]⟩⟩, ?_⟩
        rwa [hSub c1 0]
      · refine ⟨prefixTreeVert n c1 1 (gameAB n).root,
          Or.inr ⟨by simp [v1], by simp [v1, prefixTreeVert, gameAB_def],
            ⟨1, by simp [v1, prefixTreeVert, gameAB_def]⟩⟩, ?_⟩
        rwa [hSub c1 1]
  have hrDepth : treeTree.depth (treeTree.truncateGraph (2 * (n + 1))).root.1 = 0 := by
    simp
  have hrInt : (gameAB (n + 1)).root ∈ (gameAB (n + 1)).interior := by
    rw [← GameGraph.not_mem_boundary_iff_mem_interior, gameAB_def,
      treeTree.mem_boundary_truncateGraph_iff, hrDepth]
    omega
  have hrTurn : (gameAB (n + 1)).turn (gameAB (n + 1)).root = .alice := by
    rw [gameAB_def, DecisionGraph.truncateGraph_turn]
    simp
  rw [GameGraph.booleanFn_def, Bool.eq_iff_iff,
    (gameAB (n + 1)).evalExtend_alice_eq_true_iff x hrInt hrTurn, Bool.and_eq_true]
  constructor
  · intro hAll
    have h0 := hAll (v1 0) (Or.inl ⟨by simp [gameAB_def], ⟨0, by simp [gameAB_def, v1]⟩,
      by simp [gameAB_def, v1]⟩)
    have h1 := hAll (v1 1) (Or.inl ⟨by simp [gameAB_def], ⟨1, by simp [gameAB_def, v1]⟩,
      by simp [gameAB_def, v1]⟩)
    rw [hv1Eval 0] at h0
    rw [hv1Eval 1] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ w hw
    have hw' : treeTree.graph.Adj (gameAB (n + 1)).root.1 w.1 := hw
    rcases hw' with ⟨_, ⟨c1, hc1⟩, hb⟩ | ⟨hS, _, _⟩
    · have hwEq : w = v1 c1 := by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · simpa [v1, gameAB_def] using hc1
        · simpa [v1, gameAB_def] using hb.symm
      rw [hwEq, hv1Eval c1]
      fin_cases c1
      · exact h0
      · exact h1
    · simp [gameAB_def] at hS

/-- Exact base case $P^{\rm AB}_0(p) = p$ for $p \in [0, 1]$. -/
theorem probAB_zero (p : unitInterval) : probAB 0 (p : ℝ) = (p : ℝ) := by
  classical
  have := (gameAB 0).finite_boundary
  cases nonempty_fintype (gameAB 0).boundary
  rw [probAB_def, Set.projIcc_val]
  let r₀ : (gameAB 0).boundary := (gameABBoundaryEquiv 0).symm (⟨[], rfl⟩, ⟨[], rfl⟩)
  have hr₀ : r₀.1 = (gameAB 0).root := by
    apply Subtype.ext; apply Subtype.ext
    rfl
  have hSet : {x : (gameAB 0).boundary → Bool | (gameAB 0).booleanFn x = true} =
      {x | x r₀ = true} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [GameGraph.booleanFn_def]
    have hrB : r₀.1 ∈ (gameAB 0).boundary := r₀.2
    have hE : (gameAB 0).evalExtend x (gameAB 0).root = (gameAB 0).evalExtend x r₀.1 := by
      rw [hr₀]
    rw [hE, (gameAB 0).evalExtend_boundary x hrB]
  rw [hSet, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

/-- Exact Pearl two-step recurrence $P^{\rm AB}_{n+1}(p) = (1 - (1 - P^{\rm AB}_n(p))^2)^2$ for
$p \in [0, 1]$. -/
theorem probAB_succ (n : ℕ) (p : unitInterval) :
    probAB (n + 1) (p : ℝ) = (1 - (1 - probAB n (p : ℝ)) ^ 2) ^ 2 := by
  classical
  have := (gameAB n).finite_boundary
  have := (gameAB (n + 1)).finite_boundary
  cases nonempty_fintype (gameAB n).boundary
  cases nonempty_fintype (gameAB (n + 1)).boundary
  rw [probAB_def, probAB_def, Set.projIcc_val]
  let e : ((gameAB (n + 1)).boundary → Bool) ≃
      ((Fin 2 × Fin 2) → ((gameAB n).boundary → Bool)) :=
    { toFun := fun x q w ↦ x ((gameABSplitEquiv n).symm (q, w))
      invFun := fun f v ↦ f (gameABSplitEquiv n v).1 (gameABSplitEquiv n v).2
      left_inv := fun x ↦ funext fun v ↦ by simp
      right_inv := fun f ↦ funext fun q ↦ funext fun w ↦ by simp }
  let L := (gameAB n).booleanFn
  let W : ((gameAB n).boundary → Bool) → ℝ :=
    fun z ↦ ∏ w : (gameAB n).boundary, if z w then (p : ℝ) else 1 - (p : ℝ)
  have hSumN : (bernoulliHomMeasure (gameAB n).boundary p).real
      {z | L z = true} = ∑ z : (gameAB n).boundary → Bool, if L z then W z else 0 := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : L z = true <;> simp [hz, W]
  have hSumTot : (∑ z : (gameAB n).boundary → Bool, W z) = 1 := by
    have h1 := bernoulliHomMeasure_def (gameAB n).boundary p ▸
      bernoulliProdMeasure_real_apply (fun _ ↦ p) (Set.univ : Set ((gameAB n).boundary → Bool))
    rw [tsum_fintype, MeasureTheory.probReal_univ] at h1
    symm
    simpa [W] using h1
  have hSumFalse : (∑ z : (gameAB n).boundary → Bool, if L z = false then W z else 0) =
      1 - (bernoulliHomMeasure (gameAB n).boundary p).real {z | L z = true} := by
    rw [hSumN, ← hSumTot]
    have hPart : ∑ z : (gameAB n).boundary → Bool, W z =
        (∑ z, if L z = true then W z else 0) + (∑ z, if L z = false then W z else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      cases L z <;> simp
    linarith
  have hWProd : ∀ x : (gameAB (n + 1)).boundary → Bool,
      (∏ v : (gameAB (n + 1)).boundary, if x v then (p : ℝ) else 1 - (p : ℝ)) =
        W (e x (0, 0)) * W (e x (0, 1)) * W (e x (1, 0)) * W (e x (1, 1)) := by
    intro x
    rw [Fintype.prod_equiv (gameABSplitEquiv n)
      (fun v ↦ if x v then (p : ℝ) else 1 - (p : ℝ))
      (fun qp ↦ if x ((gameABSplitEquiv n).symm qp) then (p : ℝ) else 1 - (p : ℝ))
      fun v ↦ by rw [Equiv.symm_apply_apply]]
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    have he : ∀ q w, e x q w = x ((gameABSplitEquiv n).symm (q, w)) := fun _ _ ↦ rfl
    simp only [Fin.prod_univ_two, Fin.isValue, W, he]
    ring
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
  let fEquiv : ((Fin 2 × Fin 2) → ((gameAB n).boundary → Bool)) ≃
      ((gameAB n).boundary → Bool) × ((gameAB n).boundary → Bool) ×
        ((gameAB n).boundary → Bool) × ((gameAB n).boundary → Bool) :=
    { toFun := fun g ↦ (g (0, 0), g (0, 1), g (1, 0), g (1, 1))
      invFun := fun t q ↦ match q with
        | (0, 0) => t.1
        | (0, 1) => t.2.1
        | (1, 0) => t.2.2.1
        | (1, 1) => t.2.2.2
      left_inv := fun g ↦ funext fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hBig : (∑ x : (gameAB (n + 1)).boundary → Bool,
        {x | (gameAB (n + 1)).booleanFn x = true}.indicator
          (fun ω ↦ ∏ v, if ω v then (p : ℝ) else 1 - (p : ℝ)) x) =
      ∑ t : ((gameAB n).boundary → Bool) × ((gameAB n).boundary → Bool) ×
          ((gameAB n).boundary → Bool) × ((gameAB n).boundary → Bool),
        (if ((L t.1 || L t.2.1) && (L t.2.2.1 || L t.2.2.2)) = true
          then W t.1 * W t.2.1 * W t.2.2.1 * W t.2.2.2 else 0) := by
    refine Fintype.sum_equiv (e.trans fEquiv) _ _ fun x ↦ ?_
    have hxBool := booleanFn_gameAB_succ n x
    have hxW := hWProd x
    have hL00 : L (e x (0, 0)) =
        (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((0, 0), w))) := rfl
    have hL01 : L (e x (0, 1)) =
        (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((0, 1), w))) := rfl
    have hL10 : L (e x (1, 0)) =
        (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((1, 0), w))) := rfl
    have hL11 : L (e x (1, 1)) =
        (gameAB n).booleanFn (fun w ↦ x ((gameABSplitEquiv n).symm ((1, 1), w))) := rfl
    dsimp [fEquiv]
    by_cases hx : (gameAB (n + 1)).booleanFn x = true
    · rw [Set.indicator_of_mem hx, hxW]
      rw [hxBool, ← hL00, ← hL01, ← hL10, ← hL11] at hx
      simp [hx]
    · rw [Set.indicator_of_notMem hx]
      rw [hxBool, ← hL00, ← hL01, ← hL10, ← hL11] at hx
      simp [hx]
  rw [hBig]
  simp_rw [Fintype.sum_prod_type]
  have hFact :
      (∑ z00, ∑ z01, ∑ z10, ∑ z11,
        (if ((L z00 || L z01) && (L z10 || L z11)) = true
          then W z00 * W z01 * W z10 * W z11 else 0)) =
      (1 - (∑ z : (gameAB n).boundary → Bool, if L z = false then W z else 0) ^ 2) ^ 2 := by
    have hBoolPair : ∀ (z00 z01 z10 z11 : (gameAB n).boundary → Bool),
        (if ((L z00 || L z01) && (L z10 || L z11)) = true
          then W z00 * W z01 * W z10 * W z11 else 0) =
        (if (L z00 || L z01) = true then W z00 * W z01 else 0) *
          (if (L z10 || L z11) = true then W z10 * W z11 else 0) := by
      intro z00 z01 z10 z11
      cases L z00 <;> cases L z01 <;> cases L z10 <;> cases L z11 <;> simp [mul_assoc]
    simp_rw [hBoolPair]
    have hOnePair : (∑ z0 : (gameAB n).boundary → Bool, ∑ z1 : (gameAB n).boundary → Bool,
        if (L z0 || L z1) = true then W z0 * W z1 else 0) =
        1 - (∑ z : (gameAB n).boundary → Bool, if L z = false then W z else 0) ^ 2 := by
      have hCompl : (∑ z0 : (gameAB n).boundary → Bool, ∑ z1 : (gameAB n).boundary → Bool,
          W z0 * W z1) =
          (∑ z0, ∑ z1, if (L z0 || L z1) = true then W z0 * W z1 else 0) +
          (∑ z0, ∑ z1, if L z0 = false ∧ L z1 = false then W z0 * W z1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z0 _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z1 _ ↦ ?_
        cases L z0 <;> cases L z1 <;> simp
      have hTot2 : (∑ z0 : (gameAB n).boundary → Bool, ∑ z1 : (gameAB n).boundary → Bool,
          W z0 * W z1) = 1 := by
        simp_rw [← Finset.mul_sum, hSumTot, mul_one]
        exact hSumTot
      have hSq : (∑ z0 : (gameAB n).boundary → Bool, ∑ z1 : (gameAB n).boundary → Bool,
          if L z0 = false ∧ L z1 = false then W z0 * W z1 else 0) =
          (∑ z : (gameAB n).boundary → Bool, if L z = false then W z else 0) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z0 _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z1 _ ↦ ?_
        cases L z0 <;> cases L z1 <;> simp
      linarith
    have hFactor4 :
        (∑ z00 : (gameAB n).boundary → Bool, ∑ z01 : (gameAB n).boundary → Bool,
          ∑ z10 : (gameAB n).boundary → Bool, ∑ z11 : (gameAB n).boundary → Bool,
            (if (L z00 || L z01) = true then W z00 * W z01 else 0) *
              (if (L z10 || L z11) = true then W z10 * W z11 else 0)) =
        (∑ z00, ∑ z01, if (L z00 || L z01) = true then W z00 * W z01 else 0) *
          (∑ z10, ∑ z11, if (L z10 || L z11) = true then W z10 * W z11 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z00 _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z01 _ ↦ ?_
      simp_rw [← Finset.mul_sum]
    rw [hFactor4, hOnePair, ← sq]
  rw [hFact, hSumFalse]

private lemma probAB_mem_Icc (n : ℕ) (p : unitInterval) :
    probAB n (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => rw [probAB_zero]; exact p.2
  | succ k ih =>
    rw [probAB_succ]
    exact pearlPoly_mem_Icc ih

private lemma continuous_pearlPoly : Continuous pearlPoly :=
  (continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).pow 2

/-- **Pearl's minimax tree threshold (`\eqref{Pearl}`, subcritical regime)**: for
$p \in [0, p^{\rm AB}_{\rm c})$, $P^{\rm AB}_n(p) \to 0$ as $n \to \infty$. -/
theorem probAB_tendsto_zero_of_lt {p : unitInterval} (hp : (p : ℝ) < pearlCrit) :
    Tendsto (fun n ↦ probAB n (p : ℝ)) atTop (nhds 0) := by
  have hAnti : Antitone (fun n ↦ probAB n (p : ℝ)) := antitone_nat_of_succ_le fun n ↦ by
    have hLe : probAB n (p : ℝ) ≤ (p : ℝ) := by
      induction n with
      | zero => rw [probAB_zero]
      | succ k ih =>
        have hMem := probAB_mem_Icc k p
        have hPoly := pearlPoly_mono_Icc hMem p.2 ih
        rw [probAB_succ]
        have hRoot : pearlPoly (p : ℝ) ≤ (p : ℝ) := by
          have hQuad : 0 ≤ (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1 := by
            rw [quad_factor_pearl]
            have h1 : (p : ℝ) - pearlCrit ≤ 0 := by linarith
            have h2 : (p : ℝ) - (3 + Real.sqrt 5) / 2 ≤ 0 := by
              have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
              linarith [pearlCrit_def]
            nlinarith
          have hSub : pearlPoly (p : ℝ) - (p : ℝ) ≤ 0 := by
            rw [pearlPoly_eq_factor]
            have hP1 : (p : ℝ) * ((p : ℝ) - 1) ≤ 0 := by nlinarith [p.2.1, p.2.2]
            exact mul_nonpos_of_nonpos_of_nonneg hP1 hQuad
          linarith
        exact hPoly.trans hRoot
    have hMem := probAB_mem_Icc n p
    have hQuad : 0 ≤ probAB n (p : ℝ) ^ 2 - 3 * probAB n (p : ℝ) + 1 := by
      rw [quad_factor_pearl]
      have h1 : probAB n (p : ℝ) - pearlCrit ≤ 0 := by linarith
      have h2 : probAB n (p : ℝ) - (3 + Real.sqrt 5) / 2 ≤ 0 := by
        have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        linarith [pearlCrit_def]
      nlinarith
    rw [probAB_succ]
    change pearlPoly (probAB n (p : ℝ)) ≤ probAB n (p : ℝ)
    have hSub : pearlPoly (probAB n (p : ℝ)) - probAB n (p : ℝ) ≤ 0 := by
      rw [pearlPoly_eq_factor]
      have hP1 : probAB n (p : ℝ) * (probAB n (p : ℝ) - 1) ≤ 0 := by nlinarith [hMem.1, hMem.2]
      exact mul_nonpos_of_nonpos_of_nonneg hP1 hQuad
    linarith
  have hBdd : BddBelow (Set.range fun n ↦ probAB n (p : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (probAB_mem_Icc n p).1⟩
  have hConv := tendsto_atTop_ciInf hAnti hBdd
  set L := ⨅ n, probAB n (p : ℝ)
  have hLp : L ≤ (p : ℝ) := (ciInf_le hBdd 0).trans (by rw [probAB_zero])
  have hLimSucc : Tendsto (fun n ↦ pearlPoly (probAB n (p : ℝ))) atTop (nhds L) := by
    have hShift : (fun n ↦ pearlPoly (probAB n (p : ℝ))) = fun n ↦ probAB (n + 1) (p : ℝ) :=
      funext fun n ↦ (probAB_succ n p).symm
    rw [hShift]
    exact hConv.comp (Filter.tendsto_add_atTop_nat 1)
  have hPolyLim : Tendsto (fun n ↦ pearlPoly (probAB n (p : ℝ))) atTop (nhds (pearlPoly L)) :=
    continuous_pearlPoly.continuousAt.tendsto.comp hConv
  have hFix : pearlPoly L = L := tendsto_nhds_unique hPolyLim hLimSucc
  have hEq0 : L = 0 := by
    have hFac : L * (L - 1) * (L ^ 2 - 3 * L + 1) = 0 := by
      rw [← pearlPoly_eq_factor, hFix, sub_self]
    have hL1 : L - 1 < 0 := by linarith [pearlCrit_lt_one]
    have hQuad : 0 < L ^ 2 - 3 * L + 1 := by
      rw [quad_factor_pearl]
      have h1 : L - pearlCrit < 0 := by linarith
      have h2 : L - (3 + Real.sqrt 5) / 2 < 0 := by
        have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        linarith [pearlCrit_def]
      nlinarith
    rcases mul_eq_zero.mp hFac with hMul | hQ
    · rcases mul_eq_zero.mp hMul with hZ | hOne
      · exact hZ
      · linarith
    · linarith
  rwa [← hEq0]

/-- **Pearl's minimax tree threshold (`\eqref{Pearl}`, critical regime)**:
$P^{\rm AB}_n(p^{\rm AB}_{\rm c}) = p^{\rm AB}_{\rm c}$ for all $n \in \mathbb{N}$. -/
theorem probAB_eq_pearlCrit (n : ℕ) : probAB n pearlCrit = pearlCrit := by
  let pCrit : unitInterval := ⟨pearlCrit, pearlCrit_pos.le, pearlCrit_lt_one.le⟩
  change probAB n (pCrit : ℝ) = pearlCrit
  induction n with
  | zero => rw [probAB_zero]
  | succ k ih =>
    rw [probAB_succ, ih]
    exact pearlCrit_sq_eq

/-- **Pearl's minimax tree threshold (`\eqref{Pearl}`, supercritical regime)**: for
$p \in (p^{\rm AB}_{\rm c}, 1]$, $P^{\rm AB}_n(p) \to 1$ as $n \to \infty$. -/
theorem probAB_tendsto_one_of_gt {p : unitInterval} (hp : pearlCrit < (p : ℝ)) :
    Tendsto (fun n ↦ probAB n (p : ℝ)) atTop (nhds 1) := by
  have hMono : Monotone (fun n ↦ probAB n (p : ℝ)) := monotone_nat_of_le_succ fun n ↦ by
    have hGe : (p : ℝ) ≤ probAB n (p : ℝ) := by
      induction n with
      | zero => rw [probAB_zero]
      | succ k ih =>
        have hMem := probAB_mem_Icc k p
        have hPoly := pearlPoly_mono_Icc p.2 hMem ih
        rw [probAB_succ]
        have hRoot : (p : ℝ) ≤ pearlPoly (p : ℝ) := by
          have hQuad : (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1 ≤ 0 := by
            rw [quad_factor_pearl]
            have h1 : 0 ≤ (p : ℝ) - pearlCrit := by linarith
            have h2 : (p : ℝ) - (3 + Real.sqrt 5) / 2 ≤ 0 := by
              have h5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
              linarith [p.2.2]
            nlinarith
          have hSub : 0 ≤ pearlPoly (p : ℝ) - (p : ℝ) := by
            rw [pearlPoly_eq_factor]
            have hP1 : (p : ℝ) * ((p : ℝ) - 1) ≤ 0 := by nlinarith [p.2.1, p.2.2]
            exact mul_nonneg_of_nonpos_of_nonpos hP1 hQuad
          linarith
        exact hRoot.trans hPoly
    have hMem := probAB_mem_Icc n p
    have hQuad : probAB n (p : ℝ) ^ 2 - 3 * probAB n (p : ℝ) + 1 ≤ 0 := by
      rw [quad_factor_pearl]
      have h1 : 0 ≤ probAB n (p : ℝ) - pearlCrit := by linarith
      have h2 : probAB n (p : ℝ) - (3 + Real.sqrt 5) / 2 ≤ 0 := by
        have h5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith [hMem.2]
      nlinarith
    rw [probAB_succ]
    change probAB n (p : ℝ) ≤ pearlPoly (probAB n (p : ℝ))
    have hSub : 0 ≤ pearlPoly (probAB n (p : ℝ)) - probAB n (p : ℝ) := by
      rw [pearlPoly_eq_factor]
      have hP1 : probAB n (p : ℝ) * (probAB n (p : ℝ) - 1) ≤ 0 := by nlinarith [hMem.1, hMem.2]
      exact mul_nonneg_of_nonpos_of_nonpos hP1 hQuad
    linarith
  have hBdd : BddAbove (Set.range fun n ↦ probAB n (p : ℝ)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (probAB_mem_Icc n p).2⟩
  have hConv := tendsto_atTop_ciSup hMono hBdd
  set L := ⨆ n, probAB n (p : ℝ)
  have hLp : (p : ℝ) ≤ L := (by rw [← probAB_zero p]; exact le_ciSup hBdd 0)
  have hLimSucc : Tendsto (fun n ↦ pearlPoly (probAB n (p : ℝ))) atTop (nhds L) := by
    have hShift : (fun n ↦ pearlPoly (probAB n (p : ℝ))) = fun n ↦ probAB (n + 1) (p : ℝ) :=
      funext fun n ↦ (probAB_succ n p).symm
    rw [hShift]
    exact hConv.comp (Filter.tendsto_add_atTop_nat 1)
  have hPolyLim : Tendsto (fun n ↦ pearlPoly (probAB n (p : ℝ))) atTop (nhds (pearlPoly L)) :=
    continuous_pearlPoly.continuousAt.tendsto.comp hConv
  have hFix : pearlPoly L = L := tendsto_nhds_unique hPolyLim hLimSucc
  have hEq1 : L = 1 := by
    have hFac : L * (L - 1) * (L ^ 2 - 3 * L + 1) = 0 := by
      rw [← pearlPoly_eq_factor, hFix, sub_self]
    have hLPos : 0 < L := lt_of_lt_of_le pearlCrit_pos (hp.le.trans hLp)
    have hQuad : L ^ 2 - 3 * L + 1 < 0 := by
      rw [quad_factor_pearl]
      have h1 : 0 < L - pearlCrit := by linarith
      have h2 : L - (3 + Real.sqrt 5) / 2 < 0 := by
        have h5 : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hLe1 : L ≤ 1 := ciSup_le fun n ↦ (probAB_mem_Icc n p).2
        linarith
      nlinarith
    rcases mul_eq_zero.mp hFac with hMul | hQ
    · rcases mul_eq_zero.mp hMul with hZ | hOne
      · linarith
      · linarith
    · linarith
  rwa [← hEq1]

end Papers.arxiv_2409_02660
