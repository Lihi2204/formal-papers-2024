module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20591.ThresholdOptimization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example 3.2 and Figure 1 Benchmark

Formalization of Example 3.2 and Figure 1 (`\label{graph}`, `locUltraGraphs.tex`, lines 872–902)
from Patrick Erik Bradley, *Local ultrametric approximation of graph distance based Laplacian
diffusion* (`arXiv:2412.20591v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20591.figureOneGraph`, `Papers.arxiv_2412_20591.figureOneWeight`,
  `Papers.arxiv_2412_20591.figureOneTree`: 6-vertex weighted graph from Figure 1 (`0 = a`,
  `1 = b`, `2 = c`, `3 = d`, `4 = e`, `5 = f`) and its unique minimum spanning tree with thresholds
  `[2, 3 / 2, 1]`.
* `Papers.arxiv_2412_20591.figureOne_H1_quotientWeights`: exact quotient graph `H_1` edge
  weights (`ac-b = 3 / 2`, `b-def = 2`, `ac-def = 3`) matching Figure 1 (right).
* `Papers.arxiv_2412_20591.phiObjective_figureOne_one`,
  `Papers.arxiv_2412_20591.phiObjective_figureOne_three_halves`,
  `Papers.arxiv_2412_20591.phiObjective_figureOne_two`, and
  `Papers.arxiv_2412_20591.figureOne_three_halves_optimal`: exact evaluations `Φ(1) = 9 / 4`,
  `Φ(3 / 2) = 13 / 9`, and `Φ(2) = 65 / 16`, proving that `ε = 3 / 2` is the unique global
  minimizer over all `ε ≥ 0`.

## Source correspondence

* Example 3.2 & Figure 1 (`\label{graph}`, lines 872–902) — `figureOneGraph`, `figureOneWeight`,
  `figureOneTree`, `isMinSpanningTree_figureOneTree`, `treeThresholds_figureOneTree`,
  `figureOne_H1_quotientWeights`, `phiObjective_figureOne_one`,
  `phiObjective_figureOne_three_halves`, `phiObjective_figureOne_two`,
  `figureOne_three_halves_optimal`

## Formalization Notes

In Example 3.2 (`locUltraGraphs.tex`, lines 894–901), `Φ(1) = 9 / 4` (`2 1/4`) and the quotient
graph `H_1` match Figure 1 exactly, whereas the printed values `Φ(1.5) = 845` and `Φ(2) = 493.8`
and the claim that `1.5` is not a minimizer are erroneous: exact evaluation yields
`Φ(3 / 2) = 13 / 9` and `Φ(2) = 65 / 16`, making `ε = 3 / 2` the unique global minimizer
(`figureOne_three_halves_optimal`).
-/

@[expose] public section

namespace Papers.arxiv_2412_20591

/-! ### Finite graph and ultrametric helpers -/

section FiniteHelpers

private def finWalkB {n : ℕ} (adjB : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | k + 1, u, v => u == v || (List.finRange n).any fun w ↦ adjB u w && finWalkB adjB k w v

private lemma reachable_of_finWalkB {n : ℕ} {H : SimpleGraph (Fin n)}
    {adjB : Fin n → Fin n → Bool} (hadj : ∀ u v, adjB u v = true → H.Adj u v)
    {k : ℕ} {u v : Fin n} (hw : finWalkB adjB k u v = true) : H.Reachable u v := by
  induction k generalizing u with
  | zero => simp only [finWalkB, beq_iff_eq] at hw; subst hw; exact .rfl
  | succ k ih =>
    simp only [finWalkB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hw
    rcases hw with rfl | ⟨w, _, hw1, hw2⟩
    · exact .rfl
    · exact (hadj u w hw1).reachable.trans (ih hw2)

private lemma not_reachable_del_of_cutSide {n : ℕ} {T : SimpleGraph (Fin n)}
    {TBool : Fin n → Fin n → Bool} (hT_adj : ∀ u v, T.Adj u v ↔ TBool u v = true)
    (cutSide : Fin n → Fin n → Fin n → Bool)
    (hdiff : ∀ x y : Fin n, TBool x y = true → cutSide x y x ≠ cutSide x y y)
    (hsame : ∀ x y a b : Fin n, TBool x y = true → TBool a b = true →
      ((a != x || b != y) && (a != y || b != x)) = true → cutSide x y a = cutSide x y b)
    {x y : Fin n} (hxy : T.Adj x y) : ¬ (T.deleteEdges {s(x, y)}).Reachable x y := by
  rintro ⟨p⟩
  have hwalk : ∀ {u v : Fin n}, (T.deleteEdges {s(x, y)}).Walk u v →
      cutSide x y u = cutSide x y v := by
    intro u v q; induction q with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      have hne : ((a != x || b != y) && (a != y || b != x)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
        have h2 := hadj.2
        tauto
      exact (hsame x y a b ((hT_adj x y).mp hxy) ((hT_adj a b).mp hadj.1) hne).trans ih
  exact hdiff x y ((hT_adj x y).mp hxy) (hwalk p)

private lemma isTree_of_cutSide {n : ℕ} [NeZero n] {T : SimpleGraph (Fin n)}
    {TBool : Fin n → Fin n → Bool} (hT_adj : ∀ u v, T.Adj u v ↔ TBool u v = true)
    (hreach0 : ∀ z : Fin n, finWalkB TBool n 0 z = true)
    (cutSide : Fin n → Fin n → Fin n → Bool)
    (hdiff : ∀ x y : Fin n, TBool x y = true → cutSide x y x ≠ cutSide x y y)
    (hsame : ∀ x y a b : Fin n, TBool x y = true → TBool a b = true →
      ((a != x || b != y) && (a != y || b != x)) = true → cutSide x y a = cutSide x y b) :
    T.IsTree := by
  have hr0 : ∀ z : Fin n, T.Reachable 0 z := fun z ↦
    reachable_of_finWalkB (fun u v h ↦ (hT_adj u v).mpr h) (hreach0 z)
  refine ⟨⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦
      SimpleGraph.isBridge_iff.mpr (not_reachable_del_of_cutSide hT_adj cutSide hdiff hsame hxy)⟩

private lemma isMinSpanningTree_fin {n : ℕ} {G T : SimpleGraph (Fin n)}
    (hconn : G.Connected) {w : Fin n → Fin n → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hT_tree : T.IsTree) {GBool TBool : Fin n → Fin n → Bool}
    (hG_adj : ∀ u v, G.Adj u v ↔ GBool u v = true)
    (hT_adj : ∀ u v, T.Adj u v ↔ TBool u v = true)
    (hsub : ∀ u v, TBool u v = true → GBool u v = true)
    {edgeNat : Fin n → Fin n → ℕ} {scale : ℝ} (hscale : 0 ≤ scale)
    (hw_eq : ∀ u v, G.Adj u v → w u v = (edgeNat u v : ℝ) * scale)
    (cutSide : Fin n → Fin n → Fin n → Bool)
    (hcut_conn : ∀ x y a b : Fin n, TBool x y = true → cutSide x y a = cutSide x y b →
      finWalkB (fun u v ↦ TBool u v && ((u != x || v != y) && (u != y || v != x))) n a b = true)
    (hcut_le : ∀ x y a b : Fin n, TBool x y = true → GBool a b = true →
      cutSide x y a ≠ cutSide x y b → edgeNat x y ≤ edgeNat a b) :
    IsMinSpanningTree G w T := by
  have hTG : T ≤ G := fun u v h ↦ (hG_adj u v).mpr (hsub u v ((hT_adj u v).mp h))
  refine isMinSpanningTree_of_cut_le hconn hw_symm ⟨hTG, hT_tree⟩ fun x y a b hxy hab hnreach ↦ ?_
  have hxyt : TBool x y = true := (hT_adj x y).mp hxy
  have habg : GBool a b = true := (hG_adj a b).mp hab
  have hopp : cutSide x y a ≠ cutSide x y b := by
    intro heq; apply hnreach
    refine reachable_of_finWalkB (fun u v huv ↦ ?_) (hcut_conn x y a b hxyt heq)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨(hT_adj u v).mpr huv.1, ?_⟩
    rcases huv.2 with ⟨h1, h2⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases h1 with hne | hne <;> exact hne rfl
    · rcases h2 with hne | hne <;> exact hne rfl
  rw [hw_eq x y (hTG hxy), hw_eq a b hab]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcut_le x y a b hxyt habg hopp)) hscale

private lemma weightedDist_eq_nat_scale {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {w : Fin n → Fin n → ℝ} (hw : G.IsPosEdgeWeight w)
    {edgeNat lbNat : Fin n → Fin n → ℕ} {scale : ℝ} (hscale : 0 ≤ scale)
    (hG_adj : ∀ u v, G.Adj u v ↔ edgeNat u v ≠ 0)
    (hw_eq : ∀ u v, G.Adj u v → w u v = (edgeNat u v : ℝ) * scale)
    (hlb0 : ∀ a : Fin n, lbNat a a = 0)
    (htri : ∀ x y z : Fin n, edgeNat x y ≠ 0 → lbNat x z ≤ edgeNat x y + lbNat y z)
    (hstep : ∀ u v : Fin n, u ≠ v →
      (List.finRange n).any (fun z ↦ (edgeNat u z != 0) && (edgeNat u z + lbNat z v == lbNat u v))
        = true)
    (u v : Fin n) : G.weightedDist w u v = (lbNat u v : ℝ) * scale := by
  have hnn_adj : ∀ ⦃x y : Fin n⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  refine le_antisymm ?_ ?_
  · suffices h : ∀ k : ℕ, ∀ a b : Fin n, lbNat a b = k →
        G.weightedDist w a b ≤ (lbNat a b : ℝ) * scale from h (lbNat u v) u v rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b hkab
      by_cases hab : a = b
      · subst hab; rw [SimpleGraph.weightedDist_self hnn_adj, hlb0, Nat.cast_zero, zero_mul]
      · have hs := hstep a b hab
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
        obtain ⟨z, _, hadjz, heq_sum⟩ := hs
        have hGz : G.Adj a z := (hG_adj a z).mpr hadjz
        have hpos_e : 0 < edgeNat a z := Nat.pos_of_ne_zero hadjz
        have hlt_k : lbNat z b < k := by omega
        have hdz := ih (lbNat z b) hlt_k z b rfl
        have hadj_le := (SimpleGraph.weightedDist_adj_le hnn_adj hGz).trans_eq (hw_eq a z hGz)
        calc G.weightedDist w a b ≤ G.weightedDist w a z + G.weightedDist w z b :=
              SimpleGraph.weightedDist_triangle hconn hnn_adj a z b
          _ ≤ (edgeNat a z : ℝ) * scale + (lbNat z b : ℝ) * scale := add_le_add hadj_le hdz
          _ = (lbNat a b : ℝ) * scale := by
              have hcast : ((edgeNat a z + lbNat z b : ℕ) : ℝ) = (lbNat a b : ℝ) :=
                congrArg Nat.cast heq_sum
              rw [Nat.cast_add] at hcast
              have hmul := congrArg (· * scale) hcast
              rw [add_mul] at hmul
              linarith
  · rw [SimpleGraph.weightedDist_def]
    refine le_csInf (let ⟨p⟩ := hconn u v; ⟨p.weight w, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
    have hwalk : ∀ {x y : Fin n} (q : G.Walk x y), (lbNat x y : ℝ) * scale ≤ q.weight w := by
      intro x y q; induction q with
      | nil => simp [hlb0]
      | @cons a b c hadj _ ih =>
        rw [SimpleGraph.Walk.weight_cons, hw_eq a b hadj]
        have hle := htri a b c ((hG_adj a b).mp hadj)
        have hcast : (lbNat a c : ℝ) ≤ (edgeNat a b : ℝ) + (lbNat b c : ℝ) := by exact_mod_cast hle
        nlinarith
    exact hwalk p

private lemma subdominantUltrametric_eq_nat_scale {n : ℕ}
    {dNat δNat : Fin n → Fin n → ℕ} {scale : ℝ} (hscale : 0 < scale)
    {d : Fin n → Fin n → ℝ} (hd_eq : ∀ u v, d u v = (dNat u v : ℝ) * scale)
    (h0 : ∀ x : Fin n, δNat x x = 0)
    (htri : ∀ x y z : Fin n, δNat x z ≤ max (δNat x y) (δNat y z))
    (hle : ∀ x y : Fin n, δNat x y ≤ dNat x y)
    (hwalk : ∀ u v : Fin n,
      finWalkB (fun x y ↦ (x != y) && (dNat x y <= δNat u v)) n u v = true)
    (u v : Fin n) : subdominantUltrametric d u v = (δNat u v : ℝ) * scale := by
  let δ : Fin n → Fin n → ℝ := fun x y ↦ (δNat x y : ℝ) * scale
  have hself : ∀ x, δ x x = 0 := fun x ↦ by simp [δ, h0]
  have hmax : ∀ x y z, δ x z ≤ max (δ x y) (δ y z) := fun x y z ↦ by
    have hm : (δNat x z : ℝ) ≤ max (δNat x y : ℝ) (δNat y z : ℝ) := by
      rcases le_max_iff.mp (htri x y z) with h1 | h2
      · exact le_max_of_le_left (Nat.cast_le.mpr h1)
      · exact le_max_of_le_right (Nat.cast_le.mpr h2)
    calc (δNat x z : ℝ) * scale ≤ max (δNat x y : ℝ) (δNat y z : ℝ) * scale :=
          mul_le_mul_of_nonneg_right hm hscale.le
      _ = max ((δNat x y : ℝ) * scale) ((δNat y z : ℝ) * scale) :=
          max_mul_of_nonneg _ _ hscale.le
  have hδ_le_d : ∀ x y, δ x y ≤ d x y := fun x y ↦ by
    rw [hd_eq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle x y)) hscale.le
  refine le_antisymm ?_ (le_subdominantUltrametric_of_ultrametric hself hmax hδ_le_d u v)
  suffices h : ∀ k : ℕ, ∀ x y : Fin n,
      finWalkB (fun a b ↦ (a != b) && (dNat a b <= δNat u v)) k x y = true →
      ∃ p : (⊤ : SimpleGraph (Fin n)).Walk x y, walkMaxEdge d p ≤ (δNat u v : ℝ) * scale by
    obtain ⟨p, hp⟩ := h n u v (hwalk u v)
    exact (subdominantUltrametric_le_walkMaxEdge d p).trans hp
  intro k; induction k with
  | zero =>
    intro x y hx
    simp only [finWalkB, beq_iff_eq] at hx; subst hx
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    rw [walkMaxEdge_nil]
    exact mul_nonneg (Nat.cast_nonneg _) hscale.le
  | succ k ih =>
    intro x y hx
    simp only [finWalkB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at hx
    rcases hx with rfl | ⟨w, _, ⟨hxw, hdxw⟩, hwy⟩
    · refine ⟨SimpleGraph.Walk.nil, ?_⟩
      rw [walkMaxEdge_nil]
      exact mul_nonneg (Nat.cast_nonneg _) hscale.le
    · obtain ⟨p, hp⟩ := ih w y hwy
      refine ⟨SimpleGraph.Walk.cons ((SimpleGraph.top_adj x w).mpr hxw) p, ?_⟩
      rw [walkMaxEdge_cons, hd_eq]
      exact max_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdxw) hscale.le) hp

private lemma subdominantUltrametric_congr {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ} (hd : ∀ x y, d₁ x y = d₂ (e x) (e y))
    (x y : X₁) : subdominantUltrametric d₁ x y = subdominantUltrametric d₂ (e x) (e y) := by
  let iso : (⊤ : SimpleGraph X₁) ≃g (⊤ : SimpleGraph X₂) :=
    ⟨e, by simp [SimpleGraph.top_adj, e.injective.eq_iff]⟩
  have h1 : ∀ {a b : X₁} (p : (⊤ : SimpleGraph X₁).Walk a b),
      walkMaxEdge d₂ (p.map iso.toHom) = walkMaxEdge d₁ p := by
    intro a b p; induction p with
    | nil => simp
    | cons _ _ ih => simp [walkMaxEdge_cons, hd, ih, iso]
  have h2 : ∀ {a b : X₂} (p : (⊤ : SimpleGraph X₂).Walk a b),
      walkMaxEdge d₁ (p.map iso.symm.toHom) = walkMaxEdge d₂ p := by
    intro a b p; induction p with
    | nil => simp
    | @cons u v _ _ _ ih =>
      have hu := e.apply_symm_apply u
      have hv := e.apply_symm_apply v
      simp only [SimpleGraph.Walk.map_cons, walkMaxEdge_cons]
      have huv : d₁ (iso.symm.toHom u) (iso.symm.toHom v) = d₂ u v := by
        rw [hd]; change d₂ (e (e.symm u)) (e (e.symm v)) = d₂ u v; rw [hu, hv]
      rw [huv, ih]
  rw [subdominantUltrametric_def, subdominantUltrametric_def]
  congr 1; ext r
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.map iso.toHom, (h1 p).trans hp⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  have hcopy : ∀ {u' v' : X₁} (s : (⊤ : SimpleGraph X₁).Walk u' v') (hu : u' = x) (hv : v' = y),
      walkMaxEdge d₁ (s.copy hu hv) = walkMaxEdge d₁ s := by rintro _ _ s rfl rfl; rfl
  refine ⟨(q.map iso.symm.toHom).copy (e.left_inv x) (e.left_inv y), ?_⟩
  exact (hcopy _ _ _).trans ((h2 q).trans hq)

private lemma dominantAugmentationFactor_congr {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (e : X₁ ≃ X₂) {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ} (hd : ∀ x y, d₁ x y = d₂ (e x) (e y)) :
    dominantAugmentationFactor d₁ = dominantAugmentationFactor d₂ := by
  by_cases hnt : Nontrivial X₁
  · have : Nontrivial X₂ := e.injective.nontrivial
    refine le_antisymm (dominantAugmentationFactor_le d₁ fun x y hxy ↦ ?_)
      (dominantAugmentationFactor_le d₂ fun a b hab ↦ ?_)
    · rw [hd x y, subdominantUltrametric_congr e hd x y]
      exact le_dominantAugmentationFactor_of_ne d₂ (e.injective.ne hxy)
    · rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← hd (e.symm a) (e.symm b),
        ← subdominantUltrametric_congr e hd (e.symm a) (e.symm b)]
      exact le_dominantAugmentationFactor_of_ne d₁ (e.symm.injective.ne hab)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let _ : Subsingleton X₂ := e.symm.injective.subsingleton
    rw [dominantAugmentationFactor_of_subsingleton, dominantAugmentationFactor_of_subsingleton]

private lemma dominantAugmentationFactor_congr_inst {X₁ X₂ : Type*}
    {inst₁ : Fintype X₁} [inst₂ : Fintype X₂]
    (e : X₁ ≃ X₂) {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ} (hd : ∀ x y, d₁ x y = d₂ (e x) (e y)) :
    @dominantAugmentationFactor X₁ inst₁ d₁ = @dominantAugmentationFactor X₂ inst₂ d₂ :=
  let _ := inst₁
  dominantAugmentationFactor_congr e hd

private lemma dominantAugmentationFactor_eq_one_of_ultra {X : Type*} {inst : Fintype X}
    [Nontrivial X] {d : X → X → ℝ} (hultra : IsUltrametricOn d) :
    @dominantAugmentationFactor X inst d = 1 :=
  let _ := inst
  (dominantAugmentationFactor_eq_one_iff hultra.isFiniteMetricOn).mpr hultra

private lemma dominantAugmentationFactor_eq_of_le_of_exists {W : Type*} [Fintype W] [Nontrivial W]
    {d : W → W → ℝ} {r : ℝ}
    (hle : ∀ u v : W, u ≠ v → d u v / subdominantUltrametric d u v ≤ r)
    {u₀ v₀ : W} (hne₀ : u₀ ≠ v₀) (heq₀ : d u₀ v₀ / subdominantUltrametric d u₀ v₀ = r) :
    dominantAugmentationFactor d = r :=
  le_antisymm (dominantAugmentationFactor_le d fun _ _ huv ↦ hle _ _ huv)
    (heq₀ ▸ le_dominantAugmentationFactor_of_ne d hne₀)

private lemma vrCluster_supp_eq {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ)
    (ε : ℝ) (u : Fin n) (S : Finset (Fin n))
    (h : ∀ x : Fin n, (vietorisRipsGraph (G.weightedDist w) ε).Reachable u x ↔ x ∈ S) :
    (vrClusterMk G w ε u).supp = S := by
  ext x
  rw [mem_vrCluster_supp_iff, vrClusterMk_eq_iff, Finset.mem_coe]
  exact ⟨fun hx ↦ (h x).mp hx.symm, fun hx ↦ ((h x).mpr hx).symm⟩

private lemma clusterAugmentationFactor_of_singleton {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n → Fin n → ℝ} {ε : ℝ} (C : VrCluster G w ε) {v : Fin n} (h : C.supp = {v}) :
    clusterAugmentationFactor G w ε C = 0 := by
  have : Subsingleton C.supp := by rw [h]; infer_instance
  exact clusterAugmentationFactor_of_subsingleton _ _ _ C

private lemma isUltrametricOn_of_pair {W : Type*} {d : W → W → ℝ} (hd : IsFiniteMetricOn d)
    {u v : W} (hsupp : ∀ x : W, x = u ∨ x = v) : IsUltrametricOn d := by
  refine ⟨hd, fun x y z ↦ ?_⟩
  by_cases hxz : x = z; · subst hxz; rw [hd.self]; exact le_max_of_le_left (hd.nonneg _ _)
  · by_cases hxy : x = y; · subst hxy; exact le_max_right _ _
    · by_cases hyz : y = z; · subst hyz; exact le_max_left _ _
      · exfalso
        rcases hsupp x with rfl | rfl <;> rcases hsupp y with rfl | rfl <;>
          rcases hsupp z with rfl | rfl <;> tauto

private lemma clusterAugmentationFactor_eq_one_of_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (ε : ℝ) (C : VrCluster G w ε) {u v : V} (huv : u ≠ v) (hsupp : C.supp = {u, v}) :
    clusterAugmentationFactor G w ε C = 1 := by
  classical
  have : Nontrivial C.supp :=
    ⟨⟨⟨u, by simp [hsupp]⟩, ⟨v, by simp [hsupp]⟩, fun h ↦ huv (congrArg Subtype.val h)⟩⟩
  have hdC := isFiniteMetricOn_clusterDist hconn hw ε C
  have hultra := isUltrametricOn_of_pair hdC
    (u := ⟨u, by simp [hsupp]⟩) (v := ⟨v, by simp [hsupp]⟩) fun x ↦ by
      have hx : x.1 ∈ ({u, v} : Set V) := hsupp ▸ x.2
      rcases hx with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2)
  rw [clusterAugmentationFactor_def]
  exact dominantAugmentationFactor_eq_one_of_ultra hultra

private lemma induced_weightedDist_fin {n k : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → ℝ}
    (hw : G.IsPosEdgeWeight w) {C : Set (Fin n)} (hconnC : (G.induce C).Connected)
    (e : C ≃ Fin k) {edgeNat lbNat : Fin k → Fin k → ℕ} {scale : ℝ} (hscale : 0 ≤ scale)
    (hadj_equiv : ∀ a b : Fin k, edgeNat a b ≠ 0 → G.Adj (e.symm a).1 (e.symm b).1)
    (hw_eq : ∀ a b : Fin k, edgeNat a b ≠ 0 →
      w (e.symm a).1 (e.symm b).1 = (edgeNat a b : ℝ) * scale)
    (hlb0 : ∀ a : Fin k, lbNat a a = 0)
    (hstep : ∀ a b : Fin k, a ≠ b →
      (List.finRange k).any (fun z ↦ (edgeNat a z != 0) && (edgeNat a z + lbNat z b == lbNat a b))
        = true)
    (htri : ∀ a b c : Fin k,
      (G.induce C).Adj (e.symm a) (e.symm b) → lbNat a c ≤ edgeNat a b + lbNat b c)
    (hwe : ∀ a b : Fin k, (G.induce C).Adj (e.symm a) (e.symm b) →
      w (e.symm a).1 (e.symm b).1 = (edgeNat a b : ℝ) * scale)
    (x y : C) :
    (G.induce C).weightedDist (fun u v ↦ w u.1 v.1) x y = (lbNat (e x) (e y) : ℝ) * scale := by
  have hnn : ∀ ⦃u v : C⦄, (G.induce C).Adj u v → 0 ≤ w u.1 v.1 := fun _ _ h ↦ hw.nonneg h
  refine le_antisymm ?_ ?_
  · suffices h : ∀ m : ℕ, ∀ a b : Fin k, lbNat a b = m →
        (G.induce C).weightedDist (fun u v ↦ w u.1 v.1) (e.symm a) (e.symm b) ≤
          (lbNat a b : ℝ) * scale by
      have h0 := h (lbNat (e x) (e y)) (e x) (e y) rfl
      simpa using h0
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a b hmab
      by_cases hab : a = b
      · subst hab; rw [SimpleGraph.weightedDist_self hnn, hlb0, Nat.cast_zero, zero_mul]
      · have hs := hstep a b hab
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
        obtain ⟨z, _, hadjz, heq_sum⟩ := hs
        have hGz : (G.induce C).Adj (e.symm a) (e.symm z) := hadj_equiv a z hadjz
        have hpos_e : 0 < edgeNat a z := Nat.pos_of_ne_zero hadjz
        have hlt_m : lbNat z b < m := by omega
        have hdz := ih (lbNat z b) hlt_m z b rfl
        have hadj_le := (SimpleGraph.weightedDist_adj_le hnn hGz).trans_eq (hw_eq a z hadjz)
        calc (G.induce C).weightedDist (fun u v ↦ w u.1 v.1) (e.symm a) (e.symm b)
            ≤ (G.induce C).weightedDist (fun u v ↦ w u.1 v.1) (e.symm a) (e.symm z) +
              (G.induce C).weightedDist (fun u v ↦ w u.1 v.1) (e.symm z) (e.symm b) :=
                SimpleGraph.weightedDist_triangle hconnC hnn _ _ _
          _ ≤ (edgeNat a z : ℝ) * scale + (lbNat z b : ℝ) * scale := add_le_add hadj_le hdz
          _ = (lbNat a b : ℝ) * scale := by
              have hcast : ((edgeNat a z + lbNat z b : ℕ) : ℝ) = (lbNat a b : ℝ) :=
                congrArg Nat.cast heq_sum
              rw [Nat.cast_add] at hcast
              have hmul := congrArg (· * scale) hcast
              rw [add_mul] at hmul
              linarith
  · rw [SimpleGraph.weightedDist_def]
    refine le_csInf (let ⟨p⟩ := hconnC x y; ⟨p.weight _, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
    have hwalk : ∀ {u v : C} (q : (G.induce C).Walk u v),
        (lbNat (e u) (e v) : ℝ) * scale ≤ q.weight (fun r s ↦ w r.1 s.1) := by
      intro u v q; induction q with
      | nil => simp [hlb0]
      | @cons p₁ p₂ p₃ hadj _ ih =>
        rw [SimpleGraph.Walk.weight_cons]
        have hadj' : (G.induce C).Adj (e.symm (e p₁)) (e.symm (e p₂)) := by simpa using hadj
        have hw' := hwe (e p₁) (e p₂) hadj'
        simp only [Equiv.symm_apply_apply] at hw'
        have hle := htri (e p₁) (e p₂) (e p₃) hadj'
        have hcast : (lbNat (e p₁) (e p₃) : ℝ) ≤ (edgeNat (e p₁) (e p₂) : ℝ) +
            (lbNat (e p₂) (e p₃) : ℝ) := by exact_mod_cast hle
        rw [hw']
        nlinarith
    exact hwalk p

end FiniteHelpers

/-! ### Example 3.2 and Figure 1 -/

section Example32

/-- Benchmark 6-vertex graph from Example 3.2 / Figure 1, with vertices
`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`, `5 = f`. -/
def figureOneGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    {s(0, 2), s(0, 1), s(0, 5), s(1, 3), s(2, 1), s(2, 5), s(3, 4), s(3, 5), s(4, 5)}

/-- Symmetric edge weights on `figureOneGraph` matching Figure 1: `w(a,c)=1`, `w(a,b)=3/2`,
`w(a,f)=3`, `w(b,d)=2`, `w(c,b)=9/2`, `w(c,f)=100`, `w(d,e)=1`, `w(d,f)=1`, `w(e,f)=3`. -/
noncomputable def figureOneWeight (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1
  else if (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) then 1
  else if (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) then 1
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 3 / 2
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 2
  else if (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) then 3
  else if (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 3
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 9 / 2
  else if (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) then 100
  else 0

/-- Unique minimum spanning tree `{s(0,2), s(3,4), s(3,5), s(0,1), s(1,3)}` of
`figureOneGraph`. -/
def figureOneTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 2), s(3, 4), s(3, 5), s(0, 1), s(1, 3)}

private def fig1Edge2Nat (u v : Fin 6) : ℕ :=
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
     (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) then 2
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 3
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 4
  else if (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 6
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 9
  else if (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) then 200
  else 0

private def fig1GraphBool (u v : Fin 6) : Bool := fig1Edge2Nat u v != 0

private def fig1TreeBool (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (v == 0 && (u == 1 || u == 2)) ||
  (u == 1 && v == 3) || (v == 1 && u == 3) ||
  (u == 3 && (v == 4 || v == 5)) || (v == 3 && (u == 4 || u == 5))

private lemma fig1Graph_adj_iff (u v : Fin 6) :
    figureOneGraph.Adj u v ↔ fig1GraphBool u v = true := by
  fin_cases u <;> fin_cases v <;> simp [figureOneGraph, fig1GraphBool, fig1Edge2Nat]

private lemma fig1Tree_adj_iff (u v : Fin 6) :
    figureOneTree.Adj u v ↔ fig1TreeBool u v = true := by
  fin_cases u <;> fin_cases v <;> simp [figureOneTree, fig1TreeBool]

private lemma fig1_weight_eq (u v : Fin 6) :
    figureOneWeight u v = (fig1Edge2Nat u v : ℝ) * (1 / 2) := by
  fin_cases u <;> fin_cases v <;> simp [figureOneWeight, fig1Edge2Nat] <;> norm_num

/-- `figureOneGraph` is connected. -/
theorem connected_figureOneGraph : figureOneGraph.Connected := by
  have hwalk : ∀ z : Fin 6, finWalkB fig1GraphBool 6 0 z = true := by decide
  have hr0 : ∀ z : Fin 6, figureOneGraph.Reachable 0 z := fun z ↦
    reachable_of_finWalkB (fun u v h ↦ (fig1Graph_adj_iff u v).mpr h) (hwalk z)
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- `figureOneWeight` is a positive symmetric edge weight on `figureOneGraph`. -/
theorem isPosEdgeWeight_figureOneWeight : figureOneGraph.IsPosEdgeWeight figureOneWeight := by
  refine SimpleGraph.isPosEdgeWeight_iff _ _ |>.mpr ⟨fun u v hadj ↦ ?_, fun u v ↦ ?_⟩
  · rw [fig1Graph_adj_iff, fig1GraphBool, bne_iff_ne, ne_eq] at hadj
    rw [fig1_weight_eq]
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hadj)) (by norm_num)
  · fin_cases u <;> fin_cases v <;> simp [figureOneWeight]

private def fig1CutSide (x y z : Fin 6) : Bool :=
  if (x == 0 && y == 2) || (x == 2 && y == 0) then z != 2
  else if (x == 0 && y == 1) || (x == 1 && y == 0) then z != 0 && z != 2
  else if (x == 1 && y == 3) || (x == 3 && y == 1) then decide (z.val ≤ 2)
  else if (x == 3 && y == 4) || (x == 4 && y == 3) then z != 4
  else z != 5

/-- `figureOneTree` is a tree. -/
theorem isTree_figureOneTree : figureOneTree.IsTree :=
  isTree_of_cutSide fig1Tree_adj_iff (by decide) fig1CutSide (by decide) (by decide)

/-- `figureOneTree` is a minimum spanning tree of `figureOneGraph` under `figureOneWeight`. -/
theorem isMinSpanningTree_figureOneTree :
    IsMinSpanningTree figureOneGraph figureOneWeight figureOneTree :=
  isMinSpanningTree_fin connected_figureOneGraph isPosEdgeWeight_figureOneWeight.symm
    isTree_figureOneTree fig1Graph_adj_iff fig1Tree_adj_iff (by decide) (by norm_num)
    (fun u v _ ↦ fig1_weight_eq u v) fig1CutSide (by decide) (by decide)

/-- Descending MST thresholds of `figureOneTree` are `[2, 3 / 2, 1]`. -/
theorem treeThresholds_figureOneTree :
    treeThresholds figureOneWeight figureOneTree = [2, 3 / 2, 1] := by
  classical
  rw [treeThresholds_def]
  have himg : ((Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
      figureOneTree.Adj p.1 p.2).image fun p ↦ figureOneWeight p.1 p.2) = {1, 3 / 2, 2} := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, fig1Tree_adj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, hadj, rfl⟩
      fin_cases u <;> fin_cases v <;> simp_all [fig1TreeBool, figureOneWeight]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, 2), by decide, by simp [figureOneWeight]⟩
      · exact ⟨(0, 1), by decide, by simp [figureOneWeight]⟩
      · exact ⟨(1, 3), by decide, by simp [figureOneWeight]⟩
  rw [himg]
  have hs1 : ({1, 3 / 2, 2} : Finset ℝ) = insert (2 : ℝ) ({1, 3 / 2} : Finset ℝ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hs1, Finset.sort_insert (· ≥ ·)
    (fun b hb ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> norm_num) (by norm_num)]
  have hs2 : ({1, 3 / 2} : Finset ℝ) = insert (3 / 2 : ℝ) ({1} : Finset ℝ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hs2, Finset.sort_insert (· ≥ ·)
    (fun b hb ↦ by simp only [Finset.mem_singleton] at hb; subst hb; norm_num)
    (by norm_num), Finset.sort_singleton]

private def fig1Lb2Nat (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
     (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) then 2
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 3
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) then 4
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 5
  else if (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
     (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) then 6
  else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 7
  else if (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) then 8
  else if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 9
  else 11

private def fig1Sub2Nat (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if ((u = 0 ∨ u = 2) ∧ (v = 0 ∨ v = 2)) ∨ ((3 ≤ u.val) ∧ (3 ≤ v.val)) then 2
  else if u.val ≤ 2 ∧ v.val ≤ 2 then 3
  else 4

private lemma fig1_weightedDist_eq (u v : Fin 6) :
    figureOneGraph.weightedDist figureOneWeight u v = (fig1Lb2Nat u v : ℝ) * (1 / 2) :=
  weightedDist_eq_nat_scale connected_figureOneGraph isPosEdgeWeight_figureOneWeight (by norm_num)
    (fun a b ↦ by rw [fig1Graph_adj_iff, fig1GraphBool, bne_iff_ne, ne_eq])
    (fun a b _ ↦ fig1_weight_eq a b) (by decide) (by decide) (by decide) u v

private lemma fig1_vr_adj_iff (ε : ℝ) (u v : Fin 6) :
    (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) ε).Adj u v ↔
      u ≠ v ∧ (fig1Lb2Nat u v : ℝ) * (1 / 2) ≤ ε := by
  have hd := isFiniteMetricOn_weightedDist connected_figureOneGraph isPosEdgeWeight_figureOneWeight
  rw [vietorisRipsGraph_adj_of_symm hd.symm, fig1_weightedDist_eq]

private lemma fig1_vr1_reach_iff (u v : Fin 6) :
    (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 1).Reachable u v ↔
      ((u = 0 ∨ u = 2) ∧ (v = 0 ∨ v = 2)) ∨ (u = 1 ∧ v = 1) ∨
      ((u = 3 ∨ u = 4 ∨ u = 5) ∧ (v = 3 ∨ v = 4 ∨ v = 5)) := by
  constructor
  · intro ⟨p⟩; induction p with
    | nil => rename_i a; fin_cases a <;> decide
    | @cons a b c hadj _ ih =>
      rw [fig1_vr_adj_iff] at hadj
      have hab : ((a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)) ∨ (a = 1 ∧ b = 1) ∨
          ((a = 3 ∨ a = 4 ∨ a = 5) ∧ (b = 3 ∨ b = 4 ∨ b = 5)) := by
        fin_cases a <;> fin_cases b <;> simp_all [fig1Lb2Nat] <;> norm_num at hadj
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (⟨hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv⟩)
    · have h02 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 1).Adj 0 2 :=
        (fig1_vr_adj_iff 1 0 2).mpr ⟨by decide, by simp [fig1Lb2Nat]⟩
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact .rfl
      · exact h02.reachable
      · exact h02.symm.reachable
      · exact .rfl
    · exact .rfl
    · have h34 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 1).Adj 3 4 :=
        (fig1_vr_adj_iff 1 3 4).mpr ⟨by decide, by simp [fig1Lb2Nat]⟩
      have h35 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 1).Adj 3 5 :=
        (fig1_vr_adj_iff 1 3 5).mpr ⟨by decide, by simp [fig1Lb2Nat]⟩
      have h3x : ∀ x : Fin 6, x = 3 ∨ x = 4 ∨ x = 5 →
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 1).Reachable 3 x := by
        rintro x (rfl | rfl | rfl); exacts [.rfl, h34.reachable, h35.reachable]
      exact (h3x u hu).symm.trans (h3x v hv)

private lemma fig1_vr32_reach_iff (u v : Fin 6) :
    (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Reachable u v ↔
      ((u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
      ((u = 3 ∨ u = 4 ∨ u = 5) ∧ (v = 3 ∨ v = 4 ∨ v = 5)) := by
  constructor
  · intro ⟨p⟩; induction p with
    | nil => rename_i a; fin_cases a <;> decide
    | @cons a b c hadj _ ih =>
      rw [fig1_vr_adj_iff] at hadj
      have hab : ((a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 0 ∨ b = 1 ∨ b = 2)) ∨
          ((a = 3 ∨ a = 4 ∨ a = 5) ∧ (b = 3 ∨ b = 4 ∨ b = 5)) := by
        fin_cases a <;> fin_cases b <;> simp_all [fig1Lb2Nat] <;> norm_num at hadj
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · have h01 :
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Adj 0 1 :=
        (fig1_vr_adj_iff (3 / 2) 0 1).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
      have h02 :
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Adj 0 2 :=
        (fig1_vr_adj_iff (3 / 2) 0 2).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
      have h0x : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 →
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Reachable 0 x :=
        by rintro x (rfl | rfl | rfl); exacts [.rfl, h01.reachable, h02.reachable]
      exact (h0x u hu).symm.trans (h0x v hv)
    · have h34 :
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Adj 3 4 :=
        (fig1_vr_adj_iff (3 / 2) 3 4).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
      have h35 :
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Adj 3 5 :=
        (fig1_vr_adj_iff (3 / 2) 3 5).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
      have h3x : ∀ x : Fin 6, x = 3 ∨ x = 4 ∨ x = 5 →
          (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Reachable 3 x :=
        by rintro x (rfl | rfl | rfl); exacts [.rfl, h34.reachable, h35.reachable]
      exact (h3x u hu).symm.trans (h3x v hv)

private def cdefVert : Fin 3 → Fin 6 := ![3, 4, 5]
private def cdefENat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 3 else 1
private def cdefLbNat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 2 else 1
private def cdefδNat (a b : Fin 3) : ℕ := if a = b then 0 else 1

private lemma fig1_Cdef_tau {ε : ℝ} (C : VrCluster figureOneGraph figureOneWeight ε)
    (hsupp : C.supp = {3, 4, 5}) :
    clusterAugmentationFactor figureOneGraph figureOneWeight ε C = 2 := by
  classical
  have hconnC := connected_induce_vrCluster connected_figureOneGraph isPosEdgeWeight_figureOneWeight
    ε C
  let f : C.supp → Fin 3 := fun x ↦ if x.1 = 3 then 0 else if x.1 = 4 then 1 else 2
  let g : Fin 3 → C.supp := fun i ↦ ⟨cdefVert i, by rw [hsupp]; fin_cases i <;> simp [cdefVert]⟩
  let e : C.supp ≃ Fin 3 :=
    { toFun := f, invFun := g,
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' : x ∈ ({3, 4, 5} : Set (Fin 6)) := hsupp ▸ hx
        rcases hx' with rfl | rfl | rfl <;> rfl,
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hval : ∀ a : Fin 3, (e.symm a).1 = cdefVert a := fun _ ↦ rfl
  have hadj_e : ∀ a b : Fin 3, cdefENat a b ≠ 0 →
      figureOneGraph.Adj (e.symm a).1 (e.symm b).1 := fun a b hab ↦ by
    rw [hval, hval, fig1Graph_adj_iff]
    exact (by decide : ∀ x y : Fin 3, cdefENat x y ≠ 0 →
      fig1GraphBool (cdefVert x) (cdefVert y) = true) a b hab
  have hw_e : ∀ a b : Fin 3, cdefENat a b ≠ 0 →
      figureOneWeight (e.symm a).1 (e.symm b).1 = (cdefENat a b : ℝ) * 1 := fun a b hab ↦ by
    rw [hval, hval, fig1_weight_eq]
    have hnat : fig1Edge2Nat (cdefVert a) (cdefVert b) = 2 * cdefENat a b :=
      (by decide : ∀ x y : Fin 3, cdefENat x y ≠ 0 →
        fig1Edge2Nat (cdefVert x) (cdefVert y) = 2 * cdefENat x y) a b hab
    rw [hnat, Nat.cast_mul]; ring
  have htri : ∀ a b c : Fin 3, (figureOneGraph.induce C.supp).Adj (e.symm a) (e.symm b) →
      cdefLbNat a c ≤ cdefENat a b + cdefLbNat b c := fun a b c hadj ↦ by
    have hadj' : fig1GraphBool (cdefVert a) (cdefVert b) = true := (fig1Graph_adj_iff _ _).mp hadj
    exact (by decide : ∀ x y z : Fin 3, fig1GraphBool (cdefVert x) (cdefVert y) = true →
      cdefLbNat x z ≤ cdefENat x y + cdefLbNat y z) a b c hadj'
  have hwe : ∀ a b : Fin 3, (figureOneGraph.induce C.supp).Adj (e.symm a) (e.symm b) →
      figureOneWeight (e.symm a).1 (e.symm b).1 = (cdefENat a b : ℝ) * 1 := fun a b hadj ↦ by
    have hadj' : fig1GraphBool (cdefVert a) (cdefVert b) = true := (fig1Graph_adj_iff _ _).mp hadj
    rw [hval, hval, fig1_weight_eq]
    have hnat : fig1Edge2Nat (cdefVert a) (cdefVert b) = 2 * cdefENat a b :=
      (by decide : ∀ x y : Fin 3, fig1GraphBool (cdefVert x) (cdefVert y) = true →
        fig1Edge2Nat (cdefVert x) (cdefVert y) = 2 * cdefENat x y) a b hadj'
    rw [hnat, Nat.cast_mul]; ring
  have hdist : ∀ x y : C.supp,
      clusterDist figureOneGraph figureOneWeight ε C x y = (cdefLbNat (e x) (e y) : ℝ) * 1 :=
    fun x y ↦ induced_weightedDist_fin isPosEdgeWeight_figureOneWeight hconnC e zero_le_one
      hadj_e hw_e (by decide) (by decide) htri hwe x y
  let d3 : Fin 3 → Fin 3 → ℝ := fun a b ↦ (cdefLbNat a b : ℝ) * 1
  have hsub3 : ∀ a b : Fin 3, subdominantUltrametric d3 a b = (cdefδNat a b : ℝ) * 1 :=
    subdominantUltrametric_eq_nat_scale one_pos (fun _ _ ↦ rfl) (by decide)
      (by decide) (by decide) (by decide)
  have htau3 : dominantAugmentationFactor d3 = 2 := by
    refine dominantAugmentationFactor_eq_of_le_of_exists (fun a b hab ↦ ?_)
      (u₀ := 1) (v₀ := 2) (by decide) ?_
    · rw [hsub3]; dsimp [d3]; rw [mul_one, mul_one]
      have hpos : (0 : ℝ) < (cdefδNat a b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        ((by decide : ∀ x y : Fin 3, x ≠ y → cdefδNat x y ≠ 0) a b hab))
      rw [div_le_iff₀ hpos]
      exact_mod_cast (by decide : ∀ x y : Fin 3, x ≠ y → cdefLbNat x y ≤ 2 * cdefδNat x y) a b hab
    · rw [hsub3]; norm_num [d3, cdefLbNat, cdefδNat]
  rw [clusterAugmentationFactor_def]
  exact (dominantAugmentationFactor_congr_inst e hdist).trans htau3

private def cabcVert : Fin 3 → Fin 6 := ![0, 1, 2]
private def cabcENat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3 else 9
private def cabcLbNat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3 else 5
private def cabcδNat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2 else 3

private lemma fig1_Cabc_tau (C : VrCluster figureOneGraph figureOneWeight (3 / 2))
    (hsupp : C.supp = {0, 1, 2}) :
    clusterAugmentationFactor figureOneGraph figureOneWeight (3 / 2) C = 5 / 3 := by
  classical
  have hconnC := connected_induce_vrCluster connected_figureOneGraph isPosEdgeWeight_figureOneWeight
    (3 / 2) C
  let f : C.supp → Fin 3 := fun x ↦ if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
  let g : Fin 3 → C.supp := fun i ↦ ⟨cabcVert i, by rw [hsupp]; fin_cases i <;> simp [cabcVert]⟩
  let e : C.supp ≃ Fin 3 :=
    { toFun := f, invFun := g,
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' : x ∈ ({0, 1, 2} : Set (Fin 6)) := hsupp ▸ hx
        rcases hx' with rfl | rfl | rfl <;> rfl,
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hval : ∀ a : Fin 3, (e.symm a).1 = cabcVert a := fun _ ↦ rfl
  have hadj_e : ∀ a b : Fin 3, cabcENat a b ≠ 0 →
      figureOneGraph.Adj (e.symm a).1 (e.symm b).1 := fun a b hab ↦ by
    rw [hval, hval, fig1Graph_adj_iff]
    exact (by decide : ∀ x y : Fin 3, cabcENat x y ≠ 0 →
      fig1GraphBool (cabcVert x) (cabcVert y) = true) a b hab
  have hw_e : ∀ a b : Fin 3, cabcENat a b ≠ 0 →
      figureOneWeight (e.symm a).1 (e.symm b).1 = (cabcENat a b : ℝ) * (1 / 2) := fun a b hab ↦ by
    rw [hval, hval, fig1_weight_eq]
    have hnat : fig1Edge2Nat (cabcVert a) (cabcVert b) = cabcENat a b :=
      (by decide : ∀ x y : Fin 3, cabcENat x y ≠ 0 →
        fig1Edge2Nat (cabcVert x) (cabcVert y) = cabcENat x y) a b hab
    rw [hnat]
  have htri : ∀ a b c : Fin 3, (figureOneGraph.induce C.supp).Adj (e.symm a) (e.symm b) →
      cabcLbNat a c ≤ cabcENat a b + cabcLbNat b c := fun a b c hadj ↦ by
    have hadj' : fig1GraphBool (cabcVert a) (cabcVert b) = true := (fig1Graph_adj_iff _ _).mp hadj
    exact (by decide : ∀ x y z : Fin 3, fig1GraphBool (cabcVert x) (cabcVert y) = true →
      cabcLbNat x z ≤ cabcENat x y + cabcLbNat y z) a b c hadj'
  have hwe : ∀ a b : Fin 3, (figureOneGraph.induce C.supp).Adj (e.symm a) (e.symm b) →
      figureOneWeight (e.symm a).1 (e.symm b).1 = (cabcENat a b : ℝ) * (1 / 2) := fun a b hadj ↦ by
    have hadj' : fig1GraphBool (cabcVert a) (cabcVert b) = true := (fig1Graph_adj_iff _ _).mp hadj
    rw [hval, hval, fig1_weight_eq]
    have hnat : fig1Edge2Nat (cabcVert a) (cabcVert b) = cabcENat a b :=
      (by decide : ∀ x y : Fin 3, fig1GraphBool (cabcVert x) (cabcVert y) = true →
        fig1Edge2Nat (cabcVert x) (cabcVert y) = cabcENat x y) a b hadj'
    rw [hnat]
  have hdist : ∀ x y : C.supp,
      clusterDist figureOneGraph figureOneWeight (3 / 2) C x y =
        (cabcLbNat (e x) (e y) : ℝ) * (1 / 2) :=
    fun x y ↦ induced_weightedDist_fin isPosEdgeWeight_figureOneWeight hconnC e (by norm_num)
      hadj_e hw_e (by decide) (by decide) htri hwe x y
  let d3 : Fin 3 → Fin 3 → ℝ := fun a b ↦ (cabcLbNat a b : ℝ) * (1 / 2)
  have hsub3 : ∀ a b : Fin 3, subdominantUltrametric d3 a b = (cabcδNat a b : ℝ) * (1 / 2) :=
    subdominantUltrametric_eq_nat_scale (by norm_num) (fun _ _ ↦ rfl) (by decide)
      (by decide) (by decide) (by decide)
  have htau3 : dominantAugmentationFactor d3 = 5 / 3 := by
    refine dominantAugmentationFactor_eq_of_le_of_exists (fun a b hab ↦ ?_)
      (u₀ := 1) (v₀ := 2) (by decide) ?_
    · rw [hsub3]; dsimp [d3]
      have hpos : (0 : ℝ) < (cabcδNat a b : ℝ) * (1 / 2) := mul_pos (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero ((by decide : ∀ x y : Fin 3, x ≠ y → cabcδNat x y ≠ 0) a b hab)))
        (by norm_num)
      rw [div_le_iff₀ hpos]
      have hnat : (cabcLbNat a b : ℝ) * 3 ≤ 5 * (cabcδNat a b : ℝ) := by
        exact_mod_cast (by decide : ∀ x y : Fin 3, x ≠ y → cabcLbNat x y * 3 ≤ 5 * cabcδNat x y)
          a b hab
      linarith
    · rw [hsub3]; norm_num [d3, cabcLbNat, cabcδNat]
  rw [clusterAugmentationFactor_def]
  exact (dominantAugmentationFactor_congr_inst e hdist).trans htau3

private lemma fig1_H1_wt_eq {C₁ C₂ : VrCluster figureOneGraph figureOneWeight 1}
    (hne : C₁ ≠ C₂) {u₀ v₀ : Fin 6} (hC₁ : vrClusterMk figureOneGraph figureOneWeight 1 u₀ = C₁)
    (hC₂ : vrClusterMk figureOneGraph figureOneWeight 1 v₀ = C₂)
    (hadj0 : figureOneGraph.Adj u₀ v₀)
    (hmin : ∀ u ∈ C₁.supp, ∀ v ∈ C₂.supp, figureOneGraph.Adj u v →
      figureOneWeight u₀ v₀ ≤ figureOneWeight u v) :
    quotientEdgeWeight figureOneGraph figureOneWeight 1 C₁ C₂ = figureOneWeight u₀ v₀ := by
  have hadj : (quotientGraph figureOneGraph figureOneWeight 1).Adj C₁ C₂ :=
    (quotientGraph_adj _ _ _ _ _).mpr ⟨hne, u₀, hC₁, v₀, hC₂, hadj0⟩
  refine le_antisymm (quotientEdgeWeight_le_of_adj hne hC₁ hC₂ hadj0) ?_
  obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_eq_quotientEdgeWeight_of_adj figureOneWeight hadj
  exact heq ▸ hmin u hu v hv huv

/-- Exact quotient graph `H₁` edge weights from Figure 1 (right): `w(ac, b) = 3 / 2`,
`w(b, def) = 2`, and `w(ac, def) = 3`. -/
theorem figureOne_H1_quotientWeights :
    let Cac := vrClusterMk figureOneGraph figureOneWeight 1 0
    let Cb := vrClusterMk figureOneGraph figureOneWeight 1 1
    let Cdef := vrClusterMk figureOneGraph figureOneWeight 1 3
    quotientEdgeWeight figureOneGraph figureOneWeight 1 Cac Cb = 3 / 2 ∧
      quotientEdgeWeight figureOneGraph figureOneWeight 1 Cb Cdef = 2 ∧
      quotientEdgeWeight figureOneGraph figureOneWeight 1 Cac Cdef = 3 := by
  intro Cac Cb Cdef
  have h12 : Cac ≠ Cb := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr1_reach_iff]; decide
  have h23 : Cb ≠ Cdef := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr1_reach_iff]; decide
  have h13 : Cac ≠ Cdef := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr1_reach_iff]; decide
  have hs_ac : Cac.supp = {0, 2} := by
    simpa [Cac] using vrCluster_supp_eq figureOneGraph figureOneWeight 1 0 {0, 2} fun x ↦ by
      rw [fig1_vr1_reach_iff]; fin_cases x <;> decide
  have hs_b : Cb.supp = {1} := by
    simpa [Cb] using vrCluster_supp_eq figureOneGraph figureOneWeight 1 1 {1} fun x ↦ by
      rw [fig1_vr1_reach_iff]; fin_cases x <;> decide
  have hs_def : Cdef.supp = {3, 4, 5} := by
    simpa [Cdef] using vrCluster_supp_eq figureOneGraph figureOneWeight 1 3 {3, 4, 5} fun x ↦ by
      rw [fig1_vr1_reach_iff]; fin_cases x <;> decide
  refine ⟨?_, ?_, ?_⟩
  · have h := fig1_H1_wt_eq h12 (u₀ := 0) (v₀ := 1) rfl rfl (by simp [figureOneGraph])
      fun u hu v hv _ ↦ by
        rw [hs_ac] at hu; rw [hs_b] at hv
        rcases hu with rfl | rfl <;> rcases hv with rfl <;> norm_num [figureOneWeight]
    simpa [figureOneWeight] using h
  · have h := fig1_H1_wt_eq h23 (u₀ := 1) (v₀ := 3) rfl rfl (by simp [figureOneGraph])
      fun u hu v hv hadj ↦ by
        rw [hs_b] at hu; rw [hs_def] at hv
        have hadj' : fig1GraphBool u v = true := (fig1Graph_adj_iff u v).mp hadj
        rcases hu with rfl; rcases hv with rfl | rfl | rfl
        all_goals first | exact absurd hadj' (by decide) | norm_num [figureOneWeight]
    simpa [figureOneWeight] using h
  · have h := fig1_H1_wt_eq h13 (u₀ := 0) (v₀ := 5) rfl
        (vrClusterMk_eq_iff.mpr ((fig1_vr1_reach_iff 5 3).mpr (by decide)))
        (by simp [figureOneGraph]) fun u hu v hv hadj ↦ by
        rw [hs_ac] at hu; rw [hs_def] at hv
        have hadj' : fig1GraphBool u v = true := (fig1Graph_adj_iff u v).mp hadj
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact absurd hadj' (by decide) | norm_num [figureOneWeight]
    simpa [figureOneWeight] using h

private def h1wNat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 4 else 6

private def h1δNat (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3 else 4

/-- At `ε = 1` on `figureOneGraph`, `Φ(1) = 9 / 4` (`2 1/4`, matching line 894). -/
theorem phiObjective_figureOne_one :
    phiObjective figureOneGraph figureOneWeight 1 = 9 / 4 := by
  classical
  let Cac := vrClusterMk figureOneGraph figureOneWeight 1 0
  let Cb := vrClusterMk figureOneGraph figureOneWeight 1 1
  let Cdef := vrClusterMk figureOneGraph figureOneWeight 1 3
  have h12 : Cac ≠ Cb := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr1_reach_iff]; decide
  have h23 : Cb ≠ Cdef := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr1_reach_iff]; decide
  have h13 : Cac ≠ Cdef := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr1_reach_iff]; decide
  have huniv : (Finset.univ : Finset (VrCluster figureOneGraph figureOneWeight 1)) =
      {Cac, Cb, Cdef} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨u, rfl⟩ := C.exists_rep
    have hmk : ∀ x : Fin 6,
        Quot.mk (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 1).Reachable x =
          vrClusterMk figureOneGraph figureOneWeight 1 x := fun _ ↦ rfl
    rw [hmk]; fin_cases u <;> simp only [Cac, Cb, Cdef, vrClusterMk_eq_iff, fig1_vr1_reach_iff] <;>
      decide
  have hs_ac : Cac.supp = {0, 2} := by
    simpa [Cac] using vrCluster_supp_eq figureOneGraph figureOneWeight 1 0 {0, 2} fun x ↦ by
      rw [fig1_vr1_reach_iff]; fin_cases x <;> decide
  have hs_b : Cb.supp = {1} := by
    simpa [Cb] using vrCluster_supp_eq figureOneGraph figureOneWeight 1 1 {1} fun x ↦ by
      rw [fig1_vr1_reach_iff]; fin_cases x <;> decide
  have hs_def : Cdef.supp = {3, 4, 5} := by
    simpa [Cdef] using vrCluster_supp_eq figureOneGraph figureOneWeight 1 3 {3, 4, 5} fun x ↦ by
      rw [fig1_vr1_reach_iff]; fin_cases x <;> decide
  let f : VrCluster figureOneGraph figureOneWeight 1 → Fin 3 :=
    fun C ↦ if C = Cac then 0 else if C = Cb then 1 else 2
  let g : Fin 3 → VrCluster figureOneGraph figureOneWeight 1 := fun i ↦ match i with
    | 0 => Cac
    | 1 => Cb
    | 2 => Cdef
  let eQ : VrCluster figureOneGraph figureOneWeight 1 ≃ Fin 3 :=
    { toFun := f, invFun := g,
      left_inv := fun C ↦ by
        have hC : C = Cac ∨ C = Cb ∨ C = Cdef := by
          have hm : C ∈ ({Cac, Cb, Cdef} : Finset _) := huniv ▸ Finset.mem_univ C
          simpa [or_assoc] using hm
        rcases hC with rfl | rfl | rfl <;> simp [f, g, h12.symm, h13.symm, h23.symm],
      right_inv := fun i ↦ by fin_cases i <;> simp [f, g, h12.symm, h13.symm, h23.symm] }
  have hQ_top : quotientGraph figureOneGraph figureOneWeight 1 = ⊤ := by
    ext C₁ C₂; simp only [quotientGraph_adj, SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
    have hC₁ : C₁ = Cac ∨ C₁ = Cb ∨ C₁ = Cdef := by
      have hm : C₁ ∈ ({Cac, Cb, Cdef} : Finset _) := huniv ▸ Finset.mem_univ C₁
      simpa [or_assoc] using hm
    have hC₂ : C₂ = Cac ∨ C₂ = Cb ∨ C₂ = Cdef := by
      have hm : C₂ ∈ ({Cac, Cb, Cdef} : Finset _) := huniv ▸ Finset.mem_univ C₂
      simpa [or_assoc] using hm
    rcases hC₁ with rfl | rfl | rfl <;> rcases hC₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨0, by rw [mem_vrCluster_supp_iff], 1, by rw [mem_vrCluster_supp_iff],
        by simp [figureOneGraph]⟩
    · exact ⟨0, by rw [mem_vrCluster_supp_iff], 5, by
        rw [hs_def]; simp, by simp [figureOneGraph]⟩
    · exact ⟨1, by rw [mem_vrCluster_supp_iff], 0, by rw [mem_vrCluster_supp_iff],
        by simp [figureOneGraph]⟩
    · exact absurd rfl hne
    · exact ⟨1, by rw [mem_vrCluster_supp_iff], 3, by rw [mem_vrCluster_supp_iff],
        by simp [figureOneGraph]⟩
    · exact ⟨5, by rw [hs_def]; simp, 0, by rw [mem_vrCluster_supp_iff],
        by simp [figureOneGraph]⟩
    · exact ⟨3, by rw [mem_vrCluster_supp_iff], 1, by rw [mem_vrCluster_supp_iff],
        by simp [figureOneGraph]⟩
    · exact absurd rfl hne
  have hQ_wt_symm : ∀ a b, quotientEdgeWeight figureOneGraph figureOneWeight 1 a b =
      quotientEdgeWeight figureOneGraph figureOneWeight 1 b a :=
    (isPosEdgeWeight_quotientEdgeWeight isPosEdgeWeight_figureOneWeight 1).symm
  obtain ⟨hw12, hw23, hw13⟩ := figureOne_H1_quotientWeights
  change quotientEdgeWeight figureOneGraph figureOneWeight 1 Cac Cb = 3 / 2 at hw12
  change quotientEdgeWeight figureOneGraph figureOneWeight 1 Cb Cdef = 2 at hw23
  change quotientEdgeWeight figureOneGraph figureOneWeight 1 Cac Cdef = 3 at hw13
  have hQ_wt : ∀ a b : Fin 3,
      quotientEdgeWeight figureOneGraph figureOneWeight 1 (g a) (g b) =
        (h1wNat a b : ℝ) * (1 / 2) := fun a b ↦ by
    fin_cases a <;> fin_cases b
    · simp [g, h1wNat]
    · simp only [g, h1wNat]; norm_num [hw12]
    · simp only [g, h1wNat]; norm_num [hw13]
    · rw [hQ_wt_symm]; simp only [g, h1wNat]; norm_num [hw12]
    · simp [g, h1wNat]
    · simp only [g, h1wNat]; norm_num [hw23]
    · rw [hQ_wt_symm]; simp only [g, h1wNat]; norm_num [hw13]
    · rw [hQ_wt_symm]; simp only [g, h1wNat]; norm_num [hw23]
    · simp [g, h1wNat]
  let dH3 : Fin 3 → Fin 3 → ℝ := fun a b ↦ (h1wNat a b : ℝ) * (1 / 2)
  have hdH3 : IsFiniteMetricOn dH3 := by
    refine isFiniteMetricOn_iff _ |>.mpr ⟨fun x ↦ by simp [dH3, h1wNat],
      fun x y hxy ↦ mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        ((by decide : ∀ a b : Fin 3, a ≠ b → h1wNat a b ≠ 0) x y hxy))) (by norm_num),
      fun x y ↦ by
        dsimp [dH3]; rw [(by decide : ∀ a b : Fin 3, h1wNat a b = h1wNat b a) x y],
      fun x y z ↦ ?_⟩
    have hnat := (by decide : ∀ a b c : Fin 3, h1wNat a c ≤ h1wNat a b + h1wNat b c) x y z
    have hcast : (h1wNat x z : ℝ) ≤ (h1wNat x y : ℝ) + (h1wNat y z : ℝ) := by exact_mod_cast hnat
    dsimp [dH3]; linarith
  have hQ_dist_eq : ∀ C₁ C₂ : VrCluster figureOneGraph figureOneWeight 1,
      quotientDist figureOneGraph figureOneWeight 1 C₁ C₂ = dH3 (eQ C₁) (eQ C₂) := by
    intro C₁ C₂
    let iso : quotientGraph figureOneGraph figureOneWeight 1 ≃g (⊤ : SimpleGraph (Fin 3)) :=
      { toEquiv := eQ, map_rel_iff' := by intro a b; rw [hQ_top]; simp [eQ.injective.eq_iff] }
    have hwt_iso : ∀ ⦃x y : VrCluster figureOneGraph figureOneWeight 1⦄,
        (quotientGraph figureOneGraph figureOneWeight 1).Adj x y →
          quotientEdgeWeight figureOneGraph figureOneWeight 1 x y = dH3 (eQ x) (eQ y) := by
      intro x y _; have hx := eQ.left_inv x; have hy := eQ.left_inv y
      conv_lhs => rw [← hx, ← hy]
      exact hQ_wt (eQ x) (eQ y)
    have hwalk : ∀ {a b} (p : (quotientGraph figureOneGraph figureOneWeight 1).Walk a b),
        (p.map iso.toHom).weight dH3 =
          p.weight (quotientEdgeWeight figureOneGraph figureOneWeight 1) := fun p ↦ by
      induction p with
      | nil => simp
      | cons hadj _ ih => simp [ih, hwt_iso hadj, iso]
    have hwalk_symm : ∀ {a b} (p : (⊤ : SimpleGraph (Fin 3)).Walk a b),
        (p.map iso.symm.toHom).weight (quotientEdgeWeight figureOneGraph figureOneWeight 1) =
          p.weight dH3 := by
      intro a b p; induction p with
      | nil => simp
      | @cons u v _ hadj q ih =>
        have hadj' := iso.symm.map_rel_iff.mpr hadj
        have he := hwt_iso hadj'
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.weight_cons, ih]
        change quotientEdgeWeight figureOneGraph figureOneWeight 1 (iso.symm u) (iso.symm v) +
            q.weight dH3 = dH3 u v + q.weight dH3
        rw [he]
        simp [iso]
    have hdist_top : (quotientGraph figureOneGraph figureOneWeight 1).weightedDist
        (quotientEdgeWeight figureOneGraph figureOneWeight 1) C₁ C₂ =
          (⊤ : SimpleGraph (Fin 3)).weightedDist dH3 (eQ C₁) (eQ C₂) := by
      rw [SimpleGraph.weightedDist_def, SimpleGraph.weightedDist_def]
      congr 1; ext r; refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.map iso.toHom, (hwalk p).trans hp⟩,
        fun ⟨q, hq⟩ ↦ ?_⟩
      refine ⟨(q.map iso.symm.toHom).copy (eQ.left_inv C₁) (eQ.left_inv C₂), ?_⟩
      have hcopy : ∀ {u v} (s : (quotientGraph figureOneGraph figureOneWeight 1).Walk u v)
          (hu : u = C₁) (hv : v = C₂),
          (s.copy hu hv).weight (quotientEdgeWeight figureOneGraph figureOneWeight 1) =
            s.weight (quotientEdgeWeight figureOneGraph figureOneWeight 1) := by
        rintro _ _ s rfl rfl; rfl
      exact (hcopy _ _ _).trans ((hwalk_symm q).trans hq)
    rw [quotientDist_def, hdist_top, top_weightedDist_eq_of_isFiniteMetricOn hdH3]
  have hsub3 : ∀ a b : Fin 3, subdominantUltrametric dH3 a b = (h1δNat a b : ℝ) * (1 / 2) :=
    subdominantUltrametric_eq_nat_scale (by norm_num) (fun _ _ ↦ rfl) (by decide)
      (by decide) (by decide) (by decide)
  have htau3 : dominantAugmentationFactor dH3 = 3 / 2 := by
    refine dominantAugmentationFactor_eq_of_le_of_exists (fun a b hab ↦ ?_)
      (u₀ := 0) (v₀ := 2) (by decide) ?_
    · rw [hsub3]; dsimp [dH3]
      have hpos : (0 : ℝ) < (h1δNat a b : ℝ) * (1 / 2) := mul_pos (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero ((by decide : ∀ x y : Fin 3, x ≠ y → h1δNat x y ≠ 0) a b hab)))
        (by norm_num)
      rw [div_le_iff₀ hpos]
      have hnat : (h1wNat a b : ℝ) * 2 ≤ 3 * (h1δNat a b : ℝ) := by
        exact_mod_cast (by decide : ∀ x y : Fin 3, x ≠ y → h1wNat x y * 2 ≤ 3 * h1δNat x y) a b hab
      linarith
    · rw [hsub3]; norm_num [dH3, h1wNat, h1δNat]
  have htauQ : quotientAugmentationFactor figureOneGraph figureOneWeight 1 = 3 / 2 := by
    rw [quotientAugmentationFactor_def]
    exact (dominantAugmentationFactor_congr_inst eQ hQ_dist_eq).trans htau3
  have htau_ac : clusterAugmentationFactor figureOneGraph figureOneWeight 1 Cac = 1 :=
    clusterAugmentationFactor_eq_one_of_pair connected_figureOneGraph
      isPosEdgeWeight_figureOneWeight 1 Cac (by decide) hs_ac
  have htau_b : clusterAugmentationFactor figureOneGraph figureOneWeight 1 Cb = 0 :=
    clusterAugmentationFactor_of_singleton Cb hs_b
  have htau_def : clusterAugmentationFactor figureOneGraph figureOneWeight 1 Cdef = 2 :=
    fig1_Cdef_tau Cdef hs_def
  rw [phiObjective_eq, htauQ, huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    htau_ac, htau_b, htau_def]
  · norm_num
  · simp [h23]
  · simp [h12, h13]

/-- At `ε = 3 / 2` on `figureOneGraph`, `Φ(3 / 2) = 13 / 9` (refuting `845` on line 896). -/
theorem phiObjective_figureOne_three_halves :
    phiObjective figureOneGraph figureOneWeight (3 / 2) = 13 / 9 := by
  classical
  let Cabc := vrClusterMk figureOneGraph figureOneWeight (3 / 2) 0
  let Cdef := vrClusterMk figureOneGraph figureOneWeight (3 / 2) 3
  have hne : Cabc ≠ Cdef := by rw [ne_eq, vrClusterMk_eq_iff, fig1_vr32_reach_iff]; decide
  have huniv : (Finset.univ : Finset (VrCluster figureOneGraph figureOneWeight (3 / 2))) =
      {Cabc, Cdef} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨u, rfl⟩ := C.exists_rep
    have hmk : ∀ x : Fin 6,
        Quot.mk (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) (3 / 2)).Reachable
          x = vrClusterMk figureOneGraph figureOneWeight (3 / 2) x := fun _ ↦ rfl
    rw [hmk]; fin_cases u <;> simp only [Cabc, Cdef, vrClusterMk_eq_iff, fig1_vr32_reach_iff] <;>
      decide
  have hs_abc : Cabc.supp = {0, 1, 2} := by
    simpa [Cabc] using vrCluster_supp_eq figureOneGraph figureOneWeight (3 / 2) 0 {0, 1, 2}
      fun x ↦ by rw [fig1_vr32_reach_iff]; fin_cases x <;> decide
  have hs_def : Cdef.supp = {3, 4, 5} := by
    simpa [Cdef] using vrCluster_supp_eq figureOneGraph figureOneWeight (3 / 2) 3 {3, 4, 5}
      fun x ↦ by rw [fig1_vr32_reach_iff]; fin_cases x <;> decide
  have : Nontrivial (VrCluster figureOneGraph figureOneWeight (3 / 2)) := ⟨⟨Cabc, Cdef, hne⟩⟩
  have hQ_ultra := isUltrametricOn_of_pair
    (isFiniteMetricOn_quotientDist connected_figureOneGraph isPosEdgeWeight_figureOneWeight (3 / 2))
    (u := Cabc) (v := Cdef) fun C ↦ by
      have hm : C ∈ ({Cabc, Cdef} : Finset _) := huniv ▸ Finset.mem_univ C
      simpa using hm
  have htauQ : quotientAugmentationFactor figureOneGraph figureOneWeight (3 / 2) = 1 := by
    rw [quotientAugmentationFactor_def]
    exact dominantAugmentationFactor_eq_one_of_ultra hQ_ultra
  rw [phiObjective_eq, htauQ, huniv, Finset.sum_pair hne, fig1_Cabc_tau Cabc hs_abc,
    fig1_Cdef_tau Cdef hs_def]
  norm_num

/-- At `ε = 2` on `figureOneGraph`, `Φ(2) = 65 / 16` (refuting `493.8` on line 899). -/
theorem phiObjective_figureOne_two :
    phiObjective figureOneGraph figureOneWeight 2 = 65 / 16 := by
  have hvr_conn :
      (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Connected := by
    have h01 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Adj 0 1 :=
      (fig1_vr_adj_iff 2 0 1).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
    have h02 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Adj 0 2 :=
      (fig1_vr_adj_iff 2 0 2).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
    have h13 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Adj 1 3 :=
      (fig1_vr_adj_iff 2 1 3).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
    have h34 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Adj 3 4 :=
      (fig1_vr_adj_iff 2 3 4).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
    have h35 : (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Adj 3 5 :=
      (fig1_vr_adj_iff 2 3 5).mpr ⟨by decide, by norm_num [fig1Lb2Nat]⟩
    have hr0 : ∀ x : Fin 6,
        (vietorisRipsGraph (figureOneGraph.weightedDist figureOneWeight) 2).Reachable 0 x := by
      intro x; fin_cases x
      · exact .rfl
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
      · exact h01.reachable.trans (h13.reachable.trans h34.reachable)
      · exact h01.reachable.trans (h13.reachable.trans h35.reachable)
    exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  rw [phiObjective_of_vr_connected hvr_conn]
  have hsub : ∀ u v : Fin 6,
      subdominantUltrametric (figureOneGraph.weightedDist figureOneWeight) u v =
        (fig1Sub2Nat u v : ℝ) * (1 / 2) :=
    subdominantUltrametric_eq_nat_scale (by norm_num) fig1_weightedDist_eq
      (by decide) (by decide) (by decide) (by decide)
  have htau :
      dominantAugmentationFactor (figureOneGraph.weightedDist figureOneWeight) = 11 / 4 := by
    refine dominantAugmentationFactor_eq_of_le_of_exists (fun u v huv ↦ ?_)
      (u₀ := 2) (v₀ := 4) (by decide) ?_
    · rw [fig1_weightedDist_eq, hsub]
      have hpos : (0 : ℝ) < (fig1Sub2Nat u v : ℝ) * (1 / 2) := mul_pos (Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero ((by decide : ∀ a b : Fin 6, a ≠ b → fig1Sub2Nat a b ≠ 0) u v huv)))
        (by norm_num)
      rw [div_le_iff₀ hpos]
      have hnat : (fig1Lb2Nat u v : ℝ) * 4 ≤ 11 * (fig1Sub2Nat u v : ℝ) := by
        exact_mod_cast
          (by decide : ∀ a b : Fin 6, a ≠ b → fig1Lb2Nat a b * 4 ≤ 11 * fig1Sub2Nat a b) u v huv
      linarith
    · rw [fig1_weightedDist_eq, hsub]; norm_num [fig1Lb2Nat, fig1Sub2Nat]
  rw [htau]; norm_num

/-- On Figure 1 (`locUltraGraphs.tex`, lines 894–901), `ε = 3 / 2` IS the unique global minimizer
(`mstMinimiserOutput = {3 / 2}`, `Φ(3 / 2) = 13 / 9 < Φ(1) = 9 / 4 < Φ(2) = 65 / 16`), refuting
the claims that `Φ(1.5) = 845`, `Φ(2) = 493.8`, and `Φ(1) < Φ(1.5)`. -/
theorem figureOne_three_halves_optimal :
    mstMinimiserOutput figureOneGraph figureOneWeight figureOneTree = {3 / 2} ∧
      (∀ ε : ℝ, 0 ≤ ε →
        phiObjective figureOneGraph figureOneWeight (3 / 2) ≤
          phiObjective figureOneGraph figureOneWeight ε) ∧
      phiObjective figureOneGraph figureOneWeight (3 / 2) <
        phiObjective figureOneGraph figureOneWeight 1 ∧
      phiObjective figureOneGraph figureOneWeight 1 <
        phiObjective figureOneGraph figureOneWeight 2 := by
  have hmin : mstMinimiserOutput figureOneGraph figureOneWeight figureOneTree = {3 / 2} := by
    rw [mstMinimiserOutput_def, treeThresholds_figureOneTree]
    dsimp only []
    rw [runningMinAux_cons, phiObjective_figureOne_three_halves, phiObjective_figureOne_two]
    rw [ite_eq_left (by norm_num), runningMinAux_cons, phiObjective_figureOne_one]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), runningMinAux_nil]
  have hopt : ∀ ε : ℝ, 0 ≤ ε →
      phiObjective figureOneGraph figureOneWeight (3 / 2) ≤
        phiObjective figureOneGraph figureOneWeight ε := fun ε hε ↦
    phiObjective_le_of_mem_mstMinimiserOutput connected_figureOneGraph
      isPosEdgeWeight_figureOneWeight isMinSpanningTree_figureOneTree (by simp [hmin]) hε
  refine ⟨hmin, hopt, ?_, ?_⟩
  · rw [phiObjective_figureOne_three_halves, phiObjective_figureOne_one]; norm_num
  · rw [phiObjective_figureOne_one, phiObjective_figureOne_two]; norm_num

end Example32

end Papers.arxiv_2412_20591
