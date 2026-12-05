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
# Algorithm 3.4 Counterexample

Explicit 6-vertex positively weighted simple graph counterexample to the consecutive-step
comparison in literal Algorithm 3.4 (`locUltraGraphs.tex`, line 927) from
Patrick Erik Bradley, *Local ultrametric approximation of graph distance based Laplacian diffusion*
(`arXiv:2412.20591v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20591.alg34CounterexampleGraph`,
  `Papers.arxiv_2412_20591.alg34CounterexampleWeight`, and
  `Papers.arxiv_2412_20591.alg34CounterexampleTree`: 6-vertex graph `0..5` and its minimum
  spanning tree with descending thresholds `[10, 2, 1]`.
* `Papers.arxiv_2412_20591.phiObjective_alg34Counterexample_ten`,
  `Papers.arxiv_2412_20591.phiObjective_alg34Counterexample_two`,
  `Papers.arxiv_2412_20591.phiObjective_alg34Counterexample_one`, and
  `Papers.arxiv_2412_20591.literalAlg34Output_not_minimiser`: exact objective evaluations
  `Φ(10) = 2 < Φ(1) = 3 < Φ(2) = 13 / 4`, showing that `literalAlg34Output` returns `{1}`
  while `mstMinimiserOutput` returns the global minimizer `{10}`.

## Source correspondence

* Algorithm 3.4 (line 927) — `alg34CounterexampleGraph`,
  `alg34CounterexampleWeight`, `alg34CounterexampleTree`,
  `isMinSpanningTree_alg34CounterexampleTree`, `treeThresholds_alg34CounterexampleTree`,
  `phiObjective_alg34Counterexample_ten`, `phiObjective_alg34Counterexample_two`,
  `phiObjective_alg34Counterexample_one`, `literalAlg34Output_not_minimiser`
-/

@[expose] public section

namespace Papers.arxiv_2412_20591

/-! ### Finite graph and ultrametric helpers -/

section Alg34Helpers

private def a34WalkB {n : ℕ} (adjB : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | k + 1, u, v => u == v || (List.finRange n).any fun w ↦ adjB u w && a34WalkB adjB k w v

private lemma a34_reachable_of_walkB {n : ℕ} {H : SimpleGraph (Fin n)}
    {adjB : Fin n → Fin n → Bool} (hadj : ∀ u v, adjB u v = true → H.Adj u v)
    {k : ℕ} {u v : Fin n} (hw : a34WalkB adjB k u v = true) : H.Reachable u v := by
  induction k generalizing u with
  | zero => simp only [a34WalkB, beq_iff_eq] at hw; subst hw; exact .rfl
  | succ k ih =>
    simp only [a34WalkB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hw
    rcases hw with rfl | ⟨w, _, hw1, hw2⟩
    · exact .rfl
    · exact (hadj u w hw1).reachable.trans (ih hw2)

private lemma a34_not_reachable_del {n : ℕ} {T : SimpleGraph (Fin n)}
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

private lemma a34_isTree_of_cutSide {n : ℕ} [NeZero n] {T : SimpleGraph (Fin n)}
    {TBool : Fin n → Fin n → Bool} (hT_adj : ∀ u v, T.Adj u v ↔ TBool u v = true)
    (hreach0 : ∀ z : Fin n, a34WalkB TBool n 0 z = true)
    (cutSide : Fin n → Fin n → Fin n → Bool)
    (hdiff : ∀ x y : Fin n, TBool x y = true → cutSide x y x ≠ cutSide x y y)
    (hsame : ∀ x y a b : Fin n, TBool x y = true → TBool a b = true →
      ((a != x || b != y) && (a != y || b != x)) = true → cutSide x y a = cutSide x y b) :
    T.IsTree := by
  have hr0 : ∀ z : Fin n, T.Reachable 0 z := fun z ↦
    a34_reachable_of_walkB (fun u v h ↦ (hT_adj u v).mpr h) (hreach0 z)
  refine ⟨⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦
      SimpleGraph.isBridge_iff.mpr (a34_not_reachable_del hT_adj cutSide hdiff hsame hxy)⟩

private lemma a34_isMinSpanningTree_fin {n : ℕ} {G T : SimpleGraph (Fin n)}
    (hconn : G.Connected) {w : Fin n → Fin n → ℝ} (hw_symm : ∀ x y, w x y = w y x)
    (hT_tree : T.IsTree) {GBool TBool : Fin n → Fin n → Bool}
    (hG_adj : ∀ u v, G.Adj u v ↔ GBool u v = true)
    (hT_adj : ∀ u v, T.Adj u v ↔ TBool u v = true)
    (hsub : ∀ u v, TBool u v = true → GBool u v = true)
    {edgeNat : Fin n → Fin n → ℕ}
    (hw_eq : ∀ u v, G.Adj u v → w u v = (edgeNat u v : ℝ))
    (cutSide : Fin n → Fin n → Fin n → Bool)
    (hcut_conn : ∀ x y a b : Fin n, TBool x y = true → cutSide x y a = cutSide x y b →
      a34WalkB (fun u v ↦ TBool u v && ((u != x || v != y) && (u != y || v != x))) n a b = true)
    (hcut_le : ∀ x y a b : Fin n, TBool x y = true → GBool a b = true →
      cutSide x y a ≠ cutSide x y b → edgeNat x y ≤ edgeNat a b) :
    IsMinSpanningTree G w T := by
  have hTG : T ≤ G := fun u v h ↦ (hG_adj u v).mpr (hsub u v ((hT_adj u v).mp h))
  refine isMinSpanningTree_of_cut_le hconn hw_symm ⟨hTG, hT_tree⟩ fun x y a b hxy hab hnreach ↦ ?_
  have hxyt : TBool x y = true := (hT_adj x y).mp hxy
  have habg : GBool a b = true := (hG_adj a b).mp hab
  have hopp : cutSide x y a ≠ cutSide x y b := by
    intro heq; apply hnreach
    refine a34_reachable_of_walkB (fun u v huv ↦ ?_) (hcut_conn x y a b hxyt heq)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨(hT_adj u v).mpr huv.1, ?_⟩
    rcases huv.2 with ⟨h1, h2⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases h1 with hne | hne <;> exact hne rfl
    · rcases h2 with hne | hne <;> exact hne rfl
  rw [hw_eq x y (hTG hxy), hw_eq a b hab]
  exact Nat.cast_le.mpr (hcut_le x y a b hxyt habg hopp)

private lemma a34_weightedDist_eq_nat {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    {w : Fin n → Fin n → ℝ} (hw : G.IsPosEdgeWeight w)
    {edgeNat lbNat : Fin n → Fin n → ℕ}
    (hG_adj : ∀ u v, G.Adj u v ↔ edgeNat u v ≠ 0)
    (hw_eq : ∀ u v, G.Adj u v → w u v = (edgeNat u v : ℝ))
    (hlb0 : ∀ a : Fin n, lbNat a a = 0)
    (htri : ∀ x y z : Fin n, edgeNat x y ≠ 0 → lbNat x z ≤ edgeNat x y + lbNat y z)
    (hstep : ∀ u v : Fin n, u ≠ v →
      (List.finRange n).any (fun z ↦ (edgeNat u z != 0) && (edgeNat u z + lbNat z v == lbNat u v))
        = true)
    (u v : Fin n) : G.weightedDist w u v = (lbNat u v : ℝ) := by
  have hnn_adj : ∀ ⦃x y : Fin n⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  refine le_antisymm ?_ ?_
  · suffices h : ∀ k : ℕ, ∀ a b : Fin n, lbNat a b = k →
        G.weightedDist w a b ≤ (lbNat a b : ℝ) from h (lbNat u v) u v rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b hkab
      by_cases hab : a = b
      · subst hab; rw [SimpleGraph.weightedDist_self hnn_adj, hlb0, Nat.cast_zero]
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
          _ ≤ (edgeNat a z : ℝ) + (lbNat z b : ℝ) := add_le_add hadj_le hdz
          _ = (lbNat a b : ℝ) := by exact_mod_cast heq_sum
  · rw [SimpleGraph.weightedDist_def]
    refine le_csInf (let ⟨p⟩ := hconn u v; ⟨p.weight w, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
    have hwalk : ∀ {x y : Fin n} (q : G.Walk x y), (lbNat x y : ℝ) ≤ q.weight w := by
      intro x y q; induction q with
      | nil => simp [hlb0]
      | @cons a b c hadj _ ih =>
        rw [SimpleGraph.Walk.weight_cons, hw_eq a b hadj]
        have hle := htri a b c ((hG_adj a b).mp hadj)
        have hcast : (lbNat a c : ℝ) ≤ (edgeNat a b : ℝ) + (lbNat b c : ℝ) := by exact_mod_cast hle
        linarith
    exact hwalk p

private lemma a34_subdominant_eq_nat {n : ℕ}
    {dNat δNat : Fin n → Fin n → ℕ}
    {d : Fin n → Fin n → ℝ} (hd_eq : ∀ u v, d u v = (dNat u v : ℝ))
    (h0 : ∀ x : Fin n, δNat x x = 0)
    (htri : ∀ x y z : Fin n, δNat x z ≤ max (δNat x y) (δNat y z))
    (hle : ∀ x y : Fin n, δNat x y ≤ dNat x y)
    (hwalk : ∀ u v : Fin n,
      a34WalkB (fun x y ↦ (x != y) && (dNat x y <= δNat u v)) n u v = true)
    (u v : Fin n) : subdominantUltrametric d u v = (δNat u v : ℝ) := by
  let δ : Fin n → Fin n → ℝ := fun x y ↦ (δNat x y : ℝ)
  have hself : ∀ x, δ x x = 0 := fun x ↦ by simp [δ, h0]
  have hmax : ∀ x y z, δ x z ≤ max (δ x y) (δ y z) := fun x y z ↦ by
    rcases le_max_iff.mp (htri x y z) with h1 | h2
    · exact le_max_of_le_left (Nat.cast_le.mpr h1)
    · exact le_max_of_le_right (Nat.cast_le.mpr h2)
  have hδ_le_d : ∀ x y, δ x y ≤ d x y := fun x y ↦ by
    rw [hd_eq]; dsimp [δ]; exact_mod_cast hle x y
  refine le_antisymm ?_ (le_subdominantUltrametric_of_ultrametric hself hmax hδ_le_d u v)
  suffices h : ∀ k : ℕ, ∀ x y : Fin n,
      a34WalkB (fun a b ↦ (a != b) && (dNat a b <= δNat u v)) k x y = true →
      ∃ p : (⊤ : SimpleGraph (Fin n)).Walk x y, walkMaxEdge d p ≤ (δNat u v : ℝ) by
    obtain ⟨p, hp⟩ := h n u v (hwalk u v)
    exact (subdominantUltrametric_le_walkMaxEdge d p).trans hp
  intro k; induction k with
  | zero =>
    intro x y hx
    simp only [a34WalkB, beq_iff_eq] at hx; subst hx
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    rw [walkMaxEdge_nil]; positivity
  | succ k ih =>
    intro x y hx
    simp only [a34WalkB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq] at hx
    rcases hx with rfl | ⟨w, _, ⟨hxw, hdxw⟩, hwy⟩
    · refine ⟨SimpleGraph.Walk.nil, ?_⟩
      rw [walkMaxEdge_nil]; positivity
    · obtain ⟨p, hp⟩ := ih w y hwy
      refine ⟨SimpleGraph.Walk.cons ((SimpleGraph.top_adj x w).mpr hxw) p, ?_⟩
      rw [walkMaxEdge_cons, hd_eq]
      exact max_le (Nat.cast_le.mpr hdxw) hp

private lemma a34_subdominant_congr {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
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

private lemma a34_domFac_congr {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (e : X₁ ≃ X₂) {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ} (hd : ∀ x y, d₁ x y = d₂ (e x) (e y)) :
    dominantAugmentationFactor d₁ = dominantAugmentationFactor d₂ := by
  by_cases hnt : Nontrivial X₁
  · have : Nontrivial X₂ := e.injective.nontrivial
    refine le_antisymm (dominantAugmentationFactor_le d₁ fun x y hxy ↦ ?_)
      (dominantAugmentationFactor_le d₂ fun a b hab ↦ ?_)
    · rw [hd x y, a34_subdominant_congr e hd x y]
      exact le_dominantAugmentationFactor_of_ne d₂ (e.injective.ne hxy)
    · rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← hd (e.symm a) (e.symm b),
        ← a34_subdominant_congr e hd (e.symm a) (e.symm b)]
      exact le_dominantAugmentationFactor_of_ne d₁ (e.symm.injective.ne hab)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let _ : Subsingleton X₂ := e.symm.injective.subsingleton
    rw [dominantAugmentationFactor_of_subsingleton, dominantAugmentationFactor_of_subsingleton]

private lemma a34_domFac_congr_inst {X₁ X₂ : Type*}
    {inst₁ : Fintype X₁} [inst₂ : Fintype X₂]
    (e : X₁ ≃ X₂) {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ} (hd : ∀ x y, d₁ x y = d₂ (e x) (e y)) :
    @dominantAugmentationFactor X₁ inst₁ d₁ = @dominantAugmentationFactor X₂ inst₂ d₂ :=
  let _ := inst₁
  a34_domFac_congr e hd

private lemma a34_domFac_eq {W : Type*} [Fintype W] [Nontrivial W]
    {d : W → W → ℝ} {r : ℝ}
    (hle : ∀ u v : W, u ≠ v → d u v / subdominantUltrametric d u v ≤ r)
    {u₀ v₀ : W} (hne₀ : u₀ ≠ v₀) (heq₀ : d u₀ v₀ / subdominantUltrametric d u₀ v₀ = r) :
    dominantAugmentationFactor d = r :=
  le_antisymm (dominantAugmentationFactor_le d fun _ _ huv ↦ hle _ _ huv)
    (heq₀ ▸ le_dominantAugmentationFactor_of_ne d hne₀)

private lemma a34_vrCluster_supp_eq {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ)
    (ε : ℝ) (u : Fin n) (S : Finset (Fin n))
    (h : ∀ x : Fin n, (vietorisRipsGraph (G.weightedDist w) ε).Reachable u x ↔ x ∈ S) :
    (vrClusterMk G w ε u).supp = S := by
  ext x; rw [mem_vrCluster_supp_iff, vrClusterMk_eq_iff, Finset.mem_coe]
  exact ⟨fun hx ↦ (h x).mp hx.symm, fun hx ↦ ((h x).mpr hx).symm⟩

private lemma a34_singleton_tau {n : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → ℝ} {ε : ℝ}
    (C : VrCluster G w ε) {v : Fin n} (h : C.supp = {v}) :
    clusterAugmentationFactor G w ε C = 0 := by
  have : Subsingleton C.supp := by rw [h]; infer_instance
  exact clusterAugmentationFactor_of_subsingleton _ _ _ C

private lemma a34_pair_tau {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (ε : ℝ) (C : VrCluster G w ε) {u v : V} (huv : u ≠ v) (hsupp : C.supp = {u, v}) :
    clusterAugmentationFactor G w ε C = 1 := by
  classical
  have : Nontrivial C.supp :=
    ⟨⟨⟨u, by simp [hsupp]⟩, ⟨v, by simp [hsupp]⟩, fun h ↦ huv (congrArg Subtype.val h)⟩⟩
  have hdC := isFiniteMetricOn_clusterDist hconn hw ε C
  have hultra : IsUltrametricOn (clusterDist G w ε C) := by
    refine ⟨hdC, fun x y z ↦ ?_⟩
    by_cases hxz : x = z; · subst hxz; rw [hdC.self]; exact le_max_of_le_left (hdC.nonneg _ _)
    · by_cases hxy : x = y; · subst hxy; exact le_max_right _ _
      · by_cases hyz : y = z; · subst hyz; exact le_max_left _ _
        · exfalso
          have hx : x.1 ∈ ({u, v} : Set V) := hsupp ▸ x.2
          have hy : y.1 ∈ ({u, v} : Set V) := hsupp ▸ y.2
          have hz : z.1 ∈ ({u, v} : Set V) := hsupp ▸ z.2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
          rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
          all_goals first | exact hxy (Subtype.ext (hx.trans hy.symm)) |
            exact hyz (Subtype.ext (hy.trans hz.symm)) |
            exact hxz (Subtype.ext (hx.trans hz.symm))
  rw [clusterAugmentationFactor_def]
  have heq1 :
      @dominantAugmentationFactor C.supp _ (clusterDist G w ε C) = 1 :=
    (dominantAugmentationFactor_eq_one_iff hdC).mpr hultra
  convert heq1

end Alg34Helpers

/-! ### Algorithm 3.4 consecutive-step counterexample -/

section Alg34Counterexample

/-- Helper graph for the literal Algorithm 3.4 counterexample: 6 vertices `0..5` with
`w(0,1)=w(2,3)=1`, `w(0,2)=w(0,3)=w(1,2)=2`, `w(1,3)=3`, and `w(0,4)=w(0,5)=10`. -/
def alg34CounterexampleGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(2, 3), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 4), s(0, 5)}

/-- Symmetric positive edge weights on `alg34CounterexampleGraph`. -/
def alg34CounterexampleWeight (u v : Fin 6) : ℝ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2
  else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 2
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 3
  else if (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 10
  else if (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) then 10
  else 0

/-- Minimum spanning tree `{s(0,1), s(2,3), s(0,2), s(0,4), s(0,5)}` of
`alg34CounterexampleGraph`. -/
def alg34CounterexampleTree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3), s(0, 2), s(0, 4), s(0, 5)}

private abbrev alg34G := alg34CounterexampleGraph
private abbrev alg34w := alg34CounterexampleWeight
private abbrev alg34T := alg34CounterexampleTree

private def alg34EdgeNat (u v : Fin 6) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 3
  else if (u = 0 ∧ (v = 4 ∨ v = 5)) ∨ ((u = 4 ∨ u = 5) ∧ v = 0) then 10
  else 0

private def alg34GraphBool (u v : Fin 6) : Bool := alg34EdgeNat u v != 0

private def alg34TreeBool (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 4 || v == 5)) ||
  ((u == 1 || u == 2 || u == 4 || u == 5) && v == 0) ||
  (u == 2 && v == 3) || (u == 3 && v == 2)

private lemma alg34Graph_adj_iff (u v : Fin 6) : alg34G.Adj u v ↔ alg34GraphBool u v = true := by
  fin_cases u <;> fin_cases v <;>
    simp [alg34G, alg34CounterexampleGraph, alg34GraphBool, alg34EdgeNat]

private lemma alg34Tree_adj_iff (u v : Fin 6) : alg34T.Adj u v ↔ alg34TreeBool u v = true := by
  fin_cases u <;> fin_cases v <;> simp [alg34T, alg34CounterexampleTree, alg34TreeBool]

private lemma alg34_weight_eq (u v : Fin 6) : alg34w u v = (alg34EdgeNat u v : ℝ) := by
  fin_cases u <;> fin_cases v <;> simp [alg34w, alg34CounterexampleWeight, alg34EdgeNat]

/-- `alg34CounterexampleGraph` is connected. -/
theorem connected_alg34CounterexampleGraph : alg34CounterexampleGraph.Connected := by
  have hwalk : ∀ z : Fin 6, a34WalkB alg34GraphBool 6 0 z = true := by decide
  have hr0 : ∀ z : Fin 6, alg34G.Reachable 0 z := fun z ↦
    a34_reachable_of_walkB (fun u v h ↦ (alg34Graph_adj_iff u v).mpr h) (hwalk z)
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- `alg34CounterexampleWeight` is a positive symmetric edge weight on
`alg34CounterexampleGraph`. -/
theorem isPosEdgeWeight_alg34CounterexampleWeight :
    alg34CounterexampleGraph.IsPosEdgeWeight alg34CounterexampleWeight := by
  refine SimpleGraph.isPosEdgeWeight_iff _ _ |>.mpr ⟨fun u v hadj ↦ ?_, fun u v ↦ ?_⟩
  · rw [alg34Graph_adj_iff, alg34GraphBool, bne_iff_ne, ne_eq] at hadj
    rw [show alg34CounterexampleWeight u v = (alg34EdgeNat u v : ℝ) from alg34_weight_eq u v]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hadj)
  · fin_cases u <;> fin_cases v <;> simp [alg34CounterexampleWeight]

private def alg34CutSide (x y z : Fin 6) : Bool :=
  if (x == 0 && y == 1) || (x == 1 && y == 0) then z != 1
  else if (x == 2 && y == 3) || (x == 3 && y == 2) then z != 3
  else if (x == 0 && y == 2) || (x == 2 && y == 0) then z != 2 && z != 3
  else if (x == 0 && y == 4) || (x == 4 && y == 0) then z != 4
  else z != 5

/-- `alg34CounterexampleTree` is a tree. -/
theorem isTree_alg34CounterexampleTree : alg34CounterexampleTree.IsTree :=
  a34_isTree_of_cutSide alg34Tree_adj_iff (by decide) alg34CutSide (by decide) (by decide)

/-- `alg34CounterexampleTree` is a minimum spanning tree of `alg34CounterexampleGraph` under
`alg34CounterexampleWeight`. -/
theorem isMinSpanningTree_alg34CounterexampleTree :
    IsMinSpanningTree alg34CounterexampleGraph alg34CounterexampleWeight
      alg34CounterexampleTree :=
  a34_isMinSpanningTree_fin connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight.symm isTree_alg34CounterexampleTree
    alg34Graph_adj_iff alg34Tree_adj_iff (by decide) (fun u v _ ↦ alg34_weight_eq u v)
    alg34CutSide (by decide) (by decide)

/-- Descending MST thresholds of `alg34CounterexampleTree` are `[10, 2, 1]`. -/
theorem treeThresholds_alg34CounterexampleTree :
    treeThresholds alg34CounterexampleWeight alg34CounterexampleTree = [10, 2, 1] := by
  classical
  rw [treeThresholds_def]
  have himg : ((Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
      alg34T.Adj p.1 p.2).image fun p ↦ alg34w p.1 p.2) = {1, 2, 10} := by
    ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, alg34Tree_adj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, hadj, rfl⟩
      fin_cases u <;> fin_cases v <;> simp_all [alg34TreeBool, alg34w, alg34CounterexampleWeight]
    · rintro (rfl | rfl | rfl)
      · exact ⟨(0, 1), by decide, by simp [alg34w, alg34CounterexampleWeight]⟩
      · exact ⟨(0, 2), by decide, by simp [alg34w, alg34CounterexampleWeight]⟩
      · exact ⟨(0, 4), by decide, by simp [alg34w, alg34CounterexampleWeight]⟩
  rw [himg]
  have hs1 : ({1, 2, 10} : Finset ℝ) = insert (10 : ℝ) ({1, 2} : Finset ℝ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hs1, Finset.sort_insert (· ≥ ·)
    (fun b hb ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> norm_num) (by norm_num)]
  have hs2 : ({1, 2} : Finset ℝ) = insert (2 : ℝ) ({1} : Finset ℝ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hs2, Finset.sort_insert (· ≥ ·)
    (fun b hb ↦ by simp only [Finset.mem_singleton] at hb; subst hb; norm_num)
    (by norm_num), Finset.sort_singleton]

private def alg34LbNat (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1
  else if (u.val ≤ 2 ∧ v.val ≤ 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 2
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 3
  else if (u = 0 ∧ (v = 4 ∨ v = 5)) ∨ ((u = 4 ∨ u = 5) ∧ v = 0) then 10
  else if (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ ((u = 4 ∨ u = 5) ∧ v = 1) then 11
  else if ((u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 5)) ∨ ((u = 4 ∨ u = 5) ∧ (v = 2 ∨ v = 3)) then 12
  else 20

private def alg34SubNat (u v : Fin 6) : ℕ :=
  if u = v then 0
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1
  else if u.val ≤ 3 ∧ v.val ≤ 3 then 2
  else 10

private lemma alg34_weightedDist_eq (u v : Fin 6) :
    alg34G.weightedDist alg34w u v = (alg34LbNat u v : ℝ) :=
  a34_weightedDist_eq_nat connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight
    (fun a b ↦ by rw [alg34Graph_adj_iff, alg34GraphBool, bne_iff_ne, ne_eq])
    (fun a b _ ↦ alg34_weight_eq a b) (by decide) (by decide) (by decide) u v

private lemma alg34_vr_adj_iff (ε : ℝ) (u v : Fin 6) :
    (vietorisRipsGraph (alg34G.weightedDist alg34w) ε).Adj u v ↔
      u ≠ v ∧ (alg34LbNat u v : ℝ) ≤ ε := by
  have hd := isFiniteMetricOn_weightedDist connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight
  rw [vietorisRipsGraph_adj_of_symm hd.symm, alg34_weightedDist_eq]

/-- At `ε = 10` on `alg34CounterexampleGraph`, `Φ(10) = 2`. -/
theorem phiObjective_alg34Counterexample_ten :
    phiObjective alg34CounterexampleGraph alg34CounterexampleWeight 10 = 2 := by
  have hvr_conn : (vietorisRipsGraph (alg34G.weightedDist alg34w) 10).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr0 : ∀ x : Fin 6, (vietorisRipsGraph (alg34G.weightedDist alg34w) 10).Reachable 0 x :=
      fun x ↦ by
        by_cases hx : x = 0; · subst hx; exact .rfl
        · exact SimpleGraph.Adj.reachable ((alg34_vr_adj_iff 10 0 x).mpr ⟨Ne.symm hx, by
            exact_mod_cast (by decide : ∀ y : Fin 6, alg34LbNat 0 y ≤ 10) x⟩)
    exact (hr0 u).symm.trans (hr0 v)
  rw [phiObjective_of_vr_connected hvr_conn]
  have hsub : ∀ u v : Fin 6,
      subdominantUltrametric (alg34G.weightedDist alg34w) u v = (alg34SubNat u v : ℝ) :=
    a34_subdominant_eq_nat alg34_weightedDist_eq
      (by decide) (by decide) (by decide) (by decide)
  have htau : dominantAugmentationFactor (alg34G.weightedDist alg34w) = 2 := by
    refine a34_domFac_eq (fun u v huv ↦ ?_) (u₀ := 4) (v₀ := 5) (by decide) ?_
    · rw [alg34_weightedDist_eq, hsub]
      have hpos : (0 : ℝ) < (alg34SubNat u v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        ((by decide : ∀ a b : Fin 6, a ≠ b → alg34SubNat a b ≠ 0) u v huv))
      rw [div_le_iff₀ hpos]
      exact_mod_cast (by decide : ∀ a b : Fin 6, a ≠ b → alg34LbNat a b ≤ 2 * alg34SubNat a b)
        u v huv
    · rw [alg34_weightedDist_eq, hsub]; norm_num [alg34LbNat, alg34SubNat]
  rw [htau]; norm_num

private lemma star_quotientAugmentationFactor_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (ε : ℝ) (C₀ C₄ C₅ : VrCluster G w ε)
    (h40 : C₄ ≠ C₀) (h50 : C₅ ≠ C₀) (h45 : C₄ ≠ C₅)
    (hstar : ∀ A B : VrCluster G w ε, (quotientGraph G w ε).Adj A B → A = C₀ ∨ B = C₀)
    (hw4 : quotientEdgeWeight G w ε C₀ C₄ = 10)
    (hw5 : quotientEdgeWeight G w ε C₀ C₅ = 10) :
    quotientAugmentationFactor G w ε = 2 := by
  classical
  have : Nontrivial (VrCluster G w ε) := ⟨⟨C₄, C₀, h40⟩⟩
  have hQ_conn := connected_quotientGraph hconn w ε
  have hQ_w := isPosEdgeWeight_quotientEdgeWeight hw ε
  have hdQ := isFiniteMetricOn_quotientDist hconn hw ε
  have hleaf_le : ∀ {X Y : VrCluster G w ε}, Y ≠ C₀ → X ≠ Y →
      quotientEdgeWeight G w ε C₀ Y ≤ quotientDist G w ε X Y := by
    intro X Y hY0 hXY
    rw [quotientDist_def, SimpleGraph.weightedDist_def]
    refine le_csInf (let ⟨p⟩ := hQ_conn X Y; ⟨p.weight _, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
    cases hr : p.reverse with
    | nil => exact absurd rfl hXY
    | @cons _ Z _ hadj q =>
      have hZ0 : Z = C₀ := (hstar Y Z hadj).resolve_left hY0; subst Z
      rw [← SimpleGraph.Walk.weight_reverse (fun _ _ ↦ hQ_w.symm _ _) p, hr,
        SimpleGraph.Walk.weight_cons, hQ_w.symm Y C₀]
      exact le_add_of_nonneg_right (q.weight_nonneg fun _ _ h ↦ hQ_w.nonneg h)
  have hleaf_sub : ∀ {A Y : VrCluster G w ε}, Y ≠ C₀ → A ≠ Y →
      quotientEdgeWeight G w ε C₀ Y ≤ subdominantUltrametric (quotientDist G w ε) A Y := by
    intro A Y hY0 hAY
    obtain ⟨p, -, hp⟩ :=
      exists_isPath_walkMaxEdge_eq_subdominantUltrametric (quotientDist G w ε) A Y
    rw [← hp]; cases hr : p.reverse with
    | nil => exact absurd rfl hAY
    | @cons _ X _ hadj _ =>
      have hXY : X ≠ Y := ((SimpleGraph.top_adj Y X).mp hadj).symm
      rw [← walkMaxEdge_reverse hdQ.symm p, hr, walkMaxEdge_cons, hdQ.symm Y X]
      exact (hleaf_le hY0 hXY).trans (le_max_left _ _)
  have hadj_of_ne : ∀ {Y : VrCluster G w ε}, Y ≠ C₀ → (quotientGraph G w ε).Adj C₀ Y := by
    intro Y hY0; obtain ⟨p⟩ := hQ_conn C₀ Y; obtain ⟨r, hr_path⟩ := p.reachable.exists_isPath
    cases r with
    | nil => exact absurd rfl hY0
    | @cons _ W _ hadj₁ r' =>
      cases r' with
      | nil => exact hadj₁
      | @cons _ U _ hadj₂ r'' =>
        have hW0 : W ≠ C₀ := hadj₁.ne.symm
        have hU0 : U = C₀ := (hstar W U hadj₂).resolve_left hW0; subst U
        have hnd := hr_path.support_nodup
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact absurd (List.mem_cons_of_mem W (SimpleGraph.Walk.start_mem_support r'')) hnd.1
  rw [quotientAugmentationFactor_def]
  refine a34_domFac_eq (fun A B hAB ↦ ?_) (u₀ := C₄) (v₀ := C₅) h45 ?_
  · have hsub_pos := subdominantUltrametric_pos_of_ne hdQ hAB
    by_cases hA0 : A = C₀
    · rw [hA0]; have hB0 : B ≠ C₀ := fun h ↦ hAB (hA0.trans h.symm)
      have hd_le := SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hQ_w.nonneg h) (hadj_of_ne hB0)
      change quotientDist G w ε C₀ B ≤ quotientEdgeWeight G w ε C₀ B at hd_le
      have hsub_le := hleaf_sub hB0 (hA0 ▸ hAB)
      rw [hA0] at hsub_pos
      exact ((div_le_one hsub_pos).mpr (hd_le.trans hsub_le)).trans (by norm_num)
    · by_cases hB0 : B = C₀
      · rw [hB0]
        have hd_le := (hdQ.symm A C₀).trans_le
          (SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hQ_w.nonneg h) (hadj_of_ne hA0))
        have hsub_le :=
          (hleaf_sub hA0 hAB.symm).trans_eq (subdominantUltrametric_symm hdQ.symm B A)
        rw [hB0] at hsub_pos hsub_le
        exact ((div_le_one hsub_pos).mpr (hd_le.trans hsub_le)).trans (by norm_num)
      · have hdA := (hdQ.symm A C₀).trans_le
          (SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hQ_w.nonneg h) (hadj_of_ne hA0))
        have hdB := SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hQ_w.nonneg h) (hadj_of_ne hB0)
        change quotientDist G w ε A C₀ ≤ quotientEdgeWeight G w ε C₀ A at hdA
        change quotientDist G w ε C₀ B ≤ quotientEdgeWeight G w ε C₀ B at hdB
        have hsubA := (hleaf_sub hA0 hAB.symm).trans_eq (subdominantUltrametric_symm hdQ.symm B A)
        have hsubB := hleaf_sub hB0 hAB
        exact (div_le_iff₀ hsub_pos).mpr (by linarith [hdQ.triangle A C₀ B])
  · have hd40 : quotientDist G w ε C₄ C₀ ≤ 10 :=
      (hdQ.symm C₄ C₀).trans_le ((SimpleGraph.weightedDist_adj_le
        (fun _ _ h ↦ hQ_w.nonneg h) (hadj_of_ne h40)).trans_eq hw4)
    have hd05 : quotientDist G w ε C₀ C₅ ≤ 10 :=
      (SimpleGraph.weightedDist_adj_le
        (fun _ _ h ↦ hQ_w.nonneg h) (hadj_of_ne h50)).trans_eq hw5
    have hd45 : quotientDist G w ε C₄ C₅ = 20 := by
      refine le_antisymm (by linarith [hdQ.triangle C₄ C₀ C₅]) ?_
      rw [quotientDist_def, SimpleGraph.weightedDist_def]
      refine le_csInf (let ⟨p⟩ := hQ_conn C₄ C₅; ⟨p.weight _, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
      cases p with
      | nil => exact absurd rfl h45
      | @cons _ Z _ hadj₁ q =>
        have hZ0 : Z = C₀ := (hstar C₄ Z hadj₁).resolve_left h40; subst Z
        cases hq_rev : q.reverse with
        | nil => exact absurd rfl h50
        | @cons _ W _ hadj₂ r =>
          have hW0 : W = C₀ := (hstar C₅ W hadj₂).resolve_left h50; subst W
          rw [SimpleGraph.Walk.weight_cons,
            ← SimpleGraph.Walk.weight_reverse (fun _ _ ↦ hQ_w.symm _ _) q, hq_rev,
            SimpleGraph.Walk.weight_cons, hQ_w.symm C₄ C₀, hQ_w.symm C₅ C₀, hw4, hw5]
          linarith [r.weight_nonneg fun _ _ h ↦ hQ_w.nonneg h]
    have hsub45 : subdominantUltrametric (quotientDist G w ε) C₄ C₅ = 10 := by
      refine le_antisymm ?_ (hw5 ▸ hleaf_sub h50 h45)
      let p : (⊤ : SimpleGraph (VrCluster G w ε)).Walk C₄ C₅ :=
        SimpleGraph.Walk.cons ((SimpleGraph.top_adj C₄ C₀).mpr h40)
          (SimpleGraph.Walk.cons ((SimpleGraph.top_adj C₀ C₅).mpr h50.symm) .nil)
      refine (subdominantUltrametric_le_walkMaxEdge _ p).trans ?_
      simp only [p, walkMaxEdge_cons, walkMaxEdge_nil]
      exact max_le hd40 (max_le hd05 (by norm_num))
    rw [hd45, hsub45]; norm_num

private lemma alg34_adj_cases {u v : Fin 6} (huv : alg34G.Adj u v) :
    (u = 0 ∨ u = 1) ∨ (v = 0 ∨ v = 1) ∨ ((u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3)) := by
  rw [alg34Graph_adj_iff] at huv; fin_cases u <;> fin_cases v <;>
    simp_all [alg34GraphBool, alg34EdgeNat]

private lemma alg34_quotientEdgeWeight_leaf {ε : ℝ} {C₀ C_leaf : VrCluster alg34G alg34w ε}
    (hne : C₀ ≠ C_leaf) (hC₀ : vrClusterMk alg34G alg34w ε 0 = C₀)
    {v : Fin 6} (hv45 : v = 4 ∨ v = 5) (hCL : vrClusterMk alg34G alg34w ε v = C_leaf)
    (hsupp0 : C₀.supp ⊆ {0, 1, 2, 3}) (hsuppL : C_leaf.supp = {v}) :
    quotientEdgeWeight alg34G alg34w ε C₀ C_leaf = 10 := by
  have hadj0v : alg34G.Adj 0 v := by
    rw [alg34Graph_adj_iff]; rcases hv45 with rfl | rfl <;> decide
  have hw0v : alg34w 0 v = 10 := by
    rcases hv45 with rfl | rfl <;> simp [alg34w, alg34CounterexampleWeight]
  have hadj : (quotientGraph alg34G alg34w ε).Adj C₀ C_leaf :=
    (quotientGraph_adj _ _ _ _ _).mpr ⟨hne, 0, hC₀, v, hCL, hadj0v⟩
  refine le_antisymm ((quotientEdgeWeight_le_of_adj hne hC₀ hCL hadj0v).trans_eq hw0v) ?_
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_eq_quotientEdgeWeight_of_adj alg34w hadj
  rw [← heq]; have hx4 := hsupp0 hx; rw [hsuppL, Set.mem_singleton_iff] at hy; subst hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx4
  rw [alg34Graph_adj_iff] at hxy
  rcases hv45 with rfl | rfl <;> rcases hx4 with rfl | rfl | rfl | rfl <;>
    simp_all [alg34GraphBool, alg34EdgeNat, alg34w, alg34CounterexampleWeight]

private lemma alg34_star_tauQ {ε : ℝ} {C₀ C₂ C₄ C₅ : VrCluster alg34G alg34w ε}
    (hC₀ : vrClusterMk alg34G alg34w ε 0 = C₀)
    (hC₁ : vrClusterMk alg34G alg34w ε 1 = C₀)
    (hC₂ : vrClusterMk alg34G alg34w ε 2 = C₂)
    (hC₃ : vrClusterMk alg34G alg34w ε 3 = C₂)
    (hC₄ : vrClusterMk alg34G alg34w ε 4 = C₄)
    (hC₅ : vrClusterMk alg34G alg34w ε 5 = C₅)
    (hC04 : C₀ ≠ C₄) (hC05 : C₀ ≠ C₅) (hC45 : C₄ ≠ C₅)
    (hsupp0 : C₀.supp ⊆ {0, 1, 2, 3}) (hsupp4 : C₄.supp = {4}) (hsupp5 : C₅.supp = {5}) :
    quotientAugmentationFactor alg34G alg34w ε = 2 := by
  refine star_quotientAugmentationFactor_eq_two connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight ε C₀ C₄ C₅ hC04.symm hC05.symm hC45
    (fun A B hadj ↦ ?_)
    (alg34_quotientEdgeWeight_leaf hC04 hC₀ (Or.inl rfl) hC₄ hsupp0 hsupp4)
    (alg34_quotientEdgeWeight_leaf hC05 hC₀ (Or.inr rfl) hC₅ hsupp0 hsupp5)
  rw [quotientGraph_adj] at hadj; obtain ⟨hne, u, hu, v, hv, huv⟩ := hadj
  change vrClusterMk _ _ ε u = A at hu; change vrClusterMk _ _ ε v = B at hv
  rcases alg34_adj_cases huv with (rfl | rfl) | (rfl | rfl) | ⟨hu23, hv23⟩
  · exact Or.inl (hu.symm.trans hC₀)
  · exact Or.inl (hu.symm.trans hC₁)
  · exact Or.inr (hv.symm.trans hC₀)
  · exact Or.inr (hv.symm.trans hC₁)
  · exfalso; apply hne
    have hA : A = C₂ := by
      rcases hu23 with rfl | rfl <;> [exact hu.symm.trans hC₂; exact hu.symm.trans hC₃]
    have hB : B = C₂ := by
      rcases hv23 with rfl | rfl <;> [exact hv.symm.trans hC₂; exact hv.symm.trans hC₃]
    exact hA.trans hB.symm

private def a34c0Vert : Fin 4 → Fin 6 := ![0, 1, 2, 3]
private def a34c0ENat (a b : Fin 4) : ℕ :=
  if a = b then 0
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1
  else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 3
  else 2
private def a34c0δNat (a b : Fin 4) : ℕ :=
  if a = b then 0
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1
  else 2

private lemma alg34_cluster2_tau (C0 : VrCluster alg34G alg34w 2)
    (hsupp0 : C0.supp = {0, 1, 2, 3}) : clusterAugmentationFactor alg34G alg34w 2 C0 = 3 / 2 := by
  classical
  have hconnC := connected_induce_vrCluster connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight 2 C0
  let f : C0.supp → Fin 4 := fun x ↦ ⟨x.1.val, by
    have hx : x.1 ∈ ({0, 1, 2, 3} : Set (Fin 6)) := hsupp0 ▸ x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h <;> rw [h] <;> decide⟩
  let g : Fin 4 → C0.supp := fun i ↦ ⟨a34c0Vert i, by
    rw [hsupp0]; fin_cases i <;> simp [a34c0Vert]⟩
  let e : C0.supp ≃ Fin 4 :=
    { toFun := f, invFun := g,
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' : x ∈ ({0, 1, 2, 3} : Set (Fin 6)) := hsupp0 ▸ hx
        rcases hx' with rfl | rfl | rfl | rfl <;> rfl,
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hval : ∀ a : Fin 4, (e.symm a).1 = a34c0Vert a := fun _ ↦ rfl
  have hnn_ind : ∀ ⦃u v : C0.supp⦄, (alg34G.induce C0.supp).Adj u v → 0 ≤ alg34w u.1 v.1 :=
    fun _ _ h ↦ (isPosEdgeWeight_induce isPosEdgeWeight_alg34CounterexampleWeight _).nonneg h
  have hadj_ind : ∀ a b : Fin 4, a ≠ b →
      (alg34G.induce C0.supp).Adj (e.symm a) (e.symm b) := fun a b hab ↦ by
    change alg34G.Adj (e.symm a).1 (e.symm b).1
    rw [hval, hval, alg34Graph_adj_iff]
    exact (by decide : ∀ x y : Fin 4, x ≠ y →
      alg34GraphBool (a34c0Vert x) (a34c0Vert y) = true) a b hab
  have hwe : ∀ a b : Fin 4, (alg34G.induce C0.supp).Adj (e.symm a) (e.symm b) →
      alg34w (e.symm a).1 (e.symm b).1 = (a34c0ENat a b : ℝ) := fun a b hadj ↦ by
    have hadj' : alg34GraphBool (a34c0Vert a) (a34c0Vert b) = true :=
      (alg34Graph_adj_iff _ _).mp hadj
    rw [hval, hval, alg34_weight_eq]
    exact congrArg Nat.cast
      ((by decide : ∀ x y : Fin 4, alg34GraphBool (a34c0Vert x) (a34c0Vert y) = true →
        alg34EdgeNat (a34c0Vert x) (a34c0Vert y) = a34c0ENat x y) a b hadj')
  have hdist : ∀ x y : C0.supp,
      clusterDist alg34G alg34w 2 C0 x y = (a34c0ENat (e x) (e y) : ℝ) := by
    intro x y; refine le_antisymm ?_ ?_
    · by_cases hxy : x = y
      · subst hxy; rw [clusterDist_def, SimpleGraph.weightedDist_self hnn_ind]; simp [a34c0ENat]
      · have hne : e x ≠ e y := e.injective.ne hxy
        have hadj : (alg34G.induce C0.supp).Adj x y := by
          have := hadj_ind (e x) (e y) hne; simpa using this
        refine (SimpleGraph.weightedDist_adj_le hnn_ind hadj).trans_eq ?_
        have h := hwe (e x) (e y) (hadj_ind (e x) (e y) hne)
        simpa using h
    · rw [clusterDist_def, SimpleGraph.weightedDist_def]
      refine le_csInf (let ⟨p⟩ := hconnC x y; ⟨p.weight _, p, rfl⟩) fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
      have hwalk : ∀ {u v : C0.supp} (q : (alg34G.induce C0.supp).Walk u v),
          (a34c0ENat (e u) (e v) : ℝ) ≤ q.weight (fun r s ↦ alg34w r.1 s.1) := by
        intro u v q; induction q with
        | nil => simp [a34c0ENat]
        | @cons p₁ p₂ p₃ hadj _ ih =>
          rw [SimpleGraph.Walk.weight_cons]
          have hadj' : (alg34G.induce C0.supp).Adj (e.symm (e p₁)) (e.symm (e p₂)) := by
            simpa using hadj
          have hw' := hwe (e p₁) (e p₂) hadj'
          simp only [Equiv.symm_apply_apply] at hw'
          have htri := (by decide : ∀ a b c : Fin 4,
            alg34GraphBool (a34c0Vert a) (a34c0Vert b) = true →
            a34c0ENat a c ≤ a34c0ENat a b + a34c0ENat b c) (e p₁) (e p₂) (e p₃)
            ((alg34Graph_adj_iff _ _).mp hadj')
          have hcast : (a34c0ENat (e p₁) (e p₃) : ℝ) ≤
              (a34c0ENat (e p₁) (e p₂) : ℝ) + (a34c0ENat (e p₂) (e p₃) : ℝ) := by
            exact_mod_cast htri
          rw [hw']; linarith
      exact hwalk p
  let d4 : Fin 4 → Fin 4 → ℝ := fun a b ↦ (a34c0ENat a b : ℝ)
  have hsub4 : ∀ a b : Fin 4, subdominantUltrametric d4 a b = (a34c0δNat a b : ℝ) :=
    a34_subdominant_eq_nat (fun _ _ ↦ rfl) (by decide) (by decide) (by decide) (by decide)
  have htau4 : dominantAugmentationFactor d4 = 3 / 2 := by
    refine a34_domFac_eq (fun a b hab ↦ ?_) (u₀ := 1) (v₀ := 3) (by decide) ?_
    · rw [hsub4]; dsimp [d4]
      have hpos : (0 : ℝ) < (a34c0δNat a b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        ((by decide : ∀ x y : Fin 4, x ≠ y → a34c0δNat x y ≠ 0) a b hab))
      rw [div_le_iff₀ hpos]
      have hnat : (a34c0ENat a b : ℝ) * 2 ≤ 3 * (a34c0δNat a b : ℝ) := by
        exact_mod_cast (by decide : ∀ x y : Fin 4, x ≠ y → a34c0ENat x y * 2 ≤ 3 * a34c0δNat x y)
          a b hab
      linarith
    · rw [hsub4]; norm_num [d4, a34c0ENat, a34c0δNat]
  rw [clusterAugmentationFactor_def]
  exact (a34_domFac_congr_inst e hdist).trans htau4

/-- At `ε = 2` on `alg34CounterexampleGraph`, `Φ(2) = 13 / 4`. -/
theorem phiObjective_alg34Counterexample_two :
    phiObjective alg34CounterexampleGraph alg34CounterexampleWeight 2 = 13 / 4 := by
  classical
  have hreach2 : ∀ u v : Fin 6, (vietorisRipsGraph (alg34G.weightedDist alg34w) 2).Reachable u v ↔
      ((u ∈ ({0, 1, 2, 3} : Finset (Fin 6)) ∧ v ∈ ({0, 1, 2, 3} : Finset (Fin 6))) ∨ u = v) := by
    intro u v; constructor
    · intro ⟨p⟩; induction p with
      | nil => exact Or.inr rfl
      | @cons a c b hadj _ ih =>
        rw [alg34_vr_adj_iff] at hadj
        have hac : (a ∈ ({0, 1, 2, 3} : Finset (Fin 6)) ∧ c ∈ ({0, 1, 2, 3} : Finset (Fin 6))) ∨
            a = c := by
          fin_cases a <;> fin_cases c <;> simp_all [alg34LbNat] <;> norm_num at hadj
        rcases hac with ⟨ha, hc⟩ | rfl
        · rcases ih with ⟨_, hb⟩ | rfl; · exact Or.inl ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hc⟩
        · exact ih
    · rintro (⟨hu, hv⟩ | rfl)
      · have h0x : ∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 6)),
            (vietorisRipsGraph (alg34G.weightedDist alg34w) 2).Reachable 0 x := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact .rfl
          · exact SimpleGraph.Adj.reachable
              ((alg34_vr_adj_iff 2 0 1).mpr ⟨by decide, by simp [alg34LbNat]⟩)
          · exact SimpleGraph.Adj.reachable
              ((alg34_vr_adj_iff 2 0 2).mpr ⟨by decide, by simp [alg34LbNat]⟩)
          · exact SimpleGraph.Adj.reachable
              ((alg34_vr_adj_iff 2 0 3).mpr ⟨by decide, by simp [alg34LbNat]⟩)
        exact (h0x u hu).symm.trans (h0x v hv)
      · exact .rfl
  let C0 := vrClusterMk alg34G alg34w 2 0
  let C4 := vrClusterMk alg34G alg34w 2 4
  let C5 := vrClusterMk alg34G alg34w 2 5
  have hC01 : vrClusterMk alg34G alg34w 2 1 = C0 :=
    vrClusterMk_eq_iff.mpr ((hreach2 1 0).mpr (Or.inl (by decide)))
  have hC02 : vrClusterMk alg34G alg34w 2 2 = C0 :=
    vrClusterMk_eq_iff.mpr ((hreach2 2 0).mpr (Or.inl (by decide)))
  have hC03 : vrClusterMk alg34G alg34w 2 3 = C0 :=
    vrClusterMk_eq_iff.mpr ((hreach2 3 0).mpr (Or.inl (by decide)))
  have hC04 : C0 ≠ C4 := by rw [ne_eq, vrClusterMk_eq_iff, hreach2]; decide
  have hC05 : C0 ≠ C5 := by rw [ne_eq, vrClusterMk_eq_iff, hreach2]; decide
  have hC45 : C4 ≠ C5 := by rw [ne_eq, vrClusterMk_eq_iff, hreach2]; decide
  have huniv_C : (Finset.univ : Finset (VrCluster alg34G alg34w 2)) = {C0, C4, C5} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨u, rfl⟩ := C.exists_rep
    have hmk : ∀ x : Fin 6,
        Quot.mk (vietorisRipsGraph (alg34G.weightedDist alg34w) 2).Reachable x =
          vrClusterMk alg34G alg34w 2 x := fun _ ↦ rfl
    rw [hmk]; fin_cases u <;> simp only [C0, C4, C5, vrClusterMk_eq_iff, hreach2] <;> decide
  have hsupp0 : C0.supp = {0, 1, 2, 3} := by
    simpa [C0] using a34_vrCluster_supp_eq alg34G alg34w 2 0 {0, 1, 2, 3} fun x ↦ by
      rw [hreach2]; fin_cases x <;> decide
  have hsupp4 : C4.supp = {4} := by
    simpa [C4] using a34_vrCluster_supp_eq alg34G alg34w 2 4 {4} fun x ↦ by
      rw [hreach2]; fin_cases x <;> decide
  have hsupp5 : C5.supp = {5} := by
    simpa [C5] using a34_vrCluster_supp_eq alg34G alg34w 2 5 {5} fun x ↦ by
      rw [hreach2]; fin_cases x <;> decide
  have htauQ := alg34_star_tauQ rfl hC01 hC02 hC03 rfl rfl hC04 hC05 hC45
    (by rw [hsupp0]) hsupp4 hsupp5
  rw [phiObjective_eq, htauQ, huniv_C, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    alg34_cluster2_tau C0 hsupp0, a34_singleton_tau C4 hsupp4, a34_singleton_tau C5 hsupp5]
  · norm_num
  · simp [hC45]
  · simp [hC04, hC05]

/-- At `ε = 1` on `alg34CounterexampleGraph`, `Φ(1) = 3`. -/
theorem phiObjective_alg34Counterexample_one :
    phiObjective alg34CounterexampleGraph alg34CounterexampleWeight 1 = 3 := by
  classical
  have hreach1 : ∀ u v : Fin 6, (vietorisRipsGraph (alg34G.weightedDist alg34w) 1).Reachable u v ↔
      ((u ∈ ({0, 1} : Finset (Fin 6)) ∧ v ∈ ({0, 1} : Finset (Fin 6))) ∨
       (u ∈ ({2, 3} : Finset (Fin 6)) ∧ v ∈ ({2, 3} : Finset (Fin 6))) ∨ u = v) := by
    intro u v; constructor
    · intro ⟨p⟩; induction p with
      | nil => exact Or.inr (Or.inr rfl)
      | @cons a c b hadj _ ih =>
        rw [alg34_vr_adj_iff] at hadj
        have hac : (a ∈ ({0, 1} : Finset (Fin 6)) ∧ c ∈ ({0, 1} : Finset (Fin 6))) ∨
            (a ∈ ({2, 3} : Finset (Fin 6)) ∧ c ∈ ({2, 3} : Finset (Fin 6))) ∨ a = c := by
          fin_cases a <;> fin_cases c <;> simp_all [alg34LbNat]
        rcases hac with ⟨ha, hc⟩ | ⟨ha, hc⟩ | rfl
        · rcases ih with ⟨_, hb⟩ | ⟨hc2, _⟩ | rfl
          · exact Or.inl ⟨ha, hb⟩
          · fin_cases c <;> simp_all
          · exact Or.inl ⟨ha, hc⟩
        · rcases ih with ⟨hc2, _⟩ | ⟨_, hb⟩ | rfl
          · fin_cases c <;> simp_all
          · exact Or.inr (Or.inl ⟨ha, hb⟩)
          · exact Or.inr (Or.inl ⟨ha, hc⟩)
        · exact ih
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | rfl)
      · have h01 : (vietorisRipsGraph (alg34G.weightedDist alg34w) 1).Adj 0 1 :=
          (alg34_vr_adj_iff 1 0 1).mpr ⟨by decide, by simp [alg34LbNat]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact .rfl
        · exact h01.reachable
        · exact h01.symm.reachable
        · exact .rfl
      · have h23 : (vietorisRipsGraph (alg34G.weightedDist alg34w) 1).Adj 2 3 :=
          (alg34_vr_adj_iff 1 2 3).mpr ⟨by decide, by simp [alg34LbNat]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact .rfl
        · exact h23.reachable
        · exact h23.symm.reachable
        · exact .rfl
      · exact .rfl
  let C0 := vrClusterMk alg34G alg34w 1 0
  let C2 := vrClusterMk alg34G alg34w 1 2
  let C4 := vrClusterMk alg34G alg34w 1 4
  let C5 := vrClusterMk alg34G alg34w 1 5
  have hC01 : vrClusterMk alg34G alg34w 1 1 = C0 :=
    vrClusterMk_eq_iff.mpr ((hreach1 1 0).mpr (Or.inl (by decide)))
  have hC23 : vrClusterMk alg34G alg34w 1 3 = C2 :=
    vrClusterMk_eq_iff.mpr ((hreach1 3 2).mpr (Or.inr (Or.inl (by decide))))
  have hC02 : C0 ≠ C2 := by rw [ne_eq, vrClusterMk_eq_iff, hreach1]; decide
  have hC04 : C0 ≠ C4 := by rw [ne_eq, vrClusterMk_eq_iff, hreach1]; decide
  have hC05 : C0 ≠ C5 := by rw [ne_eq, vrClusterMk_eq_iff, hreach1]; decide
  have hC24 : C2 ≠ C4 := by rw [ne_eq, vrClusterMk_eq_iff, hreach1]; decide
  have hC25 : C2 ≠ C5 := by rw [ne_eq, vrClusterMk_eq_iff, hreach1]; decide
  have hC45 : C4 ≠ C5 := by rw [ne_eq, vrClusterMk_eq_iff, hreach1]; decide
  have huniv_C : (Finset.univ : Finset (VrCluster alg34G alg34w 1)) = {C0, C2, C4, C5} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨u, rfl⟩ := C.exists_rep
    have hmk : ∀ x : Fin 6,
        Quot.mk (vietorisRipsGraph (alg34G.weightedDist alg34w) 1).Reachable x =
          vrClusterMk alg34G alg34w 1 x := fun _ ↦ rfl
    rw [hmk]; fin_cases u <;> simp only [C0, C2, C4, C5, vrClusterMk_eq_iff, hreach1] <;> decide
  have hsupp0 : C0.supp = {0, 1} := by
    simpa [C0] using a34_vrCluster_supp_eq alg34G alg34w 1 0 {0, 1} fun x ↦ by
      rw [hreach1]; fin_cases x <;> decide
  have hsupp2 : C2.supp = {2, 3} := by
    simpa [C2] using a34_vrCluster_supp_eq alg34G alg34w 1 2 {2, 3} fun x ↦ by
      rw [hreach1]; fin_cases x <;> decide
  have hsupp4 : C4.supp = {4} := by
    simpa [C4] using a34_vrCluster_supp_eq alg34G alg34w 1 4 {4} fun x ↦ by
      rw [hreach1]; fin_cases x <;> decide
  have hsupp5 : C5.supp = {5} := by
    simpa [C5] using a34_vrCluster_supp_eq alg34G alg34w 1 5 {5} fun x ↦ by
      rw [hreach1]; fin_cases x <;> decide
  have htau0 := a34_pair_tau connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight 1 C0 (by decide) hsupp0
  have htau2 := a34_pair_tau connected_alg34CounterexampleGraph
    isPosEdgeWeight_alg34CounterexampleWeight 1 C2 (by decide) hsupp2
  have htauQ := alg34_star_tauQ rfl hC01 rfl hC23 rfl rfl hC04 hC05 hC45
    (by rw [hsupp0]; simp) hsupp4 hsupp5
  rw [phiObjective_eq, htauQ, huniv_C,
    Finset.sum_insert (by simp [hC02, hC04, hC05]),
    Finset.sum_insert (by simp [hC24, hC25]),
    Finset.sum_insert (by simp [hC45]),
    Finset.sum_singleton, htau0, htau2,
    a34_singleton_tau C4 hsupp4, a34_singleton_tau C5 hsupp5]
  norm_num

/-- Explicit counterexample to the consecutive-step comparison in literal Algorithm 3.4: on
`alg34CounterexampleGraph` with MST `alg34CounterexampleTree`, `literalAlg34Output` returns `{1}`
with `Φ(1) = 3`, whereas `10 ∈ mstMinimiserOutput` achieves strictly smaller `Φ(10) = 2`. -/
theorem literalAlg34Output_not_minimiser :
    literalAlg34Output alg34CounterexampleGraph alg34CounterexampleWeight
        alg34CounterexampleTree = {1} ∧
      ∃ ε₀ ∈ mstMinimiserOutput alg34CounterexampleGraph alg34CounterexampleWeight
        alg34CounterexampleTree,
        ∀ ε ∈ literalAlg34Output alg34CounterexampleGraph alg34CounterexampleWeight
          alg34CounterexampleTree,
          phiObjective alg34CounterexampleGraph alg34CounterexampleWeight ε₀ <
            phiObjective alg34CounterexampleGraph alg34CounterexampleWeight ε := by
  have hlit : literalAlg34Output alg34G alg34w alg34T = {1} := by
    rw [literalAlg34Output_def, treeThresholds_alg34CounterexampleTree]
    dsimp only []
    rw [literalAlg34Aux_cons, phiObjective_alg34Counterexample_two,
      phiObjective_alg34Counterexample_ten, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [literalAlg34Aux_cons, phiObjective_alg34Counterexample_one,
      phiObjective_alg34Counterexample_two, ite_eq_left (by norm_num), literalAlg34Aux_nil]
  have hmin : mstMinimiserOutput alg34G alg34w alg34T = {10} := by
    rw [mstMinimiserOutput_def, treeThresholds_alg34CounterexampleTree]
    dsimp only []
    rw [runningMinAux_cons, phiObjective_alg34Counterexample_two,
      phiObjective_alg34Counterexample_ten, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [runningMinAux_cons, phiObjective_alg34Counterexample_one,
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), runningMinAux_nil]
  refine ⟨hlit, 10, by simp [hmin], fun ε hε ↦ ?_⟩
  rw [hlit, Finset.mem_singleton] at hε; subst hε
  rw [phiObjective_alg34Counterexample_ten, phiObjective_alg34Counterexample_one]; norm_num

end Alg34Counterexample

end Papers.arxiv_2412_20591
