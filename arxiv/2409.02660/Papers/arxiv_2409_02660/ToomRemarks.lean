module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ToomPresence

import Mathlib.Data.Finset.Card

/-!
# Minimal Strategies, Toom-Cycle Counterexamples, and Odd-Depth Witnesses

Formalizes the remarks, counterexamples, and boundary-parity witnesses from Sections 2.2 and 2.4
of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660v1`) under standard Lean axioms:

1. **Minimal Alice strategies and strict inclusions** (`GameGraph.IsMinimalAliceStrategy`,
   `GameGraph.exists_minimalAliceStrategy_subset`, `stratZeroSets_ssubset_zeroSets_gameAb`,
   `stratZeroSets_ssubset_zeroSets_gameab`, `minZeroSets_ssubset_stratZeroSets_gameab`): dominance
   by minimal strategies and strictness of $\mathcal{Z}(L) \subset \mathcal{Z}_{\rm strat} \subset
   \mathcal{Z}^\uparrow(L)$.
2. **Figure 7 Toom-cycle counterexample and `ru → rd` boundary transitions**
   (`exists_present_toomCycle_not_aliceWinning_gameab`, `exists_toomCycle_ru_rd_gameab`,
   `eraseLoopList_walkStep_ru_rd`): 24-step Toom cycle on $G_4(\mathbb{N}^2 \ltimes \mathbb{N}^2)$
   present while Bob wins, with an `ru → rd` boundary transition at $k = 12$.
3. **Odd-depth witness for the tree strategy property** (`not_exists_layer_one_match_truncate_one`,
   `not_exists_layer_one_bob_match_truncate_one`, `exists_odd_depth_counterexample_funcstrat`).

## Main declarations

- `Papers.arxiv_2409_02660.GameGraph.IsMinimalAliceStrategy`,
  `Papers.arxiv_2409_02660.GameGraph.exists_minimalAliceStrategy_subset`
- `Papers.arxiv_2409_02660.stratZeroSets_ssubset_zeroSets_gameAb`,
  `Papers.arxiv_2409_02660.stratZeroSets_ssubset_zeroSets_gameab`,
  `Papers.arxiv_2409_02660.minZeroSets_ssubset_stratZeroSets_gameab`
- `Papers.arxiv_2409_02660.exists_present_toomCycle_not_aliceWinning_gameab`,
  `Papers.arxiv_2409_02660.exists_toomCycle_ru_rd_gameab`,
  `Papers.arxiv_2409_02660.eraseLoopList_walkStep_ru_rd`
- `Papers.arxiv_2409_02660.not_exists_layer_one_match_truncate_one`,
  `Papers.arxiv_2409_02660.not_exists_layer_one_bob_match_truncate_one`,
  `Papers.arxiv_2409_02660.exists_odd_depth_counterexample_funcstrat`

## Source correspondence

- `minmax.tex` (`arXiv:2409.02660v1`): §2.2 Lemma `L:funcstrat`
  (L926–928); §2.4 Figure 7 (`\label{fig:count}`, L1055–1062), Remark 1 (`\eqref{ZZZ2}`,
  L1068–1073), and Remark 2 (`\eqref{steprules2}`, L1111).

## Formalization Notes

- Lemma `L:funcstrat` in `minmax.tex` (L927, `arXiv:2409.02660v1`) writes layers
  $\partial_n \mathbb{T}$ on $G_n(\mathbb{T} \ltimes \mathbb{T})$; at $m = 1$, every boundary
  vertex has second coordinate `[]` (`not_exists_layer_one_match_truncate_one`,
  `README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Remark 1: Minimal Strategies for Alice and Dominance -/

section MinimalStrategies

private lemma exists_mem_minZeroSets_subset_of_mem_zeroSets {S : Type*}
    {L : (S → Bool) → Bool} {Z : Finset S} (hZ : Z ∈ zeroSets L) :
    ∃ Z' ∈ minZeroSets L, Z' ⊆ Z := by
  classical
  let subs : Finset (Finset S) := Z.powerset.filter fun B ↦ B ∈ zeroSets L
  have hNe : subs.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hZ⟩⟩
  obtain ⟨Z', hZ'mem, hMin⟩ := Finset.exists_min_image subs Finset.card hNe
  have hZ'P := Finset.mem_filter.mp hZ'mem
  refine ⟨Z', ⟨hZ'P.2, fun B hB hBZ' ↦ ?_⟩, Finset.mem_powerset.mp hZ'P.1⟩
  have hBmem : B ∈ subs := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hBZ'.trans (Finset.mem_powerset.mp hZ'P.1)), hB⟩
  exact Finset.eq_of_subset_of_card_le hBZ' (hMin B hBmem)

namespace GameGraph

variable {V : Type*} (G : GameGraph V) [IsGameGraph G]

/-- A pure strategy $\sigma_1 \in \Sigma_1$ for Alice is minimal if its outcome set
$Z(\sigma_1)$ belongs to the family $\mathcal{Z}(L)$ of minimal zero-sets of `G.booleanFn`. -/
def IsMinimalAliceStrategy (σ₁ : G.AliceStrategy) : Prop :=
  G.stratZeroSet σ₁ ∈ minZeroSets G.booleanFn

lemma isMinimalAliceStrategy_def (σ₁ : G.AliceStrategy) :
    G.IsMinimalAliceStrategy σ₁ = (G.stratZeroSet σ₁ ∈ minZeroSets G.booleanFn) :=
  propext ⟨id, id⟩

@[simp] lemma isMinimalAliceStrategy_iff {σ₁ : G.AliceStrategy} :
    G.IsMinimalAliceStrategy σ₁ ↔ G.stratZeroSet σ₁ ∈ minZeroSets G.booleanFn :=
  ⟨id, id⟩

/-- Every outcome set $Z(\sigma_1)$ is nonempty because Bob has at least one pure strategy. -/
theorem stratZeroSet_nonempty (σ₁ : G.AliceStrategy) : (G.stratZeroSet σ₁).Nonempty := by
  let σ₂ : G.BobStrategy := fun u ↦ ⟨Classical.choose u.2.1, Classical.choose_spec u.2.1⟩
  exact ⟨G.outcome σ₁ σ₂, G.mem_stratZeroSet_iff.mpr ⟨σ₂, rfl⟩⟩

/-- For every strategy $\sigma_1$ of Alice on a finite acyclic game-graph, there exists a minimal
Alice strategy $\sigma_1'$ whose reachable outcomes form a subset $Z(\sigma_1') \subseteq
Z(\sigma_1)$, so $\sigma_1'$ wins against every Bob strategy under any outcome-winner assignment
$x$ for which $\sigma_1$ wins. -/
theorem exists_minimalAliceStrategy_subset (σ₁ : G.AliceStrategy) :
    ∃ σ₁' : G.AliceStrategy,
      G.IsMinimalAliceStrategy σ₁' ∧
        G.stratZeroSet σ₁' ⊆ G.stratZeroSet σ₁ ∧
        ∀ (x : G.boundary → Bool),
          (∀ σ₂ : G.BobStrategy, x (G.outcome σ₁ σ₂) = false) →
            ∀ σ₂ : G.BobStrategy, x (G.outcome σ₁' σ₂) = false := by
  have hZero : G.stratZeroSet σ₁ ∈ zeroSets G.booleanFn :=
    G.stratZeroSets_subset_zeroSets ⟨σ₁, rfl⟩
  obtain ⟨Z₀, hZ₀Min, hZ₀Sub⟩ := exists_mem_minZeroSets_subset_of_mem_zeroSets hZero
  obtain ⟨σ₁', hEq⟩ := G.mem_stratZeroSets_iff.mp (G.minZeroSets_subset_stratZeroSets hZ₀Min)
  refine ⟨σ₁', ?_, hEq.symm ▸ hZ₀Sub, fun x hWin σ₂' ↦ ?_⟩
  · rw [G.isMinimalAliceStrategy_iff, hEq]; exact hZ₀Min
  · obtain ⟨σ₂, hOut⟩ := G.mem_stratZeroSet_iff.mp
      ((hEq.symm ▸ hZ₀Sub) (G.mem_stratZeroSet_iff.mpr ⟨σ₂', rfl⟩))
    rw [← hOut]; exact hWin σ₂

end GameGraph

end MinimalStrategies

/-! ### Strategy Constructors and Step Lemmas on $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ -/

section GridGameHelpers

private lemma gridStep_sum (p : ℕ × ℕ) (c : Fin 2) :
    (gridStep p c).1 + (gridStep p c).2 = p.1 + p.2 + 1 := by
  rcases p with ⟨i, j⟩; fin_cases c <;> simp <;> omega

private def mkGameabVert {n : ℕ} (a b : ℕ × ℕ)
    (hOrd : a.1 + a.2 = b.1 + b.2 ∨ a.1 + a.2 = b.1 + b.2 + 1)
    (hLe : (a.1 + a.2) + (b.1 + b.2) ≤ 2 * n) : gridGrid.LeDepth (2 * n) :=
  ⟨⟨(a, b), hOrd⟩, hLe⟩

private lemma gameab_alice_depth_eq {n : ℕ} (v : (gameab n).interiorPlayer .alice) :
    v.1.1.1.1.1 + v.1.1.1.1.2 = v.1.1.1.2.1 + v.1.1.1.2.2 ∧
      (v.1.1.1.1.1 + v.1.1.1.1.2) + (v.1.1.1.2.1 + v.1.1.1.2.2) < 2 * n := by
  have hNotB : v.1 ∉ (gridGrid.truncateGraph (2 * n)).boundary :=
    (GameGraph.not_mem_boundary_iff_mem_interior (gameab n)).mpr v.2.1
  rw [gridGrid.mem_boundary_truncateGraph_iff] at hNotB
  have hLe := v.1.2; have hOrd := v.1.1.2
  have hvTurn : (if ((v.1.1.1.1.1 + v.1.1.1.1.2) + (v.1.1.1.2.1 + v.1.1.1.2.2)) % 2 = 0
      then Player.alice else Player.bob) = .alice := v.2.2
  have hPar : ((v.1.1.1.1.1 + v.1.1.1.1.2) + (v.1.1.1.2.1 + v.1.1.1.2.2)) % 2 = 0 := by
    by_contra hOdd; simp [hOdd] at hvTurn
  simp only [gridGrid_depth, gridGraph_depth] at hNotB hLe hOrd; omega

private lemma gameab_bob_depth_eq {n : ℕ} (v : (gameab n).interiorPlayer .bob) :
    v.1.1.1.1.1 + v.1.1.1.1.2 = v.1.1.1.2.1 + v.1.1.1.2.2 + 1 ∧
      (v.1.1.1.1.1 + v.1.1.1.1.2) + (v.1.1.1.2.1 + v.1.1.1.2.2) < 2 * n := by
  have hNotB : v.1 ∉ (gridGrid.truncateGraph (2 * n)).boundary :=
    (GameGraph.not_mem_boundary_iff_mem_interior (gameab n)).mpr v.2.1
  rw [gridGrid.mem_boundary_truncateGraph_iff] at hNotB
  have hLe := v.1.2; have hOrd := v.1.1.2
  have hvTurn : (if ((v.1.1.1.1.1 + v.1.1.1.1.2) + (v.1.1.1.2.1 + v.1.1.1.2.2)) % 2 = 0
      then Player.alice else Player.bob) = .bob := v.2.2
  have hPar : ((v.1.1.1.1.1 + v.1.1.1.1.2) + (v.1.1.1.2.1 + v.1.1.1.2.2)) % 2 ≠ 0 := by
    intro hEven; simp [hEven] at hvTurn
  simp only [gridGrid_depth, gridGraph_depth] at hNotB hLe hOrd; omega

private def mkAliceStratGameab (n : ℕ) (f : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) :
    (gameab n).AliceStrategy := fun v ↦
  ⟨⟨⟨(gridStep v.1.1.1.1 (f v.1.1.1), v.1.1.1.2), by
      have hD := gameab_alice_depth_eq v; have hS := gridStep_sum v.1.1.1.1 (f v.1.1.1)
      exact Or.inr (by simp only [gridGraph_depth]; omega)⟩, by
      have hD := gameab_alice_depth_eq v; have hS := gridStep_sum v.1.1.1.1 (f v.1.1.1)
      change ((gridStep v.1.1.1.1 (f v.1.1.1)).1 + (gridStep v.1.1.1.1 (f v.1.1.1)).2) +
        (v.1.1.1.2.1 + v.1.1.1.2.2) ≤ 2 * n; omega⟩,
    Or.inl ⟨(gameab_alice_depth_eq v).1,
      gridGraph_adj_iff_exists_gridStep.mpr ⟨f v.1.1.1, rfl⟩, rfl⟩⟩

private def mkBobStratGameab (n : ℕ) (g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) :
    (gameab n).BobStrategy := fun v ↦
  ⟨⟨⟨(v.1.1.1.1, gridStep v.1.1.1.2 (g v.1.1.1)), by
      have hD := gameab_bob_depth_eq v; have hS := gridStep_sum v.1.1.1.2 (g v.1.1.1)
      exact Or.inl (by simp only [gridGraph_depth]; omega)⟩, by
      have hD := gameab_bob_depth_eq v; have hS := gridStep_sum v.1.1.1.2 (g v.1.1.1)
      change (v.1.1.1.1.1 + v.1.1.1.1.2) +
        ((gridStep v.1.1.1.2 (g v.1.1.1)).1 + (gridStep v.1.1.1.2 (g v.1.1.1)).2) ≤ 2 * n; omega⟩,
    Or.inr ⟨(gameab_bob_depth_eq v).1, rfl,
      gridGraph_adj_iff_exists_gridStep.mpr ⟨g v.1.1.1, rfl⟩⟩⟩

private lemma gameab_turn_of_eq {n : ℕ} {a : gridGrid.LeDepth (2 * n)}
    (h : a.1.1.1.1 + a.1.1.1.2 = a.1.1.2.1 + a.1.1.2.2) : (gameab n).turn a = .alice := by
  simp only [gameab_def, DecisionGraph.truncateGraph_turn, gridGrid_depth]
  have hE : ((a.1.1.1.1 + a.1.1.1.2) + (a.1.1.2.1 + a.1.1.2.2)) % 2 = 0 := by omega
  simp [hE]

private lemma gameab_turn_of_succ {n : ℕ} {a : gridGrid.LeDepth (2 * n)}
    (h : a.1.1.1.1 + a.1.1.1.2 = a.1.1.2.1 + a.1.1.2.2 + 1) : (gameab n).turn a = .bob := by
  simp only [gameab_def, DecisionGraph.truncateGraph_turn, gridGrid_depth]
  have hO : ((a.1.1.1.1 + a.1.1.1.2) + (a.1.1.2.1 + a.1.1.2.2)) % 2 ≠ 0 := by omega
  simp [hO]

private lemma gameab_int_alice {n k : ℕ} (hk : k < n) (v : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k) (hb : v.1.1.2.1 + v.1.1.2.2 = k) :
    v ∈ (gameab n).interior ∧ (gameab n).turn v = .alice :=
  ⟨(GameGraph.not_mem_boundary_iff_mem_interior _).mp
    (by rw [gameab_def, gridGrid.mem_boundary_truncateGraph_iff, gridGrid_depth]; omega),
    gameab_turn_of_eq (ha.trans hb.symm)⟩

private lemma gameab_int_bob {n k : ℕ} (v : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k + 1) (hb : v.1.1.2.1 + v.1.1.2.2 = k) :
    v ∈ (gameab n).interior ∧ (gameab n).turn v = .bob :=
  ⟨(GameGraph.not_mem_boundary_iff_mem_interior _).mp
    (by have := v.2; rw [gameab_def, gridGrid.mem_boundary_truncateGraph_iff, gridGrid_depth] at *
        omega),
    gameab_turn_of_succ (by omega)⟩

private lemma outcomeFrom_gameab_alice_mk {n k : ℕ} (hk : k < n)
    (f : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) (σ₂ : (gameab n).BobStrategy) (v w : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k) (hb : v.1.1.2.1 + v.1.1.2.2 = k)
    (hw : w.1.1 = (gridStep v.1.1.1 (f v.1.1), v.1.1.2)) :
    (gameab n).outcomeFrom (mkAliceStratGameab n f) σ₂ v =
      (gameab n).outcomeFrom (mkAliceStratGameab n f) σ₂ w := by
  obtain ⟨hvInt, ht⟩ := gameab_int_alice hk v ha hb
  rw [(gameab n).outcomeFrom_alice _ σ₂ hvInt ht,
    show (mkAliceStratGameab n f ⟨v, hvInt, ht⟩).1 = w from Subtype.ext (Subtype.ext hw.symm)]

private lemma outcomeFrom_gameab_bob_mk {n k : ℕ} (σ₁ : (gameab n).AliceStrategy)
    (g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) (v w : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k + 1) (hb : v.1.1.2.1 + v.1.1.2.2 = k)
    (hw : w.1.1 = (v.1.1.1, gridStep v.1.1.2 (g v.1.1))) :
    (gameab n).outcomeFrom σ₁ (mkBobStratGameab n g) v =
      (gameab n).outcomeFrom σ₁ (mkBobStratGameab n g) w := by
  obtain ⟨hvInt, ht⟩ := gameab_int_bob v ha hb
  rw [(gameab n).outcomeFrom_bob σ₁ _ hvInt ht,
    show (mkBobStratGameab n g ⟨v, hvInt, ht⟩).1 = w from Subtype.ext (Subtype.ext hw.symm)]

private lemma outcomeFrom_gameab_boundary_val {n : ℕ} (σ₁ : (gameab n).AliceStrategy)
    (σ₂ : (gameab n).BobStrategy) (v : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = n) (hb : v.1.1.2.1 + v.1.1.2.2 = n) :
    ((gameab n).outcomeFrom σ₁ σ₂ v).1.1.1 = v.1.1 := by
  have hvB : v ∈ (gameab n).boundary := by
    rw [gameab_def, gridGrid.mem_boundary_truncateGraph_iff, gridGrid_depth]; omega
  rw [(gameab n).outcomeFrom_boundary σ₁ σ₂ hvB]

private def simGameabRound (f g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  let a' := gridStep p.1 (f p); (a', gridStep p.2 (g (a', p.2)))

private lemma outcomeFrom_gameab_round_mk {n k : ℕ} (hk : k < n)
    (f g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) (v : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k) (hb : v.1.1.2.1 + v.1.1.2.2 = k) :
    ∃ w : gridGrid.LeDepth (2 * n), w.1.1 = simGameabRound f g v.1.1 ∧
      w.1.1.1.1 + w.1.1.1.2 = k + 1 ∧ w.1.1.2.1 + w.1.1.2.2 = k + 1 ∧
      (gameab n).outcomeFrom (mkAliceStratGameab n f) (mkBobStratGameab n g) v =
        (gameab n).outcomeFrom (mkAliceStratGameab n f) (mkBobStratGameab n g) w := by
  let a' := gridStep v.1.1.1 (f v.1.1)
  have ha' : a'.1 + a'.2 = k + 1 := (gridStep_sum v.1.1.1 (f v.1.1)).trans (by omega)
  let u : gridGrid.LeDepth (2 * n) := mkGameabVert a' v.1.1.2 (Or.inr (by omega)) (by omega)
  have h1 := outcomeFrom_gameab_alice_mk hk f (mkBobStratGameab n g) v u ha hb rfl
  let b' := gridStep v.1.1.2 (g (a', v.1.1.2))
  have hb' : b'.1 + b'.2 = k + 1 := (gridStep_sum v.1.1.2 (g (a', v.1.1.2))).trans (by omega)
  let w : gridGrid.LeDepth (2 * n) := mkGameabVert a' b' (Or.inl (by omega)) (by omega)
  exact ⟨w, rfl, ha', hb', h1.trans (outcomeFrom_gameab_bob_mk _ g u w ha' hb rfl)⟩

private lemma outcomeFrom_gameab_round_any_bob {n k : ℕ} (hk : k < n)
    (f : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) (σ₂ : (gameab n).BobStrategy) (v : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k) (hb : v.1.1.2.1 + v.1.1.2.2 = k) :
    ∃ (c : Fin 2) (w : gridGrid.LeDepth (2 * n)),
      w.1.1 = (gridStep v.1.1.1 (f v.1.1), gridStep v.1.1.2 c) ∧
      w.1.1.1.1 + w.1.1.1.2 = k + 1 ∧ w.1.1.2.1 + w.1.1.2.2 = k + 1 ∧
      (gameab n).outcomeFrom (mkAliceStratGameab n f) σ₂ v =
        (gameab n).outcomeFrom (mkAliceStratGameab n f) σ₂ w := by
  let a' := gridStep v.1.1.1 (f v.1.1)
  have ha' : a'.1 + a'.2 = k + 1 := (gridStep_sum v.1.1.1 (f v.1.1)).trans (by omega)
  let u : gridGrid.LeDepth (2 * n) := mkGameabVert a' v.1.1.2 (Or.inr (by omega)) (by omega)
  have h1 := outcomeFrom_gameab_alice_mk hk f σ₂ v u ha hb rfl
  obtain ⟨huInt, ht⟩ := gameab_int_bob u ha' hb
  let nxt := σ₂ ⟨u, huInt, ht⟩
  rcases (nxt.2 : gridGrid.graph.Adj u.1 nxt.1.1) with ⟨hE, _, _⟩ | ⟨_, haEq, hAdjB⟩
  · change a'.1 + a'.2 = v.1.1.2.1 + v.1.1.2.2 at hE; omega
  · obtain ⟨c, hc⟩ := gridGraph_adj_iff_exists_gridStep.mp hAdjB
    have hw : nxt.1.1.1 = (a', gridStep v.1.1.2 c) := Prod.ext haEq.symm hc
    refine ⟨c, nxt.1, hw, by rw [hw]; exact ha', ?_,
      h1.trans ((gameab n).outcomeFrom_bob _ σ₂ huInt ht)⟩
    rw [hw]; exact (gridStep_sum v.1.1.2 c).trans (by omega)

private lemma outcomeFrom_gameab_round_any_alice {n k : ℕ} (hk : k < n)
    (σ₁ : (gameab n).AliceStrategy) (g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) (v : gridGrid.LeDepth (2 * n))
    (ha : v.1.1.1.1 + v.1.1.1.2 = k) (hb : v.1.1.2.1 + v.1.1.2.2 = k) :
    ∃ (c : Fin 2) (w : gridGrid.LeDepth (2 * n)),
      w.1.1 = (let a' := gridStep v.1.1.1 c; (a', gridStep v.1.1.2 (g (a', v.1.1.2)))) ∧
      w.1.1.1.1 + w.1.1.1.2 = k + 1 ∧ w.1.1.2.1 + w.1.1.2.2 = k + 1 ∧
      (gameab n).outcomeFrom σ₁ (mkBobStratGameab n g) v =
        (gameab n).outcomeFrom σ₁ (mkBobStratGameab n g) w := by
  obtain ⟨hvInt, ht⟩ := gameab_int_alice hk v ha hb
  let nxt := σ₁ ⟨v, hvInt, ht⟩
  rcases (nxt.2 : gridGrid.graph.Adj v.1 nxt.1.1) with ⟨_, hAdjA, hbEq⟩ | ⟨hS, _, _⟩
  · obtain ⟨c, hc⟩ := gridGraph_adj_iff_exists_gridStep.mp hAdjA
    have hu : nxt.1.1.1 = (gridStep v.1.1.1 c, v.1.1.2) := Prod.ext hc hbEq.symm
    let a' := gridStep v.1.1.1 c
    have ha' : a'.1 + a'.2 = k + 1 := (gridStep_sum v.1.1.1 c).trans (by omega)
    have huA : nxt.1.1.1.1.1 + nxt.1.1.1.1.2 = k + 1 := by rw [hu]; exact ha'
    have huB : nxt.1.1.1.2.1 + nxt.1.1.1.2.2 = k := by rw [hu]; exact hb
    let b' := gridStep v.1.1.2 (g (a', v.1.1.2))
    have hb' : b'.1 + b'.2 = k + 1 := (gridStep_sum v.1.1.2 _).trans (by omega)
    let w : gridGrid.LeDepth (2 * n) := mkGameabVert a' b' (Or.inl (by omega)) (by omega)
    have h2 : (gameab n).outcomeFrom σ₁ (mkBobStratGameab n g) nxt.1 =
        (gameab n).outcomeFrom σ₁ (mkBobStratGameab n g) w := by
      refine outcomeFrom_gameab_bob_mk σ₁ g nxt.1 w huA huB ?_; rw [hu]; rfl
    exact ⟨c, w, rfl, ha', hb', ((gameab n).outcomeFrom_alice σ₁ _ hvInt ht).trans h2⟩
  · simp only [gridGraph_depth] at hS; omega

private lemma outcome_gameab_three_val (f g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2) :
    ((gameab 3).outcome (mkAliceStratGameab 3 f) (mkBobStratGameab 3 g)).1.1.1 =
      simGameabRound f g (simGameabRound f g (simGameabRound f g ((0, 0), (0, 0)))) := by
  obtain ⟨v₁, hv₁, ha₁, hb₁, h01⟩ :=
    outcomeFrom_gameab_round_mk (n := 3) (k := 0) (by omega) f g (gameab 3).root rfl rfl
  obtain ⟨v₂, hv₂, ha₂, hb₂, h12⟩ :=
    outcomeFrom_gameab_round_mk (n := 3) (k := 1) (by omega) f g v₁ ha₁ hb₁
  obtain ⟨v₃, hv₃, ha₃, hb₃, h23⟩ :=
    outcomeFrom_gameab_round_mk (n := 3) (k := 2) (by omega) f g v₂ ha₂ hb₂
  rw [GameGraph.outcome_def, h01, h12, h23, outcomeFrom_gameab_boundary_val _ _ v₃ ha₃ hb₃,
    hv₃, hv₂, hv₁]; rfl

end GridGameHelpers

/-! ### Strictness of $\mathcal{Z}(L) \subset \mathcal{Z}_{\rm strat} \subset
\mathcal{Z}^\uparrow(L)$ -/

section StrictInclusions

private lemma univ_mem_zeroSets_booleanFn {V : Type*} (G : GameGraph V) [IsGameGraph G] :
    have := G.finite_boundary
    (@Finset.univ G.boundary (Fintype.ofFinite G.boundary)) ∈ zeroSets G.booleanFn := by
  have := G.finite_boundary
  let _ : Fintype G.boundary := Fintype.ofFinite G.boundary
  rw [mem_zeroSets_iff]
  have hFalse :
      (fun i : G.boundary ↦
        ! @decide (i ∈ (Finset.univ : Finset G.boundary)) (Classical.propDecidable _)) =
      fun _ ↦ false := by ext i; simp
  rw [hFalse, ← G.alice_winning_iff_booleanFn_eq_false]
  exact ⟨fun u ↦ ⟨Classical.choose u.2.1, Classical.choose_spec u.2.1⟩, fun _ ↦ rfl⟩

private lemma stratZeroSets_ssubset_zeroSets_ltimes_two {α β : Type*}
    (D₁ : DecisionGraph α) (D₂ : DecisionGraph β) [h₁ : IsDecisionGraph D₁]
    [h₂ : IsDecisionGraph D₂] {a₀ a₁ : α} (ha₀ : D₁.graph.Adj D₁.root a₀)
    (ha₁ : D₁.graph.Adj D₁.root a₁) (hne : a₀ ≠ a₁) :
    ((D₁.ltimes D₂).truncateGraph 2).stratZeroSets ⊂
      zeroSets ((D₁.ltimes D₂).truncateGraph 2).booleanFn := by
  let G := (D₁.ltimes D₂).truncateGraph 2
  have hD0 : (D₁.ltimes D₂).depth G.root.1 = 0 :=
    (DecisionGraph.instIsDecisionGraphLtimes D₁ D₂).depth_root
  refine ssubset_iff_subset_ne.mpr ⟨G.stratZeroSets_subset_zeroSets, fun hEq ↦ ?_⟩
  have := G.finite_boundary
  let _ : Fintype G.boundary := Fintype.ofFinite G.boundary
  obtain ⟨σ₁, hσ₁⟩ := G.mem_stratZeroSets_iff.mp (hEq.symm ▸ univ_mem_zeroSets_booleanFn G)
  have hRootInt : G.root ∈ G.interior := (GameGraph.not_mem_boundary_iff_mem_interior G).mp
    (by rw [(D₁.ltimes D₂).mem_boundary_truncateGraph_iff, hD0]; decide)
  have hRootTurn : G.turn G.root = .alice := by
    change ((D₁.ltimes D₂).truncateGraph 2).turn G.root = .alice
    rw [DecisionGraph.truncateGraph_turn, hD0]; rfl
  let u := σ₁ ⟨G.root, hRootInt, hRootTurn⟩
  have hFstConst : ∀ σ₂ : G.BobStrategy, (G.outcome σ₁ σ₂).1.1.1.1 = u.1.1.1.1 := fun σ₂ ↦ by
    rw [GameGraph.outcome_def, G.outcomeFrom_alice σ₁ σ₂ hRootInt hRootTurn]
    have hDepthU : (D₁.ltimes D₂).depth u.1.1 = 1 :=
      ((DecisionGraph.instIsDecisionGraphLtimes D₁ D₂).depth_adj u.2).trans (by rw [hD0])
    have huInt : u.1 ∈ G.interior := (GameGraph.not_mem_boundary_iff_mem_interior G).mp
      (by rw [(D₁.ltimes D₂).mem_boundary_truncateGraph_iff, hDepthU]; decide)
    have huTurn : G.turn u.1 = .bob := by
      change ((D₁.ltimes D₂).truncateGraph 2).turn u.1 = .bob
      rw [DecisionGraph.truncateGraph_turn, hDepthU]; rfl
    rw [G.outcomeFrom_bob σ₁ σ₂ huInt huTurn]
    let w := σ₂ ⟨u.1, huInt, huTurn⟩
    have hDepthW : (D₁.ltimes D₂).depth w.1.1 = 2 :=
      ((DecisionGraph.instIsDecisionGraphLtimes D₁ D₂).depth_adj
        (w.2 : (D₁.ltimes D₂).graph.Adj u.1.1 w.1.1)).trans (by rw [hDepthU])
    have hwB : w.1 ∈ G.boundary := ((D₁.ltimes D₂).mem_boundary_truncateGraph_iff 2 w.1).mpr hDepthW
    rw [G.outcomeFrom_boundary σ₁ σ₂ hwB]
    rcases (DecisionGraph.ltimes_adj D₁ D₂ u.1.1 w.1.1).mp w.2 with ⟨hE, _, _⟩ | ⟨_, haEq, _⟩
    · rw [DecisionGraph.ltimes_depth] at hDepthU; omega
    · exact haEq.symm
  obtain ⟨b₀, hb₀⟩ := h₂.out_nonempty D₂.root
  have hda₀ : D₁.depth a₀ = 1 := (h₁.depth_adj ha₀).trans (by rw [h₁.depth_root])
  have hda₁ : D₁.depth a₁ = 1 := (h₁.depth_adj ha₁).trans (by rw [h₁.depth_root])
  have hdb₀ : D₂.depth b₀ = 1 := (h₂.depth_adj hb₀).trans (by rw [h₂.depth_root])
  let p₀ : DecisionGraph.LtimesVert D₁ D₂ := ⟨(a₀, b₀), Or.inl (hda₀.trans hdb₀.symm)⟩
  let p₁ : DecisionGraph.LtimesVert D₁ D₂ := ⟨(a₁, b₀), Or.inl (hda₁.trans hdb₀.symm)⟩
  have hp₀ : (D₁.ltimes D₂).depth p₀ = 2 := by
    rw [DecisionGraph.ltimes_depth]; change D₁.depth a₀ + D₂.depth b₀ = 2; omega
  have hp₁ : (D₁.ltimes D₂).depth p₁ = 2 := by
    rw [DecisionGraph.ltimes_depth]; change D₁.depth a₁ + D₂.depth b₀ = 2; omega
  let v₀ : G.boundary := ⟨⟨p₀, hp₀.le⟩, ((D₁.ltimes D₂).mem_boundary_truncateGraph_iff 2 _).mpr hp₀⟩
  let v₁ : G.boundary := ⟨⟨p₁, hp₁.le⟩, ((D₁.ltimes D₂).mem_boundary_truncateGraph_iff 2 _).mpr hp₁⟩
  obtain ⟨σ₂₀, hOut₀⟩ := G.mem_stratZeroSet_iff.mp (hσ₁.symm ▸ Finset.mem_univ v₀)
  obtain ⟨σ₂₁, hOut₁⟩ := G.mem_stratZeroSet_iff.mp (hσ₁.symm ▸ Finset.mem_univ v₁)
  exact hne (((congrArg (fun x : G.boundary ↦ x.1.1.1.1) hOut₀).symm.trans (hFstConst σ₂₀)).trans
    ((congrArg (fun x : G.boundary ↦ x.1.1.1.1) hOut₁).symm.trans (hFstConst σ₂₁)).symm)

/-- Strictness of the right inclusion $\mathcal{Z}_{\rm strat} \subset \mathcal{Z}^\uparrow(L)$
on $G_2(\mathbb{T} \ltimes \mathbb{N}^2)$: the full boundary belongs to
$\mathcal{Z}^\uparrow(L)$, whereas every pure Alice strategy fixes Alice's first move and
therefore reaches only outcomes sharing a common first coordinate. -/
theorem stratZeroSets_ssubset_zeroSets_gameAb :
    (gameAb 1).stratZeroSets ⊂ zeroSets (gameAb 1).booleanFn :=
  stratZeroSets_ssubset_zeroSets_ltimes_two binTreeGraph gridGraph ⟨0, rfl⟩ ⟨1, rfl⟩ (by decide)

/-- Strictness of the right inclusion $\mathcal{Z}_{\rm strat} \subset \mathcal{Z}^\uparrow(L)$
on $G_2(\mathbb{N}^2 \ltimes \mathbb{N}^2)$. -/
theorem stratZeroSets_ssubset_zeroSets_gameab :
    (gameab 1).stratZeroSets ⊂ zeroSets (gameab 1).booleanFn :=
  stratZeroSets_ssubset_zeroSets_ltimes_two gridGraph gridGraph (Or.inl rfl) (Or.inr rfl)
    (by decide)

private def fMinAb3 : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 := fun (a, _) ↦ if a.1 < 2 then 0 else 1

private def fNonminAb3 : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2
  | ((0, 0), _) => 0 | ((1, 0), (1, 0)) => 0 | ((1, 0), _) => 1
  | ((2, 0), (1, 1)) => 0 | ((2, 0), _) => 1 | ((1, 1), _) => 0 | _ => 0

private def gBob30 : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 := fun _ ↦ 0
private def gBob21 : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 := fun (_, b) ↦ if b.1 < 2 then 0 else 1
private def gBob12 : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 := fun (_, b) ↦ if b = (0, 1) then 0 else 1
private def gBob03 : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 := fun _ ↦ 1
private def gBobTrap : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 := fun (_, b) ↦ if b = (1, 0) then 1 else 0

private lemma outcome_fMinAb3_coords (σ₂ : (gameab 3).BobStrategy) :
    ∃ c₀ c₁ c₂ : Fin 2,
      ((gameab 3).outcome (mkAliceStratGameab 3 fMinAb3) σ₂).1.1.1 =
        ((2, 1), gridStep (gridStep (gridStep (0, 0) c₀) c₁) c₂) := by
  obtain ⟨c₀, v₁, hv₁, ha₁, hb₁, h01⟩ :=
    outcomeFrom_gameab_round_any_bob (n := 3) (k := 0) (by omega) fMinAb3 σ₂
      (gameab 3).root rfl rfl
  obtain ⟨c₁, v₂, hv₂, ha₂, hb₂, h12⟩ :=
    outcomeFrom_gameab_round_any_bob (n := 3) (k := 1) (by omega) fMinAb3 σ₂ v₁ ha₁ hb₁
  obtain ⟨c₂, v₃, hv₃, ha₃, hb₃, h23⟩ :=
    outcomeFrom_gameab_round_any_bob (n := 3) (k := 2) (by omega) fMinAb3 σ₂ v₂ ha₂ hb₂
  refine ⟨c₀, c₁, c₂, ?_⟩
  rw [GameGraph.outcome_def, h01, h12, h23, outcomeFrom_gameab_boundary_val _ _ v₃ ha₃ hb₃,
    hv₃, hv₂, hv₁]
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> rfl

/-- Strictness of the left inclusion $\mathcal{Z}(L) \subset \mathcal{Z}_{\rm strat}$ on
$G_6(\mathbb{N}^2 \ltimes \mathbb{N}^2)$: there exists a pure strategy for Alice whose outcome set
strictly contains the outcome set of another pure Alice strategy, and is therefore in
$\mathcal{Z}_{\rm strat} \setminus \mathcal{Z}(L)$. -/
theorem minZeroSets_ssubset_stratZeroSets_gameab :
    minZeroSets (gameab 3).booleanFn ⊂ (gameab 3).stratZeroSets := by
  refine ssubset_iff_subset_ne.mpr ⟨(gameab 3).minZeroSets_subset_stratZeroSets, fun hEq ↦ ?_⟩
  let σMin := mkAliceStratGameab 3 fMinAb3
  let σNonmin := mkAliceStratGameab 3 fNonminAb3
  have hSub : (gameab 3).stratZeroSet σMin ⊆ (gameab 3).stratZeroSet σNonmin := by
    intro v hv
    obtain ⟨σ₂, rfl⟩ := (gameab 3).mem_stratZeroSet_iff.mp hv
    obtain ⟨c₀, c₁, c₂, hVal⟩ := outcome_fMinAb3_coords σ₂
    rw [(gameab 3).mem_stratZeroSet_iff]
    have hReach : ∃ g : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2,
        simGameabRound fNonminAb3 g
          (simGameabRound fNonminAb3 g (simGameabRound fNonminAb3 g ((0, 0), (0, 0)))) =
          ((2, 1), gridStep (gridStep (gridStep (0, 0) c₀) c₁) c₂) := by
      fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;>
        first | exact ⟨gBob30, by decide⟩ | exact ⟨gBob21, by decide⟩ |
          exact ⟨gBob12, by decide⟩ | exact ⟨gBob03, by decide⟩
    obtain ⟨g, hg⟩ := hReach
    refine ⟨mkBobStratGameab 3 g, ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    rw [outcome_gameab_three_val, hg, hVal]
  have hNe : (gameab 3).stratZeroSet σMin ≠ (gameab 3).stratZeroSet σNonmin := by
    intro hSetEq
    let wTrap := (gameab 3).outcome σNonmin (mkBobStratGameab 3 gBobTrap)
    have hwMem : wTrap ∈ (gameab 3).stratZeroSet σMin :=
      hSetEq.symm ▸ (gameab 3).mem_stratZeroSet_iff.mpr ⟨mkBobStratGameab 3 gBobTrap, rfl⟩
    obtain ⟨σ₂, hOut⟩ := (gameab 3).mem_stratZeroSet_iff.mp hwMem
    obtain ⟨_, _, _, hMinVal⟩ := outcome_fMinAb3_coords σ₂
    have hTrapVal : wTrap.1.1.1 = ((3, 0), (2, 1)) :=
      (outcome_gameab_three_val fNonminAb3 gBobTrap).trans (by decide)
    have hFst : ((2, 1) : ℕ × ℕ) = (3, 0) :=
      (congrArg Prod.fst hMinVal).symm.trans
        ((congrArg (fun x : (gameab 3).boundary ↦ x.1.1.1.1) hOut).trans
          (congrArg Prod.fst hTrapVal))
    revert hFst; decide
  have hNonminStrat : (gameab 3).stratZeroSet σNonmin ∈ (gameab 3).stratZeroSets := ⟨σNonmin, rfl⟩
  rw [← hEq] at hNonminStrat
  exact hNe (hNonminStrat.2 _ ((gameab 3).stratZeroSets_subset_zeroSets ⟨σMin, rfl⟩) hSub)

end StrictInclusions

/-! ### Figure 7 Counterexample and `ru → rd` Boundary Transitions -/

section Figure7Counterexample

private def gridPairStep (p q : (ℕ × ℕ) × (ℕ × ℕ)) : Option ToomStep :=
  if p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧
      (q.1 = (p.1.1 + 1, p.1.2) ∨ q.1 = (p.1.1, p.1.2 + 1)) ∧ p.2 = q.2 then
    some .su
  else if p.1.1 + p.1.2 = p.2.1 + p.2.2 + 1 ∧ p.1 = q.1 ∧
      (q.2 = (p.2.1 + 1, p.2.2) ∨ q.2 = (p.2.1, p.2.2 + 1)) then
    if q.2 = (p.2.1 + 1, p.2.2) then some .ru else some .lu
  else if q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
      (p.1 = (q.1.1 + 1, q.1.2) ∨ p.1 = (q.1.1, q.1.2 + 1)) ∧ q.2 = p.2 then
    some .sd
  else if q.1.1 + q.1.2 = q.2.1 + q.2.2 + 1 ∧ q.1 = p.1 ∧
      (p.2 = (q.2.1 + 1, q.2.2) ∨ p.2 = (q.2.1, q.2.2 + 1)) then
    if p.2 = (q.2.1 + 1, q.2.2) then some .ld else some .rd
  else none

private lemma gameab_adj_iff {n : ℕ} (a b : gridGrid.LeDepth (2 * n)) :
    (gameab n).graph.Adj a b ↔
      (a.1.1.1.1 + a.1.1.1.2 = a.1.1.2.1 + a.1.1.2.2 ∧
        (b.1.1.1 = (a.1.1.1.1 + 1, a.1.1.1.2) ∨ b.1.1.1 = (a.1.1.1.1, a.1.1.1.2 + 1)) ∧
        a.1.1.2 = b.1.1.2) ∨
      (a.1.1.1.1 + a.1.1.1.2 = a.1.1.2.1 + a.1.1.2.2 + 1 ∧ a.1.1.1 = b.1.1.1 ∧
        (b.1.1.2 = (a.1.1.2.1 + 1, a.1.1.2.2) ∨ b.1.1.2 = (a.1.1.2.1, a.1.1.2.2 + 1))) := by
  rw [gameab_def, DecisionGraph.truncateGraph_adj]
  exact (DecisionGraph.ltimes_adj gridGraph gridGraph a.1 b.1).trans
    (by simp only [gridGraph_depth, gridGraph_adj])

private lemma bobCoord_eq_gridStep_zero_iff {n : ℕ} (a b : gridGrid.LeDepth (2 * n)) :
    bobCoordLtimes gridGraph (2 * n) b = gridStep (bobCoordLtimes gridGraph (2 * n) a) 0 ↔
      b.1.1.2 = (a.1.1.2.1 + 1, a.1.1.2.2) := by
  have ha : bobCoordLtimes gridGraph (2 * n) a = a.1.1.2 := bobCoordLtimes_apply gridGraph _ a
  have hb : bobCoordLtimes gridGraph (2 * n) b = b.1.1.2 := bobCoordLtimes_apply gridGraph _ b
  rw [ha, hb]; rcases a.1.1.2 with ⟨bi, bj⟩; rw [gridStep_zero]

private lemma toomStepOfEdge_gameab_of_gridPairStep {n : ℕ} {u w : gridGrid.LeDepth (2 * n)}
    {s : ToomStep} (hs : gridPairStep u.1.1 w.1.1 = some s) :
    toomStepOfEdge (gameab n) (bobCoordLtimes gridGraph (2 * n)) u w = some s := by
  dsimp only [gridPairStep] at hs
  split_ifs at hs with hc1 hc2 hb2 hc3 hc4 hb4
  · cases hs; exact toomStepOfEdge_of_adj_alice ((gameab_adj_iff u w).mpr (Or.inl hc1))
      (gameab_turn_of_eq hc1.1)
  · cases hs; exact toomStepOfEdge_of_adj_bob_zero ((gameab_adj_iff u w).mpr (Or.inr hc2))
      (gameab_turn_of_succ hc2.1) ((bobCoord_eq_gridStep_zero_iff u w).mpr hb2)
  · cases hs; exact toomStepOfEdge_of_adj_bob_one ((gameab_adj_iff u w).mpr (Or.inr hc2))
      (gameab_turn_of_succ hc2.1) (mt (bobCoord_eq_gridStep_zero_iff u w).mp hb2)
  · cases hs; exact toomStepOfEdge_of_rev_alice ((gameab_adj_iff w u).mpr (Or.inl hc3))
      (gameab_turn_of_eq hc3.1)
  · cases hs; exact toomStepOfEdge_of_rev_bob_zero ((gameab_adj_iff w u).mpr (Or.inr hc4))
      (gameab_turn_of_succ hc4.1) ((bobCoord_eq_gridStep_zero_iff w u).mpr hb4)
  · cases hs; exact toomStepOfEdge_of_rev_bob_one ((gameab_adj_iff w u).mpr (Or.inr hc4))
      (gameab_turn_of_succ hc4.1) (mt (bobCoord_eq_gridStep_zero_iff w u).mp hb4)

private def fig7Coord (i : Fin 25) : (ℕ × ℕ) × (ℕ × ℕ) :=
  match i.1 with
  | 0 => ((0, 0), (0, 0)) | 1 => ((1, 0), (0, 0)) | 2 => ((1, 0), (1, 0)) | 3 => ((2, 0), (1, 0))
  | 4 => ((2, 0), (2, 0)) | 5 => ((2, 0), (1, 0)) | 6 => ((2, 0), (1, 1)) | 7 => ((2, 0), (1, 0))
  | 8 => ((1, 0), (1, 0)) | 9 => ((1, 0), (0, 0)) | 10 => ((1, 0), (0, 1)) | 11 => ((1, 1), (0, 1))
  | 12 => ((1, 1), (1, 1)) | 13 => ((1, 1), (1, 0)) | 14 => ((0, 1), (1, 0))
  | 15 => ((0, 1), (0, 0)) | 16 => ((0, 1), (0, 1)) | 17 => ((0, 2), (0, 1))
  | 18 => ((0, 2), (1, 1)) | 19 => ((0, 2), (0, 1)) | 20 => ((0, 2), (0, 2))
  | 21 => ((0, 2), (0, 1)) | 22 => ((0, 1), (0, 1)) | 23 => ((0, 1), (0, 0)) | _ => ((0, 0), (0, 0))

private lemma fig7Coord_valid : ∀ i : Fin 25,
    ((fig7Coord i).1.1 + (fig7Coord i).1.2 = (fig7Coord i).2.1 + (fig7Coord i).2.2 ∨
      (fig7Coord i).1.1 + (fig7Coord i).1.2 = (fig7Coord i).2.1 + (fig7Coord i).2.2 + 1) ∧
    ((fig7Coord i).1.1 + (fig7Coord i).1.2) + ((fig7Coord i).2.1 + (fig7Coord i).2.2) ≤ 4 := by
  decide

private def fig7Vert (i : Fin 25) : gridGrid.LeDepth 4 :=
  ⟨⟨fig7Coord i, (fig7Coord_valid i).1⟩, (fig7Coord_valid i).2⟩
private def fig7List : List (gridGrid.LeDepth 4) := List.ofFn fig7Vert
private lemma fig7List_length : fig7List.length = 25 := by simp [fig7List]

private def fig7StepNat (k : ℕ) : ToomStep :=
  if hk : k + 1 < 25 then
    (gridPairStep (fig7Coord ⟨k, by omega⟩) (fig7Coord ⟨k + 1, hk⟩)).getD .su
  else .su

private def fig7VisitNat (k : ℕ) : Option VisitKind :=
  if k = 0 then some .up else if k + 1 = 25 then some .down
  else if (fig7StepNat (k - 1)).isUp then (if (fig7StepNat k).isUp then some .up else none)
  else (if (fig7StepNat k).isUp then some .circ else some .down)

private lemma fig7_step_isSome : ∀ i : Fin 24,
    (gridPairStep (fig7Coord ⟨i.1, by omega⟩) (fig7Coord ⟨i.1 + 1, by omega⟩)).isSome := by decide

private lemma walkStep_fig7List (k : ℕ) (hk : k + 1 < 25) :
    walkStep (gameab 2) (bobCoordLtimes gridGraph 4) fig7List k = fig7StepNat k := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (fig7_step_isSome ⟨k, by omega⟩)
  have hLen : k + 1 < fig7List.length := by rw [fig7List_length]; exact hk
  have hEdge : toomStepOfEdge (gameab 2) (bobCoordLtimes gridGraph 4)
      fig7List[k] fig7List[k + 1] = some s := by
    simp only [fig7List, List.getElem_ofFn]; exact toomStepOfEdge_gameab_of_gridPairStep hs
  rw [walkStep_eq_of_toomStepOfEdge _ _ hLen hEdge]
  simp only [fig7StepNat, hk, ↓reduceDIte, hs, Option.getD_some]

private lemma visitKindAt_fig7List (k : ℕ) (hk : k < 25) :
    visitKindAt (gameab 2) (bobCoordLtimes gridGraph 4) fig7List k = fig7VisitNat k := by
  by_cases hk0 : k = 0
  · subst hk0; exact visitKindAt_zero (gameab 2) (bobCoordLtimes gridGraph 4) fig7List
  · by_cases hkL : k + 1 = 25
    · have hk24 : k = 24 := by omega
      subst hk24; exact visitKindAt_last (gameab 2) (bobCoordLtimes gridGraph 4) (ψ := fig7List)
        (by rw [fig7List_length]; omega)
    · have h0 : 0 < k := by omega
      have hL : k + 1 < fig7List.length := by rw [fig7List_length]; omega
      have hw1 := congrArg ToomStep.isUp (walkStep_fig7List (k - 1) (by omega))
      have hw2 := congrArg ToomStep.isUp (walkStep_fig7List k (by omega))
      cases h1 : (fig7StepNat (k - 1)).isUp <;> cases h2 : (fig7StepNat k).isUp
      · exact ((visitKindAt_interior_eq_some_down_iff _ _ h0 hL).mpr
          ⟨hw1.trans h1, hw2.trans h2⟩).trans (by simp [fig7VisitNat, hk0, hkL, h1, h2])
      · exact ((visitKindAt_interior_eq_some_circ_iff _ _ h0 hL).mpr
          ⟨hw1.trans h1, hw2.trans h2⟩).trans (by simp [fig7VisitNat, hk0, hkL, h1, h2])
      · exact ((visitKindAt_interior_eq_none_iff _ _ h0 hL).mpr
          ⟨hw1.trans h1, by rw [ToomStep.isDown_eq_not_isUp, hw2, h2]; rfl⟩).trans
          (by simp [fig7VisitNat, hk0, hkL, h1, h2])
      · exact ((visitKindAt_interior_eq_some_up_iff _ _ h0 hL).mpr
          ⟨hw1.trans h1, hw2.trans h2⟩).trans (by simp [fig7VisitNat, hk0, hkL, h1, h2])

private lemma fig7_rules_check : ∀ i : Fin 25, 0 < i.1 → i.1 + 1 < 25 →
    ((((fig7Coord i).1.1 + (fig7Coord i).1.2) + ((fig7Coord i).2.1 + (fig7Coord i).2.2) ≠ 4 →
      (fig7StepNat (i.1 - 1)).ruleInterior (fig7StepNat i.1) = true) ∧
     (((fig7Coord i).1.1 + (fig7Coord i).1.2) + ((fig7Coord i).2.1 + (fig7Coord i).2.2) = 4 →
      (fig7StepNat (i.1 - 1)).ruleBoundary (fig7StepNat i.1) = true)) := by decide
private lemma fig7_visit_order_check : ∀ i j : Fin 25, ∀ sk sm : VisitKind,
    fig7VisitNat i.1 = some sk → fig7VisitNat j.1 = some sm →
      sk.rank ≤ sm.rank → fig7Coord i = fig7Coord j → i.1 ≤ j.1 := by
  intro i j sk sm; cases sk <;> cases sm <;> revert i j <;> decide
private lemma fig7_peak_inj_check : ∀ i j : Fin 25,
    fig7VisitNat i.1 = none → fig7VisitNat j.1 = none → fig7Coord i = fig7Coord j → i = j := by
  decide

private lemma fig7Vert_mem_boundary_iff (i : Fin 25) :
    fig7Vert i ∈ (gameab 2).boundary ↔
      ((fig7Coord i).1.1 + (fig7Coord i).1.2) + ((fig7Coord i).2.1 + (fig7Coord i).2.2) = 4 := by
  change fig7Vert i ∈ (gridGrid.truncateGraph 4).boundary ↔ _
  rw [gridGrid.mem_boundary_truncateGraph_iff]; rfl

private lemma fig7List_isToomCycle :
    IsToomCycle (gameab 2) (bobCoordLtimes gridGraph 4) fig7List where
  len_ge := by rw [fig7List_length]; omega
  head_eq _ := Subtype.ext (Subtype.ext rfl)
  last_eq _ := by
    simp only [fig7List, List.length_ofFn, List.getElem_ofFn]; exact Subtype.ext (Subtype.ext rfl)
  step_valid k hk := by
    rw [fig7List_length] at hk
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (fig7_step_isSome ⟨k, by omega⟩)
    simp only [fig7List, List.getElem_ofFn]; rw [toomStepOfEdge_gameab_of_gridPairStep hs]; rfl
  first_step := Or.inl ((walkStep_fig7List 0 (by omega)).trans (by decide))
  last_step := Or.inl (by
    rw [fig7List_length]; exact (walkStep_fig7List 23 (by omega)).trans (by decide))
  rules k hk0 hk := by
    have hk1 : k + 1 < 25 := by rw [fig7List_length] at hk; exact hk
    have hR := fig7_rules_check ⟨k, by omega⟩ hk0 hk1
    rw [walkStep_fig7List (k - 1) (by omega), walkStep_fig7List k hk1]
    have hElem : fig7List[k]'(Nat.lt_of_succ_lt hk) = fig7Vert ⟨k, by omega⟩ := by
      simp only [fig7List, List.getElem_ofFn]
    rw [hElem]
    refine ⟨fun hInt ↦ hR.1 ?_, fun hB ↦ hR.2 ((fig7Vert_mem_boundary_iff ⟨k, by omega⟩).mp hB)⟩
    exact mt (fig7Vert_mem_boundary_iff ⟨k, by omega⟩).mpr
      ((GameGraph.not_mem_boundary_iff_mem_interior (gameab 2)).mpr hInt)
  visit_order {k m} hk hm {sk sm} hvk hvm hle hEq := by
    have hk25 : k < 25 := by rw [fig7List_length] at hk; exact hk
    have hm25 : m < 25 := by rw [fig7List_length] at hm; exact hm
    rw [visitKindAt_fig7List k hk25] at hvk; rw [visitKindAt_fig7List m hm25] at hvm
    rw [VisitKind.le_iff_rank_le] at hle
    have hVertEq : fig7Vert ⟨k, hk25⟩ = fig7Vert ⟨m, hm25⟩ := by
      simpa only [fig7List, List.getElem_ofFn] using hEq
    exact fig7_visit_order_check ⟨k, hk25⟩ ⟨m, hm25⟩ sk sm hvk hvm hle
      (congrArg (fun v : gridGrid.LeDepth 4 ↦ v.1.1) hVertEq)
  peak_inj {k m} _ hk _ hm hvk hvm hEq := by
    have hk25 : k < 25 := by rw [fig7List_length] at hk; omega
    have hm25 : m < 25 := by rw [fig7List_length] at hm; omega
    rw [visitKindAt_fig7List k hk25] at hvk; rw [visitKindAt_fig7List m hm25] at hvm
    have hVertEq : fig7Vert ⟨k, hk25⟩ = fig7Vert ⟨m, hm25⟩ := by
      simpa only [fig7List, List.getElem_ofFn] using hEq
    exact congrArg Fin.val (fig7_peak_inj_check ⟨k, hk25⟩ ⟨m, hm25⟩ hvk hvm
      (congrArg (fun v : gridGrid.LeDepth 4 ↦ v.1.1) hVertEq))

private def fig7ToomCycle : ToomCycle (gameab 2) (bobCoordLtimes gridGraph 4) :=
  ⟨fig7List, fig7List_isToomCycle⟩
private def isFig7ZeroCoord (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide (p = ((2, 0), (2, 0)) ∨ p = ((2, 0), (1, 1)) ∨ p = ((1, 1), (1, 1)) ∨
    p = ((0, 2), (1, 1)) ∨ p = ((0, 2), (0, 2)))
private def fig7Winner (v : (gameab 2).boundary) : Bool := !isFig7ZeroCoord v.1.1.1
private lemma fig7_present_check : ∀ i : Fin 25,
    ((fig7Coord i).1.1 + (fig7Coord i).1.2) + ((fig7Coord i).2.1 + (fig7Coord i).2.2) = 4 →
      isFig7ZeroCoord (fig7Coord i) = true := by decide
private def gFig7Bob : (ℕ × ℕ) × (ℕ × ℕ) → Fin 2 :=
  fun (a, b) ↦ if b = (0, 0) then (if a = (1, 0) then 1 else 0) else (if b = (0, 1) then 1 else 0)

/-- Counterexample to the converse of Toom-cycle presence on
$G_4(\mathbb{N}^2 \ltimes \mathbb{N}^2)$: there exist a `ToomCycle` $\psi$ and an outcome-winner
assignment $x$ such that $\psi$ is present in $(G_4(\mathbb{N}^2 \ltimes \mathbb{N}^2), x)$
(every boundary vertex visited by $\psi$ has $x = 0$), yet $L^{\rm ab}_4(x) = 1$, i.e., Bob has a
winning strategy and Alice does not. -/
theorem exists_present_toomCycle_not_aliceWinning_gameab :
    ∃ (ψ : ToomCycle (gameab 2) (bobCoordLtimes gridGraph 4))
      (x : (gameab 2).boundary → Bool),
      ψ.Present (gameab 2) (bobCoordLtimes gridGraph 4) x ∧
        (gameab 2).booleanFn x = true := by
  refine ⟨fig7ToomCycle, fig7Winner, ?_, ?_⟩
  · intro k hk hb
    have hk25 : k < 25 := by simpa [fig7ToomCycle, fig7List_length] using hk
    have hElem : fig7ToomCycle.vertices[k] = fig7Vert ⟨k, hk25⟩ := by
      simp only [fig7ToomCycle, fig7List, List.getElem_ofFn]
    have hZ := fig7_present_check ⟨k, hk25⟩ ((fig7Vert_mem_boundary_iff ⟨k, hk25⟩).mp (hElem ▸ hb))
    change (!isFig7ZeroCoord (fig7ToomCycle.vertices[k]).1.1) = false; rw [hElem]
    change (!isFig7ZeroCoord (fig7Coord ⟨k, hk25⟩)) = false; rw [hZ]; rfl
  · rw [← (gameab 2).bob_winning_iff_booleanFn_eq_true]
    refine ⟨mkBobStratGameab 2 gFig7Bob, fun σ₁ ↦ ?_⟩
    obtain ⟨c₀, v₁, hv₁, ha₁, hb₁, h01⟩ :=
      outcomeFrom_gameab_round_any_alice (n := 2) (k := 0) (by omega) σ₁ gFig7Bob
        (gameab 2).root rfl rfl
    obtain ⟨c₁, v₂, hv₂, ha₂, hb₂, h12⟩ :=
      outcomeFrom_gameab_round_any_alice (n := 2) (k := 1) (by omega) σ₁ gFig7Bob v₁ ha₁ hb₁
    have hEnd := outcomeFrom_gameab_boundary_val σ₁ (mkBobStratGameab 2 gFig7Bob) v₂ ha₂ hb₂
    have hRoot : (gameab 2).root.1.1 = ((0, 0), (0, 0)) := rfl
    rw [hRoot] at hv₁; rw [fig7Winner, GameGraph.outcome_def, h01, h12, hEnd, hv₂, hv₁]
    fin_cases c₀ <;> fin_cases c₁ <;> decide

/-- Existence of a Toom cycle on $G_4(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ containing a right-up
(`ru`) step immediately followed by a right-down (`rd`) step at a boundary outcome. -/
theorem exists_toomCycle_ru_rd_gameab :
    ∃ (ψ : ToomCycle (gameab 2) (bobCoordLtimes gridGraph 4)) (k : ℕ) (hk : k + 1 < ψ.length),
      0 < k ∧
        ψ.vertices[k]'(by have := ψ.length_def; omega) ∈ (gameab 2).boundary ∧
        walkStep (gameab 2) (bobCoordLtimes gridGraph 4) ψ.vertices (k - 1) = .ru ∧
        walkStep (gameab 2) (bobCoordLtimes gridGraph 4) ψ.vertices k = .rd := by
  have hk : 12 + 1 < fig7ToomCycle.length := by
    change 13 < fig7List.length - 1; rw [fig7List_length]; omega
  refine ⟨fig7ToomCycle, 12, hk, by omega, ?_,
    (walkStep_fig7List 11 (by omega)).trans (by decide),
    (walkStep_fig7List 12 (by omega)).trans (by decide)⟩
  have hElem : fig7ToomCycle.vertices[12]'(by have := fig7ToomCycle.length_def; omega) =
      fig7Vert ⟨12, by omega⟩ := by simp only [fig7ToomCycle, fig7List, List.getElem_ofFn]
  rw [hElem, fig7Vert_mem_boundary_iff]; decide

/-- Loop erasion splices an incoming `ru` step at the first visit $k$ with an outgoing `rd` step
at the second visit $k'$ to the same boundary outcome, producing an `ru → rd` boundary transition
in `eraseLoopList ψ k k'`. -/
theorem eraseLoopList_walkStep_ru_rd {V : Type*} (G : GameGraph V) (bc : V → ℕ × ℕ)
    (ψ : List V) {k k' : ℕ} (hk0 : 0 < k) (hkk' : k < k') (hk' : k' + 1 < ψ.length)
    (hEq : ψ[k]'(by omega) = ψ[k']'(by omega))
    (hRu : walkStep G bc ψ (k - 1) = .ru) (hRd : walkStep G bc ψ k' = .rd) :
    walkStep G bc (eraseLoopList ψ k k') (k - 1) = .ru ∧
      walkStep G bc (eraseLoopList ψ k k') k = .rd := by
  have hLen := eraseLoopList_length ψ hkk' hk'
  have hGetL : ∀ i (hi : i ≤ k),
      (eraseLoopList ψ k k')[i]'(by omega) = ψ[i]'(by omega) := fun i hi ↦ by
    simp only [eraseLoopList_def]; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  have hGetR : (eraseLoopList ψ k k')[k + 1]'(by omega) = ψ[k' + 1]'(by omega) := by
    simp only [eraseLoopList_def]; rw [List.getElem_append_right (by simp), List.getElem_drop]
    congr 1; simp only [List.length_take]; omega
  refine ⟨?_, ?_⟩
  · rw [← hRu]; refine walkStep_eq_of_adj_eq (by omega) (by omega) ?_
    have h2 : (eraseLoopList ψ k k')[k - 1 + 1]'(by omega) = ψ[k - 1 + 1]'(by omega) := by
      have hIdx : k - 1 + 1 = k := by omega
      simp only [hIdx, hGetL k le_rfl]
    rw [hGetL (k - 1) (by omega), h2]
  · rw [← hRd]; refine walkStep_eq_of_adj_eq (by omega) hk' ?_
    rw [hGetL k le_rfl, hGetR, hEq]

end Figure7Counterexample

/-! ### Odd-Depth Witness for the Tree Functional-Strategy Lemma -/

section OddDepthFuncstrat

private lemma snd_length_zero_of_mem_boundary_truncate_one
    (v : (treeTree.truncateGraph 1).boundary) : v.1.1.1.2.length = 0 := by
  have hvDepth := (treeTree.mem_boundary_truncateGraph_iff 1 v.1).mp v.2
  have hvOrd := v.1.1.2; simp only [treeTree_depth, binTreeGraph_depth] at hvDepth hvOrd; omega

/-- At odd truncation depth $m = 1$ on $G_1(\mathbb{T} \ltimes \mathbb{T})$, every boundary
outcome has empty second coordinate `[]`, so for every Alice strategy $\sigma_1$ and every
depth-$1$ word $\mathbf{j} \in \partial_1 \mathbb{T}$, no outcome in $Z(\sigma_1)$ has second
coordinate equal to $\mathbf{j}$. -/
theorem not_exists_layer_one_match_truncate_one
    (σ₁ : (treeTree.truncateGraph 1).AliceStrategy) (j : binTreeGraph.Layer 1) :
    ¬ ∃ v ∈ (treeTree.truncateGraph 1).stratZeroSet σ₁, v.1.1.1.2 = j.1 := by
  rintro ⟨v, _, hvEq⟩
  have h0 := snd_length_zero_of_mem_boundary_truncate_one v; have hj : j.1.length = 1 := j.2
  rw [hvEq, hj] at h0; omega

/-- Symmetrically, at odd truncation depth $m = 1$ on $G_1(\mathbb{T} \ltimes \mathbb{T})$, for
every Bob strategy $\sigma_2$ and every $\mathbf{i} \in \partial_1 \mathbb{T}$, there is no
$\mathbf{j} \in \partial_1 \mathbb{T}$ with $(\mathbf{i}, \mathbf{j}) \in A(\sigma_2)$. -/
theorem not_exists_layer_one_bob_match_truncate_one
    (σ₂ : (treeTree.truncateGraph 1).BobStrategy) (i : binTreeGraph.Layer 1) :
    ¬ ∃ j : binTreeGraph.Layer 1,
      ∃ v ∈ (treeTree.truncateGraph 1).stratOneSet σ₂, v.1.1.1 = (i.1, j.1) := by
  rintro ⟨j, v, _, hvEq⟩
  have h0 := snd_length_zero_of_mem_boundary_truncate_one v; have hj : j.1.length = 1 := j.2
  rw [congrArg Prod.snd hvEq, hj] at h0; omega

/-- Explicit inhabited counterexample at $m = 1$ on $G_1(\mathbb{T} \ltimes \mathbb{T})$: there
exist a pure strategy $\sigma_1$ for Alice and a depth-$1$ word $\mathbf{j} \in
\partial_1 \mathbb{T}$ such that every outcome $v \in Z(\sigma_1)$ satisfies $v_2 \ne \mathbf{j}$.
-/
theorem exists_odd_depth_counterexample_funcstrat :
    ∃ (σ₁ : (treeTree.truncateGraph 1).AliceStrategy) (j : binTreeGraph.Layer 1),
      ∀ v ∈ (treeTree.truncateGraph 1).stratZeroSet σ₁, v.1.1.1.2 ≠ j.1 :=
  ⟨fun u ↦ ⟨Classical.choose u.2.1, Classical.choose_spec u.2.1⟩, ⟨[0], rfl⟩,
    fun v hv hEq ↦ not_exists_layer_one_match_truncate_one _ ⟨[0], rfl⟩ ⟨v, hv, hEq⟩⟩

end OddDepthFuncstrat

end Papers.arxiv_2409_02660
