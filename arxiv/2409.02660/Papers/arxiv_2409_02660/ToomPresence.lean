module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.ToomLoopErasion
public import Papers.arxiv_2409_02660.ToomExpansion
public import Papers.arxiv_2409_02660.TreeComparison

/-!
# Presence of Toom Cycles (Theorem `T:Toom`)

Formalizes the inductive proof of Theorem `T:Toom` from Section 2.4 of Cardona-Tobón–Sturm–Swart
(`arXiv:2409.02660`, `minmax.tex` L1051–1112):

1. **Strategy restriction and extension** (`outcomeFrom_lift_eq`, `exists_bobExt_of_lift`): lifting
   an arbitrary Bob strategy from $G_n$ to $G_{n+1}$ preserves restricted outcomes.
2. **Alice- and Bob-step Toom cycle extensions** (`toom_step_alice`, `toom_step_bob`): expanding a
   Toom cycle at depth $n$ and applying loop erasion yields a Toom cycle at depth $n + 1$.
3. **Theorem `T:Toom`** (`exists_toomCycle_ltimes_of_aliceStrategy`,
   `exists_toomCycle_rtimes_of_aliceStrategy`, and specializations
   `exists_present_toomCycle_gameAb`, `exists_present_toomCycle_gameab`,
   `exists_present_toomCycle_gameAb'`, `exists_present_toomCycle_gameab'`): for every $n \ge 1$
   and every winning strategy of Alice on $G_n(D_1 \ltimes \mathbb{N}^2)$ or
   $G'_n(D_1 \rtimes \mathbb{N}^2)$, there exists a present Toom cycle whose boundary outcomes all
   lie in $Z(\sigma_1)$.

## Main declarations

- `Papers.arxiv_2409_02660.exists_toomCycle_ltimes_of_aliceStrategy`,
  `Papers.arxiv_2409_02660.exists_toomCycle_rtimes_of_aliceStrategy`
- `Papers.arxiv_2409_02660.exists_present_toomCycle_gameAb`,
  `Papers.arxiv_2409_02660.exists_present_toomCycle_gameab`,
  `Papers.arxiv_2409_02660.exists_present_toomCycle_gameAb'`,
  `Papers.arxiv_2409_02660.exists_present_toomCycle_gameab'`

## Source correspondence

- `minmax.tex` §2.4, Theorem `T:Toom` (`\eqref{nec}`, L1051–1112).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

/-! ### Shared Strategy-Lifting and Expansion Steps -/

section SharedInduction

private lemma outcomeFrom_lift_eq {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {G₁ : GameGraph V₁}
    [IsGameGraph G₀] [IsGameGraph G₁]
    (lift : V₀ → V₁) (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hInt : ∀ u : V₀, u ∈ G₀.interior → lift u ∈ G₁.interior)
    (σ₁ : G₁.AliceStrategy) (σ₁Res : G₀.AliceStrategy)
    (hσ₁ : ∀ u : G₀.interiorPlayer .alice,
      (σ₁ ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 = lift (σ₁Res u).1)
    (σ₂ : G₀.BobStrategy) (σ₂Ext : G₁.BobStrategy)
    (hσ₂ : ∀ u : G₀.interiorPlayer .bob,
      (σ₂Ext ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 = lift (σ₂ u).1)
    (u : V₀) :
    G₁.outcomeFrom σ₁ σ₂Ext (lift u) =
      G₁.outcomeFrom σ₁ σ₂Ext (lift (G₀.outcomeFrom σ₁Res σ₂ u).1) := by
  induction u using (GameGraph.wellFounded_flip G₀).induction with
  | h u ih =>
    by_cases hu : u ∈ G₀.boundary
    · rw [G₀.outcomeFrom_boundary σ₁Res σ₂ hu]
    · have huInt : u ∈ G₀.interior := G₀.not_mem_boundary_iff_mem_interior.mp hu
      have hLiftInt : lift u ∈ G₁.interior := hInt u huInt
      cases ht : G₀.turn u
      · have ht1 : G₁.turn (lift u) = .alice := (hTurn u).trans ht
        rw [G₀.outcomeFrom_alice σ₁Res σ₂ huInt ht, G₁.outcomeFrom_alice σ₁ σ₂Ext hLiftInt ht1,
          hσ₁ ⟨u, huInt, ht⟩]
        exact ih _ (σ₁Res ⟨u, huInt, ht⟩).2
      · have ht1 : G₁.turn (lift u) = .bob := (hTurn u).trans ht
        rw [G₀.outcomeFrom_bob σ₁Res σ₂ huInt ht, G₁.outcomeFrom_bob σ₁ σ₂Ext hLiftInt ht1,
          hσ₂ ⟨u, huInt, ht⟩]
        exact ih _ (σ₂ ⟨u, huInt, ht⟩).2

private lemma exists_bobExt_of_lift {V₀ V₁ : Type*} {G₀ : GameGraph V₀} {G₁ : GameGraph V₁}
    [IsGameGraph G₀] [IsGameGraph G₁]
    (lift : V₀ → V₁) (hLiftInj : Function.Injective lift)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hRoot : lift G₀.root = G₁.root)
    (hInt : ∀ u : V₀, u ∈ G₀.interior → lift u ∈ G₁.interior)
    (σ₁ : G₁.AliceStrategy) (σ₁Res : G₀.AliceStrategy)
    (hσ₁ : ∀ u : G₀.interiorPlayer .alice,
      (σ₁ ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 = lift (σ₁Res u).1)
    (σ₂ : G₀.BobStrategy)
    (f : (w : G₁.interiorPlayer .bob) → {x : V₁ // G₁.graph.Adj w.1 x}) :
    ∃ σ₂Ext : G₁.BobStrategy,
      (G₁.outcome σ₁ σ₂Ext = G₁.outcomeFrom σ₁ σ₂Ext (lift (G₀.outcome σ₁Res σ₂).1)) ∧
      (∀ w : G₁.interiorPlayer .bob, (∀ u ∈ G₀.interior, w.1 ≠ lift u) → σ₂Ext w = f w) := by
  classical
  let σ₂Ext : G₁.BobStrategy := fun w ↦
    if h : ∃ u : G₀.interiorPlayer .bob, w.1 = lift u.1 then
      let u := Classical.choose h
      ⟨lift (σ₂ u).1, (Classical.choose_spec h).symm ▸ (hAdj u.1 (σ₂ u).1).mpr (σ₂ u).2⟩
    else f w
  have hMatch : ∀ u : G₀.interiorPlayer .bob,
      (σ₂Ext ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 = lift (σ₂ u).1 := by
    intro u
    have hEx : ∃ u' : G₀.interiorPlayer .bob, lift u.1 = lift u'.1 := ⟨u, rfl⟩
    have hCh : Classical.choose hEx = u :=
      Subtype.ext (hLiftInj (Classical.choose_spec hEx).symm)
    have hVal : (σ₂Ext ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 =
        lift (σ₂ (Classical.choose hEx)).1 := by
      simp only [σ₂Ext, hEx, ↓reduceDIte]
    exact hVal.trans (congrArg (fun x : G₀.interiorPlayer .bob ↦ lift (σ₂ x).1) hCh)
  refine ⟨σ₂Ext, ?_, ?_⟩
  · rw [GameGraph.outcome_def, ← hRoot]
    exact outcomeFrom_lift_eq lift hTurn hInt σ₁ σ₁Res hσ₁ σ₂ σ₂Ext hMatch G₀.root
  · intro w hw
    have hNotEx : ¬ ∃ u : G₀.interiorPlayer .bob, w.1 = lift u.1 := fun ⟨u, hu⟩ ↦
      hw u.1 u.2.1 hu
    simp only [σ₂Ext, hNotEx, ↓reduceDIte]

private lemma mem_boundarySet_of_mem_vertices {V₀ : Type*} {G₀ : GameGraph V₀} [IsGameGraph G₀]
    {bc₀ : V₀ → ℕ × ℕ} (ψ₀ : ToomCycle G₀ bc₀) {v : V₀} (hvMem : v ∈ ψ₀.vertices)
    (hvB : v ∈ G₀.boundary) : ⟨v, hvB⟩ ∈ ψ₀.boundarySet G₀ bc₀ := by
  rw [ToomCycle.mem_boundarySet_iff]
  obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hvMem
  have hk0 : 0 < k := by
    by_contra hkLe; have h0 : k = 0 := by omega
    subst h0; rw [ψ₀.isToomCycle.head_eq (by omega)] at hkEq
    exact (G₀.not_mem_boundary_iff_mem_interior.mpr ψ₀.isToomCycle.root_interior) (hkEq ▸ hvB)
  have hkLast : k + 1 < ψ₀.vertices.length := by
    by_contra hkGe; have hL : k = ψ₀.vertices.length - 1 := by omega
    subst hL; rw [ψ₀.isToomCycle.last_eq (by omega)] at hkEq
    exact (G₀.not_mem_boundary_iff_mem_interior.mpr ψ₀.isToomCycle.root_interior) (hkEq ▸ hvB)
  exact ⟨k, hkLt, hk0, hkLast, hkEq⟩

private lemma toom_step_alice {V₀ V₁ : Type*} {G₀ : GameGraph V₀} [IsGameGraph G₀]
    {G₁ : GameGraph V₁} [IsGameGraph G₁] {bc₀ : V₀ → ℕ × ℕ} {bc₁ : V₁ → ℕ × ℕ}
    (lift : V₀ → V₁) (hLiftInj : Function.Injective lift)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u) (hRoot : lift G₀.root = G₁.root)
    (hInt : ∀ u : V₀, u ∈ G₀.interior → lift u ∈ G₁.interior)
    (hSameTurn1 : ∀ {u₁ u₂ v : V₁}, v ∈ G₁.boundary →
      G₁.graph.Adj u₁ v → G₁.graph.Adj u₂ v → G₁.turn u₁ = G₁.turn u₂)
    (hPrevTurn : ∀ {u v : V₀}, v ∈ G₀.boundary → G₀.graph.Adj u v → G₀.turn u = .bob)
    (hBndStep : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .alice ∧
      ∀ {x : V₁}, G₁.graph.Adj (lift v) x → x ∈ G₁.boundary)
    (σ₁ : G₁.AliceStrategy) (σ₁Res : G₀.AliceStrategy)
    (hσ₁ : ∀ u : G₀.interiorPlayer .alice,
      (σ₁ ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 = lift (σ₁Res u).1)
    (ψ₀ : ToomCycle G₀ bc₀) (hψ₀ : ∀ v ∈ ψ₀.boundarySet G₀ bc₀, v ∈ G₀.stratZeroSet σ₁Res) :
    ∃ ψ₁ : ToomCycle G₁ bc₁, ∀ w ∈ ψ₁.boundarySet G₁ bc₁, w ∈ G₁.stratZeroSet σ₁ := by
  classical
  let nextA : V₀ → V₁ := fun v ↦
    if h : v ∈ G₀.boundary then (σ₁ ⟨lift v, (hBndStep v h).1, (hBndStep v h).2.1⟩).1
    else G₁.root
  have hStepA : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .alice ∧
      nextA v ∈ G₁.boundary ∧ G₁.graph.Adj (lift v) (nextA v) := by
    intro v hv
    obtain ⟨hInt1, hTurn1, hAdjBnd⟩ := hBndStep v hv
    let nxt := σ₁ ⟨lift v, hInt1, hTurn1⟩
    have hNextEq : nextA v = nxt.1 := by simp only [nextA, hv, ↓reduceDIte, nxt]
    exact ⟨hInt1, hTurn1, hNextEq ▸ hAdjBnd nxt.2, hNextEq ▸ nxt.2⟩
  obtain ⟨hWeak, hBndSub⟩ := expandAlice_weakToomCycle lift nextA hLiftInj hAdj hTurn hBC
    hRoot hPrevTurn hStepA ψ₀
  obtain ⟨ψ₁, hψ₁Sub⟩ := exists_toomCycle_of_weakToomCycle hSameTurn1 hWeak
  refine ⟨ψ₁, fun w hw ↦ ?_⟩
  obtain ⟨i, _, _, _, hiEq⟩ := (ToomCycle.mem_boundarySet_iff G₁ _ ψ₁).mp hw
  have hwWeak := hψ₁Sub w.1 (hiEq ▸ List.getElem_mem _) w.2
  obtain ⟨v, hvMem, hvB, hwEq⟩ := hBndSub w.1 hwWeak w.2
  obtain ⟨σ₂, hσ₂⟩ := (G₀.mem_stratZeroSet_iff).mp
    (hψ₀ ⟨v, hvB⟩ (mem_boundarySet_of_mem_vertices ψ₀ hvMem hvB))
  obtain ⟨σ₂Ext, hOutMap, _⟩ := exists_bobExt_of_lift lift hLiftInj hAdj hTurn hRoot hInt
    σ₁ σ₁Res hσ₁ σ₂ fun u ↦ ⟨Classical.choose u.2.1, Classical.choose_spec u.2.1⟩
  rw [G₁.mem_stratZeroSet_iff]
  refine ⟨σ₂Ext, Subtype.ext ?_⟩
  obtain ⟨hInt1, hTurn1, hNextB, _⟩ := hStepA v hvB
  have hNxtEq : (σ₁ ⟨lift v, hInt1, hTurn1⟩).1 = nextA v := by simp only [nextA, hvB, ↓reduceDIte]
  rw [hOutMap, hσ₂, G₁.outcomeFrom_alice σ₁ σ₂Ext hInt1 hTurn1, hNxtEq,
    G₁.outcomeFrom_boundary σ₁ σ₂Ext hNextB, hwEq]

private lemma toom_step_bob {V₀ V₁ : Type*} {G₀ : GameGraph V₀} [IsGameGraph G₀]
    {G₁ : GameGraph V₁} [IsGameGraph G₁] {bc₀ : V₀ → ℕ × ℕ} {bc₁ : V₁ → ℕ × ℕ}
    (lift b₀ b₁ : V₀ → V₁) (hLiftInj : Function.Injective lift)
    (hAdj : ∀ u w : V₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w)
    (hTurn : ∀ u : V₀, G₁.turn (lift u) = G₀.turn u)
    (hBC : ∀ u : V₀, bc₁ (lift u) = bc₀ u) (hRoot : lift G₀.root = G₁.root)
    (hInt : ∀ u : V₀, u ∈ G₀.interior → lift u ∈ G₁.interior)
    (hSameTurn1 : ∀ {u₁ u₂ v : V₁}, v ∈ G₁.boundary →
      G₁.graph.Adj u₁ v → G₁.graph.Adj u₂ v → G₁.turn u₁ = G₁.turn u₂)
    (hPrevTurn : ∀ {u v : V₀}, v ∈ G₀.boundary → G₀.graph.Adj u v → G₀.turn u = .alice)
    (hStepB : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .bob ∧
      b₀ v ∈ G₁.boundary ∧ b₁ v ∈ G₁.boundary ∧
      G₁.graph.Adj (lift v) (b₀ v) ∧ G₁.graph.Adj (lift v) (b₁ v) ∧
      bc₁ (b₀ v) = gridStep (bc₀ v) 0 ∧ bc₁ (b₁ v) ≠ gridStep (bc₀ v) 0)
    (σ₁ : G₁.AliceStrategy) (σ₁Res : G₀.AliceStrategy)
    (hσ₁ : ∀ u : G₀.interiorPlayer .alice,
      (σ₁ ⟨lift u.1, hInt u.1 u.2.1, (hTurn u.1).trans u.2.2⟩).1 = lift (σ₁Res u).1)
    (ψ₀ : ToomCycle G₀ bc₀) (hψ₀ : ∀ v ∈ ψ₀.boundarySet G₀ bc₀, v ∈ G₀.stratZeroSet σ₁Res) :
    ∃ ψ₁ : ToomCycle G₁ bc₁, ∀ w ∈ ψ₁.boundarySet G₁ bc₁, w ∈ G₁.stratZeroSet σ₁ := by
  classical
  obtain ⟨hWeak, hBndSub⟩ := expandBob_weakToomCycle lift b₀ b₁ hLiftInj hAdj hTurn hBC
    hRoot hPrevTurn hStepB ψ₀
  obtain ⟨ψ₁, hψ₁Sub⟩ := exists_toomCycle_of_weakToomCycle hSameTurn1 hWeak
  refine ⟨ψ₁, fun w hw ↦ ?_⟩
  obtain ⟨i, _, _, _, hiEq⟩ := (ToomCycle.mem_boundarySet_iff G₁ _ ψ₁).mp hw
  have hwWeak := hψ₁Sub w.1 (hiEq ▸ List.getElem_mem _) w.2
  obtain ⟨v, hvMem, hvB, hChoice⟩ := hBndSub w.1 hwWeak w.2
  obtain ⟨σ₂, hσ₂⟩ := (G₀.mem_stratZeroSet_iff).mp
    (hψ₀ ⟨v, hvB⟩ (mem_boundarySet_of_mem_vertices ψ₀ hvMem hvB))
  obtain ⟨hInt1, hTurn1, hb0B, hb1B, hAdj0, hAdj1, _, _⟩ := hStepB v hvB
  let pick : V₁ := if w.1 = b₀ v then b₀ v else b₁ v
  have hPickAdj : G₁.graph.Adj (lift v) pick := by
    by_cases hw0 : w.1 = b₀ v <;> simp [pick, hw0, hAdj0, hAdj1]
  have hPickB : pick ∈ G₁.boundary := by
    by_cases hw0 : w.1 = b₀ v <;> simp [pick, hw0, hb0B, hb1B]
  have hPickEq : w.1 = pick := by
    by_cases hw0 : w.1 = b₀ v
    · simp [pick, hw0]
    · simp only [pick, hw0, ↓reduceIte]; exact hChoice.resolve_left hw0
  obtain ⟨σ₂Ext, hOutMap, hExtElse⟩ := exists_bobExt_of_lift lift hLiftInj hAdj hTurn hRoot hInt
    σ₁ σ₁Res hσ₁ σ₂ fun u ↦
    if hEq : u.1 = lift v then ⟨pick, hEq ▸ hPickAdj⟩
    else ⟨Classical.choose u.2.1, Classical.choose_spec u.2.1⟩
  have hNotIntLift : ∀ u ∈ G₀.interior, lift v ≠ lift u := fun u hu hEq ↦
    G₀.not_mem_boundary_iff_mem_interior.mpr hu (hLiftInj hEq ▸ hvB)
  have hStepEq : (σ₂Ext ⟨lift v, hInt1, hTurn1⟩).1 = pick := by
    have hVal := congrArg Subtype.val (hExtElse ⟨lift v, hInt1, hTurn1⟩ hNotIntLift)
    simpa only [↓reduceDIte] using hVal
  rw [G₁.mem_stratZeroSet_iff]
  refine ⟨σ₂Ext, Subtype.ext ?_⟩
  rw [hOutMap, hσ₂, G₁.outcomeFrom_bob σ₁ σ₂Ext hInt1 hTurn1, hStepEq,
    G₁.outcomeFrom_boundary σ₁ σ₂Ext hPickB, hPickEq]

end SharedInduction

/-! ### Induction on Depth and Theorem `T:Toom` -/

section ToomTheorem

private lemma exists_toomCycle_ltimes_aux {α : Type*} (D₁ : DecisionGraph α)
    [hD₁ : IsDecisionGraph D₁] :
    ∀ n : ℕ, 1 ≤ n →
      ∀ σ₁ : ((D₁.ltimes gridGraph).truncateGraph n).AliceStrategy,
      ∃ ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n),
        ∀ v ∈ ψ.boundarySet ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n),
          v ∈ ((D₁.ltimes gridGraph).truncateGraph n).stratZeroSet σ₁ := by
  classical
  let D := D₁.ltimes gridGraph
  have hDRoot : D.depth D.root = 0 :=
    (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_root
  intro n hn σ₁
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · let G₁ := D.truncateGraph 1
      have hRootInt : G₁.root ∈ G₁.interior := by
        rw [← GameGraph.not_mem_boundary_iff_mem_interior, D.mem_boundary_truncateGraph_iff]
        change D.depth D.root ≠ 1; omega
      have hRootTurn : G₁.turn G₁.root = .alice := by
        change (if D.depth D.root % 2 = 0 then Player.alice else Player.bob) = .alice
        simp [hDRoot]
      let v₁ := σ₁ ⟨G₁.root, hRootInt, hRootTurn⟩
      have hV1Depth : D.depth v₁.1.1 = 1 := by
        have hAdj0 : D.graph.Adj D.root v₁.1.1 := (D.truncateGraph_adj 1 G₁.root v₁.1).mp v₁.2
        have hStep : D.depth v₁.1.1 = D.depth D.root + 1 :=
          (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hAdj0
        omega
      have hV1Bnd : v₁.1 ∈ G₁.boundary := (D.mem_boundary_truncateGraph_iff 1 v₁.1).mpr hV1Depth
      let ψ : List (D.LeDepth 1) := [G₁.root, v₁.1, G₁.root]
      have hLen : ψ.length = 3 := rfl
      have hTs0 : toomStepOfEdge G₁ (bobCoordLtimes D₁ 1) G₁.root v₁.1 = some .su :=
        toomStepOfEdge_of_adj_alice v₁.2 hRootTurn
      have hTs1 : toomStepOfEdge G₁ (bobCoordLtimes D₁ 1) v₁.1 G₁.root = some .sd :=
        toomStepOfEdge_of_rev_alice v₁.2 hRootTurn
      have hWs0 : walkStep G₁ (bobCoordLtimes D₁ 1) ψ 0 = .su :=
        walkStep_eq_of_toomStepOfEdge G₁ _ (by omega) hTs0
      have hWs1 : walkStep G₁ (bobCoordLtimes D₁ 1) ψ 1 = .sd :=
        walkStep_eq_of_toomStepOfEdge G₁ _ (by omega) hTs1
      have hN1 : visitKindAt G₁ (bobCoordLtimes D₁ 1) ψ 1 = none :=
        (visitKindAt_interior_eq_none_iff G₁ _ zero_lt_one (by omega)).mpr
          ⟨by simp [hWs0], by simp [hWs1]⟩
      have h0 : visitKindAt G₁ (bobCoordLtimes D₁ 1) ψ 0 = some .up :=
        visitKindAt_zero G₁ (bobCoordLtimes D₁ 1) ψ
      have h2 : visitKindAt G₁ (bobCoordLtimes D₁ 1) ψ 2 = some .down := by
        have := visitKindAt_last G₁ (bobCoordLtimes D₁ 1) (ψ := ψ) (by omega)
        simpa [hLen] using this
      have hTc : IsToomCycle G₁ (bobCoordLtimes D₁ 1) ψ := by
        refine ⟨⟨by omega, fun _ ↦ rfl, fun _ ↦ rfl, fun i hi ↦ ?_, Or.inl hWs0,
            Or.inl hWs1, fun i hi0 hi ↦ ?_, fun {i j} hi hj {si sj} hvi hvj hle hEq ↦ ?_⟩,
            fun {i0 m0} hi0 hi hm0 hm hvi hvm hEq ↦ ?_⟩
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> simp [ψ, hTs0, hTs1]
        · have : i = 1 := by omega
          subst this
          refine ⟨fun hBad ↦ absurd hV1Bnd (G₁.not_mem_boundary_iff_mem_interior.mpr hBad),
            fun _ ↦ ?_⟩
          change (walkStep G₁ (bobCoordLtimes D₁ 1) ψ 0).ruleBoundary
            (walkStep G₁ (bobCoordLtimes D₁ 1) ψ 1) = true
          rw [hWs0, hWs1]; rfl
        · have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          have hiNe1 : i ≠ 1 := fun h1 ↦ by subst h1; rw [hN1] at hvi; cases hvi
          have hjNe1 : j ≠ 1 := fun h1 ↦ by subst h1; rw [hN1] at hvj; cases hvj
          rcases hi012 with rfl | h1 | rfl <;> rcases hj012 with rfl | h2 | rfl <;>
            try contradiction
          · exact le_rfl
          · omega
          · rw [h2] at hvi; rw [h0] at hvj
            have hsi := Option.some.inj hvi.symm; have hsj := Option.some.inj hvj.symm
            subst hsi hsj; simp [VisitKind.le_iff_rank_le] at hle
          · exact le_rfl
        · omega
      refine ⟨⟨ψ, hTc⟩, fun v hv ↦ ?_⟩
      obtain ⟨i, _, hi0, hiL, hEq⟩ := (ToomCycle.mem_boundarySet_iff G₁ _ ⟨ψ, hTc⟩).mp hv
      change i + 1 < ψ.length at hiL
      have : i = 1 := by omega
      subst this
      rw [show v = ⟨v₁.1, hV1Bnd⟩ from Subtype.ext hEq.symm, G₁.mem_stratZeroSet_iff]
      obtain ⟨σ₂⟩ : Nonempty G₁.BobStrategy :=
        ⟨fun u ↦ ⟨Classical.choose u.2.1, Classical.choose_spec u.2.1⟩⟩
      refine ⟨σ₂, ?_⟩
      rw [GameGraph.outcome_def, G₁.outcomeFrom_alice σ₁ σ₂ hRootInt hRootTurn,
        G₁.outcomeFrom_boundary σ₁ σ₂ hV1Bnd]
    · let n₀ := m + 1; let n₁ := m + 2
      let G₀ := D.truncateGraph n₀; let G₁ := D.truncateGraph n₁
      let lift : D.LeDepth n₀ → D.LeDepth n₁ := fun v ↦ ⟨v.1, Nat.le_succ_of_le v.2⟩
      have hLiftInj : Function.Injective lift := fun _ _ h ↦
        Subtype.ext (congrArg (fun x : D.LeDepth n₁ ↦ x.1) h)
      have hAdj : ∀ u w : D.LeDepth n₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w :=
        fun _ _ ↦ Iff.rfl
      have hInt : ∀ u : D.LeDepth n₀, u ∈ G₀.interior → lift u ∈ G₁.interior := by
        rintro u ⟨w, huw⟩; exact ⟨lift w, huw⟩
      let σ₁Res : G₀.AliceStrategy := fun u ↦
        let nxt := σ₁ ⟨lift u.1, hInt u.1 u.2.1, u.2.2⟩
        have hDepthLt : D.depth u.1.1 < n₀ := by
          have := G₀.not_mem_boundary_iff_mem_interior.mpr u.2.1
          rw [D.mem_boundary_truncateGraph_iff] at this
          have := u.1.2; omega
        have hDepthNxt : D.depth nxt.1.1 = D.depth u.1.1 + 1 :=
          (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj nxt.2
        ⟨⟨nxt.1.1, by omega⟩, nxt.2⟩
      obtain ⟨ψ₀, hψ₀⟩ := ih (by omega) σ₁Res
      have hSameTurn1 : ∀ {u₁ u₂ v : D.LeDepth n₁}, v ∈ G₁.boundary →
          G₁.graph.Adj u₁ v → G₁.graph.Adj u₂ v → G₁.turn u₁ = G₁.turn u₂ :=
        fun _ h1 h2 ↦ turn_eq_of_adj_same_target_truncateGraph D n₁ h1 h2
      by_cases hPar : n₀ % 2 = 0
      · have hPrevTurn : ∀ {u v : D.LeDepth n₀}, v ∈ G₀.boundary →
            G₀.graph.Adj u v → G₀.turn u = .bob := by
          intro u v hv huv
          have hdv : D.depth v.1 = n₀ := (D.mem_boundary_truncateGraph_iff n₀ v).mp hv
          have hdu : D.depth v.1 = D.depth u.1 + 1 :=
            (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj huv
          change (if D.depth u.1 % 2 = 0 then Player.alice else Player.bob) = .bob
          simp [show D.depth u.1 % 2 ≠ 0 by omega]
        have hBndStep : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .alice ∧
            ∀ {x : D.LeDepth n₁}, G₁.graph.Adj (lift v) x → x ∈ G₁.boundary := by
          intro v hv
          have hdv : D.depth v.1 = n₀ := (D.mem_boundary_truncateGraph_iff n₀ v).mp hv
          have hInt1 : lift v ∈ G₁.interior := by
            rw [← GameGraph.not_mem_boundary_iff_mem_interior, D.mem_boundary_truncateGraph_iff]
            change D.depth v.1 ≠ n₁; omega
          refine ⟨hInt1, ?_, fun hx ↦ ?_⟩
          · change (if D.depth v.1 % 2 = 0 then Player.alice else Player.bob) = .alice
            simp [hdv, hPar]
          · have hdx : D.depth _ = D.depth v.1 + 1 :=
              (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj hx
            exact (D.mem_boundary_truncateGraph_iff n₁ _).mpr (by omega)
        exact toom_step_alice lift hLiftInj hAdj (fun _ ↦ rfl) (fun _ ↦ rfl) rfl hInt
          hSameTurn1 hPrevTurn hBndStep σ₁ σ₁Res (fun _ ↦ rfl) ψ₀ hψ₀
      · have hPrevTurn : ∀ {u v : D.LeDepth n₀}, v ∈ G₀.boundary →
            G₀.graph.Adj u v → G₀.turn u = .alice := by
          intro u v hv huv
          have hdv : D.depth v.1 = n₀ := (D.mem_boundary_truncateGraph_iff n₀ v).mp hv
          have hdu : D.depth v.1 = D.depth u.1 + 1 :=
            (DecisionGraph.instIsDecisionGraphLtimes D₁ gridGraph).depth_adj huv
          change (if D.depth u.1 % 2 = 0 then Player.alice else Player.bob) = .alice
          simp [show D.depth u.1 % 2 = 0 by omega]
        let mkBobChild : D.LeDepth n₀ → Fin 2 → D.LeDepth n₁ := fun v c ↦
          if h : v ∈ G₀.boundary then
            have hdv : D₁.depth v.1.1.1 + gridGraph.depth v.1.1.2 = n₀ :=
              (D.mem_boundary_truncateGraph_iff n₀ v).mp h
            have hSucc : D₁.depth v.1.1.1 = gridGraph.depth v.1.1.2 + 1 := by
              rcases v.1.2 with hEq | hS
              · omega
              · exact hS
            have hcAdj : gridGraph.graph.Adj v.1.1.2 (gridStep v.1.1.2 c) :=
              gridGraph_adj_iff_exists_gridStep.mpr ⟨c, rfl⟩
            have hcDepth := instIsDecisionGraphGridGraph.depth_adj hcAdj
            let vert : DecisionGraph.LtimesVert D₁ gridGraph :=
              ⟨(v.1.1.1, gridStep v.1.1.2 c), Or.inl (by rw [hcDepth, hSucc])⟩
            ⟨vert, by
              change D₁.depth v.1.1.1 + gridGraph.depth (gridStep v.1.1.2 c) ≤ n₁; omega⟩
          else G₁.root
        have hStepB : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .bob ∧
            mkBobChild v 0 ∈ G₁.boundary ∧ mkBobChild v 1 ∈ G₁.boundary ∧
            G₁.graph.Adj (lift v) (mkBobChild v 0) ∧ G₁.graph.Adj (lift v) (mkBobChild v 1) ∧
            bobCoordLtimes D₁ n₁ (mkBobChild v 0) = gridStep (bobCoordLtimes D₁ n₀ v) 0 ∧
            bobCoordLtimes D₁ n₁ (mkBobChild v 1) ≠ gridStep (bobCoordLtimes D₁ n₀ v) 0 := by
          intro v hv
          have hdv : D₁.depth v.1.1.1 + gridGraph.depth v.1.1.2 = n₀ :=
            (D.mem_boundary_truncateGraph_iff n₀ v).mp hv
          have hInt1 : lift v ∈ G₁.interior := by
            rw [← GameGraph.not_mem_boundary_iff_mem_interior, D.mem_boundary_truncateGraph_iff]
            change D₁.depth v.1.1.1 + gridGraph.depth v.1.1.2 ≠ n₁; omega
          have hChild : ∀ c : Fin 2, mkBobChild v c ∈ G₁.boundary ∧
              G₁.graph.Adj (lift v) (mkBobChild v c) ∧
              bobCoordLtimes D₁ n₁ (mkBobChild v c) = gridStep (bobCoordLtimes D₁ n₀ v) c := by
            intro c
            have hSucc : D₁.depth v.1.1.1 = gridGraph.depth v.1.1.2 + 1 := by
              rcases v.1.2 with hEq | hS
              · omega
              · exact hS
            have hcAdj : gridGraph.graph.Adj v.1.1.2 (gridStep v.1.1.2 c) :=
              gridGraph_adj_iff_exists_gridStep.mpr ⟨c, rfl⟩
            have hcDepth := instIsDecisionGraphGridGraph.depth_adj hcAdj
            have hDepthEq : D.depth (mkBobChild v c).1 = n₁ := by
              simp only [mkBobChild, hv, ↓reduceDIte]
              change D₁.depth v.1.1.1 + gridGraph.depth (gridStep v.1.1.2 c) = n₁; omega
            refine ⟨(D.mem_boundary_truncateGraph_iff n₁ _).mpr hDepthEq, ?_, ?_⟩
            · simp only [mkBobChild, hv, ↓reduceDIte]
              exact Or.inr ⟨hSucc, rfl, hcAdj⟩
            · simp only [bobCoordLtimes_apply, mkBobChild, hv, ↓reduceDIte]
          have hc0 := hChild 0; have hc1 := hChild 1
          refine ⟨hInt1, ?_, hc0.1, hc1.1, hc0.2.1, hc1.2.1, hc0.2.2, ?_⟩
          · change (if D.depth v.1 % 2 = 0 then Player.alice else Player.bob) = .bob
            have hdv' : D.depth v.1 = n₀ := hdv
            rw [hdv']
            simp [hPar]
          · rw [hc1.2.2]; rcases bobCoordLtimes D₁ n₀ v with ⟨i, j⟩
            simp [Prod.ext_iff]
        exact toom_step_bob lift (fun v ↦ mkBobChild v 0) (fun v ↦ mkBobChild v 1)
          hLiftInj hAdj (fun _ ↦ rfl) (fun _ ↦ rfl) rfl hInt hSameTurn1 hPrevTurn hStepB
          σ₁ σ₁Res (fun _ ↦ rfl) ψ₀ hψ₀

private lemma exists_toomCycle_rtimes_aux {α : Type*} (D₁ : DecisionGraph α)
    [hD₁ : IsDecisionGraph D₁] :
    ∀ n : ℕ, 1 ≤ n →
      ∀ σ₁ : ((D₁.rtimes gridGraph).truncateGraph' n).AliceStrategy,
      ∃ ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n),
        ∀ v ∈ ψ.boundarySet ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n),
          v ∈ ((D₁.rtimes gridGraph).truncateGraph' n).stratZeroSet σ₁ := by
  classical
  let D := D₁.rtimes gridGraph
  have hDRoot : D.depth D.root = 0 :=
    (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_root
  intro n hn σ₁
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · let G₁ := D.truncateGraph' 1
      have hRootInt : G₁.root ∈ G₁.interior := by
        rw [← GameGraph.not_mem_boundary_iff_mem_interior, D.mem_boundary_truncateGraph'_iff]
        change D.depth D.root ≠ 1; omega
      have hRootTurn : G₁.turn G₁.root = .bob := by
        change (if D.depth D.root % 2 = 0 then Player.bob else Player.alice) = .bob
        simp [hDRoot]
      let mkChild : Fin 2 → D.LeDepth 1 := fun c ↦
        let b : ℕ × ℕ := gridStep (0, 0) c
        have hbAdj : gridGraph.graph.Adj gridGraph.root b := by fin_cases c <;> simp [b]
        have hbDepth : gridGraph.depth b = 1 := by fin_cases c <;> rfl
        let vert : DecisionGraph.RtimesVert D₁ gridGraph :=
          ⟨(D₁.root, b), Or.inr (by rw [hbDepth, hD₁.depth_root])⟩
        ⟨vert, by change D₁.depth D₁.root + gridGraph.depth b ≤ 1; rw [hD₁.depth_root, hbDepth]⟩
      let b₀ := mkChild 0; let b₁ := mkChild 1
      have hB0NeB1 : b₀.1 ≠ b₁.1 := fun h ↦ by
        have hVal : (1, 0) = (0, 1) := congrArg (fun x : DecisionGraph.RtimesVert D₁ gridGraph ↦
          x.1.2) h
        exact absurd (Prod.ext_iff.mp hVal).1 (by decide)
      have hChildSpec : ∀ c : Fin 2, mkChild c ∈ G₁.boundary ∧
          G₁.graph.Adj G₁.root (mkChild c) ∧
          bobCoordRtimes D₁ 1 (mkChild c) = gridStep (0, 0) c := by
        intro c
        have hbAdj : gridGraph.graph.Adj gridGraph.root (gridStep (0, 0) c) := by
          fin_cases c <;> simp
        have hbDepth : gridGraph.depth (gridStep (0, 0) c) = 1 := by fin_cases c <;> rfl
        refine ⟨(D.mem_boundary_truncateGraph'_iff 1 _).mpr ?_, ?_, rfl⟩
        · change D₁.depth D₁.root + gridGraph.depth (gridStep (0, 0) c) = 1
          rw [hD₁.depth_root, hbDepth]
        · change D.graph.Adj D.root (mkChild c).1
          exact Or.inl ⟨by
            change gridGraph.depth (0, 0) = D₁.depth D₁.root; rw [hD₁.depth_root]; rfl,
            rfl, hbAdj⟩
      have hc0 := hChildSpec 0; have hc1 := hChildSpec 1
      let ψ : List (D.LeDepth 1) := [G₁.root, b₀, G₁.root, b₁, G₁.root]
      have hLen : ψ.length = 5 := rfl
      have hTs0 : toomStepOfEdge G₁ (bobCoordRtimes D₁ 1) G₁.root b₀ = some .ru :=
        toomStepOfEdge_of_adj_bob_zero hc0.2.1 hRootTurn (by rw [hc0.2.2]; rfl)
      have hTs1 : toomStepOfEdge G₁ (bobCoordRtimes D₁ 1) b₀ G₁.root = some .ld :=
        toomStepOfEdge_of_rev_bob_zero hc0.2.1 hRootTurn (by rw [hc0.2.2]; rfl)
      have hTs2 : toomStepOfEdge G₁ (bobCoordRtimes D₁ 1) G₁.root b₁ = some .lu :=
        toomStepOfEdge_of_adj_bob_one hc1.2.1 hRootTurn (by
          rw [hc1.2.2]; change (0, 1) ≠ (1, 0); decide)
      have hTs3 : toomStepOfEdge G₁ (bobCoordRtimes D₁ 1) b₁ G₁.root = some .rd :=
        toomStepOfEdge_of_rev_bob_one hc1.2.1 hRootTurn (by
          rw [hc1.2.2]; change (0, 1) ≠ (1, 0); decide)
      have hWs0 : walkStep G₁ (bobCoordRtimes D₁ 1) ψ 0 = .ru :=
        walkStep_eq_of_toomStepOfEdge G₁ _ (by omega) hTs0
      have hWs1 : walkStep G₁ (bobCoordRtimes D₁ 1) ψ 1 = .ld :=
        walkStep_eq_of_toomStepOfEdge G₁ _ (by omega) hTs1
      have hWs2 : walkStep G₁ (bobCoordRtimes D₁ 1) ψ 2 = .lu :=
        walkStep_eq_of_toomStepOfEdge G₁ _ (by omega) hTs2
      have hWs3 : walkStep G₁ (bobCoordRtimes D₁ 1) ψ 3 = .rd :=
        walkStep_eq_of_toomStepOfEdge G₁ _ (by omega) hTs3
      have hN1 : visitKindAt G₁ (bobCoordRtimes D₁ 1) ψ 1 = none :=
        (visitKindAt_interior_eq_none_iff G₁ _ (by omega) (by omega)).mpr
          ⟨by simp [hWs0], by simp [hWs1]⟩
      have hN3 : visitKindAt G₁ (bobCoordRtimes D₁ 1) ψ 3 = none :=
        (visitKindAt_interior_eq_none_iff G₁ _ (by omega) (by omega)).mpr
          ⟨by simp [hWs2], by simp [hWs3]⟩
      have hC2 : visitKindAt G₁ (bobCoordRtimes D₁ 1) ψ 2 = some .circ :=
        (visitKindAt_interior_eq_some_circ_iff G₁ _ (by omega) (by omega)).mpr
          ⟨by simp [hWs1], by simp [hWs2]⟩
      have hTc : IsToomCycle G₁ (bobCoordRtimes D₁ 1) ψ := by
        have h0 : visitKindAt G₁ (bobCoordRtimes D₁ 1) ψ 0 = some .up :=
          visitKindAt_zero G₁ (bobCoordRtimes D₁ 1) ψ
        have h4 : visitKindAt G₁ (bobCoordRtimes D₁ 1) ψ 4 = some .down := by
          have := visitKindAt_last G₁ (bobCoordRtimes D₁ 1) (ψ := ψ) (by omega)
          simpa [hLen] using this
        refine ⟨⟨by omega, fun _ ↦ rfl, fun _ ↦ rfl, fun i hi ↦ ?_, Or.inr hWs0,
            Or.inr hWs3, fun i hi0 hi ↦ ?_, fun {i j} hi hj {si sj} hvi hvj hle hEq ↦ ?_⟩,
            fun {i0 m0} hi0 hi hm0 hm hvi hvm hEq ↦ ?_⟩
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp [ψ, hTs0, hTs1, hTs2, hTs3]
        · have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl
          · refine ⟨fun hBad ↦ absurd hc0.1 (G₁.not_mem_boundary_iff_mem_interior.mpr hBad),
              fun _ ↦ ?_⟩
            change (walkStep G₁ (bobCoordRtimes D₁ 1) ψ 0).ruleBoundary
              (walkStep G₁ (bobCoordRtimes D₁ 1) ψ 1) = true
            rw [hWs0, hWs1]; rfl
          · refine ⟨fun _ ↦ ?_,
              fun hBad ↦ absurd hBad (G₁.not_mem_boundary_iff_mem_interior.mpr hRootInt)⟩
            change (walkStep G₁ (bobCoordRtimes D₁ 1) ψ 1).ruleInterior
              (walkStep G₁ (bobCoordRtimes D₁ 1) ψ 2) = true
            rw [hWs1, hWs2]; rfl
          · refine ⟨fun hBad ↦ absurd hc1.1 (G₁.not_mem_boundary_iff_mem_interior.mpr hBad),
              fun _ ↦ ?_⟩
            change (walkStep G₁ (bobCoordRtimes D₁ 1) ψ 2).ruleBoundary
              (walkStep G₁ (bobCoordRtimes D₁ 1) ψ 3) = true
            rw [hWs2, hWs3]; rfl
        · have hi024 : i = 0 ∨ i = 2 ∨ i = 4 := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [hN1] at hvi; cases hvi
            · exact Or.inr (Or.inl rfl)
            · rw [hN3] at hvi; cases hvi
            · exact Or.inr (Or.inr rfl)
          have hj024 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          have hj024' : j = 0 ∨ j = 2 ∨ j = 4 := by
            rcases hj024 with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [hN1] at hvj; cases hvj
            · exact Or.inr (Or.inl rfl)
            · rw [hN3] at hvj; cases hvj
            · exact Or.inr (Or.inr rfl)
          rcases hi024 with rfl | rfl | rfl <;> rcases hj024' with rfl | rfl | rfl
          · exact le_rfl
          · omega
          · omega
          · rw [hC2] at hvi; rw [h0] at hvj
            have h1 := Option.some.inj hvi.symm; have h2 := Option.some.inj hvj.symm
            subst h1 h2; simp [VisitKind.le_iff_rank_le] at hle
          · exact le_rfl
          · omega
          · rw [h4] at hvi; rw [h0] at hvj
            have h1 := Option.some.inj hvi.symm; have h2 := Option.some.inj hvj.symm
            subst h1 h2; simp [VisitKind.le_iff_rank_le] at hle
          · rw [h4] at hvi; rw [hC2] at hvj
            have h1 := Option.some.inj hvi.symm; have h2 := Option.some.inj hvj.symm
            subst h1 h2; simp [VisitKind.le_iff_rank_le] at hle
          · exact le_rfl
        · have hi13 : i0 = 1 ∨ i0 = 3 := by
            have : i0 = 1 ∨ i0 = 2 ∨ i0 = 3 := by omega
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [hC2] at hvi; cases hvi
            · exact Or.inr rfl
          have hm13 : m0 = 1 ∨ m0 = 3 := by
            have : m0 = 1 ∨ m0 = 2 ∨ m0 = 3 := by omega
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [hC2] at hvm; cases hvm
            · exact Or.inr rfl
          rcases hi13 with rfl | rfl <;> rcases hm13 with rfl | rfl
          · rfl
          · exact absurd (congrArg Subtype.val hEq) hB0NeB1
          · exact absurd (congrArg Subtype.val hEq.symm) hB0NeB1
          · rfl
      refine ⟨⟨ψ, hTc⟩, fun v hv ↦ ?_⟩
      have hBobRoot : ∀ u : G₁.interiorPlayer .bob, u.1 = G₁.root := fun u ↦ by
        have hLt : D.depth u.1.1 < 1 := by
          have := G₁.not_mem_boundary_iff_mem_interior.mpr u.2.1
          rw [D.mem_boundary_truncateGraph'_iff] at this
          have := u.1.2; omega
        exact Subtype.ext (D.eq_root_of_depth_eq_zero (by omega))
      obtain ⟨i, _, hi0, hiL, hEq⟩ := (ToomCycle.mem_boundarySet_iff G₁ _ ⟨ψ, hTc⟩).mp hv
      change i + 1 < ψ.length at hiL
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [show v = ⟨b₀, hc0.1⟩ from Subtype.ext hEq.symm, G₁.mem_stratZeroSet_iff]
        let σ₂ : G₁.BobStrategy := fun u ↦ ⟨b₀, (hBobRoot u).symm ▸ hc0.2.1⟩
        refine ⟨σ₂, ?_⟩
        rw [GameGraph.outcome_def, G₁.outcomeFrom_bob σ₁ σ₂ hRootInt hRootTurn]
        exact G₁.outcomeFrom_boundary σ₁ σ₂ hc0.1
      · exfalso
        have hRootEq : ψ[2] = G₁.root := rfl
        rw [hRootEq] at hEq
        exact (G₁.not_mem_boundary_iff_mem_interior.mpr hRootInt) (hEq ▸ v.2)
      · rw [show v = ⟨b₁, hc1.1⟩ from Subtype.ext hEq.symm, G₁.mem_stratZeroSet_iff]
        let σ₂ : G₁.BobStrategy := fun u ↦ ⟨b₁, (hBobRoot u).symm ▸ hc1.2.1⟩
        refine ⟨σ₂, ?_⟩
        rw [GameGraph.outcome_def, G₁.outcomeFrom_bob σ₁ σ₂ hRootInt hRootTurn]
        exact G₁.outcomeFrom_boundary σ₁ σ₂ hc1.1
    · let n₀ := m + 1; let n₁ := m + 2
      let G₀ := D.truncateGraph' n₀; let G₁ := D.truncateGraph' n₁
      let lift : D.LeDepth n₀ → D.LeDepth n₁ := fun v ↦ ⟨v.1, Nat.le_succ_of_le v.2⟩
      have hLiftInj : Function.Injective lift := fun _ _ h ↦
        Subtype.ext (congrArg (fun x : D.LeDepth n₁ ↦ x.1) h)
      have hAdj : ∀ u w : D.LeDepth n₀, G₁.graph.Adj (lift u) (lift w) ↔ G₀.graph.Adj u w :=
        fun _ _ ↦ Iff.rfl
      have hInt : ∀ u : D.LeDepth n₀, u ∈ G₀.interior → lift u ∈ G₁.interior := by
        rintro u ⟨w, huw⟩; exact ⟨lift w, huw⟩
      let σ₁Res : G₀.AliceStrategy := fun u ↦
        let nxt := σ₁ ⟨lift u.1, hInt u.1 u.2.1, u.2.2⟩
        have hDepthLt : D.depth u.1.1 < n₀ := by
          have := G₀.not_mem_boundary_iff_mem_interior.mpr u.2.1
          rw [D.mem_boundary_truncateGraph'_iff] at this
          have := u.1.2; omega
        have hDepthNxt : D.depth nxt.1.1 = D.depth u.1.1 + 1 :=
          (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj nxt.2
        ⟨⟨nxt.1.1, by omega⟩, nxt.2⟩
      obtain ⟨ψ₀, hψ₀⟩ := ih (by omega) σ₁Res
      have hSameTurn1 : ∀ {u₁ u₂ v : D.LeDepth n₁}, v ∈ G₁.boundary →
          G₁.graph.Adj u₁ v → G₁.graph.Adj u₂ v → G₁.turn u₁ = G₁.turn u₂ :=
        fun _ h1 h2 ↦ turn_eq_of_adj_same_target_truncateGraph' D n₁ h1 h2
      by_cases hPar : n₀ % 2 ≠ 0
      · have hPrevTurn : ∀ {u v : D.LeDepth n₀}, v ∈ G₀.boundary →
            G₀.graph.Adj u v → G₀.turn u = .bob := by
          intro u v hv huv
          have hdv : D.depth v.1 = n₀ := (D.mem_boundary_truncateGraph'_iff n₀ v).mp hv
          have hdu : D.depth v.1 = D.depth u.1 + 1 :=
            (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj huv
          change (if D.depth u.1 % 2 = 0 then Player.bob else Player.alice) = .bob
          simp [show D.depth u.1 % 2 = 0 by omega]
        have hBndStep : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .alice ∧
            ∀ {x : D.LeDepth n₁}, G₁.graph.Adj (lift v) x → x ∈ G₁.boundary := by
          intro v hv
          have hdv : D.depth v.1 = n₀ := (D.mem_boundary_truncateGraph'_iff n₀ v).mp hv
          have hInt1 : lift v ∈ G₁.interior := by
            rw [← GameGraph.not_mem_boundary_iff_mem_interior, D.mem_boundary_truncateGraph'_iff]
            change D.depth v.1 ≠ n₁; omega
          refine ⟨hInt1, ?_, fun hx ↦ ?_⟩
          · change (if D.depth v.1 % 2 = 0 then Player.bob else Player.alice) = .alice
            simp [hdv, hPar]
          · have hdx : D.depth _ = D.depth v.1 + 1 :=
              (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj hx
            exact (D.mem_boundary_truncateGraph'_iff n₁ _).mpr (by omega)
        exact toom_step_alice lift hLiftInj hAdj (fun _ ↦ rfl) (fun _ ↦ rfl) rfl hInt
          hSameTurn1 hPrevTurn hBndStep σ₁ σ₁Res (fun _ ↦ rfl) ψ₀ hψ₀
      · have hParEven : n₀ % 2 = 0 := by omega
        have hPrevTurn : ∀ {u v : D.LeDepth n₀}, v ∈ G₀.boundary →
            G₀.graph.Adj u v → G₀.turn u = .alice := by
          intro u v hv huv
          have hdv : D.depth v.1 = n₀ := (D.mem_boundary_truncateGraph'_iff n₀ v).mp hv
          have hdu : D.depth v.1 = D.depth u.1 + 1 :=
            (DecisionGraph.instIsDecisionGraphRtimes D₁ gridGraph).depth_adj huv
          change (if D.depth u.1 % 2 = 0 then Player.bob else Player.alice) = .alice
          simp [show D.depth u.1 % 2 ≠ 0 by omega]
        let mkBobChild : D.LeDepth n₀ → Fin 2 → D.LeDepth n₁ := fun v c ↦
          if h : v ∈ G₀.boundary then
            have hdv : D₁.depth v.1.1.1 + gridGraph.depth v.1.1.2 = n₀ :=
              (D.mem_boundary_truncateGraph'_iff n₀ v).mp h
            have hEq : gridGraph.depth v.1.1.2 = D₁.depth v.1.1.1 := by
              rcases v.1.2 with hE | hS
              · exact hE
              · omega
            have hcAdj : gridGraph.graph.Adj v.1.1.2 (gridStep v.1.1.2 c) :=
              gridGraph_adj_iff_exists_gridStep.mpr ⟨c, rfl⟩
            have hcDepth := instIsDecisionGraphGridGraph.depth_adj hcAdj
            let vert : DecisionGraph.RtimesVert D₁ gridGraph :=
              ⟨(v.1.1.1, gridStep v.1.1.2 c), Or.inr (by rw [hcDepth, hEq])⟩
            ⟨vert, by
              change D₁.depth v.1.1.1 + gridGraph.depth (gridStep v.1.1.2 c) ≤ n₁; omega⟩
          else G₁.root
        have hStepB : ∀ v ∈ G₀.boundary, lift v ∈ G₁.interior ∧ G₁.turn (lift v) = .bob ∧
            mkBobChild v 0 ∈ G₁.boundary ∧ mkBobChild v 1 ∈ G₁.boundary ∧
            G₁.graph.Adj (lift v) (mkBobChild v 0) ∧ G₁.graph.Adj (lift v) (mkBobChild v 1) ∧
            bobCoordRtimes D₁ n₁ (mkBobChild v 0) = gridStep (bobCoordRtimes D₁ n₀ v) 0 ∧
            bobCoordRtimes D₁ n₁ (mkBobChild v 1) ≠ gridStep (bobCoordRtimes D₁ n₀ v) 0 := by
          intro v hv
          have hdv : D₁.depth v.1.1.1 + gridGraph.depth v.1.1.2 = n₀ :=
            (D.mem_boundary_truncateGraph'_iff n₀ v).mp hv
          have hInt1 : lift v ∈ G₁.interior := by
            rw [← GameGraph.not_mem_boundary_iff_mem_interior, D.mem_boundary_truncateGraph'_iff]
            change D₁.depth v.1.1.1 + gridGraph.depth v.1.1.2 ≠ n₁; omega
          have hChild : ∀ c : Fin 2, mkBobChild v c ∈ G₁.boundary ∧
              G₁.graph.Adj (lift v) (mkBobChild v c) ∧
              bobCoordRtimes D₁ n₁ (mkBobChild v c) = gridStep (bobCoordRtimes D₁ n₀ v) c := by
            intro c
            have hEq : gridGraph.depth v.1.1.2 = D₁.depth v.1.1.1 := by
              rcases v.1.2 with hE | hS
              · exact hE
              · omega
            have hcAdj : gridGraph.graph.Adj v.1.1.2 (gridStep v.1.1.2 c) :=
              gridGraph_adj_iff_exists_gridStep.mpr ⟨c, rfl⟩
            have hcDepth := instIsDecisionGraphGridGraph.depth_adj hcAdj
            have hDepthEq : D.depth (mkBobChild v c).1 = n₁ := by
              simp only [mkBobChild, hv, ↓reduceDIte]
              change D₁.depth v.1.1.1 + gridGraph.depth (gridStep v.1.1.2 c) = n₁; omega
            refine ⟨(D.mem_boundary_truncateGraph'_iff n₁ _).mpr hDepthEq, ?_, ?_⟩
            · simp only [mkBobChild, hv, ↓reduceDIte]
              exact Or.inl ⟨hEq, rfl, hcAdj⟩
            · simp only [bobCoordRtimes_apply, mkBobChild, hv, ↓reduceDIte]
          have hc0 := hChild 0; have hc1 := hChild 1
          refine ⟨hInt1, ?_, hc0.1, hc1.1, hc0.2.1, hc1.2.1, hc0.2.2, ?_⟩
          · change (if D.depth v.1 % 2 = 0 then Player.bob else Player.alice) = .bob
            have hdv' : D.depth v.1 = n₀ := hdv
            rw [hdv']
            simp [hParEven]
          · rw [hc1.2.2]; rcases bobCoordRtimes D₁ n₀ v with ⟨i, j⟩
            simp [Prod.ext_iff]
        exact toom_step_bob lift (fun v ↦ mkBobChild v 0) (fun v ↦ mkBobChild v 1)
          hLiftInj hAdj (fun _ ↦ rfl) (fun _ ↦ rfl) rfl hInt hSameTurn1 hPrevTurn hStepB
          σ₁ σ₁Res (fun _ ↦ rfl) ψ₀ hψ₀

/-- Every Alice strategy on $G_n(D_1 \ltimes \mathbb{N}^2)$ ($n \ge 1$) yields a `ToomCycle`
whose visited boundary outcomes all belong to $Z(\sigma_1)$ (`\eqref{nec}`). -/
theorem exists_toomCycle_ltimes_of_aliceStrategy {α : Type*} (D₁ : DecisionGraph α)
    [IsDecisionGraph D₁] {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ((D₁.ltimes gridGraph).truncateGraph n).AliceStrategy) :
    ∃ ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n),
      ∀ v ∈ ψ.boundarySet ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n),
        v ∈ ((D₁.ltimes gridGraph).truncateGraph n).stratZeroSet σ₁ :=
  exists_toomCycle_ltimes_aux D₁ n hn σ₁

/-- Every Alice strategy on $G'_n(D_1 \rtimes \mathbb{N}^2)$ ($n \ge 1$) yields a `ToomCycle`
whose visited boundary outcomes all belong to $Z(\sigma_1)$ (`\eqref{nec}`). -/
theorem exists_toomCycle_rtimes_of_aliceStrategy {α : Type*} (D₁ : DecisionGraph α)
    [IsDecisionGraph D₁] {n : ℕ} (hn : 1 ≤ n)
    (σ₁ : ((D₁.rtimes gridGraph).truncateGraph' n).AliceStrategy) :
    ∃ ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n),
      ∀ v ∈ ψ.boundarySet ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n),
        v ∈ ((D₁.rtimes gridGraph).truncateGraph' n).stratZeroSet σ₁ :=
  exists_toomCycle_rtimes_aux D₁ n hn σ₁

private lemma present_ltimes_of_booleanFn_eq_false {α : Type*} (D₁ : DecisionGraph α)
    [IsDecisionGraph D₁] {n : ℕ} (hn : 1 ≤ n)
    {x : ((D₁.ltimes gridGraph).truncateGraph n).boundary → Bool}
    (hx : ((D₁.ltimes gridGraph).truncateGraph n).booleanFn x = false) :
    ∃ ψ : ToomCycle ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n),
      ψ.Present ((D₁.ltimes gridGraph).truncateGraph n) (bobCoordLtimes D₁ n) x := by
  let G := (D₁.ltimes gridGraph).truncateGraph n
  obtain ⟨σ₁, hWin⟩ := (G.alice_winning_iff_booleanFn_eq_false x).mpr hx
  obtain ⟨ψ, hSub⟩ := exists_toomCycle_ltimes_of_aliceStrategy D₁ hn σ₁
  refine ⟨ψ, (ψ.present_iff_forall_mem_boundarySet G (bobCoordLtimes D₁ n) x).mpr fun v hv ↦ ?_⟩
  obtain ⟨σ₂, rfl⟩ := (G.mem_stratZeroSet_iff).mp (hSub v hv)
  exact hWin σ₂

private lemma present_rtimes_of_booleanFn_eq_false {α : Type*} (D₁ : DecisionGraph α)
    [IsDecisionGraph D₁] {n : ℕ} (hn : 1 ≤ n)
    {x : ((D₁.rtimes gridGraph).truncateGraph' n).boundary → Bool}
    (hx : ((D₁.rtimes gridGraph).truncateGraph' n).booleanFn x = false) :
    ∃ ψ : ToomCycle ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n),
      ψ.Present ((D₁.rtimes gridGraph).truncateGraph' n) (bobCoordRtimes D₁ n) x := by
  let G := (D₁.rtimes gridGraph).truncateGraph' n
  obtain ⟨σ₁, hWin⟩ := (G.alice_winning_iff_booleanFn_eq_false x).mpr hx
  obtain ⟨ψ, hSub⟩ := exists_toomCycle_rtimes_of_aliceStrategy D₁ hn σ₁
  refine ⟨ψ, (ψ.present_iff_forall_mem_boundarySet G (bobCoordRtimes D₁ n) x).mpr fun v hv ↦ ?_⟩
  obtain ⟨σ₂, rfl⟩ := (G.mem_stratZeroSet_iff).mp (hSub v hv)
  exact hWin σ₂

/-- **Theorem `T:Toom`** for $G_{2n}(\mathbb{T} \ltimes \mathbb{N}^2)$ (`minmax.tex` L1051–1053):
if Alice has a winning strategy in ${\rm Ab}_n$ given $x$, a Toom cycle is present in $(G, x)$. -/
theorem exists_present_toomCycle_gameAb {n : ℕ} (hn : 1 ≤ n)
    {x : (gameAb n).boundary → Bool} (hx : (gameAb n).booleanFn x = false) :
    ∃ ψ : ToomCycle (gameAb n) (bobCoordLtimes binTreeGraph (2 * n)),
      ψ.Present (gameAb n) (bobCoordLtimes binTreeGraph (2 * n)) x :=
  present_ltimes_of_booleanFn_eq_false binTreeGraph (by omega) hx

/-- **Theorem `T:Toom`** for $G_{2n}(\mathbb{N}^2 \ltimes \mathbb{N}^2)$ (`minmax.tex`
L1051–1053): if Alice has a winning strategy in ${\rm ab}_n$ given $x$, a Toom cycle is present
in $(G, x)$. -/
theorem exists_present_toomCycle_gameab {n : ℕ} (hn : 1 ≤ n)
    {x : (gameab n).boundary → Bool} (hx : (gameab n).booleanFn x = false) :
    ∃ ψ : ToomCycle (gameab n) (bobCoordLtimes gridGraph (2 * n)),
      ψ.Present (gameab n) (bobCoordLtimes gridGraph (2 * n)) x :=
  present_ltimes_of_booleanFn_eq_false gridGraph (by omega) hx

/-- **Theorem `T:Toom`** for $G'_{2n}(\mathbb{T} \rtimes \mathbb{N}^2)$ (`minmax.tex`
L1051–1053): if Alice has a winning strategy in ${\rm Ab}'_n$ given $x$, a Toom cycle is present
in $(G, x)$. -/
theorem exists_present_toomCycle_gameAb' {n : ℕ} (hn : 1 ≤ n)
    {x : (gameAb' n).boundary → Bool} (hx : (gameAb' n).booleanFn x = false) :
    ∃ ψ : ToomCycle (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n)),
      ψ.Present (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n)) x :=
  present_rtimes_of_booleanFn_eq_false binTreeGraph (by omega) hx

/-- **Theorem `T:Toom`** for $G'_{2n}(\mathbb{N}^2 \rtimes \mathbb{N}^2)$ (`minmax.tex`
L1051–1053): if Alice has a winning strategy in ${\rm ab}'_n$ given $x$, a Toom cycle is present
in $(G, x)$. -/
theorem exists_present_toomCycle_gameab' {n : ℕ} (hn : 1 ≤ n)
    {x : (gameab' n).boundary → Bool} (hx : (gameab' n).booleanFn x = false) :
    ∃ ψ : ToomCycle (gameab' n) (bobCoordRtimes gridGraph (2 * n)),
      ψ.Present (gameab' n) (bobCoordRtimes gridGraph (2 * n)) x :=
  present_rtimes_of_booleanFn_eq_false gridGraph (by omega) hx

end ToomTheorem

end Papers.arxiv_2409_02660
