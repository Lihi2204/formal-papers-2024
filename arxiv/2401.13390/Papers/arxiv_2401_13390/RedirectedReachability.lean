module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kiefer, Richard Mayr, Mahsa
   Shirmohammadi, Patrick Totzke, "Memoryless Strategies in Stochastic Reachability Games",
   arXiv:2401.13390 (v1), https://arxiv.org/abs/2401.13390v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import Papers.arxiv_2401_13390.OptimalReachabilitySubsets

/-!
# Sink Adjunction and Redirected Auxiliary Game $\mathcal{G}_1$ on $S_1 \cup \{\top, \bot\}$

Formalizes two value-preserving game reductions used in Section 6 (*Proof of Theorem 1*,
`esparza.tex:125, 955-959`) of *Memoryless Strategies in Stochastic Reachability Games*
(`arXiv:2401.13390v1`):

- **Sink adjunction (`adjoinSinkGame`, `esparza.tex:125`)**: Adjoins a fresh absorbing state
  $\bot = \mathrm{none}$ to a game $\mathcal{G}$ on $S$ (yielding `Option S`), preserving
  reachability game values and transferring memoryless optimality and $\varepsilon$-optimality
  from `Option S` back to `S`.
- **Redirected game $\mathcal{G}_1$ (`redirectGame`, `esparza.tex:955-959`)**: Restricts the state
  space to $S_1 \cup \{\top, \bot\}$ (`RedirectState G top bot`) and redirects every transition into
  $s' \in S_0 \setminus \{\top, \bot\}$ to $\top$ with probability $\mathrm{val}(s')$ and to
  $\bot$ with probability $1 - \mathrm{val}(s')$. Proves `expect_redirectTrans_eq` and
  `gameVal_redirectGame` ($\mathrm{val}_{\mathcal{G}_1, \mathrm{Reach}(\top)}(u) =
  \mathrm{val}_{\mathcal{G}, \mathrm{Reach}(\top)}(u.1)$).

## Main declarations

- `Papers.arxiv_2401_13390.adjoinSinkGame`
- `Papers.arxiv_2401_13390.gameVal_adjoinSinkGame`
- `Papers.arxiv_2401_13390.isEpsOptimalMax_restrictOption`
- `Papers.arxiv_2401_13390.isOptimalMax_restrictOption`
- `Papers.arxiv_2401_13390.RedirectState`,
  `Papers.arxiv_2401_13390.redirectTop`,
  `Papers.arxiv_2401_13390.redirectBot`,
  `Papers.arxiv_2401_13390.redirectGame`
- `Papers.arxiv_2401_13390.expect_redirectTrans_eq`
- `Papers.arxiv_2401_13390.gameVal_redirectGame`

## Source correspondence

Corresponds to the sink convention (`esparza.tex:125`) and the auxiliary game $\mathcal{G}_1$
(`esparza.tex:955-959`) of `esparza.tex` (`arXiv:2401.13390v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Papers.arxiv_2401_13390

section SinkAdjunction

universe u v w

variable {S : Type u}

private lemma abs_playProb_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) :
    |playProb G s σ π E| ≤ 1 :=
  abs_le.mpr ⟨by linarith [playProb_nonneg G s σ π E], playProb_le_one G s σ π E⟩

/-- Action type for Max in `adjoinSinkGame G` on `Option S`. -/
def adjoinSinkActMax (G : ConcurrentGame.{u, v, w} S) : Option S → Type v
  | some s => G.ActMax s
  | none => PUnit

/-- Action type for Min in `adjoinSinkGame G` on `Option S`. -/
def adjoinSinkActMin (G : ConcurrentGame.{u, v, w} S) : Option S → Type w
  | some s => G.ActMin s
  | none => PUnit

/-- Transition kernel for `adjoinSinkGame G`, keeping `none` absorbing and lifting transitions on
`some s` via `PMF.map some`. -/
noncomputable def adjoinSinkTrans (G : ConcurrentGame.{u, v, w} S) :
    (u : Option S) → adjoinSinkActMax G u → adjoinSinkActMin G u → PMF (Option S)
  | some s => fun a b ↦ (G.trans s a b).map some
  | none => fun _ _ ↦ PMF.pure none

/-- Game obtained by adjoining a fresh absorbing losing sink `none` to `G` (`esparza.tex:125`). -/
noncomputable def adjoinSinkGame (G : ConcurrentGame.{u, v, w} S) :
    ConcurrentGame.{u, v, w} (Option S) where
  ActMax := adjoinSinkActMax G
  ActMin := adjoinSinkActMin G
  actMax_nonempty
    | some s => G.actMax_nonempty s
    | none => ⟨PUnit.unit⟩
  actMin_nonempty
    | some s => G.actMin_nonempty s
    | none => ⟨PUnit.unit⟩
  actMax_countable
    | some s => G.actMax_countable s
    | none => show Countable PUnit from inferInstance
  actMin_countable
    | some s => G.actMin_countable s
    | none => show Countable PUnit from inferInstance
  trans := adjoinSinkTrans G

lemma adjoinSinkGame_isSink_some (G : ConcurrentGame.{u, v, w} S)
    {top : S} (htop : G.IsSink top) :
    (adjoinSinkGame G).IsSink (some top) := by
  intro a b
  change (G.trans top a b).map some = PMF.pure (some top)
  rw [htop a b, PMF.pure_map]

lemma adjoinSinkGame_isSink_none (G : ConcurrentGame.{u, v, w} S) :
    (adjoinSinkGame G).IsSink none := fun _ _ ↦ rfl

/-- Embed a step of `G` into `Step (adjoinSinkGame G)`. -/
def embedOptionStep {G : ConcurrentGame.{u, v, w} S} (z : Step G) : Step (adjoinSinkGame G) :=
  ⟨some z.state, z.actMax, z.actMin⟩

/-- Embed a history of `G` into `History (adjoinSinkGame G)`. -/
def embedOptionHistory {G : ConcurrentGame.{u, v, w} S} (h : History G) :
    History (adjoinSinkGame G) :=
  ⟨h.prefixSteps.map embedOptionStep, some h.lastState⟩

/-- Restrict a Max strategy on `adjoinSinkGame G` to `G`. -/
def restrictOptionStrategyMax {G : ConcurrentGame.{u, v, w} S}
    (σ' : StrategyMax (adjoinSinkGame G)) : StrategyMax G :=
  fun h ↦ σ' (embedOptionHistory h)

/-- Restrict a Min strategy on `adjoinSinkGame G` to `G`. -/
def restrictOptionStrategyMin {G : ConcurrentGame.{u, v, w} S}
    (π' : StrategyMin (adjoinSinkGame G)) : StrategyMin G :=
  fun h ↦ π' (embedOptionHistory h)

private def unwrapOptionSteps {G : ConcurrentGame.{u, v, w} S} :
    List (Step (adjoinSinkGame G)) → Option (List (Step G))
  | [] => some []
  | ⟨some s, a, b⟩ :: zs => (unwrapOptionSteps zs).map fun ws ↦ ⟨s, a, b⟩ :: ws
  | ⟨none, _, _⟩ :: _ => none

private lemma unwrapOptionSteps_map_embed {G : ConcurrentGame.{u, v, w} S}
    (zs : List (Step G)) :
    unwrapOptionSteps (zs.map embedOptionStep) = some zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [embedOptionStep, unwrapOptionSteps, ih]

private noncomputable def extendOptionStrategyMax {G : ConcurrentGame.{u, v, w} S}
    (σ : StrategyMax G) : StrategyMax (adjoinSinkGame G)
  | ⟨zs, some s⟩ =>
    match unwrapOptionSteps zs with
    | some ws => σ ⟨ws, s⟩
    | none => PMF.pure (G.actMax_nonempty s).some
  | ⟨_, none⟩ => PMF.pure PUnit.unit

private noncomputable def extendOptionStrategyMin {G : ConcurrentGame.{u, v, w} S}
    (π : StrategyMin G) : StrategyMin (adjoinSinkGame G)
  | ⟨zs, some s⟩ =>
    match unwrapOptionSteps zs with
    | some ws => π ⟨ws, s⟩
    | none => PMF.pure (G.actMin_nonempty s).some
  | ⟨_, none⟩ => PMF.pure PUnit.unit

private lemma restrict_extendOptionStrategyMax {G : ConcurrentGame.{u, v, w} S}
    (σ : StrategyMax G) :
    restrictOptionStrategyMax (extendOptionStrategyMax σ) = σ := by
  funext ⟨zs, s⟩
  simp [restrictOptionStrategyMax, extendOptionStrategyMax, embedOptionHistory,
    unwrapOptionSteps_map_embed]

private lemma restrict_extendOptionStrategyMin {G : ConcurrentGame.{u, v, w} S}
    (π : StrategyMin G) :
    restrictOptionStrategyMin (extendOptionStrategyMin π) = π := by
  funext ⟨zs, s⟩
  simp [restrictOptionStrategyMin, extendOptionStrategyMin, embedOptionHistory,
    unwrapOptionSteps_map_embed]

private lemma playProb_adjoinSinkGame_reachWithinTarget
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (top s : S)
    (σ' : StrategyMax (adjoinSinkGame G)) (π' : StrategyMin (adjoinSinkGame G)) (n : ℕ) :
    playProb (adjoinSinkGame G) (some s) σ' π'
        (reachWithinTarget (adjoinSinkGame G) (some top) n) =
      playProb G s (restrictOptionStrategyMax σ') (restrictOptionStrategyMin π')
        (reachWithinTarget G top n) := by
  classical
  induction n generalizing s σ' π' with
  | zero =>
    rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
    by_cases hs : s = top
    · subst hs; simp
    · simp [hs]
  | succ m ih =>
    by_cases hs : s = top
    · subst hs
      rw [playProb_reachWithinSet_succ_of_mem (adjoinSinkGame G) (Set.mem_singleton _),
        playProb_reachWithinSet_succ_of_mem G (Set.mem_singleton _)]
    · rw [playProb_reachWithinSet_succ_of_not_mem (adjoinSinkGame G)
          (Set.mem_singleton_iff.not.mpr (Option.some_injective S |>.ne hs)),
        playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hs)]
      change expect (σ' (History.single (some s))) (fun a : G.ActMax s ↦
          expect (π' (History.single (some s))) (fun b : G.ActMin s ↦
            expect ((G.trans s a b).map some) (fun u ↦
              playProb (adjoinSinkGame G) u (shiftMax σ' ⟨some s, a, b⟩)
                (shiftMin π' ⟨some s, a, b⟩)
                (reachWithinSet (adjoinSinkGame G) {some top} m)))) =
        expect (σ' (History.single (some s))) (fun a : G.ActMax s ↦
          expect (π' (History.single (some s))) (fun b : G.ActMin s ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (shiftMax (restrictOptionStrategyMax σ') ⟨s, a, b⟩)
                (shiftMin (restrictOptionStrategyMin π') ⟨s, a, b⟩)
                (reachWithinSet G {top} m))))
      refine tsum_congr fun a ↦ congrArg _ (tsum_congr fun b ↦ congrArg _ ?_)
      dsimp only
      rw [expect_map (G.trans s a b) some (C := 1) fun u ↦
        abs_playProb_le_one (adjoinSinkGame G) u _ _ _]
      refine tsum_congr fun s₁ ↦ congrArg _ ?_
      dsimp only
      have hσ_eq : restrictOptionStrategyMax (shiftMax σ' ⟨some s, a, b⟩) =
          shiftMax (restrictOptionStrategyMax σ') ⟨s, a, b⟩ := rfl
      have hπ_eq : restrictOptionStrategyMin (shiftMin π' ⟨some s, a, b⟩) =
          shiftMin (restrictOptionStrategyMin π') ⟨s, a, b⟩ := rfl
      rw [← hσ_eq, ← hπ_eq]
      exact ih s₁ (shiftMax σ' ⟨some s, a, b⟩) (shiftMin π' ⟨some s, a, b⟩)

private lemma playProb_adjoinSinkGame_reachTarget
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (top s : S)
    (σ' : StrategyMax (adjoinSinkGame G)) (π' : StrategyMin (adjoinSinkGame G)) :
    playProb (adjoinSinkGame G) (some s) σ' π'
        (reachTarget (adjoinSinkGame G) (some top)) =
      playProb G s (restrictOptionStrategyMax σ') (restrictOptionStrategyMin π')
        (reachTarget G top) := by
  have h1 := tendsto_playProb_reachWithinSet (adjoinSinkGame G) (some s) σ' π' {some top}
  have h2 := tendsto_playProb_reachWithinSet G s
    (restrictOptionStrategyMax σ') (restrictOptionStrategyMin π') {top}
  simp_rw [playProb_adjoinSinkGame_reachWithinTarget G top s σ' π'] at h1
  exact tendsto_nhds_unique h1 h2

/-- Game values at `some s` in `adjoinSinkGame G` agree with game values at `s` in `G`. -/
theorem gameVal_adjoinSinkGame (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top s : S) :
    gameVal (adjoinSinkGame G) (reachTarget (adjoinSinkGame G) (some top)) (some s) =
      gameVal G (reachTarget G top) s := by
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  let _ : Nonempty (StrategyMax G) := ⟨σ₀⟩
  let _ : Nonempty (StrategyMin G) := ⟨π₀⟩
  let _ : Nonempty (StrategyMax (adjoinSinkGame G)) := ⟨extendOptionStrategyMax σ₀⟩
  let _ : Nonempty (StrategyMin (adjoinSinkGame G)) := ⟨extendOptionStrategyMin π₀⟩
  have hbdd' : BddAbove (Set.range fun σ' : StrategyMax (adjoinSinkGame G) ↦
      sInf (Set.range fun π' : StrategyMin (adjoinSinkGame G) ↦
        playProb (adjoinSinkGame G) (some s) σ' π' (reachTarget (adjoinSinkGame G) (some top)))) :=
    ⟨1, Set.forall_mem_range.mpr fun σ' ↦ (csInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
      playProb_nonneg _ _ _ _ _⟩ ⟨extendOptionStrategyMin π₀, rfl⟩).trans
      (playProb_le_one _ _ _ _ _)⟩
  have hbdd : BddAbove (Set.range fun σ : StrategyMax G ↦
      sInf (Set.range fun π : StrategyMin G ↦
        playProb G s σ π (reachTarget G top))) :=
    ⟨1, Set.forall_mem_range.mpr fun σ ↦ (csInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
      playProb_nonneg _ _ _ _ _⟩ ⟨π₀, rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩
  rw [gameVal_def, gameVal_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ' ↦ ?_)
    have hinf_le :
        sInf (Set.range fun π' : StrategyMin (adjoinSinkGame G) ↦
          playProb (adjoinSinkGame G) (some s) σ' π'
            (reachTarget (adjoinSinkGame G) (some top))) ≤
        sInf (Set.range fun π : StrategyMin G ↦
          playProb G s (restrictOptionStrategyMax σ') π (reachTarget G top)) := by
      refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π ↦ ?_)
      have h1 := csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ' ↦
          playProb_nonneg (adjoinSinkGame G) (some s) σ' ρ'
            (reachTarget (adjoinSinkGame G) (some top))⟩
        ⟨extendOptionStrategyMin π, rfl⟩
      dsimp only at h1
      rw [playProb_adjoinSinkGame_reachTarget, restrict_extendOptionStrategyMin] at h1
      exact h1
    exact hinf_le.trans (le_csSup hbdd ⟨restrictOptionStrategyMax σ', rfl⟩)
  · refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ ↦ ?_)
    have hinf_le :
        sInf (Set.range fun π : StrategyMin G ↦
          playProb G s σ π (reachTarget G top)) ≤
        sInf (Set.range fun π' : StrategyMin (adjoinSinkGame G) ↦
          playProb (adjoinSinkGame G) (some s) (extendOptionStrategyMax σ) π'
            (reachTarget (adjoinSinkGame G) (some top))) := by
      refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π' ↦ ?_)
      have h1 := csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦
          playProb_nonneg G s σ ρ (reachTarget G top)⟩
        ⟨restrictOptionStrategyMin π', rfl⟩
      dsimp only at h1
      rw [playProb_adjoinSinkGame_reachTarget, restrict_extendOptionStrategyMax]
      exact h1
    exact hinf_le.trans (le_csSup hbdd' ⟨extendOptionStrategyMax σ, rfl⟩)

/-- Restricting a memoryless $\varepsilon$-optimal Max strategy from `adjoinSinkGame G` to `G`
preserves $\varepsilon$-optimality. -/
theorem isEpsOptimalMax_restrictOption (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) {ε : ℝ}
    (α' : (u : Option S) → PMF ((adjoinSinkGame G).ActMax u))
    (hopt : ∀ u : Option S, IsEpsOptimalMax (adjoinSinkGame G)
      (reachTarget (adjoinSinkGame G) (some top)) u ε (memorylessMax α'))
    (s : S) :
    IsEpsOptimalMax G (reachTarget G top) s ε (memorylessMax fun s' ↦ α' (some s')) := by
  intro π
  have h1 := hopt (some s) (extendOptionStrategyMin π)
  rw [gameVal_adjoinSinkGame, playProb_adjoinSinkGame_reachTarget,
    restrict_extendOptionStrategyMin] at h1
  have hmem : restrictOptionStrategyMax (memorylessMax α') =
      memorylessMax (fun s' ↦ α' (some s')) := rfl
  rwa [hmem] at h1

/-- Restricting a memoryless optimal Max strategy from `adjoinSinkGame G` to `G` preserves
optimality. -/
theorem isOptimalMax_restrictOption (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S)
    (α' : (u : Option S) → PMF ((adjoinSinkGame G).ActMax u))
    (hopt : ∀ u ∈ optSet (adjoinSinkGame G) (some top),
      IsOptimalMax (adjoinSinkGame G)
        (reachTarget (adjoinSinkGame G) (some top)) u (memorylessMax α'))
    {s : S} (hs : s ∈ optSet G top) :
    IsOptimalMax G (reachTarget G top) s (memorylessMax fun s' ↦ α' (some s')) := by
  rcases hs with ⟨σ, hσ⟩
  have hsome_opt : some s ∈ optSet (adjoinSinkGame G) (some top) := by
    refine ⟨extendOptionStrategyMax σ, ?_⟩
    rw [isOptimalMax_iff]; intro π'
    rw [gameVal_adjoinSinkGame, playProb_adjoinSinkGame_reachTarget,
      restrict_extendOptionStrategyMax]
    exact (isOptimalMax_iff _ _ _ _).mp hσ _
  rw [isOptimalMax_iff]; intro π
  have h1 := (isOptimalMax_iff _ _ _ _).mp (hopt (some s) hsome_opt) (extendOptionStrategyMin π)
  rw [gameVal_adjoinSinkGame, playProb_adjoinSinkGame_reachTarget,
    restrict_extendOptionStrategyMin] at h1
  have hmem : restrictOptionStrategyMax (memorylessMax α') =
      memorylessMax (fun s' ↦ α' (some s')) := rfl
  rwa [hmem] at h1

end SinkAdjunction

section RedirectedGame

universe u v w

variable {S : Type u}

/-- State space $S_1 \cup \{\top, \bot\}$ of the redirected auxiliary game $\mathcal{G}_1$
(`esparza.tex:955`). -/
abbrev RedirectState (G : ConcurrentGame.{u, v, w} S) [Countable S] (top bot : S) : Type u :=
  {s : S // s ∈ nonOptSet G top ∨ s = top ∨ s = bot}

/-- Target state $\top$ in `RedirectState G top bot`. -/
def redirectTop (G : ConcurrentGame.{u, v, w} S) [Countable S] (top bot : S) :
    RedirectState G top bot :=
  ⟨top, Or.inr (Or.inl rfl)⟩

/-- Losing sink $\bot$ in `RedirectState G top bot`. -/
def redirectBot (G : ConcurrentGame.{u, v, w} S) [Countable S] (top bot : S) :
    RedirectState G top bot :=
  ⟨bot, Or.inr (Or.inr rfl)⟩

lemma redirectTop_ne_redirectBot (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hne : top ≠ bot) :
    redirectTop G top bot ≠ redirectBot G top bot :=
  fun h ↦ hne (congrArg Subtype.val h)

/-- One-step redirection kernel mapping `optSet G top` into `{redirectTop, redirectBot}` with
weights `val s'` and `1 - val s'`, and keeping `nonOptSet G top` fixed (`esparza.tex:956-957`). -/
noncomputable def redirectStateStep (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (s' : S) : PMF (RedirectState G top bot) := by
  classical
  let val := gameVal G (reachTarget G top)
  exact if hs' : s' ∈ optSet G top then
    (boolPMF (val s') (gameVal_nonneg G (reachTarget G top) s')
      (gameVal_le_one G (reachTarget G top) s')).map
      (fun b : Bool ↦ if b then redirectTop G top bot else redirectBot G top bot)
  else PMF.pure ⟨s', Or.inl hs'⟩

/-- Transition kernel of the redirected auxiliary game $\mathcal{G}_1$ (`esparza.tex:956-957`). -/
noncomputable def redirectTrans (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (u : RedirectState G top bot) (a : G.ActMax u.1) (b : G.ActMin u.1) :
    PMF (RedirectState G top bot) :=
  (G.trans u.1 a b).bind (redirectStateStep G top bot)

/-- The redirected auxiliary game $\mathcal{G}_1$ on $S_1 \cup \{\top, \bot\}$
(`esparza.tex:955-958`). -/
noncomputable def redirectGame (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) : ConcurrentGame.{u, v, w} (RedirectState G top bot) where
  ActMax u := G.ActMax u.1
  ActMin u := G.ActMin u.1
  actMax_nonempty u := G.actMax_nonempty u.1
  actMin_nonempty u := G.actMin_nonempty u.1
  actMax_countable u := G.actMax_countable u.1
  actMin_countable u := G.actMin_countable u.1
  trans := redirectTrans G top bot

lemma redirectGame_isSink_top (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (htop : G.IsSink top) :
    (redirectGame G top bot).IsSink (redirectTop G top bot) := by
  classical
  intro a b
  change (G.trans top a b).bind (redirectStateStep G top bot) = PMF.pure (redirectTop G top bot)
  rw [htop a b, PMF.pure_bind]
  dsimp only [redirectStateStep]
  rw [dite_eq_left (top_mem_optSet G top)]
  have hval : gameVal G (reachTarget G top) top = 1 :=
    gameVal_reachSet_of_mem G (Set.mem_singleton top)
  ext t
  simp only [PMF.map_apply, PMF.pure_apply]
  rw [tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, boolPMF_apply, hval, sub_self,
    ENNReal.ofReal_zero, ENNReal.ofReal_one]
  by_cases ht : t = redirectTop G top bot <;> simp [ht]

lemma redirectGame_isSink_bot (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot) :
    (redirectGame G top bot).IsSink (redirectBot G top bot) := by
  classical
  intro a b
  change (G.trans bot a b).bind (redirectStateStep G top bot) = PMF.pure (redirectBot G top bot)
  rw [hbot a b, PMF.pure_bind]
  dsimp only [redirectStateStep]
  rw [dite_eq_left (bot_mem_optSet G hbot hne)]
  have hval : gameVal G (reachTarget G top) bot = 0 :=
    (mem_zeroValSet_iff G top bot).mp (bot_mem_zeroValSet G hbot hne)
  ext t
  simp only [PMF.map_apply, PMF.pure_apply]
  rw [tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, boolPMF_apply, hval, sub_zero,
    ENNReal.ofReal_zero, ENNReal.ofReal_one]
  by_cases ht : t = redirectBot G top bot <;> simp [ht]

private lemma expect_redirectStateStep_eq (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) {f : RedirectState G top bot → ℝ}
    (hf_top : f (redirectTop G top bot) = 1) (hf_bot : f (redirectBot G top bot) = 0)
    (s' : S) :
    expect (redirectStateStep G top bot s') f =
      @dite ℝ (s' ∈ optSet G top) (Classical.propDecidable _)
        (fun _ ↦ gameVal G (reachTarget G top) s')
        (fun hs' ↦ f ⟨s', Or.inl hs'⟩) := by
  classical
  dsimp only [redirectStateStep]
  by_cases hs' : s' ∈ optSet G top
  · rw [dite_eq_left hs', dite_eq_left hs']
    have hne_tb : redirectTop G top bot ≠ redirectBot G top bot := fun h ↦ by
      have := congrArg f h; linarith
    simp only [expect_def, PMF.map_apply]
    simp_rw [tsum_bool]
    rw [tsum_eq_sum (s := {redirectTop G top bot, redirectBot G top bot})]
    · rw [Finset.sum_pair hne_tb]
      have h0 := gameVal_nonneg G (reachTarget G top) s'
      have h1 := gameVal_le_one G (reachTarget G top) s'
      simp [hne_tb, hne_tb.symm, boolPMF_apply, hf_top, hf_bot,
        ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2]
  · rw [dite_eq_right hs', dite_eq_right hs', expect_pure]

/-- For any bounded function $f : S_1 \cup \{\top, \bot\} \to \mathbb{R}$ with $f(\top) = 1$ and
$f(\bot) = 0$, expectation under $\mathcal{G}_1$ equals expectation under $\mathcal{G}$ of
$\mathrm{val}$ on $S_0$ and $f$ on $S_1$ (`esparza.tex:956-958`). -/
theorem expect_redirectTrans_eq (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (u : RedirectState G top bot) (a : G.ActMax u.1) (b : G.ActMin u.1)
    {f : RedirectState G top bot → ℝ} {C : ℝ} (hf : ∀ t, |f t| ≤ C)
    (hf_top : f (redirectTop G top bot) = 1) (hf_bot : f (redirectBot G top bot) = 0) :
    expect ((redirectGame G top bot).trans u a b) f =
      expect (G.trans u.1 a b) fun s' ↦
        @dite ℝ (s' ∈ optSet G top) (Classical.propDecidable _)
          (fun _ ↦ gameVal G (reachTarget G top) s')
          (fun hs' ↦ f ⟨s', Or.inl hs'⟩) := by
  classical
  change expect ((G.trans u.1 a b).bind (redirectStateStep G top bot)) f = _
  rw [expect_bind (G.trans u.1 a b) (redirectStateStep G top bot) hf]
  refine tsum_congr fun s' ↦ congrArg _ ?_
  exact expect_redirectStateStep_eq G top bot hf_top hf_bot s'

/-- Expectation under mixed actions in $\mathcal{G}_1$ for any bounded function with $f(\top) = 1$
and $f(\bot) = 0$. -/
theorem expect_redirectGame_mixedTrans_eq (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (u : RedirectState G top bot)
    (α : PMF (G.ActMax u.1)) (β : PMF (G.ActMin u.1))
    {f : RedirectState G top bot → ℝ} {C : ℝ} (hf : ∀ t, |f t| ≤ C)
    (hf_top : f (redirectTop G top bot) = 1) (hf_bot : f (redirectBot G top bot) = 0) :
    expect ((redirectGame G top bot).mixedTrans u α β) f =
      expect (G.mixedTrans u.1 α β) fun s' ↦
        @dite ℝ (s' ∈ optSet G top) (Classical.propDecidable _)
          (fun _ ↦ gameVal G (reachTarget G top) s')
          (fun hs' ↦ f ⟨s', Or.inl hs'⟩) := by
  classical
  let g : S → ℝ := fun s' ↦
    @dite ℝ (s' ∈ optSet G top) (Classical.propDecidable _)
      (fun _ ↦ gameVal G (reachTarget G top) s')
      (fun hs' ↦ f ⟨s', Or.inl hs'⟩)
  have hg_bdd : ∀ s' : S, |g s'| ≤ max 1 C := fun s' ↦ by
    dsimp only [g]; split_ifs
    · exact (abs_of_nonneg (gameVal_nonneg G (reachTarget G top) s')).trans_le
        ((gameVal_le_one G (reachTarget G top) s').trans (le_max_left 1 C))
    · exact (hf _).trans (le_max_right 1 C)
  rw [(redirectGame G top bot).expect_mixedTrans_eq u α β hf,
    G.expect_mixedTrans_eq u.1 α β hg_bdd]
  refine tsum_congr fun a ↦ congrArg _ (tsum_congr fun b ↦ congrArg _ ?_)
  exact expect_redirectTrans_eq G top bot u a b hf hf_top hf_bot

private lemma expect_redirectGame_mixedTrans_val (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot)
    (u : RedirectState G top bot) (α : PMF (G.ActMax u.1)) (β : PMF (G.ActMin u.1)) :
    expect ((redirectGame G top bot).mixedTrans u α β)
        (fun t : RedirectState G top bot ↦ gameVal G (reachTarget G top) t.1) =
      expect (G.mixedTrans u.1 α β) (gameVal G (reachTarget G top)) := by
  classical
  have htop_v : gameVal G (reachTarget G top) (redirectTop G top bot).1 = 1 :=
    gameVal_reachSet_of_mem G (Set.mem_singleton top)
  have hbot_v : gameVal G (reachTarget G top) (redirectBot G top bot).1 = 0 :=
    (mem_zeroValSet_iff G top bot).mp (bot_mem_zeroValSet G hbot hne)
  rw [expect_redirectGame_mixedTrans_eq G top bot u α β (C := 1)
    (fun t ↦ abs_le.mpr ⟨by linarith [gameVal_nonneg G (reachTarget G top) t.1],
      gameVal_le_one G (reachTarget G top) t.1⟩) htop_v hbot_v]
  congr 1; funext s'; by_cases hs' : s' ∈ optSet G top <;> simp [hs']

private noncomputable def minBestRespRedirectVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (top bot : S)
    (σ₁ : StrategyMax (redirectGame G top bot)) : StrategyMin (redirectGame G top bot) := by
  classical
  refine fun h ↦
    let u := h.lastState
    have _ : Finite (G.ActMin u.1) := hfinMin u.1
    let _ := Fintype.ofFinite (G.ActMin u.1)
    have hne : (Finset.univ : Finset (G.ActMin u.1)).Nonempty :=
      ⟨(G.actMin_nonempty u.1).some, Finset.mem_univ _⟩
    PMF.pure ((Finset.exists_min_image Finset.univ
      (fun b : G.ActMin u.1 ↦
        expect ((redirectGame G top bot).mixedTrans u (σ₁ h) (PMF.pure b))
          (fun t : RedirectState G top bot ↦ gameVal G (reachTarget G top) t.1)) hne).choose)

private lemma minBestRespRedirectVal_le (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (σ₁ : StrategyMax (redirectGame G top bot)) (h : History (redirectGame G top bot)) :
    expect ((redirectGame G top bot).mixedTrans h.lastState (σ₁ h)
        (minBestRespRedirectVal G hfinMin top bot σ₁ h))
      (fun t : RedirectState G top bot ↦ gameVal G (reachTarget G top) t.1) ≤
      gameVal G (reachTarget G top) h.lastState.1 := by
  classical
  let u := h.lastState
  let α₀ : PMF (G.ActMax u.1) := σ₁ h
  have _ : Finite (G.ActMin u.1) := hfinMin u.1
  let _ := Fintype.ofFinite (G.ActMin u.1)
  have huniv : (Finset.univ : Finset (G.ActMin u.1)).Nonempty :=
    ⟨(G.actMin_nonempty u.1).some, Finset.mem_univ _⟩
  let f : G.ActMin u.1 → ℝ := fun b ↦
    expect ((redirectGame G top bot).mixedTrans u α₀ (PMF.pure b))
      (fun t : RedirectState G top bot ↦ gameVal G (reachTarget G top) t.1)
  have hb_min := (Finset.exists_min_image Finset.univ f huniv).choose_spec.2
  change f (Finset.exists_min_image Finset.univ f huniv).choose ≤
    gameVal G (reachTarget G top) u.1
  have hval_bdd : ∀ s' : S, |gameVal G (reachTarget G top) s'| ≤ 1 := fun s' ↦
    abs_le.mpr ⟨by linarith [gameVal_nonneg G (reachTarget G top) s'],
      gameVal_le_one G (reachTarget G top) s'⟩
  have hbell := gameVal_reachTarget_bellman G hfinMin htop u.1
  have hsup_le : sInf (Set.range fun β : PMF (G.ActMin u.1) ↦
      expect (G.mixedTrans u.1 α₀ β) (gameVal G (reachTarget G top))) ≤
      gameVal G (reachTarget G top) u.1 := by
    rw [hbell]
    refine le_csSup ⟨1, Set.forall_mem_range.mpr fun α ↦ ?_⟩ ⟨α₀, rfl⟩
    let β₀ : PMF (G.ActMin u.1) := PMF.pure (G.actMin_nonempty u.1).some
    exact (csInf_le ⟨-1, Set.forall_mem_range.mpr fun β ↦
      (abs_le.mp (abs_expect_le _ hval_bdd)).1⟩ ⟨β₀, rfl⟩).trans
      (abs_le.mp (abs_expect_le _ hval_bdd)).2
  refine le_trans ?_ hsup_le
  refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun β ↦ ?_)
  rw [G.expect_mixedTrans_eq u.1 α₀ β hval_bdd,
    expect_comm α₀ β (fun a b ↦ expect (G.trans u.1 a b) (gameVal G (reachTarget G top)))
      (C := 1) (fun a b ↦ abs_expect_le _ hval_bdd)]
  have hpt : ∀ b : G.ActMin u.1,
      f (Finset.exists_min_image Finset.univ f huniv).choose ≤
        expect α₀ (fun a ↦ expect (G.trans u.1 a b) (gameVal G (reachTarget G top))) := by
    intro b
    refine (hb_min b (Finset.mem_univ b)).trans_eq ?_
    dsimp only [f]
    let βb : PMF (G.ActMin u.1) := PMF.pure b
    change expect ((redirectGame G top bot).mixedTrans u α₀ βb)
        (fun t : RedirectState G top bot ↦ gameVal G (reachTarget G top) t.1) = _
    rw [expect_redirectGame_mixedTrans_val G hbot hne u α₀ βb,
      G.expect_mixedTrans_eq u.1 α₀ βb hval_bdd]
    refine tsum_congr fun a ↦ congrArg _ (expect_pure b _)
  exact (expect_const β _).symm.trans_le
    (expect_le_of_le β (C := 1)
      (fun _ ↦ abs_expect_le ((redirectGame G top bot).mixedTrans u α₀ _) fun t ↦ hval_bdd t.1)
      (fun b ↦ abs_expect_le α₀ fun a ↦ abs_expect_le (G.trans u.1 a b) hval_bdd) hpt)

private lemma playProb_redirectGame_le_val (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (σ₁ : StrategyMax (redirectGame G top bot)) (n : ℕ) (u : RedirectState G top bot) :
    playProb (redirectGame G top bot) u σ₁ (minBestRespRedirectVal G hfinMin top bot σ₁)
        (reachWithinTarget (redirectGame G top bot) (redirectTop G top bot) n) ≤
      gameVal G (reachTarget G top) u.1 := by
  classical
  induction n generalizing σ₁ u with
  | zero =>
    rw [playProb_reachWithinSet_zero]
    by_cases hu : u = redirectTop G top bot
    · subst hu
      simp only [Set.mem_singleton_iff, ↓reduceIte]
      exact (gameVal_reachSet_of_mem G (Set.mem_singleton top)).ge
    · simp only [Set.mem_singleton_iff, hu, ↓reduceIte]
      exact gameVal_nonneg G (reachTarget G top) u.1
  | succ m ih =>
    by_cases hu : u = redirectTop G top bot
    · subst hu
      rw [playProb_reachWithinSet_succ_of_mem (redirectGame G top bot) (Set.mem_singleton _)]
      exact (gameVal_reachSet_of_mem G (Set.mem_singleton top)).ge
    · rw [playProb_reachWithinSet_succ_of_not_mem (redirectGame G top bot)
        (Set.mem_singleton_iff.not.mpr hu)]
      let G₁ := redirectGame G top bot
      let π₁ := minBestRespRedirectVal G hfinMin top bot σ₁
      have hval_bdd : ∀ t : RedirectState G top bot,
          |gameVal G (reachTarget G top) t.1| ≤ 1 := fun t ↦
        abs_le.mpr ⟨by linarith [gameVal_nonneg G (reachTarget G top) t.1],
          gameVal_le_one G (reachTarget G top) t.1⟩
      have hstep :
          expect (σ₁ (History.single u)) (fun a ↦ expect (π₁ (History.single u)) (fun b ↦
            expect (G₁.trans u a b) (fun t ↦
              playProb G₁ t (shiftMax σ₁ ⟨u, a, b⟩) (shiftMin π₁ ⟨u, a, b⟩)
                (reachWithinTarget G₁ (redirectTop G top bot) m)))) ≤
          expect (G₁.mixedTrans u (σ₁ (History.single u)) (π₁ (History.single u)))
            (fun t : RedirectState G top bot ↦ gameVal G (reachTarget G top) t.1) := by
        rw [G₁.expect_mixedTrans_eq u (σ₁ (History.single u)) (π₁ (History.single u)) hval_bdd]
        refine expect_le_of_le (σ₁ (History.single u)) (C := 1)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦
            abs_playProb_le_one _ _ _ _ _)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ hval_bdd)
          fun a ↦ expect_le_of_le (π₁ (History.single u)) (C := 1)
            (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one _ _ _ _ _)
            (fun _ ↦ abs_expect_le _ hval_bdd)
            fun b ↦ expect_le_of_le (G₁.trans u a b) (C := 1)
              (fun _ ↦ abs_playProb_le_one _ _ _ _ _) hval_bdd fun t ↦ ?_
        have hshift_π : shiftMin π₁ ⟨u, a, b⟩ =
            minBestRespRedirectVal G hfinMin top bot (shiftMax σ₁ ⟨u, a, b⟩) := rfl
        rw [hshift_π]
        exact ih (shiftMax σ₁ ⟨u, a, b⟩) t
      exact hstep.trans (minBestRespRedirectVal_le G hfinMin htop hbot hne σ₁ (History.single u))

private lemma gameVal_reachWithinTarget_le_gameVal_redirectGame
    (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot) :
    ∀ (n : ℕ) (u : RedirectState G top bot),
      gameVal G (reachWithinTarget G top n) u.1 ≤
        gameVal (redirectGame G top bot)
          (reachTarget (redirectGame G top bot) (redirectTop G top bot)) u := by
  classical
  let G₁ := redirectGame G top bot
  let top₁ := redirectTop G top bot
  let bot₁ := redirectBot G top bot
  let v₁ := gameVal G₁ (reachTarget G₁ top₁)
  have htop₁ : G₁.IsSink top₁ := redirectGame_isSink_top G htop
  have hbot₁ : G₁.IsSink bot₁ := redirectGame_isSink_bot G hbot hne
  have hv₁_top : v₁ top₁ = 1 := gameVal_reachSet_of_mem G₁ (Set.mem_singleton top₁)
  have hv₁_bot : v₁ bot₁ = 0 :=
    (mem_zeroValSet_iff G₁ top₁ bot₁).mp
      (bot_mem_zeroValSet G₁ hbot₁ (redirectTop_ne_redirectBot G hne))
  have hv₁_bdd : ∀ t : RedirectState G top bot, |v₁ t| ≤ 1 := fun t ↦
    abs_le.mpr ⟨by linarith [gameVal_nonneg G₁ (reachTarget G₁ top₁) t],
      gameVal_le_one G₁ (reachTarget G₁ top₁) t⟩
  intro n
  induction n with
  | zero =>
    intro u
    rw [gameVal_reachWithinSet_zero]
    simp only [Set.mem_singleton_iff]
    by_cases hu : u.1 = top
    · rw [ite_eq_left hu]
      have hu_eq : u = top₁ := Subtype.ext hu
      rw [hu_eq]; exact hv₁_top.ge
    · rw [ite_eq_right hu]
      exact gameVal_nonneg G₁ (reachTarget G₁ top₁) u
  | succ m ih =>
    intro u
    by_cases hu_top : u.1 = top
    · rw [gameVal_reachWithinSet_succ_of_mem G (Set.mem_singleton_iff.mpr hu_top)]
      have hu_eq : u = top₁ := Subtype.ext hu_top
      rw [hu_eq]; exact hv₁_top.ge
    · by_cases hu_bot : u.1 = bot
      · have hsink_zero : gameVal G (reachWithinTarget G top (m + 1)) u.1 = 0 := by
          rw [hu_bot]
          let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
          let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
          let _ : Nonempty (StrategyMax G) := ⟨σ₀⟩
          let _ : Nonempty (StrategyMin G) := ⟨π₀⟩
          refine le_antisymm ?_ (gameVal_reachWithinSet_nonneg G {top} (m + 1) bot)
          refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ ↦ ?_)
          refine (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦
              playProb_nonneg G bot σ ρ _⟩ ⟨π₀, rfl⟩).trans_eq ?_
          exact playProb_reachWithinSet_eq_zero_of_isSink G hbot
            (Set.mem_singleton_iff.not.mpr hne.symm) σ π₀ (m + 1)
        rw [hsink_zero]
        exact gameVal_nonneg G₁ (reachTarget G₁ top₁) u
      · have hfin : ∀ s' : S, Finite (G.ActMax s') ∨ Finite (G.ActMin s') :=
          fun s' ↦ Or.inr (hfinMin s')
        rw [gameVal_reachWithinSet_succ_of_not_mem G hfin
          (Set.mem_singleton_iff.not.mpr hu_top) m]
        let gm : S → ℝ := gameVal G (reachWithinTarget G top m)
        have hgm_bdd : ∀ s' : S, |gm s'| ≤ 1 := fun s' ↦
          abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G {top} m s'],
            gameVal_reachWithinSet_le_one G {top} m s'⟩
        let gm_ext : S → ℝ := fun s' ↦
          @dite ℝ (s' ∈ optSet G top) (Classical.propDecidable _)
            (fun _ ↦ gameVal G (reachTarget G top) s')
            (fun hs' ↦ v₁ ⟨s', Or.inl hs'⟩)
        have hgm_ext_bdd : ∀ s' : S, |gm_ext s'| ≤ 1 := fun s' ↦ by
          dsimp only [gm_ext]; split_ifs
          · exact abs_le.mpr ⟨by linarith [gameVal_nonneg G (reachTarget G top) s'],
              gameVal_le_one G (reachTarget G top) s'⟩
          · exact hv₁_bdd _
        have hpt : ∀ s' : S, gm s' ≤ gm_ext s' := fun s' ↦ by
          dsimp only [gm, gm_ext]; by_cases hs' : s' ∈ optSet G top
          · rw [dite_eq_left hs']
            exact gameVal_mono G (reachWithinSet_subset_reachSet G {top} m) s'
          · rw [dite_eq_right hs']
            exact ih ⟨s', Or.inl hs'⟩
        have hbell₁ := gameVal_reachTarget_bellman G₁ (fun t ↦ hfinMin t.1) htop₁ u
        change sSup (Set.range fun α : PMF (G.ActMax u.1) ↦
            sInf (Set.range fun β : PMF (G.ActMin u.1) ↦
              expect (G.mixedTrans u.1 α β) gm)) ≤ v₁ u
        dsimp only [v₁]; rw [hbell₁]
        refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun α ↦ ?_)
        have hinf_le :
            sInf (Set.range fun β : PMF (G.ActMin u.1) ↦ expect (G.mixedTrans u.1 α β) gm) ≤
            sInf (Set.range fun β : PMF (G₁.ActMin u) ↦ expect (G₁.mixedTrans u α β) v₁) := by
          refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun β ↦ ?_)
          have h1 := csInf_le ⟨-1, Set.forall_mem_range.mpr fun β' : PMF (G.ActMin u.1) ↦
            (abs_le.mp (abs_expect_le (G.mixedTrans u.1 α β') hgm_bdd)).1⟩ ⟨β, rfl⟩
          have hexp_le : expect (G.mixedTrans u.1 α β) gm ≤ expect (G₁.mixedTrans u α β) v₁ := by
            rw [expect_redirectGame_mixedTrans_eq G top bot u α β hv₁_bdd hv₁_top hv₁_bot]
            exact expect_le_of_le (G.mixedTrans u.1 α β) (C := 1) hgm_bdd hgm_ext_bdd hpt
          exact h1.trans hexp_le
        have hbdd₁ : BddAbove (Set.range fun α' : PMF (G₁.ActMax u) ↦
            sInf (Set.range fun β : PMF (G₁.ActMin u) ↦ expect (G₁.mixedTrans u α' β) v₁)) :=
          ⟨1, Set.forall_mem_range.mpr fun α' ↦
            (csInf_le ⟨-1, Set.forall_mem_range.mpr fun β ↦
              (abs_le.mp (abs_expect_le _ hv₁_bdd)).1⟩
              ⟨PMF.pure (G₁.actMin_nonempty u).some, rfl⟩).trans
              (abs_le.mp (abs_expect_le _ hv₁_bdd)).2⟩
        exact hinf_le.trans (le_csSup hbdd₁ ⟨α, rfl⟩)

/-- **Value invariance of the redirected game $\mathcal{G}_1$ (`esparza.tex:958`)**: for every
state $u \in S_1 \cup \{\top, \bot\}$,
$\mathrm{val}_{\mathcal{G}_1, \mathrm{Reach}(\top)}(u) =
\mathrm{val}_{\mathcal{G}, \mathrm{Reach}(\top)}(u.1)$. -/
theorem gameVal_redirectGame (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (u : RedirectState G top bot) :
    gameVal (redirectGame G top bot)
        (reachTarget (redirectGame G top bot) (redirectTop G top bot)) u =
      gameVal G (reachTarget G top) u.1 := by
  let _ : Nonempty (StrategyMax (redirectGame G top bot)) :=
    ⟨fun h ↦ PMF.pure ((redirectGame G top bot).actMax_nonempty h.lastState).some⟩
  let _ : Nonempty (StrategyMin (redirectGame G top bot)) :=
    ⟨fun h ↦ PMF.pure ((redirectGame G top bot).actMin_nonempty h.lastState).some⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ₁ ↦ ?_)
    have hinf_le :
        sInf (Set.range fun π₁ : StrategyMin (redirectGame G top bot) ↦
          playProb (redirectGame G top bot) u σ₁ π₁
            (reachTarget (redirectGame G top bot) (redirectTop G top bot))) ≤
        playProb (redirectGame G top bot) u σ₁ (minBestRespRedirectVal G hfinMin top bot σ₁)
          (reachTarget (redirectGame G top bot) (redirectTop G top bot)) :=
      csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ₁ ↦
          playProb_nonneg (redirectGame G top bot) u σ₁ ρ₁ _⟩
        ⟨minBestRespRedirectVal G hfinMin top bot σ₁, rfl⟩
    have htend := tendsto_playProb_reachWithinSet (redirectGame G top bot) u σ₁
      (minBestRespRedirectVal G hfinMin top bot σ₁) {redirectTop G top bot}
    have hlim :
        playProb (redirectGame G top bot) u σ₁ (minBestRespRedirectVal G hfinMin top bot σ₁)
          (reachTarget (redirectGame G top bot) (redirectTop G top bot)) ≤
        gameVal G (reachTarget G top) u.1 :=
      le_of_tendsto' htend (fun n ↦ playProb_redirectGame_le_val G hfinMin htop hbot hne σ₁ n u)
    exact hinf_le.trans hlim
  · have htend := tendsto_gameVal_reachWithinSet G {top} u.1
    rw [← gameVal_reachSet_eq_horizonLimitVal G hfinMin {top} u.1] at htend
    exact le_of_tendsto' htend
      (fun n ↦ gameVal_reachWithinTarget_le_gameVal_redirectGame G hfinMin htop hbot hne n u)

end RedirectedGame

end Papers.arxiv_2401_13390
