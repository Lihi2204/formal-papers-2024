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
public import Papers.arxiv_2401_13390.Safety
/-!
# $\varepsilon$-Optimal Memoryless Reachability Strategies and the Snowball Counterexample
Formalizes Section 5 (*$\varepsilon$-Optimal Reachability*) of *Memoryless Strategies in
Stochastic Reachability Games* (`arXiv:2401.13390v1`, `esparza.tex:502-722`):
- **Example 2 — The Snowball (Hide-or-Run) Game (`example:snowball`, `fig:hiderun`)**:
  `SnowballState` (`s`, `top`, `bot`) and `snowballGame` construct the three-state concurrent game
  where Max chooses `hide` (`false`) or `run` (`true`) and Min chooses `wait` (`false`) or `throw`
  (`true`) at `s`. For every $0 < \varepsilon < 1$, `snowballEpsStrat` (playing `run` with
  probability $\varepsilon$) reaches $\top$ with probability $\ge 1 - \varepsilon$ against every
  Min strategy (`playProb_snowballEpsStrat_ge`), so `gameVal snowballGame (reachTarget _ .top) .s`
  equals `1` (`gameVal_snowballGame_s`), yet Max has no optimal strategy
  (`not_exists_isOptimalMax_snowballGame`).
- **Leaky games & action restrictions**:
  `leakToBot` redirects probability mass $\mathrm{leak}(s, b)$ to the losing sink $\bot$, and
  `restrictActMax` restricts Max's actions to a nonempty subset `sub s`. We prove reachability
  bounds (`playProb_leakToBot_reachTarget_le`, `playProb_leakToBot_reachWithinSet_ge`), almost-sure
  coincidence of $\mathrm{Avoid}(\bot)$ and $\mathrm{Reach}(\top)$ under positive leaks outside
  $\{\top, \bot\}$ (`playProb_leakToBot_avoidTarget_eq_reachTarget`), and restriction/lifting.
- **Proposition 2 — Memoryless finite-support $\varepsilon$-optimal reachability
  (`proposition:reach-eps`)**:
  `exists_memoryless_finiteSupport_isEpsOptimalMax_reachTarget` proves that when Min's action sets
  are finite, for every $\varepsilon > 0$ and finite $S_0 \subseteq S$, Max has a memoryless
  strategy with finite support at every state that is $\varepsilon$-optimal for
  $\mathrm{Reach}(\top)$ on $S_0$.
## Main declarations
- `SnowballState`, `snowballGame`, `snowballEpsStrat`, `playProb_snowballEpsStrat_ge`,
  `gameVal_snowballGame_s`, `not_exists_isOptimalMax_snowballGame`
- `leakToBot`, `playProb_leakToBot_reachTarget_le`, `playProb_leakToBot_reachWithinSet_ge`,
  `playProb_leakToBot_avoidTarget_eq_reachTarget`, `restrictActMax`,
  `exists_memoryless_finiteSupport_isEpsOptimalMax_reachTarget`
-/
@[expose] public section
namespace Papers.arxiv_2401_13390
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory
section SinkAndFixedMaxHelpers
universe u v w
variable {S : Type u}
private lemma abs_playProb_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S] (s : S)
    (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) : |playProb G s σ π E| ≤ 1 := by
  rw [abs_of_nonneg (playProb_nonneg G s σ π E)]; exact playProb_le_one G s σ π E
private lemma expect_sub_const_right {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (c : ℝ) : expect μ (fun x ↦ f x - c) = expect μ f - c := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf μ.support_nonempty.some)
  rw [expect_sub μ (C := C + |c|) (fun x ↦ (hf x).trans (by linarith [abs_nonneg c]))
    (fun _ ↦ by linarith), expect_const]
private lemma expect_three_le {A B C : Type*} (α : PMF A) (β : PMF B) (γ : A → B → PMF C)
    {f g : A → B → C → ℝ} {M : ℝ} (hf : ∀ a b c, |f a b c| ≤ M) (hg : ∀ a b c, |g a b c| ≤ M)
    (hle : ∀ a b c, f a b c ≤ g a b c) :
    expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (f a b))) ≤
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (g a b))) :=
  expect_le_of_le α (C := M) (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hf a b))
    (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hg a b)) fun a ↦
    expect_le_of_le β (C := M) (fun b ↦ abs_expect_le _ (hf a b))
      (fun b ↦ abs_expect_le _ (hg a b)) fun b ↦
      expect_le_of_le (γ a b) (C := M) (hf a b) (hg a b) (hle a b)
private lemma expect_three_sub_const {A B C : Type*} (α : PMF A) (β : PMF B) (γ : A → B → PMF C)
    {f : A → B → C → ℝ} {M : ℝ} (hf : ∀ a b c, |f a b c| ≤ M) (c : ℝ) :
    expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (fun s₁ ↦ f a b s₁ - c))) =
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (f a b))) - c := by
  simp_rw [expect_sub_const_right (γ _ _) (hf _ _) c,
    expect_sub_const_right β (fun b ↦ abs_expect_le _ (hf _ b)) c,
    expect_sub_const_right α (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hf a b)) c]
private lemma expect_one_sub {α : Type*} (μ : PMF α) {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    1 - expect μ f = expect μ (fun x ↦ 1 - f x) := by
  have h := expect_sub μ (C := 1) (fun _ ↦ abs_one.le) hf
  rw [expect_const] at h; exact h.symm
private lemma expect_three_one_sub {A B C : Type*} (α : PMF A) (β : PMF B) (γ : A → B → PMF C)
    {f : A → B → C → ℝ} (hf : ∀ a b c, |f a b c| ≤ 1) :
    1 - expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (f a b))) =
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (fun c ↦ 1 - f a b c))) := by
  have h1 : ∀ a b, 1 - expect (γ a b) (f a b) = expect (γ a b) (fun c ↦ 1 - f a b c) :=
    fun a b ↦ expect_one_sub (γ a b) (hf a b)
  have h2 : ∀ a, 1 - expect β (fun b ↦ expect (γ a b) (f a b)) =
      expect β (fun b ↦ expect (γ a b) (fun c ↦ 1 - f a b c)) := fun a ↦
    (expect_one_sub β (fun b ↦ abs_expect_le _ (hf a b))).trans
      (tsum_congr fun b ↦ congrArg _ (h1 a b))
  exact (expect_one_sub α (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hf a b))).trans
    (tsum_congr fun a ↦ congrArg _ (h2 a))
private lemma expect_three_add {A B C : Type*} (α : PMF A) (β : PMF B) (γ : A → B → PMF C)
    {f g : A → B → C → ℝ} (hf : ∀ a b c, |f a b c| ≤ 1) (hg : ∀ a b c, |g a b c| ≤ 1) :
    expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (f a b))) +
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (g a b))) =
      expect α (fun a ↦ expect β (fun b ↦ expect (γ a b) (fun c ↦ f a b c + g a b c))) := by
  have h1 : ∀ a b, expect (γ a b) (f a b) + expect (γ a b) (g a b) =
      expect (γ a b) (fun c ↦ f a b c + g a b c) := fun a b ↦
    (expect_add (γ a b) (hf a b) (hg a b)).symm
  have h2 : ∀ a, expect β (fun b ↦ expect (γ a b) (f a b)) +
      expect β (fun b ↦ expect (γ a b) (g a b)) =
      expect β (fun b ↦ expect (γ a b) (fun c ↦ f a b c + g a b c)) := fun a ↦ by
    rw [← expect_add β (fun b ↦ abs_expect_le _ (hf a b)) (fun b ↦ abs_expect_le _ (hg a b))]
    simp_rw [h1]
  rw [← expect_add α (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hf a b))
    (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hg a b))]; simp_rw [h2]
lemma playProb_reachWithinSet_eq_zero_of_isSink (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {s : S} (hs : G.IsSink s) {T : Set S} (hsT : s ∉ T) (σ : StrategyMax G) (π : StrategyMin G)
    (n : ℕ) : playProb G s σ π (reachWithinSet G T n) = 0 := by
  classical
  induction n generalizing σ π with
  | zero => rw [playProb_reachWithinSet_zero, ite_eq_right hsT]
  | succ m ih =>
    rw [playProb_reachWithinSet_succ_of_not_mem G hsT σ π m]
    refine (tsum_congr fun a ↦ ?_).trans (expect_const (σ (History.single s)) 0)
    dsimp only; congr 1
    refine (tsum_congr fun b ↦ ?_).trans (expect_const (π (History.single s)) 0)
    dsimp only; congr 1; rw [hs a b, expect_pure]; exact ih _ _
lemma playProb_reachSet_eq_zero_of_isSink (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {s : S} (hs : G.IsSink s) {T : Set S} (hsT : s ∉ T)
    (σ : StrategyMax G) (π : StrategyMin G) : playProb G s σ π (reachSet G T) = 0 := by
  have htend := tendsto_playProb_reachWithinSet G s σ π T
  simp_rw [playProb_reachWithinSet_eq_zero_of_isSink G hs hsT σ π] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds
/-- Fix a memoryless Max strategy `α : (s : S) → PMF (G.ActMax s)` inside `G`, yielding a
one-player game for Min with `ActMax _ = Unit`. -/
noncomputable def fixMaxMemoryless (G : ConcurrentGame.{u, v, w} S)
    (α : (s : S) → PMF (G.ActMax s)) : ConcurrentGame.{u, 0, w} S where
  ActMax _ := Unit; ActMin := G.ActMin
  actMax_nonempty _ := ⟨()⟩; actMin_nonempty := G.actMin_nonempty
  actMax_countable _ := inferInstance; actMin_countable := G.actMin_countable
  trans s _ b := (α s).bind fun a ↦ G.trans s a b
/-- Project a step of `G` to `fixMaxMemoryless G α`. -/
def fixMaxMapStep {G : ConcurrentGame.{u, v, w} S} {α : (s : S) → PMF (G.ActMax s)}
    (z : Step G) : Step (fixMaxMemoryless G α) := ⟨z.state, (), z.actMin⟩
/-- Project a history of `G` to `fixMaxMemoryless G α`. -/
def fixMaxMapHistory {G : ConcurrentGame.{u, v, w} S} {α : (s : S) → PMF (G.ActMax s)}
    (h : History G) : History (fixMaxMemoryless G α) :=
  ⟨h.prefixSteps.map fixMaxMapStep, h.lastState⟩
/-- Lift a Min strategy of `G` to `fixMaxMemoryless G α`. -/
noncomputable def fixMaxMinOfOrig {G : ConcurrentGame.{u, v, w} S} {α : (s : S) → PMF (G.ActMax s)}
    (π : StrategyMin G) : StrategyMin (fixMaxMemoryless G α) := fun h' ↦
  π ⟨h'.prefixSteps.map fun z' ↦ ⟨z'.state, (G.actMax_nonempty z'.state).some, z'.actMin⟩,
    h'.lastState⟩
/-- Pull back a Min strategy of `fixMaxMemoryless G α` to `G`. -/
def fixMaxMinToOrig {G : ConcurrentGame.{u, v, w} S} {α : (s : S) → PMF (G.ActMax s)}
    (π' : StrategyMin (fixMaxMemoryless G α)) : StrategyMin G := fun h ↦ π' (fixMaxMapHistory h)
private lemma expect_pmf_unit_eq (μ : PMF Unit) (f : Unit → ℝ) : expect μ f = f () := by
  have hμ : μ = PMF.pure () := by
    ext ⟨⟩; have hsum := μ.tsum_coe
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at hsum; simpa using hsum
  rw [hμ, expect_pure]
private lemma playProb_fixMaxMemoryless_reachWithinSet (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (α : (s : S) → PMF (G.ActMax s)) (σ' : StrategyMax (fixMaxMemoryless G α))
    (π' : StrategyMin (fixMaxMemoryless G α)) (T : Set S) (s : S) (n : ℕ) :
    playProb (fixMaxMemoryless G α) s σ' π' (reachWithinSet (fixMaxMemoryless G α) T n) =
      playProb G s (memorylessMax α) (fixMaxMinToOrig π') (reachWithinSet G T n) := by
  classical
  induction n generalizing s σ' π' with
  | zero => rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ m ih =>
    by_cases hs : s ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem _ hs, playProb_reachWithinSet_succ_of_mem _ hs]
    · rw [playProb_reachWithinSet_succ_of_not_mem _ hs,
        playProb_reachWithinSet_succ_of_not_mem _ hs]
      let μ₀ : PMF Unit := σ' (History.single s)
      let u₀ : (fixMaxMemoryless G α).ActMax s := ()
      change expect μ₀ (fun a ↦ expect (π' (History.single s)) (fun b ↦
        expect ((fixMaxMemoryless G α).trans s a b) (fun s₁ ↦
          playProb (fixMaxMemoryless G α) s₁ (shiftMax σ' ⟨s, a, b⟩) (shiftMin π' ⟨s, a, b⟩)
            (reachWithinSet (fixMaxMemoryless G α) T m)))) = _
      rw [expect_pmf_unit_eq μ₀]
      have hrew : ∀ b : G.ActMin s,
          expect ((α s).bind fun a ↦ G.trans s a b) (fun s₁ ↦
            playProb (fixMaxMemoryless G α) s₁ (shiftMax σ' ⟨s, u₀, b⟩) (shiftMin π' ⟨s, u₀, b⟩)
              (reachWithinSet (fixMaxMemoryless G α) T m)) =
          expect (α s) (fun a ↦ expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (shiftMax (memorylessMax α) ⟨s, a, b⟩)
              (shiftMin (fixMaxMinToOrig π') ⟨s, a, b⟩) (reachWithinSet G T m))) := by
        intro b; rw [expect_bind (α s) _ (C := 1) fun s₁ ↦ abs_playProb_le_one _ _ _ _ _]
        refine tsum_congr fun a ↦ congrArg _ (tsum_congr fun s₁ ↦ ?_); dsimp only; congr 1
        exact ih (shiftMax σ' ⟨s, u₀, b⟩) (shiftMin π' ⟨s, u₀, b⟩) s₁
      exact (tsum_congr fun b ↦ congrArg _ (hrew b)).trans
        (expect_comm (π' (History.single s)) (α s)
          (fun b a ↦ expect (G.trans s a b) fun s₁ ↦
            playProb G s₁ (shiftMax (memorylessMax α) ⟨s, a, b⟩)
              (shiftMin (fixMaxMinToOrig π') ⟨s, a, b⟩) (reachWithinSet G T m))
          (C := 1) fun b a ↦ abs_expect_le _ fun s₁ ↦ abs_playProb_le_one _ _ _ _ _)
private lemma playProb_fixMaxMemoryless_reachSet (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (α : (s : S) → PMF (G.ActMax s)) (σ' : StrategyMax (fixMaxMemoryless G α))
    (π' : StrategyMin (fixMaxMemoryless G α)) (T : Set S) (s : S) :
    playProb (fixMaxMemoryless G α) s σ' π' (reachSet (fixMaxMemoryless G α) T) =
      playProb G s (memorylessMax α) (fixMaxMinToOrig π') (reachSet G T) := by
  have h1 := tendsto_playProb_reachWithinSet (fixMaxMemoryless G α) s σ' π' T
  have h2 := tendsto_playProb_reachWithinSet G s (memorylessMax α) (fixMaxMinToOrig π') T
  simp_rw [playProb_fixMaxMemoryless_reachWithinSet G α σ' π' T] at h1
  exact tendsto_nhds_unique h1 h2
private lemma gameVal_fixMaxMemoryless_reachWithinSet_le (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (α : (s : S) → PMF (G.ActMax s)) (T : Set S) (n : ℕ) (s : S)
    (π : StrategyMin G) :
    gameVal (fixMaxMemoryless G α) (reachWithinSet (fixMaxMemoryless G α) T n) s ≤
      playProb G s (memorylessMax α) π (reachWithinSet G T n) := by
  classical
  let G₁ := fixMaxMemoryless G α
  induction n generalizing s π with
  | zero => rw [gameVal_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ m ih =>
    by_cases hs : s ∈ T
    · rw [gameVal_reachWithinSet_succ_of_mem G₁ hs, playProb_reachWithinSet_succ_of_mem G hs]
    · have hfin₁ : ∀ s' : S, Finite (G₁.ActMax s') ∨ Finite (G₁.ActMin s') :=
        fun _ ↦ Or.inl (by dsimp only [G₁, fixMaxMemoryless]; infer_instance)
      have h_v_bdd : ∀ s₁, |gameVal G₁ (reachWithinSet G₁ T m) s₁| ≤ 1 := fun s₁ ↦ by
        rw [abs_of_nonneg (gameVal_reachWithinSet_nonneg _ _ _ _)]
        exact gameVal_reachWithinSet_le_one _ _ _ _
      rw [gameVal_reachWithinSet_succ_of_not_mem G₁ hfin₁ hs m,
        playProb_reachWithinSet_succ_of_not_mem G hs]
      have hbell :
          sSup (Set.range fun α' : PMF (G₁.ActMax s) ↦ ⨅ β : PMF (G₁.ActMin s),
            expect (G₁.mixedTrans s α' β) (gameVal G₁ (reachWithinSet G₁ T m))) =
            ⨅ β : PMF (G₁.ActMin s),
              expect (G₁.mixedTrans s (PMF.pure ()) β) (gameVal G₁ (reachWithinSet G₁ T m)) := by
        refine le_antisymm (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun α' ↦ ?_))
          (le_csSup ⟨1, Set.forall_mem_range.mpr fun α' ↦
            (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
              expect_nonneg _ fun _ ↦ gameVal_reachWithinSet_nonneg _ _ _ _⟩
              (PMF.pure (G₁.actMin_nonempty s).some)).trans (expect_le_const _ (C := 1) h_v_bdd)⟩
          ⟨PMF.pure (), rfl⟩)
        have hα' : α' = PMF.pure () := by
          ext x; cases x
          have h1 : (∑' a : Unit, α' a) = 1 := α'.tsum_coe
          have h2 : (∑' a : Unit, α' a) = α' () := tsum_eq_single () fun u hu ↦ (hu rfl).elim
          rw [h2] at h1; change α' () = (PMF.pure () : PMF Unit) ()
          rw [h1, PMF.pure_apply_self]
        subst hα'; exact le_rfl
      refine hbell.le.trans ?_
      let β₀ : PMF (G₁.ActMin s) := π (History.single s)
      refine (ciInf_le ⟨0, Set.forall_mem_range.mpr fun β ↦ expect_nonneg _ fun _ ↦
        gameVal_reachWithinSet_nonneg _ _ _ _⟩ β₀).trans ?_
      have hmix : G₁.mixedTrans s (PMF.pure ()) β₀ =
          G.mixedTrans s (memorylessMax α (History.single s)) (π (History.single s)) := by
        rw [memorylessMax_apply]; simp only [History.single_def]
        rw [ConcurrentGame.mixedTrans_def]; rw [ConcurrentGame.mixedTrans_def]
        dsimp only [G₁, fixMaxMemoryless, β₀]; rw [PMF.pure_bind, PMF.bind_comm]; rfl
      have hexp := G.expect_mixedTrans_eq s (memorylessMax α (History.single s))
        (π (History.single s)) h_v_bdd
      rw [hmix, hexp]
      refine expect_three_le (memorylessMax α (History.single s)) (π (History.single s)) (G.trans s)
        (M := 1) (fun _ _ s₁ ↦ h_v_bdd s₁) (fun _ _ _ ↦ abs_playProb_le_one _ _ _ _ _)
        (fun a b s₁ ↦ ih s₁ (shiftMin π ⟨s, a, b⟩))
private lemma fixMaxMemoryless_dual_min_unique (G : ConcurrentGame.{u, v, w} S)
    (α : (s : S) → PMF (G.ActMax s)) (ρ : StrategyMin (fixMaxMemoryless G α).dual) :
    ρ = StrategyMax.toDual (G := fixMaxMemoryless G α) fun _ ↦ PMF.pure () := by
  funext h; ext x; cases x
  have hsum : ∑' a : Unit, (ρ h) a = 1 := (ρ h).tsum_coe
  have h1 : (∑' a : Unit, (ρ h) a) = (ρ h) () :=
    tsum_eq_single () fun u hu ↦ (hu (Subsingleton.elim u ())).elim
  rw [h1] at hsum; change (ρ h) PUnit.unit = (PMF.pure ()) PUnit.unit
  rw [PMF.pure_apply, ite_eq_left rfl]; exact hsum
private lemma reachSet_eq_one_sub_dual_avoidSet (G₁ : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (σ₀ : StrategyMax G₁) (ρ : StrategyMin G₁) (T : Set S) :
    playProb G₁ s σ₀ ρ (reachSet G₁ T) =
      1 - playProb G₁.dual s ρ.toDual σ₀.toDual (avoidSet G₁.dual T) := by
  have h1 := playProb_compl G₁ s σ₀ ρ (measurableSet_reachSet G₁ T)
  have h2 := playProb_avoidSet_eq_one_sub_dual G₁ s σ₀ ρ T
  have h3 := playProb_compl G₁.dual s ρ.toDual σ₀.toDual (measurableSet_reachSet G₁.dual T)
  rw [avoidSet_def] at h2 ⊢; linarith
/-- Against any memoryless Max strategy `memorylessMax α` in a game with finite Min action sets,
Min has a memoryless best response for `reachSet G T` simultaneously from every state `s`. -/
theorem exists_memoryless_min_bestResponse_reachSet (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfinMin : ∀ s : S, Finite (G.ActMin s))
    (α : (s : S) → PMF (G.ActMax s)) (T : Set S) :
    ∃ π_mem : StrategyMin G, IsMemorylessMin π_mem ∧ ∀ (s : S) (π : StrategyMin G),
      playProb G s (memorylessMax α) π_mem (reachSet G T) ≤
        playProb G s (memorylessMax α) π (reachSet G T) := by
  let G₁ := fixMaxMemoryless G α
  obtain ⟨σ_dual, hmem_dual, hopt_dual⟩ := exists_memoryless_isOptimalMax_avoidSet G₁.dual hfinMin T
  rcases hmem_dual with ⟨β, rfl⟩
  refine ⟨fixMaxMinToOrig (memorylessMin (G := G₁) β), ⟨fun s ↦ β s, rfl⟩,
    fun s π ↦ ?_⟩
  let σ₀ : StrategyMax G₁ := fun _ ↦ PMF.pure ()
  have hρ_uniq : ∀ ρ : StrategyMin G₁.dual, ρ = σ₀.toDual := fixMaxMemoryless_dual_min_unique G α
  have hopt_β :
      gameVal G₁.dual (avoidSet G₁.dual T) s ≤
        playProb G₁.dual s (memorylessMax (G := G₁.dual) β) σ₀.toDual (avoidSet G₁.dual T) :=
    (isOptimalMax_iff _ _ _ _).mp (hopt_dual s) σ₀.toDual
  have hval_dual :
      1 - gameVal G₁ (reachSet G₁ T) s ≤ gameVal G₁.dual (avoidSet G₁.dual T) s := by
    let _ : Nonempty (StrategyMin G₁.dual) := ⟨σ₀.toDual⟩
    let _ : Nonempty (StrategyMax G₁.dual) := ⟨memorylessMax (G := G₁.dual) β⟩
    have hbdd_inf : BddAbove (Set.range fun τ : StrategyMax G₁.dual ↦
        sInf (Set.range fun ρ : StrategyMin G₁.dual ↦
          playProb G₁.dual s τ ρ (avoidSet G₁.dual T))) :=
      ⟨1, Set.forall_mem_range.mpr fun τ ↦ (csInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
        playProb_nonneg _ _ _ _ _⟩ ⟨σ₀.toDual, rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩
    have hlow : ∀ ρ₁ : StrategyMin G₁,
        1 - playProb G₁ s σ₀ ρ₁ (reachSet G₁ T) ≤ gameVal G₁.dual (avoidSet G₁.dual T) s :=
      fun ρ₁ ↦ (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun ρ ↦ by
        rw [hρ_uniq ρ, reachSet_eq_one_sub_dual_avoidSet G₁ s σ₀ ρ₁ T]; linarith)).trans
        (le_csSup hbdd_inf ⟨ρ₁.toDual, rfl⟩)
    let _ : Nonempty (StrategyMax G₁) := ⟨σ₀⟩
    let _ : Nonempty (StrategyMin G₁) := ⟨memorylessMin (G := G₁) β⟩
    have hval1 : gameVal G₁ (reachSet G₁ T) s =
        sInf (Set.range fun ρ₁ : StrategyMin G₁ ↦ playProb G₁ s σ₀ ρ₁ (reachSet G₁ T)) := by
      refine le_antisymm
        (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ ↦ ?_))
        (le_csSup ⟨1, Set.forall_mem_range.mpr fun σ ↦
          (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ₁ ↦ playProb_nonneg _ _ _ _ _⟩
            ⟨memorylessMin (G := G₁) β, rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩ ⟨σ₀, rfl⟩)
      have hσ_eq : σ = σ₀ := by
        funext h; ext x; cases x
        have h1 : (∑' a : Unit, (σ h) a) = 1 := (σ h).tsum_coe
        have h2 : (∑' a : Unit, (σ h) a) = (σ h) () := tsum_eq_single () fun u hu ↦ (hu rfl).elim
        rw [h2] at h1; change (σ h) () = (PMF.pure () : PMF Unit) ()
        rw [h1, PMF.pure_apply_self]
      rw [hσ_eq]
    rw [hval1]
    have h_le : 1 - gameVal G₁.dual (avoidSet G₁.dual T) s ≤
        sInf (Set.range fun ρ₁ : StrategyMin G₁ ↦ playProb G₁ s σ₀ ρ₁ (reachSet G₁ T)) :=
      le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun ρ₁ ↦ by linarith [hlow ρ₁])
    linarith
  have h_le_val : gameVal G₁ (reachSet G₁ T) s ≤
      playProb G s (memorylessMax α) π (reachSet G T) := by
    have ht1 := tendsto_gameVal_reachWithinSet G₁ T s
    rw [← gameVal_reachSet_eq_horizonLimitVal G₁ hfinMin T s] at ht1
    have ht2 := tendsto_playProb_reachWithinSet G s (memorylessMax α) π T
    exact le_of_tendsto_of_tendsto' ht1 ht2 fun n ↦
      gameVal_fixMaxMemoryless_reachWithinSet_le G α T n s π
  have h_mem_eq := playProb_fixMaxMemoryless_reachSet G α σ₀ (memorylessMin (G := G₁) β) T s
  have h2 := reachSet_eq_one_sub_dual_avoidSet G₁ s σ₀ (memorylessMin (G := G₁) β) T
  have hβ_eq : (memorylessMin (G := G₁) β).toDual = memorylessMax (G := G₁.dual) β := rfl
  rw [hβ_eq] at h2; linarith
end SinkAndFixedMaxHelpers
section SnowballExample
/-- States of the Snowball (Hide-or-Run) game (`example:snowball`, `fig:hiderun`):
initial hiding state `s`, winning target `top`, and losing sink `bot`. -/
inductive SnowballState | s | top | bot
  deriving DecidableEq, Repr
/-- Equivalence between `SnowballState` and `Fin 3`. -/
def snowballStateEquivFin3 : SnowballState ≃ Fin 3 where
  toFun | .s => 0 | .top => 1 | .bot => 2
  invFun | ⟨0, _⟩ => .s | ⟨1, _⟩ => .top | ⟨2, _⟩ => .bot
  left_inv st := by cases st <;> rfl
  right_inv i := by fin_cases i <;> rfl
instance : Countable SnowballState := snowballStateEquivFin3.injective.countable
instance : Inhabited SnowballState := ⟨.s⟩
/-- Max's actions in `snowballGame`: `Bool` (`false` = `hide`, `true` = `run`) at `s`, `Unit` at
the sinks `top` and `bot`. -/
abbrev snowballActMax (st : SnowballState) : Type 0 :=
  match st with | .s => Bool | .top => Unit | .bot => Unit
/-- Min's actions in `snowballGame`: `Bool` (`false` = `wait`, `true` = `throw`) at `s`, `Unit` at
the sinks `top` and `bot`. -/
abbrev snowballActMin (st : SnowballState) : Type 0 :=
  match st with | .s => Bool | .top => Unit | .bot => Unit
/-- Transition kernel of `snowballGame` (`fig:hiderun`):
`(hide, wait) ↦ s`, `(hide, throw) ↦ top`, `(run, wait) ↦ top`, `(run, throw) ↦ bot`, with `top`
and `bot` absorbing. -/
noncomputable def snowballTrans (st : SnowballState) :
    snowballActMax st → snowballActMin st → PMF SnowballState :=
  match st with
  | .s => fun a b ↦ match a, b with
    | false, false => PMF.pure .s | false, true => PMF.pure .top
    | true, false => PMF.pure .top | true, true => PMF.pure .bot
  | .top => fun _ _ ↦ PMF.pure .top
  | .bot => fun _ _ ↦ PMF.pure .bot
/-- The Snowball (Hide-or-Run) concurrent stochastic game (`example:snowball`, `fig:hiderun`,
`esparza.tex:505-566`). -/
noncomputable def snowballGame : ConcurrentGame.{0, 0, 0} SnowballState where
  ActMax := snowballActMax
  ActMin := snowballActMin
  actMax_nonempty | .s => ⟨false⟩ | .top => ⟨()⟩ | .bot => ⟨()⟩
  actMin_nonempty | .s => ⟨false⟩ | .top => ⟨()⟩ | .bot => ⟨()⟩
  actMax_countable | .s => inferInstance | .top => inferInstance | .bot => inferInstance
  actMin_countable | .s => inferInstance | .top => inferInstance | .bot => inferInstance
  trans := snowballTrans
lemma finite_snowballGame_actMax (st : SnowballState) : Finite (snowballGame.ActMax st) := by
  cases st <;> dsimp [snowballGame, snowballActMax] <;> infer_instance
lemma finite_snowballGame_actMin (st : SnowballState) : Finite (snowballGame.ActMin st) := by
  cases st <;> dsimp [snowballGame, snowballActMin] <;> infer_instance
lemma snowballGame_isSink_top : snowballGame.IsSink .top := fun _ _ ↦ rfl
lemma snowballGame_isSink_bot : snowballGame.IsSink .bot := fun _ _ ↦ rfl
private lemma snowball_tsum_actMax (μ : PMF (snowballGame.ActMax .s)) :
    (μ false).toReal + (μ true).toReal = 1 := by
  have hsum := tsum_toReal_pmf μ
  change (∑' b : Bool, (μ b).toReal) = 1 at hsum
  rwa [tsum_bool] at hsum
private lemma snowball_expect_actMax (μ : PMF (snowballGame.ActMax .s))
    (f : snowballGame.ActMax .s → ℝ) :
    expect μ f = (μ false).toReal * f false + (μ true).toReal * f true := by
  rw [expect_def]; change (∑' b : Bool, (μ b).toReal * f b) = _; rw [tsum_bool]
private lemma snowball_tsum_actMin (μ : PMF (snowballGame.ActMin .s)) :
    (μ false).toReal + (μ true).toReal = 1 := by
  have hsum := tsum_toReal_pmf μ
  change (∑' b : Bool, (μ b).toReal) = 1 at hsum
  rwa [tsum_bool] at hsum
private lemma snowball_expect_actMin (μ : PMF (snowballGame.ActMin .s))
    (f : snowballGame.ActMin .s → ℝ) :
    expect μ f = (μ false).toReal * f false + (μ true).toReal * f true := by
  rw [expect_def]; change (∑' b : Bool, (μ b).toReal * f b) = _; rw [tsum_bool]
private lemma snowball_trans_s_ff : snowballGame.trans .s false false = PMF.pure .s := rfl
private lemma snowball_trans_s_ft : snowballGame.trans .s false true = PMF.pure .top := rfl
private lemma snowball_trans_s_tf : snowballGame.trans .s true false = PMF.pure .top := rfl
private lemma snowball_trans_s_tt : snowballGame.trans .s true true = PMF.pure .bot := rfl
/-- Bernoulli distribution on `Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
noncomputable def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) <| by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

@[simp] lemma boolPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    boolPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by
  simp [boolPMF, PMF.ofFintype_apply]
lemma boolPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolPMF p hp0 hp1 true).toReal = p := by simp [boolPMF_apply, ENNReal.toReal_ofReal hp0]
lemma boolPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolPMF p hp0 hp1 false).toReal = 1 - p := by
  have hp1' : 0 ≤ 1 - p := by linarith
  simp [boolPMF_apply, ENNReal.toReal_ofReal hp1']
lemma expect_boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    expect (boolPMF p hp0 hp1) f = (1 - p) * f false + p * f true := by
  rw [expect_def, tsum_bool, boolPMF_false_toReal, boolPMF_true_toReal]
/-- Action distribution for Max's memoryless $\varepsilon$-optimal strategy in `snowballGame`. -/
noncomputable def snowballEpsAction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (st : SnowballState) : PMF (snowballGame.ActMax st) :=
  match st with | .s => boolPMF ε hε0.le hε1.le | .top => PMF.pure () | .bot => PMF.pure ()
/-- Memoryless strategy for Max in `snowballGame` playing `hide` (`false`) with probability
$1 - \varepsilon$ and `run` (`true`) with probability $\varepsilon$ at state `s`. -/
noncomputable def snowballEpsStrat {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : StrategyMax snowballGame :=
  memorylessMax (snowballEpsAction hε0 hε1)
private lemma playProb_snowballEpsStrat_memorylessMin_reachWithinTarget
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (β : (st : SnowballState) → PMF (snowballGame.ActMin st)) (n : ℕ) :
    let x := (β .s true).toReal
    let a := (1 - ε) * x + ε * (1 - x)
    let q := (1 - ε) * (1 - x)
    playProb snowballGame .s (snowballEpsStrat hε0 hε1) (memorylessMin β)
        (reachWithinTarget snowballGame .top n) = (a / (1 - q)) * (1 - q ^ n) := by
  dsimp only; set x : ℝ := (β .s true).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg; have hx1 : x ≤ 1 := toReal_pmf_le_one (β .s) true
  have hβ_false : (β .s false).toReal = 1 - x := by
    have hsum := snowball_tsum_actMin (β .s); dsimp only [x] at *; linarith
  set a : ℝ := (1 - ε) * x + ε * (1 - x); set q : ℝ := (1 - ε) * (1 - x)
  have h1q : 1 - q = ε + x * (1 - ε) := by dsimp only [q]; ring
  have h1q_pos : 0 < 1 - q := by rw [h1q]; nlinarith
  induction n with
  | zero => rw [playProb_reachWithinSet_zero, ite_eq_right (by decide)]; simp
  | succ m ih =>
    rw [playProb_reachWithinSet_succ_of_not_mem snowballGame (by decide) _ _ m]
    have htop_val : playProb snowballGame .top (snowballEpsStrat hε0 hε1) (memorylessMin β)
        (reachWithinTarget snowballGame .top m) = 1 := by
      cases m with
      | zero => rw [playProb_reachWithinSet_zero]; simp
      | succ k => exact playProb_reachWithinSet_succ_of_mem snowballGame (by simp) _ _ k
    have hbot_val := playProb_reachWithinSet_eq_zero_of_isSink snowballGame
      snowballGame_isSink_bot (Set.mem_singleton_iff.not.mpr (by decide : SnowballState.bot ≠ .top))
      (snowballEpsStrat hε0 hε1) (memorylessMin β) m
    change expect (boolPMF ε hε0.le hε1.le) (fun actA ↦ expect (β .s) (fun actB ↦
      expect (snowballGame.trans .s actA actB) (fun st₁ ↦
        playProb snowballGame st₁ (snowballEpsStrat hε0 hε1) (memorylessMin β)
          (reachWithinTarget snowballGame .top m)))) = _
    rw [expect_boolPMF]
    have hfalse : expect (β .s) (fun actB ↦ expect (snowballGame.trans .s false actB) (fun st₁ ↦
        playProb snowballGame st₁ (snowballEpsStrat hε0 hε1) (memorylessMin β)
          (reachWithinTarget snowballGame .top m))) =
        (1 - x) * ((a / (1 - q)) * (1 - q ^ m)) + x * 1 := by
      rw [snowball_expect_actMin, hβ_false, snowball_trans_s_ff, snowball_trans_s_ft,
        expect_pure, expect_pure, ih, htop_val]
    have htrue : expect (β .s) (fun actB ↦ expect (snowballGame.trans .s true actB) (fun st₁ ↦
        playProb snowballGame st₁ (snowballEpsStrat hε0 hε1) (memorylessMin β)
          (reachWithinTarget snowballGame .top m))) = (1 - x) * 1 + x * 0 := by
      rw [snowball_expect_actMin, hβ_false, snowball_trans_s_tf, snowball_trans_s_tt,
        expect_pure, expect_pure, htop_val, hbot_val]
    rw [hfalse, htrue]; have hne1q : 1 - q ≠ 0 := h1q_pos.ne'
    have hrec : (1 - ε) * ((1 - x) * ((a / (1 - q)) * (1 - q ^ m)) + x * 1) +
        ε * ((1 - x) * 1 + x * 0) = a + q * ((a / (1 - q)) * (1 - q ^ m)) := by
      dsimp only [a, q]; ring
    rw [hrec]; field_simp [hne1q]; rw [pow_succ']; ring
private lemma playProb_snowballEpsStrat_memorylessMin_ge
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (β : (st : SnowballState) → PMF (snowballGame.ActMin st)) :
    1 - ε ≤ playProb snowballGame .s (snowballEpsStrat hε0 hε1) (memorylessMin β)
      (reachTarget snowballGame .top) := by
  set x : ℝ := (β .s true).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg; have hx1 : x ≤ 1 := toReal_pmf_le_one (β .s) true
  set a : ℝ := (1 - ε) * x + ε * (1 - x); set q : ℝ := (1 - ε) * (1 - x)
  have h1q : 1 - q = ε + x * (1 - ε) := by dsimp only [q]; ring
  have h1q_pos : 0 < 1 - q := by rw [h1q]; nlinarith
  have hq0 : 0 ≤ q := mul_nonneg (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ (a / (1 - q)) * (1 - q ^ n))
      Filter.atTop (nhds (a / (1 - q))) := by
    simpa [sub_zero, mul_one] using (tendsto_const_nhds (x := a / (1 - q))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  have htend_play := tendsto_playProb_reachWithinSet snowballGame .s
    (snowballEpsStrat hε0 hε1) (memorylessMin β) {.top}
  simp_rw [playProb_snowballEpsStrat_memorylessMin_reachWithinTarget hε0 hε1 β] at htend_play
  have heq : playProb snowballGame .s (snowballEpsStrat hε0 hε1) (memorylessMin β)
      (reachTarget snowballGame .top) = a / (1 - q) := tendsto_nhds_unique htend_play htend_pow
  rw [heq, le_div_iff₀ h1q_pos]; dsimp only [a]; rw [h1q]
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hsq : 0 ≤ x * ε ^ 2 := by positivity
  nlinarith [hε0, h1ε, hsq]
/-- `snowballEpsStrat` reaches $\top$ from $s$ with probability $\ge 1 - \varepsilon$. -/
theorem playProb_snowballEpsStrat_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : StrategyMin snowballGame) :
    1 - ε ≤ playProb snowballGame .s (snowballEpsStrat hε0 hε1) π
      (reachTarget snowballGame .top) := by
  obtain ⟨π_mem, ⟨β, rfl⟩, hbest⟩ := exists_memoryless_min_bestResponse_reachSet
    snowballGame finite_snowballGame_actMin (snowballEpsAction hε0 hε1) {.top}
  exact (playProb_snowballEpsStrat_memorylessMin_ge hε0 hε1 β).trans (hbest .s π)
theorem hasValue_snowballGame_s : HasValue snowballGame (reachTarget snowballGame .top) .s :=
  hasValue_reachSet snowballGame finite_snowballGame_actMin _ .s
/-- The reachability game value of `snowballGame` from state `s` is `1`. -/
theorem gameVal_snowballGame_s : gameVal snowballGame (reachTarget snowballGame .top) .s = 1 := by
  refine le_antisymm (gameVal_le_one snowballGame (reachTarget snowballGame .top) .s) ?_
  let π₀ : StrategyMin snowballGame := fun _ ↦ PMF.pure (snowballGame.actMin_nonempty _).some
  let _ : Nonempty (StrategyMin snowballGame) := ⟨π₀⟩
  have hbdd_inf : BddAbove (Set.range fun τ : StrategyMax snowballGame ↦
      sInf (Set.range fun π : StrategyMin snowballGame ↦
        playProb snowballGame .s τ π (reachTarget snowballGame .top))) :=
    ⟨1, Set.forall_mem_range.mpr fun τ ↦
      (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦ playProb_nonneg _ _ _ _ _⟩ ⟨π₀, rfl⟩).trans
        (playProb_le_one _ _ _ _ _)⟩
  have happrox : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤
      gameVal snowballGame (reachTarget snowballGame .top) .s := by
    intro n
    have hε0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hε1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π ↦
      playProb_snowballEpsStrat_ge hε0 hε1 π)).trans
      (le_csSup hbdd_inf ⟨snowballEpsStrat hε0 hε1, rfl⟩)
  have htend : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto' htend happrox
private def snowballStayHist (n : ℕ) : History snowballGame :=
  ⟨List.replicate n ⟨.s, false, false⟩, .s⟩
private noncomputable def snowballWaitUntil (n : ℕ) : StrategyMin snowballGame :=
  markovMin fun k st ↦ match st with
    | .s => if k < n then PMF.pure false else PMF.pure true
    | .top => PMF.pure () | .bot => PMF.pure ()
private lemma shiftMin_snowballWaitUntil (n : ℕ) (z : Step snowballGame) :
    shiftMin (snowballWaitUntil (n + 1)) z = snowballWaitUntil n := by
  funext ⟨zs, st⟩; cases st <;> simp [snowballWaitUntil, shiftMin_apply, markovMin_apply]
private lemma expect_pure_bool (b : Bool) (f : Bool → ℝ) : expect (PMF.pure b) f = f b :=
  expect_pure b f
private lemma expect_pure_state (st : SnowballState) (f : SnowballState → ℝ) :
    expect (PMF.pure st) f = f st := expect_pure st f
private lemma playProb_snowball_wait_prefix_reachWithinTarget
    (σ : StrategyMax snowballGame) (n : ℕ)
    (hhide : ∀ k < n, (σ (snowballStayHist k) true).toReal = 0) (m : ℕ) :
    playProb snowballGame .s σ (snowballWaitUntil n)
        (reachWithinTarget snowballGame .top (n + m)) =
      playProb snowballGame .s (fun h ↦ σ ⟨List.replicate n ⟨.s, false, false⟩ ++ h.prefixSteps,
        h.lastState⟩) (snowballWaitUntil 0) (reachWithinTarget snowballGame .top m) := by
  induction n generalizing σ with
  | zero => simp [snowballWaitUntil]
  | succ k ih =>
    have hrew_step : k + 1 + m = (k + m) + 1 := by omega
    rw [hrew_step, playProb_reachWithinSet_succ_of_not_mem snowballGame (by decide) _ _ (k + m)]
    let α₀ : PMF Bool := σ (History.single .s)
    have h0_true : (α₀ true).toReal = 0 := hhide 0 (Nat.zero_lt_succ k)
    have h0_false : (α₀ false).toReal = 1 := by
      have hsum := tsum_toReal_pmf α₀; rw [tsum_bool, h0_true, add_zero] at hsum; exact hsum
    have hwait : snowballWaitUntil (k + 1) (History.single .s) = PMF.pure false := by
      simp only [snowballWaitUntil, markovMin_apply, History.single_def, List.length_nil,
        Nat.zero_lt_succ, ↓reduceIte]; rfl
    rw [hwait]
    change expect α₀ (fun a ↦ expect (PMF.pure (false : Bool)) (fun b ↦
      expect (snowballGame.trans .s a b) (fun s₁ ↦
        playProb snowballGame s₁ (shiftMax σ ⟨.s, a, b⟩)
          (shiftMin (snowballWaitUntil (k + 1)) ⟨.s, a, b⟩)
          (reachWithinTarget snowballGame .top (k + m))))) = _
    rw [expect_def, tsum_bool, expect_pure_bool, expect_pure_bool, snowball_trans_s_ff,
      expect_pure_state, shiftMin_snowballWaitUntil,
      ih (shiftMax σ ⟨.s, false, false⟩) fun j hj ↦ hhide (j + 1) (Nat.succ_lt_succ hj)]
    have heq_hist : (fun h : History snowballGame ↦
          σ ⟨⟨.s, false, false⟩ :: (List.replicate k ⟨.s, false, false⟩ ++ h.prefixSteps),
            h.lastState⟩) =
        fun h : History snowballGame ↦
          σ ⟨List.replicate (k + 1) ⟨.s, false, false⟩ ++ h.prefixSteps, h.lastState⟩ := by
      funext ⟨zs, st⟩; simp [List.replicate_succ]
    simp only [shiftMax_apply, History.consStep_def]; rw [heq_hist, h0_false, h0_true]; ring
private lemma playProb_snowball_alwaysWait_eq_zero
    (σ : StrategyMax snowballGame) (hhide : ∀ k : ℕ, (σ (snowballStayHist k) true).toReal = 0) :
    playProb snowballGame .s σ (memorylessMin fun st ↦
      match st with | .s => PMF.pure false | .top => PMF.pure () | .bot => PMF.pure ())
      (reachTarget snowballGame .top) = 0 := by
  let π_wait : StrategyMin snowballGame := memorylessMin fun st ↦
    match st with | .s => PMF.pure false | .top => PMF.pure () | .bot => PMF.pure ()
  have hn : ∀ n : ℕ,
      playProb snowballGame .s σ π_wait (reachWithinTarget snowballGame .top n) = 0 := by
    intro n; induction n generalizing σ with
    | zero => rw [playProb_reachWithinSet_zero, ite_eq_right (by decide)]
    | succ m ih =>
      rw [playProb_reachWithinSet_succ_of_not_mem snowballGame (by decide) _ _ m]
      let α₀ : PMF Bool := σ (History.single .s)
      have h0_true : (α₀ true).toReal = 0 := hhide 0
      have h0_false : (α₀ false).toReal = 1 := by
        have hsum := tsum_toReal_pmf α₀; rw [tsum_bool, h0_true, add_zero] at hsum; exact hsum
      have hwait : π_wait (History.single .s) = PMF.pure false := rfl
      rw [hwait]
      change expect α₀ (fun a ↦ expect (PMF.pure (false : Bool)) (fun b ↦
        expect (snowballGame.trans .s a b) (fun s₁ ↦
          playProb snowballGame s₁ (shiftMax σ ⟨.s, a, b⟩) (shiftMin π_wait ⟨.s, a, b⟩)
            (reachWithinTarget snowballGame .top m)))) = 0
      have hshift_wait : shiftMin π_wait ⟨.s, false, false⟩ = π_wait := by
        funext ⟨zs, st⟩; cases st <;> rfl
      rw [expect_def, tsum_bool, expect_pure_bool, expect_pure_bool, snowball_trans_s_ff,
        expect_pure_state, hshift_wait, ih (shiftMax σ ⟨.s, false, false⟩) fun k ↦ hhide (k + 1)]
      rw [h0_false, h0_true]; norm_num
  have htend := tendsto_playProb_reachWithinSet snowballGame .s σ π_wait {.top}
  simp_rw [hn] at htend; exact tendsto_nhds_unique htend tendsto_const_nhds
private lemma playProb_snowball_throwAfter_lt_one
    (σ : StrategyMax snowballGame) (n : ℕ)
    (hhide : ∀ k < n, (σ (snowballStayHist k) true).toReal = 0)
    (hrun : 0 < (σ (snowballStayHist n) true).toReal) :
    playProb snowballGame .s σ (snowballWaitUntil n) (reachTarget snowballGame .top) < 1 := by
  set p : ℝ := (σ (snowballStayHist n) true).toReal
  let σ_rem : StrategyMax snowballGame :=
    fun h ↦ σ ⟨List.replicate n ⟨.s, false, false⟩ ++ h.prefixSteps, h.lastState⟩
  let α_rem : PMF Bool := σ_rem (History.single .s)
  have hpt : (α_rem true).toReal = p := by
    simp only [α_rem, σ_rem, History.single_def]
    rw [List.append_nil]; rfl
  have h1p : (α_rem false).toReal = 1 - p := by
    have hsum := tsum_toReal_pmf α_rem; rw [tsum_bool, hpt] at hsum; linarith
  have hstep : ∀ m : ℕ,
      playProb snowballGame .s σ_rem (snowballWaitUntil 0)
        (reachWithinTarget snowballGame .top (m + 1)) ≤ 1 - p := by
    intro m; rw [playProb_reachWithinSet_succ_of_not_mem snowballGame (by decide) _ _ m]
    have hwait : snowballWaitUntil 0 (History.single .s) = PMF.pure true := by
      simp only [snowballWaitUntil, markovMin_apply, History.single_def, List.length_nil,
        lt_self_iff_false, ↓reduceIte]; rfl
    rw [hwait]
    change expect α_rem (fun a ↦ expect (PMF.pure (true : Bool)) (fun b ↦
      expect (snowballGame.trans .s a b) (fun s₁ ↦
        playProb snowballGame s₁ (shiftMax σ_rem ⟨.s, a, b⟩)
          (shiftMin (snowballWaitUntil 0) ⟨.s, a, b⟩)
          (reachWithinTarget snowballGame .top m)))) ≤ 1 - p
    rw [expect_def, tsum_bool, expect_pure_bool, expect_pure_bool, snowball_trans_s_ft,
      snowball_trans_s_tt, expect_pure_state, expect_pure_state,
      playProb_reachWithinSet_eq_zero_of_isSink snowballGame snowballGame_isSink_bot
        (Set.mem_singleton_iff.not.mpr (by decide : SnowballState.bot ≠ .top))]
    have htop1 := playProb_le_one snowballGame .top (shiftMax σ_rem ⟨.s, false, true⟩)
      (shiftMin (snowballWaitUntil 0) ⟨.s, false, true⟩) (reachWithinTarget snowballGame .top m)
    have hp1 : p ≤ 1 := toReal_pmf_le_one (σ (snowballStayHist n)) true; nlinarith
  have htend :=
    (tendsto_playProb_reachWithinSet snowballGame .s σ (snowballWaitUntil n) {.top}).comp
      (Filter.tendsto_add_atTop_nat (n + 1))
  have hlim :
      playProb snowballGame .s σ (snowballWaitUntil n) (reachTarget snowballGame .top) ≤ 1 - p := by
    refine le_of_tendsto' htend fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hm : n + (m + 1) = m + (n + 1) := by omega
    rw [← hm, playProb_snowball_wait_prefix_reachWithinTarget σ n hhide (m + 1)]; exact hstep m
  linarith
/-- **Example 2 (`example:snowball`, `fig:hiderun`, `esparza.tex:505-566`)**: Max has no optimal
strategy (general or memoryless) for reaching $\top$ from $s$ in `snowballGame`. -/
theorem not_exists_isOptimalMax_snowballGame :
    ¬ ∃ σ : StrategyMax snowballGame,
      IsOptimalMax snowballGame (reachTarget snowballGame .top) .s σ := by
  classical
  rintro ⟨σ, hopt⟩; rw [isOptimalMax_iff, gameVal_snowballGame_s] at hopt
  by_cases hex : ∃ k : ℕ, (σ (snowballStayHist k) true).toReal ≠ 0
  · let n := Nat.find hex
    have hhide : ∀ k < n, (σ (snowballStayHist k) true).toReal = 0 := fun k hk ↦
      by_contra fun hne ↦ Nat.find_min hex hk hne
    have hrun : 0 < (σ (snowballStayHist n) true).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (Nat.find_spec hex))
    linarith [playProb_snowball_throwAfter_lt_one σ n hhide hrun, hopt (snowballWaitUntil n)]
  · push Not at hex; linarith [playProb_snowball_alwaysWait_eq_zero σ hex,
      hopt (memorylessMin fun
        | .s => PMF.pure false | .top => PMF.pure () | .bot => PMF.pure ())]
end SnowballExample
section LeakyGamesAndRestriction
universe u v w
variable {S : Type u}
/-- Transition kernel redirecting probability mass `leak s b ∈ [0, 1]` to `bot`. -/
noncomputable def leakToBotTrans (G : ConcurrentGame.{u, v, w} S) (bot : S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    (s : S) (a : G.ActMax s) (b : G.ActMin s) : PMF S := by
  classical
  let ε := leak s b
  refine ⟨fun t ↦
    ENNReal.ofReal ((1 - ε) * (G.trans s a b t).toReal + if t = bot then ε else 0), ?_⟩
  have hε0 : 0 ≤ ε := h0 s b; have h1ε0 : 0 ≤ 1 - ε := by linarith [h1 s b]
  have hsum1 : HasSum (fun t : S ↦ ENNReal.ofReal ((1 - ε) * (G.trans s a b t).toReal))
      (ENNReal.ofReal (1 - ε)) := by
    have hr : HasSum (fun t : S ↦ (1 - ε) * (G.trans s a b t).toReal) (1 - ε) := by
      convert ((summable_toReal_pmf (G.trans s a b)).mul_left (1 - ε)).hasSum using 1
      rw [tsum_mul_left, tsum_toReal_pmf, mul_one]
    have hnn : HasSum (fun t : S ↦ Real.toNNReal ((1 - ε) * (G.trans s a b t).toReal))
        (Real.toNNReal (1 - ε)) := by
      rw [← NNReal.hasSum_coe]; convert hr using 1
      · ext t; exact Real.coe_toNNReal _ (mul_nonneg h1ε0 ENNReal.toReal_nonneg)
      · exact Real.coe_toNNReal _ h1ε0
    simpa only [ENNReal.ofReal] using ENNReal.hasSum_coe.mpr hnn
  have hsingle := hasSum_single bot
    (f := fun t : S ↦ if t = bot then ENNReal.ofReal ε else 0) fun t ht ↦ ite_eq_right ht
  have hsum2 :
      HasSum (fun t : S ↦ ENNReal.ofReal (if t = bot then ε else 0)) (ENNReal.ofReal ε) := by
    convert hsingle using 1; · ext t; split_ifs <;> simp
    · simp
  have hsum_add : HasSum (fun t : S ↦
      ENNReal.ofReal ((1 - ε) * (G.trans s a b t).toReal + if t = bot then ε else 0))
      (ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε) := by
    convert hsum1.add hsum2 using 1; ext t
    exact ENNReal.ofReal_add (mul_nonneg h1ε0 ENNReal.toReal_nonneg)
      (by split_ifs <;> [exact hε0; exact le_rfl])
  rwa [← ENNReal.ofReal_add h1ε0 hε0, sub_add_cancel, ENNReal.ofReal_one] at hsum_add
/-- Make each Min action `b` at `s` leak `leak s b ∈ [0, 1]` to `bot` (`esparza.tex:661-666`). -/
noncomputable def leakToBot (G : ConcurrentGame.{u, v, w} S) (bot : S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1) :
    ConcurrentGame.{u, v, w} S where
  ActMax := G.ActMax; ActMin := G.ActMin
  actMax_nonempty := G.actMax_nonempty; actMin_nonempty := G.actMin_nonempty
  actMax_countable := G.actMax_countable; actMin_countable := G.actMin_countable
  trans := leakToBotTrans G bot leak h0 h1
/-- View a Max strategy of `G` as a Max strategy of `leakToBot G bot leak h0 h1`. -/
def toLeakToBotMax {G : ConcurrentGame.{u, v, w} S} {bot : S}
    {leak : (s : S) → G.ActMin s → ℝ} {h0 : ∀ s b, 0 ≤ leak s b} {h1 : ∀ s b, leak s b ≤ 1}
    (σ : StrategyMax G) : StrategyMax (leakToBot G bot leak h0 h1) :=
  fun h' ↦ σ ⟨h'.prefixSteps.map fun z ↦ ⟨z.state, z.actMax, z.actMin⟩, h'.lastState⟩
/-- View a Min strategy of `G` as a Min strategy of `leakToBot G bot leak h0 h1`. -/
def toLeakToBotMin {G : ConcurrentGame.{u, v, w} S} {bot : S}
    {leak : (s : S) → G.ActMin s → ℝ} {h0 : ∀ s b, 0 ≤ leak s b} {h1 : ∀ s b, leak s b ≤ 1}
    (π : StrategyMin G) : StrategyMin (leakToBot G bot leak h0 h1) :=
  fun h' ↦ π ⟨h'.prefixSteps.map fun z ↦ ⟨z.state, z.actMax, z.actMin⟩, h'.lastState⟩
/-- View a Min strategy of `leakToBot G bot leak h0 h1` as a Min strategy of `G`. -/
def ofLeakToBotMin {G : ConcurrentGame.{u, v, w} S} {bot : S}
    {leak : (s : S) → G.ActMin s → ℝ} {h0 : ∀ s b, 0 ≤ leak s b} {h1 : ∀ s b, leak s b ≤ 1}
    (π' : StrategyMin (leakToBot G bot leak h0 h1)) : StrategyMin G :=
  fun h ↦ π' ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMax, z.actMin⟩, h.lastState⟩
@[simp] lemma toLeakToBotMax_apply {G : ConcurrentGame.{u, v, w} S} {bot : S}
    {leak : (s : S) → G.ActMin s → ℝ} {h0 : ∀ s b, 0 ≤ leak s b} {h1 : ∀ s b, leak s b ≤ 1}
    (σ : StrategyMax G) (h' : History (leakToBot G bot leak h0 h1)) :
    toLeakToBotMax (bot := bot) (h0 := h0) (h1 := h1) σ h' =
      σ ⟨h'.prefixSteps.map fun z ↦ ⟨z.state, z.actMax, z.actMin⟩, h'.lastState⟩ := rfl
@[simp] lemma toLeakToBotMin_apply {G : ConcurrentGame.{u, v, w} S} {bot : S}
    {leak : (s : S) → G.ActMin s → ℝ} {h0 : ∀ s b, 0 ≤ leak s b} {h1 : ∀ s b, leak s b ≤ 1}
    (π : StrategyMin G) (h' : History (leakToBot G bot leak h0 h1)) :
    toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1) π h' =
      π ⟨h'.prefixSteps.map fun z ↦ ⟨z.state, z.actMax, z.actMin⟩, h'.lastState⟩ := rfl
@[simp] lemma ofLeakToBotMin_apply {G : ConcurrentGame.{u, v, w} S} {bot : S}
    {leak : (s : S) → G.ActMin s → ℝ} {h0 : ∀ s b, 0 ≤ leak s b} {h1 : ∀ s b, leak s b ≤ 1}
    (π' : StrategyMin (leakToBot G bot leak h0 h1)) (h : History G) :
    ofLeakToBotMin π' h =
      π' ⟨h.prefixSteps.map fun z ↦ ⟨z.state, z.actMax, z.actMin⟩, h.lastState⟩ := rfl
lemma leakToBot_trans_toReal (G : ConcurrentGame.{u, v, w} S) (bot : S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    (s : S) (a : G.ActMax s) (b : G.ActMin s) (t : S) :
    ((leakToBot G bot leak h0 h1).trans s a b t).toReal =
      (1 - leak s b) * (G.trans s a b t).toReal +
        @ite _ (t = bot) (Classical.propDecidable _) (leak s b) 0 := by
  classical
  have hnn : 0 ≤ (1 - leak s b) * (G.trans s a b t).toReal + if t = bot then leak s b else 0 := by
    refine add_nonneg (mul_nonneg (by linarith [h1 s b]) ENNReal.toReal_nonneg) ?_
    split_ifs <;> [exact h0 s b; exact le_rfl]
  dsimp only [leakToBot, leakToBotTrans]; exact ENNReal.toReal_ofReal hnn
lemma expect_leakToBot_trans (G : ConcurrentGame.{u, v, w} S) (bot : S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    (s : S) (a : G.ActMax s) (b : G.ActMin s) {f : S → ℝ} {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    expect ((leakToBot G bot leak h0 h1).trans s a b) f =
      (1 - leak s b) * expect (G.trans s a b) f + leak s b * f bot := by
  classical
  simp only [expect_def, leakToBot_trans_toReal, add_mul]
  have hs1 : Summable fun t : S ↦ (1 - leak s b) * (G.trans s a b t).toReal * f t := by
    simpa only [mul_assoc] using (summable_expect_of_bdd (G.trans s a b) hf).mul_left (1 - leak s b)
  have heq : (fun t : S ↦ (if t = bot then leak s b else 0) * f t) =
      fun t : S ↦ if t = bot then leak s b * f bot else 0 := by
    ext t; split_ifs with ht <;> simp [ht]
  have hsingle := hasSum_single bot
    (f := fun t : S ↦ if t = bot then leak s b * f bot else 0) fun t ht ↦ ite_eq_right ht
  have hs2 : Summable fun t : S ↦ (if t = bot then leak s b else 0) * f t := by
    rw [heq]; exact hsingle.summable
  rw [hs1.tsum_add hs2]; congr 1
  · simp_rw [mul_assoc, tsum_mul_left]
  · rw [heq]; simp [hsingle.tsum_eq]
lemma leakToBot_isSink_bot (G : ConcurrentGame.{u, v, w} S) {bot : S} (hbot : G.IsSink bot)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1) :
    (leakToBot G bot leak h0 h1).IsSink bot := by
  classical
  intro a b; ext t; dsimp only [leakToBot] at a b
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ t) (PMF.apply_ne_top _ t),
    leakToBot_trans_toReal, hbot a b]
  by_cases ht : t = bot; · subst ht; simp
  · simp [ht, PMF.pure_apply_of_ne bot t ht]
lemma leakToBot_isSink_of_no_leak (G : ConcurrentGame.{u, v, w} S) (bot : S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    {top : S} (htop : G.IsSink top) (hnoleak : ∀ b : G.ActMin top, leak top b = 0) :
    (leakToBot G bot leak h0 h1).IsSink top := by
  classical
  intro a b; ext t; dsimp only [leakToBot] at a b
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ t) (PMF.apply_ne_top _ t),
    leakToBot_trans_toReal, hnoleak b, htop a b]; simp
/-- Leaking probability mass to a losing sink `bot ∉ T` cannot increase finite-horizon
reachability probability of `T`. -/
theorem playProb_leakToBot_reachWithinSet_le (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {bot : S} (hbot : G.IsSink bot) {T : Set S} (hbotT : bot ∉ T)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
        (reachWithinSet (leakToBot G bot leak h0 h1) T n) ≤
      playProb G s σ π (reachWithinSet G T n) := by
  classical
  let G' := leakToBot G bot leak h0 h1
  have hbot' : G'.IsSink bot := leakToBot_isSink_bot G hbot leak h0 h1
  induction n generalizing s σ π with
  | zero => rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ m ih =>
    by_cases hs : s ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem _ hs, playProb_reachWithinSet_succ_of_mem _ hs]
    · rw [playProb_reachWithinSet_succ_of_not_mem _ hs,
        playProb_reachWithinSet_succ_of_not_mem _ hs]
      refine expect_le_of_le (σ (History.single s)) (C := 1)
        (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ fun s₁ ↦ abs_playProb_le_one G' s₁ _ _ _)
        (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ fun s₁ ↦ abs_playProb_le_one G s₁ _ _ _)
        fun a ↦ ?_
      refine expect_le_of_le (π (History.single s)) (C := 1)
        (fun b ↦ abs_expect_le _ fun s₁ ↦ abs_playProb_le_one G' s₁ _ _ _)
        (fun b ↦ abs_expect_le _ fun s₁ ↦ abs_playProb_le_one G s₁ _ _ _) fun b ↦ ?_
      rw [expect_leakToBot_trans G bot leak h0 h1 s a b (C := 1) fun s₁ ↦
        abs_playProb_le_one G' s₁ _ _ _,
        playProb_reachWithinSet_eq_zero_of_isSink G' hbot' hbotT _ _ m, mul_zero, add_zero]
      have hexp_le :
          expect (G.trans s a b) (fun s₁ ↦
            playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
              (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' T m)) ≤
          expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (reachWithinSet G T m)) :=
        expect_le_of_le (G.trans s a b) (C := 1)
          (fun s₁ ↦ abs_playProb_le_one G' s₁ _ _ _) (fun s₁ ↦ abs_playProb_le_one G s₁ _ _ _)
          (fun s₁ ↦ ih s₁ _ _)
      exact (mul_le_mul_of_nonneg_left hexp_le (by linarith [h1 s b])).trans
        (mul_le_of_le_one_left (expect_nonneg _ fun _ ↦ playProb_nonneg _ _ _ _ _)
          (by linarith [h0 s b]))
/-- Leaking probability mass to a losing sink `bot ≠ top` cannot increase unbounded
reachability probability of `top`. -/
theorem playProb_leakToBot_reachTarget_le (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {bot : S} (hbot : G.IsSink bot) {top : S} (hne : bot ≠ top)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) :
    playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
        (reachTarget (leakToBot G bot leak h0 h1) top) ≤
      playProb G s σ π (reachTarget G top) :=
  le_of_tendsto_of_tendsto' (tendsto_playProb_reachWithinSet (leakToBot G bot leak h0 h1) s
    (toLeakToBotMax σ) (toLeakToBotMin π) {top}) (tendsto_playProb_reachWithinSet G s σ π {top})
    fun n ↦ playProb_leakToBot_reachWithinSet_le G hbot
      (Set.mem_singleton_iff.not.mpr hne) leak h0 h1 s σ π n
/-- If at most `δ ≥ 0` leaks at each step, then `n`-step reachability probability decreases by at
most `n * δ`. -/
theorem playProb_leakToBot_reachWithinSet_ge (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (bot : S) (T : Set S)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ s b, leak s b ≤ δ)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb G s σ π (reachWithinSet G T n) - (n : ℝ) * δ ≤
      playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
        (reachWithinSet (leakToBot G bot leak h0 h1) T n) := by
  classical
  let G' := leakToBot G bot leak h0 h1
  induction n generalizing s σ π with
  | zero => rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]; simp
  | succ m ih =>
    by_cases hs : s ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem _ hs, playProb_reachWithinSet_succ_of_mem _ hs]
      have hnonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * δ := by positivity
      linarith
    · rw [playProb_reachWithinSet_succ_of_not_mem _ hs,
        playProb_reachWithinSet_succ_of_not_mem _ hs]
      let α₀ : PMF (G.ActMax s) := σ (History.single s)
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      set c : ℝ := ((m + 1 : ℕ) : ℝ) * δ; have hc0 : 0 ≤ c := by positivity
      change expect α₀ (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b) (fun s₁ ↦
          playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
            (reachWithinSet G T m)))) - c ≤
        expect α₀ (fun a ↦ expect β₀ (fun b ↦ expect (G'.trans s a b) (fun s₁ ↦
          playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
            (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' T m))))
      have hb_all : ∀ a b s₁, |playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
          (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' T m)| ≤ 1 := fun a b s₁ ↦ by
        have hb := abs_playProb_le_one G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
          (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' T m)
        dsimp only [G'] at hb; exact hb
      have hb_sub : ∀ a b s₁, |playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
          (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' T m) - δ| ≤ 1 + δ :=
        fun a b s₁ ↦ (abs_sub _ δ).trans (by rw [abs_of_nonneg hδ0]; linarith [hb_all a b s₁])
      have hcast : c = (m : ℝ) * δ + δ := by dsimp only [c]; push_cast; ring
      rw [hcast, ← sub_sub,
        ← expect_three_sub_const α₀ β₀ (G.trans s) (fun _ _ _ ↦ abs_playProb_le_one _ _ _ _ _)
          ((m : ℝ) * δ),
        ← expect_three_sub_const α₀ β₀ (G.trans s) (M := 1 + (m : ℝ) * δ)
          (fun a b s₁ ↦ (abs_sub _ ((m : ℝ) * δ)).trans (by
            have hm0 : 0 ≤ (m : ℝ) * δ := by positivity
            rw [abs_of_nonneg hm0]
            exact add_le_add_left (abs_playProb_le_one _ _ _ _ _) ((m : ℝ) * δ))) δ]
      refine (expect_three_le α₀ β₀ (G.trans s) (M := 1 + (m : ℝ) * δ + δ)
        (fun a b s₁ ↦ (abs_sub _ δ).trans (by
          have hm0 : 0 ≤ (m : ℝ) * δ := by positivity
          rw [abs_of_nonneg hδ0]
          have h1 := (abs_sub (playProb G s₁ (shiftMax σ ⟨s, a, b⟩)
            (shiftMin π ⟨s, a, b⟩) (reachWithinSet G T m)) ((m : ℝ) * δ)).trans (by
              rw [abs_of_nonneg hm0])
          linarith [abs_playProb_le_one G s₁ (shiftMax σ ⟨s, a, b⟩)
            (shiftMin π ⟨s, a, b⟩) (reachWithinSet G T m)]))
        (fun a b s₁ ↦ (hb_sub a b s₁).trans (by
          have hm0 : 0 ≤ (m : ℝ) * δ := by positivity
          linarith))
        (fun a b s₁ ↦ sub_le_sub_right (ih s₁ _ _) δ)).trans ?_
      refine expect_le_of_le α₀ (C := 1 + δ)
        (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ (hb_sub a b))
        (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ fun s₁ ↦
          (abs_playProb_le_one _ _ _ _ _).trans (by linarith))
        fun a ↦ expect_le_of_le β₀ (C := 1 + δ)
          (fun b ↦ abs_expect_le _ (hb_sub a b))
          (fun b ↦ abs_expect_le _ fun s₁ ↦ (abs_playProb_le_one _ _ _ _ _).trans (by linarith))
          fun b ↦ ?_
      rw [expect_sub_const_right (G.trans s a b) (C := 1) (hb_all a b) δ,
        expect_leakToBot_trans G bot leak h0 h1 s a b (C := 1) fun s₁ ↦
          abs_playProb_le_one _ _ _ _ _]
      set E := expect (G.trans s a b) (fun s₁ ↦
        playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
          (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' T m))
      have hE1 : E ≤ 1 := expect_le_const _ (C := 1) (hb_all a b)
      have hbot_nn := mul_nonneg (h0 s b) (playProb_nonneg G' bot
        (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩)) (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
        (reachWithinSet G' T m))
      have hleak_nn : 0 ≤ leak s b := h0 s b
      nlinarith [hδ s b]
private lemma playProb_reachWithinTarget_sum_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb G s σ π (reachWithinTarget G top n) +
      playProb G s σ π (reachWithinTarget G bot n) ≤ 1 := by
  classical
  induction n generalizing s σ π with
  | zero =>
    rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
    by_cases hs1 : s = top; · subst hs1; simp [hne]
    by_cases hs2 : s = bot; · subst hs2; simp [hs1]
    simp [hs1, hs2]
  | succ m ih =>
    by_cases hs1 : s = top
    · subst hs1; rw [playProb_reachWithinSet_succ_of_mem G (Set.mem_singleton s),
        playProb_reachWithinSet_eq_zero_of_isSink G htop (Set.mem_singleton_iff.not.mpr hne),
        add_zero]
    · by_cases hs2 : s = bot
      · subst hs2; rw [playProb_reachWithinSet_eq_zero_of_isSink G hbot
          (Set.mem_singleton_iff.not.mpr hs1),
          playProb_reachWithinSet_succ_of_mem G (Set.mem_singleton s), zero_add]
      · rw [playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hs1),
          playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hs2)]
        let α₀ : PMF (G.ActMax s) := σ (History.single s)
        let β₀ : PMF (G.ActMin s) := π (History.single s)
        change expect α₀ (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (reachWithinTarget G top m)))) +
          expect α₀ (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (reachWithinTarget G bot m)))) ≤ 1
        rw [expect_three_add α₀ β₀ (G.trans s)
          (fun _ _ _ ↦ abs_playProb_le_one _ _ _ _ _) (fun _ _ _ ↦ abs_playProb_le_one _ _ _ _ _)]
        refine (expect_three_le α₀ β₀ (G.trans s) (M := 2)
          (fun a b s₁ ↦ (abs_add_le _ _).trans (by
            linarith [abs_playProb_le_one G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (reachWithinTarget G top m),
              abs_playProb_le_one G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                (reachWithinTarget G bot m)]))
          (fun _ _ _ ↦ by norm_num) (fun a b s₁ ↦ ih s₁ _ _)).trans_eq ?_
        simp_rw [expect_const]
private lemma one_sub_playProb_leakToBot_reachWithin_pair_le
    (G : ConcurrentGame.{u, v, w} S) [Countable S] {top bot : S}
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    {η : ℝ} (_hη0 : 0 < η) (hη1 : η ≤ 1) (hη : ∀ s, s ≠ top → s ≠ bot → ∀ b, η ≤ leak s b)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    1 - playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
        (reachWithinSet (leakToBot G bot leak h0 h1) {top, bot} n) ≤
      (1 - η) ^ n := by
  classical
  let G' := leakToBot G bot leak h0 h1
  induction n generalizing s σ π with
  | zero => rw [playProb_reachWithinSet_zero]; split_ifs <;> simp
  | succ m ih =>
    by_cases hs : s ∈ ({top, bot} : Set S)
    · rw [playProb_reachWithinSet_succ_of_mem _ hs, sub_self]
      exact pow_nonneg (by linarith) (m + 1)
    · rw [playProb_reachWithinSet_succ_of_not_mem _ hs]
      have hs_top : s ≠ top := fun h ↦ hs (Or.inl h)
      have hs_bot : s ≠ bot := fun h ↦ hs (Or.inr h)
      let α₀ : PMF (G.ActMax s) := σ (History.single s)
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      let trans' : G.ActMax s → G.ActMin s → PMF S := G'.trans s
      change 1 - expect α₀ (fun a ↦ expect β₀ (fun b ↦
        expect (trans' a b) (fun s₁ ↦
          playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
            (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m)))) ≤ _
      rw [expect_three_one_sub α₀ β₀ trans' fun _ _ _ ↦ abs_playProb_le_one _ _ _ _ _]
      refine expect_le_const α₀ (C := (1 - η) ^ (m + 1)) fun a ↦ ?_
      rw [abs_of_nonneg (expect_nonneg _ fun _ ↦ expect_nonneg _ fun _ ↦
        sub_nonneg.mpr (playProb_le_one _ _ _ _ _))]
      refine expect_le_const β₀ (C := (1 - η) ^ (m + 1)) fun b ↦ ?_
      have h1_bdd : ∀ s₁ : S,
          |1 - playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
            (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m)| ≤ 1 := by
        intro s₁; have hp0 := playProb_nonneg G' s₁
          (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩)) (toLeakToBotMin (shiftMin π ⟨s, a, b⟩))
          (reachWithinSet G' {top, bot} m)
        have hp1 := playProb_le_one G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
          (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m)
        rw [abs_sub_le_iff]; constructor <;> linarith
      have hstep_b : expect (trans' a b) (fun s₁ ↦
          1 - playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
            (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m)) = _ :=
        expect_leakToBot_trans G bot leak h0 h1 s a b h1_bdd
      rw [abs_of_nonneg (expect_nonneg _ fun _ ↦ sub_nonneg.mpr (playProb_le_one _ _ _ _ _)),
        hstep_b]
      have hbot_in : bot ∈ ({top, bot} : Set S) := Or.inr rfl
      have hbot_one :
          playProb G' bot (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
            (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m) = 1 := by
        cases m with
        | zero => rw [playProb_reachWithinSet_zero, ite_eq_left hbot_in]
        | succ k => exact playProb_reachWithinSet_succ_of_mem G' hbot_in _ _ k
      rw [hbot_one, sub_self, mul_zero, add_zero]
      have hexp_le :
          expect (G.trans s a b) (fun s₁ ↦
            1 - playProb G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
              (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m)) ≤
            (1 - η) ^ m := by
        refine expect_le_const (G.trans s a b) (C := (1 - η) ^ m) fun s₁ ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (playProb_le_one _ _ _ _ _))]; exact ih s₁ _ _
      have hexp_nn := expect_nonneg (G.trans s a b) fun s₁ ↦
        sub_nonneg.mpr (playProb_le_one G' s₁ (toLeakToBotMax (shiftMax σ ⟨s, a, b⟩))
          (toLeakToBotMin (shiftMin π ⟨s, a, b⟩)) (reachWithinSet G' {top, bot} m))
      have hleak_ge : η ≤ leak s b := hη s hs_top hs_bot b
      rw [pow_succ']; nlinarith [h1 s b]
/-- When `top` and `bot` are distinct sinks (`leak top b = 0`) and every state outside
`{top, bot}` leaks at least `η > 0` to `bot`, `avoidTarget G⁻ bot` and `reachTarget G⁻ top`
have equal probability under every strategy profile. -/
theorem playProb_leakToBot_avoidTarget_eq_reachTarget (G : ConcurrentGame.{u, v, w} S)
    [Countable S] {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (leak : (s : S) → G.ActMin s → ℝ) (h0 : ∀ s b, 0 ≤ leak s b) (h1 : ∀ s b, leak s b ≤ 1)
    (hnoleak_top : ∀ b : G.ActMin top, leak top b = 0)
    (hleak_pos : ∃ η > 0, ∀ s, s ≠ top → s ≠ bot → ∀ b, η ≤ leak s b)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) :
    playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
        (avoidTarget (leakToBot G bot leak h0 h1) bot) =
      playProb (leakToBot G bot leak h0 h1) s (toLeakToBotMax σ) (toLeakToBotMin π)
        (reachTarget (leakToBot G bot leak h0 h1) top) := by
  let G' := leakToBot G bot leak h0 h1
  let σ' := toLeakToBotMax (bot := bot) (h0 := h0) (h1 := h1) σ
  let π' := toLeakToBotMin (bot := bot) (h0 := h0) (h1 := h1) π
  have htop' := leakToBot_isSink_of_no_leak G bot leak h0 h1 htop hnoleak_top
  have hbot' := leakToBot_isSink_bot G hbot leak h0 h1
  obtain ⟨η, hη_pos, hη⟩ := hleak_pos; set η' := min η 1
  have hη'0 : 0 < η' := lt_min hη_pos zero_lt_one; have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη' : ∀ s, s ≠ top → s ≠ bot → ∀ b, η' ≤ leak s b :=
    fun s hs1 hs2 b ↦ (min_le_left _ _).trans (hη s hs1 hs2 b)
  have htend_sum := (tendsto_playProb_reachWithinSet G' s σ' π' {top}).add
    (tendsto_playProb_reachWithinSet G' s σ' π' {bot})
  have hsum_le :
      playProb G' s σ' π' (reachTarget G' top) + playProb G' s σ' π' (reachTarget G' bot) ≤ 1 :=
    le_of_tendsto' htend_sum fun n ↦
      playProb_reachWithinTarget_sum_le_one G' htop' hbot' hne s σ' π' n
  have hsum_ge :
      1 ≤ playProb G' s σ' π' (reachTarget G' top) + playProb G' s σ' π' (reachTarget G' bot) := by
    have hlow_n : ∀ n : ℕ, 1 - (1 - η') ^ n ≤
        playProb G' s σ' π' (reachWithinTarget G' top n) +
          playProb G' s σ' π' (reachWithinTarget G' bot n) := by
      intro n
      have hunion : reachWithinSet G' {top, bot} n ⊆
          reachWithinTarget G' top n ∪ reachWithinTarget G' bot n := by
        rintro ω ⟨k, hk, h1m | h2m⟩
        · exact Or.inl ⟨k, hk, h1m⟩
        · exact Or.inr ⟨k, hk, h2m⟩
      have hm := (MeasureTheory.measure_mono hunion).trans
        (MeasureTheory.measure_union_le (μ := playMeasure G' s σ' π')
          (reachWithinTarget G' top n) (reachWithinTarget G' bot n))
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨MeasureTheory.measure_ne_top _ _, MeasureTheory.measure_ne_top _ _⟩) hm
      rw [ENNReal.toReal_add
        (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)] at hto
      change playProb G' s σ' π' (reachWithinSet G' {top, bot} n) ≤
        playProb G' s σ' π' (reachWithinTarget G' top n) +
          playProb G' s σ' π' (reachWithinTarget G' bot n) at hto
      have h1n := one_sub_playProb_leakToBot_reachWithin_pair_le G leak h0 h1 hη'0 hη'1 hη' s σ π n
      exact (sub_le_comm.mp h1n).trans hto
    have ht_lhs : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 - η') ^ n) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - η') (by linarith) (by linarith))
    exact le_of_tendsto_of_tendsto' ht_lhs htend_sum hlow_n
  rw [avoidTarget_def, avoidSet_def,
    playProb_compl G' s σ' π' (measurableSet_reachSet G' {bot})]; linarith
/-- Restrict Max's available action sets in `G` to a nonempty subset `sub s ⊆ G.ActMax s`. -/
def restrictActMax (G : ConcurrentGame.{u, v, w} S)
    (sub : (s : S) → Set (G.ActMax s)) (hne : ∀ s, (sub s).Nonempty) :
    ConcurrentGame.{u, v, w} S where
  ActMax s := sub s; ActMin := G.ActMin
  actMax_nonempty s := ⟨⟨(hne s).some, (hne s).some_mem⟩⟩; actMin_nonempty := G.actMin_nonempty
  actMax_countable _ := inferInstance; actMin_countable := G.actMin_countable
  trans s a b := G.trans s a.1 b
lemma restrictActMax_isSink (G : ConcurrentGame.{u, v, w} S)
    (sub : (s : S) → Set (G.ActMax s)) (hne : ∀ s, (sub s).Nonempty)
    {s : S} (hs : G.IsSink s) : (restrictActMax G sub hne).IsSink s := fun a b ↦ hs a.1 b
/-- Lift a state-indexed action family on `sub s` to `G.ActMax s`. -/
noncomputable def liftActionMax {G : ConcurrentGame.{u, v, w} S}
    {sub : (s : S) → Set (G.ActMax s)} (α' : (s : S) → PMF (sub s)) (s : S) : PMF (G.ActMax s) :=
  (α' s).map Subtype.val
@[simp] lemma liftActionMax_apply {G : ConcurrentGame.{u, v, w} S}
    {sub : (s : S) → Set (G.ActMax s)} (α' : (s : S) → PMF (sub s)) (s : S) :
    liftActionMax α' s = (α' s).map Subtype.val := rfl
/-- Embed a step of `restrictActMax G sub hne` into `Step G`. -/
def liftStep {G : ConcurrentGame.{u, v, w} S} {sub : (s : S) → Set (G.ActMax s)}
    {hne : ∀ s, (sub s).Nonempty} (z' : Step (restrictActMax G sub hne)) : Step G :=
  ⟨z'.state, z'.actMax.1, z'.actMin⟩
/-- Embed a history of `restrictActMax G sub hne` into `History G`. -/
def liftHistory {G : ConcurrentGame.{u, v, w} S} {sub : (s : S) → Set (G.ActMax s)}
    {hne : ∀ s, (sub s).Nonempty} (h' : History (restrictActMax G sub hne)) : History G :=
  ⟨h'.prefixSteps.map liftStep, h'.lastState⟩
/-- Restrict a Min strategy in `G` to `restrictActMax G sub hne`. -/
def restrictStrategyMin {G : ConcurrentGame.{u, v, w} S} {sub : (s : S) → Set (G.ActMax s)}
    {hne : ∀ s, (sub s).Nonempty} (π : StrategyMin G) : StrategyMin (restrictActMax G sub hne) :=
  fun h' ↦ π (liftHistory h')
private lemma playProb_restrictActMax_memoryless_reachWithinSet
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (sub : (s : S) → Set (G.ActMax s))
    (hne : ∀ s, (sub s).Nonempty) (α' : (s : S) → PMF (sub s)) (π : StrategyMin G)
    (T : Set S) (s : S) (n : ℕ) :
    playProb (restrictActMax G sub hne) s (memorylessMax α') (restrictStrategyMin π)
        (reachWithinSet (restrictActMax G sub hne) T n) =
      playProb G s (memorylessMax (liftActionMax α')) π (reachWithinSet G T n) := by
  classical
  induction n generalizing s π with
  | zero => rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ m ih =>
    by_cases hs : s ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem _ hs, playProb_reachWithinSet_succ_of_mem _ hs]
    · rw [playProb_reachWithinSet_succ_of_not_mem _ hs,
        playProb_reachWithinSet_succ_of_not_mem _ hs]
      dsimp only [restrictActMax, restrictStrategyMin, liftHistory, liftStep]
      simp only [memorylessMax_apply, History.single_def]
      rw [liftActionMax, expect_map (α' s) Subtype.val (C := 1) fun a ↦
        abs_expect_le _ fun b ↦ abs_expect_le _ fun s₁ ↦ abs_playProb_le_one _ _ _ _ _]
      refine tsum_congr fun a' ↦ congrArg _ (tsum_congr fun b ↦ congrArg _ (tsum_congr fun s₁ ↦ ?_))
      dsimp only; congr 1; exact ih (shiftMin π ⟨s, a'.1, b⟩) s₁
/-- Lifting a memoryless Max strategy from `restrictActMax G sub hne` to `G` preserves reachability
probabilities against any Min strategy `π : StrategyMin G`. -/
theorem playProb_restrictActMax_memoryless_reachSet
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (sub : (s : S) → Set (G.ActMax s))
    (hne : ∀ s, (sub s).Nonempty) (α' : (s : S) → PMF (sub s)) (π : StrategyMin G)
    (T : Set S) (s : S) :
    playProb (restrictActMax G sub hne) s (memorylessMax α') (restrictStrategyMin π)
        (reachSet (restrictActMax G sub hne) T) =
      playProb G s (memorylessMax (liftActionMax α')) π (reachSet G T) := by
  have h1 := tendsto_playProb_reachWithinSet (restrictActMax G sub hne) s (memorylessMax α')
    (restrictStrategyMin π) T
  have h2 := tendsto_playProb_reachWithinSet G s (memorylessMax (liftActionMax α')) π T
  simp_rw [playProb_restrictActMax_memoryless_reachWithinSet G sub hne α' π T] at h1
  exact tendsto_nhds_unique h1 h2
/-- Restrict a `PMF α` whose support is contained in `U : Set α` to `PMF U`. -/
noncomputable def restrictPMFToSet {α : Type*} {U : Set α}
    (μ : PMF α) (hμ : μ.support ⊆ U) : PMF U := by
  classical
  refine ⟨fun x : U ↦ μ x.1, ?_⟩
  have htsum_eq : (∑' x : U, μ x.1) = ∑' a : α, μ a := by
    rw [tsum_subtype U (fun a ↦ μ a)]; refine tsum_congr fun a ↦ ?_
    by_cases ha : a ∈ U; · simp [ha]
    have h0 : μ a = 0 := by_contra fun hne ↦ ha (hμ ((μ.mem_support_iff a).mpr hne))
    simp [ha, h0]
  have hs : HasSum (fun x : U ↦ μ x.1) (∑' x : U, μ x.1) := CompleteLattice.summable.hasSum
  rwa [htsum_eq, μ.tsum_coe] at hs
private lemma expect_restrictPMFToSet_congr {α : Type*} {U : Set α}
    (μ : PMF α) (hμ : μ.support ⊆ U) (g : U → ℝ) (f : α → ℝ)
    (hgf : ∀ (a : α) (ha : a ∈ U), g ⟨a, ha⟩ = f a) :
    expect (restrictPMFToSet μ hμ) g = expect μ f := by
  classical
  change (∑' x : U, (μ x.1).toReal * g x) = ∑' a : α, (μ a).toReal * f a
  rw [tsum_congr (fun x : U ↦ by rw [hgf x.1 x.2]), tsum_subtype U (fun a ↦ (μ a).toReal * f a)]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ U; · simp [ha]
  have h0 : μ a = 0 := by_contra fun hne ↦ ha (hμ ((μ.mem_support_iff a).mpr hne))
  simp [ha, h0]
/-- Predicate asserting that `σ` only takes actions in `sub` along histories inside `sub`. -/
def SupportedInSubMax {G : ConcurrentGame.{u, v, w} S}
    (sub : (s : S) → Set (G.ActMax s)) (σ : StrategyMax G) : Prop :=
  ∀ h : History G, (∀ z ∈ h.prefixSteps, z.actMax ∈ sub z.state) → (σ h).support ⊆ sub h.lastState
/-- Restrict a Max strategy supported in `sub` to `restrictActMax G sub hne`. -/
noncomputable def restrictStrategyMax {G : ConcurrentGame.{u, v, w} S}
    {sub : (s : S) → Set (G.ActMax s)} {hne : ∀ s, (sub s).Nonempty}
    {σ : StrategyMax G} (hσ : SupportedInSubMax sub σ) : StrategyMax (restrictActMax G sub hne) :=
  fun h' ↦ restrictPMFToSet (σ (liftHistory h')) (hσ (liftHistory h') fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨z', _, rfl⟩; exact z'.actMax.2)
/-- Lift a Min strategy of `restrictActMax G sub hne` to `G`. -/
noncomputable def liftStrategyMin {G : ConcurrentGame.{u, v, w} S}
    {sub : (s : S) → Set (G.ActMax s)} {hne : ∀ s, (sub s).Nonempty}
    (π' : StrategyMin (restrictActMax G sub hne)) : StrategyMin G
  | ⟨zs, s⟩ => by
    classical
    exact if hz : ∀ z ∈ zs, z.actMax ∈ sub z.state then
      π' ⟨zs.attach.map fun ⟨z, hmem⟩ ↦
        ⟨z.state, (⟨z.actMax, hz z hmem⟩ : (restrictActMax G sub hne).ActMax z.state), z.actMin⟩, s⟩
    else PMF.pure (G.actMin_nonempty s).some
lemma playProb_restrictActMax_supported_reachWithinSet
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (sub : (s : S) → Set (G.ActMax s))
    (hne : ∀ s, (sub s).Nonempty) {σ : StrategyMax G} (hσ : SupportedInSubMax sub σ)
    (π' : StrategyMin (restrictActMax G sub hne)) (T : Set S) (s : S) (n : ℕ) :
    playProb (restrictActMax G sub hne) s (restrictStrategyMax hσ) π'
        (reachWithinSet (restrictActMax G sub hne) T n) =
      playProb G s σ (liftStrategyMin π') (reachWithinSet G T n) := by
  classical
  induction n generalizing s σ π' with
  | zero => rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ m ih =>
    by_cases hs : s ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem _ hs, playProb_reachWithinSet_succ_of_mem _ hs]
    · rw [playProb_reachWithinSet_succ_of_not_mem _ hs,
        playProb_reachWithinSet_succ_of_not_mem _ hs]
      have hπ_single : liftStrategyMin (hne := hne) π' (History.single s) =
          π' (History.single s) := by
        dsimp only [liftStrategyMin]; simp only [History.single_def]; split_ifs with hz; · rfl
        exfalso; exact hz (by simp)
      rw [hπ_single]
      let h_sub : (restrictStrategyMax (hne := hne) hσ) (History.single s) =
          restrictPMFToSet (σ (History.single s)) (hσ (History.single s) (by simp)) := rfl
      change expect ((restrictStrategyMax (hne := hne) hσ) (History.single s)) (fun a' ↦
          expect (π' (History.single s)) (fun b ↦ expect (G.trans s a'.1 b) (fun s₁ ↦
            playProb (restrictActMax G sub hne) s₁
              (shiftMax (restrictStrategyMax hσ) ⟨s, a', b⟩) (shiftMin π' ⟨s, a', b⟩)
              (reachWithinSet (restrictActMax G sub hne) T m)))) =
        expect (σ (History.single s)) (fun a ↦
          expect (π' (History.single s)) (fun b ↦ expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin (liftStrategyMin π') ⟨s, a, b⟩)
              (reachWithinSet G T m))))
      rw [h_sub]
      refine expect_restrictPMFToSet_congr (α := G.ActMax s) (U := sub s) _ _ _ _ fun a ha_sub ↦ ?_
      refine tsum_congr fun (b : G.ActMin s) ↦ congrArg _ (tsum_congr fun s₁ ↦ ?_)
      dsimp only; congr 1
      have hσ_shift : SupportedInSubMax sub (shiftMax σ ⟨s, a, b⟩) := by
        intro h hz; refine hσ (History.consStep ⟨s, a, b⟩ h) fun z hz' ↦ ?_
        rw [History.consStep_def] at hz'
        rcases List.mem_cons.mp hz' with rfl | hmem; · exact ha_sub
        exact hz z hmem
      have hπ_shift : shiftMin (liftStrategyMin (hne := hne) π') ⟨s, a, b⟩ =
          liftStrategyMin (shiftMin π' ⟨s, ⟨a, ha_sub⟩, b⟩) := by
        funext ⟨zs, st⟩
        rw [shiftMin_apply]; dsimp only [liftStrategyMin]; simp only [History.consStep_def]
        by_cases hz₁ : ∀ z ∈ (⟨s, a, b⟩ :: zs : List (Step G)), z.actMax ∈ sub z.state
        · have hz₂ : ∀ z ∈ zs, z.actMax ∈ sub z.state :=
            fun z hm ↦ hz₁ z (List.mem_cons_of_mem _ hm)
          have hR : (if hz : ∀ z ∈ zs, z.actMax ∈ sub z.state then
              π' ⟨⟨s, ⟨a, ha_sub⟩, b⟩ :: zs.attach.map fun x ↦
                ⟨x.1.state, ⟨x.1.actMax, hz x.1 x.2⟩, x.1.actMin⟩, st⟩
            else PMF.pure (G.actMin_nonempty st).some) =
              π' ⟨⟨s, ⟨a, ha_sub⟩, b⟩ :: zs.attach.map fun x ↦
                ⟨x.1.state, ⟨x.1.actMax, hz₂ x.1 x.2⟩, x.1.actMin⟩, st⟩ := dite_eq_left hz₂
          let mkStep (z : Step G) (hz : z.actMax ∈ sub z.state) :
              Step (restrictActMax G sub hne) := ⟨z.state, ⟨z.actMax, hz⟩, z.actMin⟩
          have hps :
              ((⟨s, a, b⟩ :: zs : List (Step G)).attach.map fun x ↦ mkStep x.1 (hz₁ x.1 x.2)) =
              mkStep ⟨s, a, b⟩ ha_sub :: zs.attach.map fun x ↦ mkStep x.1 (hz₂ x.1 x.2) := by
            dsimp only [List.attach, List.attachWith, List.pmap]
            rw [List.map_cons, List.map_pmap, List.map_pmap]
            exact congrArg (List.cons _) (List.pmap_congr_left (l := zs) fun _ _ _ _ ↦ rfl)
          have hmid :
              π' ⟨(⟨s, a, b⟩ :: zs : List (Step G)).attach.map
                (fun x ↦ mkStep x.1 (hz₁ x.1 x.2)), st⟩ =
              π' ⟨mkStep ⟨s, a, b⟩ ha_sub :: zs.attach.map
                (fun x ↦ mkStep x.1 (hz₂ x.1 x.2)), st⟩ := by rw [hps]
          exact ((dite_eq_left hz₁).trans hmid).trans hR.symm
        · have hz₂ : ¬ ∀ z ∈ zs, z.actMax ∈ sub z.state := fun h2 ↦ hz₁ fun z hm ↦
            (List.mem_cons.mp hm).elim (fun h_eq ↦ h_eq ▸ ha_sub) (fun hm' ↦ h2 z hm')
          have hR : (if hz : ∀ z ∈ zs, z.actMax ∈ sub z.state then
              π' ⟨⟨s, ⟨a, ha_sub⟩, b⟩ :: zs.attach.map fun x ↦
                ⟨x.1.state, ⟨x.1.actMax, hz x.1 x.2⟩, x.1.actMin⟩, st⟩
            else PMF.pure (G.actMin_nonempty st).some) =
              PMF.pure (G.actMin_nonempty st).some := dite_eq_right hz₂
          exact (dite_eq_right hz₁).trans hR.symm
      have hshift_eq : shiftMax (restrictStrategyMax (hne := hne) hσ) ⟨s, ⟨a, ha_sub⟩, b⟩ =
          restrictStrategyMax (hne := hne) hσ_shift := by funext h'; ext x; rfl
      rw [hπ_shift, hshift_eq]; exact ih hσ_shift (shiftMin π' ⟨s, ⟨a, ha_sub⟩, b⟩) s₁
end LeakyGamesAndRestriction

section EpsOptimalReachability
universe u v w
variable {S : Type u}
private lemma exists_finite_support_oneStep_approx
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top : S} {δ : ℝ} (hδ : 0 < δ) (i : ℕ) (s : S) :
    ∃ α : PMF (G.ActMax s), α.support.Finite ∧ (s ≠ top → ∀ β : PMF (G.ActMin s),
      gameVal G (reachWithinTarget G top (i + 1)) s - δ ≤
        expect (G.mixedTrans s α β) (gameVal G (reachWithinTarget G top i))) := by
  classical
  by_cases hs : s = top
  · refine ⟨PMF.pure (G.actMax_nonempty s).some, ?_, fun hne ↦ (hne hs).elim⟩; simp
  · have hfin : ∀ s' : S, Finite (G.ActMax s') ∨ Finite (G.ActMin s') :=
      fun s' ↦ Or.inr (hfinMin s')
    let vi : S → ℝ := gameVal G (reachWithinTarget G top i)
    have hvi_bdd : ∀ s' : S, |vi s'| ≤ 1 := fun s' ↦
      abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G {top} i s'],
        gameVal_reachWithinSet_le_one G {top} i s'⟩
    let K : G.ActMax s → G.ActMin s → ℝ := fun a b ↦ expect (G.trans s a b) vi
    have hK_bdd : ∀ a b, |K a b| ≤ 1 := fun a b ↦ abs_expect_le (G.trans s a b) hvi_bdd
    have hbell := gameVal_reachWithinSet_succ_of_not_mem G hfin
      (Set.mem_singleton_iff.not.mpr hs) i
    change gameVal G (reachWithinTarget G top (i + 1)) s =
      ⨆ α, ⨅ β, expect (G.mixedTrans s α β) vi at hbell
    simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ _ hvi_bdd] at hbell
    obtain ⟨_, ⟨α₀, rfl⟩, hα₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (hbell ▸ sub_lt_self (gameVal G (reachWithinTarget G top (i + 1)) s) (half_pos hδ))
    obtain ⟨α, hα_supp, hα_approx⟩ := exists_finite_support_pmf_approx α₀ K hK_bdd (half_pos hδ)
    refine ⟨α, hα_supp, fun _ β ↦ ?_⟩; rw [hbell]
    have h1 : (⨆ α, ⨅ β, mixedPayoff (fun a b ↦ expect (G.trans s a b) vi) α β) - δ / 2 ≤
        mixedPayoff K α₀ β :=
      hα₀.le.trans (csInf_le (bddBelow_mixedPayoff K hK_bdd α₀) ⟨β, rfl⟩)
    have h2 := (abs_le.mp (hα_approx β)).1
    rw [expect_mixedTrans_eq_mixedPayoff G s α β hvi_bdd]; linarith
private def reachApproxMarkov (G : ConcurrentGame.{u, v, w} S)
    (α : ℕ → (s : S) → PMF (G.ActMax s)) (k : ℕ) : StrategyMax G :=
  markovMax fun j s ↦ α (k - 1 - j) s
private lemma shiftMax_reachApproxMarkov (G : ConcurrentGame.{u, v, w} S)
    (α : ℕ → (s : S) → PMF (G.ActMax s)) (k : ℕ) (z : Step G) :
    shiftMax (reachApproxMarkov G α (k + 1)) z = reachApproxMarkov G α k := by
  funext ⟨zs, s⟩
  simp only [reachApproxMarkov, shiftMax_apply, markovMax_apply, History.consStep_def,
    List.length_cons]
  congr 1; omega
private lemma playProb_reachApproxMarkov_ge
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (α : ℕ → (s : S) → PMF (G.ActMax s))
    {top : S} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hα : ∀ (i : ℕ) {s : S}, s ≠ top → ∀ β : PMF (G.ActMin s),
      gameVal G (reachWithinTarget G top (i + 1)) s - δ ≤
        expect (G.mixedTrans s (α i s) β) (gameVal G (reachWithinTarget G top i)))
    (k : ℕ) (s : S) (π : StrategyMin G) :
    gameVal G (reachWithinTarget G top k) s - (k : ℝ) * δ ≤
      playProb G s (reachApproxMarkov G α k) π (reachWithinTarget G top k) := by
  classical
  induction k generalizing s π with
  | zero => rw [gameVal_reachWithinSet_zero, playProb_reachWithinSet_zero]; simp
  | succ m ih =>
    by_cases hs : s = top
    · subst hs
      rw [gameVal_reachWithinSet_succ_of_mem G (Set.mem_singleton s),
        playProb_reachWithinSet_succ_of_mem G (Set.mem_singleton s)]
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * δ := by positivity
      linarith
    · rw [playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hs)]
      simp_rw [shiftMax_reachApproxMarkov]
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      have hsingle : reachApproxMarkov G α (m + 1) (History.single s) = α m s := by
        simp [reachApproxMarkov, markovMax_apply]
      change gameVal G (reachWithinTarget G top (m + 1)) s - ((m + 1 : ℕ) : ℝ) * δ ≤
        expect (reachApproxMarkov G α (m + 1) (History.single s)) (fun a ↦
          expect β₀ (fun b ↦ expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (reachApproxMarkov G α m) (shiftMin π ⟨s, a, b⟩)
              (reachWithinTarget G top m))))
      rw [hsingle]
      let vm : S → ℝ := gameVal G (reachWithinTarget G top m)
      have hvm_bdd : ∀ s' : S, |vm s'| ≤ 1 := fun s' ↦
        abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G {top} m s'],
          gameVal_reachWithinSet_le_one G {top} m s'⟩
      have hmδ : 0 ≤ (m : ℝ) * δ := by positivity
      have hstep : expect (G.mixedTrans s (α m s) β₀) vm - (m : ℝ) * δ ≤
          expect (α m s) (fun a ↦ expect β₀ (fun b ↦ expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (reachApproxMarkov G α m) (shiftMin π ⟨s, a, b⟩)
              (reachWithinTarget G top m)))) := by
        rw [G.expect_mixedTrans_eq s (α m s) β₀ hvm_bdd,
          ← expect_three_sub_const (α m s) β₀ (G.trans s) (fun _ _ s₁ ↦ hvm_bdd s₁) ((m : ℝ) * δ)]
        exact expect_three_le (α m s) β₀ (G.trans s) (M := 1 + (m : ℝ) * δ)
          (fun _ _ s₁ ↦ (abs_sub _ _).trans (by rw [abs_of_nonneg hmδ]; linarith [hvm_bdd s₁]))
          (fun _ _ _ ↦ (abs_playProb_le_one _ _ _ _ _).trans (by linarith))
          (fun a b s₁ ↦ ih s₁ (shiftMin π ⟨s, a, b⟩))
      dsimp only [vm] at hstep; have hαm := sub_le_sub_right (hα m hs β₀) ((m : ℝ) * δ)
      have hcast : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
      rw [hcast, sub_add_eq_sub_sub]
      exact ((sub_right_comm _ δ ((m : ℝ) * δ)) ▸ hαm).trans hstep
/-- **Proposition 2 (`proposition:reach-eps`, `esparza.tex:570-722`)**: Suppose Min's action sets
are finite. Then for every $\varepsilon > 0$ and every finite set of initial states
$S_0 \subseteq S$, Max has a memoryless strategy $\sigma$ that is $\varepsilon$-optimal for
$\mathrm{Reach}(\top)$ from all $s_0 \in S_0$ and whose support at every state $s \in S$ is
finite. -/
theorem exists_memoryless_finiteSupport_isEpsOptimalMax_reachTarget
    (G : ConcurrentGame.{u, v, w} S) [Countable S] (hfinMin : ∀ s : S, Finite (G.ActMin s))
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    {ε : ℝ} (hε : 0 < ε) (S₀ : Finset S) :
    ∃ σ : StrategyMax G, IsMemorylessMax σ ∧ (∀ s : S, (σ (History.single s)).support.Finite) ∧
      ∀ s₀ ∈ S₀, IsEpsOptimalMax G (reachTarget G top) s₀ ε σ := by
  classical
  set ε' : ℝ := min 1 ε; have hε'0 : 0 < ε' := lt_min zero_lt_one hε
  have hε'1 : ε' ≤ 1 := min_le_left _ _; have hε'_le : ε' ≤ ε := min_le_right _ _
  set ε₁ : ℝ := ε' / 3; set ε₂ : ℝ := ε' / 3; set ε₃ : ℝ := ε' / 3
  have hε₁ : 0 < ε₁ := div_pos hε'0 (by norm_num); have hε₂ : 0 < ε₂ := div_pos hε'0 (by norm_num)
  have hε₃ : 0 < ε₃ := div_pos hε'0 (by norm_num)
  have hε_sum : ε₁ + ε₂ + ε₃ ≤ ε := by dsimp only [ε₁, ε₂, ε₃]; linarith
  have hev_all : ∀ᶠ k in Filter.atTop, ∀ s₀ ∈ S₀,
      gameVal G (reachTarget G top) s₀ - ε₁ < gameVal G (reachWithinTarget G top k) s₀ := by
    rw [Filter.eventually_all_finset S₀]; intro s₀ _
    have htend := tendsto_gameVal_reachWithinSet G {top} s₀
    rw [← gameVal_reachSet_eq_horizonLimitVal G hfinMin {top} s₀] at htend
    exact htend.eventually (lt_mem_nhds (sub_lt_self _ hε₁))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
  set n : ℕ := max N 1
  have hn_ge_N : N ≤ n := le_max_left N 1; have hn_pos_nat : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  set δ₂ : ℝ := ε₂ / (n : ℝ); have hδ₂ : 0 < δ₂ := div_pos hε₂ hn_pos
  have hex_α := fun i s ↦ exists_finite_support_oneStep_approx G (top := top) hfinMin hδ₂ i s
  let α : ℕ → (s : S) → PMF (G.ActMax s) := fun i s ↦ (hex_α i s).choose
  let σₙ : StrategyMax G := reachApproxMarkov G α n
  have hσₙ_approx : ∀ (s : S) (π : StrategyMin G),
      gameVal G (reachWithinTarget G top n) s - ε₂ ≤
        playProb G s σₙ π (reachWithinTarget G top n) := fun s π ↦ by
    have h1 := playProb_reachApproxMarkov_ge G α hδ₂.le
      (fun i {s'} hs' β ↦ (hex_α i s').choose_spec.2 hs' β) n s π
    have hnδ : (n : ℝ) * δ₂ = ε₂ := mul_div_cancel₀ ε₂ hn_pos.ne'; linarith
  let sub : (s : S) → Set (G.ActMax s) := fun s ↦ ⋃ i ∈ Finset.range (n + 1), (α i s).support
  have hsub_fin : ∀ s : S, (sub s).Finite := fun s ↦
    (Finset.range (n + 1)).finite_toSet.biUnion fun i _ ↦ (hex_α i s).choose_spec.1
  have hsub_ne : ∀ s : S, (sub s).Nonempty := fun s ↦ by
    obtain ⟨a₀, ha₀⟩ := (α 0 s).support_nonempty
    exact ⟨a₀, Set.mem_biUnion (Finset.mem_range.mpr (Nat.zero_lt_succ n)) ha₀⟩
  have hσₙ_supp : SupportedInSubMax sub σₙ := fun h _ a ha ↦
    Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ha
  set δ₃ : ℝ := ε₃ / (n : ℝ); have hδ₃0 : 0 ≤ δ₃ := by positivity
  have hδ₃1 : δ₃ ≤ 1 := by
    dsimp only [δ₃, ε₃]; linarith [div_le_self (show 0 ≤ ε' / 3 by linarith) hn_ge_one]
  let Gsub := restrictActMax G sub hsub_ne
  let leak : (s : S) → Gsub.ActMin s → ℝ := fun s _ ↦ if s = top then 0 else δ₃
  have hleak0 : ∀ s b, 0 ≤ leak s b := fun s _ ↦ by dsimp only [leak]; split_ifs <;> linarith
  have hleak1 : ∀ s b, leak s b ≤ 1 := fun s _ ↦ by dsimp only [leak]; split_ifs <;> linarith
  let G' := leakToBot Gsub bot leak hleak0 hleak1
  have hfinMax_sub : ∀ s : S, Finite (G'.ActMax s) := fun s ↦ (hsub_fin s).to_subtype
  have htop_sub := restrictActMax_isSink G sub hsub_ne htop
  have hbot_sub := restrictActMax_isSink G sub hsub_ne hbot
  have hleak_top : ∀ b : Gsub.ActMin top, leak top b = 0 := fun _ ↦ ite_eq_left rfl
  have hleak_pos : ∃ η > 0, ∀ s, s ≠ top → s ≠ bot → ∀ b, η ≤ leak s b :=
    ⟨δ₃, div_pos hε₃ hn_pos, fun s' hs' _ _ ↦ (ite_eq_right hs').ge⟩
  have hval_sub : ∀ s : S,
      gameVal G (reachWithinTarget G top n) s - ε₂ - ε₃ ≤ gameVal G' (avoidTarget G' bot) s := by
    intro s; let σₙ_sub : StrategyMax Gsub := restrictStrategyMax (hne := hsub_ne) hσₙ_supp
    let σₙ' : StrategyMax G' := toLeakToBotMax σₙ_sub
    let hπ₀ : StrategyMin G' := fun h ↦ PMF.pure (G'.actMin_nonempty h.lastState).some
    let _ : Nonempty (StrategyMin G') := ⟨hπ₀⟩
    have hbdd_inf : BddAbove (Set.range fun τ : StrategyMax G' ↦
        sInf (Set.range fun π' : StrategyMin G' ↦ playProb G' s τ π' (avoidTarget G' bot))) :=
      ⟨1, Set.forall_mem_range.mpr fun τ ↦ (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦
        playProb_nonneg _ _ _ _ _⟩ ⟨hπ₀, rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩
    rw [gameVal_def]
    refine (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π' ↦ ?_)).trans
      (le_csSup hbdd_inf ⟨σₙ', rfl⟩)
    let π'_sub : StrategyMin Gsub := ofLeakToBotMin π'
    have hπ'_eq : toLeakToBotMin (bot := bot) (h0 := hleak0) (h1 := hleak1) π'_sub = π' := by
      funext ⟨zs, st⟩; dsimp only [π'_sub, toLeakToBotMin, ofLeakToBotMin]
      congr 1; ext1; · dsimp only; induction zs <;> simp [*]
      · rfl
    rw [← hπ'_eq]
    have h_avoid_eq := playProb_leakToBot_avoidTarget_eq_reachTarget Gsub htop_sub hbot_sub hne
      leak hleak0 hleak1 hleak_top hleak_pos s σₙ_sub π'_sub
    have h_reach_ge := playProb_mono G' s σₙ' (toLeakToBotMin π'_sub)
      (reachWithinSet_subset_reachSet G' {top} n)
    have h_leak_ge := playProb_leakToBot_reachWithinSet_ge Gsub bot {top} leak hleak0 hleak1 hδ₃0
      (fun s' _ ↦ by dsimp only [leak]; split_ifs <;> linarith) s σₙ_sub π'_sub n
    have h_sub_eq := playProb_restrictActMax_supported_reachWithinSet
      G sub hsub_ne hσₙ_supp π'_sub {top} s n
    have hnδ₃ : (n : ℝ) * δ₃ = ε₃ := mul_div_cancel₀ ε₃ hn_pos.ne'
    have h_orig := hσₙ_approx s (liftStrategyMin π'_sub)
    rw [gameVal_def] at h_orig; rw [reachTarget_def] at h_avoid_eq
    rw [reachWithinTarget_def] at h_orig; dsimp only [G', Gsub, σₙ', σₙ_sub] at *; linarith
  obtain ⟨σ_mem', hmem', hopt'⟩ := exists_memoryless_isOptimalMax_avoidTarget G' hfinMax_sub bot
  rcases hmem' with ⟨α_mem', hσ_mem'⟩; rw [hσ_mem'] at hopt'
  let α_mem_sub : (s : S) → PMF (sub s) := fun s ↦ α_mem' s
  refine ⟨memorylessMax (liftActionMax α_mem_sub), isMemorylessMax_memorylessMax _,
    fun s ↦ ?_, fun s₀ hs₀ π ↦ ?_⟩
  · refine (hsub_fin s).subset fun a ha ↦ ?_
    have hne0 := ((PMF.map Subtype.val (α_mem_sub s)).mem_support_iff a).mp ha
    rw [PMF.map_apply] at hne0; by_contra ha_sub
    exact hne0 (tsum_eq_zero_iff.mpr fun x ↦ by
      have hne_ax : a ≠ x.1 := fun h_eq ↦ ha_sub (h_eq ▸ x.2); simp [hne_ax])
  · let π'_sub : StrategyMin Gsub := restrictStrategyMin (sub := sub) (hne := hsub_ne) π
    let π' : StrategyMin G' := toLeakToBotMin π'_sub
    have h1 := playProb_restrictActMax_memoryless_reachSet G sub hsub_ne α_mem_sub π {top} s₀
    have h2 := playProb_leakToBot_reachTarget_le Gsub hbot_sub hne.symm
      leak hleak0 hleak1 s₀ (memorylessMax α_mem_sub) π'_sub
    have h3 := playProb_leakToBot_avoidTarget_eq_reachTarget Gsub htop_sub hbot_sub hne
      leak hleak0 hleak1 hleak_top hleak_pos s₀ (memorylessMax α_mem_sub) π'_sub
    have hmem_eq : toLeakToBotMax (bot := bot) (h0 := hleak0) (h1 := hleak1)
        (memorylessMax α_mem_sub) = memorylessMax α_mem' := rfl
    rw [hmem_eq] at h2 h3
    have h4 := (isOptimalMax_iff _ _ _ _).mp (hopt' s₀) π'; have h5 := hval_sub s₀
    have h6 := (hN n hn_ge_N s₀ hs₀).le
    rw [reachTarget_def] at h2 h3 h6 ⊢; rw [reachWithinTarget_def] at h5 h6
    dsimp only [G', Gsub, π', π'_sub, α_mem_sub] at *; linarith
end EpsOptimalReachability
end Papers.arxiv_2401_13390
