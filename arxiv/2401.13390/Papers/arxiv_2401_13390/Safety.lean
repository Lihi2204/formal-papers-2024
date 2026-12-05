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

public import Papers.arxiv_2401_13390.Determinacy

/-!
# Submartingale Safety Lower Bounds, Memoryless Optimal Safety, and Countable-Action Counterexample

Formalizes Section 3 (`lemma:mart`) and Section 4 (`proposition:safety-memoryless` and Example 1,
`fig:safety`) of *Memoryless Strategies in Stochastic Reachability Games* (`arXiv:2401.13390v1`):

- **Subharmonic / submartingale lower bound (`lemma:mart`, `esparza.tex:389-434`)**:
  `playProb_avoidSet_ge_of_subharmonic` and `playProb_avoidTarget_ge_of_subharmonic` prove that
  any bounded function $v : S \to [0, 1]$ vanishing on the target set $T$ (or sink $\bot$)
  that satisfies $v(s_h) \le \langle p(s_h, \sigma(h), \pi(h)), v \rangle$ at every history $h$
  is a pointwise lower bound on the safety probability
  $\mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}(\mathrm{Avoid}(T))$.
- **Memoryless optimal safety strategies under finite Max actions
  (`proposition:safety-memoryless`, `esparza.tex:441-460`)**:
  `exists_memoryless_isOptimalMax_avoidSet` and `exists_memoryless_isOptimalMax_avoidTarget`
  prove that when Max's action sets $A(s)$ are finite at every state, Max has a memoryless
  strategy $\sigma$ optimal for $\mathrm{Avoid}(T)$ (and in particular $\mathrm{Avoid}(\bot)$)
  simultaneously from every state $s \in S$.
- **Countable-action safety MDP (`fig:safety`, `esparza.tex:462-500`)**:
  `safetyCounterexampleGame` constructs the two-state MDP over `Bool` (`false` $= s$,
  `true` $= \bot$ sink) where Max chooses $i \in \mathbb{N}$ at $s$ with transition probability
  $2^{-i}$ to $\bot$ and $1 - 2^{-i}$ back to $s$. We prove that the game has value $1$
  (`gameVal_safetyCounterexampleGame_avoidTarget`), yet every memoryless strategy for Max achieves
  safety probability $0$ (`playProb_memorylessMax_safetyCounterexampleGame_eq_zero`), so no
  memoryless $\varepsilon$-optimal strategy exists for any $0 < \varepsilon < 1$
  (`not_exists_memoryless_isEpsOptimalMax_safetyCounterexampleGame`).

## Main declarations

- `Papers.arxiv_2401_13390.safetyTruncVal`
- `Papers.arxiv_2401_13390.playProb_avoidSet_ge_of_subharmonic`
- `Papers.arxiv_2401_13390.playProb_avoidTarget_ge_of_subharmonic`
- `Papers.arxiv_2401_13390.exists_memoryless_isOptimalMax_avoidSet`
- `Papers.arxiv_2401_13390.exists_memoryless_isOptimalMax_avoidTarget`
- `Papers.arxiv_2401_13390.safetyCounterexampleGame`
- `Papers.arxiv_2401_13390.safetyCounterexample_shift_k_false_at_one`
- `Papers.arxiv_2401_13390.safetyCounterexampleOptStrat`
- `Papers.arxiv_2401_13390.playProb_safetyCounterexampleOptStrat_ge`
- `Papers.arxiv_2401_13390.gameVal_safetyCounterexampleGame_avoidTarget`
- `Papers.arxiv_2401_13390.not_exists_memoryless_isEpsOptimalMax_safetyCounterexampleGame`

## Source correspondence

Corresponds to Section 3 (*Martingales for Safety*, `lemma:mart`, lines 383--434) and Section 4
(*Optimal Safety*, `proposition:safety-memoryless` and Example 1 `fig:safety`, lines 437--500) of
`esparza.tex` (`arXiv:2401.13390v1`).

## Formalization Notes

- `esparza.tex:496`: In Example 1 (`fig:safety`), the text states that playing $a_{i+k}$ at
  stage $i$ is $2^{-k}$-optimal for Max because the probability of reaching $\bot$ at stage $i$ is
  at most $2^{-(i+k+1)}$. Under the transition table $p(s, a_j, b)(\bot) = 2^{-j}$, action
  $a_{i+k}$ transitions to $\bot$ with probability $2^{-(i+k)}$, so for $k = 1$ the strategy
  playing $a_{i+1}$ reaches $\bot$ within two steps with probability
  $1/2 + (1 - 1/2) \cdot 1/4 = 5/8$, giving safety probability $\le 3/8 < 1/2 = 1 - 2^{-1}$
  (`safetyCounterexample_shift_k_false_at_one`). Shifting the action index by $1$ to $a_{i+k+1}$
  (`safetyCounterexampleOptStrat k`) restores $2^{-k}$-optimality
  (`playProb_safetyCounterexampleOptStrat_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory

section SubmartingaleSafety

universe u v w

variable {S : Type u}

/-- Finite-horizon stopped subharmonic value at stage `n`: equals `0` if the play visits `T` at
some stage `k ≤ n`, and `v (ω n).state` otherwise. -/
noncomputable def safetyTruncVal {G : ConcurrentGame.{u, v, w} S}
    (v : S → ℝ) (T : Set S) (n : ℕ) (ω : Play G) : ℝ := by
  classical
  exact if ∃ k ≤ n, (ω k).state ∈ T then 0 else v (ω n).state

lemma measurable_safetyTruncVal (G : ConcurrentGame.{u, v, w} S)
    (v : S → ℝ) (T : Set S) (n : ℕ) :
    Measurable (safetyTruncVal (G := G) v T n) := by
  classical
  have hz : Measurable (fun z : Step G ↦ z.state) := fun _ _ ↦ trivial
  have hstate : Measurable (fun ω : Play G ↦ (ω n).state) := hz.comp (measurable_pi_apply n)
  have hv : Measurable (fun s : S ↦ v s) := fun _ _ ↦ trivial
  exact Measurable.ite (measurableSet_reachWithinSet G T n) measurable_const (hv.comp hstate)

lemma safetyTruncVal_nonneg {G : ConcurrentGame.{u, v, w} S}
    {v : S → ℝ} (hv0 : ∀ s, 0 ≤ v s) (T : Set S) (n : ℕ) (ω : Play G) :
    0 ≤ safetyTruncVal (G := G) v T n ω := by
  classical
  dsimp only [safetyTruncVal]
  split_ifs
  · exact le_rfl
  · exact hv0 _

lemma safetyTruncVal_le_one {G : ConcurrentGame.{u, v, w} S}
    {v : S → ℝ} (hv1 : ∀ s, v s ≤ 1) (T : Set S) (n : ℕ) (ω : Play G) :
    safetyTruncVal (G := G) v T n ω ≤ 1 := by
  classical
  dsimp only [safetyTruncVal]
  split_ifs
  · exact zero_le_one
  · exact hv1 _

lemma abs_safetyTruncVal_le_one {G : ConcurrentGame.{u, v, w} S}
    {v : S → ℝ} (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∀ s, v s ≤ 1)
    (T : Set S) (n : ℕ) (ω : Play G) :
    |safetyTruncVal (G := G) v T n ω| ≤ 1 :=
  abs_le.mpr ⟨by linarith [safetyTruncVal_nonneg (G := G) hv0 T n ω],
    safetyTruncVal_le_one (G := G) hv1 T n ω⟩

lemma safetyTruncVal_zero_eq {G : ConcurrentGame.{u, v, w} S}
    {v : S → ℝ} {T : Set S} (hvT : ∀ s ∈ T, v s = 0) (ω : Play G) :
    safetyTruncVal (G := G) v T 0 ω = v (ω 0).state := by
  classical
  dsimp only [safetyTruncVal]
  split_ifs with h
  · obtain ⟨k, hk0, hkT⟩ := h
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    exact (hvT _ hkT).symm
  · rfl

lemma safetyTruncVal_consPlay_succ_of_not_mem {G : ConcurrentGame.{u, v, w} S}
    (v : S → ℝ) {T : Set S} {s₀ : S} (hs₀ : s₀ ∉ T)
    (a : G.ActMax s₀) (b : G.ActMin s₀) (n : ℕ) (ω : Play G) :
    safetyTruncVal v T (n + 1) (consPlay ⟨s₀, a, b⟩ ω) = safetyTruncVal v T n ω := by
  classical
  dsimp only [safetyTruncVal]
  have hiff : (∃ k ≤ n + 1, (consPlay (⟨s₀, a, b⟩ : Step G) ω k).state ∈ T) ↔
      ∃ m ≤ n, (ω m).state ∈ T := by
    constructor
    · rintro ⟨k, hk, hT⟩
      cases k with
      | zero => exact (hs₀ hT).elim
      | succ m => exact ⟨m, Nat.succ_le_succ_iff.mp hk, hT⟩
    · rintro ⟨m, hm, hT⟩
      exact ⟨m + 1, Nat.succ_le_succ hm, hT⟩
  by_cases h : ∃ m ≤ n, (ω m).state ∈ T
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
    rfl

lemma safetyTruncVal_le_compl_reachWithinSet_indicator {G : ConcurrentGame.{u, v, w} S}
    {v : S → ℝ} (hv1 : ∀ s, v s ≤ 1) (T : Set S) (n : ℕ) (ω : Play G) :
    safetyTruncVal (G := G) v T n ω ≤ (reachWithinSet G T n)ᶜ.indicator 1 ω := by
  classical
  dsimp only [safetyTruncVal]
  by_cases h : ω ∈ reachWithinSet G T n
  · have h' : ∃ k ≤ n, (ω k).state ∈ T := h
    rw [ite_eq_left h', Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h)]
  · have h' : ¬ ∃ k ≤ n, (ω k).state ∈ T := h
    rw [ite_eq_right h', Set.indicator_of_mem (Set.mem_compl h)]
    exact hv1 _

/-- Inductive lower bound on the finite-horizon stopped expectation of a subharmonic function. -/
theorem playExpect_safetyTruncVal_ge (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {v : S → ℝ} (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∀ s, v s ≤ 1)
    (hvT : ∀ s ∈ T, v s = 0)
    (σ : StrategyMax G) (π : StrategyMin G)
    (hsub : ∀ h : History G, v h.lastState ≤ expect (G.mixedTrans h.lastState (σ h) (π h)) v)
    (n : ℕ) (s₀ : S) :
    v s₀ ≤ playExpect G s₀ σ π (safetyTruncVal v T n) := by
  induction n generalizing s₀ σ π with
  | zero =>
    rw [playExpect_step G s₀ σ π (measurable_safetyTruncVal G v T 0) (C := 1)
      (abs_safetyTruncVal_le_one hv0 hv1 T 0)]
    have hconst : ∀ (a : G.ActMax s₀) (b : G.ActMin s₀) (s₁ : S),
        playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
          (fun ω ↦ safetyTruncVal v T 0 (consPlay ⟨s₀, a, b⟩ ω)) = v s₀ := by
      intro a b s₁
      have hfn : (fun ω : Play G ↦ safetyTruncVal v T 0 (consPlay ⟨s₀, a, b⟩ ω)) =
          fun _ ↦ v s₀ := by
        funext ω
        rw [safetyTruncVal_zero_eq hvT]
        rfl
      rw [hfn, playExpect_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have hsum_eq :
        (expect (σ (History.single s₀)) fun a ↦
          expect (π (History.single s₀)) fun b ↦
            expect (G.trans s₀ a b) fun s₁ ↦
              playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
                (fun ω ↦ safetyTruncVal v T 0 (consPlay ⟨s₀, a, b⟩ ω))) = v s₀ := by
      refine (tsum_congr fun a ↦ ?_).trans (expect_const (σ (History.single s₀)) (v s₀))
      dsimp only
      congr 1
      refine (tsum_congr fun b ↦ ?_).trans (expect_const (π (History.single s₀)) (v s₀))
      dsimp only
      congr 1
      refine (tsum_congr fun s₁ ↦ ?_).trans (expect_const (G.trans s₀ a b) (v s₀))
      dsimp only
      rw [hconst a b s₁]
    rw [hsum_eq]
  | succ m ih =>
    by_cases hs₀ : s₀ ∈ T
    · rw [hvT s₀ hs₀, playExpect_def]
      exact MeasureTheory.integral_nonneg (safetyTruncVal_nonneg hv0 T (m + 1))
    · rw [playExpect_step G s₀ σ π (measurable_safetyTruncVal G v T (m + 1)) (C := 1)
        (abs_safetyTruncVal_le_one hv0 hv1 T (m + 1))]
      have hfn : ∀ (a : G.ActMax s₀) (b : G.ActMin s₀),
          (fun ω : Play G ↦ safetyTruncVal v T (m + 1) (consPlay ⟨s₀, a, b⟩ ω)) =
            safetyTruncVal v T m := by
        intro a b
        funext ω
        exact safetyTruncVal_consPlay_succ_of_not_mem v hs₀ a b m ω
      have hrewrite :
          (expect (σ (History.single s₀)) fun a ↦
            expect (π (History.single s₀)) fun b ↦
              expect (G.trans s₀ a b) fun s₁ ↦
                playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
                  (fun ω ↦ safetyTruncVal v T (m + 1) (consPlay ⟨s₀, a, b⟩ ω))) =
          expect (σ (History.single s₀)) fun a ↦
            expect (π (History.single s₀)) fun b ↦
              expect (G.trans s₀ a b) fun s₁ ↦
                playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
                  (safetyTruncVal v T m) := by
        refine tsum_congr fun a ↦ ?_
        dsimp only
        congr 1
        refine tsum_congr fun b ↦ ?_
        dsimp only
        congr 1
        refine tsum_congr fun s₁ ↦ ?_
        dsimp only
        rw [hfn a b]
      rw [hrewrite]
      have hbdd_trunc : ∀ (σ' : StrategyMax G) (π' : StrategyMin G) (s' : S),
          |playExpect G s' σ' π' (safetyTruncVal v T m)| ≤ 1 := by
        intro σ' π' s'
        rw [playExpect_def, abs_of_nonneg
          (MeasureTheory.integral_nonneg (safetyTruncVal_nonneg hv0 T m))]
        exact (MeasureTheory.integral_mono_ae
          (MeasureTheory.Integrable.of_bound
            (measurable_safetyTruncVal G v T m).aestronglyMeasurable 1
            (Filter.Eventually.of_forall (abs_safetyTruncVal_le_one hv0 hv1 T m)))
          (MeasureTheory.integrable_const 1)
          (Filter.Eventually.of_forall (safetyTruncVal_le_one hv1 T m))).trans (by simp)
      have hstep :
          expect (σ (History.single s₀)) (fun a ↦
            expect (π (History.single s₀)) (fun b ↦
              expect (G.trans s₀ a b) v)) ≤
          expect (σ (History.single s₀)) (fun a ↦
            expect (π (History.single s₀)) (fun b ↦
              expect (G.trans s₀ a b) fun s₁ ↦
                playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
                  (safetyTruncVal v T m))) := by
        refine expect_le_of_le (σ (History.single s₀))
          (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ fun s₁ ↦
            abs_le.mpr ⟨by linarith [hv0 s₁], hv1 s₁⟩)
          (fun a ↦ abs_expect_le _ fun b ↦ abs_expect_le _ fun s₁ ↦ hbdd_trunc _ _ _)
          fun a ↦ ?_
        refine expect_le_of_le (π (History.single s₀))
          (fun b ↦ abs_expect_le _ fun s₁ ↦ abs_le.mpr ⟨by linarith [hv0 s₁], hv1 s₁⟩)
          (fun b ↦ abs_expect_le _ fun s₁ ↦ hbdd_trunc _ _ _)
          fun b ↦ ?_
        refine expect_le_of_le (G.trans s₀ a b)
          (fun s₁ ↦ abs_le.mpr ⟨by linarith [hv0 s₁], hv1 s₁⟩)
          (fun s₁ ↦ hbdd_trunc _ _ _)
          fun s₁ ↦ ?_
        exact ih (shiftMax σ ⟨s₀, a, b⟩) (shiftMin π ⟨s₀, a, b⟩)
          (fun h ↦ hsub (History.consStep ⟨s₀, a, b⟩ h)) s₁
      have hmix := G.expect_mixedTrans_eq s₀ (σ (History.single s₀)) (π (History.single s₀))
        (C := 1) fun s₁ ↦ abs_le.mpr ⟨by linarith [hv0 s₁], hv1 s₁⟩
      exact (hsub (History.single s₀)).trans (hmix.symm ▸ hstep)

/-- **Lemma 1 (`lemma:mart`, set-target form)**: If $v : S \to [0, 1]$ vanishes on $T$ and
satisfies $v(s_h) \le \langle p(s_h, \sigma(h), \pi(h)), v \rangle$ at every history $h$, then
$\mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}(\mathrm{Avoid}(T)) \ge v(s_0)$ for all $s_0 \in S$. -/
theorem playProb_avoidSet_ge_of_subharmonic (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {v : S → ℝ} (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∀ s, v s ≤ 1)
    (hvT : ∀ s ∈ T, v s = 0)
    (σ : StrategyMax G) (π : StrategyMin G)
    (hsub : ∀ h : History G, v h.lastState ≤ expect (G.mixedTrans h.lastState (σ h) (π h)) v)
    (s₀ : S) :
    v s₀ ≤ playProb G s₀ σ π (avoidSet G T) := by
  have hbound : ∀ n : ℕ, v s₀ ≤ 1 - playProb G s₀ σ π (reachWithinSet G T n) := by
    intro n
    have h1 := playExpect_safetyTruncVal_ge G hv0 hv1 hvT σ π hsub n s₀
    have hmeas_compl : MeasurableSet (reachWithinSet G T n)ᶜ :=
      (measurableSet_reachWithinSet G T n).compl
    have hint_trunc : MeasureTheory.Integrable (safetyTruncVal v T n) (playMeasure G s₀ σ π) :=
      MeasureTheory.Integrable.of_bound
        (measurable_safetyTruncVal G v T n).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (abs_safetyTruncVal_le_one hv0 hv1 T n))
    have hint_ind : MeasureTheory.Integrable ((reachWithinSet G T n)ᶜ.indicator (1 : Play G → ℝ))
        (playMeasure G s₀ σ π) :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator hmeas_compl
    have h2 : playExpect G s₀ σ π (safetyTruncVal v T n) ≤
        playProb G s₀ σ π (reachWithinSet G T n)ᶜ := by
      rw [playProb_eq_playExpect_indicator G s₀ σ π hmeas_compl]
      exact MeasureTheory.integral_mono hint_trunc hint_ind
        (safetyTruncVal_le_compl_reachWithinSet_indicator hv1 T n)
    rw [playProb_compl G s₀ σ π (measurableSet_reachWithinSet G T n)] at h2
    exact h1.trans h2
  have htend_reach := tendsto_playProb_reachWithinSet G s₀ σ π T
  have htend_compl : Filter.Tendsto
      (fun n ↦ 1 - playProb G s₀ σ π (reachWithinSet G T n))
      Filter.atTop (nhds (playProb G s₀ σ π (avoidSet G T))) := by
    rw [avoidSet_def, playProb_compl G s₀ σ π (measurableSet_reachSet G T)]
    exact tendsto_const_nhds.sub htend_reach
  exact ge_of_tendsto' htend_compl hbound

/-- **Lemma 1 (`lemma:mart`)**: If $v : S \to [0, 1]$ satisfies $v(\bot) = 0$ and
$v(s_h) \le \langle p(s_h, \sigma(h), \pi(h)), v \rangle$ for all histories $h$, then
$\mathcal{P}_{\mathcal{G}, s_0, \sigma, \pi}(\mathrm{Avoid}(\bot)) \ge v(s_0)$ for all
$s_0 \in S$. -/
theorem playProb_avoidTarget_ge_of_subharmonic (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {bot : S} {v : S → ℝ} (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∀ s, v s ≤ 1)
    (hvbot : v bot = 0)
    (σ : StrategyMax G) (π : StrategyMin G)
    (hsub : ∀ h : History G, v h.lastState ≤ expect (G.mixedTrans h.lastState (σ h) (π h)) v)
    (s₀ : S) :
    v s₀ ≤ playProb G s₀ σ π (avoidTarget G bot) :=
  playProb_avoidSet_ge_of_subharmonic G hv0 hv1
    (fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs, hvbot]) σ π hsub s₀

/-- Specialization of `playProb_avoidTarget_ge_of_subharmonic` when $\bot$ is a sink state,
requiring the subharmonic inequality only at histories ending outside $\bot$. -/
theorem playProb_avoidTarget_ge_of_subharmonic_of_isSink (G : ConcurrentGame.{u, v, w} S)
    [Countable S] {bot : S} (hbot : G.IsSink bot)
    {v : S → ℝ} (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∀ s, v s ≤ 1) (hvbot : v bot = 0)
    (σ : StrategyMax G) (π : StrategyMin G)
    (hsub : ∀ h : History G, h.lastState ≠ bot →
      v h.lastState ≤ expect (G.mixedTrans h.lastState (σ h) (π h)) v)
    (s₀ : S) :
    v s₀ ≤ playProb G s₀ σ π (avoidTarget G bot) := by
  refine playProb_avoidTarget_ge_of_subharmonic G hv0 hv1 hvbot σ π (fun h ↦ ?_) s₀
  by_cases hh : h.lastState = bot
  · rcases h with ⟨zs, s⟩
    dsimp only at hh
    subst hh
    rw [hbot.expect_mixedTrans]
  · exact hsub h hh

/-- **Proposition 1 (`proposition:safety-memoryless`, set-target form)**: When Max's action sets
are finite, Max has a memoryless strategy $\sigma$ that is optimal for $\mathrm{Avoid}(T)$ from
every state $s \in S$. -/
theorem exists_memoryless_isOptimalMax_avoidSet (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfinMax : ∀ s : S, Finite (G.ActMax s)) (T : Set S) :
    ∃ σ : StrategyMax G, IsMemorylessMax σ ∧
      ∀ s : S, IsOptimalMax G (avoidSet G T) s σ := by
  classical
  let v : S → ℝ := gameVal G (avoidSet G T)
  have hv0 : ∀ s : S, 0 ≤ v s := fun s ↦ gameVal_nonneg G (avoidSet G T) s
  have hv1 : ∀ s : S, v s ≤ 1 := fun s ↦ gameVal_le_one G (avoidSet G T) s
  have hvbdd : ∀ s : S, |v s| ≤ 1 := fun s ↦ abs_le.mpr ⟨by linarith [hv0 s], hv1 s⟩
  have hvT : ∀ s ∈ T, v s = 0 := fun s hs ↦ by
    dsimp only [v]
    rw [gameVal_avoidSet_eq_one_sub_dual G hfinMax T s,
      gameVal_reachSet_of_mem G.dual hs, sub_self]
  have hex_α : ∀ s : S, ∃ α_s : PMF (G.ActMax s),
      ∀ β : PMF (G.ActMin s), v s ≤ expect (G.mixedTrans s α_s β) v := by
    intro s
    by_cases hs : s ∈ T
    · refine ⟨PMF.pure (G.actMax_nonempty s).some, fun β ↦ ?_⟩
      rw [hvT s hs]
      exact expect_nonneg _ hv0
    · have _ : Finite (G.ActMax s) := hfinMax s
      let K : G.ActMax s → G.ActMin s → ℝ := fun a b ↦ expect (G.trans s a b) v
      have hKbdd : ∀ a b, |K a b| ≤ 1 := fun a b ↦ abs_expect_le (G.trans s a b) hvbdd
      obtain ⟨α_s, hα_s⟩ := exists_isMax_sInf_mixedPayoff_of_finite_left K hKbdd
      refine ⟨α_s, fun β ↦ ?_⟩
      have hbell : v s = sInf (Set.range fun β' : PMF (G.ActMin s) ↦ mixedPayoff K α_s β') := by
        dsimp only [v]
        rw [gameVal_avoidSet_bellman G hfinMax hs]
        change sSup (Set.range fun α' : PMF (G.ActMax s) ↦
          sInf (Set.range fun β' : PMF (G.ActMin s) ↦ expect (G.mixedTrans s α' β') v)) = _
        simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ _ hvbdd]
        exact hα_s.symm
      rw [hbell, expect_mixedTrans_eq_mixedPayoff G s α_s β hvbdd]
      exact csInf_le (bddBelow_mixedPayoff K hKbdd α_s) ⟨β, rfl⟩
  let α : (s : S) → PMF (G.ActMax s) := fun s ↦ (hex_α s).choose
  let σ : StrategyMax G := memorylessMax α
  refine ⟨σ, isMemorylessMax_memorylessMax α, fun s ↦ ?_⟩
  rw [isOptimalMax_iff]
  intro π
  exact playProb_avoidSet_ge_of_subharmonic G hv0 hv1 hvT σ π
    (fun h ↦ (hex_α h.lastState).choose_spec (π h)) s

/-- **Proposition 1 (`proposition:safety-memoryless`, `esparza.tex:441-448`)**: Suppose Max's
action sets are finite. Then Max has a memoryless strategy $\sigma$ that is optimal for
$\mathrm{Avoid}(\bot)$ from every state $s \in S$. -/
theorem exists_memoryless_isOptimalMax_avoidTarget (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfinMax : ∀ s : S, Finite (G.ActMax s)) (bot : S) :
    ∃ σ : StrategyMax G, IsMemorylessMax σ ∧
      ∀ s : S, IsOptimalMax G (avoidTarget G bot) s σ :=
  exists_memoryless_isOptimalMax_avoidSet G hfinMax {bot}

end SubmartingaleSafety

section SafetyCounterexample

/-- Action type for Max in `safetyCounterexampleGame`: `ℕ` at `false` ($s$), `Unit` at `true`
($\bot$). -/
abbrev safetyCounterexampleActMax (s : Bool) : Type 0 :=
  Bool.rec ℕ Unit s

/-- One-step transition distribution from state `false` ($s$) under Max action
$i \in \mathbb{N}$: reaches `true` ($\bot$) with probability $2^{-i}$ and stays at `false` with
probability $1 - 2^{-i}$. -/
noncomputable def safetyCounterexampleStepPMF (i : ℕ) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (1 / 2 : ℝ≥0) ^ i else 1 - (1 / 2 : ℝ≥0) ^ i)
    (by
      have hp : ((1 / 2 : ℝ≥0) ^ i : ℝ≥0) ≤ 1 := pow_le_one₀ zero_le (by norm_num)
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      exact add_tsub_cancel_of_le (by exact_mod_cast hp))

/-- Transition kernel of `safetyCounterexampleGame`: at `false` ($s$) with action
$i \in \mathbb{N}$, uses `safetyCounterexampleStepPMF i`; at `true` ($\bot$), loops with
probability $1$. -/
noncomputable def safetyCounterexampleTrans (s : Bool) :
    safetyCounterexampleActMax s → Unit → PMF Bool :=
  Bool.rec (motive := fun b ↦ safetyCounterexampleActMax b → Unit → PMF Bool)
    (fun i () ↦ safetyCounterexampleStepPMF i)
    (fun _ _ ↦ PMF.pure true)
    s

/-- Two-state MDP from Example 1 (`fig:safety`): state `false` represents $s$ (with countable
Max action set $\mathbb{N}$ and single Min action `()`), state `true` represents the sink $\bot$,
and $p(s, a_i, b)(\bot) = 2^{-i}$, $p(s, a_i, b)(s) = 1 - 2^{-i}$. -/
noncomputable def safetyCounterexampleGame : ConcurrentGame.{0, 0, 0} Bool :=
  ⟨safetyCounterexampleActMax, fun _ ↦ Unit,
   fun s ↦ Bool.rec ⟨0⟩ ⟨()⟩ s,
   fun _ ↦ ⟨()⟩,
   fun s ↦ Bool.rec inferInstance inferInstance s,
   fun _ ↦ inferInstance,
   safetyCounterexampleTrans⟩

lemma safetyCounterexampleGame_isSink_true :
    safetyCounterexampleGame.IsSink true := by
  intro _ _
  rfl

@[simp]
lemma safetyCounterexampleGame_trans_false_true (i : ℕ) :
    (safetyCounterexampleGame.trans false i () true).toReal = (1 / 2 : ℝ) ^ i := by
  change (safetyCounterexampleStepPMF i true).toReal = (1 / 2 : ℝ) ^ i
  simp [safetyCounterexampleStepPMF, PMF.ofFintype_apply]

@[simp]
lemma safetyCounterexampleGame_trans_false_false (i : ℕ) :
    (safetyCounterexampleGame.trans false i () false).toReal = 1 - (1 / 2 : ℝ) ^ i := by
  change (safetyCounterexampleStepPMF i false).toReal = 1 - (1 / 2 : ℝ) ^ i
  simp only [safetyCounterexampleStepPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  have hp : ((1 / 2 : ℝ≥0) ^ i : ℝ≥0) ≤ 1 := pow_le_one₀ zero_le (by norm_num)
  rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top]
  simp

/-- Stage-and-state action distribution for `safetyCounterexampleMarkov`. -/
noncomputable def safetyCounterexampleAction (α : ℕ → PMF ℕ) (n : ℕ) (s : Bool) :
    PMF (safetyCounterexampleActMax s) :=
  Bool.rec (motive := fun b ↦ PMF (safetyCounterexampleActMax b)) (α n) (PMF.pure ()) s

/-- Markov Max strategy on `safetyCounterexampleGame` playing `α n : PMF ℕ` at stage `n` in state
`false`. -/
noncomputable def safetyCounterexampleMarkov (α : ℕ → PMF ℕ) :
    StrategyMax safetyCounterexampleGame :=
  markovMax (G := safetyCounterexampleGame) (safetyCounterexampleAction α)

/-- Single-step probability of transitioning from `false` to `true` (`⊥`) under mixed Max action
`μ : PMF ℕ`. -/
noncomputable def safetyCounterexampleStepProb (μ : PMF ℕ) : ℝ :=
  expect μ (fun i ↦ (1 / 2 : ℝ) ^ i)

lemma safetyCounterexampleStepProb_nonneg (μ : PMF ℕ) :
    0 ≤ safetyCounterexampleStepProb μ :=
  expect_nonneg μ fun _ ↦ by positivity

lemma safetyCounterexampleStepProb_le_one (μ : PMF ℕ) :
    safetyCounterexampleStepProb μ ≤ 1 :=
  expect_le_const μ (C := 1) fun i ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)

@[simp]
lemma safetyCounterexampleStepProb_pure (i : ℕ) :
    safetyCounterexampleStepProb (PMF.pure i) = (1 / 2 : ℝ) ^ i :=
  expect_pure i _

lemma safetyCounterexampleStepProb_pos (μ : PMF ℕ) :
    0 < safetyCounterexampleStepProb μ := by
  obtain ⟨i₀, hi₀⟩ := μ.support_nonempty
  have hp_pos : 0 < (μ i₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff i₀).mp hi₀) (μ.apply_ne_top i₀)
  have hterm_pos : 0 < (μ i₀).toReal * (1 / 2 : ℝ) ^ i₀ := by positivity
  have hsum : Summable fun i : ℕ ↦ (μ i).toReal * (1 / 2 : ℝ) ^ i :=
    summable_expect_unit μ (fun _ ↦ by positivity)
      (fun i ↦ pow_le_one₀ (by norm_num) (by norm_num))
  exact hterm_pos.trans_le (hsum.le_tsum i₀ fun _ _ ↦ by positivity)

private lemma shiftMax_safetyCounterexampleMarkov (α : ℕ → PMF ℕ)
    (z₀ : Step safetyCounterexampleGame) :
    shiftMax (safetyCounterexampleMarkov α) z₀ =
      safetyCounterexampleMarkov (fun n ↦ α (n + 1)) := by
  funext ⟨zs, s⟩
  cases s <;> rfl

private lemma pmf_unit_eq_pure (β : PMF Unit) : β = PMF.pure () := by
  ext ⟨⟩
  have hsum := β.tsum_coe
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at hsum
  simpa using hsum

private lemma prod_one_sub_bounds (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (n : ℕ) :
    0 ≤ ∏ j ∈ Finset.range n, (1 - q j) ∧ ∏ j ∈ Finset.range n, (1 - q j) ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    refine ⟨mul_nonneg ih.1 (by linarith [(hq m).2]), ?_⟩
    nlinarith [ih.1, ih.2, (hq m).1, (hq m).2]

private lemma playProb_safetyCounterexample_true_reachWithinTarget
    (σ : StrategyMax safetyCounterexampleGame) (π : StrategyMin safetyCounterexampleGame) (m : ℕ) :
    playProb safetyCounterexampleGame true σ π
      (reachWithinTarget safetyCounterexampleGame true m) = 1 := by
  cases m with
  | zero =>
    rw [playProb_reachWithinSet_zero, ite_eq_left (Set.mem_singleton true)]
  | succ k =>
    exact playProb_reachWithinSet_succ_of_mem safetyCounterexampleGame (Set.mem_singleton true)
      σ π k

private lemma expect_pmf_unit (μ : PMF Unit) (f : Unit → ℝ) : expect μ f = f () := by
  rw [pmf_unit_eq_pure μ, expect_pure]

/-- Exact finite-horizon safety probability in `safetyCounterexampleGame` from state `false` under
any Markov Max strategy `safetyCounterexampleMarkov α` and any Min strategy `π`. -/
theorem playProb_safetyCounterexampleMarkov_reachWithinTarget_compl
    (α : ℕ → PMF ℕ) (π : StrategyMin safetyCounterexampleGame) (n : ℕ) :
    playProb safetyCounterexampleGame false (safetyCounterexampleMarkov α) π
        (reachWithinTarget safetyCounterexampleGame true (n + 1))ᶜ =
      ∏ j ∈ Finset.range (n + 1), (1 - safetyCounterexampleStepProb (α j)) := by
  induction n generalizing α π with
  | zero =>
    rw [playProb_compl safetyCounterexampleGame false _ _ (measurableSet_reachWithinSet _ _ _),
      playProb_reachWithinSet_succ_of_not_mem safetyCounterexampleGame (by decide) _ _ 0]
    have hinner : ∀ i : ℕ,
        expect (safetyCounterexampleGame.trans false i ()) (fun s₁ ↦
          playProb safetyCounterexampleGame s₁
            (shiftMax (safetyCounterexampleMarkov α) ⟨false, i, ()⟩)
            (shiftMin π ⟨false, i, ()⟩)
            (reachWithinTarget safetyCounterexampleGame true 0)) =
        (1 / 2 : ℝ) ^ i := by
      intro i
      rw [expect_def, tsum_bool]
      have hf : playProb safetyCounterexampleGame false
          (shiftMax (safetyCounterexampleMarkov α) ⟨false, i, ()⟩)
          (shiftMin π ⟨false, i, ()⟩)
          (reachWithinTarget safetyCounterexampleGame true 0) = 0 := by
        rw [playProb_reachWithinSet_zero, ite_eq_right (by decide)]
      have ht : playProb safetyCounterexampleGame true
          (shiftMax (safetyCounterexampleMarkov α) ⟨false, i, ()⟩)
          (shiftMin π ⟨false, i, ()⟩)
          (reachWithinTarget safetyCounterexampleGame true 0) = 1 :=
        playProb_safetyCounterexample_true_reachWithinTarget _ _ 0
      rw [hf, ht, safetyCounterexampleGame_trans_false_true]
      ring
    have hexp_all :
        (expect (safetyCounterexampleMarkov α (History.single false)) fun a ↦
          expect (π (History.single false)) fun b ↦
            expect (safetyCounterexampleGame.trans false a b) fun s₁ ↦
              playProb safetyCounterexampleGame s₁
                (shiftMax (safetyCounterexampleMarkov α) ⟨false, a, b⟩)
                (shiftMin π ⟨false, a, b⟩)
                (reachWithinTarget safetyCounterexampleGame true 0)) =
        safetyCounterexampleStepProb (α 0) := by
      change expect (α 0) _ = _
      refine tsum_congr fun i ↦ ?_
      dsimp only [History.single_lastState]
      congr 1
      exact (expect_pmf_unit _ _).trans (hinner i)
    rw [hexp_all, Finset.prod_range_one]
  | succ k ih =>
    rw [playProb_compl safetyCounterexampleGame false _ _ (measurableSet_reachWithinSet _ _ _),
      playProb_reachWithinSet_succ_of_not_mem safetyCounterexampleGame (by decide) _ _ (k + 1)]
    set P : ℝ := ∏ j ∈ Finset.range (k + 1), (1 - safetyCounterexampleStepProb (α (j + 1)))
    have hinner : ∀ i : ℕ,
        expect (safetyCounterexampleGame.trans false i ()) (fun s₁ ↦
          playProb safetyCounterexampleGame s₁
            (shiftMax (safetyCounterexampleMarkov α) ⟨false, i, ()⟩)
            (shiftMin π ⟨false, i, ()⟩)
            (reachWithinTarget safetyCounterexampleGame true (k + 1))) =
        1 - (1 - (1 / 2 : ℝ) ^ i) * P := by
      intro i
      rw [expect_def, tsum_bool]
      have hf : playProb safetyCounterexampleGame false
          (shiftMax (safetyCounterexampleMarkov α) ⟨false, i, ()⟩)
          (shiftMin π ⟨false, i, ()⟩)
          (reachWithinTarget safetyCounterexampleGame true (k + 1)) = 1 - P := by
        rw [shiftMax_safetyCounterexampleMarkov]
        have hc := ih (fun j ↦ α (j + 1)) (shiftMin π ⟨false, i, ()⟩)
        rw [playProb_compl safetyCounterexampleGame false _ _
          (measurableSet_reachWithinSet _ _ _)] at hc
        linarith
      have ht : playProb safetyCounterexampleGame true
          (shiftMax (safetyCounterexampleMarkov α) ⟨false, i, ()⟩)
          (shiftMin π ⟨false, i, ()⟩)
          (reachWithinTarget safetyCounterexampleGame true (k + 1)) = 1 :=
        playProb_safetyCounterexample_true_reachWithinTarget _ _ (k + 1)
      rw [hf, ht, safetyCounterexampleGame_trans_false_false,
        safetyCounterexampleGame_trans_false_true]
      ring
    have hexp_all :
        (expect (safetyCounterexampleMarkov α (History.single false)) fun a ↦
          expect (π (History.single false)) fun b ↦
            expect (safetyCounterexampleGame.trans false a b) fun s₁ ↦
              playProb safetyCounterexampleGame s₁
                (shiftMax (safetyCounterexampleMarkov α) ⟨false, a, b⟩)
                (shiftMin π ⟨false, a, b⟩)
                (reachWithinTarget safetyCounterexampleGame true (k + 1))) =
        expect (α 0) (fun i ↦ 1 - (1 - (1 / 2 : ℝ) ^ i) * P) := by
      change expect (α 0) _ = _
      refine tsum_congr fun i ↦ ?_
      dsimp only [History.single_lastState]
      congr 1
      exact (expect_pmf_unit _ _).trans (hinner i)
    rw [hexp_all]
    have hPb := prod_one_sub_bounds (fun j ↦ safetyCounterexampleStepProb (α (j + 1)))
      (fun j ↦ ⟨safetyCounterexampleStepProb_nonneg _, safetyCounterexampleStepProb_le_one _⟩)
      (k + 1)
    have hP0 : 0 ≤ P := hPb.1
    have hP1 : P ≤ 1 := hPb.2
    have hbdd1 : ∀ i : ℕ, |(1 : ℝ)| ≤ 1 := fun _ ↦ abs_one.le
    have hbdd2 : ∀ i : ℕ, |(1 - (1 / 2 : ℝ) ^ i) * P| ≤ 1 := by
      intro i
      have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
      have hpow1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1 : 0 ≤ (1 - (1 / 2 : ℝ) ^ i) * P := mul_nonneg (by linarith) hP0
      have h2 : (1 - (1 / 2 : ℝ) ^ i) * P ≤ 1 := by nlinarith
      exact abs_le.mpr ⟨by linarith, h2⟩
    have hexp :
        expect (α 0) (fun i ↦ 1 - (1 - (1 / 2 : ℝ) ^ i) * P) =
          1 - (1 - safetyCounterexampleStepProb (α 0)) * P := by
      rw [expect_sub (α 0) hbdd1 hbdd2, expect_const]
      have hlin : (fun i : ℕ ↦ (1 - (1 / 2 : ℝ) ^ i) * P) =
          fun i : ℕ ↦ P - P * (1 / 2 : ℝ) ^ i := by
        funext i; ring
      rw [hlin, expect_sub (α 0) (fun _ ↦ abs_le.mpr ⟨by linarith, hP1⟩)
        (fun i ↦ by
          have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
          have hpow1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩),
        expect_const, expect_smul]
      change 1 - (P - P * safetyCounterexampleStepProb (α 0)) = _
      ring
    change 1 - expect (α 0) (fun i ↦ 1 - (1 - (1 / 2 : ℝ) ^ i) * P) = _
    rw [hexp, Finset.prod_range_succ']
    dsimp only [P]
    ring

/-- The unshifted Markov strategy playing $a_{i+k}$ at stage $i$, stated in `esparza.tex:496`. -/
noncomputable def safetyCounterexamplePaperShiftStrat (k : ℕ) :
    StrategyMax safetyCounterexampleGame :=
  safetyCounterexampleMarkov fun i ↦ PMF.pure (i + k)

/-- **Erratum counterexample (`esparza.tex:496`)**: For $k = 1$, playing $a_{i+1}$ at stage $i$
reaches $\bot$ within two steps with probability $1/2 + (1 - 1/2) \cdot 1/4 = 5/8$, so its
safety probability is at most $3/8 < 1/2 = 1 - 2^{-1}$. -/
theorem safetyCounterexample_shift_k_false_at_one
    (π : StrategyMin safetyCounterexampleGame) :
    playProb safetyCounterexampleGame false (safetyCounterexamplePaperShiftStrat 1) π
        (avoidTarget safetyCounterexampleGame true) ≤ 3 / 8 := by
  have hsub : avoidTarget safetyCounterexampleGame true ⊆
      (reachWithinTarget safetyCounterexampleGame true 2)ᶜ :=
    Set.compl_subset_compl.mpr (reachWithinSet_subset_reachSet _ _ 2)
  have h1 := playProb_mono safetyCounterexampleGame false
    (safetyCounterexamplePaperShiftStrat 1) π hsub
  have h2 : playProb safetyCounterexampleGame false (safetyCounterexamplePaperShiftStrat 1) π
      (reachWithinTarget safetyCounterexampleGame true 2)ᶜ =
      ∏ j ∈ Finset.range 2, (1 - safetyCounterexampleStepProb (PMF.pure (j + 1))) :=
    playProb_safetyCounterexampleMarkov_reachWithinTarget_compl (fun i ↦ PMF.pure (i + 1)) π 1
  rw [h2, Finset.prod_range_succ, Finset.prod_range_one] at h1
  simp only [safetyCounterexampleStepProb_pure] at h1
  norm_num at h1
  exact h1

/-- Repaired Markov strategy playing $a_{i+k+1}$ at stage $i$, which is $2^{-k}$-optimal for Max
in `safetyCounterexampleGame`. -/
noncomputable def safetyCounterexampleOptStrat (k : ℕ) :
    StrategyMax safetyCounterexampleGame :=
  safetyCounterexampleMarkov fun i ↦ PMF.pure (i + k + 1)

private lemma one_sub_prod_le_sum (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (n : ℕ) :
    1 - ∏ j ∈ Finset.range n, (1 - q j) ≤ ∑ j ∈ Finset.range n, q j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    set P := ∏ j ∈ Finset.range m, (1 - q j)
    have hPb := prod_one_sub_bounds q hq m
    have hP0 : 0 ≤ P := hPb.1
    have hP1 : P ≤ 1 := hPb.2
    have hq0 : 0 ≤ q m := (hq m).1
    nlinarith

private lemma sum_two_pow_shift_le (k n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + k + 1) ≤ (1 / 2 : ℝ) ^ k := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1 + k + 1) = (1 / 2 : ℝ) ^ (j + (k + 1) + 1) := by
      intro j; ring_nf
    simp_rw [hshift, zero_add]
    have h1 := ih (k + 1)
    have h2 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    linarith

/-- For every $k \in \mathbb{N}$ and every Min strategy $\pi$, `safetyCounterexampleOptStrat k`
achieves safety probability at least $1 - 2^{-k}$ from state `false`. -/
theorem playProb_safetyCounterexampleOptStrat_ge
    (k : ℕ) (π : StrategyMin safetyCounterexampleGame) :
    1 - (1 / 2 : ℝ) ^ k ≤
      playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat k) π
        (avoidTarget safetyCounterexampleGame true) := by
  have hreach_n : ∀ n : ℕ,
      playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat k) π
        (reachWithinTarget safetyCounterexampleGame true (n + 1)) ≤ (1 / 2 : ℝ) ^ k := by
    intro n
    have hcompl := playProb_safetyCounterexampleMarkov_reachWithinTarget_compl
      (fun i ↦ PMF.pure (i + k + 1)) π n
    rw [playProb_compl safetyCounterexampleGame false _ _
      (measurableSet_reachWithinSet _ _ _)] at hcompl
    simp only [safetyCounterexampleStepProb_pure] at hcompl
    have hub := one_sub_prod_le_sum (fun j ↦ (1 / 2 : ℝ) ^ (j + k + 1))
      (fun j ↦ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩) (n + 1)
    have hgeom := sum_two_pow_shift_le k (n + 1)
    change 1 - playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat k) π
      (reachWithinTarget safetyCounterexampleGame true (n + 1)) = _ at hcompl
    linarith
  have htend := (tendsto_playProb_reachWithinSet safetyCounterexampleGame false
    (safetyCounterexampleOptStrat k) π {true}).comp (Filter.tendsto_add_atTop_nat 1)
  have hreach_lim : playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat k) π
      (reachTarget safetyCounterexampleGame true) ≤ (1 / 2 : ℝ) ^ k :=
    le_of_tendsto' htend hreach_n
  rw [avoidTarget_def, avoidSet_def,
    playProb_compl safetyCounterexampleGame false _ _ (measurableSet_reachSet _ _)]
  linarith

/-- The lower value of `avoidTarget true` from state `false` in `safetyCounterexampleGame`
is `1`. -/
theorem lowerVal_safetyCounterexampleGame_avoidTarget :
    lowerVal safetyCounterexampleGame (avoidTarget safetyCounterexampleGame true) false = 1 := by
  let π₀ : StrategyMin safetyCounterexampleGame := fun _ ↦ PMF.pure ()
  let : Nonempty (StrategyMin safetyCounterexampleGame) := ⟨π₀⟩
  let : Nonempty (StrategyMax safetyCounterexampleGame) := ⟨safetyCounterexampleOptStrat 0⟩
  let E := avoidTarget safetyCounterexampleGame true
  have hge_one : 1 ≤ lowerVal safetyCounterexampleGame E false := by
    have happrox : ∀ k : ℕ, 1 - (1 / 2 : ℝ) ^ k ≤ lowerVal safetyCounterexampleGame E false := by
      intro k
      have hbdd_below : BddBelow (Set.range fun π : StrategyMin safetyCounterexampleGame ↦
          playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat k) π E) :=
        ⟨0, by rintro _ ⟨π, rfl⟩; exact playProb_nonneg _ _ _ _ _⟩
      have hbdd_above : BddAbove (Set.range fun σ : StrategyMax safetyCounterexampleGame ↦
          sInf (Set.range fun π : StrategyMin safetyCounterexampleGame ↦
            playProb safetyCounterexampleGame false σ π E)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨σ, rfl⟩
        have hmem : playProb safetyCounterexampleGame false σ π₀ E ∈
            Set.range fun π : StrategyMin safetyCounterexampleGame ↦
              playProb safetyCounterexampleGame false σ π E := ⟨π₀, rfl⟩
        exact (csInf_le (⟨0, by rintro _ ⟨π, rfl⟩; exact playProb_nonneg _ _ _ _ _⟩) hmem).trans
          (playProb_le_one _ _ _ _ _)
      have hmem_k : sInf (Set.range fun π : StrategyMin safetyCounterexampleGame ↦
            playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat k) π E) ∈
          Set.range fun σ : StrategyMax safetyCounterexampleGame ↦
            sInf (Set.range fun π : StrategyMin safetyCounterexampleGame ↦
              playProb safetyCounterexampleGame false σ π E) :=
        ⟨safetyCounterexampleOptStrat k, rfl⟩
      refine le_trans ?_ (le_csSup hbdd_above hmem_k)
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨π, rfl⟩
      exact playProb_safetyCounterexampleOptStrat_ge k π
    have htend : Filter.Tendsto (fun k : ℕ ↦ 1 - (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    exact le_of_tendsto' htend happrox
  have hle_one : lowerVal safetyCounterexampleGame E false ≤ 1 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨σ, rfl⟩
    have hmem : playProb safetyCounterexampleGame false σ π₀ E ∈
        Set.range fun π : StrategyMin safetyCounterexampleGame ↦
          playProb safetyCounterexampleGame false σ π E := ⟨π₀, rfl⟩
    exact (csInf_le (⟨0, by rintro _ ⟨π, rfl⟩; exact playProb_nonneg _ _ _ _ _⟩) hmem).trans
      (playProb_le_one _ _ _ _ _)
  exact le_antisymm hle_one hge_one

/-- The upper value of `avoidTarget true` from state `false` in `safetyCounterexampleGame`
is `1`. -/
theorem upperVal_safetyCounterexampleGame_avoidTarget :
    upperVal safetyCounterexampleGame (avoidTarget safetyCounterexampleGame true) false = 1 := by
  let π₀ : StrategyMin safetyCounterexampleGame := fun _ ↦ PMF.pure ()
  let : Nonempty (StrategyMin safetyCounterexampleGame) := ⟨π₀⟩
  let : Nonempty (StrategyMax safetyCounterexampleGame) := ⟨safetyCounterexampleOptStrat 0⟩
  let E := avoidTarget safetyCounterexampleGame true
  have hge := lowerVal_le_upperVal safetyCounterexampleGame E false
  rw [lowerVal_safetyCounterexampleGame_avoidTarget] at hge
  have hle : upperVal safetyCounterexampleGame E false ≤ 1 := by
    have hmem₀ : sSup (Set.range fun σ : StrategyMax safetyCounterexampleGame ↦
          playProb safetyCounterexampleGame false σ π₀ E) ∈
        Set.range fun π : StrategyMin safetyCounterexampleGame ↦
          sSup (Set.range fun σ : StrategyMax safetyCounterexampleGame ↦
            playProb safetyCounterexampleGame false σ π E) := ⟨π₀, rfl⟩
    refine (csInf_le ?_ hmem₀).trans ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨π, rfl⟩
      have hmem_σ : playProb safetyCounterexampleGame false (safetyCounterexampleOptStrat 0) π E ∈
          Set.range fun σ : StrategyMax safetyCounterexampleGame ↦
            playProb safetyCounterexampleGame false σ π E :=
        ⟨safetyCounterexampleOptStrat 0, rfl⟩
      exact (le_csSup ⟨1, by rintro _ ⟨σ, rfl⟩; exact playProb_le_one _ _ _ _ _⟩ hmem_σ).trans'
        (playProb_nonneg _ _ _ _ _)
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨σ, rfl⟩
      exact playProb_le_one _ _ _ _ _
  exact le_antisymm hle hge

/-- Determinacy of `avoidTarget true` from state `false` in `safetyCounterexampleGame`. -/
theorem hasValue_safetyCounterexampleGame_avoidTarget :
    HasValue safetyCounterexampleGame (avoidTarget safetyCounterexampleGame true) false := by
  rw [hasValue_iff, lowerVal_safetyCounterexampleGame_avoidTarget,
    upperVal_safetyCounterexampleGame_avoidTarget]

/-- The game value of `avoidTarget true` from state `false` in `safetyCounterexampleGame` is `1`. -/
theorem gameVal_safetyCounterexampleGame_avoidTarget :
    gameVal safetyCounterexampleGame (avoidTarget safetyCounterexampleGame true) false = 1 :=
  lowerVal_safetyCounterexampleGame_avoidTarget

/-- Corollary of `safetyCounterexample_shift_k_false_at_one`:
`safetyCounterexamplePaperShiftStrat 1` is not $2^{-1}$-optimal from state `false`. -/
theorem safetyCounterexample_shift_one_not_epsOptimal :
    ¬ IsEpsOptimalMax safetyCounterexampleGame
      (avoidTarget safetyCounterexampleGame true) false
      ((1 / 2 : ℝ) ^ 1) (safetyCounterexamplePaperShiftStrat 1) := by
  intro hopt
  let π₀ : StrategyMin safetyCounterexampleGame := fun _ ↦ PMF.pure ()
  have h1 := hopt π₀
  rw [gameVal_safetyCounterexampleGame_avoidTarget] at h1
  have h2 := safetyCounterexample_shift_k_false_at_one π₀
  linarith

/-- Every memoryless Max strategy achieves safety probability `0` from state `false` in
`safetyCounterexampleGame`. -/
theorem playProb_memorylessMax_safetyCounterexampleGame_eq_zero
    (σ : StrategyMax safetyCounterexampleGame) (hσ : IsMemorylessMax σ)
    (π : StrategyMin safetyCounterexampleGame) :
    playProb safetyCounterexampleGame false σ π
      (avoidTarget safetyCounterexampleGame true) = 0 := by
  rcases hσ with ⟨β, rfl⟩
  have hmarkov : memorylessMax β = safetyCounterexampleMarkov (fun _ ↦ β false) := by
    funext ⟨zs, s⟩
    cases s with
    | false => rfl
    | true => exact pmf_unit_eq_pure (β true)
  rw [hmarkov]
  set q : ℝ := safetyCounterexampleStepProb (β false)
  have hq_pos : 0 < q := safetyCounterexampleStepProb_pos (β false)
  have hq_le : q ≤ 1 := safetyCounterexampleStepProb_le_one (β false)
  have hle_n : ∀ n : ℕ,
      playProb safetyCounterexampleGame false (safetyCounterexampleMarkov fun _ ↦ β false) π
        (avoidTarget safetyCounterexampleGame true) ≤ (1 - q) ^ (n + 1) := by
    intro n
    have hsub : avoidTarget safetyCounterexampleGame true ⊆
        (reachWithinTarget safetyCounterexampleGame true (n + 1))ᶜ :=
      Set.compl_subset_compl.mpr (reachWithinSet_subset_reachSet _ _ (n + 1))
    calc
      playProb safetyCounterexampleGame false (safetyCounterexampleMarkov fun _ ↦ β false) π
          (avoidTarget safetyCounterexampleGame true)
          ≤ playProb safetyCounterexampleGame false (safetyCounterexampleMarkov fun _ ↦ β false) π
              (reachWithinTarget safetyCounterexampleGame true (n + 1))ᶜ :=
            playProb_mono _ _ _ _ hsub
      _ = ∏ _j ∈ Finset.range (n + 1), (1 - q) :=
            playProb_safetyCounterexampleMarkov_reachWithinTarget_compl (fun _ ↦ β false) π n
      _ = (1 - q) ^ (n + 1) := by simp
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 - q) ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hle0 : playProb safetyCounterexampleGame false
      (safetyCounterexampleMarkov fun _ ↦ β false) π
      (avoidTarget safetyCounterexampleGame true) ≤ 0 :=
    ge_of_tendsto' htend hle_n
  exact le_antisymm hle0 (playProb_nonneg _ _ _ _ _)

/-- **Example 1 (`fig:safety`, `esparza.tex:492-500`)**: In `safetyCounterexampleGame`, for every
$0 < \varepsilon < 1$, Max has no memoryless $\varepsilon$-optimal strategy from state `false`. -/
theorem not_exists_memoryless_isEpsOptimalMax_safetyCounterexampleGame
    {ε : ℝ} (hε1 : ε < 1) :
    ¬ ∃ σ : StrategyMax safetyCounterexampleGame,
      IsMemorylessMax σ ∧
      IsEpsOptimalMax safetyCounterexampleGame
        (avoidTarget safetyCounterexampleGame true) false ε σ := by
  rintro ⟨σ, hmem, hopt⟩
  let π₀ : StrategyMin safetyCounterexampleGame := fun _ ↦ PMF.pure ()
  have h1 := hopt π₀
  rw [gameVal_safetyCounterexampleGame_avoidTarget,
    playProb_memorylessMax_safetyCounterexampleGame_eq_zero σ hmem] at h1
  linarith

end SafetyCounterexample

end Papers.arxiv_2401_13390
