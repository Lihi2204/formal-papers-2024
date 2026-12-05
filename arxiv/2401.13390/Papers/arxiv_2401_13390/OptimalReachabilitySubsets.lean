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

public import Papers.arxiv_2401_13390.ValueZeroCollapse

/-!
# Optimality-Preserving Actions, Rank Decomposition $R(n) = S_0^+$, and Almost-Sure Exit

Formalizes the rank decomposition and almost-sure exit lemmas from Section 6
(*Proof of Theorem 1*, `esparza.tex:886-942`) of *Memoryless Strategies in Stochastic Reachability
Games* (`arXiv:2401.13390v1`):

- **Optimality-preserving and value-preserving actions (`esparza.tex:886-891`)**:
  Defines `IsOptPreserving` and `IsValuePreserving`, and proves `isOptPreserving_of_isOptimalMax`:
  any optimal Max strategy plays an optimality-preserving mixed action at the first step and
  remains optimal at every successor in the support under any value-preserving Min action.
- **Inductive rank sets $R(n)$, `lemma:R=S0+`, and `lemma:stuck-in-S0+` (`esparza.tex:892-941`)**:
  Defines `reachRankStep` and `reachRank` ($R(0) = \{\top\}$, $R(n+1)$), proves
  `reachRank_eq_optPosSet` ($R(|S|-1) = S_0^+$ when $Z = \{\bot\}$), constructs the memoryless
  witness `optPosWitnessAction` with uniform step probability $\delta > 0$, and proves
  `playProb_stuck_in_optPosSet_eq_zero`: almost no play that eventually remains in $S_0^+$ with
  only value-preserving Min actions fails to reach $\top$.

## Main declarations

- `Papers.arxiv_2401_13390.IsOptPreserving`, `Papers.arxiv_2401_13390.IsValuePreserving`
- `Papers.arxiv_2401_13390.isOptPreserving_of_isOptimalMax`
- `Papers.arxiv_2401_13390.reachRankStep`, `Papers.arxiv_2401_13390.reachRank`
- `Papers.arxiv_2401_13390.reachRank_eq_optPosSet`
- `Papers.arxiv_2401_13390.optPosWitnessAction`,
  `Papers.arxiv_2401_13390.optPosWitnessBound`,
  `Papers.arxiv_2401_13390.optPosWitnessBound_pos`,
  `Papers.arxiv_2401_13390.optPosWitnessAction_isOptPreserving`
- `Papers.arxiv_2401_13390.stayOptPosFromEvent`,
  `Papers.arxiv_2401_13390.stuckInOptPosEvent`,
  `Papers.arxiv_2401_13390.playProb_stuck_in_optPosSet_eq_zero`

## Source correspondence

Corresponds to Section 6 (`esparza.tex:886-942`, including `lemma:R=S0+` and
`lemma:stuck-in-S0+`) of `esparza.tex` (`arXiv:2401.13390v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Papers.arxiv_2401_13390

section OptimalityPartition

universe u v w

variable {S : Type u}

/-- A mixed Max action $\alpha \in \mathcal{D}(A(s))$ at $s$ is *optimality-preserving*
(`esparza.tex:886`) if for every pure Min action $b \in B(s)$,
$\langle p(s, \alpha, b), \mathrm{val} \rangle \ge \mathrm{val}(s)$, and whenever equality holds,
every successor in the support of $p(s, \alpha, b)$ lies in $S_0$. -/
def IsOptPreserving (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) (s : S) (α : PMF (G.ActMax s)) : Prop :=
  ∀ b : G.ActMin s,
    gameVal G (reachTarget G top) s ≤
      expect (G.mixedTrans s α (PMF.pure b)) (gameVal G (reachTarget G top)) ∧
    (expect (G.mixedTrans s α (PMF.pure b)) (gameVal G (reachTarget G top)) =
      gameVal G (reachTarget G top) s →
      ∀ a ∈ α.support, ∀ t ∈ (G.trans s a b).support, t ∈ optSet G top)

/-- A pure Min action $b \in B(s)$ is *value-preserving* for $\alpha$ at $s$
(`esparza.tex:890`) if $\langle p(s, \alpha, b), \mathrm{val} \rangle = \mathrm{val}(s)$. -/
def IsValuePreserving (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) (s : S) (α : PMF (G.ActMax s)) (b : G.ActMin s) : Prop :=
  expect (G.mixedTrans s α (PMF.pure b)) (gameVal G (reachTarget G top)) =
    gameVal G (reachTarget G top) s

lemma isOptPreserving_of_isSink (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) {s : S} (hs : G.IsSink s) (hs_opt : s ∈ optSet G top)
    (α : PMF (G.ActMax s)) : IsOptPreserving G top s α := fun b ↦
  ⟨by rw [hs.expect_mixedTrans], fun _ a _ t ht ↦ by
    rw [hs a b, PMF.support_pure, Set.mem_singleton_iff] at ht; rwa [ht]⟩

lemma isValuePreserving_of_isSink (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) {s : S} (hs : G.IsSink s) (α : PMF (G.ActMax s)) (b : G.ActMin s) :
    IsValuePreserving G top s α b := by rw [IsValuePreserving, hs.expect_mixedTrans]

/-- Existence of an $\varepsilon$-best-response Min strategy for reachability when Min's action
sets are finite. -/
lemma exists_strategyMin_playProb_le_gameVal_add (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfinMin : ∀ s : S, Finite (G.ActMin s)) (T : Set S) (s : S)
    (σ : StrategyMax G) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : StrategyMin G, playProb G s σ π (reachSet G T) ≤ gameVal G (reachSet G T) s + ε := by
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  let _ : Nonempty (StrategyMin G) := ⟨π₀⟩
  have hval := hasValue_reachSet G hfinMin T s
  change gameVal G (reachSet G T) s = upperVal G (reachSet G T) s at hval
  have hlt : upperVal G (reachSet G T) s < gameVal G (reachSet G T) s + ε := by
    rw [hval]; exact lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨π, rfl⟩, hπ⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  have hbdd : BddAbove (Set.range fun σ' : StrategyMax G ↦ playProb G s σ' π (reachSet G T)) :=
    ⟨1, by rintro _ ⟨σ', rfl⟩; exact playProb_le_one _ _ _ _ _⟩
  exact ⟨π, (le_csSup hbdd ⟨σ, rfl⟩).trans hπ.le⟩

private def firstStepHistoryInit {G : ConcurrentGame.{u, v, w} S} (h : History G) : S :=
  match h.prefixSteps with
  | [] => h.lastState
  | z :: _ => z.state

private noncomputable def routeStrategyMin {G : ConcurrentGame.{u, v, w} S} [DecidableEq S]
    (s : S) (b : G.ActMin s) (cont : G.ActMax s → S → StrategyMin G) : StrategyMin G
  | ⟨[], t⟩ => if h : t = s then h ▸ PMF.pure b else PMF.pure (G.actMin_nonempty t).some
  | ⟨z :: zs, t⟩ =>
    if h : z.state = s then cont (h ▸ z.actMax) (firstStepHistoryInit ⟨zs, t⟩) ⟨zs, t⟩
    else PMF.pure (G.actMin_nonempty t).some

private lemma routeStrategyMin_single {G : ConcurrentGame.{u, v, w} S} [DecidableEq S]
    (s : S) (b : G.ActMin s) (cont : G.ActMax s → S → StrategyMin G) :
    routeStrategyMin s b cont (History.single s) = PMF.pure b := by
  simp [routeStrategyMin, History.single_def]

private lemma playProb_routeStrategyMin_reachWithinSet (G : ConcurrentGame.{u, v, w} S)
    [Countable S] [DecidableEq S] (T : Set S) (s : S) (a : G.ActMax s) (b : G.ActMin s)
    (cont : G.ActMax s → S → StrategyMin G) (σ : StrategyMax G) (t : S) (n : ℕ) :
    playProb G t (shiftMax σ ⟨s, a, b⟩) (shiftMin (routeStrategyMin s b cont) ⟨s, a, b⟩)
        (reachWithinSet G T n) =
      playProb G t (shiftMax σ ⟨s, a, b⟩) (cont a t) (reachWithinSet G T n) := by
  classical
  have hagree : ∀ (m : ℕ) (t₀ t' : S) (τ : StrategyMax G) (ρ₁ ρ₂ : StrategyMin G),
      t' = t₀ → (∀ h : History G, firstStepHistoryInit h = t₀ → ρ₁ h = ρ₂ h) →
      playProb G t' τ ρ₁ (reachWithinSet G T m) =
        playProb G t' τ ρ₂ (reachWithinSet G T m) := by
    intro m
    induction m with
    | zero =>
      intro _ t' τ ρ₁ ρ₂ _ _
      rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
    | succ k ih =>
      intro t₀ t' τ ρ₁ ρ₂ hinit hρ
      by_cases ht' : t' ∈ T
      · rw [playProb_reachWithinSet_succ_of_mem G ht', playProb_reachWithinSet_succ_of_mem G ht']
      · rw [playProb_reachWithinSet_succ_of_not_mem G ht',
          playProb_reachWithinSet_succ_of_not_mem G ht']
        have hhead : ρ₁ (History.single t') = ρ₂ (History.single t') := hρ _ hinit
        rw [hhead]
        dsimp only [History.single_lastState]
        refine tsum_congr fun a' ↦ congrArg _ (tsum_congr fun b' ↦ congrArg _
          (tsum_congr fun s' ↦ ?_))
        dsimp only
        refine congrArg (fun x : ℝ ↦ ((G.trans t' a' b') s').toReal * x)
          (ih s' s' (shiftMax τ ⟨t', a', b'⟩) (shiftMin ρ₁ ⟨t', a', b'⟩)
            (shiftMin ρ₂ ⟨t', a', b'⟩) rfl fun ⟨ws, w⟩ _ ↦ ?_)
        exact hρ ⟨⟨t', a', b'⟩ :: ws, w⟩ hinit
  refine hagree n t t (shiftMax σ ⟨s, a, b⟩) _ _ rfl fun ⟨zs, t'⟩ hinit ↦ ?_
  rw [shiftMin_apply]; simp only [History.consStep_def]
  dsimp only [routeStrategyMin]
  rw [dite_eq_left rfl, hinit]

private lemma playProb_routeStrategyMin_reachTarget_le (G : ConcurrentGame.{u, v, w} S)
    [Countable S] [DecidableEq S] {top s : S} (hs_ne : s ≠ top)
    (b : G.ActMin s) (cont : G.ActMax s → S → StrategyMin G) (σ : StrategyMax G)
    (g : G.ActMax s → S → ℝ) (hg_bdd : ∀ a t, |g a t| ≤ 2)
    (hcont : ∀ a t, playProb G t (shiftMax σ ⟨s, a, b⟩) (cont a t) (reachTarget G top) ≤ g a t) :
    playProb G s σ (routeStrategyMin s b cont) (reachTarget G top) ≤
      expect (σ (History.single s)) (fun a ↦ expect (G.trans s a b) (g a)) := by
  let α : PMF (G.ActMax s) := σ (History.single s)
  have h_n : ∀ n : ℕ, playProb G s σ (routeStrategyMin s b cont) (reachWithinTarget G top (n + 1)) ≤
      expect α (fun a ↦ expect (G.trans s a b) (g a)) := by
    intro n
    rw [playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hs_ne),
      routeStrategyMin_single]
    change expect α (fun a ↦ expect (PMF.pure b) (fun b' ↦ expect (G.trans s a b') (fun t ↦
      playProb G t (shiftMax σ ⟨s, a, b'⟩) (shiftMin (routeStrategyMin s b cont) ⟨s, a, b'⟩)
        (reachWithinTarget G top n)))) ≤ _
    refine expect_le_of_le α (C := 2)
      (fun a ↦ (abs_expect_le _ fun b' ↦ abs_expect_le _ fun t ↦ by
        rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]; exact playProb_le_one _ _ _ _ _).trans
        (by norm_num))
      (fun a ↦ abs_expect_le _ (hg_bdd a)) fun a ↦ ?_
    rw [expect_pure]
    refine expect_le_of_le (G.trans s a b) (C := 2)
      (fun t ↦ by
        rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
        exact (playProb_le_one _ _ _ _ _).trans (by norm_num))
      (hg_bdd a) fun t ↦ ?_
    rw [playProb_routeStrategyMin_reachWithinSet]
    exact (playProb_mono G t (shiftMax σ ⟨s, a, b⟩) (cont a t)
      (reachWithinSet_subset_reachSet G {top} n)).trans (hcont a t)
  exact le_of_tendsto
    ((tendsto_playProb_reachWithinSet G s σ (routeStrategyMin s b cont) {top}).comp
      (Filter.tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall h_n)

/-- **Optimality preservation (`esparza.tex:887, 915, 918`)**: if $\sigma$ is an optimal Max
strategy starting from $s$, then its first-step mixed action $\sigma(s)$ is
optimality-preserving, and for every value-preserving pure Min action $b \in B(s)$, every
$a \in \mathrm{supp}(\sigma(s))$, and every $t \in \mathrm{supp}(p(s, a, b))$, the shifted
strategy $\sigma[(s, a, b)]$ is optimal from $t$ (so in particular $t \in S_0$). -/
theorem isOptPreserving_of_isOptimalMax (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top : S} (htop : G.IsSink top)
    {s : S} {σ : StrategyMax G} (hopt : IsOptimalMax G (reachTarget G top) s σ) :
    IsOptPreserving G top s (σ (History.single s)) ∧
      ∀ b : G.ActMin s, IsValuePreserving G top s (σ (History.single s)) b →
        ∀ a ∈ (σ (History.single s)).support, ∀ t ∈ (G.trans s a b).support,
          IsOptimalMax G (reachTarget G top) t (shiftMax σ ⟨s, a, b⟩) := by
  classical
  let v : S → ℝ := gameVal G (reachTarget G top)
  have hv0 : ∀ t : S, 0 ≤ v t := fun t ↦ gameVal_nonneg G (reachTarget G top) t
  have hv1 : ∀ t : S, v t ≤ 1 := fun t ↦ gameVal_le_one G (reachTarget G top) t
  have hv_bdd : ∀ t : S, |v t| ≤ 1 := fun t ↦ abs_le.mpr ⟨by linarith [hv0 t], hv1 t⟩
  by_cases hs_top : s = top
  · subst hs_top
    refine ⟨isOptPreserving_of_isSink G s htop (top_mem_optSet G s) _, fun b _ a _ t ht ↦ ?_⟩
    rw [htop a b, PMF.support_pure, Set.mem_singleton_iff] at ht; subst ht
    rw [isOptimalMax_iff]; intro π
    have h0 : playProb G t (shiftMax σ ⟨t, a, b⟩) π (reachWithinTarget G t 0) = 1 := by
      rw [playProb_reachWithinSet_zero, ite_eq_left (Set.mem_singleton t)]
    exact (gameVal_le_one G (reachTarget G t) t).trans
      (h0.symm.trans_le (playProb_mono G t _ π (reachWithinSet_subset_reachSet G {t} 0)))
  · let α : PMF (G.ActMax s) := σ (History.single s)
    have hge : ∀ b : G.ActMin s, v s ≤ expect (G.mixedTrans s α (PMF.pure b)) v := by
      intro b; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set ε' : ℝ := min 1 ε
      have hε'0 : 0 < ε' := lt_min zero_lt_one hε
      have hε'1 : ε' ≤ 1 := min_le_left _ _
      have hex : ∀ (a : G.ActMax s) (t : S), ∃ π' : StrategyMin G,
          playProb G t (shiftMax σ ⟨s, a, b⟩) π' (reachTarget G top) ≤ v t + ε' := fun a t ↦
        exists_strategyMin_playProb_le_gameVal_add G hfinMin {top} t (shiftMax σ ⟨s, a, b⟩) hε'0
      let cont : G.ActMax s → S → StrategyMin G := fun a t ↦ (hex a t).choose
      have h1 := (isOptimalMax_iff _ _ _ _).mp hopt (routeStrategyMin s b cont)
      have h2 := playProb_routeStrategyMin_reachTarget_le G hs_top b cont σ (fun _ t ↦ v t + ε')
        (fun _ t ↦ (abs_add_le _ _).trans (by rw [abs_of_pos hε'0]; linarith [hv_bdd t]))
        (fun a t ↦ (hex a t).choose_spec)
      have hexp_eq : expect α (fun a ↦ expect (G.trans s a b) (fun t ↦ v t + ε')) =
          expect (G.mixedTrans s α (PMF.pure b)) v + ε' := by
        rw [G.expect_mixedTrans_eq s α (PMF.pure b) hv_bdd]; simp_rw [expect_pure]
        have h_in : ∀ a : G.ActMax s,
            expect (G.trans s a b) (fun t ↦ v t + ε') = expect (G.trans s a b) v + ε' := fun a ↦ by
          rw [expect_add (G.trans s a b) (C := 1 + ε') (fun t ↦ (hv_bdd t).trans (by linarith))
            (fun _ ↦ by rw [abs_of_pos hε'0]; linarith), expect_const]
        simp_rw [h_in]
        rw [expect_add α (C := 1 + ε') (fun a ↦ (abs_expect_le _ hv_bdd).trans (by linarith))
          (fun _ ↦ by rw [abs_of_pos hε'0]; linarith), expect_const]
      change playProb G s σ (routeStrategyMin s b cont) (reachTarget G top) ≤
        expect α (fun a ↦ expect (G.trans s a b) (fun t ↦ v t + ε')) at h2
      rw [hexp_eq] at h2; linarith [h1.trans h2, show ε' ≤ ε from min_le_right 1 ε]
    have hsucc_opt : ∀ b : G.ActMin s, IsValuePreserving G top s α b →
        ∀ a ∈ α.support, ∀ t ∈ (G.trans s a b).support,
          IsOptimalMax G (reachTarget G top) t (shiftMax σ ⟨s, a, b⟩) := by
      intro b hvp a₀ ha₀ t₀ ht₀; rw [isOptimalMax_iff]; intro π₀; by_contra! hlt
      set δ : ℝ := v t₀ - playProb G t₀ (shiftMax σ ⟨s, a₀, b⟩) π₀ (reachTarget G top)
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hδ1 : δ ≤ 1 := by
        dsimp only [δ]
        linarith [hv1 t₀, playProb_nonneg G t₀ (shiftMax σ ⟨s, a₀, b⟩) π₀ (reachTarget G top)]
      have hpa : 0 < (α a₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ a₀).mp ha₀) (PMF.apply_ne_top _ a₀)
      have hpt : 0 < (G.trans s a₀ b t₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ t₀).mp ht₀) (PMF.apply_ne_top _ t₀)
      set ε : ℝ := min 1 ((α a₀).toReal * (G.trans s a₀ b t₀).toReal * δ / 2)
      have hε : 0 < ε := lt_min zero_lt_one (by positivity)
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hex : ∀ (a : G.ActMax s) (t : S), ∃ π' : StrategyMin G,
          playProb G t (shiftMax σ ⟨s, a, b⟩) π' (reachTarget G top) ≤
            if a = a₀ ∧ t = t₀ then v t - δ else v t + ε := by
        intro a t; by_cases hat : a = a₀ ∧ t = t₀
        · rcases hat with ⟨rfl, rfl⟩; exact ⟨π₀, by simp [δ]⟩
        · obtain ⟨π', hπ'⟩ :=
            exists_strategyMin_playProb_le_gameVal_add G hfinMin {top} t (shiftMax σ ⟨s, a, b⟩) hε
          exact ⟨π', by simpa [hat] using hπ'⟩
      let cont : G.ActMax s → S → StrategyMin G := fun a t ↦ (hex a t).choose
      let g : G.ActMax s → S → ℝ := fun a t ↦ if a = a₀ ∧ t = t₀ then v t - δ else v t + ε
      have hg_bdd : ∀ a t, |g a t| ≤ 2 := fun a t ↦ by
        dsimp only [g]; split_ifs <;> (rw [abs_le]; constructor <;> linarith [hv0 t, hv1 t])
      have h1 := (isOptimalMax_iff _ _ _ _).mp hopt (routeStrategyMin s b cont)
      have h2 := playProb_routeStrategyMin_reachTarget_le G hs_top b cont σ g hg_bdd
        (fun a t ↦ (hex a t).choose_spec)
      have hg_decomp : ∀ a t, g a t = v t + ε - if a = a₀ ∧ t = t₀ then δ + ε else 0 := fun a t ↦ by
        dsimp only [g]; split_ifs <;> ring
      have hexp_t : ∀ a : G.ActMax s, expect (G.trans s a b) (g a) =
          expect (G.trans s a b) v + ε -
            if a = a₀ then (G.trans s a₀ b t₀).toReal * (δ + ε) else 0 := by
        intro a
        have hga : g a = fun t ↦ v t + ε - if a = a₀ ∧ t = t₀ then δ + ε else 0 :=
          funext (hg_decomp a)
        rw [hga, expect_sub (G.trans s a b) (C := 3)
          (fun t ↦ (abs_add_le _ _).trans (by rw [abs_of_pos hε]; linarith [hv_bdd t]))
          (fun t ↦ by split_ifs <;> [rw [abs_of_pos (by linarith)]; simp]; linarith),
          expect_add (G.trans s a b) (C := 2) (fun t ↦ (hv_bdd t).trans (by linarith))
            (fun _ ↦ by rw [abs_of_pos hε]; linarith), expect_const]
        congr 1; by_cases ha : a = a₀
        · subst ha; rw [ite_eq_left rfl, expect_def, tsum_eq_single t₀]; · simp
          · intro t ht; simp [ht]
        · rw [ite_eq_right ha, expect_def]
          have hz : ∀ t : S, (G.trans s a b t).toReal *
              (if a = a₀ ∧ t = t₀ then δ + ε else 0) = 0 := fun t ↦ by simp [ha]
          simp_rw [hz]; exact tsum_zero
      have hprod_le : (G.trans s a₀ b t₀).toReal * (δ + ε) ≤ 3 := by
        nlinarith [toReal_pmf_le_one (G.trans s a₀ b) t₀]
      have hexp_all : expect α (fun a ↦ expect (G.trans s a b) (g a)) =
          expect (G.mixedTrans s α (PMF.pure b)) v + ε -
            (α a₀).toReal * (G.trans s a₀ b t₀).toReal * (δ + ε) := by
        simp_rw [hexp_t]
        rw [expect_sub α (C := 3) (fun a ↦ (abs_add_le _ _).trans (by
            rw [abs_of_pos hε]; linarith [abs_expect_le (G.trans s a b) hv_bdd]))
          (fun a ↦ by split_ifs <;> [rw [abs_of_nonneg (by positivity)]; simp]; exact hprod_le),
          expect_add α (C := 2) (fun a ↦ (abs_expect_le _ hv_bdd).trans (by linarith))
            (fun _ ↦ by rw [abs_of_pos hε]; linarith),
          expect_const, G.expect_mixedTrans_eq s α (PMF.pure b) hv_bdd]
        simp_rw [expect_pure]; congr 1
        rw [expect_def, tsum_eq_single a₀]; · simp [mul_assoc]
        · intro a ha; simp [ha]
      change playProb G s σ (routeStrategyMin s b cont) (reachTarget G top) ≤
        expect α (fun a ↦ expect (G.trans s a b) (g a)) at h2
      rw [hexp_all, hvp] at h2
      have hε_bound : ε ≤ (α a₀).toReal * (G.trans s a₀ b t₀).toReal * δ / 2 := min_le_right _ _
      have hprod_pos : 0 < (α a₀).toReal * (G.trans s a₀ b t₀).toReal * ε := by positivity
      linarith
    refine ⟨fun b ↦ ⟨hge b, fun heq a ha t ht ↦ ⟨shiftMax σ ⟨s, a, b⟩, hsucc_opt b heq a ha t ht⟩⟩,
      hsucc_opt⟩

lemma exists_isOptPreserving_of_mem_optSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top : S} (htop : G.IsSink top)
    {s : S} (hs : s ∈ optSet G top) :
    ∃ α : PMF (G.ActMax s), IsOptPreserving G top s α := by
  rcases hs with ⟨σ, hσ⟩
  exact ⟨σ (History.single s), (isOptPreserving_of_isOptimalMax G hfinMin htop hσ).1⟩

end OptimalityPartition

section ReachRankAndStuckLemma

universe u v w

variable {S : Type u}

/-- Single inductive step $U \mapsto R_U$ (`esparza.tex:894-898`): adds to $U$ those states
$s \in S_0$ admitting an optimality-preserving mixed Max action $\alpha$ and $\delta > 0$ such
that for every value-preserving pure Min action $b \in B(s)$, $p(s, \alpha, b)(U) \ge \delta$. -/
noncomputable def reachRankStep (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) (U : Set S) : Set S :=
  U ∪ {s ∈ optSet G top | ∃ (α : PMF (G.ActMax s)) (δ : ℝ),
    0 < δ ∧ IsOptPreserving G top s α ∧
      ∀ b : G.ActMin s, IsValuePreserving G top s α b →
        δ ≤ ∑' t : U, (G.mixedTrans s α (PMF.pure b) t).toReal}

/-- Inductive rank sets $R(0) = \{\top\}$ and $R(n+1) = \mathrm{reachRankStep}(R(n))$
(`esparza.tex:892-898`). -/
noncomputable def reachRank (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) : ℕ → Set S
  | 0 => {top}
  | n + 1 => reachRankStep G top (reachRank G top n)

lemma reachRank_subset_succ (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) (n : ℕ) : reachRank G top n ⊆ reachRank G top (n + 1) := Set.subset_union_left

lemma reachRank_mono (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) {m n : ℕ} (h : m ≤ n) : reachRank G top m ⊆ reachRank G top n :=
  monotone_nat_of_le_succ (reachRank_subset_succ G top) h

lemma reachRank_subset_optSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top : S) (n : ℕ) : reachRank G top n ⊆ optSet G top := by
  induction n with
  | zero =>
    intro s hs; rw [reachRank, Set.mem_singleton_iff] at hs; subst hs; exact top_mem_optSet G s
  | succ k ih => rintro s (hs | ⟨hs, _⟩); exacts [ih hs, hs]

lemma bot_notMem_reachRank (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot) (n : ℕ) :
    bot ∉ reachRank G top n := by
  induction n with
  | zero => simp [reachRank, hne.symm]
  | succ k ih =>
    rintro (hmem | ⟨_, α, δ, hδ, _, hstep⟩)
    · exact ih hmem
    · let b₀ : G.ActMin bot := (G.actMin_nonempty bot).some
      have hle := hstep b₀ (isValuePreserving_of_isSink G top hbot α b₀)
      have hz : ∀ t : reachRank G top k,
          (G.mixedTrans bot α (PMF.pure b₀) t).toReal = 0 := by
        rintro ⟨t, ht⟩; rw [hbot.mixedTrans, PMF.pure_apply_of_ne bot t (fun h ↦ ih (h ▸ ht))]; simp
      have hzero : (∑' t : reachRank G top k,
          (G.mixedTrans bot α (PMF.pure b₀) t).toReal) = 0 := by simp_rw [hz]; exact tsum_zero
      linarith

lemma reachRank_subset_optPosSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot) (n : ℕ) :
    reachRank G top n ⊆ optPosSet G top bot := fun _ hs ↦
  ⟨reachRank_subset_optSet G top n hs, fun h ↦ bot_notMem_reachRank G hbot hne n (h ▸ hs)⟩

private lemma exists_pos_lower_bound_of_finite_actMin (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfinMin : ∀ s : S, Finite (G.ActMin s)) (top : S) (U : Set S)
    (s : S) (α : PMF (G.ActMax s))
    (hpos : ∀ b : G.ActMin s, IsValuePreserving G top s α b →
      0 < ∑' t : U, (G.mixedTrans s α (PMF.pure b) t).toReal) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : G.ActMin s, IsValuePreserving G top s α b →
      δ ≤ ∑' t : U, (G.mixedTrans s α (PMF.pure b) t).toReal := by
  classical
  have _ : Finite (G.ActMin s) := hfinMin s
  let _ := Fintype.ofFinite (G.ActMin s)
  let F : Finset (G.ActMin s) := Finset.univ.filter fun b ↦ IsValuePreserving G top s α b
  by_cases hF : F.Nonempty
  · refine ⟨F.inf' hF (fun b ↦ ∑' t : U, (G.mixedTrans s α (PMF.pure b) t).toReal), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro b hb; exact hpos b (Finset.mem_filter.mp hb).2
    · intro b hb; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
  · refine ⟨1, zero_lt_one, fun b hb ↦ ?_⟩
    exact (hF ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩).elim

private lemma reachRank_stabilizes (G : ConcurrentGame.{u, v, w} S) [Finite S] (top : S) :
    reachRank G top (Nat.card S) = reachRank G top (Nat.card S - 1) := by
  classical
  let _ := Fintype.ofFinite S
  have hcard_eq : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨top⟩
  let N := Fintype.card S - 1
  have hN1 : N + 1 = Fintype.card S := Nat.sub_add_cancel hpos
  have hstep_eq : ∀ k : ℕ, reachRank G top k = reachRank G top (k + 1) →
      reachRank G top (k + 1) = reachRank G top (k + 2) := fun k hk ↦ by
    change reachRankStep G top (reachRank G top k) = reachRankStep G top (reachRank G top (k + 1))
    rw [hk]
  by_contra hne; rw [hcard_eq] at hne
  have hstrict : ∀ k ≤ N, reachRank G top k ⊂ reachRank G top (k + 1) := by
    intro k hk; refine ⟨reachRank_subset_succ G top k, fun hsub ↦ ?_⟩
    have heq_k := Set.Subset.antisymm (reachRank_subset_succ G top k) hsub
    have heq_all : ∀ j : ℕ, reachRank G top (k + j) = reachRank G top (k + j + 1) := by
      intro j; induction j with
      | zero => simpa using heq_k
      | succ m ihm =>
        have h1 : k + (m + 1) = k + m + 1 := by omega
        rw [h1]; exact hstep_eq (k + m) ihm
    have hN_eq : reachRank G top N = reachRank G top (N + 1) := by
      rw [← Nat.add_sub_of_le hk]; exact heq_all (N - k)
    exact hne (hN1 ▸ hN_eq.symm)
  have hcard_bound : ∀ k ≤ N + 1, (reachRank G top 0).toFinset.card + k ≤
      (reachRank G top k).toFinset.card := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have h1 := Finset.card_lt_card
        (Set.toFinset_ssubset_toFinset.mpr (hstrict m (Nat.succ_le_succ_iff.mp hm)))
      have h2 := ihm (Nat.le_of_succ_le hm); omega
  have h0 : (reachRank G top 0).toFinset.card = 1 := by
    rw [reachRank, Set.toFinset_singleton, Finset.card_singleton]
  have hfin := hcard_bound (N + 1) le_rfl
  have huniv : (reachRank G top (N + 1)).toFinset.card ≤ Fintype.card S := Finset.card_le_univ _
  omega

private lemma exists_valuePreserving_disjoint_of_notMem_reachRankStep
    (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (top : S) (R : Set S)
    {s : S} (hs_opt : s ∈ optSet G top) (hs_not : s ∉ reachRankStep G top R)
    {α : PMF (G.ActMax s)} (hop : IsOptPreserving G top s α) :
    ∃ b : G.ActMin s, IsValuePreserving G top s α b ∧
      ∑' t : R, (G.mixedTrans s α (PMF.pure b) t).toReal = 0 := by
  by_contra! hall
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_lower_bound_of_finite_actMin G hfinMin top R s α
    fun b hvp ↦ lt_of_le_of_ne (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg) (Ne.symm (hall b hvp))
  exact hs_not (Or.inr ⟨hs_opt, α, δ, hδ, hop, hδ_le⟩)

private noncomputable def trapReachRankMin (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (top : S) (R : Set S)
    (hR : reachRankStep G top R = R) (σ : StrategyMax G) : StrategyMin G := by
  classical
  refine fun h ↦
    if hcond : h.lastState ∈ optSet G top \ R ∧ IsOptPreserving G top h.lastState (σ h) then
      PMF.pure (exists_valuePreserving_disjoint_of_notMem_reachRankStep G hfinMin top R
        hcond.1.1 (by rw [hR]; exact hcond.1.2) hcond.2).choose
    else PMF.pure (G.actMin_nonempty h.lastState).some

private lemma trapReachRankMin_single_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (top : S) (R : Set S)
    (hR : reachRankStep G top R = R) (σ : StrategyMax G)
    {s : S} (hs : s ∈ optSet G top \ R) (hop : IsOptPreserving G top s (σ (History.single s))) :
    ∃ b₀ : G.ActMin s,
      trapReachRankMin G hfinMin top R hR σ (History.single s) = PMF.pure b₀ ∧
      IsValuePreserving G top s (σ (History.single s)) b₀ ∧
      ∑' t : R, (G.mixedTrans s (σ (History.single s)) (PMF.pure b₀) t).toReal = 0 := by
  classical
  refine ⟨(exists_valuePreserving_disjoint_of_notMem_reachRankStep G hfinMin top R
    hs.1 (by rw [hR]; exact hs.2) hop).choose, ?_,
    (exists_valuePreserving_disjoint_of_notMem_reachRankStep G hfinMin top R
      hs.1 (by rw [hR]; exact hs.2) hop).choose_spec⟩
  dsimp only [trapReachRankMin]; exact dite_eq_left ⟨hs, hop⟩

private lemma playProb_trapReachRankMin_eq_zero (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top : S} (htop : G.IsSink top)
    (R : Set S) (hR : reachRankStep G top R = R) (htopR : top ∈ R) :
    ∀ (n : ℕ) (s : S) (σ : StrategyMax G),
      s ∈ optSet G top \ R → IsOptimalMax G (reachTarget G top) s σ →
      playProb G s σ (trapReachRankMin G hfinMin top R hR σ) (reachWithinTarget G top n) = 0 := by
  classical
  intro n; induction n with
  | zero =>
    intro s σ hs _; rw [playProb_reachWithinSet_zero, ite_eq_right]; rintro rfl; exact hs.2 htopR
  | succ m ih =>
    intro s σ hs hopt
    have hs_ne : s ≠ top := fun h ↦ hs.2 (h ▸ htopR)
    rw [playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hs_ne)]
    obtain ⟨hop, hsucc_opt⟩ := isOptPreserving_of_isOptimalMax G hfinMin htop hopt
    obtain ⟨b₀, hπ_eq, hvp_b₀, hdisj_b₀⟩ :=
      trapReachRankMin_single_of_mem G hfinMin top R hR σ hs hop
    let α₀ : PMF (G.ActMax s) := σ (History.single s)
    let β₀ : PMF (G.ActMin s) := trapReachRankMin G hfinMin top R hR σ (History.single s)
    change expect α₀ (fun a ↦ expect β₀ fun b ↦ expect (G.trans s a b) fun s₁ ↦
      playProb G s₁ (shiftMax σ ⟨s, a, b⟩)
        (shiftMin (trapReachRankMin G hfinMin top R hR σ) ⟨s, a, b⟩)
        (reachWithinTarget G top m)) = 0
    refine (tsum_congr fun a ↦ ?_).trans (expect_const α₀ 0)
    dsimp only
    by_cases ha : a ∈ α₀.support
    · congr 1
      have hβ₀ : β₀ = PMF.pure b₀ := hπ_eq
      rw [hβ₀, expect_pure]
      refine (tsum_congr fun t ↦ ?_).trans (expect_const (G.trans s a b₀) 0)
      dsimp only
      by_cases ht : t ∈ (G.trans s a b₀).support
      · congr 1
        have ht_opt : t ∈ optSet G top := (hop b₀).2 hvp_b₀ a ha t ht
        have ht_notR : t ∉ R := by
          intro htR
          have hsum_t : (G.mixedTrans s α₀ (PMF.pure b₀) t).toReal = 0 := by
            have hle := ((summable_toReal_pmf (G.mixedTrans s α₀ (PMF.pure b₀))).subtype
              (· ∈ R)).le_tsum ⟨t, htR⟩ (fun _ _ ↦ ENNReal.toReal_nonneg)
            dsimp only [Function.comp_apply] at hle
            have hdisj' :
                (∑' i : {x // x ∈ R}, (G.mixedTrans s α₀ (PMF.pure b₀) i.1).toReal) = 0 :=
              hdisj_b₀
            linarith [ENNReal.toReal_nonneg (a := G.mixedTrans s α₀ (PMF.pure b₀) t)]
          have hmix_zero : G.mixedTrans s α₀ (PMF.pure b₀) t = 0 := by
            rw [ENNReal.toReal_eq_zero_iff] at hsum_t
            exact hsum_t.resolve_right (PMF.apply_ne_top _ t)
          have hsupp : t ∈ (G.mixedTrans s α₀ (PMF.pure b₀)).support := by
            rw [ConcurrentGame.mixedTrans_pure_right, PMF.mem_support_bind_iff]; exact ⟨a, ha, ht⟩
          exact (PMF.mem_support_iff _ t).mp hsupp hmix_zero
        have hshift_π : shiftMin (trapReachRankMin G hfinMin top R hR σ) ⟨s, a, b₀⟩ =
            trapReachRankMin G hfinMin top R hR (shiftMax σ ⟨s, a, b₀⟩) := rfl
        rw [hshift_π]
        exact ih t (shiftMax σ ⟨s, a, b₀⟩) ⟨ht_opt, ht_notR⟩ (hsucc_opt b₀ hvp_b₀ a ha t ht)
      · have h0 : G.trans s a b₀ t = 0 := (PMF.apply_eq_zero_iff _ t).mpr ht; rw [h0]; simp
    · have h0 : α₀ a = 0 := (PMF.apply_eq_zero_iff _ a).mpr ha; rw [h0]; simp

/-- **Lemma 3 (`lemma:R=S0+`, `esparza.tex:906-923`)**: in a finite-state game with finite Min
action sets where $\bot$ is the unique value-$0$ state, the rank set $R(|S|-1)$ coincides with
$S_0^+ = S_0 \setminus \{\bot\}$. -/
theorem reachRank_eq_optPosSet (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot}) :
    reachRank G top (Nat.card S - 1) = optPosSet G top bot := by
  refine Set.Subset.antisymm (reachRank_subset_optPosSet G hbot hne _)
    fun s₀ ⟨hs₀_opt, hs₀_bot⟩ ↦ ?_
  by_contra hs₀_notR
  let R := reachRank G top (Nat.card S - 1)
  have hpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨top⟩, inferInstance⟩
  have hR : reachRankStep G top R = R := by
    have hstab := reachRank_stabilizes G top; rwa [← Nat.sub_add_cancel hpos] at hstab
  have htopR : top ∈ R := reachRank_mono G top (Nat.zero_le _) (Set.mem_singleton top)
  rcases hs₀_opt with ⟨σ, hσ⟩
  let π := trapReachRankMin G hfinMin top R hR σ
  have hlim := tendsto_playProb_reachWithinSet G s₀ σ π {top}
  have h0 : ∀ n : ℕ, playProb G s₀ σ π (reachWithinTarget G top n) = 0 := fun n ↦
    playProb_trapReachRankMin_eq_zero G hfinMin htop R hR htopR n s₀ σ ⟨⟨σ, hσ⟩, hs₀_notR⟩ hσ
  simp_rw [h0] at hlim
  have hprob0 : playProb G s₀ σ π (reachTarget G top) = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have hval0 : gameVal G (reachTarget G top) s₀ = 0 :=
    le_antisymm (((isOptimalMax_iff _ _ _ _).mp hσ π).trans hprob0.le)
      (gameVal_nonneg G (reachTarget G top) s₀)
  have hmem0 : s₀ ∈ zeroValSet G top := hval0
  rw [hzero, Set.mem_singleton_iff] at hmem0; exact hs₀_bot hmem0

lemma exists_optPos_rank_witness (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot})
    {s : S} (hs : s ∈ optPosSet G top bot) (hs_top : s ≠ top) :
    ∃ (m : ℕ) (α : PMF (G.ActMax s)) (δ : ℝ),
      m + 1 ≤ Nat.card S - 1 ∧
      s ∈ reachRank G top (m + 1) ∧
      s ∉ reachRank G top m ∧
      0 < δ ∧
      IsOptPreserving G top s α ∧
      ∀ b : G.ActMin s, IsValuePreserving G top s α b →
        δ ≤ ∑' t : reachRank G top m, (G.mixedTrans s α (PMF.pure b) t).toReal := by
  classical
  have hex : ∃ k : ℕ, s ∈ reachRank G top k :=
    ⟨Nat.card S - 1, (reachRank_eq_optPosSet G hfinMin htop hbot hne hzero).symm ▸ hs⟩
  let k := Nat.find hex
  have hk_mem : s ∈ reachRank G top k := Nat.find_spec hex
  have hk_le : k ≤ Nat.card S - 1 :=
    Nat.find_min' hex ((reachRank_eq_optPosSet G hfinMin htop hbot hne hzero).symm ▸ hs)
  cases hk_eq : k with
  | zero => rw [hk_eq] at hk_mem; exact (hs_top (Set.mem_singleton_iff.mp hk_mem)).elim
  | succ m =>
    rw [hk_eq] at hk_mem hk_le
    have hnot_m : s ∉ reachRank G top m := Nat.find_min hex (by omega : m < k)
    rcases hk_mem with hm | ⟨_, α, δ, hδ, hop, hstep⟩
    · exact (hnot_m hm).elim
    · exact ⟨m, α, δ, hk_le, Or.inr ⟨hs.1, α, δ, hδ, hop, hstep⟩, hnot_m, hδ, hop, hstep⟩

/-- Memoryless witness action distribution $\sigma_0$ on $S_0^+$ (`esparza.tex:925`). -/
noncomputable def optPosWitnessAction (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot})
    (s : S) : PMF (G.ActMax s) := by
  classical
  exact if hs : s ∈ optPosSet G top bot then
    if hs_top : s = top then PMF.pure (G.actMax_nonempty s).some
    else (exists_optPos_rank_witness G hfinMin htop hbot hne hzero hs hs_top).choose_spec.choose
  else PMF.pure (G.actMax_nonempty s).some

/-- Uniform step-probability lower bound $\delta = \min(1, \min_{s \in S_0^+ \setminus \{\top\}}
\delta_s) > 0$ (`esparza.tex:904`). -/
noncomputable def optPosWitnessBound (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot}) : ℝ := by
  classical
  let _ := Fintype.ofFinite S
  let F : Finset S := Finset.univ.filter fun s ↦ s ∈ optPosSet G top bot ∧ s ≠ top
  exact if hF : F.Nonempty then
    min 1 (F.inf' hF fun s ↦
      if hs : s ∈ optPosSet G top bot ∧ s ≠ top then
        (exists_optPos_rank_witness G hfinMin htop hbot hne hzero
          hs.1 hs.2).choose_spec.choose_spec.choose
      else 1)
  else 1

lemma optPosWitnessBound_pos (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot}) :
    0 < optPosWitnessBound G hfinMin htop hbot hne hzero := by
  classical
  dsimp only [optPosWitnessBound]; split_ifs with hF
  · refine lt_min zero_lt_one ?_; rw [Finset.lt_inf'_iff]; intro s hs
    have hs' := (Finset.mem_filter.mp hs).2; rw [dite_eq_left hs']
    exact (exists_optPos_rank_witness G hfinMin htop hbot hne hzero
      hs'.1 hs'.2).choose_spec.choose_spec.choose_spec.2.2.2.1
  · exact zero_lt_one

lemma optPosWitnessBound_le_one (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot}) :
    optPosWitnessBound G hfinMin htop hbot hne hzero ≤ 1 := by
  classical
  dsimp only [optPosWitnessBound]; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma optPosWitnessAction_isOptPreserving (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot})
    {s : S} (hs : s ∈ optPosSet G top bot) :
    IsOptPreserving G top s (optPosWitnessAction G hfinMin htop hbot hne hzero s) := by
  classical
  dsimp only [optPosWitnessAction]; rw [dite_eq_left hs]; split_ifs with hs_top
  · subst hs_top; exact isOptPreserving_of_isSink G s htop (top_mem_optSet G s) _
  · exact (exists_optPos_rank_witness G hfinMin htop hbot hne hzero
      hs hs_top).choose_spec.choose_spec.choose_spec.2.2.2.2.1

private lemma optPosWitnessAction_rank_step (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (hzero : zeroValSet G top = {bot})
    {s : S} (hs : s ∈ optPosSet G top bot) (hs_top : s ≠ top) :
    ∃ m : ℕ, m + 1 ≤ Nat.card S - 1 ∧
      s ∈ reachRank G top (m + 1) ∧
      s ∉ reachRank G top m ∧
      ∀ b : G.ActMin s,
        IsValuePreserving G top s (optPosWitnessAction G hfinMin htop hbot hne hzero s) b →
        optPosWitnessBound G hfinMin htop hbot hne hzero ≤
          ∑' t : reachRank G top m,
            (G.mixedTrans s (optPosWitnessAction G hfinMin htop hbot hne hzero s)
              (PMF.pure b) t).toReal := by
  classical
  let _ := Fintype.ofFinite S
  have hex := exists_optPos_rank_witness G hfinMin htop hbot hne hzero hs hs_top
  refine ⟨hex.choose, hex.choose_spec.choose_spec.choose_spec.1,
    hex.choose_spec.choose_spec.choose_spec.2.1,
    hex.choose_spec.choose_spec.choose_spec.2.2.1, fun b hvp ↦ ?_⟩
  have hact : optPosWitnessAction G hfinMin htop hbot hne hzero s = hex.choose_spec.choose := by
    dsimp only [optPosWitnessAction]; rw [dite_eq_left hs, dite_eq_right hs_top]
  rw [hact] at hvp ⊢
  have hδ_le := hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2 b hvp
  let F : Finset S := Finset.univ.filter fun x ↦ x ∈ optPosSet G top bot ∧ x ≠ top
  have hsF : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, hs_top⟩
  have hbound_le : optPosWitnessBound G hfinMin htop hbot hne hzero ≤
      hex.choose_spec.choose_spec.choose := by
    dsimp only [optPosWitnessBound]; rw [dite_eq_left ⟨s, hsF⟩]; refine (min_le_right _ _).trans ?_
    have hinf := Finset.inf'_le (fun x ↦ if hx : x ∈ optPosSet G top bot ∧ x ≠ top then
      (exists_optPos_rank_witness G hfinMin htop hbot hne hzero
        hx.1 hx.2).choose_spec.choose_spec.choose else 1) hsF
    rwa [dite_eq_left ⟨hs, hs_top⟩] at hinf
  exact hbound_le.trans hδ_le

/-- Plays staying in $S_0^+ \setminus \{\top\}$ with only value-preserving Min actions from
stage $N$ onward. -/
def stayOptPosFromEvent (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (N : ℕ) : Set (Play G) :=
  {ω : Play G | ∀ k ≥ N,
    (ω k).state ∈ optPosSet G top bot ∧ (ω k).state ≠ top ∧
    IsValuePreserving G top (ω k).state
      (optPosWitnessAction G hfinMin htop hbot hne hzero (ω k).state) (ω k).actMin}

lemma stayOptPosFromEvent_def (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (N : ℕ) :
    stayOptPosFromEvent G hfinMin htop hbot hne hzero N =
      {ω : Play G | ∀ k ≥ N,
        (ω k).state ∈ optPosSet G top bot ∧ (ω k).state ≠ top ∧
        IsValuePreserving G top (ω k).state
          (optPosWitnessAction G hfinMin htop hbot hne hzero (ω k).state) (ω k).actMin} :=
  rfl

/-- Plays eventually remaining in $S_0^+$ with only value-preserving Min actions that never
visit $\top$ (`esparza.tex:929`). -/
def stuckInOptPosEvent (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) : Set (Play G) :=
  {ω : Play G | (∀ k : ℕ, (ω k).state ≠ top) ∧
    ∃ N : ℕ, ∀ k ≥ N, (ω k).state ∈ optPosSet G top bot ∧
      IsValuePreserving G top (ω k).state
        (optPosWitnessAction G hfinMin htop hbot hne hzero (ω k).state) (ω k).actMin}

private def stayOptPosWithin (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (α₀ : ∀ s : S, PMF (G.ActMax s)) (M : ℕ) : Set (Play G) :=
  {ω : Play G | ∀ k ≤ M,
    (ω k).state ∈ optPosSet G top bot ∧ (ω k).state ≠ top ∧
    IsValuePreserving G top (ω k).state (α₀ (ω k).state) (ω k).actMin}

private lemma measurableSet_stayOptPosWithin (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (α₀ : ∀ s : S, PMF (G.ActMax s)) (M : ℕ) :
    MeasurableSet (stayOptPosWithin G top bot α₀ M) := by
  have heq : stayOptPosWithin G top bot α₀ M =
      ⋂ k ∈ Finset.range (M + 1), (fun ω : Play G ↦ ω k) ⁻¹' {z : Step G |
        z.state ∈ optPosSet G top bot ∧ z.state ≠ top ∧
        IsValuePreserving G top z.state (α₀ z.state) z.actMin} := by
    ext ω; simp [stayOptPosWithin]
  rw [heq]; exact Finset.measurableSet_biInter _ fun k _ ↦ (measurable_pi_apply k) trivial

private lemma measurableSet_stayOptPosFromEvent (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (N : ℕ) :
    MeasurableSet (stayOptPosFromEvent G hfinMin htop hbot hne hzero N) := by
  have heq : stayOptPosFromEvent G hfinMin htop hbot hne hzero N =
      ⋂ k : ℕ, (fun ω : Play G ↦ ω k) ⁻¹' {z : Step G | N ≤ k →
        z.state ∈ optPosSet G top bot ∧ z.state ≠ top ∧
        IsValuePreserving G top z.state
          (optPosWitnessAction G hfinMin htop hbot hne hzero z.state) z.actMin} := by
    ext ω; simp [stayOptPosFromEvent]
  rw [heq]; exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) trivial

private lemma stayOptPosWithin_mono (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (α₀ : ∀ s : S, PMF (G.ActMax s)) {M N : ℕ} (h : M ≤ N) :
    stayOptPosWithin G top bot α₀ N ⊆ stayOptPosWithin G top bot α₀ M :=
  fun _ hω k hk ↦ hω k (hk.trans h)

private lemma playProb_stayOptPosWithin_of_notMem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (α₀ : ∀ s : S, PMF (G.ActMax s)) {s : S} (hs : s ∉ optPosSet G top bot)
    (σ : StrategyMax G) (π : StrategyMin G) (M : ℕ) :
    playProb G s σ π (stayOptPosWithin G top bot α₀ M) = 0 := by
  refine le_antisymm ?_ (playProb_nonneg G s σ π _)
  have hsub : stayOptPosWithin G top bot α₀ M ⊆
      {ω : Play G | (ω 0).state = s}ᶜ := fun ω hω h0 ↦ hs (h0 ▸ (hω 0 (Nat.zero_le M)).1)
  have hmeas : MeasurableSet {ω : Play G | (ω 0).state = s} := by
    change MeasurableSet ((fun ω : Play G ↦ (ω 0).state) ⁻¹' {s})
    exact (Measurable.comp (g := fun z : Step G ↦ z.state) (f := fun ω : Play G ↦ ω 0)
      (fun _ _ ↦ trivial) (measurable_pi_apply 0)) trivial
  exact (playProb_mono G s σ π hsub).trans_eq
    (by rw [playProb_compl G s σ π hmeas, playProb_state_zero]; ring)

private lemma playProb_stayOptPosWithin_succ_step (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (α₀ : ∀ s : S, PMF (G.ActMax s)) (M : ℕ)
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) :
    playProb G s σ π (stayOptPosWithin G top bot α₀ (M + 1)) =
      expect (σ (History.single s)) (fun a ↦
        expect (π (History.single s)) (fun b ↦
          expect (G.trans s a b) (fun s₁ ↦
            @ite _ (s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s (α₀ s) b)
              (Classical.propDecidable _)
              (playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                (stayOptPosWithin G top bot α₀ M))
              0))) := by
  classical
  rw [playProb_step G s σ π (measurableSet_stayOptPosWithin G top bot α₀ (M + 1))]
  refine tsum_congr fun a ↦ congrArg _ (tsum_congr fun b ↦ congrArg _ (tsum_congr fun s₁ ↦ ?_))
  dsimp only; congr 1
  by_cases hcond : s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s (α₀ s) b
  · rw [ite_eq_left hcond]; congr 1; ext ω
    simp only [Set.mem_preimage, stayOptPosWithin, Set.mem_ofPred_eq]
    refine ⟨fun h k hk ↦ h (k + 1) (Nat.succ_le_succ hk), fun h k hk ↦ ?_⟩
    cases k with
    | zero => exact hcond
    | succ j => exact h j (Nat.succ_le_succ_iff.mp hk)
  · rw [ite_eq_right hcond]
    have hempty : consPlay (⟨s, a, b⟩ : Step G) ⁻¹' stayOptPosWithin G top bot α₀ (M + 1) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, stayOptPosWithin, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      intro h; exact hcond (h 0 (Nat.zero_le (M + 1)))
    rw [hempty, playProb_def]; simp

private lemma playProb_stayOptPosWithin_rank_bound (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) :
    ∀ (m : ℕ), m ≤ Nat.card S - 1 →
      ∀ (M : ℕ) (C : ℝ), 0 ≤ C → C ≤ 1 →
        (∀ (s₁ : S), s₁ ∈ optPosSet G top bot →
          ∀ (σ₁ : StrategyMax G) (π₁ : StrategyMin G),
            (∀ h : History G, h.lastState ∈ optPosSet G top bot →
              σ₁ h = optPosWitnessAction G hfinMin htop hbot hne hzero h.lastState) →
            playProb G s₁ σ₁ π₁
              (stayOptPosWithin G top bot
                (optPosWitnessAction G hfinMin htop hbot hne hzero) M) ≤ C) →
        ∀ (s : S), s ∈ reachRank G top m →
          ∀ (σ : StrategyMax G) (π : StrategyMin G),
            (∀ h : History G, h.lastState ∈ optPosSet G top bot →
              σ h = optPosWitnessAction G hfinMin htop hbot hne hzero h.lastState) →
            playProb G s σ π
              (stayOptPosWithin G top bot
                (optPosWitnessAction G hfinMin htop hbot hne hzero) (M + m)) ≤
              (1 - (optPosWitnessBound G hfinMin htop hbot hne hzero) ^ m) * C := by
  classical
  let σ₀ := optPosWitnessAction G hfinMin htop hbot hne hzero
  let δ := optPosWitnessBound G hfinMin htop hbot hne hzero
  have hδ0 : 0 < δ := optPosWitnessBound_pos G hfinMin htop hbot hne hzero
  have hδ1 : δ ≤ 1 := optPosWitnessBound_le_one G hfinMin htop hbot hne hzero
  intro m
  induction m with
  | zero =>
    intro _ M C _ _ _ s hs σ π _
    rw [reachRank, Set.mem_singleton_iff] at hs; rcases hs with rfl
    rw [pow_zero, sub_self, zero_mul, add_zero]
    have hsub : stayOptPosWithin G s bot σ₀ M ⊆
        {ω : Play G | (ω 0).state = s}ᶜ := fun ω hω h0 ↦ (hω 0 (Nat.zero_le M)).2.1 h0
    have hmeas : MeasurableSet {ω : Play G | (ω 0).state = s} := by
      change MeasurableSet ((fun ω : Play G ↦ (ω 0).state) ⁻¹' {s})
      exact (Measurable.comp (g := fun z : Step G ↦ z.state) (f := fun ω : Play G ↦ ω 0)
        (fun _ _ ↦ trivial) (measurable_pi_apply 0)) trivial
    exact (playProb_mono G s σ π hsub).trans_eq
      (by rw [playProb_compl G s σ π hmeas, playProb_state_zero]; ring)
  | succ m ih =>
    intro hm1 M C hC0 hC1 hM s hs σ π hσ
    by_cases hs_m : s ∈ reachRank G top m
    · have hmono : playProb G s σ π (stayOptPosWithin G top bot σ₀ (M + (m + 1))) ≤
          (1 - δ ^ m) * C :=
        (playProb_mono G s σ π (stayOptPosWithin_mono G top bot σ₀ (by omega))).trans
          (ih (Nat.le_of_succ_le hm1) M C hC0 hC1 hM s hs_m σ π hσ)
      have hpow : δ ^ (m + 1) ≤ δ ^ m := pow_le_pow_of_le_one hδ0.le hδ1 (Nat.le_succ m)
      exact hmono.trans (mul_le_mul_of_nonneg_right (by linarith) hC0)
    · have hs_optPos : s ∈ optPosSet G top bot := reachRank_subset_optPosSet G hbot hne (m + 1) hs
      have hs_top : s ≠ top := fun h ↦ hs_m (reachRank_mono G top (Nat.zero_le m) (h ▸ rfl))
      have hrank_prop : ∀ b : G.ActMin s, IsValuePreserving G top s (σ₀ s) b →
          δ ≤ ∑' t : reachRank G top m, (G.mixedTrans s (σ₀ s) (PMF.pure b) t).toReal := by
        obtain ⟨m', _, hm'_mem, hm'_not, hstep'⟩ :=
          optPosWitnessAction_rank_step G hfinMin htop hbot hne hzero hs_optPos hs_top
        have hm_eq : m' = m := by
          by_contra hne_m; rcases lt_or_gt_of_ne hne_m with hlt | hgt
          · exact hs_m (reachRank_mono G top (Nat.succ_le_of_lt hlt) hm'_mem)
          · exact hm'_not (reachRank_mono G top (Nat.succ_le_of_lt hgt) hs)
        subst hm_eq; exact hstep'
      have hrew_M : M + (m + 1) = (M + m) + 1 := by omega
      rw [hrew_M, playProb_stayOptPosWithin_succ_step, hσ (History.single s) hs_optPos]
      let α₀ : PMF (G.ActMax s) := σ₀ s
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      dsimp only [History.single_lastState]
      change expect α₀ (fun a : G.ActMax s ↦ expect β₀ fun b : G.ActMin s ↦
        expect (G.trans s a b) fun s₁ ↦
          @ite ℝ (s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s α₀ b)
            (Classical.propDecidable _)
            (playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (stayOptPosWithin G top bot σ₀ (M + m)))
            0) ≤ (1 - δ ^ (m + 1)) * C
      rw [expect_comm α₀ β₀ (C := 1) (f := fun a b ↦
        expect (G.trans s a b) fun s₁ ↦
          @ite ℝ (s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s α₀ b)
            (Classical.propDecidable _)
            (playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (stayOptPosWithin G top bot σ₀ (M + m)))
            0) fun a b ↦ abs_expect_le _ fun s₁ ↦ by
        split_ifs
        · rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]; exact playProb_le_one _ _ _ _ _
        · simp]
      have h_b : ∀ b : G.ActMin s, expect α₀ (fun a ↦ expect (G.trans s a b) fun s₁ ↦
          @ite ℝ (s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s α₀ b)
            (Classical.propDecidable _)
            (playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
              (stayOptPosWithin G top bot σ₀ (M + m)))
            0) ≤ (1 - δ ^ (m + 1)) * C := by
        intro b; by_cases hvp : IsValuePreserving G top s α₀ b
        · have hcond : s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s α₀ b :=
            ⟨hs_optPos, hs_top, hvp⟩
          simp_rw [ite_eq_left hcond]
          have hshift_σ : ∀ a : G.ActMax s, ∀ h : History G, h.lastState ∈ optPosSet G top bot →
              shiftMax σ ⟨s, a, b⟩ h = σ₀ h.lastState :=
            fun a h hh ↦ hσ (History.consStep ⟨s, a, b⟩ h) hh
          let f_ub : S → ℝ := fun s₁ ↦ if s₁ ∈ reachRank G top m then (1 - δ ^ m) * C else C
          have hf_ub_bdd : ∀ s₁ : S, |f_ub s₁| ≤ 1 := by
            intro s₁; dsimp only [f_ub]
            have hpow0 : 0 ≤ δ ^ m := pow_nonneg hδ0.le m
            have hpow1 : δ ^ m ≤ 1 := pow_le_one₀ hδ0.le hδ1
            split_ifs
            · rw [abs_of_nonneg (mul_nonneg (by linarith) hC0)]; nlinarith
            · rw [abs_of_nonneg hC0]; exact hC1
          have hstep_s₁ : ∀ (a : G.ActMax s) (s₁ : S),
              playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                (stayOptPosWithin G top bot σ₀ (M + m)) ≤ f_ub s₁ := by
            intro a s₁; dsimp only [f_ub]; split_ifs with hs₁_m
            · exact ih (Nat.le_of_succ_le hm1) M C hC0 hC1 hM s₁ hs₁_m
                (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩) (hshift_σ a)
            · by_cases hs₁_optPos : s₁ ∈ optPosSet G top bot
              · exact (playProb_mono G s₁ _ _
                  (stayOptPosWithin_mono G top bot σ₀ (Nat.le_add_right M m))).trans
                  (hM s₁ hs₁_optPos (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩) (hshift_σ a))
              · rw [playProb_stayOptPosWithin_of_notMem G top bot σ₀ hs₁_optPos]; exact hC0
          have hexp_le : expect α₀ (fun a ↦ expect (G.trans s a b) (fun s₁ ↦
                playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                  (stayOptPosWithin G top bot σ₀ (M + m)))) ≤
              expect (G.mixedTrans s α₀ (PMF.pure b)) f_ub := by
            rw [G.expect_mixedTrans_eq s α₀ (PMF.pure b) hf_ub_bdd]; simp_rw [expect_pure]
            refine expect_le_of_le α₀ (C := 1)
              (fun a ↦ abs_expect_le _ fun s₁ ↦ by
                rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]; exact playProb_le_one _ _ _ _ _)
              (fun a ↦ abs_expect_le _ hf_ub_bdd)
              fun a ↦ expect_le_of_le (G.trans s a b) (C := 1) (fun s₁ ↦ by
                rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]; exact playProb_le_one _ _ _ _ _)
                hf_ub_bdd (hstep_s₁ a)
          let μ := G.mixedTrans s α₀ (PMF.pure b)
          have hf_eq : f_ub = fun s₁ ↦ C - if s₁ ∈ reachRank G top m then (δ ^ m * C) else 0 := by
            funext s₁; dsimp only [f_ub]; split_ifs <;> ring
          have hexp_f : expect μ f_ub =
              C - (δ ^ m * C) * ∑' t : reachRank G top m, (μ t).toReal := by
            rw [hf_eq, expect_sub μ (C := 1) (fun _ ↦ by rw [abs_of_nonneg hC0]; exact hC1)
              (fun s₁ ↦ by
                split_ifs
                · rw [abs_of_nonneg (mul_nonneg (pow_nonneg hδ0.le m) hC0)]
                  have hpow1 : δ ^ m ≤ 1 := pow_le_one₀ hδ0.le hδ1; nlinarith
                · simp), expect_const]
            congr 1
            have hind :
                (fun x : S ↦ (μ x).toReal * if x ∈ reachRank G top m then δ ^ m * C else 0) =
                (reachRank G top m).indicator (fun x ↦ (μ x).toReal * (δ ^ m * C)) := by
              ext x; simp [Set.indicator_apply]
            rw [expect_def, hind,
              ← tsum_subtype (reachRank G top m) (fun x ↦ (μ x).toReal * (δ ^ m * C)),
              tsum_mul_right, mul_comm]
          have hprob_ge : δ ≤ ∑' t : reachRank G top m, (μ t).toReal := hrank_prop b hvp
          have hpow0 : 0 ≤ δ ^ m := pow_nonneg hδ0.le m
          have hmul_le :
              δ ^ (m + 1) * C ≤ (δ ^ m * C) * ∑' t : reachRank G top m, (μ t).toReal := by
            rw [pow_succ']; linarith [mul_le_mul_of_nonneg_right hprob_ge (mul_nonneg hpow0 hC0)]
          have hfinal : C - (δ ^ m * C) * ∑' t : reachRank G top m, (μ t).toReal ≤
              (1 - δ ^ (m + 1)) * C := by
            have h1 : (1 - δ ^ (m + 1)) * C = C - δ ^ (m + 1) * C := by ring
            linarith
          exact hexp_le.trans (hexp_f.le.trans hfinal)
        · have hcond_false :
              ¬ (s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s α₀ b) :=
            fun h ↦ hvp h.2.2
          have h_ite : ∀ (a : G.ActMax s) (s₁ : S),
              @ite ℝ (s ∈ optPosSet G top bot ∧ s ≠ top ∧ IsValuePreserving G top s α₀ b)
                (Classical.propDecidable _)
                (playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                  (stayOptPosWithin G top bot σ₀ (M + m)))
                0 = 0 := fun _ _ ↦ ite_eq_right hcond_false
          simp_rw [h_ite, expect_const]
          have hpow1 : δ ^ (m + 1) ≤ 1 := pow_le_one₀ hδ0.le hδ1; exact mul_nonneg (by linarith) hC0
      refine (expect_le_of_le β₀ (C := 1)
        (fun b ↦ abs_expect_le _ fun a ↦ abs_expect_le _ fun s₁ ↦ by
          split_ifs
          · rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]; exact playProb_le_one _ _ _ _ _
          · simp)
        (fun _ ↦ by
          have hpow0 : 0 ≤ δ ^ (m + 1) := pow_nonneg hδ0.le (m + 1)
          have hpow1 : δ ^ (m + 1) ≤ 1 := pow_le_one₀ hδ0.le hδ1
          rw [abs_of_nonneg (mul_nonneg (by linarith) hC0)]; nlinarith)
        h_b).trans_eq (expect_const β₀ _)

private lemma playProb_stayOptPosFromEvent_zero_eq_zero (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (σ : StrategyMax G) (π : StrategyMin G)
    (hσ : ∀ h : History G, h.lastState ∈ optPosSet G top bot →
      σ h = optPosWitnessAction G hfinMin htop hbot hne hzero h.lastState) (s : S) :
    playProb G s σ π (stayOptPosFromEvent G hfinMin htop hbot hne hzero 0) = 0 := by
  let σ₀ := optPosWitnessAction G hfinMin htop hbot hne hzero
  let δ := optPosWitnessBound G hfinMin htop hbot hne hzero
  have hδ0 : 0 < δ := optPosWitnessBound_pos G hfinMin htop hbot hne hzero
  have hδ1 : δ ≤ 1 := optPosWitnessBound_le_one G hfinMin htop hbot hne hzero
  let K := Nat.card S - 1
  have hcard_ge2 : 2 ≤ Nat.card S := by
    have _ : Nontrivial S := ⟨⟨top, bot, hne⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial S›
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  have hpowK_pos : 0 < δ ^ K := pow_pos hδ0 K
  have hpowK_le1 : δ ^ K ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hblock : ∀ j : ℕ, ∀ s₀ : S, ∀ (σ' : StrategyMax G) (π' : StrategyMin G),
      (∀ h : History G, h.lastState ∈ optPosSet G top bot → σ' h = σ₀ h.lastState) →
      playProb G s₀ σ' π' (stayOptPosWithin G top bot σ₀ ((j + 1) * K)) ≤
        (1 - δ ^ K) ^ (j + 1) := by
    intro j; induction j with
    | zero =>
      intro s₀ σ' π' hσ'; rw [zero_add, one_mul, pow_one]
      by_cases hs₀ : s₀ ∈ optPosSet G top bot
      · have hs₀_R : s₀ ∈ reachRank G top K :=
          (reachRank_eq_optPosSet G hfinMin htop hbot hne hzero).symm ▸ hs₀
        simpa using playProb_stayOptPosWithin_rank_bound G hfinMin htop hbot hne hzero K le_rfl
          0 (C := 1) zero_le_one le_rfl (fun _ _ _ _ _ ↦ playProb_le_one _ _ _ _ _)
          s₀ hs₀_R σ' π' hσ'
      · rw [playProb_stayOptPosWithin_of_notMem G top bot σ₀ hs₀]; linarith
    | succ m ih =>
      intro s₀ σ' π' hσ'
      by_cases hs₀ : s₀ ∈ optPosSet G top bot
      · have hs₀_R : s₀ ∈ reachRank G top K :=
          (reachRank_eq_optPosSet G hfinMin htop hbot hne hzero).symm ▸ hs₀
        have hC0 : 0 ≤ (1 - δ ^ K) ^ (m + 1) := pow_nonneg (by linarith) (m + 1)
        have hC1 : (1 - δ ^ K) ^ (m + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hstep := playProb_stayOptPosWithin_rank_bound G hfinMin htop hbot hne hzero K le_rfl
          ((m + 1) * K) (C := (1 - δ ^ K) ^ (m + 1)) hC0 hC1
          (fun s₁ _ σ₁ π₁ hσ₁ ↦ ih s₁ σ₁ π₁ hσ₁) s₀ hs₀_R σ' π' hσ'
        have hidx : (m + 1) * K + K = (m + 1 + 1) * K := by ring
        rw [hidx] at hstep; simpa [pow_succ'] using hstep
      · rw [playProb_stayOptPosWithin_of_notMem G top bot σ₀ hs₀]; exact pow_nonneg (by linarith) _
  refine le_antisymm ?_ (playProb_nonneg _ _ _ _ _)
  have hle_j : ∀ j : ℕ,
      playProb G s σ π (stayOptPosFromEvent G hfinMin htop hbot hne hzero 0) ≤
        (1 - δ ^ K) ^ (j + 1) := by
    intro j
    have hsub : stayOptPosFromEvent G hfinMin htop hbot hne hzero 0 ⊆
        stayOptPosWithin G top bot σ₀ ((j + 1) * K) := fun _ hω k _ ↦ hω k (Nat.zero_le k)
    exact (playProb_mono G s σ π hsub).trans (hblock j s σ π hσ)
  have htend : Filter.Tendsto (fun j : ℕ ↦ (1 - δ ^ K) ^ (j + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (Filter.tendsto_add_atTop_nat 1)
  exact ge_of_tendsto' htend hle_j

lemma playProb_stayOptPosFromEvent_eq_zero (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot}) (N : ℕ) :
    ∀ (s : S) (σ : StrategyMax G) (π : StrategyMin G),
      (∀ h : History G, h.lastState ∈ optPosSet G top bot →
        σ h = optPosWitnessAction G hfinMin htop hbot hne hzero h.lastState) →
      playProb G s σ π (stayOptPosFromEvent G hfinMin htop hbot hne hzero N) = 0 := by
  induction N with
  | zero =>
    intro s σ π hσ
    exact playProb_stayOptPosFromEvent_zero_eq_zero G hfinMin htop hbot hne hzero σ π hσ s
  | succ m ih =>
    intro s σ π hσ
    rw [playProb_step G s σ π
      (measurableSet_stayOptPosFromEvent G hfinMin htop hbot hne hzero (m + 1))]
    refine (tsum_congr fun a ↦ ?_).trans (expect_const (σ (History.single s)) 0)
    dsimp only; congr 1
    refine (tsum_congr fun b ↦ ?_).trans (expect_const (π (History.single s)) 0)
    dsimp only; congr 1
    refine (tsum_congr fun s₁ ↦ ?_).trans (expect_const (G.trans s a b) 0)
    dsimp only; congr 1
    have hpre : consPlay (⟨s, a, b⟩ : Step G) ⁻¹'
        stayOptPosFromEvent G hfinMin htop hbot hne hzero (m + 1) =
      stayOptPosFromEvent G hfinMin htop hbot hne hzero m := by
      ext ω; simp only [Set.mem_preimage, stayOptPosFromEvent, Set.mem_ofPred_eq]
      exact ⟨fun h k hk ↦ h (k + 1) (Nat.succ_le_succ hk), fun h k hk ↦ by
        cases k with | zero => omega | succ j => exact h j (Nat.succ_le_succ_iff.mp hk)⟩
    rw [hpre]
    exact ih s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
      fun h hh ↦ hσ (History.consStep ⟨s, a, b⟩ h) hh

/-- **Lemma 4 (`lemma:stuck-in-S0+`, `esparza.tex:928-941`)**: for any Max strategy $\sigma$ that
agrees with $\sigma_0$ on $S_0^+$ and any Min strategy $\pi$, the set of plays that eventually
remain in $S_0^+$ with only value-preserving Min actions and never visit $\top$ has probability
$0$. -/
theorem playProb_stuck_in_optPosSet_eq_zero (G : ConcurrentGame.{u, v, w} S) [Finite S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S}
    (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (hzero : zeroValSet G top = {bot})
    (σ : StrategyMax G) (π : StrategyMin G)
    (hσ : ∀ h : History G, h.lastState ∈ optPosSet G top bot →
      σ h = optPosWitnessAction G hfinMin htop hbot hne hzero h.lastState)
    (s : S) :
    playProb G s σ π (stuckInOptPosEvent G hfinMin htop hbot hne hzero) = 0 := by
  refine le_antisymm ?_ (playProb_nonneg _ _ _ _ _)
  have hsub : stuckInOptPosEvent G hfinMin htop hbot hne hzero ⊆
      ⋃ N : ℕ, stayOptPosFromEvent G hfinMin htop hbot hne hzero N := by
    rintro ω ⟨hnot_top, N, hN⟩
    exact Set.mem_iUnion.mpr ⟨N, fun k hk ↦ ⟨(hN k hk).1, hnot_top k, (hN k hk).2⟩⟩
  have hnull : ∀ N : ℕ,
      playMeasure G s σ π (stayOptPosFromEvent G hfinMin htop hbot hne hzero N) = 0 := by
    intro N
    have hp := playProb_stayOptPosFromEvent_eq_zero G hfinMin htop hbot hne hzero N s σ π hσ
    rw [playProb_def, ENNReal.toReal_eq_zero_iff] at hp
    exact hp.resolve_right (MeasureTheory.measure_ne_top _ _)
  have hm := MeasureTheory.measure_mono (μ := playMeasure G s σ π) hsub
  rw [MeasureTheory.measure_iUnion_null hnull, nonpos_iff_eq_zero] at hm
  simp [playProb_def, hm]

end ReachRankAndStuckLemma

end Papers.arxiv_2401_13390
