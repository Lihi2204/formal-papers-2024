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

public import Papers.arxiv_2401_13390.Minimax
public import Papers.arxiv_2401_13390.PlayMeasure

/-!
# Determinacy, Bellman Equations, and Horizon Limits for Reachability and Safety

Establishes value existence (`HasValue`), Bellman fixed-point equations, and horizon-limit
characterizations for finite-horizon reachability, unbounded reachability, and safety objectives
in concurrent stochastic games over countable state spaces:

- **Finite-horizon reachability determinacy & Bellman recursion**:
  `hasValue_reachWithinSet`, `gameVal_reachWithinSet_zero`, `gameVal_reachWithinSet_succ_of_mem`,
  `gameVal_reachWithinSet_succ_of_not_mem`, `gameVal_reachWithinSet_mono`,
  `gameVal_reachWithinSet_nonneg`, and `gameVal_reachWithinSet_le_one` under one-sided action
  finiteness $\forall s,\ \mathrm{Finite}(A(s)) \lor \mathrm{Finite}(B(s))$.
- **Horizon limit and superharmonic upper bound**:
  `horizonLimitVal` ($v_\infty(s) = \sup_{n \in \mathbb{N}} \mathrm{val}(\mathrm{Reach}_n(T))(s)$),
  `tendsto_gameVal_reachWithinSet`, `horizonLimitVal_bellman` when Min's action sets are finite,
  and `upperVal_reachSet_le_of_superharmonic`.
- **Unbounded reachability and safety determinacy & Bellman equations**:
  `hasValue_reachSet`, `gameVal_reachSet_eq_horizonLimitVal`
  ($v_\infty = \mathrm{val}(\mathrm{Reach}(T))$), `gameVal_reachSet_bellman`,
  `gameVal_reachTarget_bellman`, `hasValue_avoidSet`, `gameVal_avoidSet_eq_one_sub_dual`,
  `gameVal_avoidSet_bellman`, and `gameVal_avoidTarget_bellman`.

## Main declarations

- `Papers.arxiv_2401_13390.hasValue_reachWithinSet`
- `Papers.arxiv_2401_13390.gameVal_reachWithinSet_zero`
- `Papers.arxiv_2401_13390.gameVal_reachWithinSet_succ_of_mem`
- `Papers.arxiv_2401_13390.gameVal_reachWithinSet_succ_of_not_mem`
- `Papers.arxiv_2401_13390.gameVal_reachWithinSet_mono`
- `Papers.arxiv_2401_13390.horizonLimitVal`
- `Papers.arxiv_2401_13390.horizonLimitVal_bellman`
- `Papers.arxiv_2401_13390.upperVal_reachSet_le_of_superharmonic`
- `Papers.arxiv_2401_13390.hasValue_reachSet`
- `Papers.arxiv_2401_13390.gameVal_reachSet_eq_horizonLimitVal`
- `Papers.arxiv_2401_13390.gameVal_reachTarget_bellman`
- `Papers.arxiv_2401_13390.hasValue_avoidSet`
- `Papers.arxiv_2401_13390.gameVal_avoidSet_eq_one_sub_dual`
- `Papers.arxiv_2401_13390.gameVal_avoidTarget_bellman`

## Source correspondence

Corresponds to Section 2 (`\eqref{eq:value}`) and Section 5 (`lemma:v_infty-fixed` and
`lemma:v_infty=val`) of `esparza.tex` (`arXiv:2401.13390v1`,
lines 377--381 and 585--655).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

section ValueHelpers

universe u v w

variable {S : Type u}

private instance instNonemptyStrategyMax (G : ConcurrentGame.{u, v, w} S) :
    Nonempty (StrategyMax G) :=
  ⟨fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some⟩

private instance instNonemptyStrategyMin (G : ConcurrentGame.{u, v, w} S) :
    Nonempty (StrategyMin G) :=
  ⟨fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some⟩

private lemma bddBelow_playProb_min (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (σ : StrategyMax G) (E : Set (Play G)) :
    BddBelow (Set.range fun π : StrategyMin G ↦ playProb G s σ π E) :=
  ⟨0, by rintro _ ⟨π, rfl⟩; exact playProb_nonneg G s σ π E⟩

private lemma bddAbove_playProb_max (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (π : StrategyMin G) (E : Set (Play G)) :
    BddAbove (Set.range fun σ : StrategyMax G ↦ playProb G s σ π E) :=
  ⟨1, by rintro _ ⟨σ, rfl⟩; exact playProb_le_one G s σ π E⟩

private lemma bddAbove_inf_playProb (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (E : Set (Play G)) :
    BddAbove (Set.range fun σ : StrategyMax G ↦
      sInf (Set.range fun π : StrategyMin G ↦ playProb G s σ π E)) := by
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  refine ⟨1, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact (csInf_le (bddBelow_playProb_min G s σ E) ⟨π₀, rfl⟩).trans (playProb_le_one G s σ π₀ E)

private lemma bddBelow_sup_playProb (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (s : S) (E : Set (Play G)) :
    BddBelow (Set.range fun π : StrategyMin G ↦
      sSup (Set.range fun σ : StrategyMax G ↦ playProb G s σ π E)) := by
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  refine ⟨0, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact (playProb_nonneg G s σ₀ π E).trans (le_csSup (bddAbove_playProb_max G s π E) ⟨σ₀, rfl⟩)

lemma lowerVal_nonneg (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s : S) : 0 ≤ lowerVal G E s := by
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  refine (le_csInf (Set.range_nonempty _) ?_).trans
    (le_csSup (bddAbove_inf_playProb G s E) ⟨σ₀, rfl⟩)
  rintro _ ⟨π, rfl⟩
  exact playProb_nonneg G s σ₀ π E

lemma upperVal_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s : S) : upperVal G E s ≤ 1 := by
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  refine (csInf_le (bddBelow_sup_playProb G s E) ⟨π₀, rfl⟩).trans
    (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨σ, rfl⟩
  exact playProb_le_one G s σ π₀ E

lemma gameVal_nonneg (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s : S) : 0 ≤ gameVal G E s :=
  lowerVal_nonneg G E s

lemma gameVal_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (E : Set (Play G)) (s : S) : gameVal G E s ≤ 1 :=
  (lowerVal_le_upperVal G E s).trans (upperVal_le_one G E s)

lemma gameVal_mono (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {E₁ E₂ : Set (Play G)} (h : E₁ ⊆ E₂) (s : S) :
    gameVal G E₁ s ≤ gameVal G E₂ s := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨σ, rfl⟩
  refine (le_csInf (Set.range_nonempty _) ?_).trans
    (le_csSup (bddAbove_inf_playProb G s E₂) ⟨σ, rfl⟩)
  rintro _ ⟨π, rfl⟩
  exact (csInf_le (bddBelow_playProb_min G s σ E₁) ⟨π, rfl⟩).trans (playProb_mono G s σ π h)

private lemma hasValue_of_playProb_const (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {E : Set (Play G)} {s : S} {c : ℝ}
    (hconst : ∀ (σ : StrategyMax G) (π : StrategyMin G), playProb G s σ π E = c) :
    HasValue G E s ∧ gameVal G E s = c := by
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  have hlow : lowerVal G E s = c := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨σ, rfl⟩
      exact (csInf_le (bddBelow_playProb_min G s σ E) ⟨π₀, rfl⟩).trans (hconst σ π₀).le
    · refine (le_csInf (Set.range_nonempty _) ?_).trans
        (le_csSup (bddAbove_inf_playProb G s E) ⟨σ₀, rfl⟩)
      rintro _ ⟨π, rfl⟩
      exact (hconst σ₀ π).ge
  have hup : upperVal G E s = c := by
    refine le_antisymm ?_ ?_
    · refine (csInf_le (bddBelow_sup_playProb G s E) ⟨π₀, rfl⟩).trans
        (csSup_le (Set.range_nonempty _) ?_)
      rintro _ ⟨σ, rfl⟩
      exact (hconst σ π₀).le
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨π, rfl⟩
      exact (hconst σ₀ π).ge.trans (le_csSup (bddAbove_playProb_max G s π E) ⟨σ₀, rfl⟩)
  exact ⟨hlow.trans hup.symm, hlow⟩

private lemma sInf_range_sub_const {ι : Type*} [Nonempty ι] (f : ι → ℝ) (c : ℝ)
    (hf : BddBelow (Set.range f)) :
    sInf (Set.range fun i ↦ f i - c) = sInf (Set.range f) - c := by
  have hbdd : BddBelow (Set.range fun i ↦ f i - c) := by
    rcases hf with ⟨m, hm⟩
    exact ⟨m - c, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_right (hm ⟨i, rfl⟩) c⟩
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    rw [← le_sub_iff_add_le]
    exact csInf_le hbdd ⟨i, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact sub_le_sub_right (csInf_le hf ⟨i, rfl⟩) c

private lemma sSup_range_add_const {ι : Type*} [Nonempty ι] (f : ι → ℝ) (c : ℝ)
    (hf : BddAbove (Set.range f)) :
    sSup (Set.range fun i ↦ f i + c) = sSup (Set.range f) + c := by
  have hbdd : BddAbove (Set.range fun i ↦ f i + c) := by
    rcases hf with ⟨M, hM⟩
    exact ⟨M + c, by rintro _ ⟨i, rfl⟩; linarith [hM ⟨i, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    linarith [le_csSup hf ⟨i, rfl⟩]
  · have hle : sSup (Set.range f) ≤ sSup (Set.range fun i ↦ f i + c) - c := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      rw [le_sub_iff_add_le]
      exact le_csSup hbdd ⟨i, rfl⟩
    linarith

private lemma sInf_range_one_sub {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hf : BddAbove (Set.range f)) :
    sInf (Set.range fun i ↦ 1 - f i) = 1 - sSup (Set.range f) := by
  have hbdd : BddBelow (Set.range fun i ↦ 1 - f i) := by
    rcases hf with ⟨M, hM⟩
    exact ⟨1 - M, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_left (hM ⟨i, rfl⟩) 1⟩
  refine le_antisymm ?_ ?_
  · have hle : sSup (Set.range f) ≤ 1 - sInf (Set.range fun i ↦ 1 - f i) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have h1 : sInf (Set.range fun j ↦ 1 - f j) ≤ 1 - f i := csInf_le hbdd ⟨i, rfl⟩
      linarith
    linarith
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact sub_le_sub_left (le_csSup hf ⟨i, rfl⟩) 1

private lemma sSup_range_one_sub {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hf : BddBelow (Set.range f)) :
    sSup (Set.range fun i ↦ 1 - f i) = 1 - sInf (Set.range f) := by
  have hbdd : BddAbove (Set.range fun i ↦ 1 - f i) := by
    rcases hf with ⟨m, hm⟩
    exact ⟨1 - m, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_left (hm ⟨i, rfl⟩) 1⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact sub_le_sub_left (csInf_le hf ⟨i, rfl⟩) 1
  · have hle : 1 - sSup (Set.range fun i ↦ 1 - f i) ≤ sInf (Set.range f) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have h1 : 1 - f i ≤ sSup (Set.range fun j ↦ 1 - f j) := le_csSup hbdd ⟨i, rfl⟩
      linarith
    linarith

end ValueHelpers

section FiniteHorizonReachability

universe u v w

variable {S : Type u}

/-- Finite-horizon reachability value at horizon $0$:
$\mathrm{val}_{\mathcal{G}, \mathrm{Reach}_0(T)}(s) = \mathbf{1}_{s \in T}$. -/
theorem gameVal_reachWithinSet_zero (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (s : S) [DecidablePred (· ∈ T)] :
    gameVal G (reachWithinSet G T 0) s = if s ∈ T then 1 else 0 :=
  (hasValue_of_playProb_const G fun σ π ↦ playProb_reachWithinSet_zero G s σ π T).2

/-- Finite-horizon reachability value at horizon $n + 1$ when starting inside $T$:
$\mathrm{val}_{\mathcal{G}, \mathrm{Reach}_{n+1}(T)}(s) = 1$ for $s \in T$. -/
theorem gameVal_reachWithinSet_succ_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {s : S} (hs : s ∈ T) (n : ℕ) :
    gameVal G (reachWithinSet G T (n + 1)) s = 1 :=
  (hasValue_of_playProb_const G fun σ π ↦ playProb_reachWithinSet_succ_of_mem G hs σ π n).2

/-- Monotonicity of finite-horizon reachability values in the horizon $n$. -/
theorem gameVal_reachWithinSet_mono (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) {m n : ℕ} (h : m ≤ n) (s : S) :
    gameVal G (reachWithinSet G T m) s ≤ gameVal G (reachWithinSet G T n) s :=
  gameVal_mono G (reachWithinSet_mono G T h) s

/-- Nonnegativity of finite-horizon reachability values. -/
theorem gameVal_reachWithinSet_nonneg (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (n : ℕ) (s : S) :
    0 ≤ gameVal G (reachWithinSet G T n) s :=
  gameVal_nonneg G (reachWithinSet G T n) s

/-- Upper bound $1$ on finite-horizon reachability values. -/
theorem gameVal_reachWithinSet_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (n : ℕ) (s : S) :
    gameVal G (reachWithinSet G T n) s ≤ 1 :=
  gameVal_le_one G (reachWithinSet G T n) s

private def historyInitState {G : ConcurrentGame.{u, v, w} S} (h : History G) : S :=
  match h.prefixSteps with
  | [] => h.lastState
  | z :: _ => z.state

private noncomputable def prepMaxState {G : ConcurrentGame.{u, v, w} S} [DecidableEq S]
    (s₀ : S) (α : PMF (G.ActMax s₀)) (cont : S → StrategyMax G) : StrategyMax G
  | ⟨[], s⟩ => if h : s = s₀ then h ▸ α else PMF.pure (G.actMax_nonempty s).some
  | ⟨_ :: zs, s⟩ => cont (historyInitState ⟨zs, s⟩) ⟨zs, s⟩

private noncomputable def prepMinState {G : ConcurrentGame.{u, v, w} S} [DecidableEq S]
    (s₀ : S) (β : PMF (G.ActMin s₀)) (cont : S → StrategyMin G) : StrategyMin G
  | ⟨[], s⟩ => if h : s = s₀ then h ▸ β else PMF.pure (G.actMin_nonempty s).some
  | ⟨_ :: zs, s⟩ => cont (historyInitState ⟨zs, s⟩) ⟨zs, s⟩

private lemma prepMaxState_single {G : ConcurrentGame.{u, v, w} S} [DecidableEq S]
    (s₀ : S) (α : PMF (G.ActMax s₀)) (cont : S → StrategyMax G) :
    prepMaxState s₀ α cont (History.single s₀) = α := by
  simp [prepMaxState, History.single_def]

private lemma prepMinState_single {G : ConcurrentGame.{u, v, w} S} [DecidableEq S]
    (s₀ : S) (β : PMF (G.ActMin s₀)) (cont : S → StrategyMin G) :
    prepMinState s₀ β cont (History.single s₀) = β := by
  simp [prepMinState, History.single_def]

private lemma playProb_reachWithinSet_congr (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (n : ℕ) (s₁ : S) {σ₁ σ₂ : StrategyMax G} {π₁ π₂ : StrategyMin G}
    (hσ : ∀ h : History G, historyInitState h = s₁ → σ₁ h = σ₂ h)
    (hπ : ∀ h : History G, historyInitState h = s₁ → π₁ h = π₂ h) :
    playProb G s₁ σ₁ π₁ (reachWithinSet G T n) =
      playProb G s₁ σ₂ π₂ (reachWithinSet G T n) := by
  classical
  induction n generalizing s₁ σ₁ σ₂ π₁ π₂ with
  | zero =>
    rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
  | succ k ih =>
    by_cases hs₁ : s₁ ∈ T
    · rw [playProb_reachWithinSet_succ_of_mem G hs₁, playProb_reachWithinSet_succ_of_mem G hs₁]
    · rw [playProb_reachWithinSet_succ_of_not_mem G hs₁,
        playProb_reachWithinSet_succ_of_not_mem G hs₁]
      rw [hσ (History.single s₁) rfl, hπ (History.single s₁) rfl]
      refine tsum_congr fun a ↦ congrArg (((σ₂ (History.single s₁)) a).toReal * ·) ?_
      refine tsum_congr fun b ↦ congrArg (((π₂ (History.single s₁)) b).toReal * ·) ?_
      refine tsum_congr fun s₂ ↦ congrArg (((G.trans s₁ a b) s₂).toReal * ·) ?_
      exact ih s₂ (fun h _ ↦ hσ (History.consStep ⟨s₁, a, b⟩ h) rfl)
        (fun h _ ↦ hπ (History.consStep ⟨s₁, a, b⟩ h) rfl)

private lemma hasValue_and_bellman_reachWithinSet_succ (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfin : ∀ s : S, Finite (G.ActMax s) ∨ Finite (G.ActMin s))
    {T : Set S} {s : S} (hs : s ∉ T) (n : ℕ)
    (ih : ∀ s' : S, HasValue G (reachWithinSet G T n) s') :
    HasValue G (reachWithinSet G T (n + 1)) s ∧
      gameVal G (reachWithinSet G T (n + 1)) s =
        sSup (Set.range fun α : PMF (G.ActMax s) ↦
          sInf (Set.range fun β : PMF (G.ActMin s) ↦
            expect (G.mixedTrans s α β) (gameVal G (reachWithinSet G T n)))) := by
  classical
  let vn : S → ℝ := gameVal G (reachWithinSet G T n)
  let K₀ : G.ActMax s → G.ActMin s → ℝ := fun a b ↦ expect (G.trans s a b) vn
  have hvn_bdd : ∀ s' : S, |vn s'| ≤ 1 := fun s' ↦
    abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G T n s'],
      gameVal_reachWithinSet_le_one G T n s'⟩
  have hK₀_bdd : ∀ a b, |K₀ a b| ≤ 1 := fun a b ↦ abs_expect_le (G.trans s a b) hvn_bdd
  have hminimax :
      sSup (Set.range fun α : PMF (G.ActMax s) ↦
        sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff K₀ α β)) =
      sInf (Set.range fun β : PMF (G.ActMin s) ↦
        sSup (Set.range fun α : PMF (G.ActMax s) ↦ mixedPayoff K₀ α β)) :=
    sSup_sInf_mixedPayoff_eq_sInf_sSup (hfin s) K₀ hK₀_bdd
  set V : ℝ :=
    sSup (Set.range fun α : PMF (G.ActMax s) ↦
      sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff K₀ α β))
  have hV_le_low : V ≤ lowerVal G (reachWithinSet G T (n + 1)) s := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨_, ⟨α, rfl⟩, hα⟩ :=
      exists_lt_of_lt_csSup (Set.range_nonempty _) (sub_lt_self V hε2)
    have hα_inf : ∀ β : PMF (G.ActMin s), V - ε / 2 ≤ mixedPayoff K₀ α β := fun β ↦
      hα.le.trans (csInf_le (bddBelow_mixedPayoff K₀ hK₀_bdd α) ⟨β, rfl⟩)
    have hex_cont : ∀ s₁ : S, ∃ σ₁ : StrategyMax G, ∀ π' : StrategyMin G,
        vn s₁ - ε / 2 ≤ playProb G s₁ σ₁ π' (reachWithinSet G T n) := by
      intro s₁
      have hlt : vn s₁ - ε / 2 < lowerVal G (reachWithinSet G T n) s₁ := sub_lt_self _ hε2
      obtain ⟨_, ⟨σ₁, rfl⟩, hσ₁⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
      exact ⟨σ₁, fun π' ↦ hσ₁.le.trans (csInf_le (bddBelow_playProb_min G s₁ σ₁ _) ⟨π', rfl⟩)⟩
    let σ_cont : S → StrategyMax G := fun s₁ ↦ (hex_cont s₁).choose
    let σ : StrategyMax G := prepMaxState s α σ_cont
    have hcongr_σ : ∀ (π : StrategyMin G) (a : G.ActMax s) (b : G.ActMin s) (s₁ : S),
        playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
          (reachWithinSet G T n) =
        playProb G s₁ (σ_cont s₁) (shiftMin π ⟨s, a, b⟩)
          (reachWithinSet G T n) := fun _ _ _ s₁ ↦
      playProb_reachWithinSet_congr G T n s₁
        (fun h hh ↦ by subst hh; rfl) (fun _ _ ↦ rfl)
    have hσ_inf : V - ε ≤
        sInf (Set.range fun π : StrategyMin G ↦ playProb G s σ π (reachWithinSet G T (n + 1))) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨π, rfl⟩
      dsimp only
      rw [playProb_reachWithinSet_succ_of_not_mem G hs σ π n]
      let β₀ : PMF (G.ActMin s) := π (History.single s)
      have hα_eq : σ (History.single s) = α := prepMaxState_single s α σ_cont
      have hβ_eq : π (History.single s) = β₀ := rfl
      have hrew_goal :
          expect (σ (History.single s)) (fun a ↦ expect (π (History.single s)) (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                (reachWithinSet G T n)))) =
          expect α (fun a ↦ expect β₀ (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (σ_cont s₁) (shiftMin π ⟨s, a, b⟩) (reachWithinSet G T n)))) := by
        rw [hα_eq, hβ_eq]
        refine tsum_congr fun a ↦ congrArg ((α a).toReal * ·) ?_
        refine tsum_congr fun b ↦ congrArg ((β₀ b).toReal * ·) ?_
        refine tsum_congr fun s₁ ↦ congrArg (((G.trans s a b) s₁).toReal * ·) ?_
        exact hcongr_σ π a b s₁
      rw [hrew_goal]
      have hstep1 : ∀ a b, K₀ a b - ε / 2 ≤
          expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (σ_cont s₁) (shiftMin π ⟨s, a, b⟩) (reachWithinSet G T n)) := by
        intro a b
        have hsub2 : expect (G.trans s a b) (fun s₁ ↦ vn s₁ - ε / 2) = K₀ a b - ε / 2 := by
          simp only [expect_def, mul_sub]
          rw [(summable_expect_of_bdd (G.trans s a b) hvn_bdd).tsum_sub
            ((summable_toReal_pmf (G.trans s a b)).mul_right (ε / 2)), tsum_mul_right,
            tsum_toReal_pmf, one_mul]
          rfl
        rw [← hsub2]
        refine expect_le_of_le (G.trans s a b) (C := 1 + ε / 2)
          (fun s₁ ↦ (abs_sub _ _).trans (by
            rw [abs_of_pos hε2]
            linarith [hvn_bdd s₁]))
          (fun s₁ ↦ by
            rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
            linarith [playProb_le_one G s₁ (σ_cont s₁) (shiftMin π ⟨s, a, b⟩)
              (reachWithinSet G T n)])
          (fun s₁ ↦ (hex_cont s₁).choose_spec _)
      have hstep2 : ∀ a, expect β₀ (fun b ↦ K₀ a b) - ε / 2 ≤
          expect β₀ (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (σ_cont s₁) (shiftMin π ⟨s, a, b⟩) (reachWithinSet G T n))) := by
        intro a
        have hsub2 : expect β₀ (fun b ↦ K₀ a b - ε / 2) =
            expect β₀ (fun b ↦ K₀ a b) - ε / 2 := by
          simp only [expect_def, mul_sub]
          rw [(summable_expect_of_bdd β₀ (hK₀_bdd a)).tsum_sub
            ((summable_toReal_pmf β₀).mul_right (ε / 2)), tsum_mul_right,
            tsum_toReal_pmf, one_mul]
        rw [← hsub2]
        refine expect_le_of_le β₀ (C := 1 + ε / 2)
          (fun b ↦ (abs_sub _ _).trans (by
            rw [abs_of_pos hε2]
            linarith [hK₀_bdd a b]))
          (fun b ↦ (abs_expect_le (G.trans s a b) (C := 1) fun s₁ ↦ by
            rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
            exact playProb_le_one _ _ _ _ _).trans (by linarith))
          (hstep1 a)
      have hstep3 : mixedPayoff K₀ α β₀ - ε / 2 ≤
          expect α (fun a ↦ expect β₀ (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (σ_cont s₁) (shiftMin π ⟨s, a, b⟩) (reachWithinSet G T n)))) := by
        have hsub3 : expect α (fun a ↦ expect β₀ (fun b ↦ K₀ a b) - ε / 2) =
            mixedPayoff K₀ α β₀ - ε / 2 := by
          rw [expect_sub α (C := 1 + ε)
            (fun a ↦ (abs_expect_le β₀ (hK₀_bdd a)).trans (by linarith))
            (fun _ ↦ by rw [abs_of_pos hε2]; linarith), expect_const]
          rfl
        rw [← hsub3]
        refine expect_le_of_le α (C := 1 + ε / 2)
          (fun a ↦ (abs_sub _ _).trans (by
            rw [abs_of_pos hε2]
            linarith [abs_expect_le β₀ (hK₀_bdd a)]))
          (fun a ↦ (abs_expect_le β₀ (C := 1) fun b ↦
            abs_expect_le (G.trans s a b) (C := 1) fun s₁ ↦ by
              rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
              exact playProb_le_one _ _ _ _ _).trans (by linarith))
          hstep2
      linarith [hα_inf β₀]
    have hlow_ge : V - ε ≤ lowerVal G (reachWithinSet G T (n + 1)) s :=
      hσ_inf.trans (le_csSup (bddAbove_inf_playProb G s (reachWithinSet G T (n + 1))) ⟨σ, rfl⟩)
    linarith
  have hup_le_V : upperVal G (reachWithinSet G T (n + 1)) s ≤ V := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hV_inf :
        sInf (Set.range fun β : PMF (G.ActMin s) ↦
          sSup (Set.range fun α : PMF (G.ActMax s) ↦ mixedPayoff K₀ α β)) < V + ε / 2 := by
      rw [← hminimax]
      exact lt_add_of_pos_right V hε2
    obtain ⟨_, ⟨β, rfl⟩, hβ⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hV_inf
    have hβ_sup : ∀ α : PMF (G.ActMax s), mixedPayoff K₀ α β ≤ V + ε / 2 := fun α ↦
      (le_csSup (bddAbove_mixedPayoff K₀ hK₀_bdd β) ⟨α, rfl⟩).trans hβ.le
    have hex_cont : ∀ s₁ : S, ∃ π₁ : StrategyMin G, ∀ σ' : StrategyMax G,
        playProb G s₁ σ' π₁ (reachWithinSet G T n) ≤ vn s₁ + ε / 2 := by
      intro s₁
      have hlt : upperVal G (reachWithinSet G T n) s₁ < vn s₁ + ε / 2 := by
        rw [← (ih s₁)]
        exact lt_add_of_pos_right _ hε2
      obtain ⟨_, ⟨π₁, rfl⟩, hπ₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      exact ⟨π₁, fun σ' ↦ (le_csSup (bddAbove_playProb_max G s₁ π₁ _) ⟨σ', rfl⟩).trans hπ₁.le⟩
    let π_cont : S → StrategyMin G := fun s₁ ↦ (hex_cont s₁).choose
    let π : StrategyMin G := prepMinState s β π_cont
    have hcongr_π : ∀ (σ : StrategyMax G) (a : G.ActMax s) (b : G.ActMin s) (s₁ : S),
        playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
          (reachWithinSet G T n) =
        playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (π_cont s₁)
          (reachWithinSet G T n) := fun _ _ _ s₁ ↦
      playProb_reachWithinSet_congr G T n s₁
        (fun _ _ ↦ rfl) (fun h hh ↦ by subst hh; rfl)
    have hπ_sup :
        sSup (Set.range fun σ : StrategyMax G ↦ playProb G s σ π (reachWithinSet G T (n + 1))) ≤
          V + ε := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨σ, rfl⟩
      dsimp only
      rw [playProb_reachWithinSet_succ_of_not_mem G hs σ π n]
      let α₀ : PMF (G.ActMax s) := σ (History.single s)
      have hα_eq : σ (History.single s) = α₀ := rfl
      have hβ_eq : π (History.single s) = β := prepMinState_single s β π_cont
      have hrew_goal :
          expect (σ (History.single s)) (fun a ↦ expect (π (History.single s)) (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (shiftMin π ⟨s, a, b⟩)
                (reachWithinSet G T n)))) =
          expect α₀ (fun a ↦ expect β (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (π_cont s₁) (reachWithinSet G T n)))) := by
        rw [hα_eq, hβ_eq]
        refine tsum_congr fun a ↦ congrArg ((α₀ a).toReal * ·) ?_
        refine tsum_congr fun b ↦ congrArg ((β b).toReal * ·) ?_
        refine tsum_congr fun s₁ ↦ congrArg (((G.trans s a b) s₁).toReal * ·) ?_
        exact hcongr_π σ a b s₁
      rw [hrew_goal]
      have hstep1 : ∀ a b,
          expect (G.trans s a b) (fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (π_cont s₁) (reachWithinSet G T n)) ≤
          K₀ a b + ε / 2 := by
        intro a b
        have hadd1 : expect (G.trans s a b) (fun s₁ ↦ vn s₁ + ε / 2) = K₀ a b + ε / 2 := by
          simp only [expect_def, mul_add]
          rw [(summable_expect_of_bdd (G.trans s a b) hvn_bdd).tsum_add
            ((summable_toReal_pmf (G.trans s a b)).mul_right (ε / 2)), tsum_mul_right,
            tsum_toReal_pmf, one_mul]
          rfl
        rw [← hadd1]
        refine expect_le_of_le (G.trans s a b) (C := 1 + ε / 2)
          (fun s₁ ↦ by
            rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
            linarith [playProb_le_one G s₁ (shiftMax σ ⟨s, a, b⟩) (π_cont s₁)
              (reachWithinSet G T n)])
          (fun s₁ ↦ (abs_add_le _ _).trans (by
            rw [abs_of_pos hε2]
            linarith [hvn_bdd s₁]))
          (fun s₁ ↦ (hex_cont s₁).choose_spec _)
      have hstep2 : ∀ a,
          expect β (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (π_cont s₁) (reachWithinSet G T n))) ≤
          expect β (fun b ↦ K₀ a b) + ε / 2 := by
        intro a
        have hadd2 : expect β (fun b ↦ K₀ a b + ε / 2) = expect β (fun b ↦ K₀ a b) + ε / 2 := by
          simp only [expect_def, mul_add]
          rw [(summable_expect_of_bdd β (hK₀_bdd a)).tsum_add
            ((summable_toReal_pmf β).mul_right (ε / 2)), tsum_mul_right, tsum_toReal_pmf, one_mul]
        rw [← hadd2]
        refine expect_le_of_le β (C := 1 + ε / 2)
          (fun b ↦ (abs_expect_le (G.trans s a b) (C := 1) fun s₁ ↦ by
            rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
            exact playProb_le_one _ _ _ _ _).trans (by linarith))
          (fun b ↦ (abs_add_le _ _).trans (by
            rw [abs_of_pos hε2]
            linarith [hK₀_bdd a b]))
          (hstep1 a)
      have hstep3 :
          expect α₀ (fun a ↦ expect β (fun b ↦
            expect (G.trans s a b) (fun s₁ ↦
              playProb G s₁ (shiftMax σ ⟨s, a, b⟩) (π_cont s₁) (reachWithinSet G T n)))) ≤
          mixedPayoff K₀ α₀ β + ε / 2 := by
        have hadd3 :
            expect α₀ (fun a ↦ expect β (fun b ↦ K₀ a b) + ε / 2) =
              mixedPayoff K₀ α₀ β + ε / 2 := by
          rw [expect_add α₀ (C := 1 + ε)
            (fun a ↦ (abs_expect_le β (hK₀_bdd a)).trans (by linarith))
            (fun _ ↦ by rw [abs_of_pos hε2]; linarith), expect_const]
          rfl
        rw [← hadd3]
        refine expect_le_of_le α₀ (C := 1 + ε / 2)
          (fun a ↦ (abs_expect_le β (C := 1) fun b ↦
            abs_expect_le (G.trans s a b) (C := 1) fun s₁ ↦ by
              rw [abs_of_nonneg (playProb_nonneg _ _ _ _ _)]
              exact playProb_le_one _ _ _ _ _).trans (by linarith))
          (fun a ↦ (abs_add_le _ _).trans (by
            rw [abs_of_pos hε2]
            linarith [abs_expect_le β (hK₀_bdd a)]))
          hstep2
      linarith [hβ_sup α₀]
    exact (csInf_le (bddBelow_sup_playProb G s (reachWithinSet G T (n + 1))) ⟨π, rfl⟩).trans hπ_sup
  have heq_low : lowerVal G (reachWithinSet G T (n + 1)) s = V :=
    le_antisymm ((lowerVal_le_upperVal G (reachWithinSet G T (n + 1)) s).trans hup_le_V) hV_le_low
  have heq_up : upperVal G (reachWithinSet G T (n + 1)) s = V :=
    le_antisymm hup_le_V (hV_le_low.trans (lowerVal_le_upperVal G (reachWithinSet G T (n + 1)) s))
  refine ⟨heq_low.trans heq_up.symm, ?_⟩
  rw [gameVal_def, heq_low]
  dsimp only [V, K₀, vn]
  have hrew : ∀ (α : PMF (G.ActMax s)) (β : PMF (G.ActMin s)),
      expect (G.mixedTrans s α β) (gameVal G (reachWithinSet G T n)) =
        mixedPayoff (fun a b ↦ expect (G.trans s a b) (gameVal G (reachWithinSet G T n))) α β :=
    fun α β ↦ expect_mixedTrans_eq_mixedPayoff G s α β hvn_bdd
  simp_rw [hrew]

/-- **Finite-horizon reachability determinacy**: when at every state either Max or Min has
finitely many actions, $\mathrm{Reach}_n(T)$ is determined at every stage $n$ and state $s$. -/
theorem hasValue_reachWithinSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfin : ∀ s : S, Finite (G.ActMax s) ∨ Finite (G.ActMin s))
    (T : Set S) (n : ℕ) (s : S) :
    HasValue G (reachWithinSet G T n) s := by
  classical
  induction n generalizing s with
  | zero =>
    exact (hasValue_of_playProb_const G fun σ π ↦ playProb_reachWithinSet_zero G s σ π T).1
  | succ k ih =>
    by_cases hs : s ∈ T
    · exact (hasValue_of_playProb_const G fun σ π ↦
        playProb_reachWithinSet_succ_of_mem G hs σ π k).1
    · exact (hasValue_and_bellman_reachWithinSet_succ G hfin hs k ih).1

/-- **Bellman recursion for finite-horizon reachability** at non-target states $s \notin T$:
$\mathrm{val}(\mathrm{Reach}_{n+1}(T))(s) = \sup_{\alpha} \inf_{\beta}
\langle p(s, \alpha, \beta), \mathrm{val}(\mathrm{Reach}_n(T)) \rangle$. -/
theorem gameVal_reachWithinSet_succ_of_not_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfin : ∀ s : S, Finite (G.ActMax s) ∨ Finite (G.ActMin s))
    {T : Set S} {s : S} (hs : s ∉ T) (n : ℕ) :
    gameVal G (reachWithinSet G T (n + 1)) s =
      sSup (Set.range fun α : PMF (G.ActMax s) ↦
        sInf (Set.range fun β : PMF (G.ActMin s) ↦
          expect (G.mixedTrans s α β) (gameVal G (reachWithinSet G T n)))) :=
  (hasValue_and_bellman_reachWithinSet_succ G hfin hs n
    (fun s' ↦ hasValue_reachWithinSet G hfin T n s')).2

end FiniteHorizonReachability

section HorizonLimit

universe u v w

variable {S : Type u}

/-- Horizon limit of finite-horizon reachability values:
$v_\infty(s) = \sup_{n \in \mathbb{N}} \mathrm{val}(\mathrm{Reach}_n(T))(s)$. -/
noncomputable def horizonLimitVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (s : S) : ℝ :=
  ⨆ n : ℕ, gameVal G (reachWithinSet G T n) s

lemma bddAbove_gameVal_reachWithinSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (s : S) :
    BddAbove (Set.range fun n : ℕ ↦ gameVal G (reachWithinSet G T n) s) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact gameVal_reachWithinSet_le_one G T n s⟩

/-- Convergence $\lim_{n \to \infty} \mathrm{val}(\mathrm{Reach}_n(T))(s) = v_\infty(s)$. -/
theorem tendsto_gameVal_reachWithinSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (s : S) :
    Filter.Tendsto (fun n : ℕ ↦ gameVal G (reachWithinSet G T n) s)
      Filter.atTop (nhds (horizonLimitVal G T s)) :=
  tendsto_atTop_ciSup (fun _ _ h ↦ gameVal_reachWithinSet_mono G T h s)
    (bddAbove_gameVal_reachWithinSet G T s)

lemma gameVal_reachWithinSet_le_horizonLimitVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (n : ℕ) (s : S) :
    gameVal G (reachWithinSet G T n) s ≤ horizonLimitVal G T s :=
  le_ciSup (bddAbove_gameVal_reachWithinSet G T s) n

lemma horizonLimitVal_nonneg (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (s : S) : 0 ≤ horizonLimitVal G T s :=
  (gameVal_reachWithinSet_nonneg G T 0 s).trans (gameVal_reachWithinSet_le_horizonLimitVal G T 0 s)

lemma horizonLimitVal_le_one (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (s : S) : horizonLimitVal G T s ≤ 1 :=
  ciSup_le fun n ↦ gameVal_reachWithinSet_le_one G T n s

lemma horizonLimitVal_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {s : S} (hs : s ∈ T) :
    horizonLimitVal G T s = 1 := by
  classical
  refine le_antisymm (horizonLimitVal_le_one G T s) ?_
  have h0 : gameVal G (reachWithinSet G T 0) s = 1 := by
    rw [gameVal_reachWithinSet_zero, ite_eq_left hs]
  exact h0.symm.trans_le (gameVal_reachWithinSet_le_horizonLimitVal G T 0 s)

private lemma tendsto_expect_unit_of_tendsto {α : Type*} [Countable α] (μ : PMF α)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf₀ : ∀ n x, 0 ≤ f n x) (hf₁ : ∀ n x, f n x ≤ 1)
    (hlim : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun n ↦ expect μ (f n)) Filter.atTop (nhds (expect μ g)) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [ge_of_tendsto' (hlim x) (fun n ↦ hf₀ n x)],
      le_of_tendsto' (hlim x) (fun n ↦ hf₁ n x)⟩
  have heq_n : ∀ n, expect μ (f n) = ∫ x, f n x ∂μ.toMeasure := fun n ↦
    (integral_toMeasure_pmf μ (C := 1) fun x ↦
      abs_le.mpr ⟨by linarith [hf₀ n x], hf₁ n x⟩).symm
  have heq_g : expect μ g = ∫ x, g x ∂μ.toMeasure :=
    (integral_toMeasure_pmf μ (C := 1) hg_bdd).symm
  simp_rw [heq_n, heq_g]
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (MeasureTheory.integrable_const 1)
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ n x)]
      exact hf₁ n x)
    (Filter.Eventually.of_forall hlim)

/-- **Fixed-point Bellman equation for the horizon limit** (`lemma:v_infty-fixed` in
`arXiv:2401.13390v1`): when Min's action sets are finite, $v_\infty(s) = \sup_\alpha \inf_\beta
\langle p(s, \alpha, \beta), v_\infty \rangle$ for $s \notin T$. -/
theorem horizonLimitVal_bellman (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {T : Set S} {s : S} (hs : s ∉ T) :
    horizonLimitVal G T s =
      sSup (Set.range fun α : PMF (G.ActMax s) ↦
        sInf (Set.range fun β : PMF (G.ActMin s) ↦
          expect (G.mixedTrans s α β) (horizonLimitVal G T))) := by
  have hfin : ∀ s' : S, Finite (G.ActMax s') ∨ Finite (G.ActMin s') :=
    fun s' ↦ Or.inr (hfinMin s')
  have _ : Finite (G.ActMin s) := hfinMin s
  let _ := Fintype.ofFinite (G.ActMin s)
  let vn : ℕ → S → ℝ := fun n ↦ gameVal G (reachWithinSet G T n)
  set vinf : S → ℝ := horizonLimitVal G T
  let Kn : ℕ → G.ActMax s → G.ActMin s → ℝ := fun n a b ↦ expect (G.trans s a b) (vn n)
  let Kinf : G.ActMax s → G.ActMin s → ℝ := fun a b ↦ expect (G.trans s a b) vinf
  have hvn_bdd : ∀ n s', |vn n s'| ≤ 1 := fun n s' ↦
    abs_le.mpr ⟨by linarith [gameVal_reachWithinSet_nonneg G T n s'],
      gameVal_reachWithinSet_le_one G T n s'⟩
  have hvinf_bdd : ∀ s', |vinf s'| ≤ 1 := fun s' ↦
    abs_le.mpr ⟨by linarith [horizonLimitVal_nonneg G T s'], horizonLimitVal_le_one G T s'⟩
  have hKn_bdd : ∀ n a b, |Kn n a b| ≤ 1 := fun n a b ↦ abs_expect_le (G.trans s a b) (hvn_bdd n)
  have hKinf_bdd : ∀ a b, |Kinf a b| ≤ 1 := fun a b ↦ abs_expect_le (G.trans s a b) hvinf_bdd
  have hbdd_sup : BddAbove (Set.range fun α : PMF (G.ActMax s) ↦
      sInf (Set.range fun β : PMF (G.ActMin s) ↦ expect (G.mixedTrans s α β) vinf)) := by
    simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ _ hvinf_bdd]
    exact bddAbove_sInf_mixedPayoff Kinf hKinf_bdd
  refine le_antisymm ?_ ?_
  · have hle : ∀ n : ℕ, vn (n + 1) s ≤
        sSup (Set.range fun α : PMF (G.ActMax s) ↦
          sInf (Set.range fun β : PMF (G.ActMin s) ↦ expect (G.mixedTrans s α β) vinf)) := by
      intro n
      have hbdd_inf : ∀ α : PMF (G.ActMax s),
          BddBelow (Set.range fun β : PMF (G.ActMin s) ↦ expect (G.mixedTrans s α β) (vn n)) := by
        intro α
        simp_rw [expect_mixedTrans_eq_mixedPayoff G s α _ (hvn_bdd n)]
        exact bddBelow_mixedPayoff (Kn n) (hKn_bdd n) α
      dsimp only [vn]
      rw [gameVal_reachWithinSet_succ_of_not_mem G hfin hs n]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨α, rfl⟩
      refine (le_csInf (Set.range_nonempty _) ?_).trans (le_csSup hbdd_sup ⟨α, rfl⟩)
      rintro _ ⟨β, rfl⟩
      exact (csInf_le (hbdd_inf α) ⟨β, rfl⟩).trans
        (expect_le_of_le (G.mixedTrans s α β) (hvn_bdd n) hvinf_bdd
          fun t ↦ gameVal_reachWithinSet_le_horizonLimitVal G T n t)
    exact le_of_tendsto
      ((tendsto_gameVal_reachWithinSet G T s).comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall hle)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩
    dsimp only
    simp_rw [expect_mixedTrans_eq_mixedPayoff G s α _ hvinf_bdd]
    rw [sInf_mixedPayoff_eq_sInf_pure Kinf hKinf_bdd α]
    by_contra! hgt
    have hlt_b : ∀ b : G.ActMin s, vinf s < mixedPayoff Kinf α (PMF.pure b) := by
      intro b
      have hbdd : BddBelow (Set.range fun b' : G.ActMin s ↦ mixedPayoff Kinf α (PMF.pure b')) :=
        ⟨-1, by rintro _ ⟨b', rfl⟩; exact (abs_le.mp (abs_mixedPayoff_le Kinf hKinf_bdd α _)).1⟩
      exact hgt.trans_le (csInf_le hbdd ⟨b, rfl⟩)
    have hev_b : ∀ b : G.ActMin s,
        ∀ᶠ n in Filter.atTop, vinf s < mixedPayoff (Kn n) α (PMF.pure b) := by
      intro b
      have htend : Filter.Tendsto (fun n ↦ mixedPayoff (Kn n) α (PMF.pure b)) Filter.atTop
          (nhds (mixedPayoff Kinf α (PMF.pure b))) := by
        have heq_n : ∀ n, mixedPayoff (Kn n) α (PMF.pure b) =
            expect (G.mixedTrans s α (PMF.pure b)) (vn n) := fun n ↦
          (expect_mixedTrans_eq_mixedPayoff G s α (PMF.pure b) (hvn_bdd n)).symm
        have heq_inf : mixedPayoff Kinf α (PMF.pure b) =
            expect (G.mixedTrans s α (PMF.pure b)) vinf :=
          (expect_mixedTrans_eq_mixedPayoff G s α (PMF.pure b) hvinf_bdd).symm
        simp_rw [heq_n, heq_inf]
        exact tendsto_expect_unit_of_tendsto (G.mixedTrans s α (PMF.pure b))
          (fun n t ↦ gameVal_reachWithinSet_nonneg G T n t)
          (fun n t ↦ gameVal_reachWithinSet_le_one G T n t)
          (fun t ↦ tendsto_gameVal_reachWithinSet G T t)
      exact htend.eventually (lt_mem_nhds (hlt_b b))
    obtain ⟨N, hN⟩ := (Filter.eventually_all.mpr hev_b).exists
    have hN_inf : vinf s <
        sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff (Kn N) α β) := by
      rw [sInf_mixedPayoff_eq_sInf_pure (Kn N) (hKn_bdd N) α]
      have hfin_eq : Set.range (fun b : G.ActMin s ↦ mixedPayoff (Kn N) α (PMF.pure b)) =
          (fun b : G.ActMin s ↦ mixedPayoff (Kn N) α (PMF.pure b)) ''
            (Finset.univ : Finset (G.ActMin s)) := by
        ext r
        simp
      rw [hfin_eq, ← Finset.inf'_eq_csInf_image (s := Finset.univ)
        (Finset.univ_nonempty_iff.mpr (G.actMin_nonempty s)), Finset.lt_inf'_iff]
      intro b _
      exact hN b
    have hN_le : sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff (Kn N) α β) ≤ vinf s := by
      calc
        sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff (Kn N) α β)
            ≤ sSup (Set.range fun α' : PMF (G.ActMax s) ↦
                sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff (Kn N) α' β)) :=
          le_csSup (bddAbove_sInf_mixedPayoff (Kn N) (hKn_bdd N)) ⟨α, rfl⟩
        _ = vn (N + 1) s := by
          dsimp only [vn]
          rw [gameVal_reachWithinSet_succ_of_not_mem G hfin hs N]
          have hrew : ∀ (α' : PMF (G.ActMax s)) (β : PMF (G.ActMin s)),
              expect (G.mixedTrans s α' β) (gameVal G (reachWithinSet G T N)) =
                mixedPayoff (Kn N) α' β :=
            fun α' β ↦ expect_mixedTrans_eq_mixedPayoff G s α' β (hvn_bdd N)
          simp_rw [hrew]
        _ ≤ vinf s := gameVal_reachWithinSet_le_horizonLimitVal G T (N + 1) s
    linarith

private noncomputable def stoppedPayoff (G : ConcurrentGame.{u, v, w} S)
    (T : Set S) (w : S → ℝ) (n : ℕ) (ω : Play G) : ℝ :=
  by
    classical
    exact if ∃ k ≤ n, (ω k).state ∈ T then 1 else w (ω n).state

private lemma measurable_stoppedPayoff (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (T : Set S) (w : S → ℝ) (n : ℕ) :
    Measurable (stoppedPayoff G T w n) := by
  classical
  let g : ((i : Finset.Iic n) → Step G) → ℝ := fun x ↦
    if ∃ k : Finset.Iic n, (x k).state ∈ T then 1 else w (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).state
  have hcomp : stoppedPayoff G T w n = g ∘ Preorder.frestrictLe n := by
    funext ω
    simp only [stoppedPayoff, Function.comp_apply, Preorder.frestrictLe_apply, g]
    have hex : (∃ k ≤ n, (ω k).state ∈ T) ↔ ∃ k : Finset.Iic n, (ω k.1).state ∈ T :=
      ⟨fun ⟨k, hk, hT⟩ ↦ ⟨⟨k, Finset.mem_Iic.mpr hk⟩, hT⟩,
        fun ⟨k, hT⟩ ↦ ⟨k.1, Finset.mem_Iic.mp k.2, hT⟩⟩
    by_cases h : ∃ k ≤ n, (ω k).state ∈ T
    · have h' : ∃ k : Finset.Iic n, (ω k.1).state ∈ T := hex.mp h
      simp [h, h']
    · have h' : ¬∃ k : Finset.Iic n, (ω k.1).state ∈ T := mt hex.mpr h
      simp [h, h']
  rw [hcomp]
  exact (measurable_of_countable g).comp (Preorder.measurable_frestrictLe n)

private lemma stoppedPayoff_nonneg {G : ConcurrentGame.{u, v, w} S}
    {T : Set S} {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (n : ℕ) (ω : Play G) :
    0 ≤ stoppedPayoff G T w n ω := by
  classical
  unfold stoppedPayoff
  split_ifs
  · exact zero_le_one
  · exact hw₀ _

private lemma stoppedPayoff_le_one {G : ConcurrentGame.{u, v, w} S}
    {T : Set S} {w : S → ℝ} (hw₁ : ∀ s, w s ≤ 1) (n : ℕ) (ω : Play G) :
    stoppedPayoff G T w n ω ≤ 1 := by
  classical
  unfold stoppedPayoff
  split_ifs
  · exact le_rfl
  · exact hw₁ _

private lemma abs_stoppedPayoff_le_one {G : ConcurrentGame.{u, v, w} S}
    {T : Set S} {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∀ s, w s ≤ 1) (n : ℕ) (ω : Play G) :
    |stoppedPayoff G T w n ω| ≤ 1 :=
  abs_le.mpr ⟨by linarith [stoppedPayoff_nonneg (T := T) hw₀ n ω],
    stoppedPayoff_le_one (T := T) hw₁ n ω⟩

private lemma playProb_reachWithinSet_le_playExpect_stoppedPayoff
    (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∀ s, w s ≤ 1)
    (s₀ : S) (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb G s₀ σ π (reachWithinSet G T n) ≤
      playExpect G s₀ σ π (stoppedPayoff G T w n) := by
  classical
  rw [playProb_eq_playExpect_indicator G s₀ σ π (measurableSet_reachWithinSet G T n),
    playExpect_def, playExpect_def]
  have hint₁ : MeasureTheory.Integrable
      ((reachWithinSet G T n).indicator (1 : Play G → ℝ)) (playMeasure G s₀ σ π) :=
    MeasureTheory.Integrable.of_bound
      (measurable_const.indicator (measurableSet_reachWithinSet G T n)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ reachWithinSet G T n <;> simp [h])
  have hint₂ : MeasureTheory.Integrable (stoppedPayoff G T w n) (playMeasure G s₀ σ π) :=
    MeasureTheory.Integrable.of_bound (measurable_stoppedPayoff G T w n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (abs_stoppedPayoff_le_one hw₀ hw₁ n))
  refine MeasureTheory.integral_mono hint₁ hint₂ fun ω ↦ ?_
  by_cases hω : ω ∈ reachWithinSet G T n
  · have hω' : ∃ k ≤ n, (ω k).state ∈ T := hω
    simp [hω, hω', stoppedPayoff]
  · simp only [Set.indicator_of_notMem hω]
    exact stoppedPayoff_nonneg hw₀ n ω

private lemma playExpect_stoppedPayoff_le (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∀ s, w s ≤ 1)
    (hwT : ∀ s ∈ T, w s = 1) :
    ∀ (n : ℕ) (β : ℕ → (s : S) → PMF (G.ActMin s)) {ε : ℝ}, 0 < ε →
      (∀ (k : ℕ) {s : S}, s ∉ T →
        ∀ α : PMF (G.ActMax s), expect (G.mixedTrans s α (β k s)) w ≤ w s + ε / (2 : ℝ) ^ (k + 1)) →
      ∀ (s₀ : S) (σ : StrategyMax G),
        playExpect G s₀ σ (markovMin β) (stoppedPayoff G T w n) ≤
          w s₀ + ε * (1 - (1 / 2 : ℝ) ^ n) := by
  classical
  intro n
  induction n with
  | zero =>
    intro β ε hε _ s₀ σ
    rw [playExpect_step G s₀ σ (markovMin β) (measurable_stoppedPayoff G T w 0)
      (abs_stoppedPayoff_le_one hw₀ hw₁ 0)]
    have hconst : ∀ a b,
        expect (G.trans s₀ a b) (fun s₁ ↦
          playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
            (fun ω ↦ stoppedPayoff G T w 0 (consPlay ⟨s₀, a, b⟩ ω))) = w s₀ := by
      intro a b
      have hplay : (fun ω : Play G ↦ stoppedPayoff G T w 0 (consPlay ⟨s₀, a, b⟩ ω)) =
          fun _ ↦ w s₀ := by
        funext ω
        simp only [stoppedPayoff, Nat.le_zero, exists_eq_left, consPlay_zero]
        by_cases hs₀ : s₀ ∈ T
        · simp [hs₀, hwT s₀ hs₀]
        · simp [hs₀]
      have hexp_s₁ : ∀ s₁ : S,
          playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
            (fun ω ↦ stoppedPayoff G T w 0 (consPlay ⟨s₀, a, b⟩ ω)) = w s₀ := fun s₁ ↦ by
        rw [hplay, playExpect_def]
        simp
      simp_rw [hexp_s₁]
      exact expect_const _ _
    have hconst2 : ∀ a,
        expect (markovMin β (History.single s₀)) (fun b ↦
          expect (G.trans s₀ a b) (fun s₁ ↦
            playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
              (fun ω ↦ stoppedPayoff G T w 0 (consPlay ⟨s₀, a, b⟩ ω)))) = w s₀ := fun a ↦ by
      exact (congrArg (expect (markovMin β (History.single s₀))) (funext (hconst a))).trans
        (expect_const _ _)
    simp only [pow_zero, sub_self, mul_zero, add_zero]
    exact ((congrArg (expect (σ (History.single s₀))) (funext hconst2)).trans (expect_const _ _)).le
  | succ m ih =>
    intro β ε hε hβ s₀ σ
    rw [playExpect_step G s₀ σ (markovMin β) (measurable_stoppedPayoff G T w (m + 1))
      (abs_stoppedPayoff_le_one hw₀ hw₁ (m + 1))]
    by_cases hs₀ : s₀ ∈ T
    · have hconst : ∀ a b,
          expect (G.trans s₀ a b) (fun s₁ ↦
            playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
              (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))) = 1 := by
        intro a b
        have hplay : (fun ω : Play G ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)) =
            fun _ ↦ 1 := by
          funext ω
          simp only [stoppedPayoff]
          have hex : ∃ k ≤ m + 1, (consPlay (⟨s₀, a, b⟩ : Step G) ω k).state ∈ T :=
            ⟨0, Nat.zero_le _, hs₀⟩
          simp [hex]
        have hexp_s₁ : ∀ s₁ : S,
            playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
              (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)) = 1 := fun s₁ ↦ by
          rw [hplay, playExpect_def]
          simp
        simp_rw [hexp_s₁]
        exact expect_const _ _
      have hconst2 : ∀ a,
          expect (markovMin β (History.single s₀)) (fun b ↦
            expect (G.trans s₀ a b) (fun s₁ ↦
              playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
                (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)))) = 1 := fun a ↦ by
        exact (congrArg (expect (markovMin β (History.single s₀))) (funext (hconst a))).trans
          (expect_const _ _)
      have hconst3 :
          expect (σ (History.single s₀)) (fun a ↦
            expect (markovMin β (History.single s₀)) (fun b ↦
              expect (G.trans s₀ a b) (fun s₁ ↦
                playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
                  (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))))) = 1 :=
        (congrArg (expect (σ (History.single s₀))) (funext hconst2)).trans (expect_const _ _)
      rw [hconst3, hwT s₀ hs₀]
      have hpos : 0 ≤ ε * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        refine mul_nonneg hε.le ?_
        have hpow : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      linarith
    · have hplay : ∀ a b,
          (fun ω : Play G ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)) =
            stoppedPayoff G T w m := by
        intro a b
        funext ω
        simp only [stoppedPayoff]
        have hex : (∃ k ≤ m + 1, (consPlay (⟨s₀, a, b⟩ : Step G) ω k).state ∈ T) ↔
            ∃ j ≤ m, (ω j).state ∈ T := by
          constructor
          · rintro ⟨k, hk, hT⟩
            cases k with
            | zero => exact (hs₀ hT).elim
            | succ j => exact ⟨j, Nat.succ_le_succ_iff.mp hk, hT⟩
          · rintro ⟨j, hj, hT⟩
            exact ⟨j + 1, Nat.succ_le_succ hj, hT⟩
        by_cases h : ∃ j ≤ m, (ω j).state ∈ T
        · have h' := hex.mpr h
          simp [h, h']
        · have h' := mt hex.mp h
          simp [h, h']
      have hβ' : ∀ (k : ℕ) {s : S}, s ∉ T →
          ∀ α : PMF (G.ActMax s),
            expect (G.mixedTrans s α (β (k + 1) s)) w ≤ w s + (ε / 2) / (2 : ℝ) ^ (k + 1) := by
        intro k s hs α
        have h1 := hβ (k + 1) hs α
        have hdiv : ε / (2 : ℝ) ^ (k + 1 + 1) = (ε / 2) / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ', ← div_div]
        linarith
      have hih_s₁ : ∀ (a : G.ActMax s₀) (b : G.ActMin s₀) (s₁ : S),
          playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
            (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)) ≤
          w s₁ + (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
        intro a b s₁
        rw [hplay a b, shiftMin_markovMin]
        exact ih (fun k ↦ β (k + 1)) (half_pos hε) hβ' s₁ _
      have hb_s₁ : ∀ (a : G.ActMax s₀) (b : G.ActMin s₀) (s₁ : S),
          |playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
            (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))| ≤ 1 := by
        intro a b s₁
        rw [playExpect_def, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        have hint_m : MeasureTheory.Integrable
            (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))
            (playMeasure G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)) :=
          MeasureTheory.Integrable.of_bound
            ((measurable_stoppedPayoff G T w (m + 1)).comp
              (measurable_consPlay _)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω ↦ abs_stoppedPayoff_le_one hw₀ hw₁ (m + 1) _)
        exact (MeasureTheory.integral_mono_ae hint_m.norm (MeasureTheory.integrable_const 1)
          (Filter.Eventually.of_forall fun ω ↦
            (Real.norm_eq_abs _).trans_le
              (abs_stoppedPayoff_le_one hw₀ hw₁ (m + 1) _))).trans (by simp)
      have hw_bdd : ∀ t : S, |w t| ≤ 1 := fun t ↦
        abs_le.mpr ⟨by linarith [hw₀ t], hw₁ t⟩
      have hpow0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ m) := by
        have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hpow1 : 1 - (1 / 2 : ℝ) ^ m ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        linarith
      have hrem_bdd : ∀ _ : S, |(ε / 2) * (1 - (1 / 2 : ℝ) ^ m)| ≤ 1 + ε := fun _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (half_pos hε).le hpow0)]
        nlinarith
      have hstep1 : ∀ a b,
          expect (G.trans s₀ a b) (fun s₁ ↦
            playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
              (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))) ≤
          expect (G.trans s₀ a b) w + (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
        intro a b
        have hadd : expect (G.trans s₀ a b) (fun s₁ ↦ w s₁ + (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)) =
            expect (G.trans s₀ a b) w + (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
          rw [expect_add (G.trans s₀ a b) (C := 1 + ε)
            (fun t ↦ (hw_bdd t).trans (by linarith)) hrem_bdd, expect_const]
        rw [← hadd]
        refine expect_le_of_le (G.trans s₀ a b) (C := 1 + ε)
          (fun s₁ ↦ (hb_s₁ a b s₁).trans (by linarith))
          (fun s₁ ↦ (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (mul_nonneg (half_pos hε).le hpow0)]
            nlinarith [hw_bdd s₁, hε]))
          (hih_s₁ a b)
      have hstep2 : ∀ a,
          expect (markovMin β (History.single s₀)) (fun b ↦
            expect (G.trans s₀ a b) (fun s₁ ↦
              playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
                (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)))) ≤
          expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w) +
            (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
        intro a
        have hadd : expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w +
            (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)) =
            expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w) +
              (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
          rw [expect_add (β 0 s₀) (f := fun b ↦ expect (G.trans s₀ a b) w)
            (g := fun _ ↦ (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)) (C := 1 + ε)
            (fun b ↦ (abs_expect_le _ hw_bdd).trans (by linarith))
            (fun _ ↦ hrem_bdd s₀), expect_const]
        change expect (β 0 s₀) (fun b ↦
            expect (G.trans s₀ a b) (fun s₁ ↦
              playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
                (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω)))) ≤
          expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w) +
            (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)
        rw [← hadd]
        refine expect_le_of_le (β 0 s₀) (C := 1 + ε)
          (fun b ↦ (abs_expect_le (G.trans s₀ a b) (C := 1) (hb_s₁ a b)).trans (by linarith))
          (fun b ↦ (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (mul_nonneg (half_pos hε).le hpow0)]
            nlinarith [abs_expect_le (G.trans s₀ a b) hw_bdd, hε]))
          (hstep1 a)
      have hstep3 :
          expect (σ (History.single s₀)) (fun a ↦
            expect (markovMin β (History.single s₀)) (fun b ↦
              expect (G.trans s₀ a b) (fun s₁ ↦
                playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
                  (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))))) ≤
          expect (G.mixedTrans s₀ (σ (History.single s₀)) (β 0 s₀)) w +
            (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
        let α₀ : PMF (G.ActMax s₀) := σ (History.single s₀)
        change expect α₀ (fun a ↦
            expect (β 0 s₀) (fun b ↦
              expect (G.trans s₀ a b) (fun s₁ ↦
                playExpect G s₁ (shiftMax σ ⟨s₀, a, b⟩) (shiftMin (markovMin β) ⟨s₀, a, b⟩)
                  (fun ω ↦ stoppedPayoff G T w (m + 1) (consPlay ⟨s₀, a, b⟩ ω))))) ≤
          expect (G.mixedTrans s₀ α₀ (β 0 s₀)) w +
            (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)
        rw [G.expect_mixedTrans_eq s₀ α₀ (β 0 s₀) hw_bdd]
        have hadd : expect α₀ (fun a ↦
            expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w) +
              (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)) =
            expect α₀ (fun a ↦
              expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w)) +
              (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) := by
          rw [expect_add α₀
            (f := fun a ↦ expect (β 0 s₀) (fun b ↦ expect (G.trans s₀ a b) w))
            (g := fun _ ↦ (ε / 2) * (1 - (1 / 2 : ℝ) ^ m)) (C := 1 + ε)
            (fun a ↦ (abs_expect_le _ fun b ↦ abs_expect_le _ hw_bdd).trans (by linarith))
            (fun _ ↦ hrem_bdd s₀), expect_const]
        rw [← hadd]
        refine expect_le_of_le α₀ (C := 1 + ε)
          (fun a ↦ (abs_expect_le (β 0 s₀) (C := 1) fun b ↦
            abs_expect_le (G.trans s₀ a b) (C := 1) (hb_s₁ a b)).trans (by linarith))
          (fun a ↦ (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (mul_nonneg (half_pos hε).le hpow0)]
            nlinarith [abs_expect_le (β 0 s₀) fun b ↦ abs_expect_le (G.trans s₀ a b) hw_bdd, hε]))
          hstep2
      have hβ0 : expect (G.mixedTrans s₀ (σ (History.single s₀)) (β 0 s₀)) w ≤
          w s₀ + ε / (2 : ℝ) ^ (0 + 1) :=
        hβ 0 hs₀ (σ (History.single s₀))
      have halg : ε / (2 : ℝ) ^ (0 + 1) + (ε / 2) * (1 - (1 / 2 : ℝ) ^ m) =
          ε * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
        rw [pow_succ']
        ring
      linarith

/-- **Superharmonic upper bound on reachability upper value**: any bounded superharmonic
function $w : S \to [0, 1]$ with $w|_T = 1$ bounds $\mathrm{val}^\uparrow_{\mathcal{G},
\mathrm{Reach}(T)}(s_0)$ from above. -/
theorem upperVal_reachSet_le_of_superharmonic (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {w : S → ℝ} (hw₀ : ∀ s, 0 ≤ w s) (hw₁ : ∀ s, w s ≤ 1)
    (hwT : ∀ s ∈ T, w s = 1)
    (hw_super : ∀ s ∉ T,
      sInf (Set.range fun β : PMF (G.ActMin s) ↦
        sSup (Set.range fun α : PMF (G.ActMax s) ↦ expect (G.mixedTrans s α β) w)) ≤ w s)
    (s₀ : S) :
    upperVal G (reachSet G T) s₀ ≤ w s₀ := by
  classical
  have hw_bdd : ∀ t : S, |w t| ≤ 1 := fun t ↦ abs_le.mpr ⟨by linarith [hw₀ t], hw₁ t⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex_β : ∀ (k : ℕ) (s : S), ∃ β_ks : PMF (G.ActMin s),
      s ∉ T → ∀ α : PMF (G.ActMax s),
        expect (G.mixedTrans s α β_ks) w ≤ w s + ε / (2 : ℝ) ^ (k + 1) := by
    intro k s
    by_cases hs : s ∈ T
    · exact ⟨PMF.pure (G.actMin_nonempty s).some, fun hns ↦ (hns hs).elim⟩
    · have hlt :
          sInf (Set.range fun β : PMF (G.ActMin s) ↦
            sSup (Set.range fun α : PMF (G.ActMax s) ↦ expect (G.mixedTrans s α β) w)) <
          w s + ε / (2 : ℝ) ^ (k + 1) :=
        (hw_super s hs).trans_lt (lt_add_of_pos_right _ (div_pos hε (by positivity)))
      obtain ⟨_, ⟨β_ks, rfl⟩, hβ_ks⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      refine ⟨β_ks, fun _ α ↦ ?_⟩
      have hbdd : BddAbove (Set.range fun α' : PMF (G.ActMax s) ↦
          expect (G.mixedTrans s α' β_ks) w) := by
        simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ β_ks hw_bdd]
        exact bddAbove_mixedPayoff (fun a b ↦ expect (G.trans s a b) w)
          (fun a b ↦ abs_expect_le (G.trans s a b) hw_bdd) β_ks
      exact (le_csSup hbdd ⟨α, rfl⟩).trans hβ_ks.le
  let β : ℕ → (s : S) → PMF (G.ActMin s) := fun k s ↦ (hex_β k s).choose
  let π : StrategyMin G := markovMin β
  have hπ_sup :
      sSup (Set.range fun σ : StrategyMax G ↦ playProb G s₀ σ π (reachSet G T)) ≤ w s₀ + ε := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨σ, rfl⟩
    have hle_n : ∀ n : ℕ, playProb G s₀ σ π (reachWithinSet G T n) ≤ w s₀ + ε := by
      intro n
      have h1 := playProb_reachWithinSet_le_playExpect_stoppedPayoff G (T := T) hw₀ hw₁ s₀ σ π n
      have h2 := playExpect_stoppedPayoff_le G hw₀ hw₁ hwT n β hε
        (fun k {s} hs α ↦ (hex_β k s).choose_spec hs α) s₀ σ
      have hpow0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ n) := by
        have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hpow1 : 1 - (1 / 2 : ℝ) ^ n ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      nlinarith
    exact le_of_tendsto (tendsto_playProb_reachWithinSet G s₀ σ π T)
      (Filter.Eventually.of_forall hle_n)
  exact (csInf_le (bddBelow_sup_playProb G s₀ (reachSet G T)) ⟨π, rfl⟩).trans hπ_sup

private lemma hasValue_and_eq_horizonLimitVal_reachSet (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (hfinMin : ∀ s : S, Finite (G.ActMin s)) (T : Set S) (s₀ : S) :
    HasValue G (reachSet G T) s₀ ∧
      gameVal G (reachSet G T) s₀ = horizonLimitVal G T s₀ := by
  have hlow_ge : horizonLimitVal G T s₀ ≤ lowerVal G (reachSet G T) s₀ :=
    ciSup_le fun n ↦ gameVal_mono G (reachWithinSet_subset_reachSet G T n) s₀
  have hup_le : upperVal G (reachSet G T) s₀ ≤ horizonLimitVal G T s₀ := by
    refine upperVal_reachSet_le_of_superharmonic G
      (horizonLimitVal_nonneg G T) (horizonLimitVal_le_one G T)
      (fun _ hs ↦ horizonLimitVal_of_mem G hs) (fun s hs ↦ ?_) s₀
    have hvinf_bdd : ∀ t : S, |horizonLimitVal G T t| ≤ 1 := fun t ↦
      abs_le.mpr ⟨by linarith [horizonLimitVal_nonneg G T t], horizonLimitVal_le_one G T t⟩
    have hK_bdd : ∀ (a : G.ActMax s) (b : G.ActMin s),
        |expect (G.trans s a b) (horizonLimitVal G T)| ≤ 1 := fun a b ↦
      abs_expect_le (G.trans s a b) hvinf_bdd
    have _ : Finite (G.ActMin s) := hfinMin s
    simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ _ hvinf_bdd]
    rw [← sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_right
      (fun a b ↦ expect (G.trans s a b) (horizonLimitVal G T)) hK_bdd,
      horizonLimitVal_bellman G hfinMin hs]
    simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ _ hvinf_bdd]
    exact le_rfl
  have heq : lowerVal G (reachSet G T) s₀ = horizonLimitVal G T s₀ :=
    le_antisymm ((lowerVal_le_upperVal G (reachSet G T) s₀).trans hup_le) hlow_ge
  exact ⟨le_antisymm (lowerVal_le_upperVal G (reachSet G T) s₀) (hup_le.trans hlow_ge), heq⟩

/-- **Determinacy of unbounded reachability** (`lemma:v_infty=val` in `arXiv:2401.13390v1`):
when Min's action sets are finite, $\mathrm{Reach}(T)$ is determined at every state $s_0$. -/
theorem hasValue_reachSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (T : Set S) (s₀ : S) :
    HasValue G (reachSet G T) s₀ :=
  (hasValue_and_eq_horizonLimitVal_reachSet G hfinMin T s₀).1

/-- **Equality of reachability value and horizon limit** (`lemma:v_infty=val` in
`arXiv:2401.13390v1`): $\mathrm{val}_{\mathcal{G}, \mathrm{Reach}(T)}(s_0) = v_\infty(s_0)$. -/
theorem gameVal_reachSet_eq_horizonLimitVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) (T : Set S) (s₀ : S) :
    gameVal G (reachSet G T) s₀ = horizonLimitVal G T s₀ :=
  (hasValue_and_eq_horizonLimitVal_reachSet G hfinMin T s₀).2

end HorizonLimit

section ReachabilityAndSafetyBellman

universe u v w

variable {S : Type u}

lemma gameVal_reachSet_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {T : Set S} {s₀ : S} (hs₀ : s₀ ∈ T) :
    gameVal G (reachSet G T) s₀ = 1 := by
  classical
  refine le_antisymm (gameVal_le_one G (reachSet G T) s₀) ?_
  have h0 : gameVal G (reachWithinSet G T 0) s₀ = 1 := by
    rw [gameVal_reachWithinSet_zero, ite_eq_left hs₀]
  exact h0.symm.trans_le (gameVal_mono G (reachWithinSet_subset_reachSet G T 0) s₀)

/-- **Bellman fixed-point equation for unbounded reachability** at $s_0 \notin T$. -/
theorem gameVal_reachSet_bellman (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {T : Set S} {s₀ : S} (hs₀ : s₀ ∉ T) :
    gameVal G (reachSet G T) s₀ =
      sSup (Set.range fun α : PMF (G.ActMax s₀) ↦
        sInf (Set.range fun β : PMF (G.ActMin s₀) ↦
          expect (G.mixedTrans s₀ α β) (gameVal G (reachSet G T)))) := by
  have heq : gameVal G (reachSet G T) = horizonLimitVal G T :=
    funext (gameVal_reachSet_eq_horizonLimitVal G hfinMin T)
  rw [heq]
  exact horizonLimitVal_bellman G hfinMin hs₀

/-- **Bellman fixed-point equation for target reachability** (`\eqref{eq:value}` for
$E = \mathrm{Reach}(\top)$ in `arXiv:2401.13390v1`), valid at every state $s_0 \in S$ including
the sink target $\top$. -/
theorem gameVal_reachTarget_bellman (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top : S} (htop : G.IsSink top) (s₀ : S) :
    gameVal G (reachTarget G top) s₀ =
      sSup (Set.range fun α : PMF (G.ActMax s₀) ↦
        sInf (Set.range fun β : PMF (G.ActMin s₀) ↦
          expect (G.mixedTrans s₀ α β) (gameVal G (reachTarget G top)))) := by
  by_cases hs₀ : s₀ = top
  · rcases hs₀ with rfl
    have hval : gameVal G (reachTarget G s₀) s₀ = 1 :=
      gameVal_reachSet_of_mem G (Set.mem_singleton s₀)
    rw [hval]
    have hexp : ∀ (α : PMF (G.ActMax s₀)) (β : PMF (G.ActMin s₀)),
        expect (G.mixedTrans s₀ α β) (gameVal G (reachTarget G s₀)) = 1 := by
      intro α β
      rw [htop.expect_mixedTrans, hval]
    simp only [hexp, Set.range_const, csInf_singleton, csSup_singleton]
  · exact gameVal_reachSet_bellman G hfinMin (Set.mem_singleton_iff.not.mpr hs₀)

private lemma map_swapStep_twice_dual (G : ConcurrentGame.{u, v, w} S) (zs : List (Step G.dual)) :
    (zs.map fun z ↦ (⟨z.state, z.actMin, z.actMax⟩ : Step G)).map
      (fun z ↦ (⟨z.state, z.actMin, z.actMax⟩ : Step G.dual)) = zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [ih]

private lemma toDual_ofDual_max {G : ConcurrentGame.{u, v, w} S} (σ : StrategyMax G.dual) :
    σ.ofDual.toDual = σ := by
  funext ⟨zs, s⟩
  simp only [StrategyMin.toDual_apply, StrategyMax.ofDual_apply]
  rw [map_swapStep_twice_dual]

private lemma toDual_ofDual_min {G : ConcurrentGame.{u, v, w} S} (π : StrategyMin G.dual) :
    π.ofDual.toDual = π := by
  funext ⟨zs, s⟩
  simp only [StrategyMax.toDual_apply, StrategyMin.ofDual_apply]
  rw [map_swapStep_twice_dual]

private lemma lowerVal_avoidSet_eq_one_sub_upperVal_dual (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (T : Set S) (s₀ : S) :
    lowerVal G (avoidSet G T) s₀ = 1 - upperVal G.dual (reachSet G.dual T) s₀ := by
  rw [lowerVal_def, upperVal_def]
  simp_rw [playProb_avoidSet_eq_one_sub_dual G s₀ _ _ T]
  have hinner : ∀ σ : StrategyMax G,
      sInf (Set.range fun π : StrategyMin G ↦
        1 - playProb G.dual s₀ π.toDual σ.toDual (reachSet G.dual T)) =
      1 - sSup (Set.range fun σ' : StrategyMax G.dual ↦
        playProb G.dual s₀ σ' σ.toDual (reachSet G.dual T)) := by
    intro σ
    have hrange :
        (Set.range fun π : StrategyMin G ↦
          1 - playProb G.dual s₀ π.toDual σ.toDual (reachSet G.dual T)) =
        (Set.range fun σ' : StrategyMax G.dual ↦
          1 - playProb G.dual s₀ σ' σ.toDual (reachSet G.dual T)) := by
      ext r
      simp only [Set.mem_range]
      exact ⟨fun ⟨π, hπ⟩ ↦ ⟨π.toDual, hπ⟩,
        fun ⟨σ', hσ'⟩ ↦ ⟨σ'.ofDual, by rw [toDual_ofDual_max]; exact hσ'⟩⟩
    rw [hrange]
    exact sInf_range_one_sub _ (bddAbove_playProb_max G.dual s₀ σ.toDual (reachSet G.dual T))
  simp_rw [hinner]
  have houter :
      (Set.range fun σ : StrategyMax G ↦
        1 - sSup (Set.range fun σ' : StrategyMax G.dual ↦
          playProb G.dual s₀ σ' σ.toDual (reachSet G.dual T))) =
      (Set.range fun π' : StrategyMin G.dual ↦
        1 - sSup (Set.range fun σ' : StrategyMax G.dual ↦
          playProb G.dual s₀ σ' π' (reachSet G.dual T))) := by
    ext r
    simp only [Set.mem_range]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.toDual, hσ⟩,
      fun ⟨π', hπ'⟩ ↦ ⟨π'.ofDual, by rw [toDual_ofDual_min]; exact hπ'⟩⟩
  rw [houter]
  exact sSup_range_one_sub _ (bddBelow_sup_playProb G.dual s₀ (reachSet G.dual T))

private lemma upperVal_avoidSet_eq_one_sub_lowerVal_dual (G : ConcurrentGame.{u, v, w} S)
    [Countable S] (T : Set S) (s₀ : S) :
    upperVal G (avoidSet G T) s₀ = 1 - lowerVal G.dual (reachSet G.dual T) s₀ := by
  rw [upperVal_def, lowerVal_def]
  simp_rw [playProb_avoidSet_eq_one_sub_dual G s₀ _ _ T]
  have hinner : ∀ π : StrategyMin G,
      sSup (Set.range fun σ : StrategyMax G ↦
        1 - playProb G.dual s₀ π.toDual σ.toDual (reachSet G.dual T)) =
      1 - sInf (Set.range fun π' : StrategyMin G.dual ↦
        playProb G.dual s₀ π.toDual π' (reachSet G.dual T)) := by
    intro π
    have hrange :
        (Set.range fun σ : StrategyMax G ↦
          1 - playProb G.dual s₀ π.toDual σ.toDual (reachSet G.dual T)) =
        (Set.range fun π' : StrategyMin G.dual ↦
          1 - playProb G.dual s₀ π.toDual π' (reachSet G.dual T)) := by
      ext r
      simp only [Set.mem_range]
      exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.toDual, hσ⟩,
        fun ⟨π', hπ'⟩ ↦ ⟨π'.ofDual, by rw [toDual_ofDual_min]; exact hπ'⟩⟩
    rw [hrange]
    exact sSup_range_one_sub _ (bddBelow_playProb_min G.dual s₀ π.toDual (reachSet G.dual T))
  simp_rw [hinner]
  have houter :
      (Set.range fun π : StrategyMin G ↦
        1 - sInf (Set.range fun π' : StrategyMin G.dual ↦
          playProb G.dual s₀ π.toDual π' (reachSet G.dual T))) =
      (Set.range fun σ' : StrategyMax G.dual ↦
        1 - sInf (Set.range fun π' : StrategyMin G.dual ↦
          playProb G.dual s₀ σ' π' (reachSet G.dual T))) := by
    ext r
    simp only [Set.mem_range]
    exact ⟨fun ⟨π, hπ⟩ ↦ ⟨π.toDual, hπ⟩,
      fun ⟨σ', hσ'⟩ ↦ ⟨σ'.ofDual, by rw [toDual_ofDual_max]; exact hσ'⟩⟩
  rw [houter]
  exact sInf_range_one_sub _ (bddAbove_inf_playProb G.dual s₀ (reachSet G.dual T))

/-- **Determinacy of safety objectives** by duality with reachability: when Max's action sets
are finite, $\mathrm{Avoid}(T)$ is determined at every state $s_0$. -/
theorem hasValue_avoidSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMax : ∀ s : S, Finite (G.ActMax s)) (T : Set S) (s₀ : S) :
    HasValue G (avoidSet G T) s₀ := by
  have hdual : HasValue G.dual (reachSet G.dual T) s₀ :=
    hasValue_reachSet G.dual hfinMax T s₀
  rw [hasValue_iff, lowerVal_avoidSet_eq_one_sub_upperVal_dual,
    upperVal_avoidSet_eq_one_sub_lowerVal_dual, hdual]

/-- **Duality identity for safety values**:
$\mathrm{val}_{\mathcal{G}, \mathrm{Avoid}(T)}(s_0) =
1 - \mathrm{val}_{\mathcal{G}^{\mathrm{dual}}, \mathrm{Reach}(T)}(s_0)$. -/
theorem gameVal_avoidSet_eq_one_sub_dual (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMax : ∀ s : S, Finite (G.ActMax s)) (T : Set S) (s₀ : S) :
    gameVal G (avoidSet G T) s₀ = 1 - gameVal G.dual (reachSet G.dual T) s₀ := by
  have hdual : HasValue G.dual (reachSet G.dual T) s₀ :=
    hasValue_reachSet G.dual hfinMax T s₀
  rw [gameVal_def, lowerVal_avoidSet_eq_one_sub_upperVal_dual, ← hdual, gameVal_def]

/-- **Bellman fixed-point equation for safety** at non-target states $s_0 \notin T$. -/
theorem gameVal_avoidSet_bellman (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMax : ∀ s : S, Finite (G.ActMax s)) {T : Set S} {s₀ : S} (hs₀ : s₀ ∉ T) :
    gameVal G (avoidSet G T) s₀ =
      sSup (Set.range fun α : PMF (G.ActMax s₀) ↦
        sInf (Set.range fun β : PMF (G.ActMin s₀) ↦
          expect (G.mixedTrans s₀ α β) (gameVal G (avoidSet G T)))) := by
  let vdual : S → ℝ := gameVal G.dual (reachSet G.dual T)
  have hvdual_bdd : ∀ t : S, |vdual t| ≤ 1 := fun t ↦
    abs_le.mpr ⟨by linarith [gameVal_nonneg G.dual (reachSet G.dual T) t],
      gameVal_le_one G.dual (reachSet G.dual T) t⟩
  have hone_bdd : ∀ _ : S, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hval_eq : gameVal G (avoidSet G T) = fun t ↦ 1 - vdual t :=
    funext fun t ↦ gameVal_avoidSet_eq_one_sub_dual G hfinMax T t
  have hexp_eq : ∀ (α : PMF (G.ActMax s₀)) (β : PMF (G.ActMin s₀)),
      expect (G.mixedTrans s₀ α β) (gameVal G (avoidSet G T)) =
        1 - expect (G.dual.mixedTrans s₀ β α) vdual := by
    intro α β
    rw [hval_eq, expect_sub (G.mixedTrans s₀ α β) hone_bdd hvdual_bdd, expect_const,
      G.expect_mixedTrans_eq_swap s₀ α β hvdual_bdd,
      G.dual.expect_mixedTrans_eq s₀ β α hvdual_bdd]
    rfl
  simp_rw [hexp_eq]
  set Kd : G.dual.ActMax s₀ → G.dual.ActMin s₀ → ℝ :=
    fun b a ↦ expect (G.dual.trans s₀ b a) vdual
  have hKd_bdd : ∀ b a, |Kd b a| ≤ 1 := fun b a ↦ abs_expect_le (G.dual.trans s₀ b a) hvdual_bdd
  have hinner : ∀ α : PMF (G.dual.ActMin s₀),
      sInf (Set.range fun β : PMF (G.dual.ActMax s₀) ↦
        1 - expect (G.dual.mixedTrans s₀ β α) vdual) =
      1 - sSup (Set.range fun β : PMF (G.dual.ActMax s₀) ↦ mixedPayoff Kd β α) := by
    intro α
    simp_rw [expect_mixedTrans_eq_mixedPayoff G.dual s₀ _ α hvdual_bdd]
    exact sInf_range_one_sub _ (bddAbove_mixedPayoff Kd hKd_bdd α)
  change gameVal G (avoidSet G T) s₀ =
    sSup (Set.range fun α : PMF (G.dual.ActMin s₀) ↦
      sInf (Set.range fun β : PMF (G.dual.ActMax s₀) ↦
        1 - expect (G.dual.mixedTrans s₀ β α) vdual))
  simp_rw [hinner]
  rw [sSup_range_one_sub _ (bddBelow_sSup_mixedPayoff Kd hKd_bdd)]
  have _ : Finite (G.dual.ActMin s₀) := hfinMax s₀
  rw [← sSup_sInf_mixedPayoff_eq_sInf_sSup_of_finite_right Kd hKd_bdd,
    gameVal_avoidSet_eq_one_sub_dual G hfinMax T s₀,
    gameVal_reachSet_bellman G.dual hfinMax hs₀]
  have hrew : ∀ (α : PMF (G.dual.ActMax s₀)) (β : PMF (G.dual.ActMin s₀)),
      expect (G.dual.mixedTrans s₀ α β) (gameVal G.dual (reachSet G.dual T)) =
        mixedPayoff Kd α β :=
    fun α β ↦ expect_mixedTrans_eq_mixedPayoff G.dual s₀ α β hvdual_bdd
  simp_rw [hrew]

/-- **Bellman fixed-point equation for target safety** (`\eqref{eq:value}` for
$E = \mathrm{Avoid}(\bot)$ in `arXiv:2401.13390v1`), valid at every state $s_0 \in S$ including
the sink state $\bot$. -/
theorem gameVal_avoidTarget_bellman (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMax : ∀ s : S, Finite (G.ActMax s)) {bot : S} (hbot : G.IsSink bot) (s₀ : S) :
    gameVal G (avoidTarget G bot) s₀ =
      sSup (Set.range fun α : PMF (G.ActMax s₀) ↦
        sInf (Set.range fun β : PMF (G.ActMin s₀) ↦
          expect (G.mixedTrans s₀ α β) (gameVal G (avoidTarget G bot)))) := by
  by_cases hs₀ : s₀ = bot
  · rcases hs₀ with rfl
    have hval : gameVal G (avoidTarget G s₀) s₀ = 0 := by
      rw [avoidTarget_def, gameVal_avoidSet_eq_one_sub_dual G hfinMax {s₀} s₀,
        gameVal_reachSet_of_mem G.dual (Set.mem_singleton s₀), sub_self]
    rw [hval]
    have hexp : ∀ (α : PMF (G.ActMax s₀)) (β : PMF (G.ActMin s₀)),
        expect (G.mixedTrans s₀ α β) (gameVal G (avoidTarget G s₀)) = 0 := by
      intro α β
      rw [hbot.expect_mixedTrans, hval]
    simp only [hexp, Set.range_const, csInf_singleton, csSup_singleton]
  · exact gameVal_avoidSet_bellman G hfinMax (Set.mem_singleton_iff.not.mpr hs₀)

end ReachabilityAndSafetyBellman

end Papers.arxiv_2401_13390
