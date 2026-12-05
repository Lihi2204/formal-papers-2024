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
# Section 6 Counterexamples: Infinite Min Actions and Infinite State Spaces

Formalizes the two counterexamples from Section 6 (*Optimal Reachability*, `esparza.tex:736-854`
and `optimalmax-1.pdf`) of *Memoryless Strategies in Stochastic Reachability Games*
(`arXiv:2401.13390v1`), showing that neither the finiteness of Min's action sets nor the
finiteness of the state space $S$ can be dropped in `theorem:main`:

1. **Extended Snowball Game (`fig:newsnowball`, `esparza.tex:736-798`)**:
   `newSnowballGame` prepends a state $s_0$ to the snowball (hide-or-run) game at $s_1$, where Max
   has a single action and Min chooses $b_q$ for $q \in (1/2, 1) \cap \mathbb{Q}$, transitioning to
   $s_1$ with probability $q$ and to the losing sink $\bot$ with probability $1 - q$. We prove
   $\mathrm{val}(\mathrm{Reach}(\top))(s_1) = 1$, $\mathrm{val}(\mathrm{Reach}(\top))(s_0) = 1/2$,
   that Max has an optimal history-dependent strategy from $s_0$ (playing a $(q - 1/2)$-optimal
   snowball strategy at $s_1$ after observing $b_q$), and that no Markov (and hence no
   memoryless) Max strategy is optimal from $s_0$.
2. **Countably Infinite Finitely-Branching Turn-Based Ladder Game (`fig:turn-fb-optmax-lower`,
   `esparza.tex:800-854` & `optimalmax-1.pdf`)**:
   `ladderGame` is a countably infinite, finitely-branching turn-based reachability game over
   states $u_i$ (Min-controlled), $s_i$ (Max-controlled), target sink $t$, and losing sink
   $\bot$, with stopping probabilities $y_i = 1/2 - 2^{-(i+2)}$ at $s_i$. We prove exact values
   $\mathrm{val}(\mathrm{Reach}(t))(u_i) = 1/2 - 1/(3 \cdot 2^i)$ (in particular $1/6$ at $u_0$)
   and $\mathrm{val}(\mathrm{Reach}(t))(s_i) = 1/2 - 1/(3 \cdot 2^{i+1})$ (in particular $1/3$ at
   $s_0$), construct an optimal history-dependent Max strategy from $u_0$ (going `down` at $s_i$
   if and only if Min just played `up` at $u_i$), and prove that no Markov (and hence no
   memoryless) Max strategy is optimal from $u_0$.

## Main declarations

- `Papers.arxiv_2401_13390.NewSnowballState`, `Papers.arxiv_2401_13390.newSnowballGame`
- `Papers.arxiv_2401_13390.newSnowballGame_isSink_top`,
  `Papers.arxiv_2401_13390.newSnowballGame_isSink_bot`
- `Papers.arxiv_2401_13390.playProb_newSnowballGame_s1_eps`,
  `Papers.arxiv_2401_13390.gameVal_newSnowballGame_s1`
- `Papers.arxiv_2401_13390.gameVal_newSnowballGame_s0`,
  `Papers.arxiv_2401_13390.hasValue_newSnowballGame_s0`
- `Papers.arxiv_2401_13390.exists_isOptimalMax_newSnowballGame_s0`
- `Papers.arxiv_2401_13390.not_exists_markov_isOptimalMax_newSnowballGame_s0`
- `Papers.arxiv_2401_13390.not_exists_memoryless_isOptimalMax_newSnowballGame_s0`
- `Papers.arxiv_2401_13390.LadderState`, `Papers.arxiv_2401_13390.ladderY`,
  `Papers.arxiv_2401_13390.ladderGame`
- `Papers.arxiv_2401_13390.ladderGame_isSink_t`, `Papers.arxiv_2401_13390.ladderGame_isSink_bot`
- `Papers.arxiv_2401_13390.ladderGame_finite_actions`
- `Papers.arxiv_2401_13390.gameVal_ladderGame_u`, `Papers.arxiv_2401_13390.gameVal_ladderGame_s`
- `Papers.arxiv_2401_13390.exists_isOptimalMax_ladderGame`
- `Papers.arxiv_2401_13390.not_exists_markov_isOptimalMax_ladderGame`
- `Papers.arxiv_2401_13390.not_exists_memoryless_isOptimalMax_ladderGame`

## Source correspondence

Corresponds to Section 6 Counterexamples (`fig:newsnowball`, Example 2, lines 736--798;
`fig:turn-fb-optmax-lower`, Example 3, lines 800--854) of
`esparza.tex` and `optimalmax-1.pdf`
(`arXiv:2401.13390v1`).
-/

@[expose] public section
namespace Papers.arxiv_2401_13390
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory
section SharedHelpers

private lemma pmf_unit_eq_pure_ce (β : PMF Unit) : β = PMF.pure () := by
  ext ⟨⟩; have hsum := β.tsum_coe
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at hsum; simpa using hsum
private lemma expect_unit_ce (μ : PMF Unit) (f : Unit → ℝ) : expect μ f = f () := by
  rw [pmf_unit_eq_pure_ce μ, expect_pure]
private lemma expect_bool_ce (μ : PMF Bool) (f : Bool → ℝ) :
    expect μ f = (μ true).toReal * f true + (μ false).toReal * f false := by
  rw [expect_def, tsum_fintype, Fintype.sum_bool]
private lemma bool_pmf_sum_toReal (μ : PMF Bool) : (μ true).toReal + (μ false).toReal = 1 := by
  have h := tsum_toReal_pmf μ; rwa [tsum_fintype, Fintype.sum_bool] at h
/-- Bernoulli distribution on `Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])
@[simp] private lemma bernoulliBoolPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliBoolPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp0]
@[simp] private lemma bernoulliBoolPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliBoolPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

private lemma le_gameVal_of_strategy {S : Type*} [Countable S] (G : ConcurrentGame S)
    (E : Set (Play G)) (s : S) (σ : StrategyMax G) (c : ℝ)
    (hc : ∀ π : StrategyMin G, c ≤ playProb G s σ π E) : c ≤ gameVal G E s := by
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  let : Nonempty (StrategyMin G) := ⟨π₀⟩
  have hbdd_above : BddAbove (Set.range fun σ' : StrategyMax G ↦
      sInf (Set.range fun π : StrategyMin G ↦ playProb G s σ' π E)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨σ', rfl⟩
    have hbdd_b : BddBelow (Set.range fun π : StrategyMin G ↦ playProb G s σ' π E) := by
      refine ⟨0, ?_⟩; rintro _ ⟨π, rfl⟩; exact playProb_nonneg _ _ _ _ _
    exact (csInf_le hbdd_b ⟨π₀, rfl⟩).trans (playProb_le_one _ _ _ _ _)
  exact (le_csInf (Set.range_nonempty _) fun _ ⟨π, hp⟩ ↦ hp ▸ hc π).trans
    (le_csSup hbdd_above ⟨σ, rfl⟩)

private lemma upperVal_le_of_strategy {S : Type*} [Countable S] (G : ConcurrentGame S)
    (E : Set (Play G)) (s : S) (π : StrategyMin G) (c : ℝ)
    (hc : ∀ σ : StrategyMax G, playProb G s σ π E ≤ c) : upperVal G E s ≤ c := by
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  let : Nonempty (StrategyMax G) := ⟨σ₀⟩
  have hbdd_a : ∀ π' : StrategyMin G,
      BddAbove (Set.range fun σ : StrategyMax G ↦ playProb G s σ π' E) := by
    intro π'; refine ⟨1, ?_⟩; rintro _ ⟨σ, rfl⟩; exact playProb_le_one _ _ _ _ _
  have hbdd_below : BddBelow (Set.range fun π' : StrategyMin G ↦
      sSup (Set.range fun σ : StrategyMax G ↦ playProb G s σ π' E)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π', rfl⟩
    exact (playProb_nonneg _ _ σ₀ π' _).trans (le_csSup (hbdd_a π') ⟨σ₀, rfl⟩)
  exact (csInf_le hbdd_below ⟨π, rfl⟩).trans
    (csSup_le (Set.range_nonempty _) fun _ ⟨σ, hσ⟩ ↦ hσ ▸ hc σ)

private lemma playProb_reachTarget_of_isSink {S : Type*} [Countable S]
    (G : ConcurrentGame S) {top : S} (_htop : G.IsSink top)
    (σ : StrategyMax G) (π : StrategyMin G) : playProb G top σ π (reachTarget G top) = 1 := by
  have h0 : playProb G top σ π (reachWithinTarget G top 0) = 1 := by
    classical
    rw [playProb_reachWithinSet_zero, ite_eq_left (Set.mem_singleton top)]
  exact le_antisymm (playProb_le_one _ _ _ _ _)
    (h0.symm.trans_le (playProb_mono _ _ _ _ (reachWithinSet_subset_reachSet G {top} 0)))

private lemma playProb_reachTarget_eq_zero_of_isSink_ne {S : Type*} [Countable S]
    (G : ConcurrentGame S) {bot top : S} (hbot : G.IsSink bot) (hne : bot ≠ top)
    (σ : StrategyMax G) (π : StrategyMin G) : playProb G bot σ π (reachTarget G top) = 0 := by
  have hzero : ∀ n : ℕ, playProb G bot σ π (reachWithinTarget G top n) = 0 := by
    intro n; induction n generalizing σ π with
    | zero =>
      classical
      rw [playProb_reachWithinSet_zero, ite_eq_right (Set.mem_singleton_iff.not.mpr hne)]
    | succ k ih =>
      rw [playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hne)]
      refine (tsum_congr fun a ↦ ?_).trans (expect_const (σ (History.single bot)) 0)
      dsimp only; congr 1
      refine (tsum_congr fun b ↦ ?_).trans (expect_const (π (History.single bot)) 0)
      dsimp only; rw [hbot a b, expect_pure, ih]
  exact le_antisymm
    (le_of_tendsto' (tendsto_playProb_reachWithinSet G bot σ π {top}) fun n ↦ (hzero n).le)
    (playProb_nonneg _ _ _ _ _)

private lemma playProb_reachWithinTarget_eq_zero_of_isSink_ne {S : Type*} [Countable S]
    (G : ConcurrentGame S) {bot top : S} (hbot : G.IsSink bot) (hne : bot ≠ top)
    (σ : StrategyMax G) (π : StrategyMin G) (n : ℕ) :
    playProb G bot σ π (reachWithinTarget G top n) = 0 :=
  le_antisymm
    ((playProb_mono _ _ _ _ (reachWithinSet_subset_reachSet G {top} n)).trans
      (playProb_reachTarget_eq_zero_of_isSink_ne G hbot hne σ π).le)
    (playProb_nonneg _ _ _ _ _)

private lemma reachTarget_consPlay_preimage_of_ne {S : Type*} (G : ConcurrentGame S)
    {s₀ top : S} (hne : s₀ ≠ top) (a : G.ActMax s₀) (b : G.ActMin s₀) :
    consPlay (⟨s₀, a, b⟩ : Step G) ⁻¹' reachTarget G top = reachTarget G top := by
  ext ω; simp only [Set.mem_preimage, reachSet_def, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ match k with | 0 => (hne hk).elim | m + 1 => ⟨m, hk⟩,
    fun ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩⟩

private lemma pmf_bool_eq_pure_false_of_true_zero (μ : PMF Bool) (h : (μ true).toReal = 0) :
    μ = PMF.pure false := by
  have hsum := bool_pmf_sum_toReal μ
  ext b; cases b with
  | true =>
    have h0 : μ true = 0 := by
      rw [← ENNReal.ofReal_toReal (μ.apply_ne_top true), h, ENNReal.ofReal_zero]
    simp [h0]
  | false =>
    have h1 : μ false = 1 := by
      rw [← ENNReal.ofReal_toReal (μ.apply_ne_top false)]
      have : (μ false).toReal = 1 := by linarith
      rw [this, ENNReal.ofReal_one]
    simp [h1]

end SharedHelpers

/-! ### Counterexample 1: Extended Snowball Game (`fig:newsnowball`) -/

section ExtendedSnowball

/-- State space of the extended snowball game (`fig:newsnowball`): initial state `s0`, snowball
state `s1`, target sink `top`, and losing sink `bot`. -/
inductive NewSnowballState | s0 | s1 | top | bot
  deriving DecidableEq, Repr
private def newSnowballStateToFin : NewSnowballState → Fin 4
  | .s0 => 0 | .s1 => 1 | .top => 2 | .bot => 3
private lemma newSnowballStateToFin_injective : Function.Injective newSnowballStateToFin := by
  intro x y h; cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
instance instCountableNewSnowballState : Countable NewSnowballState :=
  Function.Injective.countable newSnowballStateToFin_injective
instance instFiniteNewSnowballState : Finite NewSnowballState :=
  Finite.of_injective newSnowballStateToFin newSnowballStateToFin_injective

/-- Action type for Max in `newSnowballGame`: `Unit` at `s0`, `top`, `bot`, and `Bool`
(`false` = `hide`, `true` = `run`) at `s1`. -/
abbrev NewSnowballActMax : NewSnowballState → Type 0
  | .s0 | .top | .bot => Unit | .s1 => Bool
/-- Action type for Min in `newSnowballGame`: `{q : ℚ // 1 / 2 < q ∧ q < 1}` at `s0`, `Bool`
(`false` = `wait`, `true` = `throw`) at `s1`, and `Unit` at `top`, `bot`. -/
abbrev NewSnowballActMin : NewSnowballState → Type 0
  | .s0 => {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1} | .s1 => Bool | .top | .bot => Unit

/-- One-step transition distribution at `s0` under Min action `q ∈ (1/2, 1) ∩ ℚ`. -/
noncomputable def newSnowballS0PMF (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1}) :
    PMF NewSnowballState :=
  ⟨fun st ↦ if st = .s1 then ENNReal.ofReal (q.1 : ℝ)
    else if st = .bot then ENNReal.ofReal (1 - (q.1 : ℝ)) else 0,
   by
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (by linarith [q.2.1] : (0 : ℚ) ≤ q.1)
    have hq1 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
    let f₁ : NewSnowballState → ℝ≥0∞ :=
      Pi.single NewSnowballState.s1 (ENNReal.ofReal (q.1 : ℝ))
    let f₂ : NewSnowballState → ℝ≥0∞ :=
      Pi.single NewSnowballState.bot (ENNReal.ofReal (1 - (q.1 : ℝ)))
    have hsum : ENNReal.ofReal (q.1 : ℝ) + ENNReal.ofReal (1 - (q.1 : ℝ)) = 1 := by
      simp only [← ENNReal.ofReal_add hq0 (by linarith : 0 ≤ 1 - (q.1 : ℝ)), add_sub_cancel,
        ENNReal.ofReal_one]
    have hfn : (fun st : NewSnowballState ↦ if st = .s1 then ENNReal.ofReal (q.1 : ℝ)
        else if st = .bot then ENNReal.ofReal (1 - (q.1 : ℝ)) else 0) = f₁ + f₂ := by
      ext st; cases st <;> simp [f₁, f₂]
    rw [hfn, ← hsum]
    have hhs : HasSum (f₁ + f₂) (f₁ NewSnowballState.s1 + f₂ NewSnowballState.bot) :=
      (hasSum_single (f := f₁) (b := NewSnowballState.s1) (fun _ h ↦ Pi.single_eq_of_ne h _)).add
        (hasSum_single (f := f₂) (b := NewSnowballState.bot) (fun _ h ↦ Pi.single_eq_of_ne h _))
    simpa only [f₁, f₂, Pi.single_eq_same] using hhs⟩

/-- Transition function for `newSnowballGame`. -/
noncomputable def newSnowballTrans :
    (s : NewSnowballState) → NewSnowballActMax s → NewSnowballActMin s → PMF NewSnowballState
  | .s0, (), q => newSnowballS0PMF q
  | .s1, false, false => PMF.pure .s1 | .s1, false, true => PMF.pure .top
  | .s1, true, false => PMF.pure .top | .s1, true, true => PMF.pure .bot
  | .top, (), () => PMF.pure .top | .bot, (), () => PMF.pure .bot

/-- Extended snowball concurrent reachability game (`fig:newsnowball`, `esparza.tex:736-798`). -/
@[reducible] noncomputable def newSnowballGame : ConcurrentGame.{0, 0, 0} NewSnowballState where
  ActMax := NewSnowballActMax
  ActMin := NewSnowballActMin
  actMax_nonempty | .s0 => ⟨()⟩ | .s1 => ⟨false⟩ | .top => ⟨()⟩ | .bot => ⟨()⟩
  actMin_nonempty
    | .s0 => ⟨⟨3 / 4, by norm_num, by norm_num⟩⟩
    | .s1 => ⟨false⟩ | .top => ⟨()⟩ | .bot => ⟨()⟩
  actMax_countable | .s0 | .top | .bot => inferInstance | .s1 => inferInstance
  actMin_countable | .s0 => inferInstance | .s1 => inferInstance | .top | .bot => inferInstance
  trans := newSnowballTrans

theorem newSnowballGame_isSink_top : newSnowballGame.IsSink .top := by intro () (); rfl
theorem newSnowballGame_isSink_bot : newSnowballGame.IsSink .bot := by intro () (); rfl

private lemma expect_newSnowball_s0 (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1})
    (f : NewSnowballState → ℝ) :
    expect (newSnowballGame.trans .s0 () q) f =
      (q.1 : ℝ) * f .s1 + (1 - (q.1 : ℝ)) * f .bot := by
  have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (by linarith [q.2.1] : (0 : ℚ) ≤ q.1)
  have hq1 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2.le
  change expect (newSnowballS0PMF q) f = _
  rw [expect_def, tsum_eq_sum (s := ({.s1, .bot} : Finset NewSnowballState))]
  · rw [Finset.sum_pair (by decide)]
    dsimp only [newSnowballS0PMF, DFunLike.coe, PMF.instFunLike]
    simp only [↓reduceIte, reduceCtorEq, ENNReal.toReal_ofReal hq0,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - (q.1 : ℝ))]
  · intro st hst
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hst
    dsimp only [newSnowballS0PMF, DFunLike.coe, PMF.instFunLike]
    cases st with
    | s1 => exact absurd rfl hst.1
    | bot => exact absurd rfl hst.2
    | s0 | top => simp only [↓reduceIte, reduceCtorEq, ENNReal.toReal_zero, zero_mul]

/-- Memoryless Max strategy on `newSnowballGame` playing `run` (`true`) with probability `ε` and
`hide` (`false`) with probability `1 - ε` at `s1`. -/
noncomputable def newSnowballEpsMax (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StrategyMax newSnowballGame :=
  memorylessMax fun
    | .s0 => PMF.pure ()
    | .s1 => bernoulliBoolPMF ε hε0 hε1
    | .top => PMF.pure ()
    | .bot => PMF.pure ()

private lemma snowball_step_bound {ε a b x y : ℝ} (hε0 : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx1 : x ≤ 1 - ε) (hx2 : x ≤ (1 - ε) * y + ε) :
    x ≤ a * (1 - ε) + b * ((1 - ε) * y + ε) := by
  nlinarith

private lemma snowball_min_step {ε : ℝ} (m : ℕ) :
    min (1 - ε) (1 - (1 - ε) ^ (m + 1)) ≤
      (1 - ε) * min (1 - ε) (1 - (1 - ε) ^ m) + ε := by
  rcases le_total (1 - ε) (1 - (1 - ε) ^ m) with hle | hle
  · rw [min_eq_left hle]
    have hsq : min (1 - ε) (1 - (1 - ε) ^ (m + 1)) ≤ 1 - ε := min_le_left _ _
    nlinarith [sq_nonneg ε]
  · rw [min_eq_right hle]
    have hpow : (1 - ε) * (1 - (1 - ε) ^ m) + ε = 1 - (1 - ε) ^ (m + 1) := by
      rw [pow_succ']; ring
    rw [hpow]; exact min_le_right _ _

private lemma playProb_newSnowball_top_reachWithin
    (σ : StrategyMax newSnowballGame) (π : StrategyMin newSnowballGame) :
    ∀ m : ℕ, playProb newSnowballGame .top σ π (reachWithinTarget newSnowballGame .top m) = 1
  | 0 => by rw [playProb_reachWithinSet_zero, ite_eq_left (Set.mem_singleton _)]
  | k + 1 => playProb_reachWithinSet_succ_of_mem newSnowballGame rfl _ _ k

private lemma playProb_newSnowball_s1_eps_true_branch
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ) (π : StrategyMin newSnowballGame) :
    expect (π ⟨[], .s1⟩) (fun b ↦ expect (newSnowballGame.trans .s1 true b) fun s₁ ↦
      playProb newSnowballGame s₁ (shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, true, b⟩)
        (shiftMin π ⟨.s1, true, b⟩) (reachWithinTarget newSnowballGame .top m)) =
    (π ⟨[], .s1⟩ false).toReal := by
  rw [expect_bool_ce]
  have ht : expect (newSnowballGame.trans .s1 true true) (fun s₁ ↦
      playProb newSnowballGame s₁ (shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, true, true⟩)
        (shiftMin π ⟨.s1, true, true⟩) (reachWithinTarget newSnowballGame .top m)) = 0 := by
    change expect (PMF.pure NewSnowballState.bot) _ = 0
    rw [expect_pure]
    exact playProb_reachWithinTarget_eq_zero_of_isSink_ne newSnowballGame
      newSnowballGame_isSink_bot (by decide) _ _ m
  have hf : expect (newSnowballGame.trans .s1 true false) (fun s₁ ↦
      playProb newSnowballGame s₁ (shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, true, false⟩)
        (shiftMin π ⟨.s1, true, false⟩) (reachWithinTarget newSnowballGame .top m)) = 1 := by
    change expect (PMF.pure NewSnowballState.top) _ = 1
    rw [expect_pure]; exact playProb_newSnowball_top_reachWithin _ _ m
  rw [ht, hf]; ring

private lemma playProb_newSnowball_s1_eps_false_branch
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (m : ℕ) (π : StrategyMin newSnowballGame)
    (ih : ∀ π' : StrategyMin newSnowballGame,
      min (1 - ε) (1 - (1 - ε) ^ m) ≤
        playProb newSnowballGame .s1 (newSnowballEpsMax ε hε0 hε1) π'
          (reachWithinTarget newSnowballGame .top m)) :
    (π ⟨[], .s1⟩ true).toReal + (π ⟨[], .s1⟩ false).toReal * min (1 - ε) (1 - (1 - ε) ^ m) ≤
    expect (π ⟨[], .s1⟩) (fun b ↦ expect (newSnowballGame.trans .s1 false b) fun s₁ ↦
      playProb newSnowballGame s₁ (shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, false, b⟩)
        (shiftMin π ⟨.s1, false, b⟩) (reachWithinTarget newSnowballGame .top m)) := by
  rw [expect_bool_ce]
  have ht : expect (newSnowballGame.trans .s1 false true) (fun s₁ ↦
      playProb newSnowballGame s₁ (shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, false, true⟩)
        (shiftMin π ⟨.s1, false, true⟩) (reachWithinTarget newSnowballGame .top m)) = 1 := by
    change expect (PMF.pure NewSnowballState.top) _ = 1
    rw [expect_pure]; exact playProb_newSnowball_top_reachWithin _ _ m
  have hf : min (1 - ε) (1 - (1 - ε) ^ m) ≤
      expect (newSnowballGame.trans .s1 false false) (fun s₁ ↦
        playProb newSnowballGame s₁ (shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, false, false⟩)
          (shiftMin π ⟨.s1, false, false⟩) (reachWithinTarget newSnowballGame .top m)) := by
    change min (1 - ε) (1 - (1 - ε) ^ m) ≤ expect (PMF.pure NewSnowballState.s1) _
    have hshift_max : shiftMax (newSnowballEpsMax ε hε0 hε1) ⟨.s1, false, false⟩ =
        newSnowballEpsMax ε hε0 hε1 := by funext ⟨zs, st⟩; cases st <;> rfl
    rw [expect_pure, hshift_max]; exact ih (shiftMin π ⟨.s1, false, false⟩)
  rw [ht, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hf ENNReal.toReal_nonneg)

private lemma playProb_newSnowballGame_s1_eps_within (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ (n : ℕ) (π : StrategyMin newSnowballGame),
      min (1 - ε) (1 - (1 - ε) ^ n) ≤
        playProb newSnowballGame .s1 (newSnowballEpsMax ε hε0 hε1) π
          (reachWithinTarget newSnowballGame .top n) := by
  intro n; induction n with
  | zero =>
    intro π
    rw [playProb_reachWithinSet_zero,
      ite_eq_right (Set.mem_singleton_iff.not.mpr (by decide : NewSnowballState.s1 ≠ .top))]
    simp only [pow_zero, sub_self]; exact min_le_right (1 - ε) 0
  | succ m ih =>
    intro π
    rw [playProb_reachWithinSet_succ_of_not_mem newSnowballGame
      (by decide : (.s1 : NewSnowballState) ∉ {NewSnowballState.top})]
    simp only [History.single_def]
    rw [expect_def, tsum_fintype, Fintype.sum_bool]
    have ha_t : (newSnowballEpsMax ε hε0 hε1 ⟨[], .s1⟩ true).toReal = ε :=
      bernoulliBoolPMF_true ε hε0 hε1
    have ha_f : (newSnowballEpsMax ε hε0 hε1 ⟨[], .s1⟩ false).toReal = 1 - ε :=
      bernoulliBoolPMF_false ε hε0 hε1
    rw [ha_t, ha_f, playProb_newSnowball_s1_eps_true_branch ε hε0 hε1 m π]
    refine le_trans ?_
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (playProb_newSnowball_s1_eps_false_branch ε hε0 hε1 m π ih) (sub_nonneg.mpr hε1)))
    let β : PMF Bool := π ⟨[], .s1⟩
    exact (snowball_step_bound hε0
      (ENNReal.toReal_nonneg (a := β true)) (ENNReal.toReal_nonneg (a := β false))
      (bool_pmf_sum_toReal β) (min_le_left _ _) (snowball_min_step m)).trans_eq (by ring)

/-- In `newSnowballGame`, playing `run` with probability `ε ∈ (0, 1)` and `hide` with probability
`1 - ε` at `s1` guarantees reachability probability at least `1 - ε` against any Min strategy. -/
theorem playProb_newSnowballGame_s1_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : StrategyMin newSnowballGame) :
    1 - ε ≤ playProb newSnowballGame .s1
      (newSnowballEpsMax ε hε0.le hε1.le) π (reachTarget newSnowballGame .top) := by
  have htend_seq :
      Filter.Tendsto (fun n : ℕ ↦ min (1 - ε) (1 - (1 - ε) ^ n)) Filter.atTop (nhds (1 - ε)) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 - ε) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have hmin : Filter.Tendsto (fun n : ℕ ↦ min (1 - ε) (1 - (1 - ε) ^ n)) Filter.atTop
        (nhds (min (1 - ε) 1)) :=
      tendsto_const_nhds.min (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow)
    rwa [min_eq_left (by linarith)] at hmin
  exact le_of_tendsto_of_tendsto' htend_seq
    (tendsto_playProb_reachWithinSet newSnowballGame .s1
      (newSnowballEpsMax ε hε0.le hε1.le) π ({NewSnowballState.top} : Set NewSnowballState))
    fun n ↦ playProb_newSnowballGame_s1_eps_within ε hε0.le hε1.le n π

/-- The snowball state `s1` has reachability value `1` in `newSnowballGame`. -/
theorem gameVal_newSnowballGame_s1 :
    gameVal newSnowballGame (reachTarget newSnowballGame .top) .s1 = 1 := by
  have hge : 1 ≤ lowerVal newSnowballGame (reachTarget newSnowballGame .top) .s1 := by
    have happrox : ∀ n : ℕ, 1 - (1 / 2 : ℝ) ^ (n + 1) ≤
        lowerVal newSnowballGame (reachTarget newSnowballGame .top) .s1 := by
      intro n
      have hε0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hε1 : (1 / 2 : ℝ) ^ (n + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
      exact le_gameVal_of_strategy newSnowballGame (reachTarget newSnowballGame .top) .s1
        (newSnowballEpsMax ((1 / 2 : ℝ) ^ (n + 1)) hε0.le hε1.le) _
        (playProb_newSnowballGame_s1_eps hε0 hε1)
    have htend : Filter.Tendsto (fun n : ℕ ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto' htend happrox
  exact le_antisymm (gameVal_le_one _ _ _) hge

/-- History-dependent optimal Max strategy from `s0` in `newSnowballGame`: plays `()` at `s0`, and
after observing Min's action `b_q` at `s0`, switches to the `(q - 1/2)`-optimal snowball strategy
at `s1`. -/
noncomputable def newSnowballOptMax : StrategyMax newSnowballGame
  | ⟨[], .s0⟩ => PMF.pure ()
  | ⟨[], .s1⟩ => PMF.pure false
  | ⟨[], .top⟩ => PMF.pure ()
  | ⟨[], .bot⟩ => PMF.pure ()
  | ⟨z :: zs, s⟩ =>
    match z.state, z.actMin with
    | .s0, q =>
      have hq0 : (0 : ℝ) < (q.1 : ℝ) - 1 / 2 := by
        have hlt : ((1 / 2 : ℚ) : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr q.2.1
        norm_num at hlt; linarith
      have hq1 : (q.1 : ℝ) - 1 / 2 < 1 := by
        have hlt : (q.1 : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr q.2.2
        norm_num at hlt; linarith
      newSnowballEpsMax ((q.1 : ℝ) - 1 / 2) hq0.le hq1.le ⟨zs, s⟩
    | _, _ => PMF.pure (newSnowballGame.actMax_nonempty s).some

private lemma shiftMax_newSnowballOptMax_s0 (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1}) :
    let hq0 : (0 : ℝ) < (q.1 : ℝ) - 1 / 2 := by
      have hlt : ((1 / 2 : ℚ) : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr q.2.1
      norm_num at hlt; linarith
    let hq1 : (q.1 : ℝ) - 1 / 2 < 1 := by
      have hlt : (q.1 : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr q.2.2
      norm_num at hlt; linarith
    shiftMax newSnowballOptMax ⟨.s0, (), q⟩ =
      newSnowballEpsMax ((q.1 : ℝ) - 1 / 2) hq0.le hq1.le := by
  funext ⟨zs, s⟩
  rfl

private lemma playProb_newSnowballOptMax_s0_ge (π : StrategyMin newSnowballGame) :
    1 / 2 ≤
      playProb newSnowballGame .s0 newSnowballOptMax π (reachTarget newSnowballGame .top) := by
  have hstep :
      playProb newSnowballGame .s0 newSnowballOptMax π (reachTarget newSnowballGame .top) =
        expect (π (History.single .s0)) fun q ↦
          (q.1 : ℝ) *
            playProb newSnowballGame .s1 (shiftMax newSnowballOptMax ⟨.s0, (), q⟩)
              (shiftMin π ⟨.s0, (), q⟩) (reachTarget newSnowballGame .top) := by
    rw [playProb_step newSnowballGame .s0 newSnowballOptMax π (measurableSet_reachSet _ _)]
    simp only [History.single_def]
    have hinit : newSnowballOptMax ⟨[], .s0⟩ = PMF.pure () := rfl
    rw [hinit, expect_pure]
    refine tsum_congr fun q ↦ ?_
    dsimp only
    congr 1
    rw [expect_newSnowball_s0,
      reachTarget_consPlay_preimage_of_ne newSnowballGame
        (by decide : (.s0 : NewSnowballState) ≠ .top),
      playProb_reachTarget_eq_zero_of_isSink_ne newSnowballGame
        newSnowballGame_isSink_bot (by decide) _ _, mul_zero, add_zero]
  rw [hstep]
  calc
    1 / 2 = expect (π (History.single .s0)) (fun _ ↦ (1 / 2 : ℝ)) :=
      (expect_const _ _).symm
    _ ≤ expect (π (History.single .s0)) fun q ↦
          (q.1 : ℝ) *
            playProb newSnowballGame .s1 (shiftMax newSnowballOptMax ⟨.s0, (), q⟩)
              (shiftMin π ⟨.s0, (), q⟩) (reachTarget newSnowballGame .top) := by
      refine expect_le_of_le (π (History.single .s0)) (C := 1)
        (fun _ ↦ by norm_num)
        (fun q ↦ by
          have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by
            have hlt : ((1 / 2 : ℚ) : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr q.2.1
            norm_num at hlt; linarith
          have hq1 : (q.1 : ℝ) ≤ 1 := by
            have hlt : (q.1 : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr q.2.2
            norm_num at hlt; linarith
          rw [abs_of_nonneg (mul_nonneg hq0 (playProb_nonneg _ _ _ _ _))]
          nlinarith [playProb_le_one newSnowballGame .s1
            (shiftMax newSnowballOptMax ⟨.s0, (), q⟩) (shiftMin π ⟨.s0, (), q⟩)
            (reachTarget newSnowballGame .top)])
        fun q ↦ ?_
      have hq_gt : (1 / 2 : ℝ) < (q.1 : ℝ) := by
        have hlt : ((1 / 2 : ℚ) : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr q.2.1
        norm_num at hlt; exact hlt
      have hq_lt : (q.1 : ℝ) < 1 := by
        have hlt : (q.1 : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr q.2.2
        norm_num at hlt; exact hlt
      have hq0 : (0 : ℝ) < (q.1 : ℝ) - 1 / 2 := by linarith
      have hq1 : (q.1 : ℝ) - 1 / 2 < 1 := by linarith
      rw [shiftMax_newSnowballOptMax_s0 q]
      have heps := playProb_newSnowballGame_s1_eps hq0 hq1 (shiftMin π ⟨.s0, (), q⟩)
      have hq_nonneg : (0 : ℝ) ≤ (q.1 : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left heps hq_nonneg
      have hquad : (1 / 2 : ℝ) ≤ (q.1 : ℝ) * (1 - ((q.1 : ℝ) - 1 / 2)) := by nlinarith
      linarith

private lemma upperVal_newSnowballGame_s0_le :
    upperVal newSnowballGame (reachTarget newSnowballGame .top) .s0 ≤ 1 / 2 := by
  have hle_q : ∀ q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1},
      upperVal newSnowballGame (reachTarget newSnowballGame .top) .s0 ≤ (q.1 : ℝ) := by
    intro q
    let π_q : StrategyMin newSnowballGame := memorylessMin fun
      | .s0 => PMF.pure q
      | .s1 => PMF.pure false
      | .top => PMF.pure ()
      | .bot => PMF.pure ()
    refine upperVal_le_of_strategy newSnowballGame (reachTarget newSnowballGame .top) .s0 π_q
      (q.1 : ℝ) fun σ ↦ ?_
    rw [playProb_step newSnowballGame .s0 σ π_q (measurableSet_reachSet _ _)]
    simp only [History.single_def]
    rw [expect_unit_ce (σ ⟨[], .s0⟩)]
    change expect (PMF.pure q) _ ≤ (q.1 : ℝ)
    rw [expect_pure, expect_newSnowball_s0,
      reachTarget_consPlay_preimage_of_ne newSnowballGame
        (by decide : (.s0 : NewSnowballState) ≠ .top),
      playProb_reachTarget_eq_zero_of_isSink_ne newSnowballGame
        newSnowballGame_isSink_bot (by decide) _ _, mul_zero, add_zero]
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by
      have hlt : ((1 / 2 : ℚ) : ℝ) < (q.1 : ℝ) := Rat.cast_lt.mpr q.2.1
      norm_num at hlt; linarith
    nlinarith [playProb_le_one newSnowballGame .s1 (shiftMax σ ⟨.s0, (), q⟩)
      (shiftMin π_q ⟨.s0, (), q⟩) (reachTarget newSnowballGame .top)]
  have hseq : ∀ n : ℕ,
      upperVal newSnowballGame (reachTarget newSnowballGame .top) .s0 ≤
        1 / 2 + (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    let qn : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1} :=
      ⟨1 / 2 + (1 / 2 : ℚ) ^ (n + 2),
       by have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (n + 2) := (by positivity); linarith,
       by
         have hlt : (1 / 2 : ℚ) ^ (n + 2) ≤ 1 / 4 := by
           calc (1 / 2 : ℚ) ^ (n + 2) ≤ (1 / 2 : ℚ) ^ 2 :=
                 pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
             _ = 1 / 4 := by norm_num
         linarith⟩
    have h1 := hle_q qn
    have hcast : (qn.1 : ℝ) = 1 / 2 + (1 / 2 : ℝ) ^ (n + 2) := by dsimp [qn]; push_cast; ring
    rwa [hcast] at h1
  have hdiff : ∀ n : ℕ,
      upperVal newSnowballGame (reachTarget newSnowballGame .top) .s0 - 1 / 2 ≤
        (1 / 2 : ℝ) ^ (n + 2) := fun n ↦ sub_le_iff_le_add'.mpr (hseq n)
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 2)
  have hsub := ge_of_tendsto' h0 hdiff
  linarith

/-- The initial state `s0` of `newSnowballGame` has reachability value `1 / 2`. -/
theorem gameVal_newSnowballGame_s0 :
    gameVal newSnowballGame (reachTarget newSnowballGame .top) .s0 = 1 / 2 :=
  le_antisymm ((lowerVal_le_upperVal _ _ _).trans upperVal_newSnowballGame_s0_le)
    (le_gameVal_of_strategy newSnowballGame (reachTarget newSnowballGame .top) .s0
      newSnowballOptMax (1 / 2) playProb_newSnowballOptMax_s0_ge)

/-- Determinacy of `reachTarget .top` from `s0` in `newSnowballGame`. -/
theorem hasValue_newSnowballGame_s0 :
    HasValue newSnowballGame (reachTarget newSnowballGame .top) .s0 := by
  have h1 : lowerVal newSnowballGame (reachTarget newSnowballGame .top) .s0 = 1 / 2 :=
    gameVal_newSnowballGame_s0
  exact le_antisymm (lowerVal_le_upperVal _ _ _)
    (upperVal_newSnowballGame_s0_le.trans h1.symm.le)

/-- Max has an optimal history-dependent strategy from `s0` in `newSnowballGame`. -/
theorem exists_isOptimalMax_newSnowballGame_s0 :
    ∃ σ : StrategyMax newSnowballGame,
      IsOptimalMax newSnowballGame (reachTarget newSnowballGame .top) .s0 σ := by
  refine ⟨newSnowballOptMax, (isOptimalMax_iff _ _ _ _).mpr fun π ↦ ?_⟩
  rw [gameVal_newSnowballGame_s0]
  exact playProb_newSnowballOptMax_s0_ge π

private noncomputable def newSnowballMarkovMin (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1})
    (b : ℕ → Bool) : StrategyMin newSnowballGame :=
  markovMin (G := newSnowballGame) fun n st ↦ match st with
    | .s0 => PMF.pure q | .s1 => PMF.pure (b n) | .top | .bot => PMF.pure ()

private lemma playProb_newSnowball_markov_s0_eq
    (α : ℕ → (s : NewSnowballState) → PMF (newSnowballGame.ActMax s))
    (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1}) (b : ℕ → Bool) :
    playProb newSnowballGame .s0 (markovMax α) (newSnowballMarkovMin q b)
      (reachTarget newSnowballGame .top) =
    (q.1 : ℝ) * playProb newSnowballGame .s1 (markovMax fun n ↦ α (n + 1))
      (newSnowballMarkovMin q fun n ↦ b (n + 1)) (reachTarget newSnowballGame .top) := by
  rw [playProb_step newSnowballGame .s0 (markovMax α) (newSnowballMarkovMin q b)
      (measurableSet_reachSet _ _)]
  simp only [History.single_def]; rw [expect_unit_ce (markovMax α ⟨[], .s0⟩)]
  change expect (PMF.pure q) _ = _
  rw [expect_pure, expect_newSnowball_s0,
    reachTarget_consPlay_preimage_of_ne newSnowballGame
      (by decide : (.s0 : NewSnowballState) ≠ .top),
    playProb_reachTarget_eq_zero_of_isSink_ne newSnowballGame newSnowballGame_isSink_bot
      (by decide) _ _, mul_zero, add_zero, shiftMax_markovMax]
  have hshift : shiftMin (newSnowballMarkovMin q b) ⟨.s0, (), q⟩ =
      newSnowballMarkovMin q (fun n ↦ b (n + 1)) := by
    funext ⟨zs, st⟩; cases st <;> rfl
  rw [hshift]

private lemma playProb_newSnowball_markov_s1_alwaysWait_eq_zero
    (α : ℕ → (s : NewSnowballState) → PMF (newSnowballGame.ActMax s))
    (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1})
    (hhide : ∀ k : ℕ, α k .s1 = PMF.pure false) :
    playProb newSnowballGame .s1 (markovMax α) (newSnowballMarkovMin q fun _ ↦ false)
      (reachTarget newSnowballGame .top) = 0 := by
  have hzero : ∀ (n : ℕ) (α' : ℕ → (s : NewSnowballState) → PMF (newSnowballGame.ActMax s)),
      (∀ k : ℕ, α' k .s1 = PMF.pure false) →
      playProb newSnowballGame .s1 (markovMax α') (newSnowballMarkovMin q fun _ ↦ false)
        (reachWithinTarget newSnowballGame .top n) = 0 := by
    intro n; induction n with
    | zero =>
      intro α' _
      rw [playProb_reachWithinSet_zero,
        ite_eq_right (Set.mem_singleton_iff.not.mpr (by decide : NewSnowballState.s1 ≠ .top))]
    | succ m ih =>
      intro α' hh'
      rw [playProb_reachWithinSet_succ_of_not_mem newSnowballGame
        (by decide : (.s1 : NewSnowballState) ∉ {NewSnowballState.top})]
      simp only [History.single_def]
      have ha : markovMax α' ⟨[], .s1⟩ = PMF.pure false := hh' 0
      have hb : newSnowballMarkovMin q (fun _ ↦ false) ⟨[], .s1⟩ = PMF.pure false := rfl
      rw [ha, hb, expect_pure, expect_pure]
      change expect (PMF.pure NewSnowballState.s1) _ = 0
      rw [expect_pure, shiftMax_markovMax]
      exact ih (fun k ↦ α' (k + 1)) fun k ↦ hh' (k + 1)
  exact le_antisymm
    (le_of_tendsto'
      (tendsto_playProb_reachWithinSet newSnowballGame .s1 (markovMax α)
        (newSnowballMarkovMin q fun _ ↦ false) ({NewSnowballState.top} : Set NewSnowballState))
      fun n ↦ (hzero n α hhide).le)
    (playProb_nonneg _ _ _ _ _)

private lemma playProb_newSnowball_markov_s1_throwAt_le
    (q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1}) :
    ∀ (m : ℕ) (α : ℕ → (s : NewSnowballState) → PMF (newSnowballGame.ActMax s)),
      (∀ k < m, α k .s1 = PMF.pure false) →
      playProb newSnowballGame .s1 (markovMax α)
        (newSnowballMarkovMin q fun n ↦ decide (n = m))
        (reachTarget newSnowballGame .top) ≤ 1 - (α m .s1 true).toReal := by
  intro m; induction m with
  | zero =>
    intro α _
    rw [playProb_step newSnowballGame .s1 (markovMax α)
        (newSnowballMarkovMin q fun n ↦ decide (n = 0)) (measurableSet_reachSet _ _)]
    simp only [History.single_def]
    have ha : markovMax α ⟨[], .s1⟩ = α 0 .s1 := rfl
    have hb : newSnowballMarkovMin q (fun n ↦ decide (n = 0)) ⟨[], .s1⟩ = PMF.pure true := rfl
    rw [ha, hb]; simp only [expect_pure]
    change expect (α 0 .s1) (fun a ↦ expect (newSnowballGame.trans .s1 a true) _) ≤ _
    rw [expect_bool_ce]
    change (α 0 .s1 true).toReal * expect (PMF.pure NewSnowballState.bot) _ +
      (α 0 .s1 false).toReal * expect (PMF.pure NewSnowballState.top) _ ≤ _
    simp only [expect_pure, reachTarget_consPlay_preimage_of_ne newSnowballGame
      (by decide : (.s1 : NewSnowballState) ≠ .top)]
    rw [playProb_reachTarget_eq_zero_of_isSink_ne newSnowballGame newSnowballGame_isSink_bot
        (by decide), playProb_reachTarget_of_isSink newSnowballGame newSnowballGame_isSink_top]
    have hsum := bool_pmf_sum_toReal (α 0 .s1); linarith
  | succ k ih =>
    intro α hprev
    rw [playProb_step newSnowballGame .s1 (markovMax α)
        (newSnowballMarkovMin q fun n ↦ decide (n = k + 1)) (measurableSet_reachSet _ _)]
    simp only [History.single_def]
    have ha : markovMax α ⟨[], .s1⟩ = PMF.pure false := hprev 0 (Nat.zero_lt_succ k)
    have hb : newSnowballMarkovMin q (fun n ↦ decide (n = k + 1)) ⟨[], .s1⟩ =
        PMF.pure false := rfl
    rw [ha, hb, expect_pure, expect_pure]
    change expect (PMF.pure NewSnowballState.s1) _ ≤ _
    rw [expect_pure,
      reachTarget_consPlay_preimage_of_ne newSnowballGame
        (by decide : (.s1 : NewSnowballState) ≠ .top),
      shiftMax_markovMax]
    have hshift :
        shiftMin (newSnowballMarkovMin q fun n ↦ decide (n = k + 1)) ⟨.s1, false, false⟩ =
          newSnowballMarkovMin q (fun n ↦ decide (n = k)) := by
      funext ⟨zs, st⟩; cases st with
      | s0 | top | bot => rfl
      | s1 => simp [newSnowballMarkovMin, shiftMin_apply, markovMin_apply]
    rw [hshift]; exact ih (fun n ↦ α (n + 1)) fun j hj ↦ hprev (j + 1) (Nat.succ_lt_succ hj)

/-- **Example 2 (`fig:newsnowball`, `esparza.tex:785-798`)**: No Markov (step-counter) Max strategy
is optimal from `s0` in `newSnowballGame`. -/
theorem not_exists_markov_isOptimalMax_newSnowballGame_s0 :
    ¬ ∃ σ : StrategyMax newSnowballGame,
      IsMarkovMax σ ∧ IsOptimalMax newSnowballGame (reachTarget newSnowballGame .top) .s0 σ := by
  classical
  rintro ⟨σ, ⟨α, rfl⟩, hopt⟩
  rw [isOptimalMax_iff, gameVal_newSnowballGame_s0] at hopt
  by_cases hex : ∃ n : ℕ, 0 < (α (n + 1) .s1 true).toReal
  · let m := Nat.find hex
    have hm_pos : 0 < (α (m + 1) .s1 true).toReal := Nat.find_spec hex
    have hm_min : ∀ k < m, α (k + 1) .s1 = PMF.pure false := fun k hk ↦
      pmf_bool_eq_pure_false_of_true_zero _
        (le_antisymm (not_lt.mp (Nat.find_min hex hk)) ENNReal.toReal_nonneg)
    set ε : ℝ := (α (m + 1) .s1 true).toReal
    have hε1 : ε ≤ 1 := toReal_pmf_le_one _ _
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    let q : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1} :=
      ⟨1 / 2 + 1 / ((N : ℚ) + 3),
       by have : (0 : ℚ) < 1 / ((N : ℚ) + 3) := (by positivity); linarith,
       by have hlt : 1 / ((N : ℚ) + 3) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith⟩
    let π := newSnowballMarkovMin q (fun | 0 => false | k + 1 => decide (k = m))
    have h1 := hopt π
    have h2 : playProb newSnowballGame .s0 (markovMax α) π (reachTarget newSnowballGame .top) =
        (q.1 : ℝ) *
          playProb newSnowballGame .s1 (markovMax fun n ↦ α (n + 1))
            (newSnowballMarkovMin q fun k ↦ decide (k = m))
            (reachTarget newSnowballGame .top) :=
      playProb_newSnowball_markov_s0_eq α q _
    have h3 := playProb_newSnowball_markov_s1_throwAt_le q m (fun n ↦ α (n + 1)) hm_min
    have hq_val : (q.1 : ℝ) = 1 / 2 + 1 / ((N : ℝ) + 3) := by dsimp [q]; push_cast; ring
    have hq_nonneg : (0 : ℝ) ≤ (q.1 : ℝ) := by rw [hq_val]; positivity
    have hN_lt : 1 / ((N : ℝ) + 3) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h2ε : 2 < (N : ℝ) * ε := (div_lt_iff₀ hm_pos).mp hN
      linarith
    have hprod_lt : (q.1 : ℝ) * (1 - ε) < 1 / 2 := by rw [hq_val]; nlinarith [sq_pos_of_pos hm_pos]
    nlinarith
  · have hhide : ∀ k : ℕ, α (k + 1) .s1 = PMF.pure false := fun k ↦
      pmf_bool_eq_pure_false_of_true_zero _
        (le_antisymm (not_lt.mp fun hlt ↦ hex ⟨k, hlt⟩) ENNReal.toReal_nonneg)
    let q₀ : {q : ℚ // (1 / 2 : ℚ) < q ∧ q < 1} := ⟨3 / 4, by norm_num, by norm_num⟩
    have h1 := hopt (newSnowballMarkovMin q₀ (fun _ ↦ false))
    have h2 := playProb_newSnowball_markov_s0_eq α q₀ (fun _ ↦ false)
    have h3 := playProb_newSnowball_markov_s1_alwaysWait_eq_zero (fun n ↦ α (n + 1)) q₀ hhide
    linarith

/-- **Example 2 (`fig:newsnowball`, `esparza.tex:785-798`)**: No memoryless Max strategy is optimal
from `s0` in `newSnowballGame`. -/
theorem not_exists_memoryless_isOptimalMax_newSnowballGame_s0 :
    ¬ ∃ σ : StrategyMax newSnowballGame,
      IsMemorylessMax σ ∧
        IsOptimalMax newSnowballGame (reachTarget newSnowballGame .top) .s0 σ := by
  rintro ⟨σ, hmem, hopt⟩
  exact not_exists_markov_isOptimalMax_newSnowballGame_s0 ⟨σ, hmem.isMarkovMax, hopt⟩
end ExtendedSnowball

/-! ### Counterexample 2: Finitely-Branching Turn-Based Ladder Game (`fig:turn-fb-optmax-lower`) -/

section TurnBasedLadder

/-- State space of the countably infinite finitely-branching turn-based ladder game
(`fig:turn-fb-optmax-lower`, `esparza.tex:800-854` & `optimalmax-1.pdf`): Min-controlled states
`u i`, Max-controlled states `s i`, target sink `t`, and losing sink `bot`. -/
inductive LadderState | u (i : ℕ) | s (i : ℕ) | t | bot
  deriving DecidableEq, Repr
private def ladderStateToSum : LadderState → ℕ ⊕ ℕ ⊕ Bool
  | .u i => Sum.inl i | .s i => Sum.inr (Sum.inl i)
  | .t => Sum.inr (Sum.inr true) | .bot => Sum.inr (Sum.inr false)
private lemma ladderStateToSum_injective : Function.Injective ladderStateToSum := by
  intro x y h; cases x <;> cases y <;> simp_all [ladderStateToSum]
instance instCountableLadderState : Countable LadderState :=
  Function.Injective.countable ladderStateToSum_injective

/-- Stopping probability $y_i = 1/2 - 1/2^{i+2}$ when Max plays `down` at state `s i` (in
$0$-indexed notation corresponding to $s_{i+1}$ in `optimalmax-1.pdf`). -/
noncomputable def ladderY (i : ℕ) : ℝ := 1 / 2 - (1 / 2 : ℝ) ^ (i + 2)
private lemma one_div_two_pow_add_two_le_quarter (i : ℕ) : (1 / 2 : ℝ) ^ (i + 2) ≤ 1 / 4 := by
  have h1 : (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) ^ i * (1 / 4) := by rw [pow_add]; norm_num
  have h2 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
private lemma ladderY_nonneg (i : ℕ) : 0 ≤ ladderY i := by
  have := one_div_two_pow_add_two_le_quarter i; unfold ladderY; linarith
private lemma ladderY_le_one (i : ℕ) : ladderY i ≤ 1 := by
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 2) := (by positivity); unfold ladderY; linarith

/-- Action type for Max in `ladderGame`: `Bool` (`false` = `right`, `true` = `down`) at `.s i`,
and `Unit` at `.u i`, `.t`, `.bot`. -/
abbrev LadderActMax : LadderState → Type 0
  | .u _ | .t | .bot => Unit | .s _ => Bool
/-- Action type for Min in `ladderGame`: `Bool` (`false` = `right`, `true` = `up`) at `.u i`,
and `Unit` at `.s i`, `.t`, `.bot`. -/
abbrev LadderActMin : LadderState → Type 0
  | .u _ => Bool | .s _ | .t | .bot => Unit

/-- Transition distribution at `.u i` when Min plays `right` (`false`). -/
noncomputable def ladderURightPMF (i : ℕ) : PMF LadderState :=
  ⟨fun st ↦ match st with
    | .s j => if j = i then ENNReal.ofReal (1 / 2) else 0
    | .t => ENNReal.ofReal (1 / 4 - (1 / 2 : ℝ) ^ (i + 2))
    | .bot => ENNReal.ofReal (1 / 4 + (1 / 2 : ℝ) ^ (i + 2))
    | .u _ => 0,
   by
    have hq := one_div_two_pow_add_two_le_quarter i
    have ht0 : 0 ≤ 1 / 4 - (1 / 2 : ℝ) ^ (i + 2) := by linarith
    have hb0 : 0 ≤ 1 / 4 + (1 / 2 : ℝ) ^ (i + 2) := by positivity
    let f₁ : LadderState → ℝ≥0∞ := Pi.single (LadderState.s i) (ENNReal.ofReal (1 / 2))
    let f₂ : LadderState → ℝ≥0∞ :=
      Pi.single LadderState.t (ENNReal.ofReal (1 / 4 - (1 / 2 : ℝ) ^ (i + 2)))
    let f₃ : LadderState → ℝ≥0∞ :=
      Pi.single LadderState.bot (ENNReal.ofReal (1 / 4 + (1 / 2 : ℝ) ^ (i + 2)))
    have hsum : ENNReal.ofReal (1 / 2) +
        (ENNReal.ofReal (1 / 4 - (1 / 2 : ℝ) ^ (i + 2)) +
          ENNReal.ofReal (1 / 4 + (1 / 2 : ℝ) ^ (i + 2))) = 1 := by
      rw [← add_assoc, ← ENNReal.ofReal_add (by norm_num) ht0,
        ← ENNReal.ofReal_add (by linarith) hb0]
      ring_nf; exact ENNReal.ofReal_one
    have hfn : (fun st : LadderState ↦ match st with
        | .s j => if j = i then ENNReal.ofReal (1 / 2) else 0
        | .t => ENNReal.ofReal (1 / 4 - (1 / 2 : ℝ) ^ (i + 2))
        | .bot => ENNReal.ofReal (1 / 4 + (1 / 2 : ℝ) ^ (i + 2))
        | .u _ => 0) = f₁ + (f₂ + f₃) := by
      ext st; cases st with
      | u _ | t | bot => simp [f₁, f₂, f₃]
      | s j => by_cases h : j = i <;> simp [f₁, f₂, f₃, h]
    rw [hfn, ← hsum]
    have hhs : HasSum (f₁ + (f₂ + f₃))
        (f₁ (LadderState.s i) + (f₂ LadderState.t + f₃ LadderState.bot)) :=
      (hasSum_single (f := f₁) (b := LadderState.s i) (fun _ h ↦ Pi.single_eq_of_ne h _)).add
        ((hasSum_single (f := f₂) (b := LadderState.t) (fun _ h ↦ Pi.single_eq_of_ne h _)).add
          (hasSum_single (f := f₃) (b := LadderState.bot) (fun _ h ↦ Pi.single_eq_of_ne h _)))
    simpa only [f₁, f₂, f₃, Pi.single_eq_same] using hhs⟩

/-- Transition distribution at `.s i` when Max plays `down` (`true`). -/
noncomputable def ladderSDownPMF (i : ℕ) : PMF LadderState :=
  ⟨fun st ↦ if st = .t then ENNReal.ofReal (ladderY i)
    else if st = .bot then ENNReal.ofReal (1 - ladderY i) else 0,
   by
    have hy0 := ladderY_nonneg i
    have hy1 := ladderY_le_one i
    let f₁ : LadderState → ℝ≥0∞ := Pi.single LadderState.t (ENNReal.ofReal (ladderY i))
    let f₂ : LadderState → ℝ≥0∞ := Pi.single LadderState.bot (ENNReal.ofReal (1 - ladderY i))
    have hsum : ENNReal.ofReal (ladderY i) + ENNReal.ofReal (1 - ladderY i) = 1 := by
      simp only [← ENNReal.ofReal_add hy0 (by linarith : 0 ≤ 1 - ladderY i), add_sub_cancel,
        ENNReal.ofReal_one]
    have hfn : (fun st : LadderState ↦ if st = .t then ENNReal.ofReal (ladderY i)
        else if st = .bot then ENNReal.ofReal (1 - ladderY i) else 0) = f₁ + f₂ := by
      ext st; cases st <;> simp [f₁, f₂]
    rw [hfn, ← hsum]
    have hhs : HasSum (f₁ + f₂) (f₁ LadderState.t + f₂ LadderState.bot) :=
      (hasSum_single (f := f₁) (b := LadderState.t) (fun _ h ↦ Pi.single_eq_of_ne h _)).add
        (hasSum_single (f := f₂) (b := LadderState.bot) (fun _ h ↦ Pi.single_eq_of_ne h _))
    simpa only [f₁, f₂, Pi.single_eq_same] using hhs⟩

/-- Transition function for `ladderGame` (kept non-reducible so `whnf` never unfolds `PMF`
subtypes during typeclass search). -/
noncomputable def ladderTrans :
    (st : LadderState) → LadderActMax st → LadderActMin st → PMF LadderState
  | .u i, (), true => PMF.pure (.s i)
  | .u i, (), false => ladderURightPMF i
  | .s i, false, () => PMF.pure (.u (i + 1))
  | .s i, true, () => ladderSDownPMF i
  | .t, (), () => PMF.pure .t | .bot, (), () => PMF.pure .bot

/-- Countably infinite, finitely-branching turn-based reachability game from Section 6
(`fig:turn-fb-optmax-lower`, `esparza.tex:800-854` & `optimalmax-1.pdf`). -/
@[reducible] noncomputable def ladderGame : ConcurrentGame.{0, 0, 0} LadderState where
  ActMax := LadderActMax
  ActMin := LadderActMin
  actMax_nonempty | .u _ => ⟨()⟩ | .s _ => ⟨false⟩ | .t => ⟨()⟩ | .bot => ⟨()⟩
  actMin_nonempty | .u _ => ⟨false⟩ | .s _ => ⟨()⟩ | .t => ⟨()⟩ | .bot => ⟨()⟩
  actMax_countable | .u _ | .t | .bot => inferInstance | .s _ => inferInstance
  actMin_countable | .u _ => inferInstance | .s _ | .t | .bot => inferInstance
  trans := ladderTrans

theorem ladderGame_isSink_t : ladderGame.IsSink .t := by intro () (); rfl
theorem ladderGame_isSink_bot : ladderGame.IsSink .bot := by intro () (); rfl
theorem ladderGame_finite_actions :
    ∀ s, Finite (ladderGame.ActMax s) ∧ Finite (ladderGame.ActMin s)
  | .u _ => ⟨inferInstanceAs (Finite Unit), inferInstanceAs (Finite Bool)⟩
  | .s _ => ⟨inferInstanceAs (Finite Bool), inferInstanceAs (Finite Unit)⟩
  | .t => ⟨inferInstanceAs (Finite Unit), inferInstanceAs (Finite Unit)⟩
  | .bot => ⟨inferInstanceAs (Finite Unit), inferInstanceAs (Finite Unit)⟩

private lemma expect_ladder_u_right (i : ℕ) (f : LadderState → ℝ) :
    expect (ladderGame.trans (.u i) () false) f =
      (1 / 2 : ℝ) * f (.s i) + (1 / 4 - (1 / 2 : ℝ) ^ (i + 2)) * f .t +
        (1 / 4 + (1 / 2 : ℝ) ^ (i + 2)) * f .bot := by
  have hq := one_div_two_pow_add_two_le_quarter i
  have ht0 : 0 ≤ 1 / 4 - (1 / 2 : ℝ) ^ (i + 2) := by linarith
  have hb0 : 0 ≤ 1 / 4 + (1 / 2 : ℝ) ^ (i + 2) := by positivity
  change expect (ladderURightPMF i) f = _
  rw [expect_def, tsum_eq_sum (s := ({.s i, .t, .bot} : Finset LadderState))]
  · rw [Finset.sum_insert (by simp), Finset.sum_pair (by decide)]
    dsimp only [ladderURightPMF, DFunLike.coe, PMF.instFunLike]
    simp only [↓reduceIte,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal hb0]
    ring
  · intro st hst
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hst
    dsimp only [ladderURightPMF, DFunLike.coe, PMF.instFunLike]
    cases st with
    | u _ => simp
    | s j =>
      have hne : j ≠ i := fun h ↦ hst.1 (congrArg LadderState.s h)
      simp [hne]
    | t => exact absurd rfl hst.2.1
    | bot => exact absurd rfl hst.2.2

private lemma expect_ladder_s_down (i : ℕ) (f : LadderState → ℝ) :
    expect (ladderGame.trans (.s i) true ()) f =
      ladderY i * f .t + (1 - ladderY i) * f .bot := by
  have hy0 := ladderY_nonneg i
  have hy1 := ladderY_le_one i
  change expect (ladderSDownPMF i) f = _
  rw [expect_def, tsum_eq_sum (s := ({.t, .bot} : Finset LadderState))]
  · rw [Finset.sum_pair (by decide)]
    dsimp only [ladderSDownPMF, DFunLike.coe, PMF.instFunLike]
    simp [ENNReal.toReal_ofReal hy0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - ladderY i)]
  · intro st hst
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hst
    dsimp only [ladderSDownPMF, DFunLike.coe, PMF.instFunLike]
    simp [hst.1, hst.2]

/-- Exact reachability value function on `ladderGame`. -/
noncomputable def ladderVal : LadderState → ℝ
  | .u i => 1 / 2 - 1 / (3 * (2 : ℝ) ^ i)
  | .s i => 1 / 2 - 1 / (3 * (2 : ℝ) ^ (i + 1))
  | .t => 1
  | .bot => 0

private lemma one_div_three_mul_two_pow_le_half (k : ℕ) : 1 / (3 * (2 : ℝ) ^ k) ≤ 1 / 2 := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma ladderVal_nonneg : ∀ st : LadderState, 0 ≤ ladderVal st
  | .u i => by have := one_div_three_mul_two_pow_le_half i; dsimp [ladderVal]; linarith
  | .s i => by have := one_div_three_mul_two_pow_le_half (i + 1); dsimp [ladderVal]; linarith
  | .t => zero_le_one
  | .bot => le_rfl

private lemma ladderVal_le_one : ∀ st : LadderState, ladderVal st ≤ 1
  | .u i => by
    have : (0 : ℝ) ≤ 1 / (3 * (2 : ℝ) ^ i) := (by positivity); dsimp [ladderVal]; linarith
  | .s i => by
    have : (0 : ℝ) ≤ 1 / (3 * (2 : ℝ) ^ (i + 1)) := (by positivity); dsimp [ladderVal]; linarith
  | .t => le_rfl
  | .bot => zero_le_one

private lemma ladderVal_u_right_eq (i : ℕ) :
    (1 / 2 : ℝ) * ladderVal (.s i) + (1 / 4 - (1 / 2 : ℝ) ^ (i + 2)) = ladderVal (.u i) := by
  dsimp [ladderVal]
  have h2 : (2 : ℝ) ^ i ≠ 0 := by positivity
  rw [pow_succ', one_div_pow, pow_add]; norm_num; field_simp; ring

private lemma ladderY_lt_ladderVal_s (i : ℕ) : ladderY i < ladderVal (.s i) := by
  dsimp [ladderY, ladderVal]
  have h1 : 1 / (3 * (2 : ℝ) ^ (i + 1)) < (1 / 2 : ℝ) ^ (i + 2) := by
    rw [one_div_pow, pow_succ (2 : ℝ) (i + 1), div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    linarith
  linarith

private lemma ladderVal_u_lt_ladderY (i : ℕ) : ladderVal (.u i) < ladderY i := by
  dsimp [ladderY, ladderVal]
  have h1 : (1 / 2 : ℝ) ^ (i + 2) < 1 / (3 * (2 : ℝ) ^ i) := by
    rw [one_div_pow, pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    norm_num; linarith
  linarith

private lemma upperVal_ladderGame_le (st : LadderState) :
    upperVal ladderGame (reachTarget ladderGame .t) st ≤ ladderVal st := by
  refine upperVal_reachSet_le_of_superharmonic ladderGame
    ladderVal_nonneg ladderVal_le_one
    (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; rfl)
    (fun x hx ↦ ?_) st
  have hv_bdd : ∀ y : LadderState, |ladderVal y| ≤ 1 := fun y ↦
    abs_le.mpr ⟨by linarith [ladderVal_nonneg y], ladderVal_le_one y⟩
  have hbdd_below : BddBelow (Set.range fun β : PMF (ladderGame.ActMin x) ↦
      sSup (Set.range fun α : PMF (ladderGame.ActMax x) ↦
        expect (ladderGame.mixedTrans x α β) ladderVal)) := by
    let α₀ : PMF (ladderGame.ActMax x) := PMF.pure (ladderGame.actMax_nonempty x).some
    refine ⟨-1, ?_⟩
    rintro _ ⟨β, rfl⟩
    exact (abs_le.mp (abs_expect_le _ hv_bdd)).1.trans
      (le_csSup ⟨1, by rintro _ ⟨α, rfl⟩; exact (abs_le.mp (abs_expect_le _ hv_bdd)).2⟩ ⟨α₀, rfl⟩)
  cases x with
  | t => exact absurd rfl hx
  | bot =>
    refine (csInf_le hbdd_below ⟨PMF.pure (), rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩; dsimp only; rw [ladderGame_isSink_bot.expect_mixedTrans]
  | u i =>
    refine (csInf_le hbdd_below ⟨PMF.pure false, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩; dsimp only
    rw [pmf_unit_eq_pure_ce α, ladderGame.mixedTrans_pure_pure, expect_ladder_u_right]
    dsimp [ladderVal]; have heq := ladderVal_u_right_eq i; dsimp [ladderVal] at heq; linarith
  | s i =>
    refine (csInf_le hbdd_below ⟨PMF.pure (), rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨α, rfl⟩; dsimp only
    rw [ladderGame.mixedTrans_pure_right, expect_bind _ _ hv_bdd, expect_bool_ce]
    have ht : expect (ladderGame.trans (.s i) true ()) ladderVal = ladderY i := by
      rw [expect_ladder_s_down]; dsimp [ladderVal]; ring
    have hf : expect (ladderGame.trans (.s i) false ()) ladderVal = ladderVal (.s i) := by
      change expect (PMF.pure (.u (i + 1))) ladderVal = ladderVal (.s i); rw [expect_pure]; rfl
    rw [ht, hf]
    have hf_eq : (α false).toReal = 1 - (α true).toReal := by linarith [bool_pmf_sum_toReal α]
    have h1 : (α true).toReal * ladderY i ≤ (α true).toReal * ladderVal (.s i) :=
      mul_le_mul_of_nonneg_left (ladderY_lt_ladderVal_s i).le ENNReal.toReal_nonneg
    rw [hf_eq]; linarith

/-- Action choice at state `s i` for the optimal history-dependent Max strategy `ladderOptMax`:
plays `down` (`true`) iff the immediately preceding step was Min playing `up` (`true`) at `u i`,
and `right` (`false`) otherwise. -/
def ladderOptAtS (i : ℕ) (zs : List (Step ladderGame)) : Bool :=
  match zs.getLast? with
  | some z =>
    if h : z.state = .u i then
      have hb : ladderGame.ActMin z.state = Bool := h ▸ rfl
      cast hb z.actMin
    else false
  | none => false

private lemma ladderOptAtS_nil (i : ℕ) : ladderOptAtS i [] = false := rfl
private lemma ladderOptAtS_singleton_u (i : ℕ) (b : Bool) :
    ladderOptAtS i [⟨.u i, (), b⟩] = b := by simp [ladderOptAtS]
private lemma ladderOptAtS_singleton_s (i k : ℕ) (a : Bool) :
    ladderOptAtS i [⟨.s k, a, ()⟩] = false := rfl
private lemma ladderOptAtS_cons (i : ℕ) (z₀ : Step ladderGame)
    {zs : List (Step ladderGame)} (hzs : zs ≠ []) :
    ladderOptAtS i (z₀ :: zs) = ladderOptAtS i zs := by
  dsimp [ladderOptAtS]; rw [List.getLast?_cons_of_ne_nil hzs]

/-- Optimal history-dependent Max strategy for `ladderGame`: goes `right` by default, and goes
`down` at `s i` whenever Min just played `up` at `u i`. -/
noncomputable def ladderOptMax : StrategyMax ladderGame
  | ⟨_, .u _⟩ | ⟨_, .t⟩ | ⟨_, .bot⟩ => PMF.pure ()
  | ⟨zs, .s i⟩ => PMF.pure (ladderOptAtS i zs)

private lemma shiftMax_two_ladderOptMax_right (i : ℕ) :
    shiftMax (shiftMax ladderOptMax ⟨.u i, (), false⟩) ⟨.s i, false, ()⟩ = ladderOptMax := by
  funext ⟨zs, st⟩
  cases st with
  | u _ | t | bot => rfl
  | s k =>
    let z₀ : Step ladderGame := ⟨.u i, (), false⟩; let z₁ : Step ladderGame := ⟨.s i, false, ()⟩
    change PMF.pure (ladderOptAtS k (z₀ :: z₁ :: zs)) = PMF.pure (ladderOptAtS k zs); congr 1
    cases zs with
    | nil =>
      rw [ladderOptAtS_cons k z₀ (List.cons_ne_nil _ _),
        ladderOptAtS_singleton_s, ladderOptAtS_nil]
    | cons z zs' =>
      rw [ladderOptAtS_cons k z₀ (List.cons_ne_nil _ _),
        ladderOptAtS_cons k z₁ (List.cons_ne_nil _ _)]

private lemma shiftMax_one_ladderOptMax_s_right (i : ℕ) :
    shiftMax ladderOptMax ⟨.s i, false, ()⟩ = ladderOptMax := by
  funext ⟨zs, st⟩
  cases st with
  | u _ | t | bot => rfl
  | s k =>
    let z₁ : Step ladderGame := ⟨.s i, false, ()⟩
    change PMF.pure (ladderOptAtS k (z₁ :: zs)) = PMF.pure (ladderOptAtS k zs); congr 1
    cases zs with
    | nil => rw [ladderOptAtS_singleton_s, ladderOptAtS_nil]
    | cons z zs' => rw [ladderOptAtS_cons k z₁ (List.cons_ne_nil _ _)]

private lemma ladder_u_ne_t (i : ℕ) : (LadderState.u i) ∉ ({LadderState.t} : Set LadderState) :=
  fun h ↦ LadderState.noConfusion (Set.mem_singleton_iff.mp h)

private lemma ladder_s_ne_t (i : ℕ) : (LadderState.s i) ∉ ({LadderState.t} : Set LadderState) :=
  fun h ↦ LadderState.noConfusion (Set.mem_singleton_iff.mp h)

private lemma playProb_ladderOptMax_u_within :
    ∀ (n i : ℕ) (π : StrategyMin ladderGame),
      ladderVal (.u i) - (1 / 2 : ℝ) ^ n ≤
        playProb ladderGame (.u i) ladderOptMax π
          (reachWithinTarget ladderGame .t (2 * n)) := by
  intro n
  induction n with
  | zero =>
    intro i π
    have hle := ladderVal_le_one (.u i)
    have h0 := playProb_nonneg ladderGame (.u i) ladderOptMax π
      (reachWithinTarget ladderGame .t 0)
    simp only [pow_zero]; linarith
  | succ m ih =>
    intro i π
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [h2, playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_u_ne_t i)]
    simp only [History.single_def]
    have ha_u : ladderOptMax ⟨[], .u i⟩ = PMF.pure () := rfl
    rw [ha_u, expect_pure]
    set β : PMF Bool := π ⟨[], .u i⟩
    rw [expect_bool_ce]
    have htrue :
        expect (ladderGame.trans (.u i) () true) (fun s₁ ↦
          playProb ladderGame s₁ (shiftMax ladderOptMax ⟨.u i, (), true⟩)
            (shiftMin π ⟨.u i, (), true⟩) (reachWithinTarget ladderGame .t (2 * m + 1))) =
        ladderY i := by
      change expect (PMF.pure (LadderState.s i)) _ = ladderY i
      rw [expect_pure, playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_s_ne_t i)]
      simp only [History.single_def]
      have hs_act : shiftMax ladderOptMax ⟨.u i, (), true⟩ ⟨[], .s i⟩ = PMF.pure true := by
        simp [shiftMax_apply, History.consStep_def, ladderOptMax, ladderOptAtS]
      rw [hs_act, expect_pure, expect_unit_ce, expect_ladder_s_down]
      have ht_end : playProb ladderGame .t
          (shiftMax (shiftMax ladderOptMax ⟨.u i, (), true⟩) ⟨.s i, true, ()⟩)
          (shiftMin (shiftMin π ⟨.u i, (), true⟩) ⟨.s i, true, ()⟩)
          (reachWithinTarget ladderGame .t (2 * m)) = 1 := by
        cases m with
        | zero => classical rw [playProb_reachWithinSet_zero]; simp
        | succ k =>
          exact playProb_reachWithinSet_succ_of_mem ladderGame (Set.mem_singleton LadderState.t)
            (shiftMax (shiftMax ladderOptMax ⟨.u i, (), true⟩) ⟨.s i, true, ()⟩)
            (shiftMin (shiftMin π ⟨.u i, (), true⟩) ⟨.s i, true, ()⟩) (2 * k + 1)
      rw [ht_end, playProb_reachWithinTarget_eq_zero_of_isSink_ne ladderGame
        ladderGame_isSink_bot (top := .t) (by decide)]; ring
    have hfalse_ge :
        ladderVal (.u i) - (1 / 2 : ℝ) ^ (m + 1) ≤
        expect (ladderGame.trans (.u i) () false) (fun s₁ ↦
          playProb ladderGame s₁ (shiftMax ladderOptMax ⟨.u i, (), false⟩)
            (shiftMin π ⟨.u i, (), false⟩) (reachWithinTarget ladderGame .t (2 * m + 1))) := by
      rw [expect_ladder_u_right,
        playProb_reachWithinSet_succ_of_mem ladderGame (Set.mem_singleton LadderState.t)
          (shiftMax ladderOptMax ⟨.u i, (), false⟩) (shiftMin π ⟨.u i, (), false⟩) (2 * m),
        playProb_reachWithinTarget_eq_zero_of_isSink_ne ladderGame
          ladderGame_isSink_bot (top := .t) (by decide)]
      have hs_ge :
          ladderVal (.u (i + 1)) - (1 / 2 : ℝ) ^ m ≤
          playProb ladderGame (.s i) (shiftMax ladderOptMax ⟨.u i, (), false⟩)
            (shiftMin π ⟨.u i, (), false⟩) (reachWithinTarget ladderGame .t (2 * m + 1)) := by
        rw [playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_s_ne_t i)]
        simp only [History.single_def]
        have hs_act : shiftMax ladderOptMax ⟨.u i, (), false⟩ ⟨[], .s i⟩ = PMF.pure false := by
          simp [shiftMax_apply, History.consStep_def, ladderOptMax, ladderOptAtS]
        rw [hs_act, expect_pure, expect_unit_ce]
        change ladderVal (.u (i + 1)) - (1 / 2 : ℝ) ^ m ≤
          expect (PMF.pure (LadderState.u (i + 1))) _
        rw [expect_pure, shiftMax_two_ladderOptMax_right]
        exact ih (i + 1) (shiftMin (shiftMin π ⟨.u i, (), false⟩) ⟨.s i, false, ()⟩)
      have heq_u := ladderVal_u_right_eq i
      change (1 / 2 : ℝ) * ladderVal (.u (i + 1)) +
        (1 / 4 - (1 / 2 : ℝ) ^ (i + 2)) = ladderVal (.u i) at heq_u
      have hpow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ']
      linarith
    have hsum := bool_pmf_sum_toReal β
    have hy_ge : ladderVal (.u i) - (1 / 2 : ℝ) ^ (m + 1) ≤ ladderY i := by
      have h1 := ladderVal_u_lt_ladderY i
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith
    have h1 : (β true).toReal * (ladderVal (.u i) - (1 / 2 : ℝ) ^ (m + 1)) ≤
        (β true).toReal * ladderY i :=
      mul_le_mul_of_nonneg_left hy_ge ENNReal.toReal_nonneg
    have h2 : (β false).toReal * (ladderVal (.u i) - (1 / 2 : ℝ) ^ (m + 1)) ≤
        (β false).toReal * expect (ladderGame.trans (.u i) () false) (fun s₁ ↦
          playProb ladderGame s₁ (shiftMax ladderOptMax ⟨.u i, (), false⟩)
            (shiftMin π ⟨.u i, (), false⟩) (reachWithinTarget ladderGame .t (2 * m + 1))) :=
      mul_le_mul_of_nonneg_left hfalse_ge ENNReal.toReal_nonneg
    rw [htrue]
    calc ladderVal (.u i) - (1 / 2 : ℝ) ^ (m + 1)
        = ((β true).toReal + (β false).toReal) * (ladderVal (.u i) - (1 / 2 : ℝ) ^ (m + 1)) := by
          rw [hsum, one_mul]
      _ ≤ _ := by linarith

private lemma playProb_ladderOptMax_u_ge (i : ℕ) (π : StrategyMin ladderGame) :
    ladderVal (.u i) ≤
      playProb ladderGame (.u i) ladderOptMax π (reachTarget ladderGame .t) := by
  have htend_lhs :
      Filter.Tendsto (fun n : ℕ ↦ ladderVal (.u i) - (1 / 2 : ℝ) ^ n) Filter.atTop
        (nhds (ladderVal (.u i))) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub h0
  have htend_rhs :
      Filter.Tendsto
        (fun n : ℕ ↦
          playProb ladderGame (.u i) ladderOptMax π (reachWithinTarget ladderGame .t (2 * n)))
        Filter.atTop
        (nhds (playProb ladderGame (.u i) ladderOptMax π (reachTarget ladderGame .t))) :=
    (tendsto_playProb_reachWithinSet ladderGame (.u i) ladderOptMax π
      ({LadderState.t} : Set LadderState)).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
        fun b ↦ ⟨b, by omega⟩)
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs fun n ↦ playProb_ladderOptMax_u_within n i π

private lemma playProb_ladderOptMax_s_ge (i : ℕ) (π : StrategyMin ladderGame) :
    ladderVal (.s i) ≤
      playProb ladderGame (.s i) ladderOptMax π (reachTarget ladderGame .t) := by
  rw [playProb_step ladderGame (.s i) ladderOptMax π (measurableSet_reachSet _ _)]
  simp only [History.single_def]
  have ha : ladderOptMax ⟨[], .s i⟩ = PMF.pure false := rfl
  rw [ha, expect_pure, expect_unit_ce]
  change ladderVal (.s i) ≤ expect (PMF.pure (LadderState.u (i + 1))) _
  rw [expect_pure, reachTarget_consPlay_preimage_of_ne ladderGame (ladder_s_ne_t i),
    shiftMax_one_ladderOptMax_s_right]
  exact playProb_ladderOptMax_u_ge (i + 1) (shiftMin π ⟨.s i, false, ()⟩)

/-- Exact reachability value at `u i` in `ladderGame`:
$\mathrm{val}(\mathrm{Reach}(t))(u_i) = 1/2 - 1/(3 \cdot 2^i)$. -/
theorem gameVal_ladderGame_u (i : ℕ) :
    gameVal ladderGame (reachTarget ladderGame .t) (.u i) = 1 / 2 - 1 / (3 * (2 : ℝ) ^ i) :=
  le_antisymm ((lowerVal_le_upperVal _ _ _).trans (upperVal_ladderGame_le (.u i)))
    (le_gameVal_of_strategy ladderGame (reachTarget ladderGame .t) (.u i)
      ladderOptMax (ladderVal (.u i)) (playProb_ladderOptMax_u_ge i))

/-- Exact reachability value at `s i` in `ladderGame`:
$\mathrm{val}(\mathrm{Reach}(t))(s_i) = 1/2 - 1/(3 \cdot 2^{i+1})$. -/
theorem gameVal_ladderGame_s (i : ℕ) :
    gameVal ladderGame (reachTarget ladderGame .t) (.s i) =
      1 / 2 - 1 / (3 * (2 : ℝ) ^ (i + 1)) :=
  le_antisymm ((lowerVal_le_upperVal _ _ _).trans (upperVal_ladderGame_le (.s i)))
    (le_gameVal_of_strategy ladderGame (reachTarget ladderGame .t) (.s i)
      ladderOptMax (ladderVal (.s i)) (playProb_ladderOptMax_s_ge i))

/-- Max has an optimal history-dependent strategy from `u 0` in `ladderGame`. -/
theorem exists_isOptimalMax_ladderGame :
    ∃ σ : StrategyMax ladderGame,
      IsOptimalMax ladderGame (reachTarget ladderGame .t) (.u 0) σ := by
  refine ⟨ladderOptMax, (isOptimalMax_iff _ _ _ _).mpr fun π ↦ ?_⟩
  rw [gameVal_ladderGame_u 0]; exact playProb_ladderOptMax_u_ge 0 π

private noncomputable def ladderMinConst (b : Bool) : StrategyMin ladderGame :=
  memorylessMin fun
    | .u _ => PMF.pure b
    | .s _ | .t | .bot => PMF.pure ()

private lemma playProb_ladder_markov_alwaysUp_within :
    ∀ (n i : ℕ) (α : ℕ → (st : LadderState) → PMF (ladderGame.ActMax st)),
      (∀ k : ℕ, α (2 * k + 1) (.s (i + k)) = PMF.pure false) →
      playProb ladderGame (.u i) (markovMax α) (ladderMinConst true)
        (reachWithinTarget ladderGame .t n) = 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => intro i α _; classical rw [playProb_reachWithinSet_zero, ite_eq_right (ladder_u_ne_t i)]
  | one =>
    intro i α _
    rw [playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_u_ne_t i)]
    simp only [History.single_def]
    have hb_u : ladderMinConst true ⟨[], .u i⟩ = PMF.pure true := rfl
    rw [expect_unit_ce, hb_u, expect_pure]
    change expect (PMF.pure (LadderState.s i)) _ = 0
    rw [expect_pure]; classical rw [playProb_reachWithinSet_zero, ite_eq_right (ladder_s_ne_t i)]
  | more m ih _ =>
    intro i α hfalse
    rw [playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_u_ne_t i)]
    simp only [History.single_def]
    have hb_u : ladderMinConst true ⟨[], .u i⟩ = PMF.pure true := rfl
    rw [expect_unit_ce, hb_u, expect_pure]
    change expect (PMF.pure (LadderState.s i)) _ = 0
    rw [expect_pure, shiftMax_markovMax]
    have hshift_min : shiftMin (ladderMinConst true) ⟨.u i, (), true⟩ = ladderMinConst true := rfl
    rw [hshift_min, playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_s_ne_t i)]
    simp only [History.single_def]
    have ha : markovMax (fun t ↦ α (t + 1)) ⟨[], .s i⟩ = PMF.pure false := by simpa using hfalse 0
    rw [ha, expect_pure, expect_unit_ce]
    change expect (PMF.pure (LadderState.u (i + 1))) _ = 0
    rw [expect_pure, shiftMax_markovMax]
    have hshift_min₂ :
        shiftMin (ladderMinConst true) ⟨.s i, false, ()⟩ = ladderMinConst true := rfl
    rw [hshift_min₂]
    refine ih (i + 1) (fun t ↦ α (t + 1 + 1)) fun k ↦ ?_
    have hk := hfalse (k + 1)
    have hidx : 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 := by ring
    have hst : i + 1 + k = i + (k + 1) := by ring
    rwa [hidx, hst]

private lemma playProb_ladder_markov_u_right_step
    (α : ℕ → (st : LadderState) → PMF (ladderGame.ActMax st)) (k : ℕ) :
    playProb ladderGame (.u k) (markovMax α) (ladderMinConst false)
      (reachTarget ladderGame .t) =
    (1 / 2 : ℝ) * playProb ladderGame (.s k) (markovMax fun n ↦ α (n + 1)) (ladderMinConst false)
      (reachTarget ladderGame .t) + (1 / 4 - (1 / 2 : ℝ) ^ (k + 2)) := by
  rw [playProb_step ladderGame (.u k) (markovMax α) (ladderMinConst false)
    (measurableSet_reachSet _ _)]
  simp only [History.single_def]
  have hb_u : ladderMinConst false ⟨[], .u k⟩ = PMF.pure false := rfl
  rw [expect_unit_ce, hb_u, expect_pure, expect_ladder_u_right,
    reachTarget_consPlay_preimage_of_ne ladderGame (ladder_u_ne_t k),
    playProb_reachTarget_of_isSink ladderGame ladderGame_isSink_t,
    playProb_reachTarget_eq_zero_of_isSink_ne ladderGame ladderGame_isSink_bot (top := .t)
      (by decide), shiftMax_markovMax]
  have hshift_min : shiftMin (ladderMinConst false) ⟨.u k, (), false⟩ = ladderMinConst false := rfl
  rw [hshift_min]; ring

private lemma playProb_ladder_markov_s_right_step
    (α : ℕ → (st : LadderState) → PMF (ladderGame.ActMax st)) (k : ℕ)
    (hfalse : α 0 (.s k) = PMF.pure false) :
    playProb ladderGame (.s k) (markovMax α) (ladderMinConst false)
      (reachTarget ladderGame .t) =
    playProb ladderGame (.u (k + 1)) (markovMax fun n ↦ α (n + 1)) (ladderMinConst false)
      (reachTarget ladderGame .t) := by
  rw [playProb_step ladderGame (.s k) (markovMax α) (ladderMinConst false)
    (measurableSet_reachSet _ _)]
  simp only [History.single_def]
  have ha : markovMax α ⟨[], .s k⟩ = PMF.pure false := hfalse
  rw [ha, expect_pure, expect_unit_ce]
  change expect (PMF.pure (LadderState.u (k + 1))) _ = _
  rw [expect_pure, reachTarget_consPlay_preimage_of_ne ladderGame (ladder_s_ne_t k),
    shiftMax_markovMax]; rfl

private lemma playProb_ladder_alwaysRight_within :
    ∀ (n : ℕ) (st : LadderState) (σ : StrategyMax ladderGame),
      playProb ladderGame st σ (ladderMinConst false)
        (reachWithinTarget ladderGame .t n) ≤ ladderVal st
  | 0, st, _ => by
    classical
    rw [playProb_reachWithinSet_zero]
    split_ifs with h
    · rw [Set.mem_singleton_iff.mp h]; rfl
    · exact ladderVal_nonneg st
  | n + 1, .t, _ => (playProb_le_one _ _ _ _ _).trans_eq rfl
  | n + 1, .bot, σ =>
    (playProb_reachWithinTarget_eq_zero_of_isSink_ne ladderGame
      ladderGame_isSink_bot (top := .t) (by decide) σ _ n.succ).le
  | n + 1, .u i, σ => by
    rw [playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_u_ne_t i)]
    simp only [History.single_def]; rw [expect_unit_ce]
    have hb : ladderMinConst false ⟨[], .u i⟩ = PMF.pure false := rfl
    rw [hb, expect_pure, expect_ladder_u_right]
    have hs : playProb ladderGame (.s i) (shiftMax σ ⟨.u i, (), false⟩)
        (shiftMin (ladderMinConst false) ⟨.u i, (), false⟩)
        (reachWithinTarget ladderGame .t n) ≤ ladderVal (.s i) :=
      playProb_ladder_alwaysRight_within n (.s i) (shiftMax σ ⟨.u i, (), false⟩)
    have ht : playProb ladderGame .t (shiftMax σ ⟨.u i, (), false⟩)
        (shiftMin (ladderMinConst false) ⟨.u i, (), false⟩)
        (reachWithinTarget ladderGame .t n) ≤ 1 := playProb_le_one _ _ _ _ _
    have hbot := playProb_reachWithinTarget_eq_zero_of_isSink_ne ladderGame
      ladderGame_isSink_bot (top := .t) (by decide) (shiftMax σ ⟨.u i, (), false⟩)
      (shiftMin (ladderMinConst false) ⟨.u i, (), false⟩) n
    have hq := one_div_two_pow_add_two_le_quarter i; have heq := ladderVal_u_right_eq i
    change (1 / 2 : ℝ) * ladderVal (.s i) + (1 / 4 - (1 / 2 : ℝ) ^ (i + 2)) =
      ladderVal (.u i) at heq
    rw [hbot, mul_zero, add_zero]; nlinarith
  | n + 1, .s i, σ => by
    rw [playProb_reachWithinSet_succ_of_not_mem ladderGame (ladder_s_ne_t i)]
    simp only [History.single_def]; rw [expect_bool_ce, expect_unit_ce, expect_unit_ce]
    change (σ ⟨[], .s i⟩ true).toReal * expect (ladderGame.trans (.s i) true ()) _ +
      (σ ⟨[], .s i⟩ false).toReal * expect (PMF.pure (LadderState.u (i + 1))) _ ≤
      ladderVal (.s i)
    rw [expect_ladder_s_down, expect_pure]
    have ht : playProb ladderGame .t (shiftMax σ ⟨.s i, true, ()⟩)
        (shiftMin (ladderMinConst false) ⟨.s i, true, ()⟩)
        (reachWithinTarget ladderGame .t n) ≤ 1 := playProb_le_one _ _ _ _ _
    have hbot := playProb_reachWithinTarget_eq_zero_of_isSink_ne ladderGame
      ladderGame_isSink_bot (top := .t) (by decide) (shiftMax σ ⟨.s i, true, ()⟩)
      (shiftMin (ladderMinConst false) ⟨.s i, true, ()⟩) n
    have hu : playProb ladderGame (.u (i + 1)) (shiftMax σ ⟨.s i, false, ()⟩)
        (shiftMin (ladderMinConst false) ⟨.s i, false, ()⟩)
        (reachWithinTarget ladderGame .t n) ≤ ladderVal (.s i) :=
      playProb_ladder_alwaysRight_within n (.u (i + 1)) (shiftMax σ ⟨.s i, false, ()⟩)
    have hy0 := ladderY_nonneg i; have hsum := bool_pmf_sum_toReal (σ ⟨[], .s i⟩)
    have htrue_s : ladderY i * playProb ladderGame .t (shiftMax σ ⟨.s i, true, ()⟩)
        (shiftMin (ladderMinConst false) ⟨.s i, true, ()⟩)
        (reachWithinTarget ladderGame .t n) +
      (1 - ladderY i) * playProb ladderGame .bot (shiftMax σ ⟨.s i, true, ()⟩)
        (shiftMin (ladderMinConst false) ⟨.s i, true, ()⟩)
        (reachWithinTarget ladderGame .t n) ≤ ladderVal (.s i) := by
      rw [hbot, mul_zero, add_zero]; nlinarith [(ladderY_lt_ladderVal_s i).le]
    have h1 := mul_le_mul_of_nonneg_left htrue_s (ENNReal.toReal_nonneg (a := σ ⟨[], .s i⟩ true))
    have h2 := mul_le_mul_of_nonneg_left hu (ENNReal.toReal_nonneg (a := σ ⟨[], .s i⟩ false))
    calc _ ≤ (σ ⟨[], .s i⟩ true).toReal * ladderVal (.s i) +
            (σ ⟨[], .s i⟩ false).toReal * ladderVal (.s i) := add_le_add h1 h2
      _ = ladderVal (.s i) := by rw [← add_mul, hsum, one_mul]

private lemma playProb_ladder_markov_s_pos_lt
    (α : ℕ → (st : LadderState) → PMF (ladderGame.ActMax st)) (j : ℕ)
    (hpos : 0 < (α 0 (.s j) true).toReal) :
    playProb ladderGame (.s j) (markovMax α) (ladderMinConst false)
      (reachTarget ladderGame .t) < ladderVal (.s j) := by
  rw [playProb_step ladderGame (.s j) (markovMax α) (ladderMinConst false)
    (measurableSet_reachSet _ _)]
  simp only [History.single_def]
  have ha : markovMax α ⟨[], .s j⟩ = α 0 (.s j) := rfl
  rw [ha, expect_bool_ce, expect_unit_ce, expect_unit_ce]
  change (α 0 (.s j) true).toReal * expect (ladderGame.trans (.s j) true ()) _ +
    (α 0 (.s j) false).toReal * expect (PMF.pure (LadderState.u (j + 1))) _ < ladderVal (.s j)
  rw [expect_ladder_s_down, expect_pure]
  simp only [reachTarget_consPlay_preimage_of_ne ladderGame (ladder_s_ne_t j),
    playProb_reachTarget_of_isSink ladderGame ladderGame_isSink_t,
    playProb_reachTarget_eq_zero_of_isSink_ne ladderGame ladderGame_isSink_bot (top := .t)
      (by decide), mul_one, mul_zero, add_zero]
  have hu0 : playProb ladderGame (.u (j + 1))
      (shiftMax (markovMax α) ⟨.s j, false, ()⟩)
      (shiftMin (ladderMinConst false) ⟨.s j, false, ()⟩)
      (reachTarget ladderGame .t) ≤ ladderVal (.s j) :=
    le_of_tendsto'
      (tendsto_playProb_reachWithinSet ladderGame (.u (j + 1)) _ _ ({LadderState.t} : Set _))
      fun n ↦ playProb_ladder_alwaysRight_within n (.u (j + 1)) _
  have hsum := bool_pmf_sum_toReal (α 0 (.s j))
  have h1 : (α 0 (.s j) true).toReal * ladderY j <
      (α 0 (.s j) true).toReal * ladderVal (.s j) :=
    mul_lt_mul_of_pos_left (ladderY_lt_ladderVal_s j) hpos
  have h2 : (α 0 (.s j) false).toReal * _ ≤ (α 0 (.s j) false).toReal * ladderVal (.s j) :=
    mul_le_mul_of_nonneg_left hu0 ENNReal.toReal_nonneg
  have htot : (α 0 (.s j) true).toReal * ladderVal (.s j) +
      (α 0 (.s j) false).toReal * ladderVal (.s j) = ladderVal (.s j) := by
    rw [← add_mul, hsum, one_mul]
  linarith

/-- **Example 3 (`fig:turn-fb-optmax-lower`, `esparza.tex:834-846`)**: No Markov (step-counter)
Max strategy is optimal from `u 0` in `ladderGame`. -/
theorem not_exists_markov_isOptimalMax_ladderGame :
    ¬ ∃ σ : StrategyMax ladderGame,
      IsMarkovMax σ ∧ IsOptimalMax ladderGame (reachTarget ladderGame .t) (.u 0) σ := by
  classical
  rintro ⟨σ, ⟨α, rfl⟩, hopt⟩
  rw [isOptimalMax_iff, gameVal_ladderGame_u 0] at hopt
  by_cases hex : ∃ i : ℕ, 0 < (α (2 * i + 1) (.s i) true).toReal
  · let j := Nat.find hex
    have hj_pos : 0 < (α (2 * j + 1) (.s j) true).toReal := Nat.find_spec hex
    have hj_min : ∀ k < j, α (2 * k + 1) (.s k) = PMF.pure false := fun k hk ↦
      pmf_bool_eq_pure_false_of_true_zero _
        (le_antisymm (not_lt.mp (Nat.find_min hex hk)) ENNReal.toReal_nonneg)
    have hj_lt :
        playProb ladderGame (.u j) (markovMax fun n ↦ α (n + 2 * j)) (ladderMinConst false)
          (reachTarget ladderGame .t) < ladderVal (.u j) := by
      rw [playProb_ladder_markov_u_right_step]
      have hs_lt := playProb_ladder_markov_s_pos_lt (fun n ↦ α (n + 1 + 2 * j)) j
        (by simpa [Nat.add_comm, Nat.add_left_comm] using hj_pos)
      have heq_u := ladderVal_u_right_eq j
      linarith
    have hback : ∀ d : ℕ, d ≤ j →
        playProb ladderGame (.u (j - d)) (markovMax fun n ↦ α (n + 2 * (j - d)))
          (ladderMinConst false) (reachTarget ladderGame .t) < ladderVal (.u (j - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa using hj_lt
      | succ d' ih =>
        intro hd
        set k := j - (d' + 1)
        have hk_lt : k < j := Nat.sub_lt_of_pos_le (Nat.zero_lt_succ d') hd
        have hk1 : k + 1 = j - d' := by omega
        rw [playProb_ladder_markov_u_right_step,
          playProb_ladder_markov_s_right_step (fun n ↦ α (n + 1 + 2 * k)) k (by
            have hidx : 0 + 1 + 2 * k = 2 * k + 1 := by ring
            rw [hidx]; exact hj_min _ hk_lt)]
        have hih := ih (Nat.le_of_succ_le hd)
        have hshift_eq : (fun n ↦ α (n + 1 + 1 + 2 * k)) = fun n ↦ α (n + 2 * (j - d')) := by
          funext n; congr 1; omega
        rw [hk1, hshift_eq]
        have heq_u := ladderVal_u_right_eq k
        change (1 / 2 : ℝ) * ladderVal (.u (k + 1)) +
          (1 / 4 - (1 / 2 : ℝ) ^ (k + 2)) = ladderVal (.u k) at heq_u
        rw [hk1] at heq_u; linarith
    have h0 := hback j le_rfl
    simp only [Nat.sub_self, mul_zero, add_zero] at h0
    have h1 := hopt (ladderMinConst false)
    dsimp [ladderVal] at h0; linarith
  · have hfalse : ∀ k : ℕ, α (2 * k + 1) (.s (0 + k)) = PMF.pure false := by
      intro k; rw [zero_add]
      exact pmf_bool_eq_pure_false_of_true_zero _
        (le_antisymm (not_lt.mp fun hlt ↦ hex ⟨k, hlt⟩) ENNReal.toReal_nonneg)
    have hle : playProb ladderGame (.u 0) (markovMax α) (ladderMinConst true)
        (reachTarget ladderGame .t) ≤ 0 :=
      le_of_tendsto'
        (tendsto_playProb_reachWithinSet ladderGame (.u 0) (markovMax α)
          (ladderMinConst true) ({LadderState.t} : Set LadderState))
        fun n ↦ (playProb_ladder_markov_alwaysUp_within n 0 α hfalse).le
    have h1 := hopt (ladderMinConst true)
    linarith

/-- **Example 3 (`fig:turn-fb-optmax-lower`, `esparza.tex:834-846`)**: No memoryless Max strategy
is optimal from `u 0` in `ladderGame`. -/
theorem not_exists_memoryless_isOptimalMax_ladderGame :
    ¬ ∃ σ : StrategyMax ladderGame,
      IsMemorylessMax σ ∧ IsOptimalMax ladderGame (reachTarget ladderGame .t) (.u 0) σ := by
  rintro ⟨σ, hmem, hopt⟩
  exact not_exists_markov_isOptimalMax_ladderGame ⟨σ, hmem.isMarkovMax, hopt⟩
end TurnBasedLadder
end Papers.arxiv_2401_13390
