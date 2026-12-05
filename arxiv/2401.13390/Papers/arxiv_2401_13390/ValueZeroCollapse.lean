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

public import Papers.arxiv_2401_13390.EpsReachability

/-!
# Value-0 State Collapse and Optimality Partition $S_0 / S_1 / S_0^+$

Formalizes the value-$0$ state collapse and optimality partition from Section 6
(*Proof of Theorem 1*, `esparza.tex:860-870`) of *Memoryless Strategies in Stochastic Reachability
Games* (`arXiv:2401.13390v1`):

- **Value-$0$ state collapse (`esparza.tex:864-869`)**:
  `zeroValSet` defines $\{s \in S \mid \mathrm{val}_{\mathcal{G}, \mathrm{Reach}(\top)}(s) = 0\}$.
  When Min's action sets are finite, `exists_min_action_stay_zeroValSet` shows every $s \in Z$
  admits a pure Min action $b_0 \in B(s)$ keeping every successor in $Z$. Collapsing $Z$ to a
  single losing sink $\bot'$ in `collapseGame` preserves game values (`gameVal_collapseGame`),
  makes $\bot'$ the unique value-$0$ state (`zeroValSet_collapseGame`), and transfers memoryless
  $\varepsilon$-optimal and $S_0$-optimal Max strategies back to the original game
  (`isEpsOptimalMax_liftCollapseActionMax`, `isOptimalMax_liftCollapseActionMax`).
- **Optimality partition (`esparza.tex:861, 869`)**:
  Defines $S_0 = \mathrm{optSet}$ (states where Max has an optimal strategy for
  $\mathrm{Reach}(\top)$), $S_1 = \mathrm{nonOptSet} = S \setminus S_0$, and
  $S_0^+ = \mathrm{optPosSet} = S_0 \setminus \{\bot\}$.

## Main declarations

- `Papers.arxiv_2401_13390.zeroValSet`
- `Papers.arxiv_2401_13390.exists_min_action_stay_zeroValSet`
- `Papers.arxiv_2401_13390.CollapseState`, `Papers.arxiv_2401_13390.collapseGame`
- `Papers.arxiv_2401_13390.gameVal_collapseGame`,
  `Papers.arxiv_2401_13390.zeroValSet_collapseGame`
- `Papers.arxiv_2401_13390.optSet`, `Papers.arxiv_2401_13390.nonOptSet`,
  `Papers.arxiv_2401_13390.optPosSet`
- `Papers.arxiv_2401_13390.liftCollapseActionMax`
- `Papers.arxiv_2401_13390.isEpsOptimalMax_liftCollapseActionMax`,
  `Papers.arxiv_2401_13390.isOptimalMax_liftCollapseActionMax`

## Source correspondence

Corresponds to Section 6 (`esparza.tex:860-870`) of `esparza.tex`
(`arXiv:2401.13390v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13390

open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory

section ZeroValueCollapse

universe u v w

variable {S : Type u}

/-- The set of value-$0$ states for reaching $\top$:
$Z = \{s \in S \mid \mathrm{val}_{\mathcal{G}, \mathrm{Reach}(\top)}(s) = 0\}$. -/
def zeroValSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top : S) : Set S :=
  {s : S | gameVal G (reachTarget G top) s = 0}

lemma mem_zeroValSet_iff (G : ConcurrentGame.{u, v, w} S) [Countable S] (top s : S) :
    s ∈ zeroValSet G top ↔ gameVal G (reachTarget G top) s = 0 := Iff.rfl

lemma notMem_zeroValSet_iff_pos (G : ConcurrentGame.{u, v, w} S) [Countable S] (top s : S) :
    s ∉ zeroValSet G top ↔ 0 < gameVal G (reachTarget G top) s := by
  rw [mem_zeroValSet_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (gameVal_nonneg G (reachTarget G top) s) (Ne.symm h),
    fun h ↦ h.ne'⟩

lemma top_notMem_zeroValSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top : S) :
    top ∉ zeroValSet G top := by
  rw [mem_zeroValSet_iff, gameVal_reachSet_of_mem G (Set.mem_singleton top)]
  exact one_ne_zero

lemma bot_mem_zeroValSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot) :
    bot ∈ zeroValSet G top := by
  rw [mem_zeroValSet_iff]
  refine le_antisymm ?_ (gameVal_nonneg G (reachTarget G top) bot)
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  let _ : Nonempty (StrategyMax G) := ⟨σ₀⟩
  let _ : Nonempty (StrategyMin G) := ⟨π₀⟩
  refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ ↦ ?_)
  have h0 := playProb_reachSet_eq_zero_of_isSink G hbot
    (Set.mem_singleton_iff.not.mpr hne.symm) σ π₀
  exact (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦ playProb_nonneg _ _ _ _ _⟩
    ⟨π₀, rfl⟩).trans h0.le

private noncomputable def fullSupportWeight {α : Type*} [Countable α] (a : α) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) ^ ((Encodable.ofCountable α).encode a + 1)

private lemma fullSupportWeight_sum_bounds {α : Type*} [Nonempty α] [Countable α] :
    0 < (∑' a : α, fullSupportWeight a) ∧ (∑' a : α, fullSupportWeight a) ≠ ⊤ := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hpos : 0 < ∑' a : α, fullSupportWeight a :=
    (ENNReal.pow_pos (by norm_num) _).trans_le (le_tsum fullSupportWeight a₀)
  have hle : (∑' a : α, fullSupportWeight a) ≤ ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
    CompleteLattice.summable.tsum_le_tsum_of_inj (g := fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1))
      (fun a ↦ (Encodable.ofCountable α).encode a)
      (fun _ _ h ↦ (Encodable.ofCountable α).encode_injective h)
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) CompleteLattice.summable
  have hgeom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
    simp_rw [pow_succ', one_div]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  rw [hgeom] at hle
  exact ⟨hpos, ne_top_of_le_ne_top ENNReal.one_ne_top hle⟩

private noncomputable def fullSupportPMF {α : Type*} [Nonempty α] [Countable α] : PMF α := by
  let Z := ∑' a : α, fullSupportWeight a
  obtain ⟨hZ0, hZt⟩ := fullSupportWeight_sum_bounds (α := α)
  refine ⟨fun a ↦ fullSupportWeight a / Z, ?_⟩
  have hs : HasSum (fun a : α ↦ fullSupportWeight a / Z) (∑' a : α, fullSupportWeight a / Z) :=
    CompleteLattice.summable.hasSum
  have heq : (∑' a : α, fullSupportWeight a / Z) = 1 := by
    simp_rw [div_eq_mul_inv]; rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hZ0.ne' hZt]
  rwa [heq] at hs

private lemma fullSupportPMF_pos {α : Type*} [Nonempty α] [Countable α] (a : α) :
    0 < (fullSupportPMF (α := α) a).toReal := by
  obtain ⟨_, hZt⟩ := fullSupportWeight_sum_bounds (α := α)
  have hne0 : fullSupportPMF (α := α) a ≠ 0 := by
    change fullSupportWeight a / (∑' x : α, fullSupportWeight x) ≠ 0
    exact ENNReal.div_ne_zero.mpr ⟨(ENNReal.pow_pos (by norm_num) _).ne', hZt⟩
  exact ENNReal.toReal_pos hne0 (PMF.apply_ne_top _ a)

/-- **Value-$0$ invariance (`esparza.tex:864-865`)**: when Min's action sets are finite, at every
value-$0$ state $s \in Z$, Min has a pure action $b_0 \in B(s)$ such that for all Max actions
$a \in A(s)$, every successor state $t$ with positive transition probability lies in $Z$. -/
theorem exists_min_action_stay_zeroValSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top : S} (htop : G.IsSink top)
    {s : S} (hs : s ∈ zeroValSet G top) :
    ∃ b₀ : G.ActMin s, ∀ (a : G.ActMax s) (t : S),
      (G.trans s a b₀ t).toReal ≠ 0 → t ∈ zeroValSet G top := by
  have _ : Nonempty (G.ActMax s) := G.actMax_nonempty s
  have _ : Countable (G.ActMax s) := G.actMax_countable s
  have _ : Nonempty (G.ActMin s) := G.actMin_nonempty s
  have _ : Finite (G.ActMin s) := hfinMin s
  let _ := Fintype.ofFinite (G.ActMin s)
  let v : S → ℝ := gameVal G (reachTarget G top)
  have hv0 : ∀ t : S, 0 ≤ v t := fun t ↦ gameVal_nonneg G (reachTarget G top) t
  have hv_bdd : ∀ t : S, |v t| ≤ 1 := fun t ↦
    abs_le.mpr ⟨by linarith [hv0 t], gameVal_le_one G (reachTarget G top) t⟩
  let K : G.ActMax s → G.ActMin s → ℝ := fun a b ↦ expect (G.trans s a b) v
  have hK_bdd : ∀ a b, |K a b| ≤ 1 := fun a b ↦ abs_expect_le (G.trans s a b) hv_bdd
  let α₀ : PMF (G.ActMax s) := fullSupportPMF
  have hbell := gameVal_reachTarget_bellman G hfinMin htop s
  change v s = sSup (Set.range fun α : PMF (G.ActMax s) ↦
    sInf (Set.range fun β : PMF (G.ActMin s) ↦ expect (G.mixedTrans s α β) v)) at hbell
  simp_rw [expect_mixedTrans_eq_mixedPayoff G s _ _ hv_bdd] at hbell
  have hle_zero : sInf (Set.range fun β : PMF (G.ActMin s) ↦ mixedPayoff K α₀ β) ≤ 0 := by
    have hvs0 : v s = 0 := hs
    rw [← hvs0, hbell]; exact le_csSup (bddAbove_sInf_mixedPayoff K hK_bdd) ⟨α₀, rfl⟩
  rw [sInf_mixedPayoff_eq_sInf_pure K hK_bdd α₀] at hle_zero
  have hfin_eq : Set.range (fun b : G.ActMin s ↦ mixedPayoff K α₀ (PMF.pure b)) =
      (fun b : G.ActMin s ↦ mixedPayoff K α₀ (PMF.pure b)) ''
        (Finset.univ : Finset (G.ActMin s)) := by ext r; simp
  rw [hfin_eq, ← Finset.inf'_eq_csInf_image (s := Finset.univ) Finset.univ_nonempty] at hle_zero
  obtain ⟨b₀, _, hb₀⟩ :=
    Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      (fun b : G.ActMin s ↦ mixedPayoff K α₀ (PMF.pure b))
  rw [hb₀, mixedPayoff_pure_right K hK_bdd] at hle_zero
  have hexp_nn : ∀ a : G.ActMax s, 0 ≤ (α₀ a).toReal * K a b₀ := fun a ↦
    mul_nonneg ENNReal.toReal_nonneg (expect_nonneg _ hv0)
  have hsum_a : Summable fun a : G.ActMax s ↦ (α₀ a).toReal * K a b₀ :=
    summable_expect_of_bdd α₀ fun a ↦ abs_expect_le _ hv_bdd
  have hterm_a : ∀ a : G.ActMax s, (α₀ a).toReal * K a b₀ = 0 := fun a ↦
    le_antisymm ((hsum_a.le_tsum a fun j _ ↦ hexp_nn j).trans hle_zero) (hexp_nn a)
  refine ⟨b₀, fun a t ht ↦ ?_⟩
  have hKa : K a b₀ = 0 := (mul_eq_zero.mp (hterm_a a)).resolve_left (fullSupportPMF_pos a).ne'
  have hterm_t : (G.trans s a b₀ t).toReal * v t = 0 :=
    le_antisymm (((summable_expect_of_bdd (G.trans s a b₀) hv_bdd).le_tsum t
      fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hv0 x)).trans hKa.le)
      (mul_nonneg ENNReal.toReal_nonneg (hv0 t))
  exact (mul_eq_zero.mp hterm_t).resolve_left ht

/-- Collapsed state space identifying all value-$0$ states in `zeroValSet G top` with `bot`
(`esparza.tex:866-869`). -/
abbrev CollapseState (G : ConcurrentGame.{u, v, w} S) [Countable S] (top bot : S) : Type u :=
  {s : S // s ∉ zeroValSet G top ∨ s = bot}

/-- Projection from `S` to `CollapseState G top bot` mapping every state in `zeroValSet G top`
to `bot` and fixing all other states. -/
noncomputable def collapseProj (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (s : S) : CollapseState G top bot := by
  classical
  exact if hs : s ∈ zeroValSet G top then ⟨bot, Or.inr rfl⟩ else ⟨s, Or.inl hs⟩

/-- Target state $\top$ in `CollapseState G top bot`. -/
def collapseTop (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (_htop : G.IsSink top) : CollapseState G top bot :=
  ⟨top, Or.inl (top_notMem_zeroValSet G top)⟩

/-- Losing sink $\bot$ in `CollapseState G top bot`. -/
def collapseBot (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) : CollapseState G top bot := ⟨bot, Or.inr rfl⟩

@[simp]
lemma collapseProj_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) {s : S} (hs : s ∈ zeroValSet G top) :
    collapseProj G top bot s = collapseBot G top bot := by
  classical
  simp [collapseProj, collapseBot, hs]

@[simp]
lemma collapseProj_of_notMem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) {s : S} (hs : s ∉ zeroValSet G top) :
    collapseProj G top bot s = ⟨s, Or.inl hs⟩ := by
  classical
  simp [collapseProj, hs]

lemma collapseTop_ne_collapseBot (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (htop : G.IsSink top) (hne : top ≠ bot) :
    collapseTop G htop ≠ collapseBot G top bot := fun h ↦ hne (congrArg Subtype.val h)

/-- Game obtained by merging all value-$0$ states `zeroValSet G top` into `bot`
(`esparza.tex:866-869`). -/
noncomputable def collapseGame (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) : ConcurrentGame.{u, v, w} (CollapseState G top bot) where
  ActMax u := G.ActMax u.1
  ActMin u := G.ActMin u.1
  actMax_nonempty u := G.actMax_nonempty u.1
  actMin_nonempty u := G.actMin_nonempty u.1
  actMax_countable u := G.actMax_countable u.1
  actMin_countable u := G.actMin_countable u.1
  trans u a b := (G.trans u.1 a b).map (collapseProj G top bot)

lemma collapseGame_trans (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (top bot : S) (u : CollapseState G top bot) (a : G.ActMax u.1) (b : G.ActMin u.1) :
    (collapseGame G top bot).trans u a b = (G.trans u.1 a b).map (collapseProj G top bot) :=
  rfl

lemma collapseGame_isSink_top (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (htop : G.IsSink top) :
    (collapseGame G top bot).IsSink (collapseTop G htop) := fun a b ↦ by
  dsimp only [collapseGame, collapseTop]
  rw [htop a b, PMF.pure_map, collapseProj_of_notMem G top bot (top_notMem_zeroValSet G top)]

lemma collapseGame_isSink_bot (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot) :
    (collapseGame G top bot).IsSink (collapseBot G top bot) := fun a b ↦ by
  dsimp only [collapseGame, collapseBot]
  rw [hbot a b, PMF.pure_map, collapseProj_of_mem G top bot (bot_mem_zeroValSet G hbot hne)]
  rfl

private def liftCollapseStep {G : ConcurrentGame.{u, v, w} S} [Countable S] {top bot : S}
    (z' : Step (collapseGame G top bot)) : Step G := ⟨z'.state.1, z'.actMax, z'.actMin⟩

private def liftCollapseHistory {G : ConcurrentGame.{u, v, w} S} [Countable S] {top bot : S}
    (h' : History (collapseGame G top bot)) : History G :=
  ⟨h'.prefixSteps.map liftCollapseStep, h'.lastState.1⟩

private noncomputable def projectCollapseStep {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (z : Step G) : Step (collapseGame G top bot) := by
  classical
  exact if h : (collapseProj G top bot z.state).1 = z.state then
    ⟨collapseProj G top bot z.state, Eq.ndrec z.actMax h.symm, Eq.ndrec z.actMin h.symm⟩
  else
    ⟨collapseProj G top bot z.state,
      (G.actMax_nonempty _).some, (G.actMin_nonempty _).some⟩

private lemma projectCollapseStep_eq {G : ConcurrentGame.{u, v, w} S} [Countable S] {top bot : S}
    (u : CollapseState G top bot) (hu_nz : u.1 ∉ zeroValSet G top)
    (a : G.ActMax u.1) (b : G.ActMin u.1) :
    projectCollapseStep (top := top) (bot := bot) ⟨u.1, a, b⟩ = ⟨u, a, b⟩ := by
  classical
  have hproj : collapseProj G top bot u.1 = u :=
    (collapseProj_of_notMem G top bot hu_nz).trans (Subtype.ext rfl)
  have hval : (collapseProj G top bot u.1).1 = u.1 := congrArg Subtype.val hproj
  dsimp only [projectCollapseStep]
  rw [dite_eq_left hval]
  cases u with
  | mk s hs =>
    have hproj' : collapseProj G top bot s = ⟨s, hs⟩ := hproj
    have hval' : (collapseProj G top bot s).1 = s := congrArg Subtype.val hproj'
    have hst : ∀ (w : CollapseState G top bot) (hw : w = ⟨s, hs⟩) (hv : w.1 = s),
        (⟨w, Eq.ndrec a hv.symm, Eq.ndrec b hv.symm⟩ : Step (collapseGame G top bot)) =
          ⟨⟨s, hs⟩, a, b⟩ := by
      rintro _ rfl _; rfl
    exact hst _ hproj' hval'

private noncomputable def liftCollapseStrategyMax {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (σ' : StrategyMax (collapseGame G top bot)) : StrategyMax G
  | ⟨zs, s⟩ => by
    classical
    exact if hs : s ∈ zeroValSet G top then PMF.pure (G.actMax_nonempty s).some
    else σ' ⟨zs.map projectCollapseStep, ⟨s, Or.inl hs⟩⟩

private lemma liftCollapseStrategyMax_of_mem {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (σ' : StrategyMax (collapseGame G top bot)) {zs : List (Step G)} {s : S}
    (hs : s ∈ zeroValSet G top) :
    liftCollapseStrategyMax σ' ⟨zs, s⟩ = PMF.pure (G.actMax_nonempty s).some := by
  classical
  dsimp only [liftCollapseStrategyMax]
  exact dite_eq_left hs

private lemma liftCollapseStrategyMax_of_notMem {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (σ' : StrategyMax (collapseGame G top bot)) {zs : List (Step G)} {s : S}
    (hs : s ∉ zeroValSet G top) :
    liftCollapseStrategyMax σ' ⟨zs, s⟩ =
      σ' ⟨zs.map projectCollapseStep, ⟨s, Or.inl hs⟩⟩ := by
  classical
  dsimp only [liftCollapseStrategyMax]
  exact dite_eq_right hs

private def projectCollapseStrategyMax {G : ConcurrentGame.{u, v, w} S} [Countable S] {top bot : S}
    (σ : StrategyMax G) : StrategyMax (collapseGame G top bot) :=
  fun h' ↦ σ (liftCollapseHistory h')

private def projectCollapseStrategyMin {G : ConcurrentGame.{u, v, w} S} [Countable S] {top bot : S}
    (π : StrategyMin G) : StrategyMin (collapseGame G top bot) :=
  fun h' ↦ π (liftCollapseHistory h')

private noncomputable def stayZeroValStrategyMin (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (π' : StrategyMin (collapseGame G top bot)) : StrategyMin G
  | ⟨zs, s⟩ => by
    classical
    exact if hs : s ∈ zeroValSet G top then
      PMF.pure (exists_min_action_stay_zeroValSet G hfinMin htop hs).choose
    else π' ⟨zs.map projectCollapseStep, ⟨s, Or.inl hs⟩⟩

private lemma stayZeroValStrategyMin_of_mem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (π' : StrategyMin (collapseGame G top bot)) {zs : List (Step G)} {s : S}
    (hs : s ∈ zeroValSet G top) :
    stayZeroValStrategyMin G hfinMin htop π' ⟨zs, s⟩ =
      PMF.pure (exists_min_action_stay_zeroValSet G hfinMin htop hs).choose := by
  classical
  dsimp only [stayZeroValStrategyMin]
  exact dite_eq_left hs

private lemma stayZeroValStrategyMin_of_notMem (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (π' : StrategyMin (collapseGame G top bot)) {zs : List (Step G)} {s : S}
    (hs : s ∉ zeroValSet G top) :
    stayZeroValStrategyMin G hfinMin htop π' ⟨zs, s⟩ =
      π' ⟨zs.map projectCollapseStep, ⟨s, Or.inl hs⟩⟩ := by
  classical
  dsimp only [stayZeroValStrategyMin]
  exact dite_eq_right hs

private lemma abs_playProb_le_one' {G : ConcurrentGame.{u, v, w} S} [Countable S]
    (s : S) (σ : StrategyMax G) (π : StrategyMin G) (E : Set (Play G)) :
    |playProb G s σ π E| ≤ 1 := by
  rw [abs_of_nonneg (playProb_nonneg G s σ π E)]; exact playProb_le_one G s σ π E

private lemma playProb_collapseGame_le_lift (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (htop : G.IsSink top) (hbot : G.IsSink bot) (hne : top ≠ bot)
    (σ' : StrategyMax (collapseGame G top bot))
    (π : StrategyMin G) (u : CollapseState G top bot) (n : ℕ) :
    playProb (collapseGame G top bot) u σ' (projectCollapseStrategyMin π)
        (reachWithinTarget (collapseGame G top bot) (collapseTop G htop) n) ≤
      playProb G u.1 (liftCollapseStrategyMax σ') π (reachWithinTarget G top n) := by
  classical
  have hbot' : (collapseGame G top bot).IsSink (collapseBot G top bot) :=
    collapseGame_isSink_bot G hbot hne
  induction n generalizing u σ' π with
  | zero =>
    rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
    by_cases hu : u = collapseTop G htop
    · subst hu; simp [collapseTop]
    · have hu1 : u.1 ≠ top := fun h ↦ hu (Subtype.ext h)
      simp [hu, hu1]
  | succ m ih =>
    by_cases hu : u = collapseTop G htop
    · subst hu
      rw [playProb_reachWithinSet_succ_of_mem (collapseGame G top bot) (Set.mem_singleton _)]
      change 1 ≤ playProb G top (liftCollapseStrategyMax σ') π (reachWithinTarget G top (m + 1))
      rw [playProb_reachWithinSet_succ_of_mem G (Set.mem_singleton _)]
    · by_cases hu_bot : u = collapseBot G top bot
      · subst hu_bot
        rw [playProb_reachWithinSet_eq_zero_of_isSink (collapseGame G top bot) hbot'
          (Set.mem_singleton_iff.not.mpr (collapseTop_ne_collapseBot G htop hne).symm)]
        exact playProb_nonneg _ _ _ _ _
      · have hu_nz : u.1 ∉ zeroValSet G top := u.2.resolve_right fun h2 ↦ hu_bot (Subtype.ext h2)
        have hu_nt : u.1 ≠ top := fun h ↦ hu (Subtype.ext h)
        rw [playProb_reachWithinSet_succ_of_not_mem (collapseGame G top bot)
            (Set.mem_singleton_iff.not.mpr hu),
          playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hu_nt)]
        have hσ_eq : liftCollapseStrategyMax (top := top) (bot := bot) σ' (History.single u.1) =
            σ' (History.single u) := by
          change liftCollapseStrategyMax σ' ⟨[], u.1⟩ = σ' ⟨[], u⟩
          rw [liftCollapseStrategyMax_of_notMem σ' hu_nz]
          rfl
        rw [hσ_eq]
        refine expect_le_of_le (σ' (History.single u)) (C := 1)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one' _ _ _ _)
          (fun _ ↦ abs_expect_le _ fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one' _ _ _ _)
          fun (a : G.ActMax u.1) ↦ expect_le_of_le (π (History.single u.1)) (C := 1)
            (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one' _ _ _ _)
            (fun _ ↦ abs_expect_le _ fun _ ↦ abs_playProb_le_one' _ _ _ _)
            fun (b : G.ActMin u.1) ↦ ?_
        rw [collapseGame_trans, expect_map (G.trans u.1 a b) (collapseProj G top bot) (C := 1)
          fun _ ↦ abs_playProb_le_one' _ _ _ _]
        refine expect_le_of_le (G.trans u.1 a b) (C := 1)
          (fun _ ↦ abs_playProb_le_one' _ _ _ _) (fun _ ↦ abs_playProb_le_one' _ _ _ _) fun s₁ ↦ ?_
        by_cases hs₁ : s₁ ∈ zeroValSet G top
        · rw [collapseProj_of_mem G top bot hs₁,
            playProb_reachWithinSet_eq_zero_of_isSink (collapseGame G top bot) hbot'
              (Set.mem_singleton_iff.not.mpr (collapseTop_ne_collapseBot G htop hne).symm)]
          exact playProb_nonneg _ _ _ _ _
        · rw [collapseProj_of_notMem G top bot hs₁]
          have hshift_σ : shiftMax (liftCollapseStrategyMax (top := top) (bot := bot) σ')
              ⟨u.1, a, b⟩ = liftCollapseStrategyMax (shiftMax σ' ⟨u, a, b⟩) := by
            funext ⟨zs, s⟩
            by_cases hs : s ∈ zeroValSet G top
            · change liftCollapseStrategyMax σ' ⟨⟨u.1, a, b⟩ :: zs, s⟩ =
                liftCollapseStrategyMax (shiftMax σ' ⟨u, a, b⟩) ⟨zs, s⟩
              rw [liftCollapseStrategyMax_of_mem σ' hs,
                liftCollapseStrategyMax_of_mem (shiftMax σ' ⟨u, a, b⟩) hs]
            · change liftCollapseStrategyMax σ' ⟨⟨u.1, a, b⟩ :: zs, s⟩ =
                liftCollapseStrategyMax (shiftMax σ' ⟨u, a, b⟩) ⟨zs, s⟩
              rw [liftCollapseStrategyMax_of_notMem σ' hs,
                liftCollapseStrategyMax_of_notMem (shiftMax σ' ⟨u, a, b⟩) hs,
                List.map_cons, projectCollapseStep_eq u hu_nz a b]
              rfl
          rw [hshift_σ]
          exact ih (shiftMax σ' ⟨u, a, b⟩) (shiftMin π ⟨u.1, a, b⟩) ⟨s₁, Or.inl hs₁⟩

private lemma playProb_stayZeroVal_eq_zero (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (π' : StrategyMin (collapseGame G top bot)) (σ : StrategyMax G)
    {s : S} (hs : s ∈ zeroValSet G top) (n : ℕ) :
    playProb G s σ (stayZeroValStrategyMin G hfinMin htop π') (reachWithinTarget G top n) = 0 := by
  classical
  induction n generalizing s σ π' with
  | zero =>
    rw [playProb_reachWithinSet_zero, ite_eq_right]; rintro rfl; exact top_notMem_zeroValSet G s hs
  | succ m ih =>
    have hne_top : s ≠ top := by rintro rfl; exact top_notMem_zeroValSet G s hs
    rw [playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hne_top)]
    set b₀ := (exists_min_action_stay_zeroValSet G hfinMin htop hs).choose
    have hπ_eq : stayZeroValStrategyMin G hfinMin htop π' (History.single s) = PMF.pure b₀ :=
      stayZeroValStrategyMin_of_mem G hfinMin htop π' hs
    have h_a : ∀ a : G.ActMax s,
        expect (stayZeroValStrategyMin G hfinMin htop π' (History.single s))
          (fun b : G.ActMin s ↦ expect (G.trans s a b) fun s₁ ↦
            playProb G s₁ (shiftMax σ ⟨s, a, b⟩)
              (shiftMin (stayZeroValStrategyMin G hfinMin htop π') ⟨s, a, b⟩)
              (reachWithinTarget G top m)) = 0 := by
      intro (a : G.ActMax s)
      let f_a : G.ActMin s → ℝ := fun b ↦ expect (G.trans s a b) fun s₁ ↦
        playProb G s₁ (shiftMax σ ⟨s, a, b⟩)
          (shiftMin (stayZeroValStrategyMin G hfinMin htop π') ⟨s, a, b⟩)
          (reachWithinTarget G top m)
      have hstep1 :
          expect (stayZeroValStrategyMin G hfinMin htop π' (History.single s)) f_a =
            f_a b₀ :=
        (congrArg (fun μ : PMF (G.ActMin s) ↦ expect μ f_a) hπ_eq).trans (expect_pure b₀ f_a)
      refine hstep1.trans ?_
      dsimp only [f_a]
      have hstay := (exists_min_action_stay_zeroValSet G hfinMin htop hs).choose_spec a
      let π_shift : StrategyMin (collapseGame G top bot) :=
        fun h' ↦ π' ⟨projectCollapseStep ⟨s, a, b₀⟩ :: h'.prefixSteps, h'.lastState⟩
      have hshift_π : shiftMin (stayZeroValStrategyMin G hfinMin htop π') ⟨s, a, b₀⟩ =
          stayZeroValStrategyMin G hfinMin htop π_shift := by
        funext ⟨zs, t⟩
        by_cases ht : t ∈ zeroValSet G top
        · change stayZeroValStrategyMin G hfinMin htop π' ⟨⟨s, a, b₀⟩ :: zs, t⟩ =
            stayZeroValStrategyMin G hfinMin htop π_shift ⟨zs, t⟩
          rw [stayZeroValStrategyMin_of_mem G hfinMin htop π' ht,
            stayZeroValStrategyMin_of_mem G hfinMin htop π_shift ht]
        · change stayZeroValStrategyMin G hfinMin htop π' ⟨⟨s, a, b₀⟩ :: zs, t⟩ =
            stayZeroValStrategyMin G hfinMin htop π_shift ⟨zs, t⟩
          rw [stayZeroValStrategyMin_of_notMem G hfinMin htop π' ht,
            stayZeroValStrategyMin_of_notMem G hfinMin htop π_shift ht, List.map_cons]
      rw [hshift_π]
      let g_a : S → ℝ := fun s₁ ↦
        playProb G s₁ (shiftMax σ ⟨s, a, b₀⟩)
          (stayZeroValStrategyMin G hfinMin htop π_shift) (reachWithinTarget G top m)
      change expect (G.trans s a b₀) g_a = 0
      refine (tsum_congr fun s₁ ↦ ?_).trans (expect_const (G.trans s a b₀) 0)
      dsimp only [g_a]
      by_cases hp : (G.trans s a b₀ s₁).toReal = 0
      · simp [hp]
      · rw [ih π_shift (shiftMax σ ⟨s, a, b₀⟩) (hstay s₁ hp), mul_zero]
    let h_outer : G.ActMax s → ℝ := fun a ↦
      expect (stayZeroValStrategyMin G hfinMin htop π' (History.single s))
        (fun b : G.ActMin s ↦ expect (G.trans s a b) fun s₁ ↦
          playProb G s₁ (shiftMax σ ⟨s, a, b⟩)
            (shiftMin (stayZeroValStrategyMin G hfinMin htop π') ⟨s, a, b⟩)
            (reachWithinTarget G top m))
    change expect (σ (History.single s)) h_outer = 0
    refine (tsum_congr fun (a : G.ActMax s) ↦ ?_).trans (expect_const (σ (History.single s)) 0)
    dsimp only [h_outer]; exact congrArg _ (h_a a)

private lemma projectCollapseStrategyMax_shiftMax {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (σ : StrategyMax G) (u : CollapseState G top bot)
    (a : G.ActMax u.1) (b : G.ActMin u.1) :
    shiftMax (projectCollapseStrategyMax (top := top) (bot := bot) σ) ⟨u, a, b⟩ =
      projectCollapseStrategyMax (top := top) (bot := bot) (shiftMax σ ⟨u.1, a, b⟩) := by
  funext ⟨zs, s⟩; rfl

private lemma shiftMin_stayZeroValStrategyMin (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (π' : StrategyMin (collapseGame G top bot)) (z : Step G) :
    shiftMin (stayZeroValStrategyMin G hfinMin htop π') z =
      stayZeroValStrategyMin G hfinMin htop
        (fun h' ↦ π' ⟨projectCollapseStep z :: h'.prefixSteps, h'.lastState⟩) := by
  let π₁ : StrategyMin (collapseGame G top bot) :=
    fun h' ↦ π' ⟨projectCollapseStep z :: h'.prefixSteps, h'.lastState⟩
  funext ⟨zs, t⟩
  by_cases ht : t ∈ zeroValSet G top
  · change stayZeroValStrategyMin G hfinMin htop π' ⟨z :: zs, t⟩ =
      stayZeroValStrategyMin G hfinMin htop π₁ ⟨zs, t⟩
    rw [stayZeroValStrategyMin_of_mem G hfinMin htop π' ht,
      stayZeroValStrategyMin_of_mem G hfinMin htop π₁ ht]
  · change stayZeroValStrategyMin G hfinMin htop π' ⟨z :: zs, t⟩ =
      stayZeroValStrategyMin G hfinMin htop π₁ ⟨zs, t⟩
    rw [stayZeroValStrategyMin_of_notMem G hfinMin htop π' ht,
      stayZeroValStrategyMin_of_notMem G hfinMin htop π₁ ht, List.map_cons]

private lemma playProb_collapseGame_eq_stayZeroVal (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot)
    (σ : StrategyMax G) (π' : StrategyMin (collapseGame G top bot))
    (u : CollapseState G top bot) (n : ℕ) :
    playProb (collapseGame G top bot) u (projectCollapseStrategyMax σ) π'
        (reachWithinTarget (collapseGame G top bot) (collapseTop G htop) n) =
      playProb G u.1 σ (stayZeroValStrategyMin G hfinMin htop π') (reachWithinTarget G top n) := by
  classical
  have hbot' : (collapseGame G top bot).IsSink (collapseBot G top bot) :=
    collapseGame_isSink_bot G hbot hne
  induction n generalizing u σ π' with
  | zero =>
    rw [playProb_reachWithinSet_zero, playProb_reachWithinSet_zero]
    by_cases hu : u = collapseTop G htop
    · subst hu; simp [collapseTop]
    · have hu1 : u.1 ≠ top := fun h ↦ hu (Subtype.ext h)
      simp [hu, hu1]
  | succ m ih =>
    by_cases hu : u = collapseTop G htop
    · subst hu
      rw [playProb_reachWithinSet_succ_of_mem (collapseGame G top bot) (Set.mem_singleton _)]
      change 1 = playProb G top σ (stayZeroValStrategyMin G hfinMin htop π')
        (reachWithinTarget G top (m + 1))
      rw [playProb_reachWithinSet_succ_of_mem G (Set.mem_singleton _)]
    · by_cases hu_bot : u = collapseBot G top bot
      · subst hu_bot
        rw [playProb_reachWithinSet_eq_zero_of_isSink (collapseGame G top bot) hbot'
          (Set.mem_singleton_iff.not.mpr (collapseTop_ne_collapseBot G htop hne).symm)]
        change 0 = playProb G bot σ (stayZeroValStrategyMin G hfinMin htop π')
          (reachWithinTarget G top (m + 1))
        rw [playProb_stayZeroVal_eq_zero G hfinMin htop π' σ
          (bot_mem_zeroValSet G hbot hne) (m + 1)]
      · have hu_nz : u.1 ∉ zeroValSet G top := u.2.resolve_right fun h2 ↦ hu_bot (Subtype.ext h2)
        have hu_nt : u.1 ≠ top := fun h ↦ hu (Subtype.ext h)
        rw [playProb_reachWithinSet_succ_of_not_mem (collapseGame G top bot)
            (Set.mem_singleton_iff.not.mpr hu),
          playProb_reachWithinSet_succ_of_not_mem G (Set.mem_singleton_iff.not.mpr hu_nt)]
        have hπ_eq : stayZeroValStrategyMin G hfinMin htop π' (History.single u.1) =
            π' (History.single u) := by
          change stayZeroValStrategyMin G hfinMin htop π' ⟨[], u.1⟩ = π' ⟨[], u⟩
          rw [stayZeroValStrategyMin_of_notMem G hfinMin htop π' hu_nz]
          rfl
        rw [hπ_eq]
        refine tsum_congr fun (a : G.ActMax u.1) ↦ congrArg _
          (tsum_congr fun (b : G.ActMin u.1) ↦ congrArg _ ?_)
        dsimp only
        rw [collapseGame_trans, expect_map (G.trans u.1 a b) (collapseProj G top bot) (C := 1)
          fun _ ↦ abs_playProb_le_one' _ _ _ _]
        refine tsum_congr fun s₁ ↦ congrArg _ ?_
        dsimp only
        by_cases hs₁ : s₁ ∈ zeroValSet G top
        · rw [collapseProj_of_mem G top bot hs₁,
            playProb_reachWithinSet_eq_zero_of_isSink (collapseGame G top bot) hbot'
              (Set.mem_singleton_iff.not.mpr (collapseTop_ne_collapseBot G htop hne).symm),
            shiftMin_stayZeroValStrategyMin]
          exact
            (playProb_stayZeroVal_eq_zero G hfinMin htop _ (shiftMax σ ⟨u.1, a, b⟩) hs₁ m).symm
        · rw [collapseProj_of_notMem G top bot hs₁]
          have hshift_π : shiftMin (stayZeroValStrategyMin G hfinMin htop π') ⟨u.1, a, b⟩ =
              stayZeroValStrategyMin G hfinMin htop (shiftMin π' ⟨u, a, b⟩) := by
            funext ⟨zs, s⟩
            by_cases hs : s ∈ zeroValSet G top
            · change stayZeroValStrategyMin G hfinMin htop π' ⟨⟨u.1, a, b⟩ :: zs, s⟩ =
                stayZeroValStrategyMin G hfinMin htop (shiftMin π' ⟨u, a, b⟩) ⟨zs, s⟩
              rw [stayZeroValStrategyMin_of_mem G hfinMin htop π' hs,
                stayZeroValStrategyMin_of_mem G hfinMin htop (shiftMin π' ⟨u, a, b⟩) hs]
            · change stayZeroValStrategyMin G hfinMin htop π' ⟨⟨u.1, a, b⟩ :: zs, s⟩ =
                stayZeroValStrategyMin G hfinMin htop (shiftMin π' ⟨u, a, b⟩) ⟨zs, s⟩
              rw [stayZeroValStrategyMin_of_notMem G hfinMin htop π' hs,
                stayZeroValStrategyMin_of_notMem G hfinMin htop (shiftMin π' ⟨u, a, b⟩) hs,
                List.map_cons, projectCollapseStep_eq u hu_nz a b]
              rfl
          rw [projectCollapseStrategyMax_shiftMax σ u a b, hshift_π]
          change playProb (collapseGame G top bot) ⟨s₁, Or.inl hs₁⟩
              (projectCollapseStrategyMax (shiftMax σ ⟨u.1, a, b⟩)) (shiftMin π' ⟨u, a, b⟩)
              (reachWithinTarget (collapseGame G top bot) (collapseTop G htop) m) =
            playProb G s₁ (shiftMax σ ⟨u.1, a, b⟩)
              (stayZeroValStrategyMin G hfinMin htop (shiftMin π' ⟨u, a, b⟩))
              (reachWithinTarget G top m)
          exact ih (shiftMax σ ⟨u.1, a, b⟩) (shiftMin π' ⟨u, a, b⟩) ⟨s₁, Or.inl hs₁⟩

/-- **Value invariance under value-$0$ state collapse (`esparza.tex:866-869`)**: merging
`zeroValSet G top` into `bot` preserves the reachability value of every state. -/
theorem gameVal_collapseGame (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) (u : CollapseState G top bot) :
    gameVal (collapseGame G top bot)
        (reachTarget (collapseGame G top bot) (collapseTop G htop)) u =
      gameVal G (reachTarget G top) u.1 := by
  let G' := collapseGame G top bot
  let top' : CollapseState G top bot := collapseTop G htop
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  let σ₀' : StrategyMax G' := fun h ↦ PMF.pure (G'.actMax_nonempty h.lastState).some
  let π₀ : StrategyMin G := fun h ↦ PMF.pure (G.actMin_nonempty h.lastState).some
  let π₀' : StrategyMin G' := fun h ↦ PMF.pure (G'.actMin_nonempty h.lastState).some
  let _ : Nonempty (StrategyMax G) := ⟨σ₀⟩
  let _ : Nonempty (StrategyMax G') := ⟨σ₀'⟩
  let _ : Nonempty (StrategyMin G) := ⟨π₀⟩
  let _ : Nonempty (StrategyMin G') := ⟨π₀'⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ' ↦ ?_)
    refine (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π ↦ ?_)).trans
      (le_csSup ⟨1, Set.forall_mem_range.mpr fun σ ↦
        (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦ playProb_nonneg _ _ _ _ _⟩
          ⟨π₀, rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩
        ⟨liftCollapseStrategyMax σ', rfl⟩)
    have hlim := le_of_tendsto_of_tendsto'
      (tendsto_playProb_reachWithinSet G' u σ' (projectCollapseStrategyMin π) {top'})
      (tendsto_playProb_reachWithinSet G u.1 (liftCollapseStrategyMax σ') π {top})
      (playProb_collapseGame_le_lift G htop hbot hne σ' π u)
    exact (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ' ↦ playProb_nonneg _ _ _ _ _⟩
      ⟨projectCollapseStrategyMin π, rfl⟩).trans hlim
  · refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun σ ↦ ?_)
    refine (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun π' ↦ ?_)).trans
      (le_csSup ⟨1, Set.forall_mem_range.mpr fun σ' ↦
        (csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ' ↦ playProb_nonneg _ _ _ _ _⟩
          ⟨π₀', rfl⟩).trans (playProb_le_one _ _ _ _ _)⟩
        ⟨projectCollapseStrategyMax σ, rfl⟩)
    have ht1 := tendsto_playProb_reachWithinSet G' u (projectCollapseStrategyMax σ) π' {top'}
    have ht2 := tendsto_playProb_reachWithinSet G u.1 σ
      (stayZeroValStrategyMin G hfinMin htop π') {top}
    have ht1' : Filter.Tendsto
        (fun n ↦ playProb G u.1 σ (stayZeroValStrategyMin G hfinMin htop π')
          (reachWithinTarget G top n))
        Filter.atTop
        (nhds (playProb G' u (projectCollapseStrategyMax σ) π' (reachTarget G' top'))) := by
      have heq_fn :
          (fun n ↦ playProb G' u (projectCollapseStrategyMax σ) π' (reachWithinSet G' {top'} n)) =
          (fun n ↦ playProb G u.1 σ (stayZeroValStrategyMin G hfinMin htop π')
            (reachWithinTarget G top n)) :=
        funext fun n ↦ playProb_collapseGame_eq_stayZeroVal G hfinMin htop hbot hne σ π' u n
      rwa [← heq_fn]
    rw [tendsto_nhds_unique ht1' ht2]
    exact csInf_le ⟨0, Set.forall_mem_range.mpr fun ρ ↦ playProb_nonneg _ _ _ _ _⟩
      ⟨stayZeroValStrategyMin G hfinMin htop π', rfl⟩

/-- After collapsing `zeroValSet G top` into `bot`, `collapseBot` is the unique value-$0$ state
(`esparza.tex:866`). -/
theorem zeroValSet_collapseGame (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) :
    zeroValSet (collapseGame G top bot) (collapseTop G htop) = {collapseBot G top bot} := by
  ext u
  rw [mem_zeroValSet_iff, gameVal_collapseGame G hfinMin htop hbot hne u, Set.mem_singleton_iff]
  refine ⟨fun hu0 ↦ u.2.elim (fun hnot ↦ (hnot hu0).elim) (fun heq ↦ Subtype.ext heq), ?_⟩
  rintro rfl; exact bot_mem_zeroValSet G hbot hne

/-- Lift a memoryless Max action family on `CollapseState G top bot` back to `S`. -/
noncomputable def liftCollapseActionMax {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (α' : (u : CollapseState G top bot) → PMF ((collapseGame G top bot).ActMax u))
    (s : S) : PMF (G.ActMax s) := by
  classical
  exact if hs : s ∈ zeroValSet G top then PMF.pure (G.actMax_nonempty s).some else α' ⟨s, Or.inl hs⟩

private lemma liftCollapseActionMax_of_mem {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (α' : (u : CollapseState G top bot) → PMF ((collapseGame G top bot).ActMax u))
    {s : S} (hs : s ∈ zeroValSet G top) :
    liftCollapseActionMax α' s = PMF.pure (G.actMax_nonempty s).some := by
  classical
  dsimp only [liftCollapseActionMax]
  exact dite_eq_left hs

private lemma liftCollapseActionMax_of_notMem {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (α' : (u : CollapseState G top bot) → PMF ((collapseGame G top bot).ActMax u))
    {s : S} (hs : s ∉ zeroValSet G top) :
    liftCollapseActionMax α' s = α' ⟨s, Or.inl hs⟩ := by
  classical
  dsimp only [liftCollapseActionMax]
  exact dite_eq_right hs

private lemma liftCollapseStrategyMax_memorylessMax {G : ConcurrentGame.{u, v, w} S} [Countable S]
    {top bot : S} (α' : (u : CollapseState G top bot) → PMF ((collapseGame G top bot).ActMax u)) :
    liftCollapseStrategyMax (memorylessMax α') = memorylessMax (liftCollapseActionMax α') := by
  funext ⟨zs, s⟩
  by_cases hs : s ∈ zeroValSet G top
  · rw [liftCollapseStrategyMax_of_mem _ hs, memorylessMax_apply]
    exact (liftCollapseActionMax_of_mem α' hs).symm
  · rw [liftCollapseStrategyMax_of_notMem _ hs, memorylessMax_apply]
    exact (liftCollapseActionMax_of_notMem α' hs).symm

/-- Transfer of memoryless $\varepsilon$-optimality from `collapseGame G top bot` back to `G`. -/
theorem isEpsOptimalMax_liftCollapseActionMax (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot) {ε : ℝ} (hε : 0 ≤ ε)
    (α' : (u : CollapseState G top bot) → PMF ((collapseGame G top bot).ActMax u))
    (hopt : ∀ u : CollapseState G top bot,
      IsEpsOptimalMax (collapseGame G top bot)
        (reachTarget (collapseGame G top bot) (collapseTop G htop)) u ε (memorylessMax α'))
    (s : S) :
    IsEpsOptimalMax G (reachTarget G top) s ε (memorylessMax (liftCollapseActionMax α')) := by
  intro π
  by_cases hs : s ∈ zeroValSet G top
  · rw [(mem_zeroValSet_iff G top s).mp hs]
    linarith [playProb_nonneg G s (memorylessMax (liftCollapseActionMax α')) π (reachTarget G top)]
  · let u : CollapseState G top bot := ⟨s, Or.inl hs⟩
    have h1 := hopt u (projectCollapseStrategyMin π)
    rw [gameVal_collapseGame G hfinMin htop hbot hne u] at h1
    have hlim := le_of_tendsto_of_tendsto'
      (tendsto_playProb_reachWithinSet (collapseGame G top bot) u (memorylessMax α')
        (projectCollapseStrategyMin π) {collapseTop G htop})
      (tendsto_playProb_reachWithinSet G s (liftCollapseStrategyMax (memorylessMax α')) π {top})
      (playProb_collapseGame_le_lift G htop hbot hne (memorylessMax α') π u)
    rw [liftCollapseStrategyMax_memorylessMax] at hlim
    exact h1.trans hlim

/-- The set $S_0$ of states from which Max has an optimal strategy for $\mathrm{Reach}(\top)$
(`esparza.tex:861`). -/
def optSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top : S) : Set S :=
  {s : S | ∃ σ : StrategyMax G, IsOptimalMax G (reachTarget G top) s σ}

/-- The set $S_1 = S \setminus S_0$ of states from which Max has no optimal strategy for
$\mathrm{Reach}(\top)$ (`esparza.tex:861`). -/
def nonOptSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top : S) : Set S := (optSet G top)ᶜ

/-- The set $S_0^+ = S_0 \setminus \{\bot\}$ (`esparza.tex:869`). -/
def optPosSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top bot : S) : Set S :=
  optSet G top \ {bot}

lemma top_mem_optSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top : S) :
    top ∈ optSet G top := by
  classical
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  refine ⟨σ₀, ?_⟩
  rw [isOptimalMax_iff]; intro π
  have h0 : playProb G top σ₀ π (reachWithinTarget G top 0) = 1 := by
    rw [playProb_reachWithinSet_zero, ite_eq_left (Set.mem_singleton top)]
  exact (gameVal_le_one G (reachTarget G top) top).trans
    (h0.symm.trans_le (playProb_mono G top σ₀ π (reachWithinSet_subset_reachSet G {top} 0)))

lemma zeroValSet_subset_optSet (G : ConcurrentGame.{u, v, w} S) [Countable S] (top : S) :
    zeroValSet G top ⊆ optSet G top := by
  intro s hs
  let σ₀ : StrategyMax G := fun h ↦ PMF.pure (G.actMax_nonempty h.lastState).some
  refine ⟨σ₀, ?_⟩
  rw [isOptimalMax_iff]; intro π
  rw [(mem_zeroValSet_iff G top s).mp hs]
  exact playProb_nonneg G s σ₀ π (reachTarget G top)

lemma bot_mem_optSet (G : ConcurrentGame.{u, v, w} S) [Countable S]
    {top bot : S} (hbot : G.IsSink bot) (hne : top ≠ bot) :
    bot ∈ optSet G top := zeroValSet_subset_optSet G top (bot_mem_zeroValSet G hbot hne)

/-- Transfer of memoryless optimality on `optSet` from `collapseGame G top bot` back to `G`. -/
theorem isOptimalMax_liftCollapseActionMax (G : ConcurrentGame.{u, v, w} S) [Countable S]
    (hfinMin : ∀ s : S, Finite (G.ActMin s)) {top bot : S} (htop : G.IsSink top)
    (hbot : G.IsSink bot) (hne : top ≠ bot)
    (α' : (u : CollapseState G top bot) → PMF ((collapseGame G top bot).ActMax u))
    (hopt : ∀ u ∈ optSet (collapseGame G top bot) (collapseTop G htop),
      IsOptimalMax (collapseGame G top bot)
        (reachTarget (collapseGame G top bot) (collapseTop G htop)) u (memorylessMax α'))
    {s : S} (hs : s ∈ optSet G top) :
    IsOptimalMax G (reachTarget G top) s (memorylessMax (liftCollapseActionMax α')) := by
  rw [isOptimalMax_iff]; intro π
  by_cases hz : s ∈ zeroValSet G top
  · rw [(mem_zeroValSet_iff G top s).mp hz]
    exact playProb_nonneg G s (memorylessMax (liftCollapseActionMax α')) π (reachTarget G top)
  · rcases hs with ⟨σ, hσ⟩
    let u : CollapseState G top bot := ⟨s, Or.inl hz⟩
    have hu_opt : u ∈ optSet (collapseGame G top bot) (collapseTop G htop) := by
      refine ⟨projectCollapseStrategyMax σ, ?_⟩
      rw [isOptimalMax_iff]; intro π'
      rw [gameVal_collapseGame G hfinMin htop hbot hne u]
      have ht1 := tendsto_playProb_reachWithinSet (collapseGame G top bot) u
        (projectCollapseStrategyMax σ) π' {collapseTop G htop}
      have ht2 := tendsto_playProb_reachWithinSet G s σ
        (stayZeroValStrategyMin G hfinMin htop π') {top}
      have ht1' : Filter.Tendsto
          (fun n ↦ playProb G u.1 σ (stayZeroValStrategyMin G hfinMin htop π')
            (reachWithinTarget G top n))
          Filter.atTop
          (nhds (playProb (collapseGame G top bot) u (projectCollapseStrategyMax σ) π'
            (reachTarget (collapseGame G top bot) (collapseTop G htop)))) := by
        simpa only [playProb_collapseGame_eq_stayZeroVal G hfinMin htop hbot hne σ π' u] using ht1
      rw [tendsto_nhds_unique ht1' ht2]
      exact (isOptimalMax_iff _ _ _ _).mp hσ _
    have h1 := (isOptimalMax_iff _ _ _ _).mp (hopt u hu_opt) (projectCollapseStrategyMin π)
    rw [gameVal_collapseGame G hfinMin htop hbot hne u] at h1
    have hlim := le_of_tendsto_of_tendsto'
      (tendsto_playProb_reachWithinSet (collapseGame G top bot) u (memorylessMax α')
        (projectCollapseStrategyMin π) {collapseTop G htop})
      (tendsto_playProb_reachWithinSet G s (liftCollapseStrategyMax (memorylessMax α')) π {top})
      (playProb_collapseGame_le_lift G htop hbot hne (memorylessMax α') π u)
    rw [liftCollapseStrategyMax_memorylessMax] at hlim
    exact h1.trans hlim

end ZeroValueCollapse

end Papers.arxiv_2401_13390
