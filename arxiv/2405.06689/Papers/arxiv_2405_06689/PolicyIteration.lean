module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoto Kudo, Youhei Akimoto, "Policy
   Iteration for Two-Player General-Sum Stochastic Stackelberg Games", arXiv:2405.06689 (v2),
   https://arxiv.org/abs/2405.06689v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06689.PolicyImprovement

import Mathlib.Tactic.Linarith

/-!
# Pareto-Optimal Policy Iteration Algorithm and Convergence Analysis

Formalization of Section 6.3, Algorithm 1,
and Appendix F of Kudo and Akimoto,
*Policy Iteration for Two-Player General-Sum Stochastic Stackelberg Games* (`arXiv:2405.06689v2`):

- **Pareto-compliant scalarizations (`ParetoScalarization`, `weightedSumScalarization`)**:
  continuous scalarizations $\mathcal{L} : \mathcal{F}_{\mathcal{S}} \to \mathbb{R}$ strictly
  monotone with respect to strict Pareto dominance $u \succ v$, attaining their global maxima on
  $\mathrm{cl}\,\mathcal{V}$ within the Pareto front $\mathcal{PV}$, together with positive
  weighted-sum scalarizations $\mathcal{L}[v] = \sum_{s \in \mathcal{S}} \alpha_s v(s)$.
- **Improving and $\epsilon$-optimal update sets (`improvingSet`, `epsOptimalSet`,
  `exactOptimalSet`)**:
  - $\mathcal{W}_\succcurlyeq(f_t) = \{f \in \mathcal{W}_A \mid Q_A^{f_t\dag}(\cdot, f)
    \succcurlyeq V_A^{f_t\dag}\}$, always nonempty (`f_t` itself).
  - $\mathcal{W}_{1-\epsilon}(f_t)$ and exact maximizers $\mathcal{W}(f_t) =
    \mathcal{W}_{1-0}(f_t)$ (`\label{eq:update}`, `exactOptimalSet_eq_epsOptimalSet_zero`), with
    guaranteed nonemptiness of $\mathcal{W}_{1-\epsilon}(f_t)$ for every $\epsilon \in (0, 1)$.
- **Convergence Theorem**:
  - (a) `algo_monotone_and_converges`: $v_{t+1} \succcurlyeq v_t$ for all $t \in \mathbb{N}$ and
    $\lim_{t \to \infty} v_t = v_\infty \in \mathrm{cl}\,\mathcal{V}$.
  - (b) `algo_stabilization_iff`: $v_{t+1} \eqs v_t \iff v_t \eqs v_\infty$ (and equivalent to
    $\forall f \in \mathcal{W}_\succcurlyeq(f_t),\; Q_A^{f_t\dag}(\cdot, f) \eqs V_A^{f_t\dag}$,
    `algo_stabilization_iff_stationary`).
  - (c) `algo_limit_cone_and_frontier`: $v_\infty \in \partial\mathcal{V}$ and $\min_{s \in
    \mathcal{S}} (v(s) - v_\infty(s)) \le \gamma_A \max_{s \in \mathcal{S}} (v(s) - v_\infty(s))$
    for all $v \in \mathcal{V}$.
  - (d) `algo_myopic_reachable` and `algo_myopic_of_isClosed` (sharp repaired forms, proved via
    Appendix F's direct scalarization argument): when $\gamma_A = 0$, $v_\infty$ is
    unconditionally undominated in $\mathcal{V}$, and when $\mathcal{V}$ is closed,
    $v_\infty \in \mathcal{PV}$.
  - `policyIteration_convergence`: unified statement bundling (a)–(d).
- **Algorithm 1 (`runAlgo1`)**: finite-horizon policy iteration with
  line-`\label{algo:proposed:1_l6}` stabilization early exit and monotonic improvement.

## Main declarations

- `Papers.arxiv_2405_06689.ParetoScalarization`,
  `Papers.arxiv_2405_06689.weightedSumScalarization`,
  `Papers.arxiv_2405_06689.exists_isMaxOn_paretoFront`.
- `Papers.arxiv_2405_06689.improvingSet`, `Papers.arxiv_2405_06689.supImprovingGain`,
  `Papers.arxiv_2405_06689.epsOptimalSet`, `Papers.arxiv_2405_06689.epsOptimalSet_nonempty`,
  `Papers.arxiv_2405_06689.exactOptimalSet`,
  `Papers.arxiv_2405_06689.exactOptimalSet_eq_epsOptimalSet_zero`,
  `Papers.arxiv_2405_06689.policyIterationStep`,
  `Papers.arxiv_2405_06689.policyIterationSeq`.
- `Papers.arxiv_2405_06689.algo_monotone_and_converges`,
  `Papers.arxiv_2405_06689.algo_stabilization_iff`,
  `Papers.arxiv_2405_06689.algo_limit_cone_and_frontier`,
  `Papers.arxiv_2405_06689.algo_myopic_reachable`,
  `Papers.arxiv_2405_06689.algo_myopic_of_isClosed`,
  `Papers.arxiv_2405_06689.policyIteration_convergence`.
- `Papers.arxiv_2405_06689.runAlgo1`, `Papers.arxiv_2405_06689.runAlgo1_spec`.

## Source correspondence

- `arvix_submission.tex`, Section 6.3,
  Algorithm 1, and Appendix F.

## Formalization Notes

In `arXiv:2405.06689v2`, `\label{thrm:thrm_algo}` (d) (line 867) asserts $v_\infty \in
\mathcal{PV}$ whenever $\gamma_A = 0$ without assuming closedness of $\mathcal{V}$; in Appendix F
(lines 1530–1536), the supremum over $\mathcal{V}_\succcurlyeq(v_t) = \{v \in \mathcal{V} \mid
v \succcurlyeq v_t\}$ is equated with the maximum over $\{v \in \mathrm{cl}\,\mathcal{V} \mid
v \succcurlyeq v_t\}$, which fails when $\mathcal{V}$ is not closed (disproved in
`Papers.arxiv_2405_06689.Errata`). `algo_myopic_reachable` proves unconditional reachable-front
optimality at $\gamma_A = 0$, and `algo_myopic_of_isClosed` proves $v_\infty \in \mathcal{PV}$
under `IsClosed (reachableValues G)`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_06689

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter Metric ProbabilityTheory Set

/-! ### Pareto-Compliant Scalarizations (Section 6.3) -/

section Scalarizations

/-- A continuous Pareto-compliant scalarization $\mathcal{L} : \mathcal{F}_{\mathcal{S}} \to
\mathbb{R}$ satisfying $u \succ v \implies \mathcal{L}[u] > \mathcal{L}[v]$ (Section 6.3). -/
@[ext]
structure ParetoScalarization (S : Type*) where
  /-- Scalarization functional on state value vectors. -/
  toFun : ValueFn S → ℝ
  /-- Continuity of the scalarization functional. -/
  continuous_toFun : Continuous toFun
  /-- Strict monotonicity with respect to strict Pareto dominance $u \succ v$. -/
  strictMono_strictDom : ∀ ⦃u v : ValueFn S⦄, strictDom u v → toFun v < toFun u

/-- Monotonicity of a `ParetoScalarization` under weak Pareto dominance $u \succcurlyeq v$. -/
lemma ParetoScalarization.mono_weakDom {S : Type*} (L : ParetoScalarization S)
    {u v : ValueFn S} (huv : weakDom u v) :
    L.toFun v ≤ L.toFun u := by
  by_cases heq : valEq u v
  · rw [valEq_iff_eq.mp heq]
  · exact (L.strictMono_strictDom (strictDom_iff_weakDom_and_not_valEq.mpr ⟨huv, heq⟩)).le

/-- Weighted-sum scalarization $\mathcal{L}[v] = \sum_{s \in \mathcal{S}} \alpha_s v(s)$ for
strictly positive state weights $\alpha_s > 0$ (Section 6.3, Footnote 5). -/
def weightedSumScalarization {S : Type*} [Fintype S]
    (α : S → ℝ) (hα : ∀ s : S, 0 < α s) : ParetoScalarization S where
  toFun := fun v ↦ ∑ s : S, α s * v s
  continuous_toFun :=
    continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul (continuous_apply s)
  strictMono_strictDom := by
    intro u v hdom
    obtain ⟨hweak, s₀, hs₀⟩ := strictDom_iff.mp hdom
    refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (weakDom_iff.mp hweak s) (hα s).le
    · exact mul_lt_mul_of_pos_left hs₀ (hα s₀)

@[simp]
lemma weightedSumScalarization_apply {S : Type*} [Fintype S]
    (α : S → ℝ) (hα : ∀ s : S, 0 < α s) (v : ValueFn S) :
    (weightedSumScalarization α hα).toFun v = ∑ s : S, α s * v s := (rfl)

/-- Any maximizer of a continuous Pareto-compliant scalarization on $\mathrm{cl}\,\mathcal{V}$
belongs to the Pareto front $\mathcal{PV}$ (Section 6.3). -/
theorem ParetoScalarization.isMaxOn_mem_paretoFront {S A B : Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
    (G : StochasticStackelbergGame S A B) (L : ParetoScalarization S)
    {vStar : ValueFn S} (hmax : IsMaxOn L.toFun (closureReachableValues G) vStar)
    (hvStar : vStar ∈ closureReachableValues G) :
    vStar ∈ paretoFront G := by
  rw [mem_paretoFront]
  refine ⟨hvStar, ?_⟩
  rintro ⟨v, hv_cl, hlt⟩
  have hle : L.toFun v ≤ L.toFun vStar := hmax hv_cl
  exact not_lt_of_ge hle (L.strictMono_strictDom hlt)

/-- Existence of a global maximizer of a continuous Pareto-compliant scalarization on
$\mathrm{cl}\,\mathcal{V}$, lying in $\mathcal{PV}$ (Section 6.3). -/
theorem exists_isMaxOn_paretoFront {S A B : Type*}
    [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : StochasticStackelbergGame S A B) (L : ParetoScalarization S) :
    ∃ vStar : ValueFn S,
      vStar ∈ paretoFront G ∧ IsMaxOn L.toFun (closureReachableValues G) vStar := by
  obtain ⟨vStar, hvStar, hmax⟩ := (isCompact_closureReachableValues G).exists_isMaxOn
    (closureReachableValues_nonempty G) L.continuous_toFun.continuousOn
  exact ⟨vStar, L.isMaxOn_mem_paretoFront G hmax hvStar, hmax⟩

end Scalarizations

/-! ### Improving and $\epsilon$-Optimal Policy Update Sets -/

section UpdateSets

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Improving policy set
$\mathcal{W}_\succcurlyeq(f') := \{f \in \mathcal{W}_A \mid Q_A^{f'\dag}(\cdot, f) \succcurlyeq
V_A^{f'\dag}\}$. -/
def improvingSet (f' : LeaderPolicy S A) : Set (LeaderPolicy S A) :=
  {f : LeaderPolicy S A | weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f')}

lemma improvingSet_def (f' : LeaderPolicy S A) :
    improvingSet G f' =
      {f : LeaderPolicy S A |
        weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f')} := (rfl)

@[simp, grind =]
lemma mem_improvingSet {f' f : LeaderPolicy S A} :
    f ∈ improvingSet G f' ↔
      weakDom (fun s ↦ leaderQValue G f' s f) (leaderBestResponseValue G f') := (Iff.rfl)

/-- Every stationary policy $f' \in \mathcal{W}_A$ belongs to its own improving set
$\mathcal{W}_\succcurlyeq(f')$. -/
lemma self_mem_improvingSet (f' : LeaderPolicy S A) :
    f' ∈ improvingSet G f' := by
  rw [mem_improvingSet, weakDom_iff]
  intro s
  rw [leaderQValue_self]

/-- Nonemptiness of $\mathcal{W}_\succcurlyeq(f')$ for every $f' \in \mathcal{W}_A$. -/
theorem improvingSet_nonempty (f' : LeaderPolicy S A) :
    (improvingSet G f').Nonempty :=
  ⟨f', self_mem_improvingSet G f'⟩

/-- Boundedness of $\{Q_A^{f'\dag}(\cdot, f) \mid f \in \mathcal{W}_A\}$ in
$\mathcal{F}_{\mathcal{S}}$. -/
lemma isBounded_leaderQValue_range (f' : LeaderPolicy S A) :
    Bornology.IsBounded
      (Set.range fun f : LeaderPolicy S A ↦ fun s : S ↦ leaderQValue G f' s f) := by
  rw [isBounded_iff_forall_norm_le]
  let M : ℝ := ‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ +
    G.γA * (‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA))
  refine ⟨M, ?_⟩
  rintro q ⟨f, rfl⟩
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _)
    (mul_nonneg G.hγA₀ (div_nonneg (norm_nonneg _) (sub_nonneg.mpr G.hγA₁.le)))
  rw [pi_norm_le_iff_of_nonneg hM]
  intro s
  rw [Real.norm_eq_abs]
  exact abs_leaderQValue_le G f' f s

/-- Upper boundedness of scalarized Q-value gains
$\{\mathcal{L}[Q_A^{f'\dag}(\cdot, f)] - \mathcal{L}[V_A^{f'\dag}] \mid
f \in \mathcal{W}_\succcurlyeq(f')\}$. -/
theorem bddAbove_improvingGain (L : ParetoScalarization S) (f' : LeaderPolicy S A) :
    BddAbove ((fun f : LeaderPolicy S A ↦
      L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f')) ''
      improvingSet G f') := by
  let K := closure (Set.range fun f : LeaderPolicy S A ↦ fun s : S ↦ leaderQValue G f' s f)
  have hK : IsCompact K := (isBounded_leaderQValue_range G f').isCompact_closure
  have hcont : Continuous
      (fun q : ValueFn S ↦ L.toFun q - L.toFun (leaderBestResponseValue G f')) :=
    L.continuous_toFun.sub continuous_const
  obtain ⟨Bnd, hBnd⟩ := (hK.image hcont).bddAbove
  refine ⟨Bnd, ?_⟩
  rintro y ⟨f, _, rfl⟩
  exact hBnd ⟨fun s ↦ leaderQValue G f' s f, subset_closure ⟨f, rfl⟩, rfl⟩

/-- Supremum one-step scalarized Q-value gain
$\sup_{f \in \mathcal{W}_\succcurlyeq(f')} (\mathcal{L}[Q_A^{f'\dag}(\cdot, f)] -
\mathcal{L}[V_A^{f'\dag}])$. -/
def supImprovingGain (L : ParetoScalarization S) (f' : LeaderPolicy S A) : ℝ :=
  sSup ((fun f : LeaderPolicy S A ↦
    L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f')) ''
    improvingSet G f')

lemma supImprovingGain_def (L : ParetoScalarization S) (f' : LeaderPolicy S A) :
    supImprovingGain G L f' =
      sSup ((fun f : LeaderPolicy S A ↦
        L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f')) ''
        improvingSet G f') := (rfl)

/-- Nonnegativity of `supImprovingGain` (witnessed by $f = f'$). -/
lemma supImprovingGain_nonneg (L : ParetoScalarization S) (f' : LeaderPolicy S A) :
    0 ≤ supImprovingGain G L f' := by
  rw [supImprovingGain_def]
  have hself : (fun s ↦ leaderQValue G f' s f') = leaderBestResponseValue G f' :=
    funext fun s ↦ leaderQValue_self G f' s
  have hmem : (0 : ℝ) ∈ (fun f : LeaderPolicy S A ↦
      L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f')) ''
      improvingSet G f' :=
    ⟨f', self_mem_improvingSet G f', by simp only [hself, sub_self]⟩
  exact le_csSup (bddAbove_improvingGain G L f') hmem

/-- Every improving policy $f \in \mathcal{W}_\succcurlyeq(f')$ satisfies
$\mathcal{L}[Q_A^{f'\dag}(\cdot, f)] - \mathcal{L}[V_A^{f'\dag}] \le \sup_{g \in
\mathcal{W}_\succcurlyeq(f')} (\mathcal{L}[Q_A^{f'\dag}(\cdot, g)] -
\mathcal{L}[V_A^{f'\dag}])$. -/
lemma le_supImprovingGain (L : ParetoScalarization S) {f' f : LeaderPolicy S A}
    (hf : f ∈ improvingSet G f') :
    L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f') ≤
      supImprovingGain G L f' := by
  rw [supImprovingGain_def]
  exact le_csSup (bddAbove_improvingGain G L f') ⟨f, hf, rfl⟩

/-- $\epsilon$-optimal improving policy set $\mathcal{W}_{1-\epsilon}(f')$. -/
def epsOptimalSet (L : ParetoScalarization S) (f' : LeaderPolicy S A) (ε : ℝ) :
    Set (LeaderPolicy S A) :=
  {f ∈ improvingSet G f' |
    (1 - ε) * supImprovingGain G L f' ≤
      L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f')}

lemma epsOptimalSet_def (L : ParetoScalarization S) (f' : LeaderPolicy S A) (ε : ℝ) :
    epsOptimalSet G L f' ε =
      {f ∈ improvingSet G f' |
        (1 - ε) * supImprovingGain G L f' ≤
          L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f')} :=
  (rfl)

@[simp, grind =]
lemma mem_epsOptimalSet {L : ParetoScalarization S} {f' : LeaderPolicy S A} {ε : ℝ}
    {f : LeaderPolicy S A} :
    f ∈ epsOptimalSet G L f' ε ↔
      f ∈ improvingSet G f' ∧
      (1 - ε) * supImprovingGain G L f' ≤
        L.toFun (fun s ↦ leaderQValue G f' s f) - L.toFun (leaderBestResponseValue G f') :=
  (Iff.rfl)

/-- Exact argmax improving policy set $\mathcal{W}(f') =
\argmax_{f \in \mathcal{W}_\succcurlyeq(f')} \mathcal{L}[Q_A^{f'\dag}(\cdot, f)]$. -/
def exactOptimalSet (L : ParetoScalarization S) (f' : LeaderPolicy S A) :
    Set (LeaderPolicy S A) :=
  {f ∈ improvingSet G f' |
    ∀ g ∈ improvingSet G f',
      L.toFun (fun s ↦ leaderQValue G f' s g) ≤ L.toFun (fun s ↦ leaderQValue G f' s f)}

lemma exactOptimalSet_def (L : ParetoScalarization S) (f' : LeaderPolicy S A) :
    exactOptimalSet G L f' =
      {f ∈ improvingSet G f' |
        ∀ g ∈ improvingSet G f',
          L.toFun (fun s ↦ leaderQValue G f' s g) ≤
            L.toFun (fun s ↦ leaderQValue G f' s f)} := (rfl)

@[simp, grind =]
lemma mem_exactOptimalSet {L : ParetoScalarization S} {f' f : LeaderPolicy S A} :
    f ∈ exactOptimalSet G L f' ↔
      f ∈ improvingSet G f' ∧
      ∀ g ∈ improvingSet G f',
        L.toFun (fun s ↦ leaderQValue G f' s g) ≤ L.toFun (fun s ↦ leaderQValue G f' s f) :=
  (Iff.rfl)

/-- Exact identity $\mathcal{W}(f') = \mathcal{W}_{1-0}(f')$ (Section 6.3, Footnote 6,
line 850): the exact argmax update is the $\epsilon = 0$ case of
`\label{eq:Wcond}`. -/
theorem exactOptimalSet_eq_epsOptimalSet_zero (L : ParetoScalarization S)
    (f' : LeaderPolicy S A) :
    exactOptimalSet G L f' = epsOptimalSet G L f' 0 := by
  ext f
  simp only [mem_exactOptimalSet, mem_epsOptimalSet, sub_zero, one_mul]
  refine and_congr_right fun _ ↦ ⟨fun hmax ↦ ?_, fun hge g hg ↦ ?_⟩
  · rw [supImprovingGain_def]
    refine csSup_le (Set.image_nonempty.mpr (improvingSet_nonempty G f')) ?_
    rintro y ⟨g, hg, rfl⟩
    linarith [hmax g hg]
  · linarith [le_supImprovingGain G L hg]

/-- Exact maximizers belong to $\mathcal{W}_{1-\epsilon}(f')$ for every $\epsilon \ge 0$. -/
lemma exactOptimalSet_subset_epsOptimalSet (L : ParetoScalarization S) (f' : LeaderPolicy S A)
    {ε : ℝ} (hε : 0 ≤ ε) :
    exactOptimalSet G L f' ⊆ epsOptimalSet G L f' ε := by
  rw [exactOptimalSet_eq_epsOptimalSet_zero]
  intro f hf
  obtain ⟨hf_imp, hf_max⟩ := (mem_epsOptimalSet G).mp hf
  refine (mem_epsOptimalSet G).mpr ⟨hf_imp, ?_⟩
  have h1 : (1 - ε) * supImprovingGain G L f' ≤ (1 - 0) * supImprovingGain G L f' :=
    mul_le_mul_of_nonneg_right (by linarith) (supImprovingGain_nonneg G L f')
  linarith

/-- Nonemptiness of $\mathcal{W}_{1-\epsilon}(f')$ for every $\epsilon > 0$
(Section 6.3, Footnote 6). -/
theorem epsOptimalSet_nonempty (L : ParetoScalarization S) (f' : LeaderPolicy S A)
    {ε : ℝ} (hε₀ : 0 < ε) :
    (epsOptimalSet G L f' ε).Nonempty := by
  by_cases hzero : supImprovingGain G L f' = 0
  · refine ⟨f', (mem_epsOptimalSet G).mpr ⟨self_mem_improvingSet G f', ?_⟩⟩
    have hself : (fun s ↦ leaderQValue G f' s f') = leaderBestResponseValue G f' :=
      funext fun s ↦ leaderQValue_self G f' s
    simp only [hzero, mul_zero, hself, sub_self, le_refl]
  · have hpos : 0 < supImprovingGain G L f' :=
      lt_of_le_of_ne (supImprovingGain_nonneg G L f') (Ne.symm hzero)
    have hstrict : (1 - ε) * supImprovingGain G L f' < supImprovingGain G L f' := by nlinarith
    rw [supImprovingGain_def] at hstrict
    obtain ⟨y, ⟨f, hf_imp, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup (Set.image_nonempty.mpr (improvingSet_nonempty G f')) hstrict
    exact ⟨f, (mem_epsOptimalSet G).mpr ⟨hf_imp, by rw [supImprovingGain_def]; exact hy.le⟩⟩

/-- Single policy iteration step selecting $f_{t+1} \in \mathcal{W}_{1-\epsilon}(f_t)$ for a
given $\epsilon > 0$. -/
def policyIterationStep (L : ParetoScalarization S) (f' : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) : LeaderPolicy S A :=
  (epsOptimalSet_nonempty G L f' hε₀).choose

lemma policyIterationStep_mem (L : ParetoScalarization S) (f' : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) :
    policyIterationStep G L f' ε hε₀ ∈ epsOptimalSet G L f' ε :=
  (epsOptimalSet_nonempty G L f' hε₀).choose_spec

/-- Infinite policy iteration trajectory $\{f_t\}_{t=0}^\infty$ initialized at $f_0 \in
\mathcal{W}_A$ with $f_{t+1} \in \mathcal{W}_{1-\epsilon}(f_t)$. -/
def policyIterationSeq (L : ParetoScalarization S) (f₀ : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) : ℕ → LeaderPolicy S A
  | 0 => f₀
  | t + 1 => policyIterationStep G L (policyIterationSeq L f₀ ε hε₀ t) ε hε₀

@[simp]
lemma policyIterationSeq_zero (L : ParetoScalarization S) (f₀ : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) :
    policyIterationSeq G L f₀ ε hε₀ 0 = f₀ := by
  simp [policyIterationSeq]

lemma policyIterationSeq_succ_mem (L : ParetoScalarization S) (f₀ : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) (t : ℕ) :
    policyIterationSeq G L f₀ ε hε₀ (t + 1) ∈
      epsOptimalSet G L (policyIterationSeq G L f₀ ε hε₀ t) ε := by
  simp only [policyIterationSeq]
  exact policyIterationStep_mem G L _ ε hε₀

end UpdateSets

/-! ### Convergence Analysis of Policy Iteration -/

section ConvergenceAnalysis

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

private lemma weakDom_succ_of_mem_improvingSet {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ improvingSet G (fSeq t)) (t : ℕ) :
    weakDom (leaderBestResponseValue G (fSeq (t + 1))) (leaderBestResponseValue G (fSeq t)) := by
  obtain ⟨h1, h2⟩ := policyImprovement_weak G ((mem_improvingSet G).mp (hstep t))
  exact weakDom_trans h1 h2

private lemma weakDom_lim_of_epsOptimalSet {L : ParetoScalarization S} {ε : ℝ}
    {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) ε)
    {vLim : ValueFn S}
    (htend : Tendsto (fun t ↦ leaderBestResponseValue G (fSeq t)) atTop (nhds vLim)) :
    (∀ t : ℕ, weakDom (leaderBestResponseValue G (fSeq (t + 1)))
      (leaderBestResponseValue G (fSeq t))) ∧
      ∀ t : ℕ, weakDom vLim (leaderBestResponseValue G (fSeq t)) := by
  have hmono := weakDom_succ_of_mem_improvingSet G fun t ↦ ((mem_epsOptimalSet G).mp (hstep t)).1
  exact ⟨hmono, weakDom_lim_of_monotone hmono htend⟩

/-- Part (a) of `\label{thrm:thrm_algo}`: for any sequence $\{f_t\}$ satisfying
$f_{t+1} \in \mathcal{W}_\succcurlyeq(f_t)$, the value sequence $v_t = V_A^{f_t\dag}$ is
monotone increasing ($v_{t+1} \succcurlyeq v_t$) and converges to a limit $v_\infty \in
\mathrm{cl}\,\mathcal{V}$ with $v_\infty \succcurlyeq v_t$ for all $t \in \mathbb{N}$. -/
theorem algo_monotone_and_converges
    {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ improvingSet G (fSeq t)) :
    let vSeq : ℕ → ValueFn S := fun t ↦ leaderBestResponseValue G (fSeq t)
    (∀ t : ℕ, weakDom (vSeq (t + 1)) (vSeq t)) ∧
      ∃ vLim ∈ closureReachableValues G,
        Tendsto vSeq atTop (nhds vLim) ∧ ∀ t : ℕ, weakDom vLim (vSeq t) := by
  intro vSeq
  have hmono : ∀ t : ℕ, weakDom (vSeq (t + 1)) (vSeq t) :=
    weakDom_succ_of_mem_improvingSet G hstep
  have hmono_s : ∀ s : S, Monotone (fun t : ℕ ↦ vSeq t s) :=
    fun s ↦ monotone_nat_of_le_succ fun t ↦ weakDom_iff.mp (hmono t) s
  have hbdd_s : ∀ s : S, BddAbove (Set.range fun t : ℕ ↦ vSeq t s) := fun s ↦ by
    refine ⟨‖(fun x : S × A × B ↦ G.rA x.1 x.2.1 x.2.2)‖ / (1 - G.γA), ?_⟩
    rintro y ⟨t, rfl⟩
    exact (le_abs_self _).trans (abs_leaderBestResponseValue_le G (fSeq t) s)
  let vLim : ValueFn S := fun s ↦ ⨆ t : ℕ, vSeq t s
  have htend : Tendsto vSeq atTop (nhds vLim) :=
    tendsto_pi_nhds.mpr fun s ↦ tendsto_atTop_ciSup (hmono_s s) (hbdd_s s)
  have hvLim_mem : vLim ∈ closureReachableValues G :=
    mem_closureReachableValues_of_tendsto G htend
      fun t ↦ leaderBestResponseValue_mem_closure G (fSeq t)
  exact ⟨hmono, vLim, hvLim_mem, htend, weakDom_lim_of_monotone hmono htend⟩

/-- Part (b) of `\label{thrm:thrm_algo}`: when $f_{t+1} \in \mathcal{W}_{1-\epsilon}(f_t)$ for
some $\epsilon < 1$ (including exact maximizers $\epsilon = 0$), stabilization $v_{t+1} \eqs v_t$
holds if and only if $v_t \eqs v_\infty$. -/
theorem algo_stabilization_iff {L : ParetoScalarization S} {ε : ℝ} (hε : ε < 1)
    {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) ε)
    {vLim : ValueFn S}
    (htend : Tendsto (fun t ↦ leaderBestResponseValue G (fSeq t)) atTop (nhds vLim))
    (t₀ : ℕ) :
    let vSeq : ℕ → ValueFn S := fun t ↦ leaderBestResponseValue G (fSeq t)
    valEq (vSeq (t₀ + 1)) (vSeq t₀) ↔ valEq (vSeq t₀) vLim := by
  intro vSeq
  obtain ⟨hmono, hdom_lim⟩ := weakDom_lim_of_epsOptimalSet G hstep htend
  refine ⟨fun hstab ↦ ?_, fun hlim ↦ valEq_iff.mpr fun s ↦ ?_⟩
  · have hstationary : ∀ f ∈ improvingSet G (fSeq t₀),
        valEq (fun s ↦ leaderQValue G (fSeq t₀) s f) (vSeq t₀) := by
      intro f hf
      have hstep0 := (mem_epsOptimalSet G).mp (hstep t₀)
      obtain ⟨h1, _⟩ := policyImprovement_weak G ((mem_improvingSet G).mp hstep0.1)
      have hL1 : L.toFun (vSeq (t₀ + 1)) = L.toFun (vSeq t₀) := by
        rw [valEq_iff_eq.mp hstab]
      have hL2 : L.toFun (vSeq t₀) ≤
          L.toFun (fun s ↦ leaderQValue G (fSeq t₀) s (fSeq (t₀ + 1))) :=
        L.mono_weakDom ((mem_improvingSet G).mp hstep0.1)
      have hL3 : L.toFun (fun s ↦ leaderQValue G (fSeq t₀) s (fSeq (t₀ + 1))) ≤
          L.toFun (vSeq (t₀ + 1)) :=
        L.mono_weakDom h1
      have hsup_eq : supImprovingGain G L (fSeq t₀) = 0 := by
        have hgap := hstep0.2
        have hpos : 0 < 1 - ε := sub_pos.mpr hε
        have hnn : 0 ≤ supImprovingGain G L (fSeq t₀) := supImprovingGain_nonneg G L (fSeq t₀)
        have hmul_le : (1 - ε) * supImprovingGain G L (fSeq t₀) ≤ 0 := by linarith
        nlinarith
      have hLf_le : L.toFun (fun s ↦ leaderQValue G (fSeq t₀) s f) - L.toFun (vSeq t₀) ≤ 0 :=
        (le_supImprovingGain G L hf).trans_eq hsup_eq
      by_contra hne
      have hstrict : strictDom (fun s ↦ leaderQValue G (fSeq t₀) s f) (vSeq t₀) :=
        strictDom_iff_weakDom_and_not_valEq.mpr ⟨(mem_improvingSet G).mp hf, hne⟩
      linarith [L.strictMono_strictDom hstrict]
    have hconst : ∀ k : ℕ, fSeq (k + t₀) ∈ improvingSet G (fSeq t₀) ∧
        valEq (vSeq (k + t₀)) (vSeq t₀) := by
      intro k
      induction k with
      | zero =>
        rw [zero_add]
        exact ⟨self_mem_improvingSet G (fSeq t₀), valEq_iff.mpr fun _ ↦ rfl⟩
      | succ k ih =>
        obtain ⟨hk_mem, _⟩ := ih
        have hq_k := hstationary (fSeq (k + t₀)) hk_mem
        have hv_k := (policyImprovement_eq_iff G (fSeq (k + t₀)) (fSeq t₀)).mp hq_k
        have hv_fun : leaderBestResponseValue G (fSeq (k + t₀)) =
            leaderBestResponseValue G (fSeq t₀) := valEq_iff_eq.mp hv_k
        have himp_eq : improvingSet G (fSeq (k + t₀)) = improvingSet G (fSeq t₀) := by
          ext g
          have hq_fun : (fun s ↦ leaderQValue G (fSeq (k + t₀)) s g) =
              (fun s ↦ leaderQValue G (fSeq t₀) s g) := by
            ext s
            rw [leaderQValue_apply, leaderQValue_apply, hv_fun]
          rw [mem_improvingSet, mem_improvingSet, hq_fun, hv_fun]
        have hk1_mem : fSeq (k + 1 + t₀) ∈ improvingSet G (fSeq t₀) := by
          rw [add_right_comm k 1 t₀, ← himp_eq]
          exact ((mem_epsOptimalSet G).mp (hstep (k + t₀))).1
        have hq_k1 := hstationary (fSeq (k + 1 + t₀)) hk1_mem
        have hv_k1 := (policyImprovement_eq_iff G (fSeq (k + 1 + t₀)) (fSeq t₀)).mp hq_k1
        exact ⟨hk1_mem, hv_k1⟩
    rw [valEq_iff]
    intro s
    have htend_s : Tendsto (fun t : ℕ ↦ vSeq t s) atTop (nhds (vLim s)) :=
      (continuous_apply s).continuousAt.tendsto.comp htend
    have hshift : Tendsto (fun k : ℕ ↦ vSeq (k + t₀) s) atTop (nhds (vLim s)) :=
      htend_s.comp (tendsto_add_atTop_nat t₀)
    have hconst_s : (fun k : ℕ ↦ vSeq (k + t₀) s) = fun _ ↦ vSeq t₀ s :=
      funext fun k ↦ valEq_iff.mp (hconst k).2 s
    rw [hconst_s] at hshift
    exact tendsto_const_nhds_iff.mp hshift
  · exact le_antisymm
      (le_trans (weakDom_iff.mp (hdom_lim (t₀ + 1)) s) (le_of_eq (valEq_iff.mp hlim s).symm))
      (weakDom_iff.mp (hmono t₀) s)

/-- Part (c) of `\label{thrm:thrm_algo}`: for all $\gamma_A \in [0, 1)$ and all $\epsilon < 1$,
the limit $v_\infty$ satisfies both
- $\min_{s \in \mathcal{S}} (v(s) - v_\infty(s)) \le \gamma_A \max_{s \in \mathcal{S}}
  (v(s) - v_\infty(s))$ for every $v \in \mathcal{V}$, and
- $v_\infty \in \partial\mathcal{V}$. -/
theorem algo_limit_cone_and_frontier [Nonempty S] {L : ParetoScalarization S} {ε : ℝ}
    (hε : ε < 1) {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) ε)
    {vLim : ValueFn S}
    (htend : Tendsto (fun t ↦ leaderBestResponseValue G (fSeq t)) atTop (nhds vLim)) :
    (∀ v ∈ reachableValues G, minDiff v vLim ≤ G.γA * maxDiff v vLim) ∧
      vLim ∈ frontier (reachableValues G) := by
  let vSeq : ℕ → ValueFn S := fun t ↦ leaderBestResponseValue G (fSeq t)
  have hvLim_cl : vLim ∈ closureReachableValues G :=
    mem_closureReachableValues_of_tendsto G htend
      fun t ↦ leaderBestResponseValue_mem_closure G (fSeq t)
  obtain ⟨_, hdom_lim⟩ := weakDom_lim_of_epsOptimalSet G hstep htend
  have hcone : ∀ v ∈ reachableValues G, minDiff v vLim ≤ G.γA * maxDiff v vLim := by
    intro v hv
    obtain ⟨fStar, rfl⟩ := (mem_reachableValues G).mp hv
    let vStar : ValueFn S := leaderBestResponseValue G fStar
    let m : ℝ := minDiff vStar vLim
    let M : ℝ := maxDiff vStar vLim
    by_cases hm : G.γA * M < m
    · exfalso
      let η : ℝ := m - G.γA * M
      have hη : 0 < η := sub_pos.mpr hm
      let vBar : ValueFn S := fun s ↦ vLim s + η / 2
      have hvBar_dom : strictDom vBar vLim :=
        strictDom_iff.mpr ⟨weakDom_iff.mpr fun s ↦ by simp only [vBar]; linarith,
          ⟨Classical.arbitrary S, by simp only [vBar]; linarith⟩⟩
      have hLvBar : L.toFun vLim < L.toFun vBar := L.strictMono_strictDom hvBar_dom
      let c : ℝ := (1 - ε) * (L.toFun vBar - L.toFun vLim)
      have hc : 0 < c := mul_pos (sub_pos.mpr hε) (sub_pos.mpr hLvBar)
      have hL_tend : Tendsto (fun t ↦ L.toFun (vSeq t)) atTop (nhds (L.toFun vLim)) :=
        L.continuous_toFun.continuousAt.tendsto.comp htend
      have htend_m := Metric.tendsto_atTop.mp htend
      have hL_tend_m := Metric.tendsto_atTop.mp hL_tend
      obtain ⟨N₁, hN₁⟩ := htend_m (η / 2) (half_pos hη)
      obtain ⟨N₂, hN₂⟩ := hL_tend_m c hc
      let t := max N₁ N₂
      have hdist_v : dist (vSeq t) vLim < η / 2 := hN₁ t (le_max_left N₁ N₂)
      have hdist_L : dist (L.toFun (vSeq t)) (L.toFun vLim) < c := hN₂ t (le_max_right N₁ N₂)
      have hq_ge : ∀ s : S, vBar s ≤ leaderQValue G (fSeq t) s fStar := by
        intro s
        have hid := leaderQValue_sub_leaderBestResponseValue_eq G fStar (fSeq t) s
        have hms : m ≤ vStar s - vLim s := minDiff_le vStar vLim s
        have hexp : ∑ s' : S,
            ((marginalTrans G s (fStar s) (bestResponse G fStar s)) s').toReal *
              (vStar s' - vSeq t s') ≤ M + η / 2 := by
          calc
            ∑ s' : S, ((marginalTrans G s (fStar s) (bestResponse G fStar s)) s').toReal *
                (vStar s' - vSeq t s')
              ≤ ∑ s' : S, ((marginalTrans G s (fStar s) (bestResponse G fStar s)) s').toReal *
                  (M + η / 2) := by
                refine Finset.sum_le_sum fun s' _ ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hMs' : vStar s' - vLim s' ≤ M := le_maxDiff vStar vLim s'
                have hn : ‖vSeq t - vLim‖ < η / 2 := by simpa only [dist_eq_norm] using hdist_v
                have hns' : ‖(vSeq t - vLim) s'‖ ≤ ‖vSeq t - vLim‖ :=
                  norm_le_pi_norm (vSeq t - vLim) s'
                rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hns'
                linarith [le_abs_self (vLim s' - vSeq t s')]
            _ = M + η / 2 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        have hγ_le1 : G.γA ≤ 1 := G.hγA₁.le
        have hmul_exp : G.γA * ∑ s' : S,
            ((marginalTrans G s (fStar s) (bestResponse G fStar s)) s').toReal *
              (vStar s' - vSeq t s') ≤ G.γA * (M + η / 2) :=
          mul_le_mul_of_nonneg_left hexp G.hγA₀
        have hγ_half : G.γA * (η / 2) ≤ η / 2 := by nlinarith
        simp only [vBar, vStar] at *
        linarith
      have hfStar_mem : fStar ∈ improvingSet G (fSeq t) := by
        rw [mem_improvingSet, weakDom_iff]
        intro s
        have h1 : vSeq t s ≤ vLim s := weakDom_iff.mp (hdom_lim t) s
        have h2 : vLim s ≤ vBar s := by simp only [vBar]; linarith
        exact h1.trans (h2.trans (hq_ge s))
      have hLq_ge : L.toFun vBar ≤ L.toFun (fun s ↦ leaderQValue G (fSeq t) s fStar) :=
        L.mono_weakDom (weakDom_iff.mpr hq_ge)
      have hgain_ge : L.toFun vBar - L.toFun vLim ≤ supImprovingGain G L (fSeq t) := by
        have hsup := le_supImprovingGain G L hfStar_mem
        have hvt_le : L.toFun (vSeq t) ≤ L.toFun vLim := L.mono_weakDom (hdom_lim t)
        linarith
      have hstept := (mem_epsOptimalSet G).mp (hstep t)
      have hnext_ge : (1 - ε) * (L.toFun vBar - L.toFun vLim) ≤
          L.toFun (vSeq (t + 1)) - L.toFun (vSeq t) := by
        obtain ⟨h1, _⟩ := policyImprovement_weak G ((mem_improvingSet G).mp hstept.1)
        have hL_impr : L.toFun (fun s ↦ leaderQValue G (fSeq t) s (fSeq (t + 1))) ≤
            L.toFun (vSeq (t + 1)) := L.mono_weakDom h1
        have hopt := hstept.2
        have h1ε_nn : 0 ≤ 1 - ε := (sub_pos.mpr hε).le
        have hmul_gain := mul_le_mul_of_nonneg_left hgain_ge h1ε_nn
        linarith
      have hLt_diff : L.toFun vLim - L.toFun (vSeq t) < c := by
        rw [Real.dist_eq, abs_sub_comm] at hdist_L
        exact (le_abs_self _).trans_lt hdist_L
      have hL_gt : L.toFun vLim < L.toFun (vSeq (t + 1)) := by
        simp only [c] at hLt_diff
        linarith
      have hL_le : L.toFun (vSeq (t + 1)) ≤ L.toFun vLim := L.mono_weakDom (hdom_lim (t + 1))
      linarith
    · exact not_lt.mp hm
  refine ⟨hcone, ?_⟩
  rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff, ← closureReachableValues_def]
  refine ⟨hvLim_cl, ?_⟩
  rw [Metric.mem_closure_iff]
  intro r hr
  let vRad : ValueFn S := fun s ↦ vLim s + r / 2
  refine ⟨vRad, fun hvRad ↦ ?_, ?_⟩
  · have hrc := hcone vRad hvRad
    have hmin_ge : r / 2 ≤ minDiff vRad vLim := by
      rw [minDiff_def]
      refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
      simp [vRad]
    have hmax_le : maxDiff vRad vLim ≤ r / 2 := by
      rw [maxDiff_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
      simp [vRad]
    have hγ_lt : G.γA * maxDiff vRad vLim < r / 2 := by
      have h1 : G.γA * maxDiff vRad vLim ≤ G.γA * (r / 2) :=
        mul_le_mul_of_nonneg_left hmax_le G.hγA₀
      have h2 : G.γA * (r / 2) < 1 * (r / 2) :=
        mul_lt_mul_of_pos_right G.hγA₁ (half_pos hr)
      linarith
    linarith
  · rw [dist_eq_norm]
    have hle : ‖vLim - vRad‖ ≤ r / 2 := by
      rw [pi_norm_le_iff_of_nonneg (half_pos hr).le]
      intro s
      simp only [vRad, Pi.sub_apply, sub_add_cancel_left, Real.norm_eq_abs, abs_neg]
      rw [abs_of_pos (half_pos hr)]
    linarith

/-- Unconditional sharp repair of `\label{thrm:thrm_algo}` (d), proved via Appendix F's direct
scalarization argument (`\label{apdx:thrm_algo}`, lines 1519–1552): when the leader is myopic
($\gamma_A = 0$), the limit $v_\infty$ is undominated in the reachable value set $\mathcal{V}$. -/
theorem algo_myopic_reachable (hγ : G.γA = 0)
    {L : ParetoScalarization S} {ε : ℝ} (hε : ε < 1)
    {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) ε)
    {vLim : ValueFn S}
    (htend : Tendsto (fun t ↦ leaderBestResponseValue G (fSeq t)) atTop (nhds vLim)) :
    ∀ v ∈ reachableValues G, ¬ strictDom v vLim := by
  let vSeq : ℕ → ValueFn S := fun t ↦ leaderBestResponseValue G (fSeq t)
  obtain ⟨_, hdom_lim⟩ := weakDom_lim_of_epsOptimalSet G hstep htend
  intro vStar hvStar hstrict
  obtain ⟨fStar, rfl⟩ := (mem_reachableValues G).mp hvStar
  have hL_lt : L.toFun vLim < L.toFun (leaderBestResponseValue G fStar) :=
    L.strictMono_strictDom hstrict
  let c : ℝ := (1 - ε) * (L.toFun (leaderBestResponseValue G fStar) - L.toFun vLim)
  have hc : 0 < c := mul_pos (sub_pos.mpr hε) (sub_pos.mpr hL_lt)
  have hL_tend : Tendsto (fun t ↦ L.toFun (vSeq t)) atTop (nhds (L.toFun vLim)) :=
    L.continuous_toFun.continuousAt.tendsto.comp htend
  obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp hL_tend c hc)
  have hdist_L : dist (L.toFun (vSeq t)) (L.toFun vLim) < c := ht t le_rfl
  have hq_fStar : (fun s ↦ leaderQValue G (fSeq t) s fStar) = leaderBestResponseValue G fStar :=
    funext fun s ↦ leaderQValue_zero_discount G hγ (fSeq t) s fStar
  have hfStar_mem : fStar ∈ improvingSet G (fSeq t) := by
    rw [mem_improvingSet, hq_fStar]
    exact weakDom_trans (strictDom_iff.mp hstrict).1 (hdom_lim t)
  have hsup_ge : L.toFun (leaderBestResponseValue G fStar) - L.toFun vLim ≤
      supImprovingGain G L (fSeq t) := by
    have hsup := le_supImprovingGain G L hfStar_mem
    rw [hq_fStar] at hsup
    have hvt_le : L.toFun (vSeq t) ≤ L.toFun vLim := L.mono_weakDom (hdom_lim t)
    linarith
  have hstept := (mem_epsOptimalSet G).mp (hstep t)
  have hq_next : (fun s ↦ leaderQValue G (fSeq t) s (fSeq (t + 1))) = vSeq (t + 1) :=
    funext fun s ↦ leaderQValue_zero_discount G hγ (fSeq t) s (fSeq (t + 1))
  have hnext_ge : c ≤ L.toFun (vSeq (t + 1)) - L.toFun (vSeq t) := by
    have hopt := hstept.2
    rw [hq_next] at hopt
    have hmul := mul_le_mul_of_nonneg_left hsup_ge (sub_pos.mpr hε).le
    dsimp only [c]
    linarith
  have hLt_diff : L.toFun vLim - L.toFun (vSeq t) < c := by
    rw [Real.dist_eq, abs_sub_comm] at hdist_L
    exact (le_abs_self _).trans_lt hdist_L
  have hL_le : L.toFun (vSeq (t + 1)) ≤ L.toFun vLim := L.mono_weakDom (hdom_lim (t + 1))
  linarith

/-- Repaired `\label{thrm:thrm_algo}` (d): when the leader is myopic ($\gamma_A = 0$) and
$\mathcal{V}$ is closed, the limit $v_\infty$ belongs to the Pareto front $\mathcal{PV}$. -/
theorem algo_myopic_of_isClosed (hγ : G.γA = 0)
    (hclosed : IsClosed (reachableValues G))
    {L : ParetoScalarization S} {ε : ℝ} (hε : ε < 1)
    {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) ε)
    {vLim : ValueFn S}
    (htend : Tendsto (fun t ↦ leaderBestResponseValue G (fSeq t)) atTop (nhds vLim)) :
    vLim ∈ paretoFront G := by
  have hvLim_cl : vLim ∈ closureReachableValues G :=
    mem_closureReachableValues_of_tendsto G htend
      fun t ↦ leaderBestResponseValue_mem_closure G (fSeq t)
  rw [mem_paretoFront]
  refine ⟨hvLim_cl, ?_⟩
  rintro ⟨v, hv_cl, hstrict⟩
  rw [closureReachableValues_def, hclosed.closure_eq] at hv_cl
  exact algo_myopic_reachable G hγ hε hstep htend v hv_cl hstrict

/-- Unified convergence theorem (`\label{thrm:thrm_algo}` (a)–(d)) for any sequence
$\{f_t\}_{t=0}^\infty$ satisfying $f_{t+1} \in \mathcal{W}_{1-\epsilon}(f_t)$ ($\epsilon < 1$). -/
theorem policyIteration_convergence [Nonempty S] {L : ParetoScalarization S} {ε : ℝ}
    (hε : ε < 1) {fSeq : ℕ → LeaderPolicy S A}
    (hstep : ∀ t : ℕ, fSeq (t + 1) ∈ epsOptimalSet G L (fSeq t) ε) :
    let vSeq : ℕ → ValueFn S := fun t ↦ leaderBestResponseValue G (fSeq t)
    (∀ t : ℕ, weakDom (vSeq (t + 1)) (vSeq t)) ∧
    ∃ vLim : ValueFn S,
      Tendsto vSeq atTop (nhds vLim) ∧
      (∀ t : ℕ, valEq (vSeq (t + 1)) (vSeq t) ↔ valEq (vSeq t) vLim) ∧
      vLim ∈ frontier (reachableValues G) ∧
      (∀ v ∈ reachableValues G, minDiff v vLim ≤ G.γA * maxDiff v vLim) ∧
      (G.γA = 0 → ∀ v ∈ reachableValues G, ¬ strictDom v vLim) ∧
      (G.γA = 0 → IsClosed (reachableValues G) → vLim ∈ paretoFront G) := by
  intro vSeq
  obtain ⟨hmono, vLim, _, htend, _⟩ :=
    algo_monotone_and_converges G fun t ↦ ((mem_epsOptimalSet G).mp (hstep t)).1
  obtain ⟨hcone, hfront⟩ := algo_limit_cone_and_frontier G hε hstep htend
  refine ⟨hmono, vLim, htend, fun t ↦ algo_stabilization_iff G hε hstep htend t,
    hfront, hcone, fun hγ ↦ algo_myopic_reachable G hγ hε hstep htend,
    fun hγ hclosed ↦ algo_myopic_of_isClosed G hγ hclosed hε hstep htend⟩

/-- Canonical trajectory instantiation of `\label{thrm:thrm_algo}` on `policyIterationSeq` for
any $\epsilon \in (0, 1)$ and initial policy $f_0$. -/
theorem policyIterationSeq_convergence [Nonempty S] (L : ParetoScalarization S)
    (f₀ : LeaderPolicy S A) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let vSeq : ℕ → ValueFn S := fun t ↦
      leaderBestResponseValue G (policyIterationSeq G L f₀ ε hε₀ t)
    (∀ t : ℕ, weakDom (vSeq (t + 1)) (vSeq t)) ∧
    ∃ vLim : ValueFn S,
      Tendsto vSeq atTop (nhds vLim) ∧
      (∀ t : ℕ, valEq (vSeq (t + 1)) (vSeq t) ↔ valEq (vSeq t) vLim) ∧
      vLim ∈ frontier (reachableValues G) ∧
      (∀ v ∈ reachableValues G, minDiff v vLim ≤ G.γA * maxDiff v vLim) ∧
      (G.γA = 0 → ∀ v ∈ reachableValues G, ¬ strictDom v vLim) ∧
      (G.γA = 0 → IsClosed (reachableValues G) → vLim ∈ paretoFront G) :=
  policyIteration_convergence G hε₁ (policyIterationSeq_succ_mem G L f₀ ε hε₀)

end ConvergenceAnalysis

/-! ### Finite-Horizon Algorithm 1 Specification -/

section Algorithm1Runner

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty B]
  (G : StochasticStackelbergGame S A B)

/-- Decidable-free predicate expressing the line-`\label{algo:proposed:1_l6}` stabilization test of
Algorithm 1: $Q_A^{f\dag}(\cdot, f') \eqs V_A^{f\dag}$ for all $f' \in
\mathcal{W}_\succcurlyeq(f)$. -/
def isAlgo1Stationary (f : LeaderPolicy S A) : Prop :=
  ∀ f' ∈ improvingSet G f, valEq (fun s ↦ leaderQValue G f s f') (leaderBestResponseValue G f)

lemma isAlgo1Stationary_def (f : LeaderPolicy S A) :
    isAlgo1Stationary G f =
      (∀ f' ∈ improvingSet G f,
        valEq (fun s ↦ leaderQValue G f s f') (leaderBestResponseValue G f)) := (rfl)

@[simp]
lemma isAlgo1Stationary_iff {f : LeaderPolicy S A} :
    isAlgo1Stationary G f ↔
      ∀ f' ∈ improvingSet G f,
        valEq (fun s ↦ leaderQValue G f s f') (leaderBestResponseValue G f) := (Iff.rfl)

/-- Algorithm 1 (`\label{algo:proposed}`, *Pareto-Optimal Policy Iteration*) finite-horizon
execution returning both the output policy and whether early stationary termination occurred. -/
def runAlgo1 (L : ParetoScalarization S) (f₀ : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) : ℕ → LeaderPolicy S A × Bool
  | 0 => (f₀, false)
  | m + 1 =>
    let res := runAlgo1 L f₀ ε hε₀ m
    if res.2 then res
    else by
      classical
      exact if isAlgo1Stationary G res.1 then (res.1, true)
      else (policyIterationStep G L res.1 ε hε₀, false)

/-- Monotonicity invariant of Algorithm 1: for every horizon $M$,
the output policy weakly dominates the initial policy $f_0$, and whenever Algorithm 1 terminates
early (`(runAlgo1 G L f₀ ε hε₀ M).2 = true`), the returned policy satisfies the stationary
termination condition. -/
theorem runAlgo1_spec (L : ParetoScalarization S) (f₀ : LeaderPolicy S A)
    (ε : ℝ) (hε₀ : 0 < ε) (M : ℕ) :
    weakDom (leaderBestResponseValue G (runAlgo1 G L f₀ ε hε₀ M).1)
      (leaderBestResponseValue G f₀) ∧
      ((runAlgo1 G L f₀ ε hε₀ M).2 = true →
        isAlgo1Stationary G (runAlgo1 G L f₀ ε hε₀ M).1) := by
  induction M with
  | zero => exact ⟨weakDom_refl _, fun h ↦ by simp [runAlgo1] at h⟩
  | succ m ih =>
    obtain ⟨ih_dom, ih_stat⟩ := ih
    simp only [runAlgo1]
    split_ifs with h1 h2
    · exact ⟨ih_dom, fun _ ↦ ih_stat h1⟩
    · exact ⟨ih_dom, fun _ ↦ h2⟩
    · refine ⟨weakDom_trans ?_ ih_dom, fun hfalse ↦ by cases hfalse⟩
      have hmem := (mem_epsOptimalSet G).mp
        (policyIterationStep_mem G L (runAlgo1 G L f₀ ε hε₀ m).1 ε hε₀)
      obtain ⟨ha, hb⟩ := policyImprovement_weak G ((mem_improvingSet G).mp hmem.1)
      exact weakDom_trans ha hb

/-- When the leader is myopic ($\gamma_A = 0$) and $\mathcal{V}$ is closed, any stationary
output of Algorithm 1 is a Pareto-optimal policy (`IsPOPolicy`). -/
theorem isPOPolicy_of_isAlgo1Stationary [Nonempty S] (hγ : G.γA = 0)
    (hclosed : IsClosed (reachableValues G)) {f : LeaderPolicy S A}
    (hstat : isAlgo1Stationary G f) :
    IsPOPolicy G f := by
  refine lemma_impliesPO_of_isClosed G hclosed fun f' ↦ ?_
  by_cases himp : f' ∈ improvingSet G f
  · exact Or.inl ((isAlgo1Stationary_iff G).mp hstat f' himp)
  · rw [mem_improvingSet, weakDom_iff] at himp
    push Not at himp
    obtain ⟨s, hs⟩ := himp
    refine Or.inr ⟨s, ?_⟩
    simp only [hγ, zero_div, zero_mul, sub_zero]
    exact hs

end Algorithm1Runner

end Papers.arxiv_2405_06689

end
