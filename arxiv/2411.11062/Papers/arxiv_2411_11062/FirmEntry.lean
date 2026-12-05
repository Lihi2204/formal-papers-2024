module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stachurski, Jingni Yang, Ziyue Yang,
   "Dynamic Programming: From Local Optimality to Global Optimality", arXiv:2411.11062,
   https://arxiv.org/abs/2411.11062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2411_11062.BoundedMeasurable
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Optimal Stopping and Firm Entry with State-Dependent Discounting

Formalization of the optimal stopping firm-entry model with state-dependent discounting on
$b\mathbb{R}$, including global stability of operators dominated by a positive linear operator of
spectral radius strictly below $1$, Bellman optimality and regularity of the value function,
propagation of pointwise optimality at continuation states to almost-everywhere and global
optimality, and concrete counterexamples documenting two compiled-source discrepancies.

## Main declarations

- `Papers.arxiv_2411_11062.IsGloballyStable`: global stability of an operator $S$ on
  $b\mathsf{X}$ (unique fixed point $\bar v \in b\mathsf{X}$ with $S^n v \to \bar v$ for all
  $v \in b\mathsf{X}$).
- `Papers.arxiv_2411_11062.spectralRadius_complexify_eq_gelfandRadius`,
  `Papers.arxiv_2411_11062.isGloballyStable_of_abs_sub_le_posCLM`: Gelfand spectral radius
  equivalence for real Banach-space operators and global stability via contracting iterates $S^N$.
- `Papers.arxiv_2411_11062.discountOp`, `Papers.arxiv_2411_11062.FirmEntryModel`,
  `Papers.arxiv_2411_11062.FirmEntryPolicy`: state-dependent discount operator $K$, firm-entry
  model $(Q, \beta, c, \pi)$, and Borel measurable stopping policies $\sigma : \mathbb{R} \to
  \{0, 1\}$.
- `Papers.arxiv_2411_11062.FirmEntryModel.isGloballyStable_policyOp`,
  `Papers.arxiv_2411_11062.FirmEntryModel.lifetimeValue`: global stability of $T_\sigma$ and
  lifetime value $v_\sigma$.
- `Papers.arxiv_2411_11062.FirmEntryModel.bellmanOp_unique_fixedPoint`,
  `Papers.arxiv_2411_11062.FirmEntryModel.monotone_and_continuous_valueFunction`,
  `Papers.arxiv_2411_11062.FirmEntryModel.exists_optimalPolicy`,
  `Papers.arxiv_2411_11062.FirmEntryModel.firmEntry_optimality`: Bellman uniqueness,
  monotonicity and continuity of $v^*$, and existence of an optimal stopping policy.
- `Papers.arxiv_2411_11062.FirmEntryModel.lifetimeValue_ae_eq_valueFunction_of_eq_at_cont`:
  almost-everywhere optimality from pointwise optimality at a continuation state
  ($\sigma(x) = 0$).
- `Papers.arxiv_2411_11062.eq_of_monotone_le_continuous_ae_eq`: everywhere equality of an
  increasing function dominated by and almost everywhere equal to a continuous function.
- `Papers.arxiv_2411_11062.FirmEntryModel.isOptimalPolicy_of_monotone_lifetimeValue_eq_at_cont`,
  `Papers.arxiv_2411_11062.FirmEntryModel.isOptimalPolicy_of_invariantMonotone_eq_at_cont`:
  local-to-global optimality for stopping policies attaining $v^*(x)$ at a continuation state.
- `Papers.arxiv_2411_11062.firmEntryCounterexampleModel`: standard Gaussian IID firm-entry model
  witnessing both compiled-source discrepancies and joint non-vacuity of the repaired theorems.

## Source correspondence

Corresponds to `opt.tex` (`arXiv:2411.11062v2`), Section 5.3:
- Equation `\label{eq:fbe}`: `Papers.arxiv_2411_11062.FirmEntryModel.bellmanOp`.
- Equation `\label{eq:tsd}`: `Papers.arxiv_2411_11062.FirmEntryModel.policyOp`.
- Lemma `\label{l:tsi}`: `Papers.arxiv_2411_11062.FirmEntryModel.isGloballyStable_policyOp`.
- Theorem `\label{t:ost}`: `Papers.arxiv_2411_11062.FirmEntryModel.firmEntry_optimality`,
  `Papers.arxiv_2411_11062.FirmEntryModel.bellmanOp_unique_fixedPoint`,
  `Papers.arxiv_2411_11062.FirmEntryModel.monotone_and_continuous_valueFunction`,
  `Papers.arxiv_2411_11062.FirmEntryModel.exists_optimalPolicy`.
- Lemma `\label{l:vmx}`:
  `Papers.arxiv_2411_11062.FirmEntryModel.lifetimeValue_ae_eq_valueFunction_of_eq_at_cont`.
- Lemma `\label{l:cnc}`: `Papers.arxiv_2411_11062.eq_of_monotone_le_continuous_ae_eq`.
- Theorem `\label{t:oslbk}`:
  `Papers.arxiv_2411_11062.FirmEntryModel.isOptimalPolicy_of_monotone_lifetimeValue_eq_at_cont`,
  `Papers.arxiv_2411_11062.FirmEntryModel.isOptimalPolicy_of_invariantMonotone_eq_at_cont`.

## Formalization Notes

Two genuine mathematical discrepancies in Section 5.3 of `arXiv:2411.11062v2` are documented via
compiling counterexamples on `Papers.arxiv_2411_11062.firmEntryCounterexampleModel` (where
$Q(x, \cdot) = \mathcal{N}(0, 1)$, $\beta \equiv 1/2$, $c = 0$, and
$\pi(x) = \max(-1, \min(1, x))$ satisfy all standing assumptions of Section 5.3) and repaired:
1. **Policy class $\Sigma_{\mathrm{inv}}$ vs. all Borel measurable policies in Theorem
   `\label{t:ost}`**:
   Defining $\Sigma$ as the set of policies $\sigma$ for which $T_\sigma(ib\mathbb{R}) \subseteq
   ib\mathbb{R}$ restricts $\Sigma$ on `firmEntryCounterexampleModel` to the two constant
   policies $\sigma \equiv 0$ and $\sigma \equiv 1$ (since $ib\mathbb{R}$ contains arbitrarily
   large positive and negative constants while $\pi$ is bounded). Consequently,
   $v^*_{\mathrm{inv}}(x) = \sup_{\sigma \in \Sigma_{\mathrm{inv}}} v_\sigma(x) =
   \max(0, \pi(x))$ fails to solve the Bellman equation
   (`bellmanOp_valueFunctionInv_ne_counterexample`) and admits no optimal policy in
   $\Sigma_{\mathrm{inv}}$ (`not_exists_optimalPolicy_inv_counterexample`). Taking the supremum
   over all Borel measurable policies $\sigma : \mathbb{R} \to \{0, 1\}$ (`FirmEntryPolicy`, which
   is exact for $T_\sigma : b\mathbb{R} \to b\mathbb{R}$ since $1 - \sigma(x) =
   ((T_\sigma \mathbf{1})(x) - (T_\sigma 0)(x)) / \beta(x)$) restores all three parts of
   Theorem `\label{t:ost}`.
2. **Continuation-state requirement $\sigma(x) = 0$ in Lemma `\label{l:vmx}` and Theorem
   `\label{t:oslbk}`**:
   In the proof of Lemma `\label{l:vmx}`, $(T_\sigma v_\sigma)(x) = (T_\sigma v^*)(x)$ expands to
   $\sigma(x)\pi(x) + (1 - \sigma(x))[-c + (Kv_\sigma)(x)] = \sigma(x)\pi(x) +
   (1 - \sigma(x))[-c + (Kv^*)(x)]$, which cancels to $(Kv_\sigma)(x) = (Kv^*)(x)$ only when
   $1 - \sigma(x) \ne 0$, i.e., $\sigma(x) = 0$. On `firmEntryCounterexampleModel`, the policy
   $\sigma \equiv 1$ belongs to $\Sigma_{\mathrm{inv}}$, has increasing lifetime value
   $v_\sigma = \pi$, and satisfies $v_\sigma(1) = 1 = v^*(1)$, yet
   $v_\sigma(z) < 0 \le v^*(z)$ for all $z < 0$, refuting both unguarded Lemma `\label{l:vmx}`
   (`not_lifetimeValue_ae_eq_alwaysEnter_counterexample`) and unguarded Theorem `\label{t:oslbk}`
   (`not_isOptimalPolicy_alwaysEnter_counterexample`). Requiring $v_\sigma(x) = v^*(x)$ at a
   continuation state ($\sigma(x) = 0$) repairs both results cleanly, with joint non-vacuity
   verified on non-constant optimal threshold policies
   (`exists_nonconstant_witness_counterexample`) and on $\Sigma_{\mathrm{inv}}$
   (`exists_invariantMonotone_witness`).
-/

public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11062

section GlobalStability

/-- An operator $S$ on $b\mathsf{X}$ is globally stable when $S$ admits a fixed point
$\bar v \in b\mathsf{X}$ that is unique among all fixed points of $S$ and attracts the iterates
$S^n v \to \bar v$ in the supremum norm for every $v \in b\mathsf{X}$. -/
@[expose] def IsGloballyStable {X : Type*} [MeasurableSpace X]
    (S : BoundedMeasurable X → BoundedMeasurable X) : Prop :=
  ∃ vBar : BoundedMeasurable X, Function.IsFixedPt S vBar ∧
    (∀ w : BoundedMeasurable X, Function.IsFixedPt S w → w = vBar) ∧
    ∀ v : BoundedMeasurable X, Tendsto (fun n ↦ S^[n] v) atTop (𝓝 vBar)

@[simp, grind =]
lemma isGloballyStable_iff {X : Type*} [MeasurableSpace X]
    {S : BoundedMeasurable X → BoundedMeasurable X} :
    IsGloballyStable S ↔
      ∃ vBar : BoundedMeasurable X, Function.IsFixedPt S vBar ∧
        (∀ w : BoundedMeasurable X, Function.IsFixedPt S w → w = vBar) ∧
        ∀ v : BoundedMeasurable X, Tendsto (fun n ↦ S^[n] v) atTop (𝓝 vBar) :=
  Iff.rfl

/-- For a bounded linear operator $K$ on a real Banach space, the spectral radius of its
complexification $K_{\mathbb{C}}$ coincides with its Gelfand spectral radius
$\lim_{n \to \infty} \|K^n\|^{1/n}$. -/
theorem spectralRadius_complexify_eq_gelfandRadius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (K : E →L[ℝ] E) :
    spectralRadius ℂ K.complexify = ENNReal.ofReal (gelfandRadius K) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  congr 1
  refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
  rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.norm_complexify]

@[simp]
theorem spectralRadius_complexify_lt_one_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (K : E →L[ℝ] E) :
    spectralRadius ℂ K.complexify < 1 ↔ gelfandRadius K < 1 := by
  rw [spectralRadius_complexify_eq_gelfandRadius, ENNReal.ofReal_lt_one]

private lemma exists_norm_pow_lt_one_of_spectralRadius_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : E →L[ℝ] E}
    (hK : spectralRadius ℂ K.complexify < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ‖K ^ N‖ < 1 := by
  have hgr : gelfandRadius K < 1 := (spectralRadius_complexify_lt_one_iff K).mp hK
  have hgr0 : 0 ≤ gelfandRadius K := gelfandRadius_nonneg K
  let r : ℝ := (gelfandRadius K + 1) / 2
  have hr_gt : gelfandRadius K < r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt K hr_gt
  have htend : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  rw [mul_zero] at htend
  have hev : ∀ᶠ n : ℕ in atTop, C * r ^ n < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨max N₀ 1, le_max_right N₀ 1, ?_⟩
  exact (hC (max N₀ 1)).trans_lt (hN₀ (max N₀ 1) (le_max_left N₀ 1))

private lemma isGloballyStable_of_contractingWith_iterate {X : Type*} [MeasurableSpace X]
    {S : BoundedMeasurable X → BoundedMeasurable X} {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0}
    (hContr : ContractingWith q (S^[N])) :
    IsGloballyStable S := by
  let vBar : BoundedMeasurable X := hContr.fixedPoint (S^[N])
  refine ⟨vBar, hContr.isFixedPt_fixedPoint_iterate, ?_, ?_⟩
  · intro w hw
    exact hContr.fixedPoint_unique (hw.iterate N)
  · intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hN0 : 0 < N := by omega
    have hrem : ∀ r : Fin N, ∃ M : ℕ, ∀ m ≥ M,
        dist (S^[N * m + r.1] v) vBar < ε := fun r ↦ by
      have ht := Metric.tendsto_atTop.mp (hContr.tendsto_iterate_fixedPoint (S^[r.1] v)) ε hε
      obtain ⟨M, hM⟩ := ht
      refine ⟨M, fun m hm ↦ ?_⟩
      have heq : (S^[N])^[m] (S^[r.1] v) = S^[N * m + r.1] v := by
        rw [← Function.iterate_mul, ← Function.iterate_add_apply]
      simpa [vBar, heq] using hM m hm
    choose M hM using hrem
    let Q : ℕ := Finset.univ.sup M
    refine ⟨N * Q, fun n hn ↦ ?_⟩
    let r : Fin N := ⟨n % N, Nat.mod_lt n hN0⟩
    have hq : Q ≤ n / N := (Nat.le_div_iff_mul_le hN0).mpr (by simpa [mul_comm] using hn)
    have hMr : M r ≤ n / N := (Finset.le_sup (Finset.mem_univ r)).trans hq
    have hdist := hM r (n / N) hMr
    have hdiv : N * (n / N) + r.1 = n := Nat.div_add_mod n N
    simpa [hdiv] using hdist

private lemma posCLM_mono {X : Type*} [MeasurableSpace X]
    {K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X} (hK : IsPositiveCLM K)
    {f g : BoundedMeasurable X} (hfg : f ≤ g) :
    K f ≤ K g := by
  have hsub : 0 ≤ g - f := fun x ↦ sub_nonneg.mpr (hfg x)
  have hKsub : 0 ≤ K (g - f) := hK hsub
  intro x
  have hx := hKsub x
  rw [map_sub, BoundedMeasurable.sub_apply] at hx
  exact sub_nonneg.mp hx

/-- Any operator $S$ on $b\mathsf{X}$ satisfying $|S v - S w| \le K |v - w|$ for a positive
continuous linear operator $K$ with complexified spectral radius strictly less than $1$ admits a
contracting iterate $S^N$ ($N \ge 1$) and is globally stable on $b\mathsf{X}$. -/
theorem isGloballyStable_of_abs_sub_le_posCLM {X : Type*} [MeasurableSpace X]
    (K : BoundedMeasurable X →L[ℝ] BoundedMeasurable X) (hK_pos : IsPositiveCLM K)
    (hK_rad : spectralRadius ℂ K.complexify < 1)
    (S : BoundedMeasurable X → BoundedMeasurable X)
    (hS : ∀ v w : BoundedMeasurable X, (S v - S w).abs ≤ K (v - w).abs) :
    IsGloballyStable S := by
  have hiter : ∀ n : ℕ, ∀ v w : BoundedMeasurable X,
      (S^[n] v - S^[n] w).abs ≤ (K ^ n) (v - w).abs := by
    intro n
    induction n with
    | zero =>
      intro v w
      simp
    | succ n ih =>
      intro v w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      exact (hS (S^[n] v) (S^[n] w)).trans (posCLM_mono hK_pos (ih v w))
  obtain ⟨N, hN1, hKN⟩ := exists_norm_pow_lt_one_of_spectralRadius_lt_one hK_rad
  let q : ℝ≥0 := ⟨‖K ^ N‖, norm_nonneg _⟩
  have hq : q < 1 := by exact_mod_cast hKN
  have hLip : LipschitzWith q (S^[N]) := by
    refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← BoundedMeasurable.norm_abs (S^[N] v - S^[N] w)]
    calc ‖(S^[N] v - S^[N] w).abs‖
        ≤ ‖(K ^ N) (v - w).abs‖ :=
          BoundedMeasurable.norm_mono (BoundedMeasurable.abs_nonneg _) (hiter N v w)
      _ ≤ ‖K ^ N‖ * ‖(v - w).abs‖ := (K ^ N).le_opNorm (v - w).abs
      _ = q * ‖v - w‖ := by rw [BoundedMeasurable.norm_abs]; rfl
  exact isGloballyStable_of_contractingWith_iterate hN1 ⟨hq, hLip⟩

private lemma tendsto_apply_of_tendsto {X : Type*} [MeasurableSpace X]
    {u : ℕ → BoundedMeasurable X} {f : BoundedMeasurable X}
    (hu : Tendsto u atTop (𝓝 f)) (x : X) :
    Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) :=
  (BoundedMeasurable.pointEval x).continuous.tendsto f |>.comp hu

/-- Pointwise order preservation on $b\mathbb{R}$: the subset $ib\mathbb{R}$ of increasing
functions is closed in $b\mathbb{R}$ under the supremum norm. -/
theorem isClosed_monotone_boundedMeasurable :
    IsClosed {f : BoundedMeasurable ℝ | Monotone (f : ℝ → ℝ)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim x y hxy
  exact le_of_tendsto_of_tendsto (tendsto_apply_of_tendsto hlim x)
    (tendsto_apply_of_tendsto hlim y) (Filter.Eventually.of_forall fun n ↦ hu n hxy)

/-- The subset $cb\mathbb{R}$ of continuous functions in $b\mathbb{R}$ coincides with the range of
`BoundedMeasurable.ofContinuous` and is therefore closed in $b\mathbb{R}$. -/
theorem isClosed_continuous_boundedMeasurable :
    IsClosed {f : BoundedMeasurable ℝ | Continuous (f : ℝ → ℝ)} := by
  have heq : {f : BoundedMeasurable ℝ | Continuous (f : ℝ → ℝ)} =
      Set.range (BoundedMeasurable.ofContinuous : (ℝ →ᵇ ℝ) → BoundedMeasurable ℝ) := by
    ext f
    constructor
    · intro hf
      refine ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (‖f‖ + ‖f‖) fun x y ↦ ?_, ?_⟩
      · calc dist (f x) (f y) = |f x - f y| := Real.dist_eq (f x) (f y)
          _ ≤ |f x| + |f y| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.abs_apply_le_norm x) (f.abs_apply_le_norm y)
      · ext x; rfl
    · rintro ⟨g, rfl⟩
      exact g.continuous
  rw [heq]
  exact BoundedMeasurable.isClosed_range_ofContinuous

end GlobalStability

section DiscountOperator

/-- The state-dependent discount operator $(Kf)(x) = \beta(x) \int f(x')\,Q(x, \mathrm{d}x')$
acting on $b\mathsf{X}$. -/
@[expose] def discountOp {X : Type*} [MeasurableSpace X] (Q : Kernel X X) [IsMarkovKernel Q]
    (β : BoundedMeasurable X) : BoundedMeasurable X →L[ℝ] BoundedMeasurable X :=
  LinearMap.mkContinuous
    { toFun := fun f : BoundedMeasurable X ↦
        BoundedMeasurable.ofBound (fun x ↦ β x * markovOp Q f x)
          (β.measurable.mul (markovOp Q f).measurable) (‖β‖ * ‖f‖) fun x ↦ by
            rw [abs_mul]
            exact mul_le_mul (β.abs_apply_le_norm x)
              (((markovOp Q f).abs_apply_le_norm x).trans (norm_markovOp_le Q f))
              (abs_nonneg _) (norm_nonneg β)
      map_add' := fun f g ↦ by
        ext x
        simp [BoundedMeasurable.ofBound_apply, mul_add]
      map_smul' := fun r f ↦ by
        ext x
        simp [BoundedMeasurable.ofBound_apply, mul_left_comm] }
    ‖β‖
    fun f ↦ BoundedMeasurable.norm_le_of_forall_abs_le
      (mul_nonneg (norm_nonneg β) (norm_nonneg f)) fun x ↦ by
        change |β x * markovOp Q f x| ≤ ‖β‖ * ‖f‖
        rw [abs_mul]
        exact mul_le_mul (β.abs_apply_le_norm x)
          (((markovOp Q f).abs_apply_le_norm x).trans (norm_markovOp_le Q f))
          (abs_nonneg _) (norm_nonneg β)

@[simp, grind =]
lemma discountOp_apply {X : Type*} [MeasurableSpace X] (Q : Kernel X X) [IsMarkovKernel Q]
    (β f : BoundedMeasurable X) (x : X) :
    discountOp Q β f x = β x * ∫ x', f x' ∂Q x :=
  rfl

lemma norm_discountOp_le {X : Type*} [MeasurableSpace X] (Q : Kernel X X) [IsMarkovKernel Q]
    (β : BoundedMeasurable X) :
    ‖discountOp Q β‖ ≤ ‖β‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg β) _

lemma isPositiveCLM_discountOp {X : Type*} [MeasurableSpace X] (Q : Kernel X X)
    [IsMarkovKernel Q] {β : BoundedMeasurable X} (hβ : ∀ x : X, 0 ≤ β x) :
    IsPositiveCLM (discountOp Q β) :=
  fun _ hf x ↦ mul_nonneg (hβ x) (markovOp_nonneg Q hf x)

lemma abs_discountOp_le {X : Type*} [MeasurableSpace X] (Q : Kernel X X) [IsMarkovKernel Q]
    {β : BoundedMeasurable X} (hβ : ∀ x : X, 0 ≤ β x) (f : BoundedMeasurable X) :
    (discountOp Q β f).abs ≤ discountOp Q β f.abs := by
  intro x
  rw [BoundedMeasurable.abs_apply, discountOp_apply, discountOp_apply, abs_mul,
    abs_of_nonneg (hβ x)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (f := f)) (hβ x)

end DiscountOperator

section ModelAndPolicies

/-- Optimal stopping model for firm entry with state-dependent discounting on $\mathbb{R}$,
packaging a Markov transition kernel $Q$ with full Lebesgue support, a strictly positive bounded
measurable discount factor $\beta$, a continuation cost $c \in \mathbb{R}$, and a bounded
increasing continuous profit function $\pi$, such that the discount operator $K$ preserves
$ib\mathbb{R}$ and $icb\mathbb{R}$ and has complexified spectral radius strictly below $1$. -/
structure FirmEntryModel where
  /-- Markov transition kernel $Q(x, \mathrm{d}x')$ on $\mathbb{R}$. -/
  Q : Kernel ℝ ℝ
  /-- Markov property of the transition kernel $Q$. -/
  hQ_markov : IsMarkovKernel Q
  /-- Full Lebesgue support: $Q(x, B) > 0$ for every Borel set $B \subseteq \mathbb{R}$ of
  positive Lebesgue measure. -/
  hQ_fullSupport : ∀ x : ℝ, ∀ B : Set ℝ, MeasurableSet B → 0 < volume B → 0 < Q x B
  /-- State-dependent discount factor $\beta \in b\mathbb{R}$. -/
  β : BoundedMeasurable ℝ
  /-- Strict positivity $\beta(x) > 0$ at every state $x \in \mathbb{R}$. -/
  hβ_pos : ∀ x : ℝ, 0 < β x
  /-- Per-period continuation cost $c \in \mathbb{R}$. -/
  c : ℝ
  /-- One-off entry profit function $\pi \in b\mathbb{R}$. -/
  π : BoundedMeasurable ℝ
  /-- Monotonicity of the entry profit function $\pi$. -/
  hπ_mono : Monotone (π : ℝ → ℝ)
  /-- Continuity of the entry profit function $\pi$. -/
  hπ_cont : Continuous (π : ℝ → ℝ)
  /-- Invariance of $ib\mathbb{R}$ under the discount operator $K$. -/
  hK_mono :
    let _ : IsMarkovKernel Q := hQ_markov
    ∀ f : BoundedMeasurable ℝ, Monotone (f : ℝ → ℝ) → Monotone (discountOp Q β f : ℝ → ℝ)
  /-- Invariance of $icb\mathbb{R}$ under the discount operator $K$. -/
  hK_cont :
    let _ : IsMarkovKernel Q := hQ_markov
    ∀ f : BoundedMeasurable ℝ, Monotone (f : ℝ → ℝ) → Continuous (f : ℝ → ℝ) →
      Continuous (discountOp Q β f : ℝ → ℝ)
  /-- Spectral radius condition $r(K) < 1$ on the discount operator $K$. -/
  hK_spectralRadius :
    let _ : IsMarkovKernel Q := hQ_markov
    spectralRadius ℂ (discountOp Q β).complexify < 1

/-- A Borel measurable stopping policy $\sigma : \mathbb{R} \to \{0, 1\}$, where $\sigma(x) = 1$
indicates stopping (entering the market) and $\sigma(x) = 0$ indicates continuing (waiting). -/
structure FirmEntryPolicy where
  /-- Underlying policy map $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Borel measurability of $\sigma$ (equivalent to $T_\sigma$ mapping $b\mathbb{R}$ into
  $b\mathbb{R}$). -/
  measurable' : Measurable toFun
  /-- Binary stopping decision $\sigma(x) \in \{0, 1\}$ for every $x \in \mathbb{R}$. -/
  mem_zero_one : ∀ x : ℝ, toFun x = 0 ∨ toFun x = 1

namespace FirmEntryPolicy

instance instCoeFun : CoeFun FirmEntryPolicy (fun _ ↦ ℝ → ℝ) where
  coe σ := σ.toFun

@[ext]
theorem ext {σ₁ σ₂ : FirmEntryPolicy} (h : ∀ x : ℝ, σ₁ x = σ₂ x) : σ₁ = σ₂ := by
  cases σ₁
  cases σ₂
  congr
  exact funext h

/-- Every `FirmEntryPolicy` is Borel measurable. -/
lemma measurable (σ : FirmEntryPolicy) : Measurable (σ : ℝ → ℝ) := σ.measurable'

lemma nonneg (σ : FirmEntryPolicy) (x : ℝ) : 0 ≤ σ x := by
  rcases σ.mem_zero_one x with h | h <;> linarith

lemma le_one (σ : FirmEntryPolicy) (x : ℝ) : σ x ≤ 1 := by
  rcases σ.mem_zero_one x with h | h <;> linarith

lemma abs_le_one (σ : FirmEntryPolicy) (x : ℝ) : |σ x| ≤ 1 :=
  abs_le.mpr ⟨( by linarith [σ.nonneg x] ), σ.le_one x⟩

lemma one_sub_nonneg (σ : FirmEntryPolicy) (x : ℝ) : 0 ≤ 1 - σ x :=
  sub_nonneg.mpr (σ.le_one x)

lemma one_sub_le_one (σ : FirmEntryPolicy) (x : ℝ) : 1 - σ x ≤ 1 := by
  linarith [σ.nonneg x]

lemma abs_one_sub_le_one (σ : FirmEntryPolicy) (x : ℝ) : |1 - σ x| ≤ 1 := by
  rw [abs_of_nonneg (σ.one_sub_nonneg x)]
  exact σ.one_sub_le_one x

/-- The constant policy $\sigma \equiv 0$ that never enters the market. -/
@[expose] def neverEnter : FirmEntryPolicy where
  toFun _ := 0
  measurable' := measurable_const
  mem_zero_one _ := Or.inl rfl

@[simp, grind =]
lemma neverEnter_apply (x : ℝ) : neverEnter x = 0 := rfl

/-- The constant policy $\sigma \equiv 1$ that enters the market immediately at every state. -/
@[expose] def alwaysEnter : FirmEntryPolicy where
  toFun _ := 1
  measurable' := measurable_const
  mem_zero_one _ := Or.inr rfl

@[simp, grind =]
lemma alwaysEnter_apply (x : ℝ) : alwaysEnter x = 1 := rfl

instance instInhabited : Inhabited FirmEntryPolicy := ⟨neverEnter⟩

/-- Indicator stopping policy associated with a Borel measurable stopping region $S \subseteq
\mathbb{R}$. -/
@[expose] def ofSet (S : Set ℝ) (hS : MeasurableSet S) : FirmEntryPolicy where
  toFun := S.indicator 1
  measurable' := measurable_const.indicator hS
  mem_zero_one x := by by_cases hx : x ∈ S <;> simp [hx]

@[simp, grind =]
lemma ofSet_apply (S : Set ℝ) (hS : MeasurableSet S) (x : ℝ) :
    ofSet S hS x = S.indicator 1 x :=
  rfl

end FirmEntryPolicy

namespace FirmEntryModel

/-- The model's state-dependent discount operator $(Kf)(x) = \beta(x) \int f(x')\,Q(x,
\mathrm{d}x')$ on $b\mathbb{R}$. -/
@[expose] def discountOp (M : FirmEntryModel) : BoundedMeasurable ℝ →L[ℝ] BoundedMeasurable ℝ :=
  let _ : IsMarkovKernel M.Q := M.hQ_markov
  Papers.arxiv_2411_11062.discountOp M.Q M.β

lemma discountOp_def (M : FirmEntryModel) :
    M.discountOp =
      (let _ : IsMarkovKernel M.Q := M.hQ_markov
      Papers.arxiv_2411_11062.discountOp M.Q M.β) :=
  rfl

@[simp, grind =]
lemma discountOp_apply (M : FirmEntryModel) (f : BoundedMeasurable ℝ) (x : ℝ) :
    M.discountOp f x = M.β x * ∫ x', f x' ∂M.Q x :=
  rfl

lemma isPositiveCLM_discountOp (M : FirmEntryModel) : IsPositiveCLM M.discountOp := by
  let _ : IsMarkovKernel M.Q := M.hQ_markov
  exact Papers.arxiv_2411_11062.isPositiveCLM_discountOp M.Q fun x ↦ (M.hβ_pos x).le

lemma discountOp_mono (M : FirmEntryModel) {f g : BoundedMeasurable ℝ} (hfg : f ≤ g) :
    M.discountOp f ≤ M.discountOp g :=
  posCLM_mono M.isPositiveCLM_discountOp hfg

lemma abs_discountOp_le (M : FirmEntryModel) (f : BoundedMeasurable ℝ) :
    (M.discountOp f).abs ≤ M.discountOp f.abs := by
  let _ : IsMarkovKernel M.Q := M.hQ_markov
  exact Papers.arxiv_2411_11062.abs_discountOp_le M.Q (fun x ↦ (M.hβ_pos x).le) f

/-- Policy evaluation operator $(T_\sigma v)(x) = \sigma(x)\pi(x) + (1 - \sigma(x))[-c + (Kv)(x)]$
on $b\mathbb{R}$. -/
@[expose] def policyOp (M : FirmEntryModel) (σ : FirmEntryPolicy) (v : BoundedMeasurable ℝ) :
    BoundedMeasurable ℝ :=
  BoundedMeasurable.ofBound
    (fun x ↦ σ x * M.π x + (1 - σ x) * (-M.c + M.discountOp v x))
    ((σ.measurable.mul M.π.measurable).add
      ((measurable_const.sub σ.measurable).mul
        (measurable_const.add (M.discountOp v).measurable)))
    (‖M.π‖ + (|M.c| + ‖M.discountOp v‖))
    fun x ↦ by
      calc |σ x * M.π x + (1 - σ x) * (-M.c + M.discountOp v x)|
          ≤ |σ x * M.π x| + |(1 - σ x) * (-M.c + M.discountOp v x)| := abs_add_le _ _
        _ = |σ x| * |M.π x| + |1 - σ x| * |-M.c + M.discountOp v x| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ‖M.π‖ + 1 * (|M.c| + ‖M.discountOp v‖) := by
          refine add_le_add
            (mul_le_mul (σ.abs_le_one x) (M.π.abs_apply_le_norm x) (abs_nonneg _) zero_le_one)
            (mul_le_mul (σ.abs_one_sub_le_one x) ?_ (abs_nonneg _) zero_le_one)
          calc |-M.c + M.discountOp v x|
              ≤ |-M.c| + |M.discountOp v x| := abs_add_le _ _
            _ ≤ |M.c| + ‖M.discountOp v‖ := by
              rw [abs_neg]
              exact add_le_add le_rfl ((M.discountOp v).abs_apply_le_norm x)
        _ = ‖M.π‖ + (|M.c| + ‖M.discountOp v‖) := by ring

@[simp, grind =]
lemma policyOp_apply (M : FirmEntryModel) (σ : FirmEntryPolicy) (v : BoundedMeasurable ℝ)
    (x : ℝ) :
    M.policyOp σ v x = σ x * M.π x + (1 - σ x) * (-M.c + M.discountOp v x) :=
  rfl

lemma policyOp_mono (M : FirmEntryModel) (σ : FirmEntryPolicy) {v w : BoundedMeasurable ℝ}
    (hvw : v ≤ w) :
    M.policyOp σ v ≤ M.policyOp σ w := by
  intro x
  simp only [policyOp_apply]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (σ.one_sub_nonneg x))
  exact add_le_add le_rfl (M.discountOp_mono hvw x)

lemma abs_policyOp_sub_le (M : FirmEntryModel) (σ : FirmEntryPolicy)
    (v w : BoundedMeasurable ℝ) :
    (M.policyOp σ v - M.policyOp σ w).abs ≤ M.discountOp (v - w).abs := by
  intro x
  have hdiff : M.policyOp σ v x - M.policyOp σ w x =
      (1 - σ x) * M.discountOp (v - w) x := by
    simp only [policyOp_apply, map_sub, BoundedMeasurable.sub_apply]
    ring
  calc |(M.policyOp σ v - M.policyOp σ w) x|
      = |(1 - σ x) * M.discountOp (v - w) x| := by
        rw [BoundedMeasurable.sub_apply, hdiff]
    _ = |1 - σ x| * |M.discountOp (v - w) x| := abs_mul _ _
    _ ≤ 1 * |M.discountOp (v - w) x| :=
      mul_le_mul_of_nonneg_right (σ.abs_one_sub_le_one x) (abs_nonneg _)
    _ = |(M.discountOp (v - w)) x| := one_mul _
    _ ≤ M.discountOp (v - w).abs x := M.abs_discountOp_le (v - w) x

/-- Global stability of the policy operator $T_\sigma$ on $b\mathbb{R}$ for every Borel measurable
stopping policy $\sigma$. -/
theorem isGloballyStable_policyOp (M : FirmEntryModel) (σ : FirmEntryPolicy) :
    IsGloballyStable (M.policyOp σ) :=
  isGloballyStable_of_abs_sub_le_posCLM M.discountOp M.isPositiveCLM_discountOp
    M.hK_spectralRadius (M.policyOp σ) (M.abs_policyOp_sub_le σ)

/-- The lifetime value $v_\sigma \in b\mathbb{R}$ of a stopping policy $\sigma$, defined as the
unique fixed point of $T_\sigma$ on $b\mathbb{R}$. -/
def lifetimeValue (M : FirmEntryModel) (σ : FirmEntryPolicy) : BoundedMeasurable ℝ :=
  (M.isGloballyStable_policyOp σ).choose

@[simp]
theorem policyOp_lifetimeValue (M : FirmEntryModel) (σ : FirmEntryPolicy) :
    M.policyOp σ (M.lifetimeValue σ) = M.lifetimeValue σ :=
  (M.isGloballyStable_policyOp σ).choose_spec.1

theorem eq_lifetimeValue_of_fixedPt (M : FirmEntryModel) (σ : FirmEntryPolicy)
    {w : BoundedMeasurable ℝ} (hw : M.policyOp σ w = w) :
    w = M.lifetimeValue σ :=
  (M.isGloballyStable_policyOp σ).choose_spec.2.1 w hw

theorem tendsto_policyOp_iterate (M : FirmEntryModel) (σ : FirmEntryPolicy)
    (v : BoundedMeasurable ℝ) :
    Tendsto (fun n ↦ (M.policyOp σ)^[n] v) atTop (𝓝 (M.lifetimeValue σ)) :=
  (M.isGloballyStable_policyOp σ).choose_spec.2.2 v

theorem lifetimeValue_le_of_policyOp_le (M : FirmEntryModel) (σ : FirmEntryPolicy)
    {w : BoundedMeasurable ℝ} (hw : M.policyOp σ w ≤ w) :
    M.lifetimeValue σ ≤ w := by
  have hiter : ∀ n : ℕ, (M.policyOp σ)^[n] w ≤ w := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (M.policyOp_mono σ ih).trans hw
  intro x
  exact le_of_tendsto (tendsto_apply_of_tendsto (M.tendsto_policyOp_iterate σ w) x)
    (Filter.Eventually.of_forall fun n ↦ hiter n x)

/-- Predicate identifying policies $\sigma$ whose operator $T_\sigma$ maps $ib\mathbb{R}$ into
$ib\mathbb{R}$. -/
def IsInvariantMonotonePolicy (M : FirmEntryModel) (σ : FirmEntryPolicy) : Prop :=
  ∀ v : BoundedMeasurable ℝ, Monotone (v : ℝ → ℝ) → Monotone (M.policyOp σ v : ℝ → ℝ)

@[simp, grind =]
lemma isInvariantMonotonePolicy_iff (M : FirmEntryModel) (σ : FirmEntryPolicy) :
    M.IsInvariantMonotonePolicy σ ↔
      ∀ v : BoundedMeasurable ℝ, Monotone (v : ℝ → ℝ) → Monotone (M.policyOp σ v : ℝ → ℝ) :=
  Iff.rfl

lemma isInvariantMonotonePolicy_neverEnter (M : FirmEntryModel) :
    M.IsInvariantMonotonePolicy FirmEntryPolicy.neverEnter := by
  intro v hv x y hxy
  simp only [policyOp_apply, FirmEntryPolicy.neverEnter_apply, zero_mul, sub_zero, one_mul,
    zero_add]
  exact add_le_add le_rfl (M.hK_mono v hv hxy)

lemma isInvariantMonotonePolicy_alwaysEnter (M : FirmEntryModel) :
    M.IsInvariantMonotonePolicy FirmEntryPolicy.alwaysEnter := by
  intro _ _ x y hxy
  simp only [policyOp_apply, FirmEntryPolicy.alwaysEnter_apply, one_mul, sub_self, zero_mul,
    add_zero]
  exact M.hπ_mono hxy

/-- If $T_\sigma$ preserves $ib\mathbb{R}$, then its unique fixed point $v_\sigma$ belongs to
$ib\mathbb{R}$ and is therefore increasing. -/
theorem monotone_lifetimeValue_of_invariantMonotone (M : FirmEntryModel)
    {σ : FirmEntryPolicy} (hσ : M.IsInvariantMonotonePolicy σ) :
    Monotone (M.lifetimeValue σ : ℝ → ℝ) := by
  have hiter : ∀ n : ℕ, (M.policyOp σ)^[n] 0 ∈
      {f : BoundedMeasurable ℝ | Monotone (f : ℝ → ℝ)} := by
    intro n
    induction n with
    | zero => exact monotone_const
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hσ _ ih
  exact isClosed_monotone_boundedMeasurable.mem_of_tendsto
    (M.tendsto_policyOp_iterate σ 0) (Filter.Eventually.of_forall hiter)

/-- The Bellman operator $(Tv)(x) = \max\{\pi(x), -c + (Kv)(x)\}$ on $b\mathbb{R}$. -/
@[expose] def bellmanOp (M : FirmEntryModel) (v : BoundedMeasurable ℝ) : BoundedMeasurable ℝ :=
  M.π.max (BoundedMeasurable.const (-M.c) + M.discountOp v)

lemma bellmanOp_def (M : FirmEntryModel) :
    M.bellmanOp = fun v ↦ M.π.max (BoundedMeasurable.const (-M.c) + M.discountOp v) :=
  rfl

@[simp, grind =]
lemma bellmanOp_apply (M : FirmEntryModel) (v : BoundedMeasurable ℝ) (x : ℝ) :
    M.bellmanOp v x = max (M.π x) (-M.c + M.discountOp v x) :=
  rfl

lemma policyOp_le_bellmanOp (M : FirmEntryModel) (σ : FirmEntryPolicy)
    (v : BoundedMeasurable ℝ) :
    M.policyOp σ v ≤ M.bellmanOp v := by
  intro x
  simp only [policyOp_apply, bellmanOp_apply]
  rcases σ.mem_zero_one x with hx | hx
  · rw [hx, zero_mul, sub_zero, one_mul, zero_add]
    exact le_max_right _ _
  · rw [hx, one_mul, sub_self, zero_mul, add_zero]
    exact le_max_left _ _

private lemma abs_max_left_sub_max_left_le (a b₁ b₂ : ℝ) :
    |max a b₁ - max a b₂| ≤ |b₁ - b₂| := by
  rcases le_total a b₁ with h1 | h1 <;> rcases le_total a b₂ with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h1),
      abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))]
    linarith
  · rw [max_eq_left h1, max_eq_right h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith
  · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
    exact abs_nonneg _

lemma abs_bellmanOp_sub_le (M : FirmEntryModel) (v w : BoundedMeasurable ℝ) :
    (M.bellmanOp v - M.bellmanOp w).abs ≤ M.discountOp (v - w).abs := by
  intro x
  rw [BoundedMeasurable.abs_apply, BoundedMeasurable.sub_apply, bellmanOp_apply, bellmanOp_apply]
  calc |max (M.π x) (-M.c + M.discountOp v x) - max (M.π x) (-M.c + M.discountOp w x)|
      ≤ |(-M.c + M.discountOp v x) - (-M.c + M.discountOp w x)| :=
        abs_max_left_sub_max_left_le _ _ _
    _ = |M.discountOp (v - w) x| := by
        have hsub : (-M.c + M.discountOp v x) - (-M.c + M.discountOp w x) =
            M.discountOp (v - w) x := by
          rw [map_sub, BoundedMeasurable.sub_apply]
          ring
        rw [hsub]
    _ ≤ M.discountOp (v - w).abs x := M.abs_discountOp_le (v - w) x

/-- Global stability of the Bellman operator $T$ on $b\mathbb{R}$. -/
theorem isGloballyStable_bellmanOp (M : FirmEntryModel) : IsGloballyStable M.bellmanOp :=
  isGloballyStable_of_abs_sub_le_posCLM M.discountOp M.isPositiveCLM_discountOp
    M.hK_spectralRadius M.bellmanOp M.abs_bellmanOp_sub_le

private def bellmanFixedPoint (M : FirmEntryModel) : BoundedMeasurable ℝ :=
  M.isGloballyStable_bellmanOp.choose

private lemma bellmanOp_bellmanFixedPoint (M : FirmEntryModel) :
    M.bellmanOp M.bellmanFixedPoint = M.bellmanFixedPoint :=
  M.isGloballyStable_bellmanOp.choose_spec.1

private lemma eq_bellmanFixedPoint_of_fixedPt (M : FirmEntryModel) {v : BoundedMeasurable ℝ}
    (hv : M.bellmanOp v = v) :
    v = M.bellmanFixedPoint :=
  M.isGloballyStable_bellmanOp.choose_spec.2.1 v hv

private lemma monotone_and_continuous_bellmanFixedPoint (M : FirmEntryModel) :
    Monotone (M.bellmanFixedPoint : ℝ → ℝ) ∧ Continuous (M.bellmanFixedPoint : ℝ → ℝ) := by
  let icb : Set (BoundedMeasurable ℝ) :=
    {f : BoundedMeasurable ℝ | Monotone (f : ℝ → ℝ)} ∩
      {f : BoundedMeasurable ℝ | Continuous (f : ℝ → ℝ)}
  have hicb_closed : IsClosed icb :=
    isClosed_monotone_boundedMeasurable.inter isClosed_continuous_boundedMeasurable
  have hinv : ∀ f ∈ icb, M.bellmanOp f ∈ icb := by
    rintro f ⟨hf_mono, hf_cont⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      simp only [bellmanOp_apply]
      exact max_le_max (M.hπ_mono hxy) (add_le_add le_rfl (M.hK_mono f hf_mono hxy))
    · have hcont : Continuous (fun x : ℝ ↦ max (M.π x) (-M.c + M.discountOp f x)) :=
        M.hπ_cont.max (continuous_const.add (M.hK_cont f hf_mono hf_cont))
      exact hcont
  have hiter : ∀ n : ℕ, M.bellmanOp^[n] 0 ∈ icb := by
    intro n
    induction n with
    | zero => exact ⟨monotone_const, continuous_const⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  exact hicb_closed.mem_of_tendsto (M.isGloballyStable_bellmanOp.choose_spec.2.2 0)
    (Filter.Eventually.of_forall hiter)

/-- Greedy stopping policy $\sigma_v(x) = \mathbf{1}_{\{\pi(x) \ge -c + (Kv)(x)\}}$ associated
with a candidate value function $v \in b\mathbb{R}$. -/
@[expose] def greedyPolicy (M : FirmEntryModel) (v : BoundedMeasurable ℝ) : FirmEntryPolicy :=
  FirmEntryPolicy.ofSet {x : ℝ | -M.c + M.discountOp v x ≤ M.π x}
    (measurableSet_le (measurable_const.add (M.discountOp v).measurable) M.π.measurable)

@[simp]
lemma policyOp_greedyPolicy (M : FirmEntryModel) (v : BoundedMeasurable ℝ) :
    M.policyOp (M.greedyPolicy v) v = M.bellmanOp v := by
  ext x
  simp only [greedyPolicy, policyOp_apply, bellmanOp_apply, FirmEntryPolicy.ofSet_apply]
  by_cases hx : -M.c + M.discountOp v x ≤ M.π x
  · have hmem : x ∈ {z : ℝ | -M.c + M.discountOp v z ≤ M.π z} := hx
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul, sub_self, zero_mul, add_zero,
      max_eq_left hx]
  · have hnmem : x ∉ {z : ℝ | -M.c + M.discountOp v z ≤ M.π z} := hx
    have hle : M.π x ≤ -M.c + M.discountOp v x := le_of_not_ge hx
    rw [Set.indicator_of_notMem hnmem, zero_mul, sub_zero, one_mul, zero_add, max_eq_right hle]

private lemma lifetimeValue_le_bellmanFixedPoint (M : FirmEntryModel) (σ : FirmEntryPolicy) :
    M.lifetimeValue σ ≤ M.bellmanFixedPoint := by
  refine M.lifetimeValue_le_of_policyOp_le σ ?_
  calc M.policyOp σ M.bellmanFixedPoint
      ≤ M.bellmanOp M.bellmanFixedPoint := M.policyOp_le_bellmanOp σ M.bellmanFixedPoint
    _ = M.bellmanFixedPoint := M.bellmanOp_bellmanFixedPoint

private lemma lifetimeValue_greedy_bellmanFixedPoint (M : FirmEntryModel) :
    M.lifetimeValue (M.greedyPolicy M.bellmanFixedPoint) = M.bellmanFixedPoint := by
  symm
  refine M.eq_lifetimeValue_of_fixedPt (M.greedyPolicy M.bellmanFixedPoint) ?_
  rw [M.policyOp_greedyPolicy, M.bellmanOp_bellmanFixedPoint]

/-- The value function $v^*(x) = \sup_\sigma v_\sigma(x)$ at state $x \in \mathbb{R}$, taken over
all Borel measurable stopping policies $\sigma$. -/
@[expose] def valueFunction (M : FirmEntryModel) (x : ℝ) : ℝ :=
  ⨆ σ : FirmEntryPolicy, M.lifetimeValue σ x

lemma valueFunction_def (M : FirmEntryModel) (x : ℝ) :
    M.valueFunction x = ⨆ σ : FirmEntryPolicy, M.lifetimeValue σ x :=
  rfl

lemma bddAbove_range_lifetimeValue_apply (M : FirmEntryModel) (x : ℝ) :
    BddAbove (Set.range fun σ : FirmEntryPolicy ↦ M.lifetimeValue σ x) :=
  ⟨M.bellmanFixedPoint x, by rintro _ ⟨σ, rfl⟩; exact M.lifetimeValue_le_bellmanFixedPoint σ x⟩

lemma lifetimeValue_le_valueFunction (M : FirmEntryModel) (σ : FirmEntryPolicy) (x : ℝ) :
    M.lifetimeValue σ x ≤ M.valueFunction x :=
  le_ciSup (M.bddAbove_range_lifetimeValue_apply x) σ

private lemma valueFunction_eq_bellmanFixedPoint_apply (M : FirmEntryModel) (x : ℝ) :
    M.valueFunction x = M.bellmanFixedPoint x := by
  refine le_antisymm (ciSup_le fun σ ↦ M.lifetimeValue_le_bellmanFixedPoint σ x) ?_
  calc M.bellmanFixedPoint x
      = M.lifetimeValue (M.greedyPolicy M.bellmanFixedPoint) x := by
        rw [M.lifetimeValue_greedy_bellmanFixedPoint]
    _ ≤ M.valueFunction x :=
        M.lifetimeValue_le_valueFunction (M.greedyPolicy M.bellmanFixedPoint) x

/-- The value function $v^*$ packaged as an element of $b\mathbb{R}$. -/
@[expose] def valueFunctionBM (M : FirmEntryModel) : BoundedMeasurable ℝ :=
  BoundedMeasurable.ofBound M.valueFunction
    (by
      have heq : M.valueFunction = (M.bellmanFixedPoint : ℝ → ℝ) :=
        funext M.valueFunction_eq_bellmanFixedPoint_apply
      rw [heq]
      exact M.bellmanFixedPoint.measurable)
    ‖Exists.choose M.isGloballyStable_bellmanOp‖
    fun x ↦ by
      rw [M.valueFunction_eq_bellmanFixedPoint_apply x]
      exact M.bellmanFixedPoint.abs_apply_le_norm x

@[simp, grind =]
lemma valueFunctionBM_apply (M : FirmEntryModel) (x : ℝ) :
    M.valueFunctionBM x = M.valueFunction x :=
  rfl

private lemma valueFunctionBM_eq_bellmanFixedPoint (M : FirmEntryModel) :
    M.valueFunctionBM = M.bellmanFixedPoint := by
  ext x
  exact M.valueFunction_eq_bellmanFixedPoint_apply x

/-- A stopping policy $\sigma$ is optimal when $v_\sigma(x) = v^*(x)$ holds at every state
$x \in \mathbb{R}$. -/
def IsOptimalPolicy (M : FirmEntryModel) (σ : FirmEntryPolicy) : Prop :=
  ∀ x : ℝ, M.lifetimeValue σ x = M.valueFunction x

@[simp, grind =]
lemma isOptimalPolicy_iff (M : FirmEntryModel) (σ : FirmEntryPolicy) :
    M.IsOptimalPolicy σ ↔ ∀ x : ℝ, M.lifetimeValue σ x = M.valueFunction x :=
  Iff.rfl

/-- The value function $v^*$ belongs to $b\mathbb{R}$ and is the unique solution to the Bellman
equation $Tv = v$ in $b\mathbb{R}$. -/
theorem bellmanOp_unique_fixedPoint (M : FirmEntryModel) :
    M.bellmanOp M.valueFunctionBM = M.valueFunctionBM ∧
      ∀ v : BoundedMeasurable ℝ, M.bellmanOp v = v → v = M.valueFunctionBM := by
  rw [M.valueFunctionBM_eq_bellmanFixedPoint]
  exact ⟨M.bellmanOp_bellmanFixedPoint, fun v hv ↦ M.eq_bellmanFixedPoint_of_fixedPt hv⟩

/-- The value function $v^*$ is both increasing and continuous on $\mathbb{R}$. -/
theorem monotone_and_continuous_valueFunction (M : FirmEntryModel) :
    Monotone M.valueFunction ∧ Continuous M.valueFunction := by
  have heq : M.valueFunction = (M.bellmanFixedPoint : ℝ → ℝ) :=
    funext M.valueFunction_eq_bellmanFixedPoint_apply
  rw [heq]
  exact M.monotone_and_continuous_bellmanFixedPoint

/-- The greedy policy associated with $v^*$ is optimal, so at least one optimal Borel measurable
stopping policy exists. -/
theorem isOptimalPolicy_greedy_valueFunctionBM (M : FirmEntryModel) :
    M.IsOptimalPolicy (M.greedyPolicy M.valueFunctionBM) := by
  intro x
  rw [M.valueFunctionBM_eq_bellmanFixedPoint, M.lifetimeValue_greedy_bellmanFixedPoint,
    M.valueFunction_eq_bellmanFixedPoint_apply]

/-- Existence of at least one optimal Borel measurable stopping policy. -/
theorem exists_optimalPolicy (M : FirmEntryModel) :
    ∃ σ : FirmEntryPolicy, M.IsOptimalPolicy σ :=
  ⟨M.greedyPolicy M.valueFunctionBM, M.isOptimalPolicy_greedy_valueFunctionBM⟩

/-- Combined optimality theorem for the firm-entry model: (1) $v^*$ is the unique solution to the
Bellman equation in $b\mathbb{R}$, (2) $v^*$ is increasing and continuous, and (3) at least one
optimal stopping policy exists. -/
theorem firmEntry_optimality (M : FirmEntryModel) :
    (M.bellmanOp M.valueFunctionBM = M.valueFunctionBM ∧
      ∀ v : BoundedMeasurable ℝ, M.bellmanOp v = v → v = M.valueFunctionBM) ∧
    (Monotone M.valueFunction ∧ Continuous M.valueFunction) ∧
    ∃ σ : FirmEntryPolicy, M.IsOptimalPolicy σ :=
  ⟨M.bellmanOp_unique_fixedPoint, M.monotone_and_continuous_valueFunction, M.exists_optimalPolicy⟩

/-- Restricted value function $v^*_{\mathrm{inv}}(x) = \sup_{\sigma \in \Sigma_{\mathrm{inv}}}
v_\sigma(x)$ taken over policies whose operator $T_\sigma$ preserves $ib\mathbb{R}$. -/
@[expose] def valueFunctionInv (M : FirmEntryModel) (x : ℝ) : ℝ :=
  ⨆ σ : {σ : FirmEntryPolicy // M.IsInvariantMonotonePolicy σ}, M.lifetimeValue σ.1 x

lemma valueFunctionInv_def (M : FirmEntryModel) (x : ℝ) :
    M.valueFunctionInv x =
      ⨆ σ : {σ : FirmEntryPolicy // M.IsInvariantMonotonePolicy σ}, M.lifetimeValue σ.1 x :=
  rfl

lemma bddAbove_range_lifetimeValue_inv_apply (M : FirmEntryModel) (x : ℝ) :
    BddAbove (Set.range fun σ : {σ : FirmEntryPolicy // M.IsInvariantMonotonePolicy σ} ↦
      M.lifetimeValue σ.1 x) :=
  ⟨M.bellmanFixedPoint x, by
    rintro _ ⟨σ, rfl⟩
    exact M.lifetimeValue_le_bellmanFixedPoint σ.1 x⟩

end FirmEntryModel

end ModelAndPolicies

section LocalToGlobalOptimality

/-- If an increasing function $f \in b\mathbb{R}$ satisfies $f \le g$ and $f = g$ almost
everywhere with respect to Lebesgue measure for a continuous function $g \in b\mathbb{R}$, then
$f = g$ everywhere on $\mathbb{R}$. -/
theorem eq_of_monotone_le_continuous_ae_eq {f g : BoundedMeasurable ℝ}
    (hf : Monotone (f : ℝ → ℝ)) (hfg : f ≤ g) (hg : Continuous (g : ℝ → ℝ))
    (hae : (f : ℝ → ℝ) =ᵐ[volume] (g : ℝ → ℝ)) :
    f = g := by
  ext x₀
  by_contra hne
  have hlt : f x₀ < g x₀ := lt_of_le_of_ne (hfg x₀) hne
  let m : ℝ := (f x₀ + g x₀) / 2
  have hfm : f x₀ < m := by dsimp [m]; linarith
  have hmg : m < g x₀ := by dsimp [m]; linarith
  have hopen : IsOpen {x : ℝ | m < g x} := isOpen_lt continuous_const hg
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hmg
  have hsub : Set.Ioo (x₀ - δ) x₀ ⊆ {x : ℝ | f x ≠ g x} := by
    intro x hx
    have hxball : x ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
    have hgx : m < g x := hball hxball
    have hfx : f x ≤ f x₀ := hf hx.2.le
    exact ne_of_lt (hfx.trans_lt (hfm.trans hgx))
  have hvol0 : volume (Set.Ioo (x₀ - δ) x₀) = 0 :=
    le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le
  rw [Real.volume_Ioo, sub_sub_cancel] at hvol0
  exact (ENNReal.ofReal_pos.mpr hδ).ne' hvol0

namespace FirmEntryModel

/-- If a stopping policy $\sigma$ continues at state $x$ ($\sigma(x) = 0$) and attains the optimal
value $v_\sigma(x) = v^*(x)$ at $x$, then $v_\sigma = v^*$ almost everywhere with respect to
Lebesgue measure. -/
theorem lifetimeValue_ae_eq_valueFunction_of_eq_at_cont (M : FirmEntryModel)
    (σ : FirmEntryPolicy) {x : ℝ} (hcont : σ x = 0)
    (heq : M.lifetimeValue σ x = M.valueFunction x) :
    (M.lifetimeValue σ : ℝ → ℝ) =ᵐ[volume] M.valueFunction := by
  let _ : IsMarkovKernel M.Q := M.hQ_markov
  let vStar : BoundedMeasurable ℝ := M.valueFunctionBM
  let vσ : BoundedMeasurable ℝ := M.lifetimeValue σ
  have hvle : vσ ≤ vStar := M.lifetimeValue_le_valueFunction σ
  have hTle1 : vσ ≤ M.policyOp σ vStar := by
    calc vσ = M.policyOp σ vσ := (M.policyOp_lifetimeValue σ).symm
      _ ≤ M.policyOp σ vStar := M.policyOp_mono σ hvle
  have hTle2 : M.policyOp σ vStar ≤ vStar := by
    calc M.policyOp σ vStar
        ≤ M.bellmanOp vStar := M.policyOp_le_bellmanOp σ vStar
      _ = vStar := M.bellmanOp_unique_fixedPoint.1
  have hTx : M.policyOp σ vσ x = M.policyOp σ vStar x := by
    rw [M.policyOp_lifetimeValue σ]
    exact le_antisymm (hTle1 x) ((hTle2 x).trans_eq heq.symm)
  simp only [policyOp_apply, hcont, zero_mul, sub_zero, one_mul, zero_add,
    discountOp_apply] at hTx
  have hmul : M.β x * ∫ x', vσ x' ∂M.Q x = M.β x * ∫ x', vStar x' ∂M.Q x := by linarith
  have hint_eq : ∫ x', vσ x' ∂M.Q x = ∫ x', vStar x' ∂M.Q x :=
    mul_left_cancel₀ (M.hβ_pos x).ne' hmul
  have hint_sub : ∫ x', (vStar - vσ) x' ∂M.Q x = 0 := by
    have hsub := integral_sub (vStar.integrable (M.Q x)) (vσ.integrable (M.Q x))
    change ∫ x', (vStar x' - vσ x') ∂M.Q x = 0
    rw [hsub, hint_eq, sub_self]
  have hnonneg : 0 ≤ (vStar - vσ : BoundedMeasurable ℝ) :=
    fun z ↦ sub_nonneg.mpr (hvle z)
  have haeQ : ((vStar - vσ : BoundedMeasurable ℝ) : ℝ → ℝ) =ᵐ[M.Q x] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg ((vStar - vσ).integrable (M.Q x))).mp hint_sub
  let E : Set ℝ := {z : ℝ | vσ z ≠ M.valueFunction z}
  have hE_meas : MeasurableSet E :=
    (measurableSet_eq_fun vσ.measurable vStar.measurable).compl
  have hEQ : M.Q x E = 0 := by
    have hEqSet : E = {z : ℝ | ((vStar - vσ : BoundedMeasurable ℝ) : ℝ → ℝ) z ≠ 0} := by
      ext z
      simp only [E, vStar, Set.mem_ofPred_eq, BoundedMeasurable.sub_apply,
        valueFunctionBM_apply, ne_eq, sub_eq_zero]
      exact not_congr eq_comm
    rw [hEqSet]
    exact ae_iff.mp haeQ
  rw [Filter.EventuallyEq, ae_iff]
  by_contra hvol
  have hpos : 0 < volume E := pos_iff_ne_zero.mpr hvol
  exact (M.hQ_fullSupport x E hE_meas hpos).ne' hEQ

/-- If a stopping policy $\sigma$ has increasing lifetime value $v_\sigma$ and attains the optimal
value $v_\sigma(x) = v^*(x)$ at some continuation state $x \in \mathbb{R}$ ($\sigma(x) = 0$), then
$\sigma$ is globally optimal. -/
theorem isOptimalPolicy_of_monotone_lifetimeValue_eq_at_cont (M : FirmEntryModel)
    {σ : FirmEntryPolicy} (hmono : Monotone (M.lifetimeValue σ : ℝ → ℝ))
    {x : ℝ} (hcont : σ x = 0) (heq : M.lifetimeValue σ x = M.valueFunction x) :
    M.IsOptimalPolicy σ := by
  have hae : (M.lifetimeValue σ : ℝ → ℝ) =ᵐ[volume] (M.valueFunctionBM : ℝ → ℝ) :=
    M.lifetimeValue_ae_eq_valueFunction_of_eq_at_cont σ hcont heq
  have heqBM : M.lifetimeValue σ = M.valueFunctionBM :=
    eq_of_monotone_le_continuous_ae_eq hmono (M.lifetimeValue_le_valueFunction σ)
      M.monotone_and_continuous_valueFunction.2 hae
  intro y
  exact congr_arg (fun f : BoundedMeasurable ℝ ↦ f y) heqBM

/-- For any stopping policy $\sigma$ whose operator $T_\sigma$ preserves $ib\mathbb{R}$, attaining
$v_\sigma(x) = v^*(x)$ at some continuation state $x \in \mathbb{R}$ ($\sigma(x) = 0$) implies
that $\sigma$ is globally optimal. -/
theorem isOptimalPolicy_of_invariantMonotone_eq_at_cont (M : FirmEntryModel)
    {σ : FirmEntryPolicy} (hσ : M.IsInvariantMonotonePolicy σ)
    {x : ℝ} (hcont : σ x = 0) (heq : M.lifetimeValue σ x = M.valueFunction x) :
    M.IsOptimalPolicy σ :=
  M.isOptimalPolicy_of_monotone_lifetimeValue_eq_at_cont
    (M.monotone_lifetimeValue_of_invariantMonotone hσ) hcont heq

end FirmEntryModel

end LocalToGlobalOptimality

section DiscrepancyCounterexamplesAndNonVacuity

/-- Clamped linear entry profit $\pi(x) = \max(-1, \min(1, x))$ in $b\mathbb{R}$. -/
@[expose] def clampedProfitBM : BoundedMeasurable ℝ :=
  BoundedMeasurable.ofBound (fun x : ℝ ↦ max (-1) (min 1 x))
    (continuous_const.max (continuous_const.min continuous_id)).measurable 1 fun x ↦
      abs_le.mpr ⟨le_max_left (-1) (min 1 x), max_le (by norm_num) (min_le_left 1 x)⟩

@[simp]
lemma clampedProfitBM_apply (x : ℝ) :
    clampedProfitBM x = max (-1) (min 1 x) :=
  rfl

/-- Family of standard Gaussian IID firm-entry models parameterized by continuation cost $c$. -/
@[expose] def mkGaussianFirmEntryModel (c : ℝ) : FirmEntryModel where
  Q := Kernel.const ℝ (gaussianReal 0 1)
  hQ_markov := inferInstance
  hQ_fullSupport x B _ hvol := by
    rw [Kernel.const_apply]
    refine pos_iff_ne_zero.mpr fun h0 ↦ hvol.ne' ?_
    exact gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  β := BoundedMeasurable.const (1 / 2)
  hβ_pos _ := by norm_num
  c := c
  π := clampedProfitBM
  hπ_mono x y hxy := max_le_max_left (-1) (min_le_min_left 1 hxy)
  hπ_cont := continuous_const.max (continuous_const.min continuous_id)
  hK_mono _ _ x y _ := by
    simp [discountOp_apply]
  hK_cont f _ _ := by
    have heq : (discountOp (Kernel.const ℝ (gaussianReal 0 1))
        (BoundedMeasurable.const (1 / 2)) f : ℝ → ℝ) =
        fun _ ↦ (1 / 2 : ℝ) * ∫ x', f x' ∂gaussianReal 0 1 := by
      ext x
      simp [discountOp_apply]
    rw [heq]
    exact continuous_const
  hK_spectralRadius := by
    rw [spectralRadius_complexify_lt_one_iff]
    let Q₀ : Kernel ℝ ℝ := Kernel.const ℝ (gaussianReal 0 1)
    let β₀ : BoundedMeasurable ℝ := BoundedMeasurable.const (1 / 2)
    calc gelfandRadius (discountOp Q₀ β₀)
        ≤ ‖discountOp Q₀ β₀‖ := gelfandRadius_le_norm _
      _ ≤ ‖β₀‖ := norm_discountOp_le Q₀ β₀
      _ = 1 / 2 := by simp [β₀]
      _ < 1 := by norm_num

/-- Standard Gaussian IID firm-entry model ($Q(x, \cdot) = \mathcal{N}(0, 1)$, $\beta \equiv 1/2$,
$c = 0$, $\pi(x) = \max(-1, \min(1, x))$) satisfying all standing assumptions of the firm-entry
framework. -/
@[expose] def firmEntryCounterexampleModel : FirmEntryModel :=
  mkGaussianFirmEntryModel 0

/-- On `firmEntryCounterexampleModel`, the only policies $\sigma$ for which $T_\sigma$ preserves
$ib\mathbb{R}$ are the two constant policies $\sigma \equiv 0$ and $\sigma \equiv 1$. -/
theorem isInvariantMonotonePolicy_counterexample_iff (σ : FirmEntryPolicy) :
    firmEntryCounterexampleModel.IsInvariantMonotonePolicy σ ↔
      σ = FirmEntryPolicy.neverEnter ∨ σ = FirmEntryPolicy.alwaysEnter := by
  constructor
  · intro hσ
    by_contra hnot
    push Not at hnot
    obtain ⟨hne0, hne1⟩ := hnot
    have hex0 : ∃ x₁ : ℝ, σ x₁ = 0 := by
      by_contra hall1
      push Not at hall1
      refine hne1 (FirmEntryPolicy.ext fun x ↦ ?_)
      rcases σ.mem_zero_one x with hx | hx
      · exact False.elim (hall1 x hx)
      · exact hx
    have hex1 : ∃ x₀ : ℝ, σ x₀ = 1 := by
      by_contra hall0
      push Not at hall0
      refine hne0 (FirmEntryPolicy.ext fun x ↦ ?_)
      rcases σ.mem_zero_one x with hx | hx
      · exact hx
      · exact False.elim (hall0 x hx)
    obtain ⟨x₁, hx₁⟩ := hex0
    obtain ⟨x₀, hx₀⟩ := hex1
    rcases le_total x₀ x₁ with hle | hle
    · have hmono := hσ (BoundedMeasurable.const (-4)) monotone_const hle
      have hv0 : firmEntryCounterexampleModel.policyOp σ (BoundedMeasurable.const (-4)) x₀ =
          clampedProfitBM x₀ := by
        simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel, hx₀]
      have hv1 : firmEntryCounterexampleModel.policyOp σ (BoundedMeasurable.const (-4)) x₁ =
          -2 := by
        simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel, hx₁]
        norm_num
      have hge : -1 ≤ clampedProfitBM x₀ := le_max_left (-1) (min 1 x₀)
      linarith
    · have hmono := hσ (BoundedMeasurable.const 4) monotone_const hle
      have hv1 : firmEntryCounterexampleModel.policyOp σ (BoundedMeasurable.const 4) x₁ = 2 := by
        simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel, hx₁]
        norm_num
      have hv0 : firmEntryCounterexampleModel.policyOp σ (BoundedMeasurable.const 4) x₀ =
          clampedProfitBM x₀ := by
        simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel, hx₀]
      have hle1 : clampedProfitBM x₀ ≤ 1 := max_le (by norm_num) (min_le_left 1 x₀)
      linarith
  · rintro (rfl | rfl)
    · exact firmEntryCounterexampleModel.isInvariantMonotonePolicy_neverEnter
    · exact firmEntryCounterexampleModel.isInvariantMonotonePolicy_alwaysEnter

private lemma lifetimeValue_neverEnter_counterexample :
    firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.neverEnter = 0 := by
  symm
  refine firmEntryCounterexampleModel.eq_lifetimeValue_of_fixedPt FirmEntryPolicy.neverEnter ?_
  ext x
  simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel]

private lemma lifetimeValue_alwaysEnter_counterexample :
    firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter = clampedProfitBM := by
  symm
  refine firmEntryCounterexampleModel.eq_lifetimeValue_of_fixedPt FirmEntryPolicy.alwaysEnter ?_
  ext x
  simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel]

/-- On `firmEntryCounterexampleModel`, the restricted supremum $v^*_{\mathrm{inv}}(x) =
\sup_{\sigma \in \Sigma_{\mathrm{inv}}} v_\sigma(x)$ equals $\max(0, \pi(x))$. -/
theorem valueFunctionInv_counterexample_apply (x : ℝ) :
    firmEntryCounterexampleModel.valueFunctionInv x = max 0 (clampedProfitBM x) := by
  let s0 : {σ : FirmEntryPolicy // firmEntryCounterexampleModel.IsInvariantMonotonePolicy σ} :=
    ⟨FirmEntryPolicy.neverEnter,
      firmEntryCounterexampleModel.isInvariantMonotonePolicy_neverEnter⟩
  let s1 : {σ : FirmEntryPolicy // firmEntryCounterexampleModel.IsInvariantMonotonePolicy σ} :=
    ⟨FirmEntryPolicy.alwaysEnter,
      firmEntryCounterexampleModel.isInvariantMonotonePolicy_alwaysEnter⟩
  have : Nonempty {σ : FirmEntryPolicy //
      firmEntryCounterexampleModel.IsInvariantMonotonePolicy σ} := ⟨s0⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun s ↦ ?_
    rcases (isInvariantMonotonePolicy_counterexample_iff s.1).mp s.2 with hs | hs
    · rw [hs, lifetimeValue_neverEnter_counterexample, BoundedMeasurable.zero_apply]
      exact le_max_left _ _
    · rw [hs, lifetimeValue_alwaysEnter_counterexample]
      exact le_max_right _ _
  · refine max_le ?_ ?_
    · have h0 := le_ciSup
        (firmEntryCounterexampleModel.bddAbove_range_lifetimeValue_inv_apply x) s0
      rwa [lifetimeValue_neverEnter_counterexample, BoundedMeasurable.zero_apply] at h0
    · have h1 := le_ciSup
        (firmEntryCounterexampleModel.bddAbove_range_lifetimeValue_inv_apply x) s1
      rwa [lifetimeValue_alwaysEnter_counterexample] at h1

/-- Counterexample to existence of an optimal policy inside the restricted class
$\Sigma_{\mathrm{inv}}$: no policy $\sigma \in \Sigma_{\mathrm{inv}}$ attains
$v^*_{\mathrm{inv}}(x)$ for all $x \in \mathbb{R}$. -/
theorem not_exists_optimalPolicy_inv_counterexample :
    ¬ ∃ σ : FirmEntryPolicy, firmEntryCounterexampleModel.IsInvariantMonotonePolicy σ ∧
        ∀ x : ℝ, firmEntryCounterexampleModel.lifetimeValue σ x =
          firmEntryCounterexampleModel.valueFunctionInv x := by
  rintro ⟨σ, hσ, hopt⟩
  rcases (isInvariantMonotonePolicy_counterexample_iff σ).mp hσ with rfl | rfl
  · have h1 := hopt 1
    rw [lifetimeValue_neverEnter_counterexample, BoundedMeasurable.zero_apply,
      valueFunctionInv_counterexample_apply, clampedProfitBM_apply] at h1
    norm_num at h1
  · have hm1 := hopt (-1)
    rw [lifetimeValue_alwaysEnter_counterexample, valueFunctionInv_counterexample_apply,
      clampedProfitBM_apply] at hm1
    norm_num at hm1

private lemma discountOp_max_zero_clampedProfit_pos :
    0 < firmEntryCounterexampleModel.discountOp ((0 : BoundedMeasurable ℝ).max clampedProfitBM)
      0 := by
  let vInv : BoundedMeasurable ℝ := (0 : BoundedMeasurable ℝ).max clampedProfitBM
  have hvInv_nonneg : ∀ z : ℝ, 0 ≤ vInv z := fun z ↦ le_max_left 0 (clampedProfitBM z)
  have hvInv_one : ∀ z ∈ Set.Icc (1 : ℝ) 2, (1 : ℝ) ≤ vInv z := by
    intro z hz
    simp only [vInv, BoundedMeasurable.max_apply, BoundedMeasurable.zero_apply,
      clampedProfitBM_apply]
    have hmin : min 1 z = 1 := min_eq_left hz.1
    rw [hmin]
    norm_num
  have hvol : 0 < volume (Set.Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc]
    norm_num
  have hQpos : 0 < (gaussianReal 0 1) (Set.Icc (1 : ℝ) 2) := by
    simpa [firmEntryCounterexampleModel, mkGaussianFirmEntryModel] using
      firmEntryCounterexampleModel.hQ_fullSupport 0 (Set.Icc 1 2) measurableSet_Icc hvol
  have hreal_pos : 0 < (gaussianReal 0 1).real (Set.Icc (1 : ℝ) 2) :=
    ENNReal.toReal_pos hQpos.ne' (measure_ne_top _ _)
  have hint_pos : 0 < ∫ x', vInv x' ∂gaussianReal 0 1 := by
    calc (0 : ℝ)
        < (gaussianReal 0 1).real (Set.Icc (1 : ℝ) 2) := hreal_pos
      _ = ∫ _ in Set.Icc (1 : ℝ) 2, (1 : ℝ) ∂gaussianReal 0 1 := by simp
      _ ≤ ∫ x' in Set.Icc (1 : ℝ) 2, vInv x' ∂gaussianReal 0 1 :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (vInv.integrable (gaussianReal 0 1)).integrableOn measurableSet_Icc hvInv_one
      _ ≤ ∫ x', vInv x' ∂gaussianReal 0 1 :=
          setIntegral_le_integral (vInv.integrable (gaussianReal 0 1))
            (Filter.Eventually.of_forall hvInv_nonneg)
  simp only [firmEntryCounterexampleModel, mkGaussianFirmEntryModel,
    FirmEntryModel.discountOp_apply, BoundedMeasurable.const_apply, Kernel.const_apply]
  linarith

/-- Counterexample to Bellman optimality of $v^*_{\mathrm{inv}}$ under the restricted policy class
$\Sigma_{\mathrm{inv}}$: the function $v_{\mathrm{inv}}(x) = v^*_{\mathrm{inv}}(x)$ is in
$b\mathbb{R}$ and satisfies $(T v_{\mathrm{inv}})(-1) > v_{\mathrm{inv}}(-1)$. -/
theorem bellmanOp_valueFunctionInv_ne_counterexample :
    ∃ vInv : BoundedMeasurable ℝ,
      (∀ x : ℝ, vInv x = firmEntryCounterexampleModel.valueFunctionInv x) ∧
        firmEntryCounterexampleModel.bellmanOp vInv (-1) ≠ vInv (-1) := by
  let vInv : BoundedMeasurable ℝ := (0 : BoundedMeasurable ℝ).max clampedProfitBM
  refine ⟨vInv, fun x ↦ (valueFunctionInv_counterexample_apply x).symm, ?_⟩
  have hpos : 0 < firmEntryCounterexampleModel.discountOp vInv (-1) := by
    have heq : firmEntryCounterexampleModel.discountOp vInv (-1) =
        firmEntryCounterexampleModel.discountOp vInv 0 := by
      simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel]
    rw [heq]
    exact discountOp_max_zero_clampedProfit_pos
  have hvInv_m1 : vInv (-1) = 0 := by
    simp [vInv, clampedProfitBM_apply]
  have hbell : firmEntryCounterexampleModel.bellmanOp vInv (-1) =
      firmEntryCounterexampleModel.discountOp vInv (-1) := by
    rw [FirmEntryModel.bellmanOp_apply]
    have hπ : firmEntryCounterexampleModel.π (-1) = -1 := by
      simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel, clampedProfitBM_apply]
    have hc : firmEntryCounterexampleModel.c = 0 := rfl
    rw [hπ, hc, neg_zero, zero_add, max_eq_right (by linarith)]
  rw [hbell, hvInv_m1]
  exact hpos.ne'

private lemma valueFunction_le_one_counterexample (x : ℝ) :
    firmEntryCounterexampleModel.valueFunction x ≤ 1 := by
  refine ciSup_le fun σ ↦ ?_
  have hle : firmEntryCounterexampleModel.lifetimeValue σ ≤ BoundedMeasurable.const 1 := by
    refine firmEntryCounterexampleModel.lifetimeValue_le_of_policyOp_le σ ?_
    refine (firmEntryCounterexampleModel.policyOp_le_bellmanOp σ _).trans fun z ↦ ?_
    rw [FirmEntryModel.bellmanOp_apply, BoundedMeasurable.const_apply]
    refine max_le ?_ ?_
    · exact max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 z)
    · simp [firmEntryCounterexampleModel, mkGaussianFirmEntryModel]
      norm_num
  exact hle x

/-- At the stopping state $x = 1$, the constant stopping policy $\sigma \equiv 1$ belongs to
$\Sigma_{\mathrm{inv}}$, has increasing lifetime value, and attains the optimal value
$v_\sigma(1) = v^*(1) = 1$. -/
theorem alwaysEnter_attains_valueFunction_at_one_counterexample :
    firmEntryCounterexampleModel.IsInvariantMonotonePolicy FirmEntryPolicy.alwaysEnter ∧
      Monotone (firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter : ℝ → ℝ) ∧
      firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter 1 =
        firmEntryCounterexampleModel.valueFunction 1 := by
  refine ⟨firmEntryCounterexampleModel.isInvariantMonotonePolicy_alwaysEnter, ?_, ?_⟩
  · exact firmEntryCounterexampleModel.monotone_lifetimeValue_of_invariantMonotone
      firmEntryCounterexampleModel.isInvariantMonotonePolicy_alwaysEnter
  · have h1 : firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter 1 = 1 := by
      rw [lifetimeValue_alwaysEnter_counterexample, clampedProfitBM_apply]
      norm_num
    rw [h1]
    refine le_antisymm ?_ (valueFunction_le_one_counterexample 1)
    calc (1 : ℝ)
        = firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter 1 := h1.symm
      _ ≤ firmEntryCounterexampleModel.valueFunction 1 :=
          firmEntryCounterexampleModel.lifetimeValue_le_valueFunction
            FirmEntryPolicy.alwaysEnter 1

/-- Counterexample to local-to-global optimality without the continuation-state condition
$\sigma(x) = 0$: although $\sigma \equiv 1 \in \Sigma_{\mathrm{inv}}$ satisfies $v_\sigma(1) =
v^*(1)$, $\sigma \equiv 1$ is not optimal. -/
theorem not_isOptimalPolicy_alwaysEnter_counterexample :
    ¬ firmEntryCounterexampleModel.IsOptimalPolicy FirmEntryPolicy.alwaysEnter := by
  intro hopt
  have hm1 := hopt (-1)
  have hval_m1 : firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter (-1) =
      -1 := by
    rw [lifetimeValue_alwaysEnter_counterexample, clampedProfitBM_apply]
    norm_num
  have h0 : 0 ≤ firmEntryCounterexampleModel.valueFunction (-1) := by
    have hle := firmEntryCounterexampleModel.lifetimeValue_le_valueFunction
      FirmEntryPolicy.neverEnter (-1)
    rwa [lifetimeValue_neverEnter_counterexample, BoundedMeasurable.zero_apply] at hle
  linarith

/-- Counterexample to almost-everywhere equality without the continuation-state condition
$\sigma(x) = 0$: although $v_\sigma(1) = v^*(1)$ for $\sigma \equiv 1$, $v_\sigma$ is strictly
below $v^*$ on $(-\infty, 0)$ and hence not equal to $v^*$ almost everywhere. -/
theorem not_lifetimeValue_ae_eq_alwaysEnter_counterexample :
    ¬ ((firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter : ℝ → ℝ)
        =ᵐ[volume] firmEntryCounterexampleModel.valueFunction) := by
  rw [Filter.EventuallyEq, ae_iff]
  intro hvol0
  have hsub : Set.Ioo (-2 : ℝ) (-1) ⊆
      {x : ℝ | firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter x ≠
        firmEntryCounterexampleModel.valueFunction x} := by
    intro x hx
    have hlt : firmEntryCounterexampleModel.lifetimeValue FirmEntryPolicy.alwaysEnter x < 0 := by
      rw [lifetimeValue_alwaysEnter_counterexample, clampedProfitBM_apply]
      have hmin : min 1 x = x := min_eq_right (by linarith [hx.2])
      rw [hmin]
      exact max_lt (by norm_num) (by linarith [hx.2])
    have h0 : 0 ≤ firmEntryCounterexampleModel.valueFunction x := by
      have hle := firmEntryCounterexampleModel.lifetimeValue_le_valueFunction
        FirmEntryPolicy.neverEnter x
      rwa [lifetimeValue_neverEnter_counterexample, BoundedMeasurable.zero_apply] at hle
    exact ne_of_lt (hlt.trans_le h0)
  have hIoo : volume (Set.Ioo (-2 : ℝ) (-1)) = 0 :=
    le_antisymm ((measure_mono hsub).trans hvol0.le) bot_le
  rw [Real.volume_Ioo] at hIoo
  norm_num at hIoo

/-- Joint non-vacuity witness on `firmEntryCounterexampleModel`: the greedy policy $\sigma^*$ is
genuinely non-constant ($\sigma^*(0) = 0$ and $\sigma^*(1) = 1$) and satisfies all hypotheses of
the repaired continuation-state optimality theorems simultaneously at $x = 0$. -/
theorem exists_nonconstant_witness_counterexample :
    ∃ σ : FirmEntryPolicy, σ 0 = 0 ∧ σ 1 = 1 ∧
      Monotone (firmEntryCounterexampleModel.lifetimeValue σ : ℝ → ℝ) ∧
      firmEntryCounterexampleModel.lifetimeValue σ 0 =
        firmEntryCounterexampleModel.valueFunction 0 := by
  let M₀ := firmEntryCounterexampleModel
  let σ : FirmEntryPolicy := M₀.greedyPolicy M₀.valueFunctionBM
  have hopt : M₀.IsOptimalPolicy σ := M₀.isOptimalPolicy_greedy_valueFunctionBM
  have hvEq : M₀.lifetimeValue σ = M₀.valueFunctionBM := by
    ext x
    exact hopt x
  refine ⟨σ, ?_, ?_, ?_, hopt 0⟩
  · have hvInv_le : (0 : BoundedMeasurable ℝ).max clampedProfitBM ≤ M₀.valueFunctionBM := by
      intro z
      rw [BoundedMeasurable.max_apply, BoundedMeasurable.zero_apply, M₀.valueFunctionBM_apply]
      refine max_le ?_ ?_
      · have h0 := M₀.lifetimeValue_le_valueFunction FirmEntryPolicy.neverEnter z
        rwa [lifetimeValue_neverEnter_counterexample, BoundedMeasurable.zero_apply] at h0
      · have h1 := M₀.lifetimeValue_le_valueFunction FirmEntryPolicy.alwaysEnter z
        rwa [lifetimeValue_alwaysEnter_counterexample] at h1
    have hKpos : 0 < M₀.discountOp M₀.valueFunctionBM 0 :=
      discountOp_max_zero_clampedProfit_pos.trans_le (M₀.discountOp_mono hvInv_le 0)
    have hπ0 : M₀.π 0 = 0 := by
      simp [M₀, firmEntryCounterexampleModel, mkGaussianFirmEntryModel]
    have hnmem : (0 : ℝ) ∉ {x : ℝ | -M₀.c + M₀.discountOp M₀.valueFunctionBM x ≤ M₀.π x} := by
      simp only [Set.mem_ofPred_eq, hπ0]
      have hc0 : M₀.c = 0 := rfl
      rw [hc0, neg_zero, zero_add]
      exact not_le_of_gt hKpos
    simp only [σ, FirmEntryModel.greedyPolicy, FirmEntryPolicy.ofSet_apply,
      Set.indicator_of_notMem hnmem]
  · have hKle : M₀.discountOp M₀.valueFunctionBM 1 ≤ 1 / 2 := by
      have hconst : M₀.valueFunctionBM ≤ BoundedMeasurable.const 1 :=
        fun z ↦ valueFunction_le_one_counterexample z
      have h1 := M₀.discountOp_mono hconst 1
      have hhalf : M₀.discountOp (BoundedMeasurable.const 1) 1 = 1 / 2 := by
        simp [M₀, firmEntryCounterexampleModel, mkGaussianFirmEntryModel]
      linarith
    have hmem : (1 : ℝ) ∈ {x : ℝ | -M₀.c + M₀.discountOp M₀.valueFunctionBM x ≤ M₀.π x} := by
      have hπ1 : M₀.π 1 = 1 := by
        simp [M₀, firmEntryCounterexampleModel, mkGaussianFirmEntryModel]
      simp only [Set.mem_ofPred_eq, hπ1]
      have hc0 : M₀.c = 0 := rfl
      rw [hc0, neg_zero, zero_add]
      linarith
    simp only [σ, FirmEntryModel.greedyPolicy, FirmEntryPolicy.ofSet_apply,
      Set.indicator_of_mem hmem, Pi.one_apply]
  · rw [hvEq]
    exact M₀.monotone_and_continuous_valueFunction.1

/-- Joint non-vacuity witness for `isOptimalPolicy_of_invariantMonotone_eq_at_cont`: when the
continuation cost satisfies $c = -2$ (a continuation subsidy), $\sigma \equiv 0$ belongs to
$\Sigma_{\mathrm{inv}}$, continues at $0$, and attains $v_\sigma(0) = v^*(0)$. -/
theorem exists_invariantMonotone_witness :
    ∃ (M : FirmEntryModel) (σ : FirmEntryPolicy),
      M.IsInvariantMonotonePolicy σ ∧ σ 0 = 0 ∧
        M.lifetimeValue σ 0 = M.valueFunction 0 := by
  let M : FirmEntryModel := mkGaussianFirmEntryModel (-2)
  refine ⟨M, FirmEntryPolicy.neverEnter, M.isInvariantMonotonePolicy_neverEnter, rfl, ?_⟩
  have h4 : M.lifetimeValue FirmEntryPolicy.neverEnter = BoundedMeasurable.const 4 := by
    symm
    refine M.eq_lifetimeValue_of_fixedPt FirmEntryPolicy.neverEnter ?_
    ext x
    simp [M, mkGaussianFirmEntryModel]
    norm_num
  refine le_antisymm (M.lifetimeValue_le_valueFunction FirmEntryPolicy.neverEnter 0) ?_
  rw [h4, BoundedMeasurable.const_apply]
  refine ciSup_le fun σ ↦ ?_
  have hle : M.lifetimeValue σ ≤ BoundedMeasurable.const 4 := by
    refine M.lifetimeValue_le_of_policyOp_le σ ?_
    refine (M.policyOp_le_bellmanOp σ _).trans fun z ↦ ?_
    rw [FirmEntryModel.bellmanOp_apply, BoundedMeasurable.const_apply]
    refine max_le ?_ ?_
    · exact (max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 z)).trans (by norm_num)
    · simp [M, mkGaussianFirmEntryModel]
      norm_num
  exact hle 0

end DiscrepancyCounterexamplesAndNonVacuity

end Papers.arxiv_2411_11062
