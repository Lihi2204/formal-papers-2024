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

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2411_11062.BoundedMeasurable

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Standard Markov Decision Processes, Policy Operators, and Bellman Optimality

Formalization of Section 2.2 of Stachurski, Yang, and Yang (`arXiv:2411.11062`):
- Standard MDP environment `(r, Γ, β, P)` on metric state and action spaces under assumptions
  (a)–(d).
- Feasible Borel measurable policies $\Sigma$, policy rewards $r_\sigma$, policy transition kernels
  $P_\sigma$, policy operators $T_\sigma$, iterate identity, and lifetime values
  $v_\sigma$.
- Bellman operator $T$, value function $v^*$, and Proposition 2.1: unique Bellman fixed point in
  $b\mathsf{X}$, continuity $v^* \in cb\mathsf{X}$,
  and existence of an optimal policy $\sigma^* \in \Sigma$ via Berge's maximum theorem and
  Kuratowski–Ryll-Nardzewski measurable selection.
- Lemma 2.2: vanishing of
  $\sum_{n \in \mathbb{N}} \int (v^* - v_\sigma)\,dP_\sigma^n(x, \cdot)$ whenever
  $v_\sigma(x) = v^*(x)$.

## Main declarations

- `Papers.arxiv_2411_11062.StandardMDP`: standard MDP structure with hypotheses (a)–(d).
- `Papers.arxiv_2411_11062.FeasiblePolicy`: Borel measurable selectors of $\Gamma$.
- `Papers.arxiv_2411_11062.StandardMDP.policyOp`,
  `Papers.arxiv_2411_11062.StandardMDP.lifetimeValue`: policy operator $T_\sigma$ and lifetime
  value $v_\sigma$.
- `Papers.arxiv_2411_11062.StandardMDP.valueFunction`,
  `Papers.arxiv_2411_11062.StandardMDP.bellmanOp`: optimal value function $v^*$ and Bellman
  operator $T$.
- `Papers.arxiv_2411_11062.StandardMDP.bellmanOp_unique_fixedPoint`,
  `Papers.arxiv_2411_11062.StandardMDP.valueFunction_mem_cb`,
  `Papers.arxiv_2411_11062.StandardMDP.exists_optimalPolicy`: Proposition 2.1.
- `Papers.arxiv_2411_11062.StandardMDP.tsum_iter_integral_valueFunction_sub_eq_zero`:
  Lemma 2.2.

## Source correspondence

Corresponds to `opt.tex` (`arXiv:2411.11062`), Section 2.2:
- Equation `\label{eq:tsw}`: `StandardMDP.policyOp_iterate_eq`.
- Equation `\label{eq:lv}`: `StandardMDP.lifetimeValue_eq_tsum`.
- Equation `\label{eq:bop}`: `StandardMDP.bellmanOp`.
- Proposition `\label{p:ff}`: `StandardMDP.bellmanOp_unique_fixedPoint`,
  `StandardMDP.valueFunction_mem_cb`, `StandardMDP.exists_optimalPolicy`.
- Lemma `\label{l:e1}`: `StandardMDP.iter_integral_valueFunction_sub_eq_zero`,
  `StandardMDP.tsum_iter_integral_valueFunction_sub_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11062

/-- Standard Markov decision process `(r, Γ, β, P)` on metric state space `X` and metric action
space `A` satisfying assumptions (a)–(d) of Section 2.2. -/
structure StandardMDP (X A : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] where
  /-- Discount factor $\beta \in (0, 1)$. -/
  β : ℝ
  /-- Positivity of the discount factor. -/
  hβ_pos : 0 < β
  /-- Discount factor is strictly less than $1$. -/
  hβ_lt : β < 1
  /-- Feasible action correspondence $\Gamma : \mathsf{X} \to \mathcal{P}(\mathsf{A})$. -/
  Γ : X → Set A
  /-- Nonemptiness of $\Gamma(x)$ for every state $x \in \mathsf{X}$. -/
  hΓ_nonempty : ∀ x : X, (Γ x).Nonempty
  /-- Compactness of $\Gamma(x)$ for every state $x \in \mathsf{X}$. -/
  hΓ_compact : ∀ x : X, IsCompact (Γ x)
  /-- Upper hemicontinuity of $\Gamma$. -/
  hΓ_uhc : UpperHemicontinuous Γ
  /-- Lower hemicontinuity of $\Gamma$. -/
  hΓ_lhc : LowerHemicontinuous Γ
  /-- One-period reward function $r(x, a)$. -/
  r : X → A → ℝ
  /-- Uniform bound on rewards across the feasible graph $\mathsf{G}$. -/
  hr_bdd : ∃ C : ℝ, ∀ x : X, ∀ a ∈ Γ x, |r x a| ≤ C
  /-- Continuity of $r$ on the feasible graph $\mathsf{G} = \{(x, a) : a \in \Gamma(x)\}$. -/
  hr_cont : ContinuousOn (Function.uncurry r) {p : X × A | p.2 ∈ Γ p.1}
  /-- Transition probability family $P(x, a, \mathrm{d}x')$. -/
  P : X → A → Measure X
  /-- Each $P(x, a, \cdot)$ is a Borel probability measure for $(x, a) \in \mathsf{G}$. -/
  hP_prob : ∀ x : X, ∀ a ∈ Γ x, IsProbabilityMeasure (P x a)
  /-- Borel measurability of $(x, a) \mapsto P(x, a, B)$ for every Borel set $B$. -/
  hP_meas : ∀ B : Set X, MeasurableSet B → Measurable (fun p : X × A ↦ P p.1 p.2 B)
  /-- Weak Feller continuity: $(x, a) \mapsto \int v(x')\,P(x, a, \mathrm{d}x')$ is continuous on
  $\mathsf{G}$ for every $v \in cb\mathsf{X}$. -/
  hP_feller : ∀ v : X →ᵇ ℝ,
    ContinuousOn (fun p : X × A ↦ ∫ x', v x' ∂P p.1 p.2) {p : X × A | p.2 ∈ Γ p.1}

/-- The feasible graph $\mathsf{G} = \{(x, a) \in \mathsf{X} \times \mathsf{A} : a \in \Gamma(x)\}$
of a standard MDP. -/
def StandardMDP.graph {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (M : StandardMDP X A) : Set (X × A) :=
  {p : X × A | p.2 ∈ M.Γ p.1}

/-- A feasible stationary policy $\sigma \in \Sigma$: a Borel measurable selector of $\Gamma$. -/
structure FeasiblePolicy {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] (M : StandardMDP X A) where
  /-- Underlying policy map $\sigma : \mathsf{X} \to \mathsf{A}$. -/
  toFun : X → A
  /-- Borel measurability of $\sigma$. -/
  measurable' : Measurable toFun
  /-- Feasibility constraint $\sigma(x) \in \Gamma(x)$ for all $x \in \mathsf{X}$. -/
  mem_Γ : ∀ x : X, toFun x ∈ M.Γ x

namespace FeasiblePolicy

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A] {M : StandardMDP X A}

instance instCoeFun : CoeFun (FeasiblePolicy M) (fun _ ↦ X → A) where
  coe σ := σ.toFun

@[ext]
theorem ext {σ₁ σ₂ : FeasiblePolicy M} (h : ∀ x, σ₁ x = σ₂ x) : σ₁ = σ₂ := by
  cases σ₁
  cases σ₂
  congr
  exact funext h

/-- Every feasible policy is Borel measurable. -/
lemma measurable (σ : FeasiblePolicy M) : Measurable (σ : X → A) := σ.measurable'

/-- Every feasible policy satisfies $\sigma(x) \in \Gamma(x)$ pointwise. -/
lemma mem (σ : FeasiblePolicy M) (x : X) : σ x ∈ M.Γ x := σ.mem_Γ x

end FeasiblePolicy

namespace StandardMDP

section PolicyDynamics

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- The feasible graph $\mathsf{G} = \{(x, a) \in \mathsf{X} \times \mathsf{A} : a \in \Gamma(x)\}$
of a standard MDP is closed in $\mathsf{X} \times \mathsf{A}$. -/
theorem isClosed_graph (M : StandardMDP X A) : IsClosed M.graph := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, a⟩ ha
  have ha' : a ∉ M.Γ x := ha
  have hr : 0 < Metric.infDist a (M.Γ x) :=
    ((M.hΓ_compact x).isClosed.notMem_iff_infDist_pos (M.hΓ_nonempty x)).mp ha'
  have hthick : Metric.thickening (Metric.infDist a (M.Γ x) / 2) (M.Γ x) ∈ 𝓝ˢ (M.Γ x) :=
    Metric.isOpen_thickening.mem_nhdsSet.mpr
      (Metric.self_subset_thickening (half_pos hr) (M.Γ x))
  have h_ev : ∀ᶠ x' in 𝓝 x,
      Metric.thickening (Metric.infDist a (M.Γ x) / 2) (M.Γ x) ∈ 𝓝ˢ (M.Γ x') :=
    upperHemicontinuousAt_iff.mp (M.hΓ_uhc x) _ hthick
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod h_ev (Metric.ball_mem_nhds a (half_pos hr))]
    with ⟨x', a'⟩ ⟨hVx', ha'U⟩
  intro hmem
  have ha'V : a' ∈ Metric.thickening (Metric.infDist a (M.Γ x) / 2) (M.Γ x) :=
    subset_of_mem_nhdsSet hVx' hmem
  rw [Metric.mem_thickening_iff] at ha'V
  obtain ⟨b, hbΓ, hdist_ab⟩ := ha'V
  rw [Metric.mem_ball] at ha'U
  have hle : Metric.infDist a (M.Γ x) ≤ dist a b := Metric.infDist_le_dist_of_mem hbΓ
  have htri : dist a b ≤ dist a' a + dist a' b := by
    rw [dist_comm a' a]
    exact dist_triangle a a' b
  linarith

/-- Policy reward function $r_\sigma(x) = r(x, \sigma(x))$ in $b\mathsf{X}$. -/
def rPolicy [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    BoundedMeasurable X :=
  let Cr := Classical.choose M.hr_bdd
  have hCr : ∀ x : X, ∀ a ∈ M.Γ x, |M.r x a| ≤ Cr := Classical.choose_spec M.hr_bdd
  have hg_meas : Measurable (fun x : X ↦ (x, σ x)) := measurable_id.prodMk σ.measurable
  have hr_meas_on : Measurable (M.graph.domRestrict (Function.uncurry M.r)) :=
    M.hr_cont.domRestrict.measurable
  have hr_comp : Measurable (fun x : X ↦ M.r x (σ x)) := by
    have heq : (fun x : X ↦ M.r x (σ x)) =
        (M.graph.domRestrict (Function.uncurry M.r)) ∘
          (fun x : X ↦ (⟨(x, σ x), σ.mem x⟩ : M.graph)) := rfl
    rw [heq]
    exact hr_meas_on.comp hg_meas.subtype_mk
  BoundedMeasurable.ofBound (fun x ↦ M.r x (σ x)) hr_comp Cr (fun x ↦ hCr x (σ x) (σ.mem x))

@[simp, grind =]
lemma rPolicy_apply [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M)
    (x : X) : M.rPolicy σ x = M.r x (σ x) := rfl

/-- Transition kernel $P_\sigma(x, \mathrm{d}x') = P(x, \sigma(x), \mathrm{d}x')$ generated by a
feasible policy $\sigma$. -/
def kernelPolicy (M : StandardMDP X A) (σ : FeasiblePolicy M) : Kernel X X where
  toFun x := M.P x (σ x)
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦
    (M.hP_meas B hB).comp (measurable_id.prodMk σ.measurable)

@[simp, grind =]
lemma kernelPolicy_apply (M : StandardMDP X A) (σ : FeasiblePolicy M) (x : X) :
    M.kernelPolicy σ x = M.P x (σ x) := rfl

instance instIsMarkovKernel_kernelPolicy (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    IsMarkovKernel (M.kernelPolicy σ) where
  isProbabilityMeasure x := M.hP_prob x (σ x) (σ.mem x)

/-- The policy Bellman operator $T_\sigma v = r_\sigma + \beta P_\sigma v$ on $b\mathsf{X}$. -/
def policyOp [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M)
    (v : BoundedMeasurable X) : BoundedMeasurable X :=
  M.rPolicy σ + M.β • markovOp (M.kernelPolicy σ) v

lemma policyOp_def [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M)
    (v : BoundedMeasurable X) :
    M.policyOp σ v = M.rPolicy σ + M.β • markovOp (M.kernelPolicy σ) v := rfl

@[simp, grind =]
lemma policyOp_apply [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M)
    (v : BoundedMeasurable X) (x : X) :
    M.policyOp σ v x = M.r x (σ x) + M.β * ∫ x', v x' ∂M.P x (σ x) := rfl

lemma policyOp_mono [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M)
    {v w : BoundedMeasurable X} (hvw : v ≤ w) : M.policyOp σ v ≤ M.policyOp σ w := fun x ↦ by
  simp only [policyOp_apply]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (markovOp_mono (M.kernelPolicy σ) hvw x) M.hβ_pos.le) _

lemma dist_policyOp_le [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M)
    (v w : BoundedMeasurable X) :
    dist (M.policyOp σ v) (M.policyOp σ w) ≤ M.β * dist v w := by
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : M.policyOp σ v - M.policyOp σ w = M.β • markovOp (M.kernelPolicy σ) (v - w) := by
    ext x
    have hP : IsProbabilityMeasure (M.P x (σ x)) := M.hP_prob x (σ x) (σ.mem x)
    have hsub := integral_sub (v.integrable (M.P x (σ x))) (w.integrable (M.P x (σ x)))
    simp only [BoundedMeasurable.sub_apply, policyOp_apply, BoundedMeasurable.smul_apply,
      markovOp_apply, kernelPolicy_apply] at hsub ⊢
    rw [hsub]
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg M.hβ_pos.le]
  exact mul_le_mul_of_nonneg_left (norm_markovOp_le (M.kernelPolicy σ) (v - w)) M.hβ_pos.le

theorem contractingWith_policyOp [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) :
    ContractingWith ⟨M.β, M.hβ_pos.le⟩ (M.policyOp σ) :=
  ⟨M.hβ_lt, LipschitzWith.of_dist_le_mul fun v w ↦ M.dist_policyOp_le σ v w⟩

/-- Iterate formula for $T_\sigma^n v$ (Equation `\label{eq:tsw}`):
$T_\sigma^n v = \sum_{k=0}^{n-1} \beta^k P_\sigma^k r_\sigma + \beta^n P_\sigma^n v$. -/
theorem policyOp_iterate_eq [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) (n : ℕ) (v : BoundedMeasurable X) :
    (M.policyOp σ)^[n] v =
      (∑ k ∈ Finset.range n, M.β ^ k • (markovOp (M.kernelPolicy σ) ^ k) (M.rPolicy σ)) +
        M.β ^ n • (markovOp (M.kernelPolicy σ) ^ n) v := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, policyOp_def, map_add, smul_add,
      map_sum, Finset.smul_sum, Finset.sum_range_succ', pow_zero, _root_.pow_zero, one_smul,
      one_apply_eq_self, ← add_assoc]
    congr 1
    · rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_smul, ← pow_succ']
      congr 1
      rw [pow_succ']
      rfl
    · rw [map_smul, smul_smul, ← pow_succ']
      congr 1
      rw [pow_succ']
      rfl

/-- The lifetime value $v_\sigma \in b\mathsf{X}$ of a feasible policy $\sigma$, defined as the
unique fixed point of $T_\sigma$ in $b\mathsf{X}$. -/
def lifetimeValue [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    BoundedMeasurable X :=
  (M.contractingWith_policyOp σ).fixedPoint (M.policyOp σ)

theorem policyOp_lifetimeValue [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) :
    M.policyOp σ (M.lifetimeValue σ) = M.lifetimeValue σ :=
  (M.contractingWith_policyOp σ).fixedPoint_isFixedPt

theorem eq_lifetimeValue_of_fixedPt [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) {v : BoundedMeasurable X} (hv : M.policyOp σ v = v) :
    v = M.lifetimeValue σ :=
  (M.contractingWith_policyOp σ).fixedPoint_unique hv

theorem tendsto_policyOp_iterate [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) (v : BoundedMeasurable X) :
    Tendsto (fun n : ℕ ↦ (M.policyOp σ)^[n] v) atTop (𝓝 (M.lifetimeValue σ)) :=
  (M.contractingWith_policyOp σ).tendsto_iterate_fixedPoint v

/-- Neumann-series representation $v_\sigma = \sum_{t=0}^\infty (\beta P_\sigma)^t r_\sigma$
(Equation `\label{eq:lv}`). -/
theorem lifetimeValue_eq_tsum [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) :
    M.lifetimeValue σ =
      ∑' t : ℕ, M.β ^ t • (markovOp (M.kernelPolicy σ) ^ t) (M.rPolicy σ) := by
  let term : ℕ → BoundedMeasurable X :=
    fun t ↦ M.β ^ t • (markovOp (M.kernelPolicy σ) ^ t) (M.rPolicy σ)
  have hnorm_le : ∀ t : ℕ, ‖term t‖ ≤ ‖M.rPolicy σ‖ * M.β ^ t := fun t ↦ by
    have hpow : ‖(markovOp (M.kernelPolicy σ) ^ t) (M.rPolicy σ)‖ ≤ ‖M.rPolicy σ‖ := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ']
        exact (norm_markovOp_le (M.kernelPolicy σ) _).trans ih
    calc ‖term t‖ = ‖M.β ^ t‖ * ‖(markovOp (M.kernelPolicy σ) ^ t) (M.rPolicy σ)‖ := norm_smul _ _
      _ = M.β ^ t * ‖(markovOp (M.kernelPolicy σ) ^ t) (M.rPolicy σ)‖ := by
        rw [Real.norm_of_nonneg (pow_nonneg M.hβ_pos.le t)]
      _ ≤ M.β ^ t * ‖M.rPolicy σ‖ :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg M.hβ_pos.le t)
      _ = ‖M.rPolicy σ‖ * M.β ^ t := mul_comm _ _
  have hsum : Summable term :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one M.hβ_pos.le M.hβ_lt).mul_left ‖M.rPolicy σ‖) hnorm_le
  have hlim1 := M.tendsto_policyOp_iterate σ 0
  have hiter : (fun n : ℕ ↦ (M.policyOp σ)^[n] 0) = fun n : ℕ ↦ ∑ k ∈ Finset.range n, term k := by
    ext n
    rw [M.policyOp_iterate_eq σ n 0, map_zero, smul_zero, add_zero]
  rw [hiter] at hlim1
  exact tendsto_nhds_unique hlim1 hsum.tendsto_sum_tsum_nat

lemma policyOp_iterate_mono [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) (n : ℕ) {v w : BoundedMeasurable X} (hvw : v ≤ w) :
    (M.policyOp σ)^[n] v ≤ (M.policyOp σ)^[n] w := by
  induction n with
  | zero => exact hvw
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact M.policyOp_mono σ ih

lemma lifetimeValue_le_of_policyOp_le [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) {v : BoundedMeasurable X} (hv : M.policyOp σ v ≤ v) :
    M.lifetimeValue σ ≤ v := by
  intro x
  have hdec : ∀ n : ℕ, (M.policyOp σ)^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (M.policyOp_mono σ ih).trans hv
  have hpt : Tendsto (fun n : ℕ ↦ (M.policyOp σ)^[n] v x) atTop (𝓝 (M.lifetimeValue σ x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (M.tendsto_policyOp_iterate σ v) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact ((BoundedMeasurable.sub_apply _ _ x) ▸
      ((M.policyOp σ)^[n] v - M.lifetimeValue σ).abs_apply_le_norm x).trans_lt
      (by simpa [dist_eq_norm] using hN n hn)
  exact le_of_tendsto' hpt fun n ↦ hdec n x

lemma le_lifetimeValue_of_le_policyOp [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) {v : BoundedMeasurable X} (hv : v ≤ M.policyOp σ v) :
    v ≤ M.lifetimeValue σ := by
  intro x
  have hinc : ∀ n : ℕ, v ≤ (M.policyOp σ)^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (M.policyOp_mono σ ih)
  have hpt : Tendsto (fun n : ℕ ↦ (M.policyOp σ)^[n] v x) atTop (𝓝 (M.lifetimeValue σ x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (M.tendsto_policyOp_iterate σ v) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact ((BoundedMeasurable.sub_apply _ _ x) ▸
      ((M.policyOp σ)^[n] v - M.lifetimeValue σ).abs_apply_le_norm x).trans_lt
      (by simpa [dist_eq_norm] using hN n hn)
  exact ge_of_tendsto' hpt fun n ↦ hinc n x

end PolicyDynamics

section BellmanOperator

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- State-action Bellman objective $r(x, a) + \beta \int v(x')\,P(x, a, \mathrm{d}x')$. -/
def bellmanStateActionVal (M : StandardMDP X A) (v : BoundedMeasurable X) (x : X) (a : A) : ℝ :=
  M.r x a + M.β * ∫ x', v x' ∂M.P x a

lemma bellmanStateActionVal_def (M : StandardMDP X A) (v : BoundedMeasurable X) (x : X) (a : A) :
    M.bellmanStateActionVal v x a = M.r x a + M.β * ∫ x', v x' ∂M.P x a := rfl

lemma continuousOn_bellmanStateActionVal_ofContinuous (M : StandardMDP X A) (v : X →ᵇ ℝ) :
    ContinuousOn
      (fun p : X × A ↦ M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) p.1 p.2)
      M.graph :=
  M.hr_cont.add (continuousOn_const.mul (M.hP_feller v))

/-- Pointwise Bellman operator
$(Tv)(x) = \max_{a \in \Gamma(x)} \{r(x, a) + \beta \int v(x')\,P(x, a, \mathrm{d}x')\}$
(Equation `\label{eq:bop}`). -/
def bellmanOp (M : StandardMDP X A) (v : BoundedMeasurable X) (x : X) : ℝ :=
  sSup ((fun a : A ↦ M.bellmanStateActionVal v x a) '' M.Γ x)

lemma bellmanOp_def (M : StandardMDP X A) (v : BoundedMeasurable X) (x : X) :
    M.bellmanOp v x = sSup ((fun a : A ↦ M.bellmanStateActionVal v x a) '' M.Γ x) := rfl

lemma bddAbove_bellmanStateActionVal_image (M : StandardMDP X A) (v : BoundedMeasurable X)
    (x : X) : BddAbove ((fun a : A ↦ M.bellmanStateActionVal v x a) '' M.Γ x) := by
  obtain ⟨Cr, hCr⟩ := M.hr_bdd
  refine ⟨Cr + M.β * ‖v‖, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hP : IsProbabilityMeasure (M.P x a) := M.hP_prob x a ha
  have hint : |∫ x', v x' ∂M.P x a| ≤ ‖v‖ := by
    have hb : ∀ᵐ x' ∂M.P x a, ‖v x'‖ ≤ ‖v‖ :=
      ae_of_all (M.P x a) fun x' ↦ by simpa [Real.norm_eq_abs] using v.abs_apply_le_norm x'
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
  calc M.r x a + M.β * ∫ x', v x' ∂M.P x a
      ≤ |M.r x a| + M.β * |∫ x', v x' ∂M.P x a| :=
        add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) M.hβ_pos.le)
    _ ≤ Cr + M.β * ‖v‖ :=
        add_le_add (hCr x a ha) (mul_le_mul_of_nonneg_left hint M.hβ_pos.le)

lemma bellmanStateActionVal_le_bellmanOp (M : StandardMDP X A) (v : BoundedMeasurable X)
    {x : X} {a : A} (ha : a ∈ M.Γ x) :
    M.bellmanStateActionVal v x a ≤ M.bellmanOp v x :=
  le_csSup (M.bddAbove_bellmanStateActionVal_image v x) ⟨a, ha, rfl⟩

lemma bellmanOp_mono (M : StandardMDP X A) {v w : BoundedMeasurable X} (hvw : v ≤ w) (x : X) :
    M.bellmanOp v x ≤ M.bellmanOp w x := by
  obtain ⟨a₀, ha₀⟩ := M.hΓ_nonempty x
  refine csSup_le ⟨M.bellmanStateActionVal v x a₀, a₀, ha₀, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  refine (add_le_add_right ?_ _).trans (M.bellmanStateActionVal_le_bellmanOp w ha)
  have hP : IsProbabilityMeasure (M.P x a) := M.hP_prob x a ha
  exact mul_le_mul_of_nonneg_left
    (integral_mono (v.integrable (M.P x a)) (w.integrable (M.P x a)) hvw) M.hβ_pos.le

/-- Attainability of the supremum in `(Tv)(x)` for $v \in cb\mathsf{X}$ by compactness of
$\Gamma(x)$ and continuity on $\mathsf{G}$. -/
theorem exists_bellmanStateActionVal_eq_bellmanOp (M : StandardMDP X A) (v : X →ᵇ ℝ) (x : X) :
    ∃ a ∈ M.Γ x,
      M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x a =
        M.bellmanOp (BoundedMeasurable.ofContinuous v) x := by
  have hcont_sec : ContinuousOn (fun a : A ↦
      M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x a) (M.Γ x) :=
    (M.continuousOn_bellmanStateActionVal_ofContinuous v).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun a ha ↦ ha)
  obtain ⟨a, ha, hmax⟩ := (M.hΓ_compact x).exists_isMaxOn (M.hΓ_nonempty x) hcont_sec
  refine ⟨a, ha, le_antisymm (M.bellmanStateActionVal_le_bellmanOp _ ha) ?_⟩
  refine csSup_le ⟨_, a, ha, rfl⟩ ?_
  rintro _ ⟨b, hb, rfl⟩
  exact hmax hb

/-- Berge's maximum theorem for the Bellman operator: $T$ maps $cb\mathsf{X}$ into
$cb\mathsf{X}$. -/
theorem continuous_bellmanOp_ofContinuous (M : StandardMDP X A) (v : X →ᵇ ℝ) :
    Continuous (M.bellmanOp (BoundedMeasurable.ofContinuous v)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let F : X × A → ℝ :=
    fun p ↦ M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) p.1 p.2
  have hF_cont : ContinuousOn F M.graph := M.continuousOn_bellmanStateActionVal_ofContinuous v
  have h_upper : ∀ᶠ x in 𝓝 x₀,
      M.bellmanOp (BoundedMeasurable.ofContinuous v) x <
        M.bellmanOp (BoundedMeasurable.ofContinuous v) x₀ + ε := by
    have hopen_sub : IsOpen {p : M.graph |
        F p.1 < M.bellmanOp (BoundedMeasurable.ofContinuous v) x₀ + ε} :=
      isOpen_lt hF_cont.domRestrict continuous_const
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hopen_sub
    have hslice : {x₀} ×ˢ M.Γ x₀ ⊆ O := by
      rintro ⟨x, a⟩ ⟨hx0, ha⟩
      rw [mem_singleton_iff] at hx0
      subst hx0
      have hW : F (x, a) < M.bellmanOp (BoundedMeasurable.ofContinuous v) x + ε :=
        (M.bellmanStateActionVal_le_bellmanOp _ ha).trans_lt (lt_add_of_pos_right _ hε)
      have hmem : (⟨(x, a), ha⟩ : M.graph) ∈ {p : M.graph |
          F p.1 < M.bellmanOp (BoundedMeasurable.ofContinuous v) x + ε} := hW
      rw [← hOeq] at hmem
      exact hmem
    obtain ⟨U₀, V₀, hU₀, hV₀, hx₀U₀, hΓV₀, hUV₀⟩ :=
      generalized_tube_lemma isCompact_singleton (M.hΓ_compact x₀) hO hslice
    have hV₀_nhds : V₀ ∈ 𝓝ˢ (M.Γ x₀) := hV₀.mem_nhdsSet.mpr hΓV₀
    have huhc := upperHemicontinuousAt_iff.mp (M.hΓ_uhc x₀) V₀ hV₀_nhds
    filter_upwards [hU₀.mem_nhds (hx₀U₀ rfl), huhc] with x hxU₀ hxV₀
    obtain ⟨a, ha, hmax⟩ := M.exists_bellmanStateActionVal_eq_bellmanOp v x
    rw [← hmax]
    have haV₀ : a ∈ V₀ := subset_of_mem_nhdsSet hxV₀ ha
    have hxaO : (x, a) ∈ O := hUV₀ ⟨hxU₀, haV₀⟩
    have hmem : (⟨(x, a), ha⟩ : M.graph) ∈ Subtype.val ⁻¹' O := hxaO
    rw [hOeq] at hmem
    exact hmem
  have h_lower : ∀ᶠ x in 𝓝 x₀,
      M.bellmanOp (BoundedMeasurable.ofContinuous v) x₀ - ε <
        M.bellmanOp (BoundedMeasurable.ofContinuous v) x := by
    obtain ⟨a₀, ha₀, hmax₀⟩ := M.exists_bellmanStateActionVal_eq_bellmanOp v x₀
    have hopen_sub : IsOpen {p : M.graph |
        M.bellmanOp (BoundedMeasurable.ofContinuous v) x₀ - ε < F p.1} :=
      isOpen_lt continuous_const hF_cont.domRestrict
    obtain ⟨O', hO', hO'eq⟩ := isOpen_induced_iff.mp hopen_sub
    have hxa₀O' : (x₀, a₀) ∈ O' := by
      have hmem : (⟨(x₀, a₀), ha₀⟩ : M.graph) ∈ {p : M.graph |
          M.bellmanOp (BoundedMeasurable.ofContinuous v) x₀ - ε < F p.1} := by
        dsimp only [mem_ofPred_eq, F]
        rw [hmax₀]
        exact sub_lt_self _ hε
      rw [← hO'eq] at hmem
      exact hmem
    have hO'_nhds : O' ∈ 𝓝 (x₀, a₀) := hO'.mem_nhds hxa₀O'
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hO'_nhds
    obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := hO'_nhds
    obtain ⟨V₂, hV₂sub, hV₂open, ha₀V₂⟩ := mem_nhds_iff.mp hV₁
    have hlhc := lowerHemicontinuousAt_iff.mp (M.hΓ_lhc x₀) V₂ hV₂open ⟨a₀, ha₀, ha₀V₂⟩
    filter_upwards [hU₁, hlhc] with x hxU₁ ⟨a, haΓ, haV₂⟩
    have hxaO' : (x, a) ∈ O' := hUV₁ ⟨hxU₁, hV₂sub haV₂⟩
    have hmem : (⟨(x, a), haΓ⟩ : M.graph) ∈ Subtype.val ⁻¹' O' := hxaO'
    rw [hO'eq] at hmem
    exact hmem.trans_le (M.bellmanStateActionVal_le_bellmanOp _ haΓ)
  have h_both := h_upper.and h_lower
  rw [Metric.eventually_nhds_iff] at h_both
  obtain ⟨δ, hδ, hδ_prop⟩ := h_both
  refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
  obtain ⟨hu, hl⟩ := hδ_prop hx
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The Bellman operator restricted to $cb\mathsf{X}$. -/
def bellmanOpCB (M : StandardMDP X A) (v : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (M.bellmanOp (BoundedMeasurable.ofContinuous v))
    (M.continuous_bellmanOp_ofContinuous v)
    (Classical.choose M.hr_bdd + M.β * ‖v‖)
    fun x ↦ by
      obtain ⟨a, ha, hmax⟩ := M.exists_bellmanStateActionVal_eq_bellmanOp v x
      rw [Real.norm_eq_abs, ← hmax, bellmanStateActionVal_def]
      have hCr := Classical.choose_spec M.hr_bdd
      have hP : IsProbabilityMeasure (M.P x a) := M.hP_prob x a ha
      have hint : |∫ x', (BoundedMeasurable.ofContinuous v) x' ∂M.P x a| ≤ ‖v‖ := by
        have hb : ∀ᵐ x' ∂M.P x a, ‖v x'‖ ≤ ‖v‖ :=
          ae_of_all (M.P x a) fun x' ↦ by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm x'
        simpa [Real.norm_eq_abs, BoundedMeasurable.ofContinuous_apply] using
          norm_integral_le_of_norm_le_const hb
      calc |M.r x a + M.β * ∫ x', (BoundedMeasurable.ofContinuous v) x' ∂M.P x a|
          ≤ |M.r x a| + |M.β * ∫ x', (BoundedMeasurable.ofContinuous v) x' ∂M.P x a| :=
            abs_add_le _ _
        _ = |M.r x a| + M.β * |∫ x', (BoundedMeasurable.ofContinuous v) x' ∂M.P x a| := by
            rw [abs_mul, abs_of_nonneg M.hβ_pos.le]
        _ ≤ Classical.choose M.hr_bdd + M.β * ‖v‖ :=
            add_le_add (hCr x a ha) (mul_le_mul_of_nonneg_left hint M.hβ_pos.le)

@[simp, grind =]
lemma bellmanOpCB_apply (M : StandardMDP X A) (v : X →ᵇ ℝ) (x : X) :
    M.bellmanOpCB v x = M.bellmanOp (BoundedMeasurable.ofContinuous v) x := rfl

lemma dist_bellmanOp_le (M : StandardMDP X A) (v w : BoundedMeasurable X) (x : X) :
    |M.bellmanOp v x - M.bellmanOp w x| ≤ M.β * ‖v - w‖ := by
  have h1 : ∀ a ∈ M.Γ x,
      M.bellmanStateActionVal v x a ≤ M.bellmanOp w x + M.β * ‖v - w‖ := fun a ha ↦ by
    have hP : IsProbabilityMeasure (M.P x a) := M.hP_prob x a ha
    have hint : ∫ x', v x' ∂M.P x a - ∫ x', w x' ∂M.P x a ≤ ‖v - w‖ := by
      rw [← integral_sub (v.integrable (M.P x a)) (w.integrable (M.P x a))]
      have hb : ∀ᵐ x' ∂M.P x a, ‖v x' - w x'‖ ≤ ‖v - w‖ :=
        ae_of_all (M.P x a) fun x' ↦ by
          simpa [Real.norm_eq_abs, BoundedMeasurable.sub_apply] using (v - w).abs_apply_le_norm x'
      exact (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb)
    have hle : M.bellmanStateActionVal v x a ≤ M.bellmanStateActionVal w x a + M.β * ‖v - w‖ := by
      simp only [bellmanStateActionVal_def]
      linarith [mul_le_mul_of_nonneg_left hint M.hβ_pos.le]
    exact hle.trans (add_le_add_left (M.bellmanStateActionVal_le_bellmanOp w ha) _)
  have h2 : ∀ a ∈ M.Γ x,
      M.bellmanStateActionVal w x a ≤ M.bellmanOp v x + M.β * ‖v - w‖ := fun a ha ↦ by
    have hP : IsProbabilityMeasure (M.P x a) := M.hP_prob x a ha
    have hint : ∫ x', w x' ∂M.P x a - ∫ x', v x' ∂M.P x a ≤ ‖v - w‖ := by
      rw [← integral_sub (w.integrable (M.P x a)) (v.integrable (M.P x a))]
      have hb : ∀ᵐ x' ∂M.P x a, ‖w x' - v x'‖ ≤ ‖v - w‖ :=
        ae_of_all (M.P x a) fun x' ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (v - w).abs_apply_le_norm x'
      exact (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb)
    have hle : M.bellmanStateActionVal w x a ≤ M.bellmanStateActionVal v x a + M.β * ‖v - w‖ := by
      simp only [bellmanStateActionVal_def]
      linarith [mul_le_mul_of_nonneg_left hint M.hβ_pos.le]
    exact hle.trans (add_le_add_left (M.bellmanStateActionVal_le_bellmanOp v ha) _)
  obtain ⟨a₀, ha₀⟩ := M.hΓ_nonempty x
  have hsup1 : M.bellmanOp v x ≤ M.bellmanOp w x + M.β * ‖v - w‖ := by
    refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h1 a ha
  have hsup2 : M.bellmanOp w x ≤ M.bellmanOp v x + M.β * ‖v - w‖ := by
    refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h2 a ha
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem contractingWith_bellmanOpCB (M : StandardMDP X A) :
    ContractingWith ⟨M.β, M.hβ_pos.le⟩ M.bellmanOpCB := by
  refine ⟨M.hβ_lt, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  refine (BoundedContinuousFunction.dist_le (mul_nonneg M.hβ_pos.le dist_nonneg)).mpr fun x ↦ ?_
  rw [Real.dist_eq, bellmanOpCB_apply, bellmanOpCB_apply]
  have hdiff : BoundedMeasurable.ofContinuous v - BoundedMeasurable.ofContinuous w =
      BoundedMeasurable.ofContinuous (v - w) := by ext y; rfl
  calc |M.bellmanOp (BoundedMeasurable.ofContinuous v) x -
        M.bellmanOp (BoundedMeasurable.ofContinuous w) x|
      ≤ M.β * ‖BoundedMeasurable.ofContinuous v - BoundedMeasurable.ofContinuous w‖ :=
        M.dist_bellmanOp_le _ _ x
    _ = M.β * ‖v - w‖ := by rw [hdiff, BoundedMeasurable.norm_ofContinuous]
    _ = M.β * dist v w := by rw [dist_eq_norm]

/-- The unique fixed point of the Bellman operator in $cb\mathsf{X}$. -/
def bellmanFixedPointCB (M : StandardMDP X A) : X →ᵇ ℝ :=
  (M.contractingWith_bellmanOpCB).fixedPoint M.bellmanOpCB

theorem bellmanOpCB_bellmanFixedPointCB (M : StandardMDP X A) :
    M.bellmanOpCB M.bellmanFixedPointCB = M.bellmanFixedPointCB :=
  (M.contractingWith_bellmanOpCB).fixedPoint_isFixedPt

/-- The argmax correspondence $x \mapsto \{a \in \Gamma(x) : F_v(x, a) = (Tv)(x)\}$ for
$v \in cb\mathsf{X}$. -/
def argmaxCorrespondence (M : StandardMDP X A) (v : X →ᵇ ℝ) (x : X) : Set A :=
  {a ∈ M.Γ x |
    M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x a =
      M.bellmanOp (BoundedMeasurable.ofContinuous v) x}

lemma argmaxCorrespondence_nonempty (M : StandardMDP X A) (v : X →ᵇ ℝ) (x : X) :
    (M.argmaxCorrespondence v x).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := M.exists_bellmanStateActionVal_eq_bellmanOp v x
  exact ⟨a, ha, hmax⟩

lemma argmaxCorrespondence_isCompact (M : StandardMDP X A) (v : X →ᵇ ℝ) (x : X) :
    IsCompact (M.argmaxCorrespondence v x) := by
  have hcont : ContinuousOn (fun a : A ↦
      M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x a) (M.Γ x) :=
    (M.continuousOn_bellmanStateActionVal_ofContinuous v).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun a ha ↦ ha)
  have hclosed_sub : IsClosed {p : M.Γ x |
      M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x p.1 =
        M.bellmanOp (BoundedMeasurable.ofContinuous v) x} :=
    isClosed_eq hcont.domRestrict continuous_const
  obtain ⟨F, hF_closed, hFeq⟩ := isClosed_induced_iff.mp hclosed_sub
  have heq2 : M.argmaxCorrespondence v x = M.Γ x ∩ F := by
    ext a
    simp only [argmaxCorrespondence, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨ha, hmax⟩
      refine ⟨ha, ?_⟩
      have hmem : (⟨a, ha⟩ : M.Γ x) ∈ {p : M.Γ x |
          M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x p.1 =
            M.bellmanOp (BoundedMeasurable.ofContinuous v) x} := hmax
      rw [← hFeq] at hmem
      exact hmem
    · rintro ⟨ha, haF⟩
      refine ⟨ha, ?_⟩
      have hmem : (⟨a, ha⟩ : M.Γ x) ∈ Subtype.val ⁻¹' F := haF
      rw [hFeq] at hmem
      exact hmem
  rw [heq2]
  exact (M.hΓ_compact x).inter_right hF_closed

lemma isClosed_preimage_argmaxCorrespondence_of_isClosed (M : StandardMDP X A) (v : X →ᵇ ℝ)
    {K : Set A} (hK : IsClosed K) :
    IsClosed (SetValuedMap.preimage (M.argmaxCorrespondence v) K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  have hex_a : ∀ n, ∃ a, a ∈ M.argmaxCorrespondence v (u n) ∧ a ∈ K := fun n ↦ hu n
  choose a ha using hex_a
  have haΓ : ∀ n, a n ∈ M.Γ (u n) := fun n ↦ (ha n).1.1
  have haeq : ∀ n,
      M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) (u n) (a n) =
        M.bellmanOp (BoundedMeasurable.ofContinuous v) (u n) := fun n ↦ (ha n).1.2
  have haK : ∀ n, a n ∈ K := fun n ↦ (ha n).2
  have hdist_zero : Tendsto (fun n ↦ Metric.infDist (a n) (M.Γ x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hthick : Metric.thickening ε (M.Γ x) ∈ 𝓝ˢ (M.Γ x) :=
      Metric.isOpen_thickening.mem_nhdsSet.mpr (Metric.self_subset_thickening hε (M.Γ x))
    have hev : ∀ᶠ n in atTop, Metric.thickening ε (M.Γ x) ∈ 𝓝ˢ (M.Γ (u n)) :=
      hlim.eventually (upperHemicontinuousAt_iff.mp (M.hΓ_uhc x) _ hthick)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    have ha_th : a n ∈ Metric.thickening ε (M.Γ x) := subset_of_mem_nhdsSet (hN n hn) (haΓ n)
    rw [Metric.mem_thickening_iff] at ha_th
    obtain ⟨b, hbΓ, hdist_ab⟩ := ha_th
    exact (Metric.infDist_le_dist_of_mem hbΓ).trans_lt hdist_ab
  have hex_b : ∀ n, ∃ b ∈ M.Γ x,
      dist (a n) b ≤ Metric.infDist (a n) (M.Γ x) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : Metric.infDist (a n) (M.Γ x) <
        Metric.infDist (a n) (M.Γ x) + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨b, hbΓ, hdb⟩ := (Metric.infDist_lt_iff (M.hΓ_nonempty x)).mp hlt
    exact ⟨b, hbΓ, hdb.le⟩
  choose b hbΓ hdb using hex_b
  obtain ⟨a₀, ha₀Γ, φ, hφ_mono, hφ_lim⟩ := (M.hΓ_compact x).tendsto_subseq hbΓ
  have haφ_lim : Tendsto (a ∘ φ) atTop (𝓝 a₀) := by
    rw [Metric.tendsto_atTop] at hφ_lim hdist_zero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hdist_zero (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (3 / ε)
    refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : N₂ ≤ φ k := ((le_max_left _ _).trans ((le_max_right _ _).trans hk)).trans
      (hφ_mono.id_le k)
    have hk3 : N₃ ≤ φ k := ((le_max_right _ _).trans ((le_max_right _ _).trans hk)).trans
      (hφ_mono.id_le k)
    have h1 : dist (b (φ k)) a₀ < ε / 3 := hN₁ k hk1
    have h2 : Metric.infDist (a (φ k)) (M.Γ x) < ε / 3 := by
      have := hN₂ (φ k) hk2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at this
      exact this
    have h3 : 1 / ((φ k : ℝ) + 1) < ε / 3 := by
      have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hN3_le : (N₃ : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hk3
      have hmul : 3 < ε * ((φ k : ℝ) + 1) := by
        calc (3 : ℝ) = ε * (3 / ε) := by field_simp
          _ < ε * ((φ k : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) hε
      linarith
    calc dist (a (φ k)) a₀ ≤ dist (a (φ k)) (b (φ k)) + dist (b (φ k)) a₀ := dist_triangle _ _ _
      _ ≤ (Metric.infDist (a (φ k)) (M.Γ x) + 1 / ((φ k : ℝ) + 1)) + dist (b (φ k)) a₀ :=
        add_le_add (hdb (φ k)) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have ha₀K : a₀ ∈ K :=
    hK.mem_of_tendsto haφ_lim (eventually_atTop.mpr ⟨0, fun k _ ↦ haK (φ k)⟩)
  have hpair_lim : Tendsto (fun k ↦ (u (φ k), a (φ k))) atTop (𝓝 (x, a₀)) :=
    (hlim.comp hφ_mono.tendsto_atTop).prodMk_nhds haφ_lim
  have hpair_mem : ∀ k, (u (φ k), a (φ k)) ∈ M.graph := fun k ↦ haΓ (φ k)
  have hF_lim : Tendsto (fun k ↦
      M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) (u (φ k)) (a (φ k)))
      atTop (𝓝 (M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x a₀)) :=
    ((M.continuousOn_bellmanStateActionVal_ofContinuous v).continuousWithinAt ha₀Γ).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
        (eventually_atTop.mpr ⟨0, fun k _ ↦ hpair_mem k⟩))
  have hT_lim : Tendsto (fun k ↦
      M.bellmanOp (BoundedMeasurable.ofContinuous v) (u (φ k)))
      atTop (𝓝 (M.bellmanOp (BoundedMeasurable.ofContinuous v) x)) :=
    ((M.continuous_bellmanOp_ofContinuous v).tendsto x).comp (hlim.comp hφ_mono.tendsto_atTop)
  have heq_sub :
      (fun k ↦ M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) (u (φ k)) (a (φ k))) =
        (fun k ↦ M.bellmanOp (BoundedMeasurable.ofContinuous v) (u (φ k))) :=
    funext fun k ↦ haeq (φ k)
  rw [heq_sub] at hF_lim
  have hmax₀ : M.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) x a₀ =
      M.bellmanOp (BoundedMeasurable.ofContinuous v) x := tendsto_nhds_unique hF_lim hT_lim
  exact ⟨a₀, ⟨ha₀Γ, hmax₀⟩, ha₀K⟩

/-- The optimal value function $v^*(x) = \sup_{\sigma \in \Sigma} v_\sigma(x)$ of the MDP. -/
def valueFunction [SecondCountableTopology A] (M : StandardMDP X A) (x : X) : ℝ :=
  ⨆ σ : FeasiblePolicy M, M.lifetimeValue σ x

lemma valueFunction_def [SecondCountableTopology A] (M : StandardMDP X A) (x : X) :
    M.valueFunction x = ⨆ σ : FeasiblePolicy M, M.lifetimeValue σ x := rfl

/-- A feasible policy $\sigma \in \Sigma$ is optimal if $v_\sigma(x) = v^*(x)$ for all
$x \in \mathsf{X}$. -/
def IsOptimalPolicy [SecondCountableTopology A] (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    Prop :=
  ∀ x : X, M.lifetimeValue σ x = M.valueFunction x

lemma isOptimalPolicy_iff [SecondCountableTopology A] (M : StandardMDP X A)
    (σ : FeasiblePolicy M) :
    M.IsOptimalPolicy σ ↔ ∀ x : X, M.lifetimeValue σ x = M.valueFunction x := Iff.rfl

end BellmanOperator

section MeasurableSelectionAndOptimality

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]

theorem isEffrosMeasurable_argmaxCorrespondence (M : StandardMDP X A) (v : X →ᵇ ℝ) :
    IsEffrosMeasurable (M.argmaxCorrespondence v) := by
  rw [isEffrosMeasurable_iff]
  intro U hU
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense A
  have : Countable D := hD_count.to_subtype
  let ι := {p : D × ℚ // 0 < (p.2 : ℝ) ∧ Metric.closedBall (p.1 : A) p.2 ⊆ U}
  have : Countable ι := Subtype.countable
  have hU_eq : U = ⋃ p : ι, Metric.closedBall (p.1.1 : A) p.1.2 := by
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hyU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by linarith)
      have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      obtain ⟨d, hyd, hdD⟩ := Metric.dense_iff.mp hD_dense y (q : ℝ) hq_real
      have hcb : Metric.closedBall d (q : ℝ) ⊆ U := fun z hz ↦ by
        apply hball
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hz
        calc dist z y ≤ dist z d + dist d y := dist_triangle _ _ _
          _ ≤ (q : ℝ) + dist d y := add_le_add hz le_rfl
          _ < (q : ℝ) + (q : ℝ) := add_lt_add_right hyd _
          _ < ε := by linarith
      refine ⟨⟨(⟨d, hdD⟩, q), hq_real, hcb⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hyd.le
    · rintro ⟨p, hy⟩
      exact p.2.2 hy
  rw [hU_eq, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun p ↦ ?_
  have hcl := M.isClosed_preimage_argmaxCorrespondence_of_isClosed v
    (Metric.isClosed_closedBall (x := (p.1.1 : A)) (ε := (p.1.2 : ℝ)))
  exact hcl.measurableSet

/-- Measurable greedy selector $\sigma_v \in \Sigma$ maximizing the Bellman objective for
$v \in cb\mathsf{X}$. -/
def greedyPolicy (M : StandardMDP X A) (v : X →ᵇ ℝ) : FeasiblePolicy M where
  toFun := MeasureTheory.measurableSelection
    (M.argmaxCorrespondence_nonempty v)
    (fun x ↦ (M.argmaxCorrespondence_isCompact v x).isClosed)
    (M.isEffrosMeasurable_argmaxCorrespondence v)
  measurable' := MeasureTheory.measurable_measurableSelection _ _ _
  mem_Γ x := (MeasureTheory.measurableSelection_mem
    (M.argmaxCorrespondence_nonempty v)
    (fun x ↦ (M.argmaxCorrespondence_isCompact v x).isClosed)
    (M.isEffrosMeasurable_argmaxCorrespondence v) x).1

lemma policyOp_greedyPolicy (M : StandardMDP X A) (v : X →ᵇ ℝ) :
    M.policyOp (M.greedyPolicy v) (BoundedMeasurable.ofContinuous v) =
      BoundedMeasurable.ofContinuous (M.bellmanOpCB v) := by
  ext x
  have hmem := MeasureTheory.measurableSelection_mem
    (M.argmaxCorrespondence_nonempty v)
    (fun x ↦ (M.argmaxCorrespondence_isCompact v x).isClosed)
    (M.isEffrosMeasurable_argmaxCorrespondence v) x
  exact hmem.2

/-- The greedy policy for `bellmanFixedPointCB` attains `bellmanFixedPointCB` as its lifetime
value. -/
theorem lifetimeValue_greedy_bellmanFixedPointCB (M : StandardMDP X A) :
    M.lifetimeValue (M.greedyPolicy M.bellmanFixedPointCB) =
      BoundedMeasurable.ofContinuous M.bellmanFixedPointCB := by
  symm
  refine M.eq_lifetimeValue_of_fixedPt (M.greedyPolicy M.bellmanFixedPointCB) ?_
  rw [M.policyOp_greedyPolicy M.bellmanFixedPointCB, M.bellmanOpCB_bellmanFixedPointCB]

/-- Every feasible policy is dominated pointwise by `bellmanFixedPointCB`. -/
theorem lifetimeValue_le_bellmanFixedPointCB (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    M.lifetimeValue σ ≤ BoundedMeasurable.ofContinuous M.bellmanFixedPointCB := by
  refine M.lifetimeValue_le_of_policyOp_le σ fun x ↦ ?_
  have hle : M.policyOp σ (BoundedMeasurable.ofContinuous M.bellmanFixedPointCB) x ≤
      M.bellmanOpCB M.bellmanFixedPointCB x :=
    M.bellmanStateActionVal_le_bellmanOp _ (σ.mem x)
  rw [M.bellmanOpCB_bellmanFixedPointCB] at hle
  exact hle

/-- The optimal value function $v^*$ coincides everywhere with `bellmanFixedPointCB`. -/
theorem valueFunction_eq_bellmanFixedPointCB (M : StandardMDP X A) (x : X) :
    M.valueFunction x = M.bellmanFixedPointCB x := by
  let σ₀ := M.greedyPolicy M.bellmanFixedPointCB
  have : Nonempty (FeasiblePolicy M) := ⟨σ₀⟩
  have hbdd : BddAbove (Set.range fun σ : FeasiblePolicy M ↦ M.lifetimeValue σ x) := by
    refine ⟨M.bellmanFixedPointCB x, ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact M.lifetimeValue_le_bellmanFixedPointCB σ x
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun σ ↦ M.lifetimeValue_le_bellmanFixedPointCB σ x
  · rw [valueFunction_def]
    calc M.bellmanFixedPointCB x = M.lifetimeValue σ₀ x := by
          rw [M.lifetimeValue_greedy_bellmanFixedPointCB, BoundedMeasurable.ofContinuous_apply]
      _ ≤ ⨆ σ : FeasiblePolicy M, M.lifetimeValue σ x := le_ciSup hbdd σ₀

/-- **Proposition 2.1(a)**: the optimal value function $v^*$ is the unique fixed
point of the Bellman operator in $b\mathsf{X}$. -/
theorem bellmanOp_unique_fixedPoint (M : StandardMDP X A) :
    (∀ x : X, M.bellmanOp (BoundedMeasurable.ofContinuous M.bellmanFixedPointCB) x =
      M.valueFunction x) ∧
    (∀ v : BoundedMeasurable X, (∀ x : X, M.bellmanOp v x = v x) →
      ∀ x : X, v x = M.valueFunction x) := by
  refine ⟨fun x ↦ ?_, fun v hv x ↦ ?_⟩
  · rw [← bellmanOpCB_apply, M.bellmanOpCB_bellmanFixedPointCB,
      M.valueFunction_eq_bellmanFixedPointCB]
  · rw [M.valueFunction_eq_bellmanFixedPointCB]
    have hv_eq : v = BoundedMeasurable.ofContinuous M.bellmanFixedPointCB := by
      have hcontr : ‖v - BoundedMeasurable.ofContinuous M.bellmanFixedPointCB‖ ≤
          M.β * ‖v - BoundedMeasurable.ofContinuous M.bellmanFixedPointCB‖ := by
        refine BoundedMeasurable.norm_le_of_forall_abs_le
          (mul_nonneg M.hβ_pos.le (norm_nonneg _)) fun y ↦ ?_
        rw [BoundedMeasurable.sub_apply, ← hv y]
        have hfix : (BoundedMeasurable.ofContinuous M.bellmanFixedPointCB) y =
            M.bellmanOp (BoundedMeasurable.ofContinuous M.bellmanFixedPointCB) y := by
          rw [BoundedMeasurable.ofContinuous_apply]
          conv_lhs => rw [← M.bellmanOpCB_bellmanFixedPointCB]
          rfl
        rw [hfix]
        exact M.dist_bellmanOp_le v (BoundedMeasurable.ofContinuous M.bellmanFixedPointCB) y
      have hzero : ‖v - BoundedMeasurable.ofContinuous M.bellmanFixedPointCB‖ = 0 := by
        nlinarith [norm_nonneg (v - BoundedMeasurable.ofContinuous M.bellmanFixedPointCB), M.hβ_lt]
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    rw [hv_eq, BoundedMeasurable.ofContinuous_apply]

/-- **Proposition 2.1(b)**: the value function $v^*$ belongs to $cb\mathsf{X}$. -/
theorem valueFunction_mem_cb (M : StandardMDP X A) :
    ∃ v : X →ᵇ ℝ, ∀ x : X, v x = M.valueFunction x :=
  ⟨M.bellmanFixedPointCB, fun x ↦ (M.valueFunction_eq_bellmanFixedPointCB x).symm⟩

/-- **Proposition 2.1(c)**: at least one optimal policy exists. -/
theorem exists_optimalPolicy (M : StandardMDP X A) :
    ∃ σ : FeasiblePolicy M, M.IsOptimalPolicy σ := by
  refine ⟨M.greedyPolicy M.bellmanFixedPointCB, fun x ↦ ?_⟩
  rw [M.lifetimeValue_greedy_bellmanFixedPointCB, BoundedMeasurable.ofContinuous_apply,
    M.valueFunction_eq_bellmanFixedPointCB]

/-- **Lemma 2.2**: if $\sigma \in \Sigma$ and $v_\sigma(x) = v^*(x)$, then
$\int (v^*(x') - v_\sigma(x'))\,P_\sigma^n(x, \mathrm{d}x') = 0$ for every $n \in \mathbb{N}$. -/
theorem iter_integral_valueFunction_sub_eq_zero (M : StandardMDP X A) (σ : FeasiblePolicy M)
    {x : X} (hx : M.lifetimeValue σ x = M.valueFunction x) (n : ℕ) :
    ∫ x', (M.valueFunction x' - M.lifetimeValue σ x') ∂((M.kernelPolicy σ ^ n) x) = 0 := by
  let vstar : BoundedMeasurable X := BoundedMeasurable.ofContinuous M.bellmanFixedPointCB
  have hvstar_eq : ∀ y : X, vstar y = M.valueFunction y := fun y ↦ by
    rw [BoundedMeasurable.ofContinuous_apply, M.valueFunction_eq_bellmanFixedPointCB]
  have hle : M.lifetimeValue σ ≤ vstar := M.lifetimeValue_le_bellmanFixedPointCB σ
  have hchain : M.lifetimeValue σ ≤ (M.policyOp σ)^[n] vstar ∧
      (M.policyOp σ)^[n] vstar ≤ vstar := by
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← Function.iterate_fixed (M.policyOp_lifetimeValue σ) n]
      exact M.policyOp_iterate_mono σ n hle
    · induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine (M.policyOp_mono σ ih).trans fun y ↦ ?_
        have hstep : M.policyOp σ vstar y ≤ M.bellmanOpCB M.bellmanFixedPointCB y :=
          M.bellmanStateActionVal_le_bellmanOp _ (σ.mem y)
        rw [M.bellmanOpCB_bellmanFixedPointCB] at hstep
        exact hstep
  have htx : (M.policyOp σ)^[n] vstar x = M.lifetimeValue σ x := by
    refine le_antisymm ?_ (hchain.1 x)
    calc (M.policyOp σ)^[n] vstar x ≤ vstar x := hchain.2 x
      _ = M.valueFunction x := hvstar_eq x
      _ = M.lifetimeValue σ x := hx.symm
  have hdiff_iter :
      (M.policyOp σ)^[n] vstar x - (M.policyOp σ)^[n] (M.lifetimeValue σ) x =
        M.β ^ n * ((markovOp (M.kernelPolicy σ) ^ n) (vstar - M.lifetimeValue σ)) x := by
    rw [M.policyOp_iterate_eq σ n vstar, M.policyOp_iterate_eq σ n (M.lifetimeValue σ)]
    simp only [BoundedMeasurable.add_apply, BoundedMeasurable.smul_apply, map_sub,
      BoundedMeasurable.sub_apply]
    ring
  rw [Function.iterate_fixed (M.policyOp_lifetimeValue σ) n, htx, sub_self] at hdiff_iter
  have hβn_ne : M.β ^ n ≠ 0 := pow_ne_zero n M.hβ_pos.ne'
  have hPn_zero : ((markovOp (M.kernelPolicy σ) ^ n) (vstar - M.lifetimeValue σ)) x = 0 := by
    rcases mul_eq_zero.mp hdiff_iter.symm with h0 | h0
    · exact False.elim (hβn_ne h0)
    · exact h0
  rw [markovOp_pow_apply] at hPn_zero
  simpa [BoundedMeasurable.sub_apply, hvstar_eq] using hPn_zero

/-- **Lemma 2.2**: series form
$\sum_{n \in \mathbb{N}} \int (v^*(x') - v_\sigma(x'))\,P_\sigma^n(x, \mathrm{d}x') = 0$. -/
theorem tsum_iter_integral_valueFunction_sub_eq_zero (M : StandardMDP X A) (σ : FeasiblePolicy M)
    {x : X} (hx : M.lifetimeValue σ x = M.valueFunction x) :
    (∑' n : ℕ, ∫ x', (M.valueFunction x' - M.lifetimeValue σ x') ∂((M.kernelPolicy σ ^ n) x)) =
      0 := by
  simp_rw [M.iter_integral_valueFunction_sub_eq_zero σ hx]
  exact tsum_zero

end MeasurableSelectionAndOptimality

end StandardMDP

end Papers.arxiv_2411_11062
