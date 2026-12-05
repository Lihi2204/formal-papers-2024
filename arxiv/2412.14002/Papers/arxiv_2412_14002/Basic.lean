module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis D. Grontas, Anastasios Tsiamis,
   John Lygeros, "Operator Splitting for Convex Constrained Markov Decision Processes",
   arXiv:2412.14002, https://arxiv.org/abs/2412.14002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Tabular MDPs, Occupancy Polytope, and Convex-Constrained MDPs

Formalization of Section II (Preliminaries and Problem Formulation) and the composite splitting
formulation of Section III of Grontas, Tsiamis, and Lygeros, *Operator Splitting for Convex
Constrained Markov Decision Processes* (`arXiv:2412.14002`), built over the canonical discounted
Markov decision process, polyhedral geometry, and Hilbert variational infrastructure of `Mathlib`,
`TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2412_14002.StateActionSpace`, `Papers.arxiv_2412_14002.StateSpace`,
  `Papers.arxiv_2412_14002.TabularMDP`, `Papers.arxiv_2412_14002.costVec`,
  `Papers.arxiv_2412_14002.initDistVec`: canonical finite-dimensional Euclidean carriers and
  infinite-horizon discounted tabular MDP data.
- `Papers.arxiv_2412_14002.policyStateValue`, `Papers.arxiv_2412_14002.policyExpectedValue`:
  normalized discounted state and expected policy value functions.
- `Papers.arxiv_2412_14002.occupancySet`,
  `Papers.arxiv_2412_14002.occupancySet_isConvexPolyhedron`,
  `Papers.arxiv_2412_14002.occupancySet_isCompact`: normalized discounted occupancy measure
  polytope and its nonemptiness, closedness, convexity, compactness, and polyhedral structure.
- `Papers.arxiv_2412_14002.policyOccupancy`, `Papers.arxiv_2412_14002.occupancyPolicy`,
  `Papers.arxiv_2412_14002.policyExpectedValue_eq_inner_policyOccupancy`,
  `Papers.arxiv_2412_14002.policyOccupancy_occupancyPolicy_of_mem`,
  `Papers.arxiv_2412_14002.mem_occupancySet_iff_exists_policy`: bidirectional policy–occupancy
  correspondence and linear objective equivalence.
- `Papers.arxiv_2412_14002.ConstrainedMDP`,
  `Papers.arxiv_2412_14002.IsCmdpOptimalOccupancy`,
  `Papers.arxiv_2412_14002.cmdpPrimalF`, `Papers.arxiv_2412_14002.cmdpPrimalG`: convex
  constrained MDP under Standing Assumption 1 and its composite splitting into proper, convex,
  lower semicontinuous extended-real functionals.
- `Papers.arxiv_2412_14002.polytopicConstraintSet`,
  `Papers.arxiv_2412_14002.lpBallConstraintSet`,
  `Papers.arxiv_2412_14002.entropyConstraintSet`,
  `Papers.arxiv_2412_14002.unrepairedEntropyConstraintSet`,
  `Papers.arxiv_2412_14002.not_convex_unrepairedEntropyConstraintSet`,
  `Papers.arxiv_2412_14002.robustCostConstraintSet`: constraint sets from Examples 1–4.

## Source correspondence

Corresponds to `oscmdp_arxiv.tex`:
- Section II.A, Equations (1)–(4) (lines 179–238): `TabularMDP`, `policyStateValue`,
  `policyExpectedValue`, `occupancySet`, `policyOccupancy`, `occupancyPolicy`,
  `policyExpectedValue_eq_inner_policyOccupancy`, `mem_occupancySet_iff_exists_policy`.
- Section II.B, Equation (5), Standing Assumption 1 (`\label{stassumption:setc}`, lines 240–262):
  `ConstrainedMDP`, `IsCmdpOptimalOccupancy`.
- Section II.B, Examples 1–4 (lines 263–293): `polytopicConstraintSet`, `lpBallConstraintSet`,
  `entropyConstraintSet`, `unrepairedEntropyConstraintSet`, `robustCostConstraintSet`.
- Section III, Equation (7) (lines 316–321): `cmdpPrimalF`, `cmdpPrimalG`.

## Formalization Notes

- Section II.B, Example 3 (line 283) writes the entropy constraint as
  `\{ d \in \mathbb{R}^{SA} \mid \sum_{s,a} d(s,a) \log(d(s,a)) \ge \varepsilon \}` and calls it
  convex. Since $x \mapsto x \log x$ is strictly convex on $[0, \infty)$, its superlevel set is
  non-convex (`not_convex_unrepairedEntropyConstraintSet` on `Fin 2 × Unit` for $\varepsilon = 0$).
  The intended Shannon entropy lower bound $H(d) = -\sum_{s,a} d(s,a) \log(d(s,a)) \ge \varepsilon$
  is formalized as `entropyConstraintSet` and proved closed and convex.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal InnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2412_14002

/-! ### Tabular Markov Decision Processes and Normalized Value Functions -/

/-- State-action Euclidean space $\mathbb{R}^{S \times A}$ equipped with the standard inner
product. -/
abbrev StateActionSpace (S A : Type*) := EuclideanSpace ℝ (S × A)

/-- State Euclidean space $\mathbb{R}^S$ equipped with the standard inner product. -/
abbrev StateSpace (S : Type*) := EuclideanSpace ℝ S

/-- Infinite-horizon discounted tabular Markov decision process $(\mathcal{S}, \mathcal{A}, P, c,
\gamma, \rho)$ with finite nonempty state and action sets and $\gamma \in (0, 1)$. -/
structure TabularMDP (S A : Type*) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] where
  /-- State transition kernel $P(\cdot \mid s, a) \in \Delta(\mathcal{S})$. -/
  P : S → A → PMF S
  /-- Stage cost function $c : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$. -/
  c : S → A → ℝ
  /-- Discount factor $\gamma \in (0, 1)$. -/
  γ : ℝ
  /-- Positivity of the discount factor $0 < \gamma$. -/
  hγ_pos : 0 < γ
  /-- Strict upper bound $\gamma < 1$ on the discount factor. -/
  hγ_lt : γ < 1
  /-- Initial state distribution $\rho \in \Delta(\mathcal{S})$. -/
  ρ : PMF S

section TabularMDPDefs

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Nonnegativity $0 \le \gamma$ of the discount factor of a `TabularMDP`. -/
lemma TabularMDP.hγ_nonneg (M : TabularMDP S A) : 0 ≤ M.γ := le_of_lt M.hγ_pos

/-- Positivity $0 < 1 - \gamma$ of the normalization factor $1 - \gamma$. -/
lemma TabularMDP.one_sub_γ_pos (M : TabularMDP S A) : 0 < 1 - M.γ := sub_pos.mpr M.hγ_lt

/-- Cost vector $c \in \mathbb{R}^{S \times A}$ embedded in `StateActionSpace S A`. -/
@[expose] def costVec (M : TabularMDP S A) : StateActionSpace S A :=
  WithLp.toLp 2 (fun sa : S × A ↦ M.c sa.1 sa.2)

/-- Definitional unfolding of `costVec`. -/
lemma costVec_def (M : TabularMDP S A) :
    costVec M = WithLp.toLp 2 (fun sa : S × A ↦ M.c sa.1 sa.2) := rfl

/-- Coordinate evaluation of `costVec`. -/
@[simp, grind =]
lemma ofLp_costVec (M : TabularMDP S A) (sa : S × A) : (costVec M).ofLp sa = M.c sa.1 sa.2 := rfl

/-- Initial state distribution vector $\rho \in \mathbb{R}^S$ embedded in `StateSpace S`. -/
@[expose] def initDistVec (M : TabularMDP S A) : StateSpace S :=
  WithLp.toLp 2 (fun s : S ↦ (M.ρ s).toReal)

/-- Definitional unfolding of `initDistVec`. -/
lemma initDistVec_def (M : TabularMDP S A) :
    initDistVec M = WithLp.toLp 2 (fun s : S ↦ (M.ρ s).toReal) := rfl

/-- Coordinate evaluation of `initDistVec`. -/
@[simp, grind =]
lemma ofLp_initDistVec (M : TabularMDP S A) (s : S) :
    (initDistVec M).ofLp s = (M.ρ s).toReal := rfl

/-- Normalized discounted state value function
$V_\pi^c(s) = (1 - \gamma)\,\mathbb{E}^\pi[\sum_{t=0}^\infty \gamma^t c(s_t, a_t) \mid s_0 = s]$. -/
@[expose] def policyStateValue (M : TabularMDP S A) (π : S → PMF A) (s : S) : ℝ :=
  (1 - M.γ) * ProbabilityTheory.randPolicyValue M.P M.c M.hγ_nonneg M.hγ_lt π s

/-- Definitional unfolding of `policyStateValue`. -/
lemma policyStateValue_def (M : TabularMDP S A) (π : S → PMF A) :
    policyStateValue M π =
      fun s ↦ (1 - M.γ) * ProbabilityTheory.randPolicyValue M.P M.c M.hγ_nonneg M.hγ_lt π s :=
  rfl

/-- Evaluation formula for `policyStateValue` at a state `s`. -/
@[simp, grind =]
lemma policyStateValue_apply (M : TabularMDP S A) (π : S → PMF A) (s : S) :
    policyStateValue M π s =
      (1 - M.γ) * ProbabilityTheory.randPolicyValue M.P M.c M.hγ_nonneg M.hγ_lt π s :=
  rfl

/-- Normalized expected discounted cost $V_\pi^c = \mathbb{E}_{s \sim \rho}[V_\pi^c(s)]$. -/
@[expose] def policyExpectedValue (M : TabularMDP S A) (π : S → PMF A) : ℝ :=
  ∑ s : S, (M.ρ s).toReal * policyStateValue M π s

/-- Definitional unfolding of `policyExpectedValue`. -/
lemma policyExpectedValue_def (M : TabularMDP S A) (π : S → PMF A) :
    policyExpectedValue M π = ∑ s : S, (M.ρ s).toReal * policyStateValue M π s := rfl

/-- Evaluation formula for `policyExpectedValue`. -/
@[simp, grind =]
lemma policyExpectedValue_apply (M : TabularMDP S A) (π : S → PMF A) :
    policyExpectedValue M π = ∑ s : S, (M.ρ s).toReal * policyStateValue M π s := rfl

end TabularMDPDefs

private def coordCLM {S A : Type*} [Fintype S] [Fintype A] (sa : S × A) :
    StateActionSpace S A →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : S × A ↦ ℝ) sa).toContinuousLinearMap

private lemma coordCLM_apply {S A : Type*} [Fintype S] [Fintype A] (sa : S × A)
    (d : StateActionSpace S A) : coordCLM sa d = d.ofLp sa := rfl

/-! ### Occupancy Measure Polytope and Policy–Occupancy Correspondence -/

section OccupancyPolytope

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- The normalized discounted occupancy measure polytope
$\mathcal{D} = \{ d \in \mathbb{R}_+^{S \times A} \mid \sum_a d(s', a) - \gamma \sum_{s,a}
P(s' \mid s, a) d(s, a) = (1 - \gamma)\rho(s') \}$. -/
@[expose] def occupancySet (M : TabularMDP S A) : Set (StateActionSpace S A) :=
  {d : StateActionSpace S A |
    ProbabilityTheory.IsBellmanOccupancyFlow M.P M.γ
      (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) (fun sa ↦ d.ofLp sa)}

/-- Definitional unfolding of `occupancySet`. -/
lemma occupancySet_def (M : TabularMDP S A) :
    occupancySet M =
      {d : StateActionSpace S A |
        ProbabilityTheory.IsBellmanOccupancyFlow M.P M.γ
          (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) (fun sa ↦ d.ofLp sa)} := rfl

/-- Membership characterization of `occupancySet M` via coordinate nonnegativity and the
discounted Bellman flow balance equations. -/
@[simp, grind =]
theorem mem_occupancySet_iff (M : TabularMDP S A) (d : StateActionSpace S A) :
    d ∈ occupancySet M ↔
      (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧
        ∀ s' : S,
          ∑ a : A, d.ofLp (s', a) -
              M.γ * ∑ s : S, ∑ a : A, d.ofLp (s, a) * (M.P s a s').toReal =
            (1 - M.γ) * (M.ρ s').toReal :=
  ProbabilityTheory.isBellmanOccupancyFlow_iff

/-- Every occupancy measure in `occupancySet M` is coordinatewise nonnegative. -/
theorem occupancySet_nonneg (M : TabularMDP S A) {d : StateActionSpace S A}
    (hd : d ∈ occupancySet M) (sa : S × A) : 0 ≤ d.ofLp sa := hd.nonneg sa

/-- Every occupancy measure in `occupancySet M` has total mass $\sum_{s, a} d(s, a) = 1$. -/
theorem occupancySet_sum_eq_one (M : TabularMDP S A) {d : StateActionSpace S A}
    (hd : d ∈ occupancySet M) : ∑ sa : S × A, d.ofLp sa = 1 := by
  have hflow : ProbabilityTheory.IsBellmanOccupancyFlow M.P M.γ
      (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) (fun sa ↦ d.ofLp sa) := hd
  have hmass := hflow.one_sub_mul_sum_eq
  have hsum_ρ : ∑ s : S, (M.ρ s).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    have h1 : ∑ s : S, M.ρ s = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe M.ρ
    rw [h1, ENNReal.toReal_one]
  rw [← Finset.mul_sum, hsum_ρ, mul_one] at hmass
  have hsum : ∑ s : S, ∑ a : A, d.ofLp (s, a) = 1 :=
    mul_left_cancel₀ M.one_sub_γ_pos.ne' (hmass.trans (mul_one (1 - M.γ)).symm)
  simpa only [Fintype.sum_prod_type] using hsum

/-- Every coordinate of an occupancy measure in `occupancySet M` is bounded above by $1$. -/
theorem occupancySet_le_one (M : TabularMDP S A) {d : StateActionSpace S A}
    (hd : d ∈ occupancySet M) (sa : S × A) : d.ofLp sa ≤ 1 := by
  calc
    d.ofLp sa ≤ ∑ sa' : S × A, d.ofLp sa' :=
      Finset.single_le_sum (fun sa' _ ↦ occupancySet_nonneg M hd sa') (Finset.mem_univ sa)
    _ = 1 := occupancySet_sum_eq_one M hd

private def flowBalanceCLM (M : TabularMDP S A) (s' : S) : StateActionSpace S A →L[ℝ] ℝ :=
  (∑ a : A, coordCLM (s', a)) -
    M.γ • ∑ s : S, ∑ a : A, (M.P s a s').toReal • coordCLM (s, a)

private lemma flowBalanceCLM_apply (M : TabularMDP S A) (s' : S) (d : StateActionSpace S A) :
    flowBalanceCLM M s' d =
      ∑ a : A, d.ofLp (s', a) -
        M.γ * ∑ s : S, ∑ a : A, d.ofLp (s, a) * (M.P s a s').toReal := by
  simp only [flowBalanceCLM, sub_apply, smul_apply, sum_apply, coordCLM_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The occupancy measure set `occupancySet M` is a convex polyhedron in `StateActionSpace S A`. -/
theorem occupancySet_isConvexPolyhedron (M : TabularMDP S A) :
    TauCeti.IsConvexPolyhedron (occupancySet M) := by
  let g : (S × A) ⊕ S ⊕ S → (StateActionSpace S A →ᴬ[ℝ] ℝ) := fun idx ↦
    match idx with
    | Sum.inl sa => -(coordCLM sa).toContinuousAffineMap
    | Sum.inr (Sum.inl s') =>
        (flowBalanceCLM M s').toContinuousAffineMap -
          ContinuousAffineMap.const ℝ _ ((1 - M.γ) * (M.ρ s').toReal)
    | Sum.inr (Sum.inr s') =>
        ContinuousAffineMap.const ℝ _ ((1 - M.γ) * (M.ρ s').toReal) -
          (flowBalanceCLM M s').toContinuousAffineMap
  have heq : occupancySet M = {d : StateActionSpace S A | ∀ idx, g idx d ≤ 0} := by
    ext d
    rw [mem_occupancySet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnn, hbal⟩ (sa | (s' | s'))
      · simp [g, coordCLM_apply, hnn sa]
      · simp [g, flowBalanceCLM_apply, hbal s']
      · simp [g, flowBalanceCLM_apply, hbal s']
    · intro hall
      refine ⟨fun sa ↦ ?_, fun s' ↦ ?_⟩
      · have h1 : -d.ofLp sa ≤ 0 := hall (Sum.inl sa)
        linarith
      · have h2 : flowBalanceCLM M s' d - (1 - M.γ) * (M.ρ s').toReal ≤ 0 :=
          hall (Sum.inr (Sum.inl s'))
        have h3 : (1 - M.γ) * (M.ρ s').toReal - flowBalanceCLM M s' d ≤ 0 :=
          hall (Sum.inr (Sum.inr s'))
        rw [flowBalanceCLM_apply] at h2 h3
        linarith
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The occupancy measure polytope `occupancySet M` is closed. -/
theorem occupancySet_isClosed (M : TabularMDP S A) : IsClosed (occupancySet M) :=
  (occupancySet_isConvexPolyhedron M).isClosed

/-- The occupancy measure polytope `occupancySet M` is convex. -/
theorem occupancySet_convex (M : TabularMDP S A) : Convex ℝ (occupancySet M) :=
  (occupancySet_isConvexPolyhedron M).convex

/-- The occupancy measure polytope `occupancySet M` is compact. -/
theorem occupancySet_isCompact (M : TabularMDP S A) : IsCompact (occupancySet M) := by
  refine Metric.isCompact_of_isClosed_isBounded (occupancySet_isClosed M) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (Fintype.card (S × A)), fun d hd ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ sa : S × A, ‖d.ofLp sa‖ ^ 2
      ≤ ∑ _sa : S × A, (1 : ℝ) := by
        refine Finset.sum_le_sum fun sa _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (occupancySet_nonneg M hd sa)]
        nlinarith [occupancySet_nonneg M hd sa, occupancySet_le_one M hd sa]
    _ = Fintype.card (S × A) := by simp

/-- Normalized discounted state-action occupancy measure $d_\pi \in \mathbb{R}^{S \times A}$
induced by a stationary Markov policy $\pi : \mathcal{S} \to \Delta(\mathcal{A})$. -/
@[expose] def policyOccupancy (M : TabularMDP S A) (π : S → PMF A) : StateActionSpace S A :=
  WithLp.toLp 2
    (ProbabilityTheory.policyOccupancyFlow M.P M.hγ_nonneg M.hγ_lt
      (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π)

/-- Definitional unfolding of `policyOccupancy`. -/
lemma policyOccupancy_def (M : TabularMDP S A) (π : S → PMF A) :
    policyOccupancy M π =
      WithLp.toLp 2
        (ProbabilityTheory.policyOccupancyFlow M.P M.hγ_nonneg M.hγ_lt
          (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π) := rfl

/-- Coordinate evaluation of `policyOccupancy`. -/
@[simp, grind =]
lemma ofLp_policyOccupancy (M : TabularMDP S A) (π : S → PMF A) (sa : S × A) :
    (policyOccupancy M π).ofLp sa =
      ProbabilityTheory.policyOccupancyFlow M.P M.hγ_nonneg M.hγ_lt
        (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π sa := rfl

/-- Every stationary Markov policy $\pi$ induces an occupancy measure $d_\pi \in \mathcal{D}$. -/
theorem policyOccupancy_mem_occupancySet (M : TabularMDP S A) (π : S → PMF A) :
    policyOccupancy M π ∈ occupancySet M :=
  ProbabilityTheory.isBellmanOccupancyFlow_policyOccupancyFlow M.P M.hγ_nonneg M.hγ_lt
    (fun _ ↦ mul_nonneg M.one_sub_γ_pos.le ENNReal.toReal_nonneg) π

/-- The occupancy measure polytope `occupancySet M` is nonempty. -/
theorem occupancySet_nonempty (M : TabularMDP S A) : (occupancySet M).Nonempty :=
  ⟨policyOccupancy M (fun _ ↦ PMF.pure (Classical.arbitrary A)),
    policyOccupancy_mem_occupancySet M _⟩

/-- Linear objective identity $V_\pi^c = \langle c, d_\pi \rangle$. -/
theorem policyExpectedValue_eq_inner_policyOccupancy (M : TabularMDP S A) (π : S → PMF A) :
    policyExpectedValue M π = ⟪costVec M, policyOccupancy M π⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ofLp_costVec, ofLp_policyOccupancy,
    Fintype.sum_prod_type]
  have hsum := ProbabilityTheory.sum_policyOccupancyFlow_mul_reward M.P M.c M.hγ_nonneg M.hγ_lt
    (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π
  rw [policyExpectedValue_apply, hsum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [policyStateValue_apply]
  ring

/-- Canonical stationary Markov policy $\pi_d : \mathcal{S} \to \Delta(\mathcal{A})$ associated
with an occupancy vector $d \in \mathbb{R}^{S \times A}$:
$\pi_d(a \mid s) = d(s, a) / \sum_{a'} d(s, a')$ when $\sum_{a'} d(s, a') > 0$, and the uniform
distribution on $\mathcal{A}$ otherwise. -/
def occupancyPolicy (_M : TabularMDP S A) (d : StateActionSpace S A) : S → PMF A := fun s ↦
  if h : 0 < ∑ a : A, d.ofLp (s, a) then
    let Z := ∑ a' : A, max (d.ofLp (s, a')) 0
    have hZ : 0 < Z := lt_of_lt_of_le h (Finset.sum_le_sum fun a _ ↦ le_max_left _ _)
    PMF.ofFinset (fun a ↦ ENNReal.ofReal (max (d.ofLp (s, a)) 0 / Z)) Finset.univ
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (le_max_right _ _) hZ.le),
          ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])
      (fun a ha ↦ False.elim (ha (Finset.mem_univ a)))
  else
    PMF.ofFinset (fun _ ↦ (Fintype.card A : ℝ≥0∞)⁻¹) Finset.univ
      (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)])
      (fun a ha ↦ False.elim (ha (Finset.mem_univ a)))

private lemma sum_actions_mul_occupancyPolicy_eq (M : TabularMDP S A)
    {d : StateActionSpace S A} (hd : d ∈ occupancySet M) (s : S) (a : A) :
    (∑ a' : A, d.ofLp (s, a')) * (occupancyPolicy M d s a).toReal = d.ofLp (s, a) := by
  have hnn : ∀ a' : A, 0 ≤ d.ofLp (s, a') := fun a' ↦ occupancySet_nonneg M hd (s, a')
  by_cases hpos : 0 < ∑ a' : A, d.ofLp (s, a')
  · have hmax : ∀ a' : A, max (d.ofLp (s, a')) 0 = d.ofLp (s, a') := fun a' ↦ max_eq_left (hnn a')
    have hZ : (∑ a' : A, max (d.ofLp (s, a')) 0) = ∑ a' : A, d.ofLp (s, a') :=
      Finset.sum_congr rfl fun a' _ ↦ hmax a'
    have hπ : (occupancyPolicy M d s a).toReal = d.ofLp (s, a) / ∑ a' : A, d.ofLp (s, a') := by
      simp only [occupancyPolicy, hpos, ↓reduceDIte, PMF.ofFinset_apply, hmax]
      exact ENNReal.toReal_ofReal (div_nonneg (hnn a) hpos.le)
    rw [hπ, mul_div_cancel₀ _ hpos.ne']
  · have hzero : ∑ a' : A, d.ofLp (s, a') = 0 :=
      le_antisymm (le_of_not_gt hpos) (Finset.sum_nonneg fun a' _ ↦ hnn a')
    have hcoord : d.ofLp (s, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ ↦ hnn a')).mp hzero a (Finset.mem_univ a)
    rw [hzero, zero_mul, hcoord]

/-- Any $d \in \mathcal{D}$ is recovered as the occupancy measure of its induced policy
`occupancyPolicy M d`: $d_{\pi_d} = d$. -/
theorem policyOccupancy_occupancyPolicy_of_mem (M : TabularMDP S A)
    {d : StateActionSpace S A} (hd : d ∈ occupancySet M) :
    policyOccupancy M (occupancyPolicy M d) = d := by
  let π := occupancyPolicy M d
  let ρd : S → ℝ := fun s ↦ ∑ a : A, d.ofLp (s, a)
  have hdecomp : ∀ s a, d.ofLp (s, a) = ρd s * (π s a).toReal :=
    fun s a ↦ (sum_actions_mul_occupancyPolicy_eq M hd s a).symm
  have hfix : ProbabilityTheory.occupancyAdjointOp M.P M.γ
      (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π ρd = ρd := by
    ext s'
    rw [ProbabilityTheory.occupancyAdjointOp_apply]
    have hbal := hd.flow_eq s'
    have hsum : ∑ s : S, ∑ a : A, ρd s * (π s a).toReal * (M.P s a s').toReal =
        ∑ s : S, ∑ a : A, d.ofLp (s, a) * (M.P s a s').toReal :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [← hdecomp s a]
    rw [hsum]
    dsimp only [ρd]
    linarith
  have hρd : ρd = ProbabilityTheory.stateOccupancy M.P M.hγ_nonneg M.hγ_lt
      (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π :=
    ProbabilityTheory.stateOccupancy_unique M.P M.hγ_nonneg M.hγ_lt
      (fun s ↦ (1 - M.γ) * (M.ρ s).toReal) π hfix
  ext sa
  rw [ofLp_policyOccupancy, ProbabilityTheory.policyOccupancyFlow_apply, ← hρd]
  exact (hdecomp sa.1 sa.2).symm

/-- Surjectivity of $\pi \mapsto d_\pi$ onto the occupancy measure polytope $\mathcal{D}$:
$d \in \mathcal{D} \iff \exists \pi,\ d_\pi = d$. -/
theorem mem_occupancySet_iff_exists_policy (M : TabularMDP S A) (d : StateActionSpace S A) :
    d ∈ occupancySet M ↔ ∃ π : S → PMF A, policyOccupancy M π = d :=
  ⟨fun hd ↦ ⟨occupancyPolicy M d, policyOccupancy_occupancyPolicy_of_mem M hd⟩,
    by rintro ⟨π, rfl⟩; exact policyOccupancy_mem_occupancySet M π⟩

/-- A stationary Markov policy $\pi^\star : \mathcal{S} \to \Delta(\mathcal{A})$ is optimal for
the unconstrained MDP (Equation (1)) if $V_{\pi^\star}^c \le V_\pi^c$ for all $\pi$. -/
@[expose] def IsMdpOptimalPolicy (M : TabularMDP S A) (πStar : S → PMF A) : Prop :=
  ∀ π : S → PMF A, policyExpectedValue M πStar ≤ policyExpectedValue M π

/-- Definitional unfolding of `IsMdpOptimalPolicy`. -/
lemma isMdpOptimalPolicy_def (M : TabularMDP S A) (πStar : S → PMF A) :
    IsMdpOptimalPolicy M πStar ↔
      ∀ π : S → PMF A, policyExpectedValue M πStar ≤ policyExpectedValue M π := Iff.rfl

/-- LP reformulation equivalence between policy optimization (Equation (1)) and occupancy
linear programming (Equation (4)). -/
theorem isMdpOptimalPolicy_iff_isMinOn_occupancySet (M : TabularMDP S A) (πStar : S → PMF A) :
    IsMdpOptimalPolicy M πStar ↔
      IsMinOn (fun d ↦ ⟪costVec M, d⟫_ℝ) (occupancySet M) (policyOccupancy M πStar) := by
  rw [isMdpOptimalPolicy_def, isMinOn_iff]
  constructor
  · intro hopt d hd
    obtain ⟨π, rfl⟩ := (mem_occupancySet_iff_exists_policy M d).mp hd
    rw [← policyExpectedValue_eq_inner_policyOccupancy,
      ← policyExpectedValue_eq_inner_policyOccupancy]
    exact hopt π
  · intro hmin π
    rw [policyExpectedValue_eq_inner_policyOccupancy,
      policyExpectedValue_eq_inner_policyOccupancy]
    exact hmin (policyOccupancy M π) (policyOccupancy_mem_occupancySet M π)

end OccupancyPolytope

/-! ### Convex-Constrained MDPs and Composite Splitting Formulation -/

/-- Convex-constrained Markov decision process (CMDP) satisfying Standing Assumption 1: the
constraint set $\mathcal{C} \subseteq \mathbb{R}^{S \times A}$ is nonempty, closed, and convex. -/
structure ConstrainedMDP (S A : Type*) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    extends TabularMDP S A where
  /-- Convex constraint set $\mathcal{C} \subseteq \mathbb{R}^{S \times A}$. -/
  C : Set (StateActionSpace S A)
  /-- Nonemptiness of $\mathcal{C}$ (Standing Assumption 1). -/
  hC_nonempty : C.Nonempty
  /-- Closedness of $\mathcal{C}$ (Standing Assumption 1). -/
  hC_closed : IsClosed C
  /-- Convexity of $\mathcal{C}$ (Standing Assumption 1). -/
  hC_convex : Convex ℝ C

section CompositeSplitting

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- An occupancy measure $d^\star \in \mathbb{R}^{S \times A}$ is optimal for the CMDP if
$d^\star \in \mathcal{C} \cap \mathcal{D}$ and $\langle c, d^\star \rangle \le \langle c, d
\rangle$ for all $d \in \mathcal{C} \cap \mathcal{D}$. -/
@[expose] def IsCmdpOptimalOccupancy (M : ConstrainedMDP S A) (dStar : StateActionSpace S A) :
    Prop :=
  dStar ∈ M.C ∩ occupancySet M.toTabularMDP ∧
    ∀ d ∈ M.C ∩ occupancySet M.toTabularMDP,
      ⟪costVec M.toTabularMDP, dStar⟫_ℝ ≤ ⟪costVec M.toTabularMDP, d⟫_ℝ

/-- Definitional unfolding of `IsCmdpOptimalOccupancy`. -/
lemma isCmdpOptimalOccupancy_def (M : ConstrainedMDP S A) (dStar : StateActionSpace S A) :
    IsCmdpOptimalOccupancy M dStar ↔
      dStar ∈ M.C ∩ occupancySet M.toTabularMDP ∧
        ∀ d ∈ M.C ∩ occupancySet M.toTabularMDP,
          ⟪costVec M.toTabularMDP, dStar⟫_ℝ ≤ ⟪costVec M.toTabularMDP, d⟫_ℝ := Iff.rfl

/-- Simp characterization of `IsCmdpOptimalOccupancy`. -/
@[simp, grind =]
lemma isCmdpOptimalOccupancy_iff (M : ConstrainedMDP S A) (dStar : StateActionSpace S A) :
    IsCmdpOptimalOccupancy M dStar ↔
      dStar ∈ M.C ∩ occupancySet M.toTabularMDP ∧
        ∀ d ∈ M.C ∩ occupancySet M.toTabularMDP,
          ⟪costVec M.toTabularMDP, dStar⟫_ℝ ≤ ⟪costVec M.toTabularMDP, d⟫_ℝ := Iff.rfl

/-- A stationary Markov policy $\pi^\star$ is optimal for the CMDP if $d_{\pi^\star} \in
\mathcal{C}$ and $V_{\pi^\star}^c \le V_\pi^c$ for all $\pi$ with $d_\pi \in \mathcal{C}$. -/
@[expose] def IsCmdpOptimalPolicy (M : ConstrainedMDP S A) (πStar : S → PMF A) : Prop :=
  policyOccupancy M.toTabularMDP πStar ∈ M.C ∧
    ∀ π : S → PMF A, policyOccupancy M.toTabularMDP π ∈ M.C →
      policyExpectedValue M.toTabularMDP πStar ≤ policyExpectedValue M.toTabularMDP π

/-- Policy-space CMDP optimality is equivalent to occupancy-space CMDP optimality of
$d_{\pi^\star}$. -/
theorem isCmdpOptimalPolicy_iff_isCmdpOptimalOccupancy (M : ConstrainedMDP S A)
    (πStar : S → PMF A) :
    IsCmdpOptimalPolicy M πStar ↔
      IsCmdpOptimalOccupancy M (policyOccupancy M.toTabularMDP πStar) := by
  constructor
  · rintro ⟨hC, hopt⟩
    refine ⟨⟨hC, policyOccupancy_mem_occupancySet M.toTabularMDP πStar⟩, fun d ⟨hdC, hdD⟩ ↦ ?_⟩
    obtain ⟨π, rfl⟩ := (mem_occupancySet_iff_exists_policy M.toTabularMDP d).mp hdD
    rw [← policyExpectedValue_eq_inner_policyOccupancy,
      ← policyExpectedValue_eq_inner_policyOccupancy]
    exact hopt π hdC
  · rintro ⟨⟨hC, _⟩, hopt⟩
    refine ⟨hC, fun π hπC ↦ ?_⟩
    rw [policyExpectedValue_eq_inner_policyOccupancy,
      policyExpectedValue_eq_inner_policyOccupancy]
    exact hopt _ ⟨hπC, policyOccupancy_mem_occupancySet M.toTabularMDP π⟩

/-- Whenever the feasible occupancy set $\mathcal{C} \cap \mathcal{D}$ is nonempty, the CMDP
admits an optimal occupancy measure $d^\star \in \mathcal{C} \cap \mathcal{D}$. -/
theorem exists_isCmdpOptimalOccupancy (M : ConstrainedMDP S A)
    (hfeas : (M.C ∩ occupancySet M.toTabularMDP).Nonempty) :
    ∃ dStar : StateActionSpace S A, IsCmdpOptimalOccupancy M dStar := by
  have hcomp : IsCompact (M.C ∩ occupancySet M.toTabularMDP) :=
    (occupancySet_isCompact M.toTabularMDP).inter_left M.hC_closed
  have hcont : Continuous (fun d : StateActionSpace S A ↦ ⟪costVec M.toTabularMDP, d⟫_ℝ) :=
    continuous_const.inner continuous_id
  obtain ⟨dStar, hdStar_mem, hdStar_min⟩ := hcomp.exists_isMinOn hfeas hcont.continuousOn
  exact ⟨dStar, hdStar_mem, fun d hd ↦ hdStar_min hd⟩

/-- First composite objective term $f(d) = \langle c, d \rangle + \mathcal{I}_{\mathcal{D}}(d)$
encoding the unconstrained MDP objective and occupancy flow polytope. -/
@[expose] def cmdpPrimalF (M : TabularMDP S A) (d : StateActionSpace S A) : EReal := by
  classical exact if d ∈ occupancySet M then (⟪costVec M, d⟫_ℝ : EReal) else ⊤

/-- Definitional unfolding of `cmdpPrimalF`. -/
lemma cmdpPrimalF_def (M : TabularMDP S A) (d : StateActionSpace S A) :
    cmdpPrimalF M d =
      @ite EReal (d ∈ occupancySet M) (Classical.propDecidable _)
        (⟪costVec M, d⟫_ℝ : EReal) ⊤ := rfl

/-- Evaluation of `cmdpPrimalF` on `occupancySet M`. -/
lemma cmdpPrimalF_of_mem (M : TabularMDP S A) {d : StateActionSpace S A}
    (hd : d ∈ occupancySet M) : cmdpPrimalF M d = (⟪costVec M, d⟫_ℝ : EReal) := by
  simp [cmdpPrimalF_def, hd]

/-- Evaluation of `cmdpPrimalF` outside `occupancySet M`. -/
lemma cmdpPrimalF_of_notMem (M : TabularMDP S A) {d : StateActionSpace S A}
    (hd : d ∉ occupancySet M) : cmdpPrimalF M d = ⊤ := by
  simp [cmdpPrimalF_def, hd]

/-- `cmdpPrimalF M` is a proper extended-real functional. -/
theorem isProper_cmdpPrimalF (M : TabularMDP S A) : TauCeti.IsProper (cmdpPrimalF M) := by
  have h : cmdpPrimalF M = fun d ↦
      @ite EReal (d ∈ occupancySet M) (Classical.propDecidable _)
        (⟪costVec M, d⟫_ℝ : EReal) ⊤ := funext (cmdpPrimalF_def M)
  rw [h]
  exact @TauCeti.isProper_ite _ _ (fun d ↦ Classical.propDecidable _)
    (occupancySet_nonempty M) _

/-- `cmdpPrimalF M` has a convex real epigraph. -/
theorem convex_epigraph_cmdpPrimalF (M : TabularMDP S A) :
    Convex ℝ {p : StateActionSpace S A × ℝ | cmdpPrimalF M p.1 ≤ p.2} := by
  have hlin : ConvexOn ℝ (occupancySet M)
      (fun d : StateActionSpace S A ↦ ⟪costVec M, d⟫_ℝ) :=
    (innerSL ℝ (costVec M)).toLinearMap.convexOn (occupancySet_convex M)
  classical
  have h : cmdpPrimalF M = fun d ↦
      if d ∈ occupancySet M then (⟪costVec M, d⟫_ℝ : EReal) else ⊤ := by
    ext d; simp [cmdpPrimalF_def]
  rw [h]
  dsimp only
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hlin

private lemma lowerSemicontinuous_ite_ereal {E : Type*} [TopologicalSpace E]
    {s : Set E} [DecidablePred (· ∈ s)] (hs : IsClosed s) {f : E → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun x : E ↦ if x ∈ s then (f x : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  cases y using EReal.rec with
  | bot =>
      have hemp : ((fun x : E ↦ if x ∈ s then (f x : EReal) else ⊤) ⁻¹' Set.Iic ⊥) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> simp [EReal.coe_ne_bot]
      rw [hemp]
      exact isClosed_empty
  | coe r =>
      have hsub : ((fun x : E ↦ if x ∈ s then (f x : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal)) =
          s ∩ {x : E | f x ≤ r} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
        split_ifs with hx
        · simp [hx, EReal.coe_le_coe_iff]
        · simp [hx]
      rw [hsub]
      exact hs.inter (isClosed_le hf continuous_const)
  | top =>
      have huniv : ((fun x : E ↦ if x ∈ s then (f x : EReal) else ⊤) ⁻¹' Set.Iic ⊤) =
          Set.univ := by
        ext x; simp
      rw [huniv]
      exact isClosed_univ

/-- `cmdpPrimalF M` is lower semicontinuous. -/
theorem lowerSemicontinuous_cmdpPrimalF (M : TabularMDP S A) :
    LowerSemicontinuous (cmdpPrimalF M) := by
  have h : cmdpPrimalF M = fun d ↦
      @ite EReal (d ∈ occupancySet M) (Classical.propDecidable _)
        (⟪costVec M, d⟫_ℝ : EReal) ⊤ := funext (cmdpPrimalF_def M)
  rw [h]
  exact @lowerSemicontinuous_ite_ereal _ _ _ (fun d ↦ Classical.propDecidable _)
    (occupancySet_isClosed M) _ (continuous_const.inner continuous_id)

/-- Second composite objective term $g(d) = \mathcal{I}_{\mathcal{C}}(d)$ encoding the
convex constraint set $\mathcal{C}$. -/
@[expose] def cmdpPrimalG (M : ConstrainedMDP S A) (d : StateActionSpace S A) : EReal := by
  classical exact if d ∈ M.C then 0 else ⊤

/-- Definitional unfolding of `cmdpPrimalG`. -/
lemma cmdpPrimalG_def (M : ConstrainedMDP S A) (d : StateActionSpace S A) :
    cmdpPrimalG M d =
      @ite EReal (d ∈ M.C) (Classical.propDecidable _) 0 ⊤ := rfl

/-- Evaluation of `cmdpPrimalG` on `M.C`. -/
lemma cmdpPrimalG_of_mem (M : ConstrainedMDP S A) {d : StateActionSpace S A}
    (hd : d ∈ M.C) : cmdpPrimalG M d = 0 := by
  simp [cmdpPrimalG_def, hd]

/-- Evaluation of `cmdpPrimalG` outside `M.C`. -/
lemma cmdpPrimalG_of_notMem (M : ConstrainedMDP S A) {d : StateActionSpace S A}
    (hd : d ∉ M.C) : cmdpPrimalG M d = ⊤ := by
  simp [cmdpPrimalG_def, hd]

/-- `cmdpPrimalG M` is a proper extended-real functional. -/
theorem isProper_cmdpPrimalG (M : ConstrainedMDP S A) : TauCeti.IsProper (cmdpPrimalG M) := by
  have h : cmdpPrimalG M = fun d ↦
      @ite EReal (d ∈ M.C) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ :=
    funext (cmdpPrimalG_def M)
  rw [h]
  exact @TauCeti.isProper_ite _ _ (fun d ↦ Classical.propDecidable _) M.hC_nonempty _

/-- `cmdpPrimalG M` has a convex real epigraph. -/
theorem convex_epigraph_cmdpPrimalG (M : ConstrainedMDP S A) :
    Convex ℝ {p : StateActionSpace S A × ℝ | cmdpPrimalG M p.1 ≤ p.2} := by
  have hzero : ConvexOn ℝ M.C (fun _ : StateActionSpace S A ↦ (0 : ℝ)) :=
    convexOn_const 0 M.hC_convex
  classical
  have h : cmdpPrimalG M = fun d ↦
      if d ∈ M.C then ((0 : ℝ) : EReal) else ⊤ := by
    ext d; simp [cmdpPrimalG_def]
  rw [h]
  dsimp only
  exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hzero

/-- `cmdpPrimalG M` is lower semicontinuous. -/
theorem lowerSemicontinuous_cmdpPrimalG (M : ConstrainedMDP S A) :
    LowerSemicontinuous (cmdpPrimalG M) := by
  have h : cmdpPrimalG M = fun d ↦
      @ite EReal (d ∈ M.C) (Classical.propDecidable _) ((0 : ℝ) : EReal) ⊤ :=
    funext (cmdpPrimalG_def M)
  rw [h]
  exact @lowerSemicontinuous_ite_ereal _ _ _ (fun d ↦ Classical.propDecidable _)
    M.hC_closed _ continuous_const

/-- Composite objective identity $f(d) + g(d) = \langle c, d \rangle +
\mathcal{I}_{\mathcal{C} \cap \mathcal{D}}(d)$. -/
theorem cmdpPrimalF_add_cmdpPrimalG_eq (M : ConstrainedMDP S A) (d : StateActionSpace S A) :
    cmdpPrimalF M.toTabularMDP d + cmdpPrimalG M d =
      @ite EReal (d ∈ M.C ∩ occupancySet M.toTabularMDP) (Classical.propDecidable _)
        (⟪costVec M.toTabularMDP, d⟫_ℝ : EReal) ⊤ := by
  by_cases hdC : d ∈ M.C <;> by_cases hdD : d ∈ occupancySet M.toTabularMDP
  · rw [cmdpPrimalF_of_mem _ hdD, cmdpPrimalG_of_mem _ hdC, add_zero]
    simp [hdC, hdD]
  · rw [cmdpPrimalF_of_notMem _ hdD, cmdpPrimalG_of_mem _ hdC, add_zero]
    simp [hdD]
  · rw [cmdpPrimalF_of_mem _ hdD, cmdpPrimalG_of_notMem _ hdC, EReal.coe_add_top]
    simp [hdC]
  · rw [cmdpPrimalF_of_notMem _ hdD, cmdpPrimalG_of_notMem _ hdC]
    simp [hdC]

end CompositeSplitting

/-! ### Constraint Set Examples 1–4 -/

section Examples

/-- **Example 1**: Polytopic constraint set $\mathcal{C} = \{ d \in \mathbb{R}^{S \times A} \mid
E d \le b \}$ defined by $n_c$ linear inequality constraints. -/
@[expose] def polytopicConstraintSet {S A : Type*} [Fintype S] [Fintype A] {nc : ℕ}
    (E : Fin nc → S × A → ℝ) (b : Fin nc → ℝ) : Set (StateActionSpace S A) :=
  {d | ∀ i : Fin nc, ∑ sa : S × A, E i sa * d.ofLp sa ≤ b i}

/-- Definitional unfolding of `polytopicConstraintSet`. -/
lemma polytopicConstraintSet_def {S A : Type*} [Fintype S] [Fintype A] {nc : ℕ}
    (E : Fin nc → S × A → ℝ) (b : Fin nc → ℝ) :
    polytopicConstraintSet E b =
      {d | ∀ i : Fin nc, ∑ sa : S × A, E i sa * d.ofLp sa ≤ b i} := rfl

/-- Membership characterization of `polytopicConstraintSet`. -/
@[simp, grind =]
lemma mem_polytopicConstraintSet_iff {S A : Type*} [Fintype S] [Fintype A] {nc : ℕ}
    (E : Fin nc → S × A → ℝ) (b : Fin nc → ℝ) (d : StateActionSpace S A) :
    d ∈ polytopicConstraintSet E b ↔
      ∀ i : Fin nc, ∑ sa : S × A, E i sa * d.ofLp sa ≤ b i := Iff.rfl

/-- `polytopicConstraintSet E b` is a convex polyhedron. -/
theorem polytopicConstraintSet_isConvexPolyhedron {S A : Type*} [Fintype S] [Fintype A] {nc : ℕ}
    (E : Fin nc → S × A → ℝ) (b : Fin nc → ℝ) :
    TauCeti.IsConvexPolyhedron (polytopicConstraintSet E b) := by
  let g : Fin nc → (StateActionSpace S A →ᴬ[ℝ] ℝ) := fun i ↦
    (∑ sa : S × A, E i sa • coordCLM sa).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ (b i)
  have heq : polytopicConstraintSet E b = {d | ∀ i, g i d ≤ 0} := by
    ext d
    simp only [mem_polytopicConstraintSet_iff, Set.mem_ofPred_eq, g, ContinuousAffineMap.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, sum_apply, smul_apply, coordCLM_apply,
      smul_eq_mul, sub_nonpos]
    rfl
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- `polytopicConstraintSet E b` is closed. -/
theorem polytopicConstraintSet_isClosed {S A : Type*} [Fintype S] [Fintype A] {nc : ℕ}
    (E : Fin nc → S × A → ℝ) (b : Fin nc → ℝ) : IsClosed (polytopicConstraintSet E b) :=
  (polytopicConstraintSet_isConvexPolyhedron E b).isClosed

/-- `polytopicConstraintSet E b` is convex. -/
theorem polytopicConstraintSet_convex {S A : Type*} [Fintype S] [Fintype A] {nc : ℕ}
    (E : Fin nc → S × A → ℝ) (b : Fin nc → ℝ) : Convex ℝ (polytopicConstraintSet E b) :=
  (polytopicConstraintSet_isConvexPolyhedron E b).convex

/-- **Example 2**: $\ell_p$-ball imitation / trust-region constraint set
$\mathcal{C} = \{ d \in \mathbb{R}^{S \times A} \mid \|d - \hat{d}\|_p \le \varepsilon \}$. -/
@[expose] def lpBallConstraintSet {S A : Type*} [Fintype S] [Fintype A]
    (p : ℝ≥0∞) (dHat : StateActionSpace S A) (ε : ℝ) : Set (StateActionSpace S A) :=
  {d | ‖WithLp.toLp p (d.ofLp - dHat.ofLp)‖ ≤ ε}

/-- Definitional unfolding of `lpBallConstraintSet`. -/
lemma lpBallConstraintSet_def {S A : Type*} [Fintype S] [Fintype A]
    (p : ℝ≥0∞) (dHat : StateActionSpace S A) (ε : ℝ) :
    lpBallConstraintSet p dHat ε = {d | ‖WithLp.toLp p (d.ofLp - dHat.ofLp)‖ ≤ ε} := rfl

/-- Membership characterization of `lpBallConstraintSet`. -/
@[simp, grind =]
lemma mem_lpBallConstraintSet_iff {S A : Type*} [Fintype S] [Fintype A]
    (p : ℝ≥0∞) (dHat : StateActionSpace S A) (ε : ℝ) (d : StateActionSpace S A) :
    d ∈ lpBallConstraintSet p dHat ε ↔ ‖WithLp.toLp p (d.ofLp - dHat.ofLp)‖ ≤ ε := Iff.rfl

/-- For $\varepsilon \ge 0$, `lpBallConstraintSet p dHat ε` is nonempty (containing `dHat`). -/
theorem lpBallConstraintSet_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (p : ℝ≥0∞) (dHat : StateActionSpace S A) {ε : ℝ} (hε : 0 ≤ ε) :
    (lpBallConstraintSet p dHat ε).Nonempty := by
  refine ⟨dHat, ?_⟩
  rw [mem_lpBallConstraintSet_iff, sub_self]
  have hzero : WithLp.toLp p (0 : S × A → ℝ) = 0 := rfl
  have hnorm0 : ‖(0 : PiLp p (fun _ : S × A ↦ ℝ))‖ = 0 := by
    change (if p = 0 then ({i : S × A | ‖(0 : ℝ)‖ ≠ 0}.toFinite.toFinset.card : ℝ)
      else if p = ∞ then ⨆ _ : S × A, ‖(0 : ℝ)‖
      else (∑ _ : S × A, ‖(0 : ℝ)‖ ^ p.toReal) ^ (1 / p.toReal)) = 0
    split_ifs with hp0 hpTop
    · simp
    · simp
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr hp0, lt_top_iff_ne_top.mpr hpTop⟩
      simp [Real.zero_rpow hp_pos.ne', inv_ne_zero hp_pos.ne']
  rw [hzero, hnorm0]
  exact hε

/-- For $1 \le p$, `lpBallConstraintSet p dHat ε` is closed. -/
theorem lpBallConstraintSet_isClosed {S A : Type*} [Fintype S] [Fintype A]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (dHat : StateActionSpace S A) (ε : ℝ) :
    IsClosed (lpBallConstraintSet p dHat ε) := by
  have hcont : Continuous
      (fun d : StateActionSpace S A ↦ ‖WithLp.toLp p (d.ofLp - dHat.ofLp)‖) :=
    ((PiLp.continuousLinearEquiv p ℝ (fun _ : S × A ↦ ℝ)).symm.continuous.comp
      ((PiLp.continuous_ofLp 2 (fun _ : S × A ↦ ℝ)).sub continuous_const)).norm
  exact isClosed_le hcont continuous_const

/-- For $1 \le p$, `lpBallConstraintSet p dHat ε` is convex. -/
theorem lpBallConstraintSet_convex {S A : Type*} [Fintype S] [Fintype A]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (dHat : StateActionSpace S A) (ε : ℝ) :
    Convex ℝ (lpBallConstraintSet p dHat ε) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lpBallConstraintSet_iff] at hx hy ⊢
  have hlin : WithLp.toLp p ((a • x + b • y).ofLp - dHat.ofLp) =
      a • WithLp.toLp p (x.ofLp - dHat.ofLp) + b • WithLp.toLp p (y.ofLp - dHat.ofLp) := by
    ext sa
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      a * x.ofLp sa + b * y.ofLp sa - dHat.ofLp sa
        = a * x.ofLp sa + b * y.ofLp sa - (a + b) * dHat.ofLp sa := by rw [hab, one_mul]
      _ = a * (x.ofLp sa - dHat.ofLp sa) + b * (y.ofLp sa - dHat.ofLp sa) := by ring
  rw [hlin]
  calc
    ‖a • WithLp.toLp p (x.ofLp - dHat.ofLp) + b • WithLp.toLp p (y.ofLp - dHat.ofLp)‖
      ≤ ‖a • WithLp.toLp p (x.ofLp - dHat.ofLp)‖ +
          ‖b • WithLp.toLp p (y.ofLp - dHat.ofLp)‖ := norm_add_le _ _
    _ = a * ‖WithLp.toLp p (x.ofLp - dHat.ofLp)‖ +
          b * ‖WithLp.toLp p (y.ofLp - dHat.ofLp)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := by nlinarith
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- **Example 3 (repaired)**: Shannon entropy lower-bound constraint set
$\mathcal{C} = \{ d \in \mathbb{R}_+^{S \times A} \mid -\sum_{s,a} d(s,a)\log d(s,a) \ge
\varepsilon \}$. -/
@[expose] def entropyConstraintSet {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ) :
    Set (StateActionSpace S A) :=
  {d | (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧ ε ≤ ∑ sa : S × A, Real.negMulLog (d.ofLp sa)}

/-- Definitional unfolding of `entropyConstraintSet`. -/
lemma entropyConstraintSet_def {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ) :
    entropyConstraintSet (S := S) (A := A) ε =
      {d | (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧ ε ≤ ∑ sa : S × A, Real.negMulLog (d.ofLp sa)} :=
  rfl

/-- Membership characterization of `entropyConstraintSet`. -/
@[simp, grind =]
lemma mem_entropyConstraintSet_iff {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ)
    (d : StateActionSpace S A) :
    d ∈ entropyConstraintSet (S := S) (A := A) ε ↔
      (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧ ε ≤ ∑ sa : S × A, Real.negMulLog (d.ofLp sa) := Iff.rfl

/-- `entropyConstraintSet ε` is closed. -/
theorem entropyConstraintSet_isClosed {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ) :
    IsClosed (entropyConstraintSet (S := S) (A := A) ε) := by
  have hnn : IsClosed {d : StateActionSpace S A | ∀ sa : S × A, 0 ≤ d.ofLp sa} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun sa ↦
      isClosed_le continuous_const (coordCLM (S := S) (A := A) sa).continuous
  have hent : IsClosed
      {d : StateActionSpace S A | ε ≤ ∑ sa : S × A, Real.negMulLog (d.ofLp sa)} :=
    isClosed_le continuous_const (by fun_prop)
  exact hnn.inter hent

/-- `entropyConstraintSet ε` is convex. -/
theorem entropyConstraintSet_convex {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ) :
    Convex ℝ (entropyConstraintSet (S := S) (A := A) ε) := by
  intro x hx y hy a b ha hb hab
  rw [mem_entropyConstraintSet_iff] at hx hy ⊢
  refine ⟨fun sa ↦ ?_, ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 sa)) (mul_nonneg hb (hy.1 sa))
  · have hconc := Real.concaveOn_negMulLog.2
    have hsum : a * ∑ sa : S × A, Real.negMulLog (x.ofLp sa) +
        b * ∑ sa : S × A, Real.negMulLog (y.ofLp sa) ≤
          ∑ sa : S × A, Real.negMulLog ((a • x + b • y).ofLp sa) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun sa _ ↦ ?_
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hconc (hx.1 sa) (hy.1 sa) ha hb hab
    calc
      ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ∑ sa : S × A, Real.negMulLog (x.ofLp sa) +
            b * ∑ sa : S × A, Real.negMulLog (y.ofLp sa) := by nlinarith [hx.2, hy.2]
      _ ≤ ∑ sa : S × A, Real.negMulLog ((a • x + b • y).ofLp sa) := hsum

/-- **Example 3 (literal source formula)**: $\{ d \in \mathbb{R}_+^{S \times A} \mid
\sum_{s,a} d(s,a)\log d(s,a) \ge \varepsilon \}$, expressed via `Real.negMulLog` as
$-\sum_{s,a} \mathrm{negMulLog}(d(s,a)) \ge \varepsilon$. -/
@[expose] def unrepairedEntropyConstraintSet {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ) :
    Set (StateActionSpace S A) :=
  {d | (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧ ε ≤ -∑ sa : S × A, Real.negMulLog (d.ofLp sa)}

/-- Definitional unfolding of `unrepairedEntropyConstraintSet`. -/
lemma unrepairedEntropyConstraintSet_def {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ) :
    unrepairedEntropyConstraintSet (S := S) (A := A) ε =
      {d | (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧ ε ≤ -∑ sa : S × A, Real.negMulLog (d.ofLp sa)} :=
  rfl

/-- Membership characterization of `unrepairedEntropyConstraintSet`. -/
@[simp, grind =]
lemma mem_unrepairedEntropyConstraintSet_iff {S A : Type*} [Fintype S] [Fintype A] (ε : ℝ)
    (d : StateActionSpace S A) :
    d ∈ unrepairedEntropyConstraintSet (S := S) (A := A) ε ↔
      (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧ ε ≤ -∑ sa : S × A, Real.negMulLog (d.ofLp sa) := Iff.rfl

/-- Counterexample showing that the literal sign-inverted formula `unrepairedEntropyConstraintSet 0`
in Example 3 is not convex on `Fin 2 × Unit`. -/
theorem not_convex_unrepairedEntropyConstraintSet :
    ¬ Convex ℝ (unrepairedEntropyConstraintSet (S := Fin 2) (A := Unit) 0) := by
  intro hconv
  let d₀ : StateActionSpace (Fin 2) Unit :=
    WithLp.toLp 2 (fun sa : Fin 2 × Unit ↦ if sa.1 = 0 then (1 : ℝ) else 0)
  let d₁ : StateActionSpace (Fin 2) Unit :=
    WithLp.toLp 2 (fun sa : Fin 2 × Unit ↦ if sa.1 = 1 then (1 : ℝ) else 0)
  have hd₀ : d₀ ∈ unrepairedEntropyConstraintSet (S := Fin 2) (A := Unit) 0 := by
    rw [mem_unrepairedEntropyConstraintSet_iff]
    refine ⟨fun sa ↦ ?_, ?_⟩
    · dsimp only [d₀]
      split_ifs <;> norm_num
    · simp [d₀, Fintype.sum_prod_type, Real.negMulLog_one, Real.negMulLog_zero]
  have hd₁ : d₁ ∈ unrepairedEntropyConstraintSet (S := Fin 2) (A := Unit) 0 := by
    rw [mem_unrepairedEntropyConstraintSet_iff]
    refine ⟨fun sa ↦ ?_, ?_⟩
    · dsimp only [d₁]
      split_ifs <;> norm_num
    · simp [d₁, Fintype.sum_prod_type, Real.negMulLog_one, Real.negMulLog_zero]
  have hmid := hconv hd₀ hd₁ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)
  rw [mem_unrepairedEntropyConstraintSet_iff] at hmid
  have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog_def, one_div]
    dsimp only
    rw [Real.log_inv]
    ring
  have hsum : ∑ sa : Fin 2 × Unit,
      Real.negMulLog (((1 / 2 : ℝ) • d₀ + (1 / 2 : ℝ) • d₁).ofLp sa) = Real.log 2 := by
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Fin.sum_univ_two, d₀, d₁,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num [hhalf]
    ring
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [hmid.2]

/-- **Example 4**: Worst-case cost robustness constraint set
$\mathcal{C} = \{ d \in \mathbb{R}^{S \times A} \mid \forall c' \in \mathcal{U},\
\langle c' - c, d \rangle \le \varepsilon \}$. -/
@[expose] def robustCostConstraintSet {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (M : TabularMDP S A) (U : Set (StateActionSpace S A)) (ε : ℝ) :
    Set (StateActionSpace S A) :=
  {d | ∀ c' ∈ U, ⟪c' - costVec M, d⟫_ℝ ≤ ε}

/-- Definitional unfolding of `robustCostConstraintSet`. -/
lemma robustCostConstraintSet_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (M : TabularMDP S A) (U : Set (StateActionSpace S A)) (ε : ℝ) :
    robustCostConstraintSet M U ε = {d | ∀ c' ∈ U, ⟪c' - costVec M, d⟫_ℝ ≤ ε} := rfl

/-- Membership characterization of `robustCostConstraintSet`. -/
@[simp, grind =]
lemma mem_robustCostConstraintSet_iff {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (M : TabularMDP S A) (U : Set (StateActionSpace S A)) (ε : ℝ)
    (d : StateActionSpace S A) :
    d ∈ robustCostConstraintSet M U ε ↔ ∀ c' ∈ U, ⟪c' - costVec M, d⟫_ℝ ≤ ε := Iff.rfl

/-- `robustCostConstraintSet M U ε` is closed. -/
theorem robustCostConstraintSet_isClosed {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (M : TabularMDP S A) (U : Set (StateActionSpace S A)) (ε : ℝ) :
    IsClosed (robustCostConstraintSet M U ε) := by
  have heq : robustCostConstraintSet M U ε =
      ⋂ c' ∈ U, {d : StateActionSpace S A | ⟪c' - costVec M, d⟫_ℝ ≤ ε} := by
    ext d; simp
  rw [heq]
  exact isClosed_biInter fun c' _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- `robustCostConstraintSet M U ε` is convex. -/
theorem robustCostConstraintSet_convex {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    [Nonempty A] (M : TabularMDP S A) (U : Set (StateActionSpace S A)) (ε : ℝ) :
    Convex ℝ (robustCostConstraintSet M U ε) := by
  intro x hx y hy a b ha hb hab
  rw [mem_robustCostConstraintSet_iff] at hx hy ⊢
  intro c' hc'
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    a * ⟪c' - costVec M, x⟫_ℝ + b * ⟪c' - costVec M, y⟫_ℝ
      ≤ a * ε + b * ε := by nlinarith [hx c' hc', hy c' hc']
    _ = ε := by rw [← add_mul, hab, one_mul]

end Examples

end Papers.arxiv_2412_14002

end
end
