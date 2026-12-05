module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, Claudia Totzeck,
   "Localized KBO with genetic dynamics for multi-modal optimization", arXiv:2411.04840,
   https://arxiv.org/abs/2411.04840. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2411_04840.LocalizedModel

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Label-Switching Transition Operator, Genetic Rank Weights, and Threshold Rates

Lean 4 formalization of Section 4 of Federica Ferrarese and Claudia
Totzeck, *Localized KBO with genetic dynamics for multi-modal optimization* (`arXiv:2411.04840v1`),
inside `namespace Papers.arxiv_2411_04840` on `EuclideanSpace ℝ (Fin d)` under standard Lean
axioms:
1. **Label-switching transition operator and mass conservation (`\eqref{eq:master_0}`,
   `\eqref{eq:Ldef2}`)**: `labelTransitionOp`, pointwise and spatial-integral balance
   $\mathcal{T}_0[f] + \mathcal{T}_1[f] = 0$, and total subpopulation mass conservation
   $\frac{d}{dt}(\rho_0(t) + \rho_1(t)) = 0$.
2. **Genetic rank-based weights and leader threshold**: `ensembleMinVal`, `geneticWeight`, and
   `leaderWeightThreshold` ($\bar{\omega} = N_L / N$), including minimizer invariance,
   bounds $\omega(x) \in [0, 1)$, zero weight at ensemble global minimizers, monotonicity above
   the ensemble minimum, and rank-count bounds on agents below threshold $\bar{\omega}$.
3. **Threshold transition rates (`\eqref{eq:rates_test_1}`)**: `rateLeaderToFollower` and
   `rateFollowerToLeader`, mutual exclusivity, vanishing at threshold ties $\omega = \bar{\omega}$,
   and promotion of ensemble global minimizers when $N_L \ge 1$.

## Main declarations

- `Papers.arxiv_2411_04840.labelTransitionOp`, `labelTransitionOp_false`,
  `labelTransitionOp_true`, `labelTransitionOp_false_add_true`,
  `integral_labelTransitionOp_true_eq_sub`, `integral_labelTransitionOp_false_add_true`,
  `hasDerivAt_total_mass_zero_of_master`.
- `Papers.arxiv_2411_04840.ensembleMinVal`, `geneticWeight`, `leaderWeightThreshold`,
  `ensembleMinVal_le`, `exists_eq_ensembleMinVal`, `geneticWeight_eq_card_sub_div`,
  `geneticWeight_congr_min`, `geneticWeight_nonneg`, `geneticWeight_le_one`,
  `geneticWeight_agent_lt_one`, `geneticWeight_agent_eq_zero_of_le_ensembleMinVal`,
  `geneticWeight_mono`, `card_filter_geneticWeight_lt_le_add_tie`,
  `card_filter_geneticWeight_lt_le`.
- `Papers.arxiv_2411_04840.rateLeaderToFollower`, `rateFollowerToLeader`,
  `rateLeaderToFollower_mem_pair`, `rateFollowerToLeader_mem_pair`,
  `rateLeaderToFollower_mul_rateFollowerToLeader`,
  `rateLeaderToFollower_add_rateFollowerToLeader_le_one`,
  `rateLeaderToFollower_eq_zero_at_tie`, `rateFollowerToLeader_eq_zero_at_tie`,
  `rateFollowerToLeader_geneticWeight_eq_one_of_min`.

## Source correspondence

Anchored to `arxiv_FF_CT.tex`:
- Section 4 (`\label{sec:leaders}`, `\eqref{eq:master_0}`, lines 280--288): `labelTransitionOp`,
  `labelTransitionOp_false`, `labelTransitionOp_true`, `labelTransitionOp_false_add_true`.
- Section 4 (genetic rank weight $\omega(x,t)$ and $\bar{\omega} = N_L / N$, lines 294--303):
  `ensembleMinVal`, `geneticWeight`, `leaderWeightThreshold`, `geneticWeight_congr_min`,
  `geneticWeight_agent_lt_one`, `geneticWeight_mono`, `card_filter_geneticWeight_lt_le`.
- Section 4 (`\eqref{eq:rates_test_1}`, lines 304--316): `rateLeaderToFollower`,
  `rateFollowerToLeader`, `rateLeaderToFollower_mul_rateFollowerToLeader`,
  `rateFollowerToLeader_geneticWeight_eq_one_of_min`.
- Section 4 (`\eqref{eq:Ldef2}`, lines 317--321): `integral_labelTransitionOp_true_eq_sub`,
  `integral_labelTransitionOp_false_add_true`, `hasDerivAt_total_mass_zero_of_master`.
-/

@[expose] public section

namespace Papers.arxiv_2411_04840

open Filter Function MeasureTheory Set

/-! ### 1. Label-Switching Transition Operator and Master Equation (`\eqref{eq:master_0}`) -/
section LabelTransitionOperator

variable {d : ℕ} (π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ)
  (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)

/-- Two-population label-switching transition operator $\mathcal{T}_\lambda[f](x)$ from
`\eqref{eq:master_0}`, where `false` encodes followers ($\lambda = 0$) and `true` encodes
leaders ($\lambda = 1$). -/
def labelTransitionOp (x : EuclideanSpace ℝ (Fin d)) (b : Bool) : ℝ :=
  if b then π_FL x * f x false - π_LF x * f x true
  else π_LF x * f x true - π_FL x * f x false

lemma labelTransitionOp_def (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    labelTransitionOp π_LF π_FL f x b =
      if b then π_FL x * f x false - π_LF x * f x true
      else π_LF x * f x true - π_FL x * f x false := rfl

/-- Follower component $\mathcal{T}_0[f](x) = \pi_{L\to F}(x) f_1(x) - \pi_{F\to L}(x) f_0(x)$. -/
@[simp, grind =] theorem labelTransitionOp_false (x : EuclideanSpace ℝ (Fin d)) :
    labelTransitionOp π_LF π_FL f x false = π_LF x * f x true - π_FL x * f x false := rfl

/-- Leader component $\mathcal{T}_1[f](x) = \pi_{F\to L}(x) f_0(x) - \pi_{L\to F}(x) f_1(x)$. -/
@[simp, grind =] theorem labelTransitionOp_true (x : EuclideanSpace ℝ (Fin d)) :
    labelTransitionOp π_LF π_FL f x true = π_FL x * f x false - π_LF x * f x true := rfl

/-- Anti-symmetry between leader and follower transition rates at every position `x`. -/
theorem labelTransitionOp_true_eq_neg_false (x : EuclideanSpace ℝ (Fin d)) :
    labelTransitionOp π_LF π_FL f x true = -labelTransitionOp π_LF π_FL f x false := by
  simp [neg_sub]

/-- Pointwise conservation of probability flux: $\mathcal{T}_0[f](x) + \mathcal{T}_1[f](x) = 0$. -/
theorem labelTransitionOp_false_add_true (x : EuclideanSpace ℝ (Fin d)) :
    labelTransitionOp π_LF π_FL f x false + labelTransitionOp π_LF π_FL f x true = 0 := by
  simp

/-- Sum of `labelTransitionOp` over both binary labels vanishes identically. -/
theorem sum_labelTransitionOp (x : EuclideanSpace ℝ (Fin d)) :
    ∑ b : Bool, labelTransitionOp π_LF π_FL f x b = 0 := by
  rw [Fintype.sum_bool, add_comm, labelTransitionOp_false_add_true]

/-- Integrability of `labelTransitionOp` when both transition fluxes are integrable. -/
theorem integrable_labelTransitionOp
    (hLF : Integrable (fun x ↦ π_LF x * f x true))
    (hFL : Integrable (fun x ↦ π_FL x * f x false)) (b : Bool) :
    Integrable (fun x ↦ labelTransitionOp π_LF π_FL f x b) := by
  cases b
  · exact hLF.sub hFL
  · exact hFL.sub hLF

/-- Spatial integral of the follower transition term $\int \mathcal{T}_0[f](x)\,dx$. -/
theorem integral_labelTransitionOp_false_eq_sub
    (hLF : Integrable (fun x ↦ π_LF x * f x true))
    (hFL : Integrable (fun x ↦ π_FL x * f x false)) :
    ∫ x, labelTransitionOp π_LF π_FL f x false =
      (∫ x, π_LF x * f x true) - ∫ x, π_FL x * f x false := by
  simp_rw [labelTransitionOp_false]
  exact integral_sub hLF hFL

/-- Spatial integral of the leader transition term $\int \mathcal{T}_1[f](x)\,dx$. -/
theorem integral_labelTransitionOp_true_eq_sub
    (hLF : Integrable (fun x ↦ π_LF x * f x true))
    (hFL : Integrable (fun x ↦ π_FL x * f x false)) :
    ∫ x, labelTransitionOp π_LF π_FL f x true =
      (∫ x, π_FL x * f x false) - ∫ x, π_LF x * f x true := by
  simp_rw [labelTransitionOp_true]
  exact integral_sub hFL hLF

/-- Spatial integral balance $\int \mathcal{T}_0[f](x)\,dx + \int \mathcal{T}_1[f](x)\,dx = 0$
for the master equation `\eqref{eq:Ldef2}`. -/
theorem integral_labelTransitionOp_false_add_true
    (hLF : Integrable (fun x ↦ π_LF x * f x true))
    (hFL : Integrable (fun x ↦ π_FL x * f x false)) :
    (∫ x, labelTransitionOp π_LF π_FL f x false) +
      (∫ x, labelTransitionOp π_LF π_FL f x true) = 0 := by
  rw [integral_labelTransitionOp_false_eq_sub π_LF π_FL f hLF hFL,
    integral_labelTransitionOp_true_eq_sub π_LF π_FL f hLF hFL]
  ring

/-- Time-derivative conservation $\frac{d}{dt}(\rho_0(t) + \rho_1(t)) = 0$ for any subpopulation
masses $\rho_\lambda(t)$ satisfying the master equation `\eqref{eq:Ldef2}`. -/
theorem hasDerivAt_total_mass_zero_of_master {ρ : Bool → ℝ → ℝ}
    {π_LF_t π_FL_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_t : ℝ → EuclideanSpace ℝ (Fin d) → Bool → ℝ} {t : ℝ}
    (hLF : Integrable (fun x ↦ π_LF_t t x * f_t t x true))
    (hFL : Integrable (fun x ↦ π_FL_t t x * f_t t x false))
    (hρ : ∀ b : Bool,
      HasDerivAt (ρ b) (∫ x, labelTransitionOp (π_LF_t t) (π_FL_t t) (f_t t) x b) t) :
    HasDerivAt (fun s ↦ ρ false s + ρ true s) 0 t := by
  have h := (hρ false).add (hρ true)
  rw [integral_labelTransitionOp_false_add_true (π_LF_t t) (π_FL_t t) (f_t t) hLF hFL] at h
  simpa [Pi.add_def] using h

end LabelTransitionOperator

/-! ### 2. Genetic Rank-Based Weights and Leader Threshold (Section 4, lines 294--303) -/
section GeneticWeights

variable {d N : ℕ} [NeZero N] (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
  (agents : Fin N → EuclideanSpace ℝ (Fin d))

/-- Minimum objective value $\mathcal{E}(x_{\min})$ attained across a nonempty finite ensemble
`agents : Fin N → EuclideanSpace ℝ (Fin d)`. -/
def ensembleMinVal : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ E_obj (agents i))

lemma ensembleMinVal_def :
    ensembleMinVal E_obj agents =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ E_obj (agents i)) := rfl

/-- Every agent's objective value is bounded below by `ensembleMinVal E_obj agents`. -/
theorem ensembleMinVal_le (i : Fin N) : ensembleMinVal E_obj agents ≤ E_obj (agents i) :=
  Finset.inf'_le (fun i ↦ E_obj (agents i)) (Finset.mem_univ i)

/-- At least one agent in the ensemble attains `ensembleMinVal E_obj agents`. -/
theorem exists_eq_ensembleMinVal : ∃ i : Fin N, E_obj (agents i) = ensembleMinVal E_obj agents := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ E_obj (agents i))
  exact ⟨i, hi.symm⟩

/-- Distance from `ensembleMinVal E_obj agents` to `E_obj (agents i)` equals the nonnegative
excess `E_obj (agents i) - ensembleMinVal E_obj agents`. -/
theorem abs_ensembleMinVal_sub_agent (i : Fin N) :
    |ensembleMinVal E_obj agents - E_obj (agents i)| =
      E_obj (agents i) - ensembleMinVal E_obj agents := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ensembleMinVal_le E_obj agents i))]

/-- Genetic rank-based weight $\omega(x) = \frac{1}{N} \#\{y \in \mathcal{A} :
|\mathcal{E}(x_{\min}) - \mathcal{E}(y)| < |\mathcal{E}(x_{\min}) - \mathcal{E}(x)|\}$. -/
noncomputable def geneticWeight (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦
    |ensembleMinVal E_obj agents - E_obj (agents i)| <
      |ensembleMinVal E_obj agents - E_obj x|).card : ℝ) / (N : ℝ)

lemma geneticWeight_def (x : EuclideanSpace ℝ (Fin d)) :
    geneticWeight E_obj agents x =
      ((Finset.univ.filter fun i : Fin N ↦
        |ensembleMinVal E_obj agents - E_obj (agents i)| <
          |ensembleMinVal E_obj agents - E_obj x|).card : ℝ) / (N : ℝ) := rfl

/-- Threshold weight $\bar{\omega} = N_L / N$ separating desired leaders from followers. -/
noncomputable def leaderWeightThreshold (N_L N : ℕ) : ℝ := (N_L : ℝ) / (N : ℝ)

lemma leaderWeightThreshold_def (N_L N : ℕ) :
    leaderWeightThreshold N_L N = (N_L : ℝ) / (N : ℝ) := rfl

/-- Simplified excess-objective form of `geneticWeight` using
`ensembleMinVal ≤ E_obj (agents i)`. -/
theorem geneticWeight_eq_card_sub_div (x : EuclideanSpace ℝ (Fin d)) :
    geneticWeight E_obj agents x =
      ((Finset.univ.filter fun i : Fin N ↦
        E_obj (agents i) - ensembleMinVal E_obj agents <
          |ensembleMinVal E_obj agents - E_obj x|).card : ℝ) / (N : ℝ) := by
  simp_rw [geneticWeight_def, abs_ensembleMinVal_sub_agent]

/-- Whenever `ensembleMinVal E_obj agents ≤ E_obj x`, `geneticWeight` counts ensemble agents
with strictly smaller objective value `E_obj (agents i) < E_obj x`. -/
theorem geneticWeight_eq_card_lt_div {x : EuclideanSpace ℝ (Fin d)}
    (hx : ensembleMinVal E_obj agents ≤ E_obj x) :
    geneticWeight E_obj agents x =
      ((Finset.univ.filter fun i : Fin N ↦ E_obj (agents i) < E_obj x).card : ℝ) / (N : ℝ) := by
  rw [geneticWeight_eq_card_sub_div, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
  simp only [sub_lt_sub_iff_right]

/-- At an ensemble particle `agents j`, `geneticWeight` is the normalized strict rank of
`E_obj (agents j)` among `agents`. -/
theorem geneticWeight_agent_eq_card_lt_div (j : Fin N) :
    geneticWeight E_obj agents (agents j) =
      ((Finset.univ.filter fun i : Fin N ↦ E_obj (agents i) < E_obj (agents j)).card : ℝ) /
        (N : ℝ) :=
  geneticWeight_eq_card_lt_div E_obj agents (ensembleMinVal_le E_obj agents j)

/-- Invariance of `geneticWeight` under the choice of minimizer $x_{\min} \in \arg\min \mathcal{E}$
attaining `ensembleMinVal E_obj agents`. -/
theorem geneticWeight_congr_min {x_min : EuclideanSpace ℝ (Fin d)}
    (hxmin : E_obj x_min = ensembleMinVal E_obj agents) (x : EuclideanSpace ℝ (Fin d)) :
    geneticWeight E_obj agents x =
      ((Finset.univ.filter fun i : Fin N ↦
        |E_obj x_min - E_obj (agents i)| < |E_obj x_min - E_obj x|).card : ℝ) / (N : ℝ) := by
  rw [geneticWeight_def, hxmin]

/-- Nonnegativity $\omega(x) \ge 0$ of the genetic rank weight. -/
theorem geneticWeight_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ geneticWeight E_obj agents x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound $\omega(x) \le 1$ for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem geneticWeight_le_one (x : EuclideanSpace ℝ (Fin d)) :
    geneticWeight E_obj agents x ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [geneticWeight_def, div_le_one hN_pos]
  exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))

/-- Strict upper bound $\omega(x_j) < 1$ at every ensemble particle `agents j`, since a maximal-cost
agent `i_max` is never counted in the strict rank filter of `agents j`. -/
theorem geneticWeight_agent_lt_one (j : Fin N) :
    geneticWeight E_obj agents (agents j) < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [geneticWeight_agent_eq_card_lt_div, div_lt_one hN_pos]
  norm_cast
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin N ↦ E_obj (agents i)) Finset.univ_nonempty
  have hi_max_not_mem : i_max ∉ Finset.univ.filter fun i : Fin N ↦
      E_obj (agents i) < E_obj (agents j) := by
    simp [not_lt.mpr (hi_max j (Finset.mem_univ j))]
  have hsub : (Finset.univ.filter fun i : Fin N ↦
      E_obj (agents i) < E_obj (agents j)) ⊂ Finset.univ :=
    ⟨Finset.filter_subset _ _, fun h ↦ hi_max_not_mem (h (Finset.mem_univ i_max))⟩
  simpa using Finset.card_lt_card hsub

/-- Any point attaining `ensembleMinVal E_obj agents` has genetic weight `0`. -/
theorem geneticWeight_eq_zero_of_eq_ensembleMinVal {x : EuclideanSpace ℝ (Fin d)}
    (hx : E_obj x = ensembleMinVal E_obj agents) :
    geneticWeight E_obj agents x = 0 := by
  have hemp : (Finset.univ.filter fun i : Fin N ↦
      |ensembleMinVal E_obj agents - E_obj (agents i)| <
        |ensembleMinVal E_obj agents - E_obj x|) = ∅ := by
    ext i
    simp [hx]
  rw [geneticWeight_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Every ensemble global minimizer `agents i` (satisfying `E_obj (agents i) ≤ ensembleMinVal`)
has genetic weight `0`. -/
theorem geneticWeight_agent_eq_zero_of_le_ensembleMinVal {i : Fin N}
    (hi : E_obj (agents i) ≤ ensembleMinVal E_obj agents) :
    geneticWeight E_obj agents (agents i) = 0 :=
  geneticWeight_eq_zero_of_eq_ensembleMinVal E_obj agents
    (le_antisymm hi (ensembleMinVal_le E_obj agents i))

/-- Monotonicity of `geneticWeight` above `ensembleMinVal E_obj agents`: if
`ensembleMinVal ≤ E_obj x ≤ E_obj y`, then
`geneticWeight E_obj agents x ≤ geneticWeight E_obj agents y`. -/
theorem geneticWeight_mono {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ensembleMinVal E_obj agents ≤ E_obj x) (hxy : E_obj x ≤ E_obj y) :
    geneticWeight E_obj agents x ≤ geneticWeight E_obj agents y := by
  rw [geneticWeight_eq_card_lt_div E_obj agents hx,
    geneticWeight_eq_card_lt_div E_obj agents (hx.trans hxy)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans_le hxy⟩

/-- When `N_L = 0`, no agent has genetic weight strictly below `leaderWeightThreshold 0 N = 0`. -/
theorem card_filter_geneticWeight_lt_zero :
    (Finset.univ.filter fun i : Fin N ↦
      geneticWeight E_obj agents (agents i) < leaderWeightThreshold 0 N).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [leaderWeightThreshold_def, Nat.cast_zero, zero_div, not_lt]
  exact geneticWeight_nonneg E_obj agents (agents i)

/-- General rank-count bound with objective ties: whenever the set of agents with
`geneticWeight < leaderWeightThreshold N_L N` is nonempty, there is a maximal-objective member
`i_max` of that set whose strict rank is `< N_L` and every member has objective
`≤ E_obj (agents i_max)`. -/
theorem card_filter_geneticWeight_lt_le_add_tie {N_L : ℕ}
    (hne : (Finset.univ.filter fun i : Fin N ↦
      geneticWeight E_obj agents (agents i) < leaderWeightThreshold N_L N).Nonempty) :
    ∃ i_max ∈ Finset.univ.filter (fun i : Fin N ↦
      geneticWeight E_obj agents (agents i) < leaderWeightThreshold N_L N),
      (Finset.univ.filter fun i : Fin N ↦
        geneticWeight E_obj agents (agents i) < leaderWeightThreshold N_L N).card + 1 ≤
          N_L + (Finset.univ.filter fun j : Fin N ↦
            E_obj (agents j) = E_obj (agents i_max)).card := by
  set S := Finset.univ.filter fun i : Fin N ↦
    geneticWeight E_obj agents (agents i) < leaderWeightThreshold N_L N
  obtain ⟨i_max, hi_max_mem, hi_max⟩ := Finset.exists_max_image S (fun i ↦ E_obj (agents i)) hne
  refine ⟨i_max, hi_max_mem, ?_⟩
  have hw_lt : geneticWeight E_obj agents (agents i_max) < leaderWeightThreshold N_L N :=
    (Finset.mem_filter.mp hi_max_mem).2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [geneticWeight_agent_eq_card_lt_div, leaderWeightThreshold_def,
    div_lt_div_iff_of_pos_right hN_pos] at hw_lt
  have hlt_card : (Finset.univ.filter fun j : Fin N ↦
      E_obj (agents j) < E_obj (agents i_max)).card + 1 ≤ N_L :=
    Nat.succ_le_of_lt (Nat.cast_lt.mp hw_lt)
  have hsub : S ⊆
      (Finset.univ.filter fun j : Fin N ↦ E_obj (agents j) < E_obj (agents i_max)) ∪
      (Finset.univ.filter fun j : Fin N ↦ E_obj (agents j) = E_obj (agents i_max)) := by
    intro j hj
    rcases lt_or_eq_of_le (hi_max j hj) with hlt | heq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
  have hS_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- Sharp rank-count bound: when the agents have distinct objective values, at most `N_L` agents
satisfy $\omega(x_i) < \bar{\omega} = N_L / N$. -/
theorem card_filter_geneticWeight_lt_le {N_L : ℕ}
    (hinj : Function.Injective (fun i : Fin N ↦ E_obj (agents i))) :
    (Finset.univ.filter fun i : Fin N ↦
      geneticWeight E_obj agents (agents i) < leaderWeightThreshold N_L N).card ≤ N_L := by
  rcases (Finset.univ.filter fun i : Fin N ↦
      geneticWeight E_obj agents (agents i) < leaderWeightThreshold N_L N).eq_empty_or_nonempty
    with hemp | hne
  · simp [hemp]
  obtain ⟨i_max, _, hbound⟩ := card_filter_geneticWeight_lt_le_add_tie E_obj agents hne
  have htie : (Finset.univ.filter fun j : Fin N ↦
      E_obj (agents j) = E_obj (agents i_max)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    exact hinj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  omega

end GeneticWeights

/-! ### 3. Threshold Transition Rates (`\eqref{eq:rates_test_1}`, lines 304--316) -/
section ThresholdRates

/-- Leader-to-follower transition rate $\pi_{L\to F} = \mathbf{1}_{\omega > \bar{\omega}}$ from
`\eqref{eq:rates_test_1}`. -/
noncomputable def rateLeaderToFollower (ω ωBar : ℝ) : ℝ := if ω > ωBar then 1 else 0

lemma rateLeaderToFollower_def (ω ωBar : ℝ) :
    rateLeaderToFollower ω ωBar = if ω > ωBar then 1 else 0 := rfl

/-- Follower-to-leader transition rate $\pi_{F\to L} = \mathbf{1}_{\omega < \bar{\omega}}$ from
`\eqref{eq:rates_test_1}`. -/
noncomputable def rateFollowerToLeader (ω ωBar : ℝ) : ℝ := if ω < ωBar then 1 else 0

lemma rateFollowerToLeader_def (ω ωBar : ℝ) :
    rateFollowerToLeader ω ωBar = if ω < ωBar then 1 else 0 := rfl

/-- `rateLeaderToFollower` takes values in `{0, 1}`. -/
theorem rateLeaderToFollower_mem_pair (ω ωBar : ℝ) :
    rateLeaderToFollower ω ωBar = 0 ∨ rateLeaderToFollower ω ωBar = 1 := by
  rw [rateLeaderToFollower_def]; split_ifs <;> simp

/-- `rateFollowerToLeader` takes values in `{0, 1}`. -/
theorem rateFollowerToLeader_mem_pair (ω ωBar : ℝ) :
    rateFollowerToLeader ω ωBar = 0 ∨ rateFollowerToLeader ω ωBar = 1 := by
  rw [rateFollowerToLeader_def]; split_ifs <;> simp

/-- Nonnegativity of `rateLeaderToFollower`. -/
theorem zero_le_rateLeaderToFollower (ω ωBar : ℝ) : 0 ≤ rateLeaderToFollower ω ωBar := by
  rw [rateLeaderToFollower_def]; split_ifs <;> norm_num

/-- Nonnegativity of `rateFollowerToLeader`. -/
theorem zero_le_rateFollowerToLeader (ω ωBar : ℝ) : 0 ≤ rateFollowerToLeader ω ωBar := by
  rw [rateFollowerToLeader_def]; split_ifs <;> norm_num

/-- Mutual exclusivity of the threshold transition rates: $\pi_{L\to F} \pi_{F\to L} = 0$. -/
theorem rateLeaderToFollower_mul_rateFollowerToLeader (ω ωBar : ℝ) :
    rateLeaderToFollower ω ωBar * rateFollowerToLeader ω ωBar = 0 := by
  rw [rateLeaderToFollower_def, rateFollowerToLeader_def]
  split_ifs with hgt hlt
  · linarith
  · simp
  · simp
  · simp

/-- At most one threshold transition is active at any weight:
$\pi_{L\to F} + \pi_{F\to L} \le 1$. -/
theorem rateLeaderToFollower_add_rateFollowerToLeader_le_one (ω ωBar : ℝ) :
    rateLeaderToFollower ω ωBar + rateFollowerToLeader ω ωBar ≤ 1 := by
  rw [rateLeaderToFollower_def, rateFollowerToLeader_def]
  split_ifs with hgt hlt
  · linarith
  · norm_num
  · norm_num
  · norm_num

/-- At the threshold tie $\omega = \bar{\omega}$, $\pi_{L\to F} = 0$. -/
theorem rateLeaderToFollower_eq_zero_at_tie {ω ωBar : ℝ} (h : ω = ωBar) :
    rateLeaderToFollower ω ωBar = 0 := by
  rw [rateLeaderToFollower_def, ite_eq_right_iff]
  intro hgt
  linarith

/-- At the threshold tie $\omega = \bar{\omega}$, $\pi_{F\to L} = 0$. -/
theorem rateFollowerToLeader_eq_zero_at_tie {ω ωBar : ℝ} (h : ω = ωBar) :
    rateFollowerToLeader ω ωBar = 0 := by
  rw [rateFollowerToLeader_def, ite_eq_right_iff]
  intro hlt
  linarith

/-- When $N_L \ge 1$, every point `x` attaining `ensembleMinVal E_obj agents` has
$\pi_{F\to L}(\omega(x), \bar{\omega}) = 1$. -/
theorem rateFollowerToLeader_geneticWeight_eq_one_of_min {d N N_L : ℕ} [NeZero N]
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (agents : Fin N → EuclideanSpace ℝ (Fin d))
    (hNL : 1 ≤ N_L) {x : EuclideanSpace ℝ (Fin d)}
    (hx : E_obj x = ensembleMinVal E_obj agents) :
    rateFollowerToLeader (geneticWeight E_obj agents x) (leaderWeightThreshold N_L N) = 1 := by
  rw [rateFollowerToLeader_def, ite_eq_left_iff]
  intro hnot
  exfalso
  apply hnot
  rw [geneticWeight_eq_zero_of_eq_ensembleMinVal E_obj agents hx, leaderWeightThreshold_def]
  exact div_pos (Nat.cast_pos.mpr hNL) (Nat.cast_pos.mpr (NeZero.pos N))

/-- Every point `x` attaining `ensembleMinVal E_obj agents` has
$\pi_{L\to F}(\omega(x), \bar{\omega}) = 0$. -/
theorem rateLeaderToFollower_geneticWeight_eq_zero_of_min {d N N_L : ℕ} [NeZero N]
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (agents : Fin N → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : E_obj x = ensembleMinVal E_obj agents) :
    rateLeaderToFollower (geneticWeight E_obj agents x) (leaderWeightThreshold N_L N) = 0 := by
  rw [rateLeaderToFollower_def, ite_eq_right_iff]
  intro hgt
  rw [geneticWeight_eq_zero_of_eq_ensembleMinVal E_obj agents hx, leaderWeightThreshold_def] at hgt
  have hnonneg : (0 : ℝ) ≤ (N_L : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg N_L) (Nat.cast_nonneg N)
  linarith

end ThresholdRates

end Papers.arxiv_2411_04840
