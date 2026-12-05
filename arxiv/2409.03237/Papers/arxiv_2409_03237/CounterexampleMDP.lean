module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Explicit 5-State MDP Counterexample under Huber Reward Attacks

Formalization of `Figure 1` (`\label{fig:MDP}`) and `Theorem 2` (`\label{thm:example}`) of
Maity and Mitra (`arXiv:2409.03237v1`, Section 3): on an explicit 5-state, 2-action MDP, a Huber
reward attack with arbitrary $\varepsilon \in (0, 1)$ can induce an arbitrarily large attack gap
$\|\tilde{Q}^*_c - Q^*\|_\infty = 2d + \kappa$ while flipping the optimal action at state $1$
from $L$ to $R$.

## Main declarations

* `Papers.«arxiv-2409.03237».exampleKernel`, `Papers.«arxiv-2409.03237».exampleCleanReward`,
  `Papers.«arxiv-2409.03237».exampleAttackSignal`, `Papers.«arxiv-2409.03237».exampleAttackReward`:
  the 5-state, 2-action MDP and Huber attack channel (`Figure 1` and `Theorem 2`).
* `Papers.«arxiv-2409.03237».exampleCleanQ`, `Papers.«arxiv-2409.03237».examplePerturbedQ`,
  `Papers.«arxiv-2409.03237».example_optQValue_clean`,
  `Papers.«arxiv-2409.03237».example_optQValue_perturbed`: closed-form clean and perturbed optimal
  action-value functions.
* `Papers.«arxiv-2409.03237».example_norm_optQValue_sub`,
  `Papers.«arxiv-2409.03237».example_optimal_action_flip`,
  `Papers.«arxiv-2409.03237».theorem_example`: exact $\ell_\infty$ gap and optimal-action flip
  (`Theorem 2`).

## Source correspondence

* Section 3 (`\label{sec:Motivation}`), `Figure 1` (`\label{fig:MDP}`) and `Theorem 2`
  (`\label{thm:example}`): `exampleKernel`, `exampleCleanReward`, `exampleAttackSignal`,
  `exampleAttackReward`, `perturbedMeanReward_example`, `exampleCleanQ`, `examplePerturbedQ`,
  `example_optQValue_clean`, `example_optQValue_perturbed`, `example_norm_optQValue_sub`,
  `example_optimal_action_flip`, `theorem_example`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2409_03237

private def twoPointStatePMF {s₁ s₂ : Fin 5} (hs : s₁ ≠ s₂) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin 5) :=
  ⟨fun s' ↦ if s' = s₁ then ENNReal.ofReal p else if s' = s₂ then ENNReal.ofReal (1 - p) else 0, by
    convert hasSum_fintype _ using 1
    rw [Fin.sum_univ_five]
    have hadd : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    have hadd' : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
      rw [add_comm, hadd]
    fin_cases s₁ <;> fin_cases s₂ <;> simp_all⟩

private lemma twoPointStatePMF_apply {s₁ s₂ : Fin 5} (hs : s₁ ≠ s₂) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s' : Fin 5) :
    (twoPointStatePMF hs p hp0 hp1 s').toReal =
      if s' = s₁ then p else if s' = s₂ then 1 - p else 0 := by
  change (if s' = s₁ then ENNReal.ofReal p else
    if s' = s₂ then ENNReal.ofReal (1 - p) else 0).toReal = _
  split_ifs with h1 h2
  · exact ENNReal.toReal_ofReal hp0
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)
  · rfl

/-- Transition kernel $P(\cdot \mid s, a)$ of the 5-state, 2-action MDP in `Figure 1`
(`\label{fig:MDP}` of `arXiv:2409.03237v1`), with states `{0, 1, 2, 3, 4}` representing
`{1, 2, 3, 4, 5}` and actions `true = L`, `false = R`. -/
def exampleKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Fin 5) (a : Bool) : PMF (Fin 5) :=
  match s with
  | 0 => if a then twoPointStatePMF (by decide : (1 : Fin 5) ≠ 4) p hp0 hp1
         else twoPointStatePMF (by decide : (2 : Fin 5) ≠ 3) p hp0 hp1
  | 1 => twoPointStatePMF (by decide : (1 : Fin 5) ≠ 4) p hp0 hp1
  | 2 => twoPointStatePMF (by decide : (2 : Fin 5) ≠ 3) p hp0 hp1
  | 3 => PMF.pure 3
  | 4 => PMF.pure 4

/-- Clean reward function $R(s, a)$ of the 5-state MDP in `Theorem 2` (`\label{thm:example}` of
`arXiv:2409.03237v1`): $R(1, L) = d$, $R(1, R) = -d$, $R(2, \cdot) = R(3, \cdot) = 1$, and
$R(4, \cdot) = R(5, \cdot) = 0$. -/
def exampleCleanReward (d : ℝ) (s : Fin 5) (a : Bool) : ℝ :=
  match s with
  | 0 => if a then d else -d
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0

/-- Adversarial attack signal $C = ((2 - \varepsilon) d + \kappa) / \varepsilon$ used in
`Theorem 2` (`\label{thm:example}` of `arXiv:2409.03237v1`). -/
def exampleAttackSignal (d κ ε : ℝ) : ℝ :=
  ((2 - ε) * d + κ) / ε

/-- Corrupted conditional mean reward $C(s, a)$ under the Huber attack in `Theorem 2`
(`\label{thm:example}` of `arXiv:2409.03237v1`): $C(1, L) = -C_{\mathrm{sig}}$,
$C(1, R) = C_{\mathrm{sig}}$, and $C(s, a) = R(s, a)$ for $s \in \{2, 3, 4, 5\}$. -/
def exampleAttackReward (d κ ε : ℝ) (s : Fin 5) (a : Bool) : ℝ :=
  match s with
  | 0 => if a then -exampleAttackSignal d κ ε else exampleAttackSignal d κ ε
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0

/-- Perturbed expected reward $\tilde{R}_c = (1 - \varepsilon) R + \varepsilon C$ for the
5-state MDP example (`arXiv:2409.03237v1`, proof of `Theorem 2`). -/
lemma perturbedMeanReward_example {ε : ℝ} (hε : ε ≠ 0) (d κ : ℝ) (s : Fin 5) (a : Bool) :
    perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε) s a =
      match s with
      | 0 => if a then -d - κ else d + κ
      | 1 => 1
      | 2 => 1
      | 3 => 0
      | 4 => 0 := by
  simp only [perturbedMeanReward_apply, exampleCleanReward, exampleAttackReward,
    exampleAttackSignal]
  fin_cases s <;> fin_cases a <;> simp <;> field_simp [hε] <;> ring

/-- Closed-form clean optimal action-value function $Q^*$ for `exampleKernel` and
`exampleCleanReward` (`arXiv:2409.03237v1`, proof of `Theorem 2`). -/
def exampleCleanQ (γ p d : ℝ) (sa : Fin 5 × Bool) : ℝ :=
  let β := p * γ / (1 - γ * p)
  match sa.1 with
  | 0 => if sa.2 then d + β else -d + β
  | 1 => 1 / (1 - γ * p)
  | 2 => 1 / (1 - γ * p)
  | 3 => 0
  | 4 => 0

/-- Closed-form perturbed optimal action-value function $\tilde{Q}^*_c$ for `exampleKernel` and
`perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε)`
(`arXiv:2409.03237v1`, proof of `Theorem 2`). -/
def examplePerturbedQ (γ p d κ : ℝ) (sa : Fin 5 × Bool) : ℝ :=
  let β := p * γ / (1 - γ * p)
  match sa.1 with
  | 0 => if sa.2 then -d - κ + β else d + κ + β
  | 1 => 1 / (1 - γ * p)
  | 2 => 1 / (1 - γ * p)
  | 3 => 0
  | 4 => 0

private lemma one_sub_mul_pos {γ p : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp₁ : p ≤ 1) :
    0 < 1 - γ * p := by
  nlinarith

/-- Explicit formula for `optQValue` on the clean 5-state MDP (`Theorem 2` proof). -/
theorem example_optQValue_clean {γ p : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (d : ℝ) :
    optQValue (exampleKernel p hp₀ hp₁) (exampleCleanReward d) hγ₀ hγ₁ = exampleCleanQ γ p d := by
  symm
  refine optQValue_unique (exampleKernel p hp₀ hp₁) (exampleCleanReward d) hγ₀ hγ₁ ?_
  have hden : 1 - γ * p ≠ 0 := (one_sub_mul_pos hγ₀ hγ₁ hp₁).ne'
  ext ⟨s, a⟩
  rw [qBellmanOp_apply, Fin.sum_univ_five]
  fin_cases s <;> fin_cases a <;>
    simp [exampleKernel, exampleCleanReward, exampleCleanQ,
      twoPointStatePMF_apply (by decide : (1 : Fin 5) ≠ 4) p hp₀ hp₁,
      twoPointStatePMF_apply (by decide : (2 : Fin 5) ≠ 3) p hp₀ hp₁] <;>
    field_simp [hden] <;> ring

/-- Explicit formula for `optQValue` on the Huber-perturbed 5-state MDP (`Theorem 2` proof). -/
theorem example_optQValue_perturbed {γ p ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hε : ε ≠ 0) (d κ : ℝ) :
    optQValue (exampleKernel p hp₀ hp₁)
      (perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε)) hγ₀ hγ₁ =
      examplePerturbedQ γ p d κ := by
  symm
  refine optQValue_unique (exampleKernel p hp₀ hp₁)
    (perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε)) hγ₀ hγ₁ ?_
  have hden : 1 - γ * p ≠ 0 := (one_sub_mul_pos hγ₀ hγ₁ hp₁).ne'
  ext ⟨s, a⟩
  rw [qBellmanOp_apply, Fin.sum_univ_five, perturbedMeanReward_example hε]
  fin_cases s <;> fin_cases a <;>
    simp [exampleKernel, examplePerturbedQ,
      twoPointStatePMF_apply (by decide : (1 : Fin 5) ≠ 4) p hp₀ hp₁,
      twoPointStatePMF_apply (by decide : (2 : Fin 5) ≠ 3) p hp₀ hp₁] <;>
    field_simp [hden] <;> ring

/-- Exact $\ell_\infty$ gap $\|\tilde{Q}^*_c - Q^*\|_\infty = 2d + \kappa$ for the 5-state MDP
example (`arXiv:2409.03237v1`, proof of `Theorem 2`). -/
theorem example_norm_optQValue_sub {γ p ε d κ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hε : 0 < ε) (hd : 0 < d) (hκ : 0 < κ) :
    ‖optQValue (exampleKernel p hp₀ hp₁)
        (perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε)) hγ₀ hγ₁ -
      optQValue (exampleKernel p hp₀ hp₁) (exampleCleanReward d) hγ₀ hγ₁‖ = 2 * d + κ := by
  rw [example_optQValue_perturbed hγ₀ hγ₁ hp₀ hp₁ hε.ne' d κ,
    example_optQValue_clean hγ₀ hγ₁ hp₀ hp₁ d]
  have hnonneg : 0 ≤ 2 * d + κ := by linarith
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hnonneg]
    rintro ⟨s, a⟩
    fin_cases s <;> fin_cases a <;>
      (simp only [Pi.sub_apply, examplePerturbedQ, exampleCleanQ, ↓reduceIte,
        Bool.false_eq_true, Real.norm_eq_abs]
       rw [abs_le]
       constructor <;> linarith)
  · have h0 := norm_le_pi_norm (examplePerturbedQ γ p d κ - exampleCleanQ γ p d) (0, true)
    simp only [Pi.sub_apply, examplePerturbedQ, exampleCleanQ, ↓reduceIte, Real.norm_eq_abs] at h0
    have heq : (-d - κ + p * γ / (1 - γ * p)) - (d + p * γ / (1 - γ * p)) = -(2 * d + κ) := by
      ring
    rw [heq, abs_neg, abs_of_nonneg hnonneg] at h0
    exact h0

/-- Optimal action flip at state `0` (paper state `1`): $Q^*(1, L) > Q^*(1, R)$ without attack,
whereas $\tilde{Q}^*_c(1, R) > \tilde{Q}^*_c(1, L)$ under the Huber attack
(`arXiv:2409.03237v1`, proof of `Theorem 2`). -/
theorem example_optimal_action_flip {γ p ε d κ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hε : 0 < ε) (hd : 0 < d) (hκ : 0 < κ) :
    optQValue (exampleKernel p hp₀ hp₁) (exampleCleanReward d) hγ₀ hγ₁ (0, false) <
      optQValue (exampleKernel p hp₀ hp₁) (exampleCleanReward d) hγ₀ hγ₁ (0, true) ∧
    optQValue (exampleKernel p hp₀ hp₁)
      (perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε)) hγ₀ hγ₁
      (0, true) <
    optQValue (exampleKernel p hp₀ hp₁)
      (perturbedMeanReward ε (exampleCleanReward d) (exampleAttackReward d κ ε)) hγ₀ hγ₁
      (0, false) := by
  rw [example_optQValue_clean hγ₀ hγ₁ hp₀ hp₁ d,
    example_optQValue_perturbed hγ₀ hγ₁ hp₀ hp₁ hε.ne' d κ]
  simp only [exampleCleanQ, examplePerturbedQ, ↓reduceIte, Bool.false_eq_true]
  constructor <;> linarith

/-- **Theorem 2** (`\label{thm:example}` of `arXiv:2409.03237v1`): for every discount factor
$\gamma \in [0, 1)$, transition parameter $p \in [0, 1]$, corruption level $\varepsilon \in (0, 1)$,
and target error threshold $M > 0$, there exist a 5-state, 2-action MDP and a Huber attack
channel such that $\|\tilde{Q}^*_c - Q^*\|_\infty > M$ and the optimal action at state `0` flips
from `true` ($L$) to `false` ($R$). -/
theorem theorem_example {γ p ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (M : ℝ) :
    ∃ (R C : Fin 5 → Bool → ℝ),
      M < ‖optQValue (exampleKernel p hp₀ hp₁) (perturbedMeanReward ε R C) hγ₀ hγ₁ -
            optQValue (exampleKernel p hp₀ hp₁) R hγ₀ hγ₁‖ ∧
      optQValue (exampleKernel p hp₀ hp₁) R hγ₀ hγ₁ (0, false) <
        optQValue (exampleKernel p hp₀ hp₁) R hγ₀ hγ₁ (0, true) ∧
      optQValue (exampleKernel p hp₀ hp₁) (perturbedMeanReward ε R C) hγ₀ hγ₁ (0, true) <
        optQValue (exampleKernel p hp₀ hp₁) (perturbedMeanReward ε R C) hγ₀ hγ₁ (0, false) := by
  let _ := hε₁
  let κ := max M 0 + 1
  have hκ : 0 < κ := by
    have : 0 ≤ max M 0 := le_max_right M 0
    dsimp [κ]; linarith
  refine ⟨exampleCleanReward 1, exampleAttackReward 1 κ ε, ?_, ?_⟩
  · rw [example_norm_optQValue_sub hγ₀ hγ₁ hp₀ hp₁ hε₀ zero_lt_one hκ]
    have : M ≤ max M 0 := le_max_left M 0
    dsimp [κ]; linarith
  · exact example_optimal_action_flip hγ₀ hγ₁ hp₀ hp₁ hε₀ zero_lt_one hκ

end Papers.arxiv_2409_03237
