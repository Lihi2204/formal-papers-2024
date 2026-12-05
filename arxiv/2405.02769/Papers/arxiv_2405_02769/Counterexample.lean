module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, P. R. Kumar, Shahin
   Shahrampour, "Linear Convergence of Independent Natural Policy Gradient in Games with Entropy
   Regularization", arXiv:2405.02769 (v1), https://arxiv.org/abs/2405.02769. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02769.Convergence
import Mathlib.Tactic

/-!
# Step-Size Overshoot Counterexample for Theorem 3.3

This module constructs a concrete, non-constant 2-player $2 \times 2$ tabular strategic game
(`overshootGame`) and strictly positive initial joint policy (`overshootInitPolicy`) satisfying
every standing assumption of *Linear Convergence of Independent Natural Policy Gradient in Games
with Entropy Regularization* (`arXiv:2405.02769v1`) as well as the literal step-size hypothesis
$0 < \eta < \frac{1}{\tau - 2 \sum_{i=1}^n |\mathcal{A}_i|}$ of Theorem 3.3 (`thm:static`,
`main.tex` line 360), while violating the un-absoluted QRE-gap bound at iteration $k = 1$ when
$\eta > 1 / \tau$ (where $1 - \eta \tau < 0$). See `README.md#formalization-notes`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02769».overshootGame`,
  `Papers.«arxiv-2405.02769».overshootGame_nonconstant`: concrete 2-player $2 \times 2$ game with
  non-constant rewards in $\{0, 1\} \subseteq [0, 1]$.
* `Papers.«arxiv-2405.02769».overshootInitPolicy`,
  `Papers.«arxiv-2405.02769».isPosJointPolicy_overshootInitPolicy`: strictly positive non-uniform
  initial policy $\pi_i^0 = (2/3, 1/3)$ realizable by `Finset.softmax`.
* `Papers.«arxiv-2405.02769».overshootGame_npgIter_one`,
  `Papers.«arxiv-2405.02769».overshootGame_qreGap_npgIter_one`,
  `Papers.«arxiv-2405.02769».thm_static_overshoot_counterexample`: exact one-step NPG policy
  $\pi_i^1 = (1/9, 8/9)$ and strict violation of the un-absoluted Theorem 3.3 inequality at
  $\tau = 10 > 8$ and $\eta = 2 / 5 < 1 / 2$.

## Source correspondence

* Section III.B, Theorem 3.3 (`thm:static`, `main.tex` lines 359–368 and line 390) and Equation
  (3) (`eq:optimal_pi`, line 273): `overshootGame`, `overshootInitPolicy`,
  `thm_static_overshoot_counterexample`.
-/

public section

namespace Papers.arxiv_2405_02769

open ProbabilityTheory GameTheory

/-- A non-constant 2-player $2 \times 2$ strategic game with rewards in $[0, 1]$ in which each
agent $i \in \mathrm{Fin}\;2$ receives reward $1$ if the opponent $1 - i$ plays action $0$, and $0$
if the opponent plays action $1$. -/
def overshootGame : StrategicGame 2 (fun _ ↦ Fin 2) where
  reward i a := if a (1 - i) = 0 then 1 else 0
  reward_nonneg _ _ := by split_ifs <;> norm_num
  reward_le_one _ _ := by split_ifs <;> norm_num

theorem overshootGame_reward_apply (i : Fin 2) (a : Fin 2 → Fin 2) :
    overshootGame.reward i a = if a (1 - i) = 0 then 1 else 0 := by rfl

/-- Every agent's reward function in `overshootGame` is genuinely non-constant across joint
actions. -/
theorem overshootGame_nonconstant :
    ∀ i : Fin 2, ∃ a b : Fin 2 → Fin 2,
      overshootGame.reward i a ≠ overshootGame.reward i b := by
  intro i
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  simp [overshootGame_reward_apply]

/-- For `overshootGame`, the expected reward of agent $i$ under any profile $\pi$ factors as the
sum of agent $i$'s action weights times the opponent's weight on action $0$. -/
theorem overshootGame_expectedReward (i : Fin 2) (π : Fin 2 → Fin 2 → ℝ) :
    overshootGame.expectedReward i π = (∑ x : Fin 2, π i x) * π (1 - i) 0 := by
  let q : Fin 2 → Fin 2 → ℝ := fun j x ↦
    π j x * if j = 1 - i then (if x = 0 then 1 else 0) else 1
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hsub0 : (1 : Fin 2) - 0 = 1 := rfl
  have hsub1 : (1 : Fin 2) - 1 = 0 := rfl
  have hpt : ∀ a : Fin 2 → Fin 2,
      jointDist π a * overshootGame.reward i a = jointDist q a := fun a ↦ by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hsub0, hsub1, jointDist_def,
        Fin.prod_univ_two, q, overshootGame_reward_apply, h10, h01, ↓reduceIte] <;>
      ring
  rw [expectedReward_eq_sum, Finset.sum_congr rfl fun a _ ↦ hpt a, sum_jointDist_eq_prod_sum]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hsub0, hsub1, Fin.prod_univ_two,
      Fin.sum_univ_two, q, h10, h01, ↓reduceIte] <;>
    ring

/-- For `overshootGame`, the marginalized reward of agent $i$ at every action
$a_i \in \mathrm{Fin}\;2$ is equal to the opponent's probability $\pi_{1-i}(0)$ of playing action
$0$. -/
theorem overshootGame_marginalReward (π : Fin 2 → Fin 2 → ℝ) (i a_i : Fin 2) :
    overshootGame.marginalReward i π a_i = π (1 - i) 0 := by
  have hne : 1 - i ≠ i := by fin_cases i <;> decide
  rw [marginalReward_eq_expectedReward_single, overshootGame_expectedReward,
    Function.update_self, (ProbabilityTheory.isProbDist_pi_single a_i).sum_eq_one, one_mul,
    Function.update_of_ne hne]

/-- Because each agent's marginalized reward in `overshootGame` is independent of its own action,
the Boltzmann best response `overshootGame.qreBestResponse τ π i` is the uniform distribution
$(1/2, 1/2)$ on $\mathrm{Fin}\;2$. -/
theorem overshootGame_qreBestResponse (τ : ℝ) (π : Fin 2 → Fin 2 → ℝ) (i a_i : Fin 2) :
    overshootGame.qreBestResponse τ π i a_i = 1 / 2 := by
  have hfun : (fun b : Fin 2 ↦ overshootGame.marginalReward i π b / τ) =
      fun _ : Fin 2 ↦ π (1 - i) 0 / τ := by
    ext b; rw [overshootGame_marginalReward]
  rw [qreBestResponse_def, hfun, Finset.softmax_const Finset.univ_nonempty]
  simp

/-- Strictly positive non-uniform initial joint policy $\pi_i^0 = (2/3, 1/3)$ for both agents in
`overshootGame`. -/
noncomputable def overshootInitPolicy : Fin 2 → Fin 2 → ℝ :=
  fun _ a ↦ if a = 0 then 2 / 3 else 1 / 3

theorem overshootInitPolicy_apply (i a : Fin 2) :
    overshootInitPolicy i a = if a = 0 then 2 / 3 else 1 / 3 := by rfl

theorem isPosProbDist_overshootInitPolicy (i : Fin 2) :
    IsPosProbDist (overshootInitPolicy i) := by
  rw [isPosProbDist_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · fin_cases a <;> simp [overshootInitPolicy]
  · simp [overshootInitPolicy, Fin.sum_univ_two]; norm_num

theorem isPosJointPolicy_overshootInitPolicy : IsPosJointPolicy overshootInitPolicy :=
  (isPosJointPolicy_iff _).mpr isPosProbDist_overshootInitPolicy

theorem isJointPolicy_overshootInitPolicy : IsJointPolicy overshootInitPolicy :=
  isPosJointPolicy_overshootInitPolicy.isJointPolicy

/-- Initial $\ell^\infty$ log-ratio distance $\|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty =
\log(3/2)$ for `overshootGame` and `overshootInitPolicy`. -/
theorem overshootGame_norm_log_init_sub (τ : ℝ) (i : Fin 2) :
    ‖fun a_i : Fin 2 ↦
      Real.log (overshootInitPolicy i a_i) -
        Real.log (overshootGame.qreBestResponse τ overshootInitPolicy i a_i)‖ =
      Real.log (3 / 2) := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h0 : |Real.log (overshootInitPolicy i 0) -
      Real.log (overshootGame.qreBestResponse τ overshootInitPolicy i 0)| =
      Real.log (4 / 3) := by
    simp only [overshootInitPolicy_apply, ↓reduceIte, overshootGame_qreBestResponse]
    rw [← Real.log_div (by norm_num) (by norm_num),
      show (2 / 3 : ℝ) / (1 / 2) = 4 / 3 by norm_num,
      abs_of_pos (Real.log_pos (by norm_num))]
  have h1 : |Real.log (overshootInitPolicy i 1) -
      Real.log (overshootGame.qreBestResponse τ overshootInitPolicy i 1)| =
      Real.log (3 / 2) := by
    simp only [overshootInitPolicy_apply, h10, ↓reduceIte, overshootGame_qreBestResponse]
    rw [abs_sub_comm, ← Real.log_div (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) / (1 / 3) = 3 / 2 by norm_num,
      abs_of_pos (Real.log_pos (by norm_num))]
  have hle : Real.log (4 / 3) ≤ Real.log (3 / 2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Real.log_nonneg (by norm_num))]
    intro a
    rw [Real.norm_eq_abs]
    fin_cases a
    · simpa [h0] using hle
    · simp [h1]
  · have hbound := norm_le_pi_norm (fun a_i : Fin 2 ↦
      Real.log (overshootInitPolicy i a_i) -
        Real.log (overshootGame.qreBestResponse τ overshootInitPolicy i a_i)) 1
    rw [Real.norm_eq_abs, h1] at hbound
    exact hbound

theorem overshootGame_sup_norm_log_init_sub (τ : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
      ‖fun a_i : Fin 2 ↦
        Real.log (overshootInitPolicy i a_i) -
          Real.log (overshootGame.qreBestResponse τ overshootInitPolicy i a_i)‖) =
      Real.log (3 / 2) := by
  simp_rw [overshootGame_norm_log_init_sub τ]
  exact Finset.sup'_const Finset.univ_nonempty (Real.log (3 / 2))

private theorem rpow_neg_three {x : ℝ} (hx : 0 < x) :
    x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Exact one-step NPG policy $\pi_i^1 = (1/9, 8/9)$ in `overshootGame` from `overshootInitPolicy`
with regularization $\tau = 10$ and step size $\eta = 2 / 5$ (where $1 - \eta \tau = -3$). -/
theorem overshootGame_npgIter_one (i a : Fin 2) :
    overshootGame.npgIter 10 (2 / 5) overshootInitPolicy 1 i a =
      if a = 0 then 1 / 9 else 8 / 9 := by
  simp only [npgIter_succ, npgIter_zero, npgStep_def, npgAgentStep_def,
    overshootGame_marginalReward, Fin.sum_univ_two]
  have hexp : Real.exp (2 / 5 * overshootInitPolicy (1 - i) 0) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hpow : (1 : ℝ) - 2 / 5 * 10 = -3 := by norm_num
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h0 : overshootInitPolicy i 0 ^ (-3 : ℝ) = 27 / 8 := by
    simp only [overshootInitPolicy_apply, ↓reduceIte]
    rw [rpow_neg_three (by norm_num)]; norm_num
  have h1 : overshootInitPolicy i 1 ^ (-3 : ℝ) = 27 := by
    simp only [overshootInitPolicy_apply, h10, ↓reduceIte]
    rw [rpow_neg_three (by norm_num)]; norm_num
  rw [hpow, h0, h1]
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, h0]
    field_simp [hexp]; ring
  · simp only [Fin.mk_one, Fin.isValue, h10, ↓reduceIte, h1]
    field_simp [hexp]; ring

/-- Exact value of the QRE-gap at iteration $k = 1$ for `overshootGame` with $\tau = 10$ and
$\eta = 2 / 5$:
$\mathrm{QRE\text{-}gap}_{10}(\pi^1) =
10 \left(\frac{1}{9} \log(2/9) + \frac{8}{9} \log(16/9)\right)$. -/
theorem overshootGame_qreGap_npgIter_one :
    overshootGame.qreGap 10 (overshootGame.npgIter 10 (2 / 5) overshootInitPolicy 1) =
      10 * ((1 / 9) * Real.log (2 / 9) + (8 / 9) * Real.log (16 / 9)) := by
  have hπ₁ : IsJointPolicy (overshootGame.npgIter 10 (2 / 5) overshootInitPolicy 1) :=
    isJointPolicy_npgIter overshootGame 10 (2 / 5) isPosJointPolicy_overshootInitPolicy 1
  rw [qreGap_eq_tau_mul_max_dotProduct_log_sub overshootGame (by norm_num : (0 : ℝ) < 10) hπ₁]
  have hagent : ∀ i : Fin 2,
      overshootGame.npgIter 10 (2 / 5) overshootInitPolicy 1 i ⬝ᵥ
        (fun a_i : Fin 2 ↦
          Real.log (overshootGame.npgIter 10 (2 / 5) overshootInitPolicy 1 i a_i) -
            Real.log (overshootGame.qreBestResponse 10
              (overshootGame.npgIter 10 (2 / 5) overshootInitPolicy 1) i a_i)) =
        (1 / 9) * Real.log (2 / 9) + (8 / 9) * Real.log (16 / 9) := fun i ↦ by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [dotProduct, Fin.sum_univ_two]
    simp only [overshootGame_npgIter_one, overshootGame_qreBestResponse, Fin.isValue,
      ↓reduceIte, hne]
    rw [← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num),
      show (1 / 9 : ℝ) / (1 / 2) = 2 / 9 by norm_num,
      show (8 / 9 : ℝ) / (1 / 2) = 16 / 9 by norm_num]
  simp_rw [hagent]
  rw [Finset.sup'_const Finset.univ_nonempty]

/-- Numerical logarithmic inequality showing that the one-step QRE-gap after overshooting
$\eta = 2 / 5 > 1 / \tau = 1 / 10$ strictly exceeds $4 \log(3 / 2)$. -/
theorem four_mul_log_three_halves_lt_overshoot_qreGap :
    4 * Real.log (3 / 2) <
      10 * ((1 / 9) * Real.log (2 / 9) + (8 / 9) * Real.log (16 / 9)) := by
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hstep1 : 4 * Real.log (3 / 2) < (10 / 9) * Real.log ((3 / 2 : ℝ) ^ (4 : ℕ)) := by
    rw [Real.log_pow]; push_cast; linarith
  have hstep2 : 10 * ((1 / 9) * Real.log (2 / 9) + (8 / 9) * Real.log (16 / 9)) =
      (10 / 9) * Real.log ((2 / 9 : ℝ) * (16 / 9 : ℝ) ^ (8 : ℕ)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hstep3 : Real.log ((3 / 2 : ℝ) ^ (4 : ℕ)) <
      Real.log ((2 / 9 : ℝ) * (16 / 9 : ℝ) ^ (8 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [hstep2]
  exact hstep1.trans (mul_lt_mul_of_pos_left hstep3 (by norm_num))

/-- Counterexample showing that the literal step-size condition
$\eta < \frac{1}{\tau - 2 \sum_{i \in [n]} |\mathcal{A}_i|}$ without the upper bound
$\eta \le 1 / \tau$ allows $1 - \eta \tau < 0$ and violates the un-absoluted QRE-gap bound at
iteration $k = 1$ on the 2-player $2 \times 2$ game `overshootGame`. -/
theorem thm_static_overshoot_counterexample :
    let G := overshootGame
    let τ : ℝ := 10
    let η : ℝ := 2 / 5
    let π₀ := overshootInitPolicy
    2 * (∑ _i : Fin 2, (Fintype.card (Fin 2) : ℝ)) < τ ∧
      0 < η ∧
      η < 1 / (τ - 2 * ∑ _i : Fin 2, (Fintype.card (Fin 2) : ℝ)) ∧
      IsPosJointPolicy π₀ ∧
      2 * τ * (1 - η * τ + 2 * η * ∑ _i : Fin 2, (Fintype.card (Fin 2) : ℝ)) ^ (1 : ℕ) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖) <
        G.qreGap τ (G.npgIter τ η π₀ 1) := by
  dsimp only
  have hsum : (∑ _i : Fin 2, (Fintype.card (Fin 2) : ℝ)) = 4 := by
    simp; norm_num
  refine ⟨by rw [hsum]; norm_num, by norm_num, by rw [hsum]; norm_num,
    isPosJointPolicy_overshootInitPolicy, ?_⟩
  rw [hsum, overshootGame_sup_norm_log_init_sub 10, overshootGame_qreGap_npgIter_one,
    show (2 : ℝ) * 10 * (1 - 2 / 5 * 10 + 2 * (2 / 5) * 4) ^ (1 : ℕ) = 4 by norm_num]
  exact four_mul_log_three_halves_lt_overshoot_qreGap

end Papers.arxiv_2405_02769
