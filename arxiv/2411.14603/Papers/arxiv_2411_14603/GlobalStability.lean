module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samantha J. Brozak, Sophia Peralta, Tin
   Phan, John D. Nagy, Yang Kuang, "Dynamics of an LPAA model for Tribolium Growth: Insights
   into Population Chaos", arXiv:2411.14603, https://arxiv.org/abs/2411.14603, DOI:
   https://doi.org/10.1137/24M1633881. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import Papers.arxiv_2411_14603.LocalStability

/-!
# Global Stability of the Positive Steady State in the LPAA Model

This module formalizes Section 7 of Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy,
and Yang Kuang, *Dynamics of an LPAA model for Tribolium growth: Insights into population chaos*
(`main.tex`), establishing global convergence of nontrivial
nonnegative trajectories of the 4-stage LPAA *Tribolium* model to the interior equilibrium $E^*$:

1. **Finite-time strict positivity of nontrivial nonnegative orbits**: every nonnegative trajectory
   with $x_0(3) > 0$ maintains $A_2(t) > 0$ for all $t \ge 0$, and every nonzero nonnegative initial
   state $x_0 \in \mathbb{R}_+^4 \setminus \{0\}$ satisfies $A_2(t) > 0$ for all $t \ge 3$ and has
   all four stage compartments strictly positive for all $t \ge 6$.
2. **Scalar 3-delay mature-adult reduction and negative feedback**: the fourth-order delay operator
   `Papers.arxiv_2411_14603.lpaaDelayStep` governing
   $A_2(t+4) = F(A_2(t), A_2(t+1), A_2(t+2), A_2(t+3))$, explicit initial-history formulas for
   $A_2(0), A_2(1), A_2(2), A_2(3)$ in terms of $(L(0), P(0), A_1(0), A_2(0))$, classification of
   diagonal fixed points $\{0, A_2^*\}$, and the strict negative-feedback inequality
   $(u - A_2^*)(F(u, u, u, u) - u) < 0$ for all $u > 0$ with $u \ne A_2^*$.
3. **Dissipative step inequality and asymptotic `limsup` ceiling**: the one-step affine upper bound
   $A_2(t+1) \le (1 - \mu_a) A_2(t) + b(1 - \mu_l)(1 - \mu_p) / (e c_1)$ for $t \ge 3$, the exact
   finite-step geometric upper comparison preserving $A_2(3)$, guarded `IsBoundedUnder` and
   `IsCoboundedUnder` well-posedness with $\limsup_{t \to \infty} A_2(t) \le R_0 / (e c_1)$, and
   eventual absorption into $(0, 1 / c_1)$ whenever $R_0 < e$.
4. **Monotonicity, global asymptotic stability, and global-versus-local threshold comparison**:
   calculus-free monotonicity of `Papers.arxiv_2411_14603.lpaaDelayStep` on $[0, 1 / c_1]^4$,
   $(0, 1 / c_1]^4$, and $(0, 1 / c_1)^4$, global convergence and
   `IsDiscreteGloballyAsymptoticallyStableIn` on $\mathbb{R}_+^4 \setminus \{0\}$ under
   $1 < R_0 < \mathrm{lpaaGlobalStabilityBound}$ (for $c_2 > 0$) as well as under $1 < R_0 < e$
   when $c_2 = 0$, exact `↔` basin characterizations on $\mathbb{R}_+^4$, strict containment of
   `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound` inside
   `Papers.arxiv_2411_14603.lpaaLocalStabilityBound`, and an explicit parameter witness realizing
   the global stability regime.

## Main declarations

- **Finite-time strict positivity**:
  - `Papers.arxiv_2411_14603.iterate_lpaaStep_three_pos_of_pos`,
    `Papers.arxiv_2411_14603.iterate_three_lpaaStep_three_pos`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_three_pos`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_pos`.
- **Scalar 3-delay operator, history formulas, and diagonal negative feedback**:
  - `Papers.arxiv_2411_14603.lpaaDelayStep`, `Papers.arxiv_2411_14603.lpaaDelayStep_def`,
    `Papers.arxiv_2411_14603.lpaaDelayStep_apply`,
    `Papers.arxiv_2411_14603.continuous_lpaaDelayStep`,
    `Papers.arxiv_2411_14603.isDelaySolution_lpaaStep_three`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_three_eq_delayOrbit`.
  - `Papers.arxiv_2411_14603.iterate_zero_lpaaStep_three`,
    `Papers.arxiv_2411_14603.iterate_one_lpaaStep_three`,
    `Papers.arxiv_2411_14603.iterate_two_lpaaStep_three`,
    `Papers.arxiv_2411_14603.iterate_three_lpaaStep_three`.
  - `Papers.arxiv_2411_14603.lpaaDelayStep_const`,
    `Papers.arxiv_2411_14603.lpaaDelayStep_const_zero`,
    `Papers.arxiv_2411_14603.lpaaDelayStep_const_lpaaPositiveMature`,
    `Papers.arxiv_2411_14603.lpaaDelayStep_const_eq_iff`,
    `Papers.arxiv_2411_14603.mul_lpaaDelayStep_const_sub_lt_zero`.
- **Dissipative geometric bound and guarded `limsup` ceiling**:
  - `Papers.arxiv_2411_14603.iterate_succ_lpaaStep_three_le`,
    `Papers.arxiv_2411_14603.iterate_add_three_lpaaStep_three_le_geom`,
    `Papers.arxiv_2411_14603.isBoundedUnder_and_limsup_iterate_lpaaStep_three_le`,
    `Papers.arxiv_2411_14603.limsup_iterate_lpaaStep_three_le_reproductionNumber_div`,
    `Papers.arxiv_2411_14603.limsup_iterate_lpaaStep_three_le`,
    `Papers.arxiv_2411_14603.eventually_iterate_lpaaStep_three_lt_one_div`.
- **Monotonicity, global stability, and threshold comparison**:
  - `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound`,
    `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound_def`,
    `Papers.arxiv_2411_14603.pos_c₁_of_one_lt_lpaaGlobalStabilityBound`,
    `Papers.arxiv_2411_14603.lt_exp_and_mul_le_of_lt_lpaaGlobalStabilityBound`.
  - `Papers.arxiv_2411_14603.monotoneOn_lpaaDelayStep_Icc`,
    `Papers.arxiv_2411_14603.monotoneOn_lpaaDelayStep`,
    `Papers.arxiv_2411_14603.monotoneOn_lpaaDelayStep_Ioo`,
    `Papers.arxiv_2411_14603.lpaaPositiveMature_lt_one_div`.
  - `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_iff`,
    `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_of_mul_le`,
    `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState`,
    `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_iff_ne_zero`,
    `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂`,
    `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂_iff_ne_zero`.
  - `Papers.arxiv_2411_14603.isDiscreteLyapunovStable_lpaaPositiveState_of_mul_le`,
    `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState`,
    `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_zero_c₂`,
    `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound_lt_local`,
    `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_example`.

## Source correspondence

Corresponds to `main.tex`, Section 7:

- Finite-time strict positivity of mature adults and all four stage compartments from nontrivial
  nonnegative initial states: `Papers.arxiv_2411_14603.iterate_lpaaStep_three_pos_of_pos`,
  `Papers.arxiv_2411_14603.iterate_lpaaStep_three_pos`,
  `Papers.arxiv_2411_14603.iterate_lpaaStep_pos`.
- Scalar 3-delay recurrence Eq. (7.1), initial history formulas, diagonal equilibria, and diagonal
  negative feedback: `Papers.arxiv_2411_14603.lpaaDelayStep`,
  `Papers.arxiv_2411_14603.isDelaySolution_lpaaStep_three`,
  `Papers.arxiv_2411_14603.iterate_zero_lpaaStep_three`,
  `Papers.arxiv_2411_14603.iterate_one_lpaaStep_three`,
  `Papers.arxiv_2411_14603.iterate_two_lpaaStep_three`,
  `Papers.arxiv_2411_14603.iterate_three_lpaaStep_three`,
  `Papers.arxiv_2411_14603.lpaaDelayStep_const_eq_iff`,
  `Papers.arxiv_2411_14603.mul_lpaaDelayStep_const_sub_lt_zero`.
- Dissipative step bound, exact finite-step geometric comparison preserving the initial mature-adult
  factor $A_2(3)$, asymptotic ceiling Eq. (7.2), and eventual entry below $1 / c_1$:
  `Papers.arxiv_2411_14603.iterate_succ_lpaaStep_three_le`,
  `Papers.arxiv_2411_14603.iterate_add_three_lpaaStep_three_le_geom`,
  `Papers.arxiv_2411_14603.isBoundedUnder_and_limsup_iterate_lpaaStep_three_le`,
  `Papers.arxiv_2411_14603.limsup_iterate_lpaaStep_three_le_reproductionNumber_div`,
  `Papers.arxiv_2411_14603.limsup_iterate_lpaaStep_three_le`,
  `Papers.arxiv_2411_14603.eventually_iterate_lpaaStep_three_lt_one_div`.
- Monotonicity of $F$ on $(0, 1 / c_1)^4$, Theorem 7.1 global asymptotic stability, special case
  $c_2 = 0$ reducing to $1 < R_0 < e$, and strict containment of the global stability region inside
  the local stability region (Figure 4): `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound`,
  `Papers.arxiv_2411_14603.monotoneOn_lpaaDelayStep`,
  `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState`,
  `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_iff_ne_zero`,
  `Papers.arxiv_2411_14603.tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂_iff_ne_zero`,
  `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState`,
  `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_zero_c₂`,
  `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound_lt_local`.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2411_14603

/-! ### 1. Finite-Time Strict Positivity of Nontrivial Nonnegative Orbits -/

section StrictPositivity

private lemma lpaaStep_three_pos_of_three_pos {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hμa : μa < 1) (hx₂ : 0 ≤ x 2) (hx₃ : 0 < x 3) :
    0 < lpaaStep b μl μp μa c₁ c₂ x 3 := by
  rw [lpaaStep_three]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hx₂ (Real.exp_pos _).le)
    (mul_pos (sub_pos.mpr hμa) hx₃)

private lemma lpaaStep_three_pos_of_two_pos {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hμa : μa ≤ 1) (hx₂ : 0 < x 2) (hx₃ : 0 ≤ x 3) :
    0 < lpaaStep b μl μp μa c₁ c₂ x 3 := by
  rw [lpaaStep_three]
  exact add_pos_of_pos_of_nonneg (mul_pos hx₂ (Real.exp_pos _))
    (mul_nonneg (sub_nonneg.mpr hμa) hx₃)

/-- If a nonnegative initial state `x₀` has strictly positive mature-adult density `0 < x₀ 3`, then
the mature-adult coordinate remains strictly positive along all forward iterates whenever `0 ≤ b`,
`μl ≤ 1`, `μp ≤ 1`, and `μa < 1`. -/
theorem iterate_lpaaStep_three_pos_of_pos {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa < 1)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hx₃ : 0 < x₀ 3) (t : ℕ) :
    0 < (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3 := by
  induction t with
  | zero => exact hx₃
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact lpaaStep_three_pos_of_three_pos hμa
      (iterate_lpaaStep_nonneg hb hμl hμp hμa.le hx₀ t 2) ih

/-- Every nonzero nonnegative initial state `x₀` produces a strictly positive mature-adult density
at step `t = 3` whenever `0 ≤ b`, `μl < 1`, `μp < 1`, and `μa < 1`. -/
theorem iterate_three_lpaaStep_three_pos {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa < 1)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) :
    0 < (lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3 := by
  let f := lpaaStep b μl μp μa c₁ c₂
  have hex : ∃ i : Fin 4, 0 < x₀ i := by
    by_contra! hall
    apply hne
    ext i
    exact le_antisymm (hall i) (hx₀ i)
  have hnn : ∀ n i, 0 ≤ f^[n] x₀ i :=
    iterate_lpaaStep_nonneg hb hμl.le hμp.le hμa.le hx₀
  obtain ⟨i, hi⟩ := hex
  fin_cases i
  · simp only [Fin.zero_eta] at hi
    have h1 : 0 < (f x₀) 1 := by
      dsimp only [f]
      rw [lpaaStep_one]
      exact mul_pos (sub_pos.mpr hμl) hi
    have h2 : 0 < (f^[2] x₀) 2 := by
      rw [Function.iterate_succ_apply' f 1, Function.iterate_one]
      dsimp only [f]
      rw [lpaaStep_two]
      exact mul_pos (sub_pos.mpr hμp) h1
    rw [Function.iterate_succ_apply' (lpaaStep b μl μp μa c₁ c₂) 2]
    exact lpaaStep_three_pos_of_two_pos hμa.le h2 (hnn 2 3)
  · simp only [Fin.mk_one] at hi
    have h1 : 0 < (f x₀) 2 := by
      dsimp only [f]
      rw [lpaaStep_two]
      exact mul_pos (sub_pos.mpr hμp) hi
    have h2 : 0 < (f^[2] x₀) 3 := by
      rw [Function.iterate_succ_apply' f 1, Function.iterate_one]
      exact lpaaStep_three_pos_of_two_pos hμa.le h1 (hnn 1 3)
    rw [Function.iterate_succ_apply' (lpaaStep b μl μp μa c₁ c₂) 2]
    exact lpaaStep_three_pos_of_three_pos hμa (hnn 2 2) h2
  · simp only [Fin.reduceFinMk] at hi
    have h1 : 0 < (f x₀) 3 := lpaaStep_three_pos_of_two_pos hμa.le hi (hx₀ 3)
    have h2 := iterate_lpaaStep_three_pos_of_pos (c₁ := c₁) (c₂ := c₂)
      hb hμl.le hμp.le hμa (hnn 1) h1 2
    rwa [← Function.iterate_add_apply] at h2
  · simp only [Fin.reduceFinMk] at hi
    exact iterate_lpaaStep_three_pos_of_pos hb hμl.le hμp.le hμa hx₀ hi 3

/-- For every nonzero nonnegative initial state `x₀`, the mature-adult coordinate is strictly
positive for all `t ≥ 3` whenever `0 ≤ b`, `μl < 1`, `μp < 1`, and `μa < 1`. -/
theorem iterate_lpaaStep_three_pos {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa < 1)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) {t : ℕ} (ht : 3 ≤ t) :
    0 < (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm 3 k, Function.iterate_add_apply]
  exact iterate_lpaaStep_three_pos_of_pos hb hμl.le hμp.le hμa
    (iterate_lpaaStep_nonneg hb hμl.le hμp.le hμa.le hx₀ 3)
    (iterate_three_lpaaStep_three_pos hb hμl hμp hμa hx₀ hne) k

/-- Full finite-time strict positivity across all four stage compartments: for every nonzero
nonnegative initial state `x₀` and all `t ≥ 6`, every coordinate
`(lpaaStep b μl μp μa c₁ c₂)^[t] x₀ i` is strictly positive whenever `0 < b`, `μl < 1`, `μp < 1`,
and `μa < 1`. -/
theorem iterate_lpaaStep_pos {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : μa < 1)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) {t : ℕ} (ht : 6 ≤ t) (i : Fin 4) :
    0 < (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ i := by
  let f := lpaaStep b μl μp μa c₁ c₂
  have h0_pos : ∀ s ≥ 4, 0 < f^[s] x₀ 0 := by
    intro s hs
    have h3 : 0 < f^[s - 1] x₀ 3 :=
      iterate_lpaaStep_three_pos hb.le hμl hμp hμa hx₀ hne (by omega)
    rw [show s = (s - 1) + 1 by omega, Function.iterate_succ_apply']
    dsimp only [f]
    rw [lpaaStep_zero]
    exact mul_pos (mul_pos hb h3) (Real.exp_pos _)
  have h1_pos : ∀ s ≥ 5, 0 < f^[s] x₀ 1 := by
    intro s hs
    rw [show s = (s - 1) + 1 by omega, Function.iterate_succ_apply']
    dsimp only [f]
    rw [lpaaStep_one]
    exact mul_pos (sub_pos.mpr hμl) (h0_pos (s - 1) (by omega))
  fin_cases i
  · exact h0_pos t (by omega)
  · exact h1_pos t (by omega)
  · simp only [Fin.reduceFinMk]
    rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply', lpaaStep_two]
    exact mul_pos (sub_pos.mpr hμp) (h1_pos (t - 1) (by omega))
  · exact iterate_lpaaStep_three_pos hb.le hμl hμp hμa hx₀ hne (by omega)

end StrictPositivity

/-! ### 2. Scalar 3-Delay Operator, History Formulas, and Diagonal Negative Feedback -/

section DelayReduction

/-- Scalar fourth-order (3-delay) step operator
$F(u_0, u_1, u_2, u_3) = (1 - \mu_a) u_3 + b (1 - \mu_l) (1 - \mu_p) u_0 \exp(-c_1 u_0 - c_2 u_3)$
governing the mature-adult scalar recurrence $A_2(t + 4) = F(A_2(t), A_2(t+1), A_2(t+2), A_2(t+3))$
of the 4-stage LPAA model. -/
noncomputable def lpaaDelayStep (b μl μp μa c₁ c₂ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (1 - μa) * u 3 + b * (1 - μl) * (1 - μp) * u 0 * Real.exp (-c₁ * u 0 - c₂ * u 3)

/-- Operator-level definitional unfolding of `Papers.arxiv_2411_14603.lpaaDelayStep`. -/
theorem lpaaDelayStep_def (b μl μp μa c₁ c₂ : ℝ) :
    lpaaDelayStep b μl μp μa c₁ c₂ = fun u ↦
      (1 - μa) * u 3 + b * (1 - μl) * (1 - μp) * u 0 * Real.exp (-c₁ * u 0 - c₂ * u 3) :=
  rfl

@[simp, grind =]
theorem lpaaDelayStep_apply (b μl μp μa c₁ c₂ : ℝ) (u : Fin 4 → ℝ) :
    lpaaDelayStep b μl μp μa c₁ c₂ u =
      (1 - μa) * u 3 + b * (1 - μl) * (1 - μp) * u 0 * Real.exp (-c₁ * u 0 - c₂ * u 3) :=
  rfl

/-- The scalar 3-delay operator `lpaaDelayStep` is continuous on `Fin 4 → ℝ` for all real
parameters. -/
theorem continuous_lpaaDelayStep (b μl μp μa c₁ c₂ : ℝ) :
    Continuous (lpaaDelayStep b μl μp μa c₁ c₂) := by
  rw [lpaaDelayStep_def]
  fun_prop

/-- For every initial state `x₀ : Fin 4 → ℝ`, the mature-adult scalar trajectory
`t ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3` satisfies the fourth-order delay equation defined by
`lpaaDelayStep b μl μp μa c₁ c₂`. -/
theorem isDelaySolution_lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    IsDelaySolution (lpaaDelayStep b μl μp μa c₁ c₂)
      (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) := by
  rw [isDelaySolution_iff]
  intro t
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simpa only [lpaaDelayStep_apply, Fin.val_zero, Nat.add_zero, h3] using
    iterate_add_four_lpaaStep_three b μl μp μa c₁ c₂ x₀ t

/-- Every mature-adult trajectory `t ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3` coincides with the
canonical `delayOrbit` of `lpaaDelayStep` generated from its initial four steps `t = 0, 1, 2, 3`. -/
theorem iterate_lpaaStep_three_eq_delayOrbit (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) =
      delayOrbit (lpaaDelayStep b μl μp μa c₁ c₂)
        (fun i : Fin 4 ↦ (lpaaStep b μl μp μa c₁ c₂)^[i] x₀ 3) :=
  eq_delayOrbit_of_isDelaySolution (isDelaySolution_lpaaStep_three b μl μp μa c₁ c₂ x₀)

/-- Initial-history formula at `t = 0`: `A₂(0) = x₀ 3`. -/
theorem iterate_zero_lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    (lpaaStep b μl μp μa c₁ c₂)^[0] x₀ 3 = x₀ 3 :=
  rfl

/-- Initial-history formula at `t = 1`:
`A₂(1) = A₁(0) exp(-c₂ A₂(0)) + (1 - μa) A₂(0)`. -/
theorem iterate_one_lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    (lpaaStep b μl μp μa c₁ c₂)^[1] x₀ 3 =
      x₀ 2 * Real.exp (-c₂ * x₀ 3) + (1 - μa) * x₀ 3 :=
  rfl

/-- Initial-history formula at `t = 2`:
`A₂(2) = (1 - μp) P(0) exp(-c₂ A₂(1)) + (1 - μa) A₂(1)`. -/
theorem iterate_two_lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    (lpaaStep b μl μp μa c₁ c₂)^[2] x₀ 3 =
      (1 - μp) * x₀ 1 * Real.exp (-c₂ * (lpaaStep b μl μp μa c₁ c₂)^[1] x₀ 3) +
        (1 - μa) * (lpaaStep b μl μp μa c₁ c₂)^[1] x₀ 3 := by
  rw [Function.iterate_succ_apply' (lpaaStep b μl μp μa c₁ c₂) 1, lpaaStep_three,
    Function.iterate_one, lpaaStep_two]

/-- Initial-history formula at `t = 3`:
`A₂(3) = (1 - μp) (1 - μl) L(0) exp(-c₂ A₂(2)) + (1 - μa) A₂(2)`. -/
theorem iterate_three_lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    (lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3 =
      (1 - μp) * (1 - μl) * x₀ 0 * Real.exp (-c₂ * (lpaaStep b μl μp μa c₁ c₂)^[2] x₀ 3) +
        (1 - μa) * (lpaaStep b μl μp μa c₁ c₂)^[2] x₀ 3 := by
  rw [Function.iterate_succ_apply' (lpaaStep b μl μp μa c₁ c₂) 2, lpaaStep_three]
  have h2 : (lpaaStep b μl μp μa c₁ c₂)^[2] x₀ 2 = (1 - μp) * (1 - μl) * x₀ 0 := by
    rw [Function.iterate_succ_apply' (lpaaStep b μl μp μa c₁ c₂) 1, lpaaStep_two,
      Function.iterate_one, lpaaStep_one, mul_assoc]
  rw [h2]

/-- Evaluation of `lpaaDelayStep` along the constant history `fun _ ↦ u`. -/
theorem lpaaDelayStep_const (b μl μp μa c₁ c₂ u : ℝ) :
    lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ u) =
      (1 - μa) * u + b * (1 - μl) * (1 - μp) * u * Real.exp (-(c₁ + c₂) * u) := by
  rw [lpaaDelayStep_apply]
  congr 2
  ring_nf

/-- The extinction value `0` is a diagonal fixed point of `lpaaDelayStep` for all parameter
values. -/
theorem lpaaDelayStep_const_zero (b μl μp μa c₁ c₂ : ℝ) :
    lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ 0) = 0 := by
  simp

private lemma mul_exp_neg_add_mul_lpaaPositiveMature {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    b * (1 - μl) * (1 - μp) *
        Real.exp (-(c₁ + c₂) * lpaaPositiveMature b μl μp μa c₁ c₂) = μa := by
  rw [exp_neg_add_mul_lpaaPositiveMature hb hμl hμp hμa hc, lpaaReproductionNumber_def, inv_div]
  have hbne : b ≠ 0 := hb.ne'
  have hμlne : 1 - μl ≠ 0 := (sub_pos.mpr hμl).ne'
  have hμpne : 1 - μp ≠ 0 := (sub_pos.mpr hμp).ne'
  field_simp

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `c₁ + c₂ ≠ 0`, the interior mature-adult
equilibrium value `lpaaPositiveMature b μl μp μa c₁ c₂` is a diagonal fixed point of
`lpaaDelayStep`. -/
theorem lpaaDelayStep_const_lpaaPositiveMature {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ lpaaPositiveMature b μl μp μa c₁ c₂) =
      lpaaPositiveMature b μl μp μa c₁ c₂ := by
  let a₂ := lpaaPositiveMature b μl μp μa c₁ c₂
  have hbal := mul_exp_neg_add_mul_lpaaPositiveMature hb hμl hμp hμa hc
  calc
    lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ a₂) =
        (1 - μa) * a₂ +
          (b * (1 - μl) * (1 - μp) * Real.exp (-(c₁ + c₂) * a₂)) * a₂ := by
      rw [lpaaDelayStep_const]
      ring
    _ = (1 - μa) * a₂ + μa * a₂ := by rw [hbal]
    _ = a₂ := by ring

/-- Full classification of diagonal fixed points of `lpaaDelayStep`: whenever `0 < b`, `μl < 1`,
`μp < 1`, `0 < μa`, and `c₁ + c₂ ≠ 0`, a real number `u` satisfies
`lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ u) = u` if and only if `u = 0` or
`u = lpaaPositiveMature b μl μp μa c₁ c₂`. -/
theorem lpaaDelayStep_const_eq_iff {b μl μp μa c₁ c₂ u : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ u) = u ↔
      u = 0 ∨ u = lpaaPositiveMature b μl μp μa c₁ c₂ := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ ?_⟩
  · by_cases hu : u = 0
    · exact Or.inl hu
    · right
      rw [lpaaDelayStep_const] at hfix
      have hprod_pos : 0 < b * (1 - μl) * (1 - μp) :=
        mul_pos (mul_pos hb (sub_pos.mpr hμl)) (sub_pos.mpr hμp)
      have hcancel : b * (1 - μl) * (1 - μp) * Real.exp (-(c₁ + c₂) * u) = μa :=
        mul_right_cancel₀ hu (by linarith)
      have hexp_eq : Real.exp (-(c₁ + c₂) * u) = (lpaaReproductionNumber b μl μp μa)⁻¹ := by
        rw [lpaaReproductionNumber_def, inv_div]
        exact eq_div_of_mul_eq hprod_pos.ne' (by linarith)
      have hlog : -(c₁ + c₂) * u = -Real.log (lpaaReproductionNumber b μl μp μa) := by
        have hcongr := congr_arg Real.log hexp_eq
        simpa only [Real.log_exp, Real.log_inv] using hcongr
      rw [lpaaPositiveMature_def]
      exact eq_div_of_mul_eq hc (by linarith)
  · rcases h with rfl | rfl
    · exact lpaaDelayStep_const_zero b μl μp μa c₁ c₂
    · exact lpaaDelayStep_const_lpaaPositiveMature hb hμl hμp hμa hc

/-- Strict diagonal negative feedback of `lpaaDelayStep` on `(0, ∞)`: whenever `0 < b`, `μl < 1`,
`μp < 1`, `0 < μa`, and `0 < c₁ + c₂`, every `u > 0` with `u ≠ lpaaPositiveMature b μl μp μa c₁ c₂`
satisfies `(u - A₂*) * (F(u, u, u, u) - u) < 0`. -/
theorem mul_lpaaDelayStep_const_sub_lt_zero {b μl μp μa c₁ c₂ u : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hu : 0 < u) (hne : u ≠ lpaaPositiveMature b μl μp μa c₁ c₂) :
    (u - lpaaPositiveMature b μl μp μa c₁ c₂) *
      (lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ u) - u) < 0 := by
  let a₂ := lpaaPositiveMature b μl μp μa c₁ c₂
  let β := b * (1 - μl) * (1 - μp)
  have hβ : 0 < β := mul_pos (mul_pos hb (sub_pos.mpr hμl)) (sub_pos.mpr hμp)
  have hbal : β * Real.exp (-(c₁ + c₂) * a₂) = μa :=
    mul_exp_neg_add_mul_lpaaPositiveMature hb hμl hμp hμa hc.ne'
  have hdiff : lpaaDelayStep b μl μp μa c₁ c₂ (fun _ ↦ u) - u =
      β * u * (Real.exp (-(c₁ + c₂) * u) - Real.exp (-(c₁ + c₂) * a₂)) := by
    rw [lpaaDelayStep_const]
    dsimp only [β] at hbal ⊢
    calc
      (1 - μa) * u + b * (1 - μl) * (1 - μp) * u * Real.exp (-(c₁ + c₂) * u) - u =
          b * (1 - μl) * (1 - μp) * u * Real.exp (-(c₁ + c₂) * u) - μa * u := by ring
      _ = b * (1 - μl) * (1 - μp) * u * Real.exp (-(c₁ + c₂) * u) -
            (b * (1 - μl) * (1 - μp) * Real.exp (-(c₁ + c₂) * a₂)) * u := by rw [hbal]
      _ = b * (1 - μl) * (1 - μp) * u *
            (Real.exp (-(c₁ + c₂) * u) - Real.exp (-(c₁ + c₂) * a₂)) := by ring
  rw [hdiff]
  have hβu : 0 < β * u := mul_pos hβ hu
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hexp_gt : Real.exp (-(c₁ + c₂) * a₂) < Real.exp (-(c₁ + c₂) * u) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (mul_pos hβu (sub_pos.mpr hexp_gt))
  · have hexp_lt : Real.exp (-(c₁ + c₂) * u) < Real.exp (-(c₁ + c₂) * a₂) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) (mul_neg_of_pos_of_neg hβu (sub_neg.mpr hexp_lt))

end DelayReduction

/-! ### 3. Dissipative Step Bound, Finite-Step Geometric Bound, and Guarded `limsup` Ceiling -/

section DissipativeBounds

/-- One-step affine dissipative upper bound on mature adults after three steps: whenever `0 ≤ b`,
`μl ≤ 1`, `μp ≤ 1`, `μa ≤ 1`, `0 < c₁`, `0 ≤ c₂`, and `x₀` is componentwise nonnegative, every
`t ≥ 3` satisfies
`A₂(t + 1) ≤ (1 - μa) A₂(t) + b (1 - μl) (1 - μp) / (e c₁)`. -/
theorem iterate_succ_lpaaStep_three_le {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) {t : ℕ} (ht : 3 ≤ t) :
    (lpaaStep b μl μp μa c₁ c₂)^[t + 1] x₀ 3 ≤
      (1 - μa) * (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3 +
        b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁) := by
  let f := lpaaStep b μl μp μa c₁ c₂
  have hnn : ∀ i : Fin 4, 0 ≤ f^[t] x₀ i :=
    iterate_lpaaStep_nonneg (c₁ := c₁) (c₂ := c₂) hb hμl hμp hμa₁ hx₀ t
  have hexp : Real.exp (-c₂ * f^[t] x₀ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have h3 := hnn 3; nlinarith)
  have hcallow : f^[t] x₀ 2 * Real.exp (-c₂ * f^[t] x₀ 3) ≤
      b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁) := by
    rw [← lpaaMaxCallow_eq]
    exact (mul_le_of_le_one_right (hnn 2) hexp).trans
      (iterate_lpaaStep_two_le_maxCallow μa c₂ x₀ hb hμl hμp hc₁ ht)
  rw [Function.iterate_succ_apply', lpaaStep_three]
  linarith

private lemma forcing_div_eq_reproductionNumber_div (b μl μp μa c₁ : ℝ) :
    (b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁)) / (1 - (1 - μa)) =
      lpaaReproductionNumber b μl μp μa / (Real.exp 1 * c₁) := by
  rw [show 1 - (1 - μa) = μa by ring, lpaaReproductionNumber_def, div_div, div_div,
    mul_comm (Real.exp 1 * c₁)]

/-- Exact finite-step geometric upper comparison for mature adults starting from step `3`:
whenever `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, `0 < μa`, `μa ≤ 1`, `0 < c₁`, `0 ≤ c₂`, and `x₀` is
componentwise nonnegative, every `k : ℕ` satisfies
`A₂(3 + k) ≤ (1 - μa)^k A₂(3) + (R₀ / (e c₁)) (1 - (1 - μa)^k)`. -/
theorem iterate_add_three_lpaaStep_three_le_geom {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) (k : ℕ) :
    (lpaaStep b μl μp μa c₁ c₂)^[3 + k] x₀ 3 ≤
      (1 - μa) ^ k * (lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3 +
        (lpaaReproductionNumber b μl μp μa / (Real.exp 1 * c₁)) * (1 - (1 - μa) ^ k) := by
  have hgeom := le_geom_of_affine_rec
    (y := fun n : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[n] x₀ 3)
    (α := 1 - μa) (K := b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁)) (N₀ := 3)
    (sub_nonneg.mpr hμa₁) (by linarith)
    (fun n hn ↦ iterate_succ_lpaaStep_three_le hb hμl hμp hμa₁ hc₁ hc₂ hx₀ hn) k
  rw [forcing_div_eq_reproductionNumber_div] at hgeom
  linarith

/-- Guarded asymptotic upper bound (`IsBoundedUnder`, `IsCoboundedUnder`, and `limsup` ceiling) for
the mature-adult coordinate of any nonnegative LPAA trajectory: whenever `0 ≤ b`, `μl ≤ 1`,
`μp ≤ 1`, `0 < μa`, `μa ≤ 1`, `0 < c₁`, and `0 ≤ c₂`, the sequence `t ↦ A₂(t)` is bounded above and
cobounded along `Filter.atTop`, with $\limsup_{t \to \infty} A_2(t) \le R_0 / (e c_1)$. -/
theorem isBoundedUnder_and_limsup_iterate_lpaaStep_three_le
    {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) ∧
      Filter.limsup (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) Filter.atTop ≤
        lpaaReproductionNumber b μl μp μa / (Real.exp 1 * c₁) := by
  have h := isBoundedUnder_and_limsup_le_of_nonneg_affine_rec
    (y := fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3)
    (α := 1 - μa) (K := b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁)) (N₀ := 3)
    (sub_nonneg.mpr hμa₁) (by linarith)
    (fun n _ ↦ iterate_lpaaStep_nonneg hb hμl hμp hμa₁ hx₀ n 3)
    (fun n hn ↦ iterate_succ_lpaaStep_three_le hb hμl hμp hμa₁ hc₁ hc₂ hx₀ hn)
  rwa [forcing_div_eq_reproductionNumber_div] at h

/-- Asymptotic superior-limit bound $\limsup_{t \to \infty} A_2(t) \le R_0 / (e c_1)$ for any
nonnegative initial state `x₀`. -/
theorem limsup_iterate_lpaaStep_three_le_reproductionNumber_div
    {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Filter.limsup (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) Filter.atTop ≤
      lpaaReproductionNumber b μl μp μa / (Real.exp 1 * c₁) :=
  (isBoundedUnder_and_limsup_iterate_lpaaStep_three_le hb hμl hμp hμa₀ hμa₁ hc₁ hc₂ hx₀).2.2

/-- Explicit-parameter form $\limsup_{t \to \infty} A_2(t) \le b (1 - \mu_l)(1 - \mu_p) /
(e c_1 \mu_a)$ of the asymptotic mature-adult ceiling for any nonnegative initial state `x₀`. -/
theorem limsup_iterate_lpaaStep_three_le
    {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Filter.limsup (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) Filter.atTop ≤
      b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁ * μa) := by
  have h := limsup_iterate_lpaaStep_three_le_reproductionNumber_div hb hμl hμp hμa₀ hμa₁ hc₁ hc₂ hx₀
  rwa [lpaaReproductionNumber_def, div_div, mul_comm μa] at h

/-- Eventual strict entry of mature adults below the Ricker turning point `1 / c₁`: whenever
`0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, `0 < μa`, `μa ≤ 1`, `0 < c₁`, `0 ≤ c₂`, `x₀` is nonnegative, and
`lpaaReproductionNumber b μl μp μa < Real.exp 1`, eventually `A₂(t) < 1 / c₁`. -/
theorem eventually_iterate_lpaaStep_three_lt_one_div
    {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hR₀ : lpaaReproductionNumber b μl μp μa < Real.exp 1) :
    ∀ᶠ t in Filter.atTop, (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3 < 1 / c₁ := by
  refine eventually_lt_of_affine_rec
    (y := fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3)
    (α := 1 - μa) (K := b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁)) (N₀ := 3)
    (sub_nonneg.mpr hμa₁) (by linarith)
    (fun n hn ↦ iterate_succ_lpaaStep_three_le hb hμl hμp hμa₁ hc₁ hc₂ hx₀ hn) ?_
  rw [forcing_div_eq_reproductionNumber_div]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hdiv : lpaaReproductionNumber b μl μp μa / (Real.exp 1 * c₁) <
      Real.exp 1 / (Real.exp 1 * c₁) :=
    div_lt_div_of_pos_right hR₀ (mul_pos hexp_pos hc₁)
  have hcancel : Real.exp 1 / (Real.exp 1 * c₁) = 1 / c₁ := by
    have hexp_ne : Real.exp 1 ≠ 0 := hexp_pos.ne'
    have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
    field_simp
  rwa [hcancel] at hdiv

end DissipativeBounds

/-! ### 4. Monotonicity of `lpaaDelayStep`, Global Convergence, and Local Threshold Comparison -/

section GlobalConvergence

/-- Upper net-reproductive threshold
$\min\{e,\; e c_1 (1 - \mu_a) / (c_2 \mu_a)\}$ governing sufficient global asymptotic stability of
the interior LPAA equilibrium when $c_2 > 0$. -/
noncomputable def lpaaGlobalStabilityBound (μa c₁ c₂ : ℝ) : ℝ :=
  min (Real.exp 1) (Real.exp 1 * c₁ * (1 - μa) / (c₂ * μa))

theorem lpaaGlobalStabilityBound_def (μa c₁ c₂ : ℝ) :
    lpaaGlobalStabilityBound μa c₁ c₂ =
      min (Real.exp 1) (Real.exp 1 * c₁ * (1 - μa) / (c₂ * μa)) :=
  rfl

/-- If `0 < μa`, `μa < 1`, `0 < c₂`, and `1 < lpaaGlobalStabilityBound μa c₁ c₂`, then the egg
cannibalism coefficient `c₁` is necessarily strictly positive (`0 < c₁`). -/
theorem pos_c₁_of_one_lt_lpaaGlobalStabilityBound {μa c₁ c₂ : ℝ}
    (hμa₀ : 0 < μa) (hμa₁ : μa < 1) (hc₂ : 0 < c₂)
    (hbound : 1 < lpaaGlobalStabilityBound μa c₁ c₂) :
    0 < c₁ := by
  rw [lpaaGlobalStabilityBound_def, lt_min_iff] at hbound
  have hden : 0 < c₂ * μa := mul_pos hc₂ hμa₀
  have hlt_num : 1 * (c₂ * μa) < Real.exp 1 * c₁ * (1 - μa) :=
    (lt_div_iff₀ hden).mp hbound.2
  have hfac : 0 < Real.exp 1 * (1 - μa) := mul_pos (Real.exp_pos 1) (sub_pos.mpr hμa₁)
  have hprod : 0 < c₁ * (Real.exp 1 * (1 - μa)) := by linarith
  exact pos_of_mul_pos_left hprod hfac.le

/-- Unpacking `lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂` (when
`0 < μa` and `0 < c₂`) yields both `R₀ < e` and the monotonicity condition
`b (1 - μl)(1 - μp) c₂ ≤ e c₁ (1 - μa)`. -/
theorem lt_exp_and_mul_le_of_lt_lpaaGlobalStabilityBound {b μl μp μa c₁ c₂ : ℝ}
    (hμa₀ : 0 < μa) (hc₂ : 0 < c₂)
    (hR₀ : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂) :
    lpaaReproductionNumber b μl μp μa < Real.exp 1 ∧
      b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa) := by
  rw [lpaaGlobalStabilityBound_def, lt_min_iff] at hR₀
  refine ⟨hR₀.1, ?_⟩
  have h2 := hR₀.2
  rw [lpaaReproductionNumber_def, div_lt_div_iff₀ hμa₀ (mul_pos hc₂ hμa₀)] at h2
  have hmul : (b * (1 - μl) * (1 - μp) * c₂) * μa < (Real.exp 1 * c₁ * (1 - μa)) * μa := by
    linarith
  exact (lt_of_mul_lt_mul_right hmul hμa₀.le).le

private lemma ricker_mono_on_Icc {c₁ u₀ v₀ : ℝ}
    (hc₁ : 0 < c₁) (hu₀ : 0 ≤ u₀) (huv : u₀ ≤ v₀) (hv₀ : v₀ ≤ 1 / c₁) :
    u₀ * Real.exp (-c₁ * u₀) ≤ v₀ * Real.exp (-c₁ * v₀) := by
  have hv₀_nn : 0 ≤ v₀ := hu₀.trans huv
  have hcv : c₁ * v₀ ≤ 1 := (le_div_iff₀' hc₁).mp hv₀
  have hlin : u₀ ≤ v₀ * (1 - c₁ * (v₀ - u₀)) := by
    have hdiff_nn : 0 ≤ (v₀ - u₀) * (1 - c₁ * v₀) :=
      mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hcv)
    nlinarith
  have hexp_bound : 1 - c₁ * (v₀ - u₀) ≤ Real.exp (-c₁ * (v₀ - u₀)) := by
    linarith [Real.add_one_le_exp (-c₁ * (v₀ - u₀))]
  have hv_exp : u₀ ≤ v₀ * Real.exp (-c₁ * (v₀ - u₀)) :=
    hlin.trans (mul_le_mul_of_nonneg_left hexp_bound hv₀_nn)
  calc
    u₀ * Real.exp (-c₁ * u₀) ≤
        v₀ * Real.exp (-c₁ * (v₀ - u₀)) * Real.exp (-c₁ * u₀) :=
      mul_le_mul_of_nonneg_right hv_exp (Real.exp_pos _).le
    _ = v₀ * Real.exp (-c₁ * v₀) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

private lemma exp_neg_mul_sub_le {c₂ u₃ v₃ : ℝ}
    (hc₂ : 0 ≤ c₂) (hu₃ : 0 ≤ u₃) (huv : u₃ ≤ v₃) :
    0 ≤ Real.exp (-c₂ * u₃) - Real.exp (-c₂ * v₃) ∧
      Real.exp (-c₂ * u₃) - Real.exp (-c₂ * v₃) ≤ c₂ * (v₃ - u₃) := by
  have hexp_le : Real.exp (-c₂ * v₃) ≤ Real.exp (-c₂ * u₃) :=
    Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨sub_nonneg.mpr hexp_le, ?_⟩
  have hfac : Real.exp (-c₂ * u₃) - Real.exp (-c₂ * v₃) =
      Real.exp (-c₂ * u₃) * (1 - Real.exp (-c₂ * (v₃ - u₃))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  have h1_nn : 0 ≤ 1 - Real.exp (-c₂ * (v₃ - u₃)) := by
    have hexp1 : Real.exp (-c₂ * (v₃ - u₃)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have h1_le : 1 - Real.exp (-c₂ * (v₃ - u₃)) ≤ c₂ * (v₃ - u₃) := by
    linarith [Real.add_one_le_exp (-c₂ * (v₃ - u₃))]
  have hexp_u₃ : Real.exp (-c₂ * u₃) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [hfac]
  exact (mul_le_of_le_one_left h1_nn hexp_u₃).trans h1_le

/-- Monotonicity of `lpaaDelayStep` on the closed product cube `[0, 1 / c₁]^4`: whenever `0 ≤ b`,
`μl ≤ 1`, `μp ≤ 1`, `0 < c₁`, `0 ≤ c₂`, and
`b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa)`, the delay operator `lpaaDelayStep` is
monotone nondecreasing on `[0, 1 / c₁]^4`. -/
theorem monotoneOn_lpaaDelayStep_Icc {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hbound : b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa)) :
    MonotoneOn (lpaaDelayStep b μl μp μa c₁ c₂)
      (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) (1 / c₁)) := by
  intro u hu v hv huv
  rw [lpaaDelayStep_apply, lpaaDelayStep_apply]
  let β := b * (1 - μl) * (1 - μp)
  have hβ : 0 ≤ β := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hμl)) (sub_nonneg.mpr hμp)
  have hu0 : u 0 ∈ Set.Icc (0 : ℝ) (1 / c₁) := hu 0 trivial
  have hv0 : v 0 ∈ Set.Icc (0 : ℝ) (1 / c₁) := hv 0 trivial
  have hu3 : u 3 ∈ Set.Icc (0 : ℝ) (1 / c₁) := hu 3 trivial
  have hstep1 : β * u 0 * Real.exp (-c₁ * u 0 - c₂ * u 3) ≤
      β * v 0 * Real.exp (-c₁ * v 0 - c₂ * u 3) := by
    have hricker := ricker_mono_on_Icc hc₁ hu0.1 (huv 0) hv0.2
    have hsplit : ∀ w : ℝ,
        Real.exp (-c₁ * w - c₂ * u 3) = Real.exp (-c₁ * w) * Real.exp (-c₂ * u 3) := fun w ↦ by
      rw [sub_eq_add_neg, Real.exp_add]
      ring_nf
    rw [hsplit (u 0), hsplit (v 0)]
    calc
      β * u 0 * (Real.exp (-c₁ * u 0) * Real.exp (-c₂ * u 3)) =
          (β * Real.exp (-c₂ * u 3)) * (u 0 * Real.exp (-c₁ * u 0)) := by ring
      _ ≤ (β * Real.exp (-c₂ * u 3)) * (v 0 * Real.exp (-c₁ * v 0)) :=
        mul_le_mul_of_nonneg_left hricker (mul_nonneg hβ (Real.exp_pos _).le)
      _ = β * v 0 * (Real.exp (-c₁ * v 0) * Real.exp (-c₂ * u 3)) := by ring
  have hstep2 : β * v 0 * Real.exp (-c₁ * v 0 - c₂ * u 3) -
      β * v 0 * Real.exp (-c₁ * v 0 - c₂ * v 3) ≤ (1 - μa) * (v 3 - u 3) := by
    have hdiff_id : β * v 0 * Real.exp (-c₁ * v 0 - c₂ * u 3) -
        β * v 0 * Real.exp (-c₁ * v 0 - c₂ * v 3) =
        β * (v 0 * Real.exp (-c₁ * v 0)) *
          (Real.exp (-c₂ * u 3) - Real.exp (-c₂ * v 3)) := by
      rw [sub_eq_add_neg (-c₁ * v 0), sub_eq_add_neg (-c₁ * v 0), Real.exp_add, Real.exp_add]
      ring_nf
    obtain ⟨hexp_nn, hexp_le⟩ := exp_neg_mul_sub_le hc₂ hu3.1 (huv 3)
    have hv_ricker_nn : 0 ≤ v 0 * Real.exp (-c₁ * v 0) :=
      mul_nonneg hv0.1 (Real.exp_pos _).le
    have hv_ricker_le : v 0 * Real.exp (-c₁ * v 0) ≤ 1 / (Real.exp 1 * c₁) :=
      mul_exp_neg_mul_le hc₁ (v 0)
    have hec_pos : 0 < Real.exp 1 * c₁ := mul_pos (Real.exp_pos 1) hc₁
    have hcoeff : β * (1 / (Real.exp 1 * c₁)) * c₂ ≤ 1 - μa := by
      have hdiv : β * c₂ / (Real.exp 1 * c₁) ≤ 1 - μa := (div_le_iff₀' hec_pos).mpr hbound
      linarith [show β * (1 / (Real.exp 1 * c₁)) * c₂ = β * c₂ / (Real.exp 1 * c₁) by ring]
    rw [hdiff_id]
    calc
      β * (v 0 * Real.exp (-c₁ * v 0)) * (Real.exp (-c₂ * u 3) - Real.exp (-c₂ * v 3)) ≤
          β * (1 / (Real.exp 1 * c₁)) * (c₂ * (v 3 - u 3)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hv_ricker_le hβ) hexp_le hexp_nn
          (mul_nonneg hβ (by positivity))
      _ = (β * (1 / (Real.exp 1 * c₁)) * c₂) * (v 3 - u 3) := by ring
      _ ≤ (1 - μa) * (v 3 - u 3) :=
        mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr (huv 3))
  dsimp only [β] at hstep1 hstep2
  linarith

/-- Monotonicity of `lpaaDelayStep` on `(0, 1 / c₁]^4`: whenever `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`,
`0 < c₁`, `0 ≤ c₂`, and `b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa)`, the delay
operator `lpaaDelayStep` is monotone nondecreasing on `(0, 1 / c₁]^4`. -/
theorem monotoneOn_lpaaDelayStep {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hbound : b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa)) :
    MonotoneOn (lpaaDelayStep b μl μp μa c₁ c₂)
      (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Ioc (0 : ℝ) (1 / c₁)) :=
  (monotoneOn_lpaaDelayStep_Icc hb hμl hμp hc₁ hc₂ hbound).mono
    (fun _ hx i _ ↦ Set.Ioc_subset_Icc_self (hx i trivial))

/-- Monotonicity of `lpaaDelayStep` on the open box `(0, 1 / c₁)^4`. -/
theorem monotoneOn_lpaaDelayStep_Ioo {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hbound : b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa)) :
    MonotoneOn (lpaaDelayStep b μl μp μa c₁ c₂)
      (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) (1 / c₁)) :=
  (monotoneOn_lpaaDelayStep hb hμl hμp hc₁ hc₂ hbound).mono
    (fun _ hx i _ ↦ Set.Ioo_subset_Ioc_self (hx i trivial))

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 ≤ c₂`, and
`lpaaReproductionNumber b μl μp μa < Real.exp 1`, the interior mature-adult equilibrium value
`lpaaPositiveMature` lies strictly below `1 / c₁`. -/
theorem lpaaPositiveMature_lt_one_div {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hR₀ : lpaaReproductionNumber b μl μp μa < Real.exp 1) :
    lpaaPositiveMature b μl μp μa c₁ c₂ < 1 / c₁ := by
  have hR_pos := lpaaReproductionNumber_pos hb hμl hμp hμa
  have hlog_lt_one : Real.log (lpaaReproductionNumber b μl μp μa) < 1 := by
    have hlt := Real.log_lt_log hR_pos hR₀
    rwa [Real.log_exp] at hlt
  have hc_pos : 0 < c₁ + c₂ := by linarith
  rw [lpaaPositiveMature_def, div_lt_div_iff₀ hc_pos hc₁]
  nlinarith

/-- Equivalence between full 4-compartment convergence `(lpaaStep b μl μp μa c₁ c₂)^[t] x₀ → E*`
and scalar convergence of the mature-adult coordinate `A₂(t) → A₂*`, valid for all real parameters
and every initial vector `x₀ : Fin 4 → ℝ`. -/
theorem tendsto_iterate_lpaaStep_lpaaPositiveState_iff
    (b μl μp μa c₁ c₂ : ℝ) (x₀ : Fin 4 → ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀) Filter.atTop
        (𝓝 (lpaaPositiveState b μl μp μa c₁ c₂)) ↔
      Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3) Filter.atTop
        (𝓝 (lpaaPositiveMature b μl μp μa c₁ c₂)) := by
  let f := lpaaStep b μl μp μa c₁ c₂
  let E := lpaaPositiveState b μl μp μa c₁ c₂
  refine ⟨fun h ↦ by simpa only [E, lpaaPositiveState_three] using (tendsto_pi_nhds.mp h) 3,
    fun ht3 ↦ ?_⟩
  have ht0 : Filter.Tendsto (fun t : ℕ ↦ f^[t] x₀ 0) Filter.atTop (𝓝 (E 0)) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have hcont0 : Continuous (fun u : ℝ ↦ b * u * Real.exp (-c₁ * u)) := by fun_prop
    have hcomp := (hcont0.tendsto (lpaaPositiveMature b μl μp μa c₁ c₂)).comp ht3
    refine hcomp.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply, f]
    rw [Function.iterate_succ_apply', lpaaStep_zero]
  have ht1 : Filter.Tendsto (fun t : ℕ ↦ f^[t] x₀ 1) Filter.atTop (𝓝 (E 1)) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have hcont1 : Continuous (fun u : ℝ ↦ (1 - μl) * u) := by fun_prop
    rw [show E 1 = (1 - μl) * E 0 from lpaaPositiveState_one_eq b μl μp μa c₁ c₂]
    exact ((hcont1.tendsto (E 0)).comp ht0).congr fun t ↦ by
      dsimp only [Function.comp_apply, f]
      rw [Function.iterate_succ_apply', lpaaStep_one]
  have ht2 : Filter.Tendsto (fun t : ℕ ↦ f^[t] x₀ 2) Filter.atTop (𝓝 (E 2)) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have hcont2 : Continuous (fun u : ℝ ↦ (1 - μp) * u) := by fun_prop
    rw [show E 2 = (1 - μp) * E 1 from lpaaPositiveState_two_eq b μl μp μa c₁ c₂]
    exact ((hcont2.tendsto (E 1)).comp ht1).congr fun t ↦ by
      dsimp only [Function.comp_apply, f]
      rw [Function.iterate_succ_apply', lpaaStep_two]
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  fin_cases i
  · exact ht0
  · exact ht1
  · exact ht2
  · simpa only [Fin.reduceFinMk, E, lpaaPositiveState_three] using ht3

/-- Unified global convergence engine covering both `c₂ > 0` and `c₂ = 0`: under `0 < b`, `μl < 1`,
`μp < 1`, `0 < μa`, `μa < 1`, `0 < c₁`, `0 ≤ c₂`, `1 < R₀`, `R₀ < e`, and
`b (1 - μl)(1 - μp) c₂ ≤ e c₁ (1 - μa)`, every nonzero nonnegative initial state `x₀` converges to
`lpaaPositiveState b μl μp μa c₁ c₂`. -/
theorem tendsto_iterate_lpaaStep_lpaaPositiveState_of_mul_le
    {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1)
    (hbound : b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa))
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) :
    Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀) Filter.atTop
      (𝓝 (lpaaPositiveState b μl μp μa c₁ c₂)) := by
  rw [tendsto_iterate_lpaaStep_lpaaPositiveState_iff]
  have hc : 0 < c₁ + c₂ := by linarith
  have hxstar_mem : lpaaPositiveMature b μl μp μa c₁ c₂ ∈ Set.Ioo (0 : ℝ) (1 / c₁) :=
    ⟨lpaaPositiveMature_pos hb hμl hμp hμa₀ hc hR₀_gt,
      lpaaPositiveMature_lt_one_div hb hμl hμp hμa₀ hc₁ hc₂ hR₀_lt⟩
  have hev_lt : ∀ᶠ t in Filter.atTop, (lpaaStep b μl μp μa c₁ c₂)^[t] x₀ 3 < 1 / c₁ :=
    eventually_iterate_lpaaStep_three_lt_one_div hb.le hμl.le hμp.le hμa₀ hμa₁.le hc₁ hc₂ hx₀ hR₀_lt
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hev_lt
  refine tendsto_of_isDelaySolution_monotone
    (by omega : 0 < 4) Set.ordConnected_Ioo hxstar_mem
    (continuous_lpaaDelayStep b μl μp μa c₁ c₂).continuousOn
    (monotoneOn_lpaaDelayStep_Ioo hb.le hμl.le hμp.le hc₁ hc₂ hbound)
    (lpaaDelayStep_const_lpaaPositiveMature hb hμl hμp hμa₀ hc.ne')
    (fun u hu hune ↦ mul_lpaaDelayStep_const_sub_lt_zero hb hμl hμp hμa₀ hc hu.1 hune)
    (isDelaySolution_lpaaStep_three b μl μp μa c₁ c₂ x₀)
    ⟨max 3 T₁, fun j _ ↦ ⟨iterate_lpaaStep_three_pos hb.le hμl hμp hμa₁ hx₀ hne (by omega),
      hT₁ (max 3 T₁ + j) (by omega)⟩⟩

private lemma not_tendsto_zero_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    ¬ Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] 0) Filter.atTop
      (𝓝 (lpaaPositiveState b μl μp μa c₁ c₂)) := by
  intro htend
  have hzero : Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] 0)
      Filter.atTop (𝓝 (0 : Fin 4 → ℝ)) := by
    have hfix : ∀ t : ℕ, (lpaaStep b μl μp μa c₁ c₂)^[t] 0 = 0 :=
      (Function.IsFixedPt.iterate (lpaaStep_zero_state b μl μp μa c₁ c₂))
    exact tendsto_const_nhds.congr fun t ↦ (hfix t).symm
  exact lpaaPositiveState_ne_zero hb hμl hμp hμa hc hR₀ (tendsto_nhds_unique htend hzero)

/-- Global trajectory convergence to `lpaaPositiveState` when `0 < c₂` and
`1 < lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂` (note `0 < c₁` holds
automatically from `pos_c₁_of_one_lt_lpaaGlobalStabilityBound`). -/
theorem tendsto_iterate_lpaaStep_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) :
    Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀) Filter.atTop
      (𝓝 (lpaaPositiveState b μl μp μa c₁ c₂)) := by
  have hc₁ : 0 < c₁ :=
    pos_c₁_of_one_lt_lpaaGlobalStabilityBound hμa₀ hμa₁ hc₂ (hR₀_gt.trans hR₀_lt)
  obtain ⟨h_exp, h_mul⟩ := lt_exp_and_mul_le_of_lt_lpaaGlobalStabilityBound hμa₀ hc₂ hR₀_lt
  exact tendsto_iterate_lpaaStep_lpaaPositiveState_of_mul_le
    hb hμl hμp hμa₀ hμa₁ hc₁ hc₂.le hR₀_gt h_exp h_mul hx₀ hne

/-- Exact basin characterization on the nonnegative orthant when `0 < c₂` and
`1 < lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂`: a nonnegative initial
state `x₀` converges to `lpaaPositiveState` if and only if `x₀ ≠ 0`. -/
theorem tendsto_iterate_lpaaStep_lpaaPositiveState_iff_ne_zero
    {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂)
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀) Filter.atTop
        (𝓝 (lpaaPositiveState b μl μp μa c₁ c₂)) ↔
      x₀ ≠ 0 := by
  have hc₁ : 0 < c₁ :=
    pos_c₁_of_one_lt_lpaaGlobalStabilityBound hμa₀ hμa₁ hc₂ (hR₀_gt.trans hR₀_lt)
  refine ⟨fun htend h0 ↦ ?_,
    tendsto_iterate_lpaaStep_lpaaPositiveState hb hμl hμp hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt hx₀⟩
  rw [h0] at htend
  exact not_tendsto_zero_lpaaPositiveState hb hμl hμp hμa₀ (by linarith) hR₀_gt htend

/-- Global trajectory convergence in the special case `c₂ = 0` (absence of adult-on-callow
cannibalism): under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa < 1`, `0 < c₁`, and `1 < R₀ < e`,
every nonzero nonnegative initial state converges to `lpaaPositiveState b μl μp μa c₁ 0`. -/
theorem tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂
    {b μl μp μa c₁ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₁ : 0 < c₁)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) :
    Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ 0)^[t] x₀) Filter.atTop
      (𝓝 (lpaaPositiveState b μl μp μa c₁ 0)) :=
  tendsto_iterate_lpaaStep_lpaaPositiveState_of_mul_le hb hμl hμp hμa₀ hμa₁ hc₁ le_rfl hR₀_gt
    hR₀_lt (by rw [mul_zero]; positivity) hx₀ hne

/-- Exact basin characterization on the nonnegative orthant in the special case `c₂ = 0` under
`1 < R₀ < e`: a nonnegative initial state `x₀` converges to `lpaaPositiveState b μl μp μa c₁ 0` if
and only if `x₀ ≠ 0`. -/
theorem tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂_iff_ne_zero
    {b μl μp μa c₁ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₁ : 0 < c₁)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1)
    (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ 0)^[t] x₀) Filter.atTop
        (𝓝 (lpaaPositiveState b μl μp μa c₁ 0)) ↔
      x₀ ≠ 0 := by
  refine ⟨fun htend h0 ↦ ?_,
    tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂ hb hμl hμp hμa₀ hμa₁ hc₁ hR₀_gt hR₀_lt hx₀⟩
  rw [h0] at htend
  exact not_tendsto_zero_lpaaPositiveState hb hμl hμp hμa₀ (by linarith) hR₀_gt htend

/-- Discrete-time Lyapunov stability of `lpaaPositiveState` in `Fin 4 → ℝ` proved directly via
invariant intervals `[A₂* - r, A₂* + r]^4 ⊆ (0, 1 / c₁)^4` of the monotone delay operator
`lpaaDelayStep`. -/
theorem isDiscreteLyapunovStable_lpaaPositiveState_of_mul_le {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1)
    (hbound : b * (1 - μl) * (1 - μp) * c₂ ≤ Real.exp 1 * c₁ * (1 - μa)) :
    IsDiscreteLyapunovStable (lpaaStep b μl μp μa c₁ c₂)
      (lpaaPositiveState b μl μp μa c₁ c₂) := by
  rw [isDiscreteLyapunovStable_iff]
  let f := lpaaStep b μl μp μa c₁ c₂
  let E := lpaaPositiveState b μl μp μa c₁ c₂
  let a₂ := lpaaPositiveMature b μl μp μa c₁ c₂
  let F := lpaaDelayStep b μl μp μa c₁ c₂
  let I := Set.Ioo (0 : ℝ) (1 / c₁)
  have hc : 0 < c₁ + c₂ := by linarith
  have ha₂_mem : a₂ ∈ I :=
    ⟨lpaaPositiveMature_pos hb hμl hμp hμa₀ hc hR₀_gt,
      lpaaPositiveMature_lt_one_div hb hμl hμp hμa₀ hc₁ hc₂ hR₀_lt⟩
  have hmono : MonotoneOn F (Set.pi Set.univ fun _ : Fin 4 ↦ I) :=
    monotoneOn_lpaaDelayStep_Ioo hb.le hμl.le hμp.le hc₁ hc₂ hbound
  have hfix_a₂ : F (fun _ : Fin 4 ↦ a₂) = a₂ :=
    lpaaDelayStep_const_lpaaPositiveMature hb hμl hμp hμa₀ hc.ne'
  have hdiag : ∀ u ∈ I, u ≠ a₂ → (u - a₂) * (F (fun _ : Fin 4 ↦ u) - u) < 0 :=
    fun u hu hune ↦ mul_lpaaDelayStep_const_sub_lt_zero hb hμl hμp hμa₀ hc hu.1 hune
  have hfix_E : Function.IsFixedPt f E :=
    isFixedPt_lpaaPositiveState hb hμl hμp hμa₀ hc.ne'
  intro U hU
  have hU_pi : U ∈ Filter.pi fun i : Fin 4 ↦ 𝓝 (E i) := by rwa [← nhds_pi]
  obtain ⟨_, U_coord, hU_coord, hU_sub⟩ := Filter.mem_pi'.mp hU_pi
  let φ₀ : ℝ → ℝ := fun u ↦ b * u * Real.exp (-c₁ * u)
  let φ₁ : ℝ → ℝ := fun u ↦ (1 - μl) * φ₀ u
  let φ₂ : ℝ → ℝ := fun u ↦ (1 - μp) * φ₁ u
  have hφ₀_cont : Continuous φ₀ := by fun_prop
  have hφ₁_cont : Continuous φ₁ := by fun_prop
  have hφ₂_cont : Continuous φ₂ := by fun_prop
  let W_u : Set ℝ := φ₀ ⁻¹' U_coord 0 ∩ φ₁ ⁻¹' U_coord 1 ∩ φ₂ ⁻¹' U_coord 2 ∩ U_coord 3
  have hWu_nhds : W_u ∈ 𝓝 a₂ := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_
    · exact hφ₀_cont.continuousAt.preimage_mem_nhds
        (by simpa only [φ₀, E, lpaaPositiveState_zero] using hU_coord 0)
    · exact hφ₁_cont.continuousAt.preimage_mem_nhds
        (by simpa only [φ₁, φ₀, E, lpaaPositiveState_one] using hU_coord 1)
    · exact hφ₂_cont.continuousAt.preimage_mem_nhds
        (by simpa only [φ₂, φ₁, φ₀, E, lpaaPositiveState_two, mul_assoc] using hU_coord 2)
    · simpa only [E, lpaaPositiveState_three] using hU_coord 3
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hWu_nhds (isOpen_Ioo.mem_nhds ha₂_mem))
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_lt_r : δ < r := half_lt_self hr_pos
  let J := Set.Icc (a₂ - δ) (a₂ + δ)
  have hJ_sub_ball : J ⊆ Metric.ball a₂ r := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1, hδ_lt_r], by linarith [hu.2, hδ_lt_r]⟩
  have hJ_sub : J ⊆ W_u ∩ I := hJ_sub_ball.trans hr_sub
  have hJ_I : J ⊆ I := fun u hu ↦ (hJ_sub hu).2
  have hlo_I : a₂ - δ ∈ I := hJ_I ⟨le_rfl, by linarith⟩
  have hhi_I : a₂ + δ ∈ I := hJ_I ⟨by linarith, le_rfl⟩
  have hmaps_J : Set.MapsTo F (Set.pi Set.univ fun _ : Fin 4 ↦ J) J := by
    intro w hw
    have hlo_F : a₂ - δ ≤ F (fun _ ↦ a₂ - δ) :=
      (le_diag_and_le_of_le_monotone_delay ha₂_mem hmono hfix_a₂ hdiag hlo_I (by linarith)).1
    have hhi_F : F (fun _ ↦ a₂ + δ) ≤ a₂ + δ :=
      (le_and_diag_le_of_ge_monotone_delay ha₂_mem hmono hfix_a₂ hdiag hhi_I (by linarith)).2
    exact ⟨hlo_F.trans (hmono (fun _ _ ↦ hlo_I) (fun i _ ↦ hJ_I (hw i trivial))
        fun i ↦ (hw i trivial).1),
      (hmono (fun i _ ↦ hJ_I (hw i trivial)) (fun _ _ ↦ hhi_I)
        fun i ↦ (hw i trivial).2).trans hhi_F⟩
  have hJ_nhds : J ∈ 𝓝 a₂ := Icc_mem_nhds (by linarith) (by linarith)
  let V : Set (Fin 4 → ℝ) :=
    (⋂ k : Fin 3, (f^[k.1]) ⁻¹' U) ∩ (⋂ j : Fin 4, (fun x : Fin 4 → ℝ ↦ f^[j.1] x 3) ⁻¹' J)
  have hV_nhds : V ∈ 𝓝 E := by
    refine Filter.inter_mem (Filter.iInter_mem.mpr fun k ↦ ?_) (Filter.iInter_mem.mpr fun j ↦ ?_)
    · have hcont_k : Continuous (f^[k.1]) := (continuous_lpaaStep b μl μp μa c₁ c₂).iterate k.1
      refine hcont_k.continuousAt.preimage_mem_nhds ?_
      rw [(hfix_E.iterate k.1).eq]
      exact hU
    · have hcont_j : Continuous (fun x : Fin 4 → ℝ ↦ f^[j.1] x 3) :=
        (continuous_apply 3).comp ((continuous_lpaaStep b μl μp μa c₁ c₂).iterate j.1)
      refine hcont_j.continuousAt.preimage_mem_nhds ?_
      rw [(hfix_E.iterate j.1).eq]
      exact hJ_nhds
  refine ⟨V, hV_nhds, fun x hxV n ↦ ?_⟩
  obtain ⟨hx_init_U, hx_init_J⟩ := hxV
  have hall_J : ∀ t : ℕ, f^[t] x 3 ∈ J := fun t ↦
    mem_of_eventually_delay_mapsTo (y := fun s ↦ f^[s] x 3) (N := 0) hmaps_J
      (fun j hj ↦ by
        rw [Nat.zero_add]
        exact Set.mem_preimage.mp (Set.mem_iInter.mp hx_init_J ⟨j, hj⟩))
      (fun k _ ↦ (isDelaySolution_lpaaStep_three b μl μp μa c₁ c₂ x).apply k)
      t (Nat.zero_le t)
  by_cases hn : n < 3
  · exact Set.mem_iInter.mp hx_init_U ⟨n, hn⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    refine hU_sub (Set.mem_pi.mpr fun i _ ↦ ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have hmem : φ₀ (f^[2 + m] x 3) ∈ U_coord 0 := (hJ_sub (hall_J (2 + m))).1.1.1.1
      have hid0 : (lpaaStep b μl μp μa c₁ c₂)^[3 + m] x 0 = φ₀ (f^[2 + m] x 3) := by
        rw [show 3 + m = (2 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_zero]
      rwa [hid0]
    · have hmem : φ₁ (f^[1 + m] x 3) ∈ U_coord 1 := (hJ_sub (hall_J (1 + m))).1.1.1.2
      have hid1 : (lpaaStep b μl μp μa c₁ c₂)^[3 + m] x 1 = φ₁ (f^[1 + m] x 3) := by
        rw [show 3 + m = (2 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_one,
          show 2 + m = (1 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_zero]
      rwa [hid1]
    · have hmem : φ₂ (f^[m] x 3) ∈ U_coord 2 := (hJ_sub (hall_J m)).1.1.2
      have hid2 : (lpaaStep b μl μp μa c₁ c₂)^[3 + m] x 2 = φ₂ (f^[m] x 3) := by
        rw [show 3 + m = (2 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_two,
          show 2 + m = (1 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_one,
          show 1 + m = m + 1 by omega, Function.iterate_succ_apply', lpaaStep_zero]
      rwa [hid2]
    · exact (hJ_sub (hall_J (3 + m))).1.2

/-- Global asymptotic stability (`IsDiscreteGloballyAsymptoticallyStableIn`) of `lpaaPositiveState`
relative to the nontrivial nonnegative orthant `{x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}` when `0 < c₂` and
`1 < lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState
    {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂) :
    IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ c₂)
      {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}
      (lpaaPositiveState b μl μp μa c₁ c₂) := by
  have hc₁ : 0 < c₁ :=
    pos_c₁_of_one_lt_lpaaGlobalStabilityBound hμa₀ hμa₁ hc₂ (hR₀_gt.trans hR₀_lt)
  obtain ⟨h_exp, h_mul⟩ := lt_exp_and_mul_le_of_lt_lpaaGlobalStabilityBound hμa₀ hc₂ hR₀_lt
  rw [isDiscreteGloballyAsymptoticallyStableIn_def]
  exact ⟨(isDiscreteLyapunovStable_lpaaPositiveState_of_mul_le
      hb hμl hμp hμa₀ hc₁ hc₂.le hR₀_gt h_exp h_mul).isDiscreteLyapunovStableIn _,
    fun x ⟨hx₀, hne⟩ ↦ tendsto_iterate_lpaaStep_lpaaPositiveState
      hb hμl hμp hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt hx₀ hne⟩

/-- Global asymptotic stability (`IsDiscreteGloballyAsymptoticallyStableIn`) of `lpaaPositiveState`
relative to `{x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}` in the special case `c₂ = 0` under `0 < c₁` and
`1 < R₀ < e`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_zero_c₂
    {b μl μp μa c₁ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₁ : 0 < c₁)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1) :
    IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ 0)
      {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}
      (lpaaPositiveState b μl μp μa c₁ 0) := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_def]
  exact ⟨(isDiscreteLyapunovStable_lpaaPositiveState_of_mul_le hb hμl hμp hμa₀ hc₁ le_rfl hR₀_gt
      hR₀_lt (by rw [mul_zero]; positivity)).isDiscreteLyapunovStableIn _,
    fun x ⟨hx₀, hne⟩ ↦ tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂
      hb hμl hμp hμa₀ hμa₁ hc₁ hR₀_gt hR₀_lt hx₀ hne⟩

/-- Strict analytical containment of the global stability threshold inside the local stability
threshold: for all `0 < μa < 1`, `0 < c₁`, and `0 < c₂`, the global upper bound
`lpaaGlobalStabilityBound μa c₁ c₂` is strictly smaller than `lpaaLocalStabilityBound μa c₁ c₂`. -/
theorem lpaaGlobalStabilityBound_lt_local {μa c₁ c₂ : ℝ}
    (hμa₀ : 0 < μa) (hμa₁ : μa < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    lpaaGlobalStabilityBound μa c₁ c₂ < lpaaLocalStabilityBound μa c₁ c₂ := by
  rw [lpaaGlobalStabilityBound_def, lpaaLocalStabilityBound_def, lt_min_iff]
  refine ⟨(min_le_left _ _).trans_lt ?_, (min_le_right _ _).trans_lt ?_⟩
  · exact Real.exp_lt_exp.mpr (lt_add_of_pos_right 1 (div_pos hc₂ hc₁))
  · let w : ℝ := ((1 - μa) / μa) * (c₁ / c₂)
    have hw_eq : Real.exp 1 * c₁ * (1 - μa) / (c₂ * μa) = Real.exp 1 * w := by
      dsimp only [w]
      have hμa_ne : μa ≠ 0 := hμa₀.ne'
      have hc₂_ne : c₂ ≠ 0 := hc₂.ne'
      field_simp
    have hw_le_exp : w ≤ Real.exp (w - 1) := by
      linarith [Real.add_one_le_exp (w - 1)]
    have hexp_mul_le : Real.exp 1 * w ≤ Real.exp w := by
      calc
        Real.exp 1 * w ≤ Real.exp 1 * Real.exp (w - 1) :=
          mul_le_mul_of_nonneg_left hw_le_exp (Real.exp_pos 1).le
        _ = Real.exp w := by
          rw [← Real.exp_add]
          ring_nf
    have hw_lt : w < ((1 - μa) / μa) * (1 + c₁ / c₂) := by
      dsimp only [w]
      have hfac_pos : 0 < (1 - μa) / μa := div_pos (sub_pos.mpr hμa₁) hμa₀
      nlinarith
    rw [hw_eq]
    exact hexp_mul_le.trans_lt (Real.exp_lt_exp.mpr hw_lt)

/-- Concrete non-vacuity witness realizing the global stability regime on `Fin 4 → ℝ`: at
`(b, μl, μp, μa, c₁, c₂) = (1, 0, 0, 1 / 2, 2, 1)`, one has `1 < R₀ = 2 < e =
lpaaGlobalStabilityBound (1 / 2) 2 1`, so `lpaaPositiveState 1 0 0 (1 / 2) 2 1` is globally
asymptotically stable in `{x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_example :
    IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep 1 0 0 (1 / 2) 2 1)
      {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}
      (lpaaPositiveState 1 0 0 (1 / 2) 2 1) := by
  refine isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [lpaaReproductionNumber_def]
    norm_num
  · rw [lpaaReproductionNumber_def, lpaaGlobalStabilityBound_def, lt_min_iff]
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    constructor
    · linarith
    · have h2 : Real.exp 1 * 2 * (1 - 1 / 2) / (1 * (1 / 2)) = 2 * Real.exp 1 := by ring
      linarith

end GlobalConvergence

end Papers.arxiv_2411_14603
