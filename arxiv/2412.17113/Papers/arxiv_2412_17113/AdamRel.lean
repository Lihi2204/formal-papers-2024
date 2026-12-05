module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Ellis, Matthew T. Jackson, Andrei
   Lupu, Alexander D. Goldie, Mattie Fellows, Shimon Whiteson, Jakob Foerster, "Adam on Local
   Time: Addressing Nonstationarity in RL with Relative Adam Timesteps", arXiv:2412.17113 (v1),
   https://arxiv.org/abs/2412.17113v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam

/-!
# Adam with Relative Timesteps (Adam-Rel): Step-Change Dynamics

Formalization of the nonstationary step-change gradient model, the Adam-Rel relative-timestep
reset mechanism, and the exact finite-horizon momentum and update formulas from Ellis et al.,
*Adam on Local Time: Addressing Nonstationarity in RL with Relative Adam Timesteps*
(`arXiv:2412.17113v1`).

## Main declarations

- **Step-change gradient schedule & Adam-Rel state update**:
  `Papers.arxiv_2412_17113.stepChangeGrad`, `Papers.arxiv_2412_17113.resetStep`,
  `Papers.arxiv_2412_17113.adamRelEpisodicRollout`,
  `Papers.arxiv_2412_17113.adamCoordinateUpdate`.
- **Asymptotic update expressions**:
  `Papers.arxiv_2412_17113.adamAsymptoticUpdate`,
  `Papers.arxiv_2412_17113.adamRelAsymptoticUpdate`.
- **Closed-form finite-horizon moments & updates**:
  `Papers.arxiv_2412_17113.adamRollout_stepChange_firstMoment`,
  `Papers.arxiv_2412_17113.adamRollout_stepChange_secondMoment`,
  `Papers.arxiv_2412_17113.adamCoordinateUpdate_stepChange_eq`,
  `Papers.arxiv_2412_17113.adamRel_coordinateUpdate_stepChange_eq`.

## Source correspondence

Anchored to `main_neurips.tex` (`arXiv:2412.17113v1`):
- `\eqref{eq:gradient_step}` (Section 3): `stepChangeGrad`.
- `\label{alg:adam-cr}` (Section 3–4): `resetStep`, `adamRelEpisodicRollout`.
- `\label{eqn:adam}` (Section 3): `adamAsymptoticUpdate`.
- `\label{eqn:count}` (Section 4): `adamRelAsymptoticUpdate`.
- `\label{appendix:proof}` (Appendix A): `adamRollout_stepChange_firstMoment`,
  `adamRollout_stepChange_secondMoment`, `adamCoordinateUpdate_stepChange_eq`, and
  `adamRel_coordinateUpdate_stepChange_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17113

/-! ### Step-change gradient schedule and Adam-Rel timestep reset -/

/-- Piecewise-constant nonstationary gradient schedule modeling a sudden magnitude jump at step
`t'`: returns constant gradient `g` for `step < t'` (corresponding to `-t' ≤ j < 0`) and `k * g`
for `t' ≤ step` (corresponding to `j ≥ 0`). -/
def stepChangeGrad {ι : Type*} (g k : ℝ) (t' : ℕ) (step : ℕ) (_θ : ι → ℝ) : ι → ℝ :=
  fun _ ↦ if step < t' then g else k * g

/-- Definitional unfolding of `stepChangeGrad`. -/
theorem stepChangeGrad_def {ι : Type*} (g k : ℝ) (t' step : ℕ) (θ : ι → ℝ) :
    stepChangeGrad g k t' step θ = fun _ ↦ if step < t' then g else k * g := rfl

@[simp, grind =]
theorem stepChangeGrad_of_lt {ι : Type*} (g k : ℝ) {t' step : ℕ} (h : step < t')
    (θ : ι → ℝ) (i : ι) :
    stepChangeGrad g k t' step θ i = g := by
  simp [stepChangeGrad_def, h]

@[simp, grind =]
theorem stepChangeGrad_of_ge {ι : Type*} (g k : ℝ) {t' step : ℕ} (h : t' ≤ step)
    (θ : ι → ℝ) (i : ι) :
    stepChangeGrad g k t' step θ i = k * g := by
  simp [stepChangeGrad_def, not_lt.mpr h]

/-- Adam-Rel episodic timestep reset: sets `step` to `0` at the boundary of a new stationary
objective while preserving `params`, `firstMoment`, and `secondMoment`. -/
def resetStep {ι : Type*} (st : Optimization.AdamState ι) : Optimization.AdamState ι :=
  { st with step := 0 }

/-- Definitional unfolding of `resetStep`. -/
theorem resetStep_def {ι : Type*} (st : Optimization.AdamState ι) :
    resetStep st = { st with step := 0 } := rfl

@[simp, grind =]
theorem resetStep_step {ι : Type*} (st : Optimization.AdamState ι) :
    (resetStep st).step = 0 := rfl

@[simp, grind =]
theorem resetStep_params {ι : Type*} (st : Optimization.AdamState ι) :
    (resetStep st).params = st.params := rfl

@[simp, grind =]
theorem resetStep_firstMoment {ι : Type*} (st : Optimization.AdamState ι) :
    (resetStep st).firstMoment = st.firstMoment := rfl

@[simp, grind =]
theorem resetStep_secondMoment {ι : Type*} (st : Optimization.AdamState ι) :
    (resetStep st).secondMoment = st.secondMoment := rfl

@[simp, grind =]
theorem resetStep_idem {ι : Type*} (st : Optimization.AdamState ι) :
    resetStep (resetStep st) = resetStep st := rfl

/-- Multi-episode Adam-Rel rollout over a list of `(horizon, grad)` episodes: resets `step := 0`
before each episode while retaining the momentum accumulators `firstMoment` and `secondMoment`. -/
noncomputable def adamRelEpisodicRollout {ι : Type*} (cfg : Optimization.AdamParams) :
    List (ℕ × (ℕ → (ι → ℝ) → (ι → ℝ))) → Optimization.AdamState ι → Optimization.AdamState ι
  | [], st => st
  | (n, grad) :: rest, st =>
      adamRelEpisodicRollout cfg rest (Optimization.adamRollout cfg grad n (resetStep st))

@[simp, grind =]
theorem adamRelEpisodicRollout_nil {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) :
    adamRelEpisodicRollout cfg [] st = st := rfl

@[simp, grind =]
theorem adamRelEpisodicRollout_cons {ι : Type*} (cfg : Optimization.AdamParams) (n : ℕ)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (rest : List (ℕ × (ℕ → (ι → ℝ) → (ι → ℝ))))
    (st : Optimization.AdamState ι) :
    adamRelEpisodicRollout cfg ((n, grad) :: rest) st =
      adamRelEpisodicRollout cfg rest (Optimization.adamRollout cfg grad n (resetStep st)) := rfl

/-- Two-episode specialization of `adamRelEpisodicRollout` from `Optimization.AdamState.init θ₀`
with constant gradient `g` for `t'` steps followed by `k * g` for `t + 1` steps. -/
theorem adamRelEpisodicRollout_stepChange {ι : Type*} (cfg : Optimization.AdamParams)
    (g k : ℝ) (t' t : ℕ) (θ₀ : ι → ℝ) :
    adamRelEpisodicRollout cfg
      [(t', fun _ _ _ ↦ g), (t + 1, fun _ _ _ ↦ k * g)] (Optimization.AdamState.init θ₀) =
      Optimization.adamRollout cfg (fun _ _ _ ↦ k * g) (t + 1)
        (resetStep
          (Optimization.adamRollout cfg (fun _ _ _ ↦ g) t' (Optimization.AdamState.init θ₀))) :=
  rfl

/-- Per-coordinate Adam update `u_t(i) = m̂_t(i) / (√(v̂_t(i)) + ε)` evaluated at state `st`. -/
noncomputable def adamCoordinateUpdate {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (i : ι) : ℝ :=
  Optimization.adamFirstMomentHat cfg st i /
    (Real.sqrt (Optimization.adamSecondMomentHat cfg st i) + cfg.eps)

/-- Definitional unfolding of `adamCoordinateUpdate`. -/
theorem adamCoordinateUpdate_def {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (i : ι) :
    adamCoordinateUpdate cfg st i =
      Optimization.adamFirstMomentHat cfg st i /
        (Real.sqrt (Optimization.adamSecondMomentHat cfg st i) + cfg.eps) := rfl

/-- Single-step parameter displacement expressed in terms of `adamCoordinateUpdate`. -/
theorem adamStep_params_eq_coordinateUpdate {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (g : ι → ℝ) (i : ι) :
    (Optimization.adamStep cfg st g).params i =
      st.params i - cfg.lr * adamCoordinateUpdate cfg (Optimization.adamStep cfg st g) i :=
  Optimization.adamStep_params_eq_hat cfg st g i

/-- Asymptotic (`t' → ∞`) step-change update formula for standard Adam at post-jump step `t`
and jump factor `k`. -/
noncomputable def adamAsymptoticUpdate (beta1 beta2 : ℝ) (t : ℕ) (k : ℝ) : ℝ :=
  (beta1 ^ (t + 1) + k * (1 - beta1 ^ (t + 1))) /
    Real.sqrt (beta2 ^ (t + 1) + k ^ 2 * (1 - beta2 ^ (t + 1)))

/-- Definitional unfolding of `adamAsymptoticUpdate`. -/
theorem adamAsymptoticUpdate_def (beta1 beta2 : ℝ) (t : ℕ) (k : ℝ) :
    adamAsymptoticUpdate beta1 beta2 t k =
      (beta1 ^ (t + 1) + k * (1 - beta1 ^ (t + 1))) /
        Real.sqrt (beta2 ^ (t + 1) + k ^ 2 * (1 - beta2 ^ (t + 1))) := rfl

/-- Asymptotic (`t' → ∞`) step-change update formula for Adam-Rel at post-jump step `t`
and jump factor `k`. -/
noncomputable def adamRelAsymptoticUpdate (beta1 beta2 : ℝ) (t : ℕ) (k : ℝ) : ℝ :=
  (Real.sqrt (1 - beta2 ^ (t + 1)) / (1 - beta1 ^ (t + 1))) *
    adamAsymptoticUpdate beta1 beta2 t k

/-- Definitional unfolding of `adamRelAsymptoticUpdate`. -/
theorem adamRelAsymptoticUpdate_def (beta1 beta2 : ℝ) (t : ℕ) (k : ℝ) :
    adamRelAsymptoticUpdate beta1 beta2 t k =
      (Real.sqrt (1 - beta2 ^ (t + 1)) / (1 - beta1 ^ (t + 1))) *
        adamAsymptoticUpdate beta1 beta2 t k := rfl

/-! ### Exact finite-horizon momentum and update formulas -/

private lemma adamRollout_const_firstMoment {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (m : ℕ) (st : Optimization.AdamState ι) (i : ι) (c : ℝ)
    (hc : ∀ s < m, grad (st.step + s) (Optimization.adamRollout cfg grad s st).params i = c) :
    (Optimization.adamRollout cfg grad m st).firstMoment i =
      cfg.beta1 ^ m * st.firstMoment i + (1 - cfg.beta1 ^ m) * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Optimization.adamRollout_succ, Optimization.adamStep_firstMoment,
      Optimization.adamRollout_step,
      ih (fun s hs ↦ hc s (Nat.lt_succ_of_lt hs)), hc m (Nat.lt_succ_self m)]
    ring

private lemma adamRollout_const_secondMoment {ι : Type*} (cfg : Optimization.AdamParams)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (m : ℕ) (st : Optimization.AdamState ι) (i : ι) (c : ℝ)
    (hc : ∀ s < m, grad (st.step + s) (Optimization.adamRollout cfg grad s st).params i = c) :
    (Optimization.adamRollout cfg grad m st).secondMoment i =
      cfg.beta2 ^ m * st.secondMoment i + (1 - cfg.beta2 ^ m) * c ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Optimization.adamRollout_succ, Optimization.adamStep_secondMoment,
      Optimization.adamRollout_step,
      ih (fun s hs ↦ hc s (Nat.lt_succ_of_lt hs)), hc m (Nat.lt_succ_self m)]
    ring

/-- Closed-form unnormalized first moment `m_t(i)` after `t'` pre-jump steps with gradient `g`
and `t + 1` post-jump steps with gradient `k * g`. -/
theorem adamRollout_stepChange_firstMoment {ι : Type*} (cfg : Optimization.AdamParams)
    (g k : ℝ) (t' t : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (Optimization.adamRollout cfg (stepChangeGrad g k t') (t' + t + 1)
      (Optimization.AdamState.init θ₀)).firstMoment i =
      g * (cfg.beta1 ^ (t + 1) * (1 - cfg.beta1 ^ t') + k * (1 - cfg.beta1 ^ (t + 1))) := by
  have hsplit : t' + t + 1 = t' + (t + 1) := by omega
  rw [hsplit, Optimization.adamRollout_add]
  have hpre :
      (Optimization.adamRollout cfg (stepChangeGrad g k t') t'
        (Optimization.AdamState.init θ₀)).firstMoment i = (1 - cfg.beta1 ^ t') * g := by
    rw [adamRollout_const_firstMoment cfg _ t' _ i g]
    · simp
    · intro s hs
      rw [Optimization.AdamState.init_step, Nat.zero_add]
      exact stepChangeGrad_of_lt g k hs _ i
  rw [adamRollout_const_firstMoment cfg _ (t + 1) _ i (k * g), hpre]
  · ring
  · intro s _
    rw [Optimization.adamRollout_step, Optimization.AdamState.init_step, Nat.zero_add]
    exact stepChangeGrad_of_ge g k (Nat.le_add_right t' s) _ i

/-- Closed-form unnormalized second moment `v_t(i)` after `t'` pre-jump steps with gradient `g`
and `t + 1` post-jump steps with gradient `k * g`. -/
theorem adamRollout_stepChange_secondMoment {ι : Type*} (cfg : Optimization.AdamParams)
    (g k : ℝ) (t' t : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    (Optimization.adamRollout cfg (stepChangeGrad g k t') (t' + t + 1)
      (Optimization.AdamState.init θ₀)).secondMoment i =
      g ^ 2 * (cfg.beta2 ^ (t + 1) * (1 - cfg.beta2 ^ t') + k ^ 2 * (1 - cfg.beta2 ^ (t + 1))) := by
  have hsplit : t' + t + 1 = t' + (t + 1) := by omega
  rw [hsplit, Optimization.adamRollout_add]
  have hpre :
      (Optimization.adamRollout cfg (stepChangeGrad g k t') t'
        (Optimization.AdamState.init θ₀)).secondMoment i = (1 - cfg.beta2 ^ t') * g ^ 2 := by
    rw [adamRollout_const_secondMoment cfg _ t' _ i g]
    · simp
    · intro s hs
      rw [Optimization.AdamState.init_step, Nat.zero_add]
      exact stepChangeGrad_of_lt g k hs _ i
  rw [adamRollout_const_secondMoment cfg _ (t + 1) _ i (k * g), hpre]
  · ring
  · intro s _
    rw [Optimization.adamRollout_step, Optimization.AdamState.init_step, Nat.zero_add]
    exact stepChangeGrad_of_ge g k (Nat.le_add_right t' s) _ i

private lemma secondMoment_factor_nonneg {beta2 : ℝ} (h0 : 0 ≤ beta2) (h1 : beta2 ≤ 1)
    (t' t : ℕ) (k : ℝ) :
    0 ≤ beta2 ^ (t + 1) * (1 - beta2 ^ t') + k ^ 2 * (1 - beta2 ^ (t + 1)) := by
  have hp1 : 0 ≤ 1 - beta2 ^ t' := sub_nonneg.mpr (pow_le_one₀ h0 h1)
  have hp2 : 0 ≤ 1 - beta2 ^ (t + 1) := sub_nonneg.mpr (pow_le_one₀ h0 h1)
  exact add_nonneg (mul_nonneg (pow_nonneg h0 _) hp1) (mul_nonneg (sq_nonneg k) hp2)

/-- Exact finite-horizon update `u_{-t', t}(i)` of standard Adam with `ε = 0` under the
step-change gradient schedule for `0 < g` and `β₁, β₂ ∈ [0, 1)`. -/
theorem adamCoordinateUpdate_stepChange_eq {ι : Type*} (cfg : Optimization.AdamParams)
    (heps : cfg.eps = 0) (hβ1_0 : 0 ≤ cfg.beta1) (hβ1_1 : cfg.beta1 < 1)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1)
    {g : ℝ} (hg : 0 < g) (k : ℝ) (t' t : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    adamCoordinateUpdate cfg
      (Optimization.adamRollout cfg (stepChangeGrad g k t') (t' + t + 1)
        (Optimization.AdamState.init θ₀)) i =
      (Real.sqrt (1 - cfg.beta2 ^ (t' + t + 1)) / (1 - cfg.beta1 ^ (t' + t + 1))) *
        ((cfg.beta1 ^ (t + 1) * (1 - cfg.beta1 ^ t') + k * (1 - cfg.beta1 ^ (t + 1))) /
          Real.sqrt (cfg.beta2 ^ (t + 1) * (1 - cfg.beta2 ^ t') +
            k ^ 2 * (1 - cfg.beta2 ^ (t + 1)))) := by
  have hd1 : 0 < 1 - cfg.beta1 ^ (t' + t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero (t' + t)))
  have hd2 : 0 < 1 - cfg.beta2 ^ (t' + t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero (t' + t)))
  have hb : 0 ≤ cfg.beta2 ^ (t + 1) * (1 - cfg.beta2 ^ t') + k ^ 2 * (1 - cfg.beta2 ^ (t + 1)) :=
    secondMoment_factor_nonneg hβ2_0 hβ2_1.le t' t k
  rw [adamCoordinateUpdate_def, Optimization.adamFirstMomentHat_def,
    Optimization.adamSecondMomentHat_def, Optimization.adamRollout_step,
    Optimization.AdamState.init_step, Nat.zero_add, heps, add_zero,
    adamRollout_stepChange_firstMoment, adamRollout_stepChange_secondMoment,
    Real.sqrt_div (mul_nonneg (sq_nonneg g) hb), Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
  field_simp [hd1.ne', (Real.sqrt_pos.mpr hd2).ne', hg.ne']

/-- Exact finite-horizon update `u^{\mathrm{Rel}}_{-t', t}(i)` of Adam-Rel with `ε = 0` when the
step counter is reset to `0` at the objective transition after `t'` pre-jump steps. -/
theorem adamRel_coordinateUpdate_stepChange_eq {ι : Type*} (cfg : Optimization.AdamParams)
    (heps : cfg.eps = 0) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1)
    {g : ℝ} (hg : 0 < g) (k : ℝ) (t' t : ℕ) (θ₀ : ι → ℝ) (i : ι) :
    adamCoordinateUpdate cfg
      (Optimization.adamRollout cfg (fun _ _ _ ↦ k * g) (t + 1)
        (resetStep
          (Optimization.adamRollout cfg (fun _ _ _ ↦ g) t' (Optimization.AdamState.init θ₀)))) i =
      (Real.sqrt (1 - cfg.beta2 ^ (t + 1)) / (1 - cfg.beta1 ^ (t + 1))) *
        ((cfg.beta1 ^ (t + 1) * (1 - cfg.beta1 ^ t') + k * (1 - cfg.beta1 ^ (t + 1))) /
          Real.sqrt (cfg.beta2 ^ (t + 1) * (1 - cfg.beta2 ^ t') +
            k ^ 2 * (1 - cfg.beta2 ^ (t + 1)))) := by
  set st₀ := Optimization.adamRollout cfg (fun _ _ _ ↦ g) t' (Optimization.AdamState.init θ₀)
  have hm0 : st₀.firstMoment i = (1 - cfg.beta1 ^ t') * g :=
    Optimization.adamRollout_init_firstMoment_const cfg (fun _ _ _ ↦ g) t' θ₀ i g (fun _ _ ↦ rfl)
  have hv0 : st₀.secondMoment i = (1 - cfg.beta2 ^ t') * g ^ 2 :=
    Optimization.adamRollout_init_secondMoment_const cfg (fun _ _ _ ↦ g) t' θ₀ i g (fun _ _ ↦ rfl)
  have hm1 :
      (Optimization.adamRollout cfg (fun _ _ _ ↦ k * g) (t + 1) (resetStep st₀)).firstMoment i =
        g * (cfg.beta1 ^ (t + 1) * (1 - cfg.beta1 ^ t') + k * (1 - cfg.beta1 ^ (t + 1))) := by
    rw [adamRollout_const_firstMoment cfg _ (t + 1) _ i (k * g) (fun _ _ ↦ rfl),
      resetStep_firstMoment, hm0]
    ring
  have hv1 :
      (Optimization.adamRollout cfg (fun _ _ _ ↦ k * g) (t + 1) (resetStep st₀)).secondMoment i =
        g ^ 2 * (cfg.beta2 ^ (t + 1) * (1 - cfg.beta2 ^ t') +
          k ^ 2 * (1 - cfg.beta2 ^ (t + 1))) := by
    rw [adamRollout_const_secondMoment cfg _ (t + 1) _ i (k * g) (fun _ _ ↦ rfl),
      resetStep_secondMoment, hv0]
    ring
  have hd2 : 0 < 1 - cfg.beta2 ^ (t + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero t))
  have hb : 0 ≤ cfg.beta2 ^ (t + 1) * (1 - cfg.beta2 ^ t') + k ^ 2 * (1 - cfg.beta2 ^ (t + 1)) :=
    secondMoment_factor_nonneg hβ2_0 hβ2_1.le t' t k
  rw [adamCoordinateUpdate_def, Optimization.adamFirstMomentHat_def,
    Optimization.adamSecondMomentHat_def, Optimization.adamRollout_step, resetStep_step,
    Nat.zero_add, heps, add_zero, hm1, hv1,
    Real.sqrt_div (mul_nonneg (sq_nonneg g) hb), Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
  field_simp [(Real.sqrt_pos.mpr hd2).ne', hg.ne']

end Papers.arxiv_2412_17113
