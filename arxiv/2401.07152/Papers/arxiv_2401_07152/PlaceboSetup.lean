module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lihua Lei, Timothy Sudijono,
"Inference for Synthetic Controls via Refined Placebo Tests",
arXiv:2401.07152 (v1), https://arxiv.org/abs/2401.07152.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Design-Based Synthetic Control Setup, Placebo Tests, and Leave-Two-Out Residuals

This module formalizes the design-based potential-outcomes framework for synthetic control
inference with a single treated unit, exact and approximate placebo $p$-values under uniform
treatment assignment, the finite-sample impossibility theorem for conditionally valid
non-randomized $p$-values in the small-sample regime $\alpha < 1 / N$, and the core
Leave-Two-Out (LTO) tournament residual definitions from Lihua Lei and Timothy Sudijono,
*Inference for Synthetic Controls via Refined Placebo Tests* (`arXiv:2401.07152v1`).

## Main declarations

* `SyntheticControl.PotentialPanel`: panel of control and treated potential outcomes
  $(Y_{i,t}(0), Y_{i,t}(1))$ for $N$ units over $T$ time periods.
* `SyntheticControl.treatmentEffect`: unit-time treatment effect
  $\tau_{i,t} = Y_{i,t}(1) - Y_{i,t}(0)$.
* `SyntheticControl.observedPanel`: observed outcome panel when unit $I$ is treated starting
  at period $T_0$.
* `SyntheticControl.IsSharpNull`: sharp null hypothesis $H_0 : Y_{i,t}(1) = Y_{i,t}(0)$ for
  all units $i$ and post-treatment periods $t \ge T_0$.
* `SyntheticControl.shiftedPanel`: outcome panel obtained by shifting unit $I$'s control
  outcomes by $\theta_t$ in post-treatment periods $t \ge T_0$.
* `SyntheticControl.donorSimplex`: synthetic control weight simplex supported on a donor pool
  $D \subseteq \{0, \ldots, N - 1\}$.
* `SyntheticControl.scObjective`: $V$-weighted quadratic covariate-matching objective
  $\|X_k - X_0 w\|_V$.
* `SyntheticControl.scPredict`: synthetic control counterfactual prediction
  $\hat{Y}_t = \sum_j w_j Y_{j,t}$.
* `SyntheticControl.preRMSPE`, `SyntheticControl.postRMSPE`, `SyntheticControl.ratioRMSPE`:
  pre-treatment, post-treatment, and post-to-pre ratio mean square prediction error statistics.
* `SyntheticControl.leaveOutResidual`: leave-out synthetic control goodness-of-fit residual
  $R_{\mathrm{excluded}; k} = |S(Y_k, \hat{Y}_k^{-\mathrm{excluded}})|$.
* `SyntheticControl.exactPlaceboPValue`, `SyntheticControl.approxPlaceboPValue`: exact and
  approximate (inexact) placebo $p$-values.
* `SyntheticControl.uniformRejectProb`: rejection probability under uniform treatment
  assignment across the $N$ units.
* `SyntheticControl.uniformRejectProb_exactPlaceboPValue_le`,
  `SyntheticControl.uniformRejectProb_exactPlaceboPValue_eq_of_injective`,
  `SyntheticControl.uniformRejectProb_approxPlaceboPValue_eq_of_injective`: finite-sample
  Type-I error bounds and exact formulas for exact and approximate placebo $p$-values.
* `SyntheticControl.IsConditionallyValidPValue`,
  `SyntheticControl.no_power_of_isConditionallyValidPValue`: conditional finite-sample validity
  and Proposition B.1 (`prop:no_power`) establishing zero power when $\alpha < 1 / N$.
* `SyntheticControl.ltoResidual`, `SyntheticControl.ltoWins`, `SyntheticControl.ltoPairs`,
  `SyntheticControl.naiveLTOPValue`, `SyntheticControl.ltoErrorBoundFn`: Leave-Two-Out
  residuals, 3-way tournament win relation and packing bounds, ordered control pairs, naive LTO
  $p$-value, and finite-sample Type-I error bound function $f(N, \alpha)$.

## Source correspondence

* Section 1, `\eqref{eq:SC_objective}`: `SyntheticControl.donorSimplex`,
  `SyntheticControl.scObjective`.
* Section 1, `\eqref{eq:exact_placebo}` and lines 69–75:
  `SyntheticControl.exactPlaceboPValue`,
  `SyntheticControl.uniformRejectProb_exactPlaceboPValue_le`,
  `SyntheticControl.uniformRejectProb_exactPlaceboPValue_eq_of_injective`,
  `SyntheticControl.uniformRejectProb_exactPlaceboPValue_eq_zero_of_lt`.
* Section 1, `\eqref{eq:inexact_placebo}` and line 82:
  `SyntheticControl.approxPlaceboPValue`,
  `SyntheticControl.approxPlaceboPValue_eq_sub`,
  `SyntheticControl.uniformRejectProb_approxPlaceboPValue_eq_of_injective`.
* Section 2, `\eqref{eq:global_null}` and lines 152–168:
  `SyntheticControl.PotentialPanel`, `SyntheticControl.treatmentEffect`,
  `SyntheticControl.observedPanel`, `SyntheticControl.IsSharpNull`.
* Section 2.1, `\eqref{eq:general_score}`, `\eqref{eq:RMSPE}`, `\eqref{eq:jkplus_lto_pvalue}`,
  `\eqref{eq:finite_samples_TypeI_Error_bound}`, and lines 188–304:
  `SyntheticControl.leaveOutResidual`, `SyntheticControl.preRMSPE`,
  `SyntheticControl.postRMSPE`, `SyntheticControl.ratioRMSPE`,
  `SyntheticControl.ltoResidual`, `SyntheticControl.ltoWins`,
  `SyntheticControl.ltoWins_ind_add_swap_le_one`,
  `SyntheticControl.ltoWins_ind_add_cyclic_le_one`, `SyntheticControl.ltoPairs`,
  `SyntheticControl.naiveLTOPValue`, `SyntheticControl.ltoErrorBoundFn`.
* Appendix B.1, Proposition B.1 (`prop:no_power`, lines 916–941):
  `SyntheticControl.IsConditionallyValidPValue`,
  `SyntheticControl.not_le_of_isConditionallyValidPValue`,
  `SyntheticControl.no_power_of_isConditionallyValidPValue`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07152.SyntheticControl

/-! ### Potential Outcomes Panel and Sharp Null Hypothesis -/

/-- A potential-outcomes panel for $N$ units over $T$ time periods, consisting of control
potential outcomes `y0 i t` ($Y_{i,t}(0)$) and treated potential outcomes `y1 i t`
($Y_{i,t}(1)$). -/
@[ext]
structure PotentialPanel (N T : ℕ) where
  /-- Control potential outcome $Y_{i,t}(0)$ for unit $i$ at time period $t$. -/
  y0 : Fin N → Fin T → ℝ
  /-- Treated potential outcome $Y_{i,t}(1)$ for unit $i$ at time period $t$. -/
  y1 : Fin N → Fin T → ℝ

/-- Individual treatment effect $\tau_{i,t} = Y_{i,t}(1) - Y_{i,t}(0)$ for unit $i$ at time
period $t$. -/
def treatmentEffect {N T : ℕ} (P : PotentialPanel N T) (i : Fin N) (t : Fin T) : ℝ :=
  P.y1 i t - P.y0 i t

/-- Definitional unfolding of `treatmentEffect`. -/
theorem treatmentEffect_def {N T : ℕ} (P : PotentialPanel N T) (i : Fin N) (t : Fin T) :
    treatmentEffect P i t = P.y1 i t - P.y0 i t :=
  rfl

@[simp]
theorem treatmentEffect_apply {N T : ℕ} (P : PotentialPanel N T) (i : Fin N) (t : Fin T) :
    treatmentEffect P i t = P.y1 i t - P.y0 i t :=
  rfl

/-- Observed outcome panel when unit $I$ is assigned to treatment starting at time period $T_0$
(0-indexed, corresponding to periods $T_0 + 1, \ldots, T$ in 1-indexed notation): unit $I$
exhibits treated potential outcomes $Y_{I,t}(1)$ for $t \ge T_0$, and all other unit-time pairs
exhibit control potential outcomes $Y_{i,t}(0)$. -/
def observedPanel {N T : ℕ} (P : PotentialPanel N T) (T₀ : ℕ) (I : Fin N)
    (i : Fin N) (t : Fin T) : ℝ :=
  if i = I ∧ T₀ ≤ t.val then P.y1 i t else P.y0 i t

/-- Definitional unfolding of `observedPanel`. -/
theorem observedPanel_def {N T : ℕ} (P : PotentialPanel N T) (T₀ : ℕ) (I i : Fin N) (t : Fin T) :
    observedPanel P T₀ I i t = if i = I ∧ T₀ ≤ t.val then P.y1 i t else P.y0 i t :=
  rfl

@[simp]
theorem observedPanel_of_ne {N T : ℕ} (P : PotentialPanel N T) (T₀ : ℕ) {I i : Fin N}
    (h : i ≠ I) (t : Fin T) :
    observedPanel P T₀ I i t = P.y0 i t := by
  simp [observedPanel, h]

@[simp]
theorem observedPanel_of_lt {N T : ℕ} (P : PotentialPanel N T) {T₀ : ℕ} (I i : Fin N)
    {t : Fin T} (h : t.val < T₀) :
    observedPanel P T₀ I i t = P.y0 i t := by
  simp [observedPanel, not_le_of_gt h]

@[simp]
theorem observedPanel_treated_of_le {N T : ℕ} (P : PotentialPanel N T) {T₀ : ℕ} (I : Fin N)
    {t : Fin T} (h : T₀ ≤ t.val) :
    observedPanel P T₀ I I t = P.y1 I t := by
  simp [observedPanel, h]

/-- The sharp null hypothesis $H_0 : Y_{i,t}(1) = Y_{i,t}(0)$ for all units $i$ and all
post-treatment time periods $t \ge T_0$. -/
def IsSharpNull {N T : ℕ} (P : PotentialPanel N T) (T₀ : ℕ) : Prop :=
  ∀ (i : Fin N) (t : Fin T), T₀ ≤ t.val → P.y1 i t = P.y0 i t

/-- Definitional characterization of `IsSharpNull`. -/
theorem isSharpNull_def {N T : ℕ} (P : PotentialPanel N T) (T₀ : ℕ) :
    IsSharpNull P T₀ ↔ ∀ (i : Fin N) (t : Fin T), T₀ ≤ t.val → P.y1 i t = P.y0 i t :=
  Iff.rfl

@[simp]
theorem isSharpNull_iff {N T : ℕ} (P : PotentialPanel N T) (T₀ : ℕ) :
    IsSharpNull P T₀ ↔ ∀ (i : Fin N) (t : Fin T), T₀ ≤ t.val → P.y1 i t = P.y0 i t :=
  Iff.rfl

/-- Under the sharp null hypothesis, the observed panel coincides with the control potential
outcomes panel `P.y0` regardless of which unit $I$ is assigned to treatment. -/
theorem observedPanel_eq_y0_of_isSharpNull {N T : ℕ} {P : PotentialPanel N T} {T₀ : ℕ}
    (h : IsSharpNull P T₀) (I : Fin N) :
    observedPanel P T₀ I = P.y0 := by
  ext i t
  rw [observedPanel_def]
  split_ifs with hit
  · exact h i t hit.2
  · rfl

/-- Panel dataset $\mathcal{D}^{(I)}$ obtained from a baseline control panel `y0` by adding a
treatment effect trajectory `θ` to the treated unit $I$ in post-treatment periods $t \ge T_0$. -/
def shiftedPanel {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (T₀ : ℕ) (I : Fin N)
    (θ : Fin T → ℝ) (i : Fin N) (t : Fin T) : ℝ :=
  if i = I ∧ T₀ ≤ t.val then y0 i t + θ t else y0 i t

/-- Definitional unfolding of `shiftedPanel`. -/
theorem shiftedPanel_def {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (T₀ : ℕ) (I : Fin N)
    (θ : Fin T → ℝ) (i : Fin N) (t : Fin T) :
    shiftedPanel y0 T₀ I θ i t = if i = I ∧ T₀ ≤ t.val then y0 i t + θ t else y0 i t :=
  rfl

@[simp]
theorem shiftedPanel_of_ne {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (T₀ : ℕ) {I i : Fin N}
    (θ : Fin T → ℝ) (h : i ≠ I) (t : Fin T) :
    shiftedPanel y0 T₀ I θ i t = y0 i t := by
  simp [shiftedPanel, h]

@[simp]
theorem shiftedPanel_of_lt {N T : ℕ} (y0 : Fin N → Fin T → ℝ) {T₀ : ℕ} (I : Fin N)
    (θ : Fin T → ℝ) (i : Fin N) {t : Fin T} (h : t.val < T₀) :
    shiftedPanel y0 T₀ I θ i t = y0 i t := by
  simp [shiftedPanel, not_le_of_gt h]

@[simp]
theorem shiftedPanel_treated_of_le {N T : ℕ} (y0 : Fin N → Fin T → ℝ) {T₀ : ℕ} (I : Fin N)
    (θ : Fin T → ℝ) {t : Fin T} (h : T₀ ≤ t.val) :
    shiftedPanel y0 T₀ I θ I t = y0 I t + θ t := by
  simp [shiftedPanel, h]

@[simp]
theorem shiftedPanel_zero {N T : ℕ} (y0 : Fin N → Fin T → ℝ) (T₀ : ℕ) (I : Fin N) :
    shiftedPanel y0 T₀ I 0 = y0 := by
  ext i t
  simp [shiftedPanel]

/-! ### Synthetic Control Simplex, Quadratic Objective, Predictions, and RMSPE -/

/-- The synthetic control weight simplex over a donor pool $D \subseteq \{0, \ldots, N - 1\}$,
consisting of non-negative weight vectors $w \in \mathbb{R}^N$ vanishing outside $D$ whose
entries over $D$ sum to $1$. -/
def donorSimplex {N : ℕ} (D : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ D → w j = 0) ∧ ∑ j ∈ D, w j = 1}

/-- Definitional unfolding of `donorSimplex`. -/
theorem donorSimplex_def {N : ℕ} (D : Finset (Fin N)) :
    donorSimplex D = {w | (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ D → w j = 0) ∧ ∑ j ∈ D, w j = 1} :=
  rfl

@[simp]
theorem mem_donorSimplex_iff {N : ℕ} {D : Finset (Fin N)} {w : Fin N → ℝ} :
    w ∈ donorSimplex D ↔ (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ D → w j = 0) ∧ ∑ j ∈ D, w j = 1 :=
  Iff.rfl

/-- Any weight vector in `donorSimplex D` sums to $1$ over the full unit index set. -/
theorem sum_univ_eq_one_of_mem_donorSimplex {N : ℕ} {D : Finset (Fin N)} {w : Fin N → ℝ}
    (hw : w ∈ donorSimplex D) :
    ∑ j, w j = 1 := by
  rcases hw with ⟨_, hsupp, hsum⟩
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun j _ hj ↦ hsupp j hj), hsum]

/-- If the donor pool $D$ is nonempty, then `donorSimplex D` is nonempty. -/
theorem donorSimplex_nonempty {N : ℕ} {D : Finset (Fin N)} (hD : D.Nonempty) :
    (donorSimplex D).Nonempty := by
  rcases hD with ⟨j₀, hj₀⟩
  refine ⟨fun j ↦ if j = j₀ then 1 else 0, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · intro j hj
    dsimp only
    have hne : j ≠ j₀ := fun h ↦ hj (h ▸ hj₀)
    simp [hne]
  · simp [hj₀]

/-- The $V$-weighted quadratic synthetic control covariate-matching objective
$\|X_k - \sum_j w_j X_j\|_V = \sqrt{(X_k - X_0 w)^\top V (X_k - X_0 w)}$ for target unit $k$
and donor weight vector $w$. -/
noncomputable def scObjective {N p : ℕ} (X : Fin N → Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (k : Fin N) (w : Fin N → ℝ) : ℝ :=
  Real.sqrt (dotProduct (fun r ↦ X k r - ∑ j, w j * X j r)
    (V.mulVec fun r ↦ X k r - ∑ j, w j * X j r))

/-- Definitional unfolding of `scObjective`. -/
theorem scObjective_def {N p : ℕ} (X : Fin N → Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (k : Fin N) (w : Fin N → ℝ) :
    scObjective X V k w =
      Real.sqrt (dotProduct (fun r ↦ X k r - ∑ j, w j * X j r)
        (V.mulVec fun r ↦ X k r - ∑ j, w j * X j r)) :=
  rfl

/-- The synthetic control covariate-matching objective `scObjective` is non-negative. -/
theorem scObjective_nonneg {N p : ℕ} (X : Fin N → Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (k : Fin N) (w : Fin N → ℝ) :
    0 ≤ scObjective X V k w :=
  Real.sqrt_nonneg _

/-- Synthetic control counterfactual outcome prediction $\hat{Y}_t = \sum_j w_j Y_{j,t}$ at time
period $t$ formed from panel outcomes `Y` and donor weights `w`. -/
def scPredict {N T : ℕ} (Y : Fin N → Fin T → ℝ) (w : Fin N → ℝ) (t : Fin T) : ℝ :=
  ∑ j, w j * Y j t

/-- Definitional unfolding of `scPredict`. -/
theorem scPredict_def {N T : ℕ} (Y : Fin N → Fin T → ℝ) (w : Fin N → ℝ) (t : Fin T) :
    scPredict Y w t = ∑ j, w j * Y j t :=
  rfl

@[simp]
theorem scPredict_apply {N T : ℕ} (Y : Fin N → Fin T → ℝ) (w : Fin N → ℝ) (t : Fin T) :
    scPredict Y w t = ∑ j, w j * Y j t :=
  rfl

/-- For weights `w` in `donorSimplex D`, the synthetic control prediction restricts to the sum
over the active donor pool `D`. -/
theorem scPredict_eq_sum_donorSimplex {N T : ℕ} {Y : Fin N → Fin T → ℝ}
    {D : Finset (Fin N)} {w : Fin N → ℝ} (hw : w ∈ donorSimplex D) (t : Fin T) :
    scPredict Y w t = ∑ j ∈ D, w j * Y j t := by
  rcases hw with ⟨_, hsupp, _⟩
  rw [scPredict_def, ← Finset.sum_subset (Finset.subset_univ D)]
  intro j _ hj
  rw [hsupp j hj, zero_mul]

/-- Convex-combination $L^\infty$ bound for synthetic control predictions: if `w ∈ donorSimplex D`
and $|Y_{j,t}| \le M$ for all donors $j \in D$, then $|\hat{Y}_t| \le M$. -/
theorem abs_scPredict_le_of_mem_donorSimplex {N T : ℕ} {Y : Fin N → Fin T → ℝ}
    {D : Finset (Fin N)} {w : Fin N → ℝ} {t : Fin T} {M : ℝ}
    (hw : w ∈ donorSimplex D) (hY : ∀ j ∈ D, |Y j t| ≤ M) :
    |scPredict Y w t| ≤ M := by
  rw [scPredict_eq_sum_donorSimplex hw t]
  rcases hw with ⟨hnonneg, _, hsum⟩
  calc
    |∑ j ∈ D, w j * Y j t| ≤ ∑ j ∈ D, |w j * Y j t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ D, w j * |Y j t| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hnonneg j)]
    _ ≤ ∑ j ∈ D, w j * M := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact mul_le_mul_of_nonneg_left (hY j hj) (hnonneg j)
    _ = (∑ j ∈ D, w j) * M := (Finset.sum_mul D w M).symm
    _ = M := by rw [hsum, one_mul]

/-- Pre-treatment Mean Square Prediction Error
$S_{\mathrm{pre\text{-}RMSPE}}(y, \hat{y}) = T_0^{-1} \sum_{t < T_0} (y_t - \hat{y}_t)^2$. -/
noncomputable def preRMSPE {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T with t.val < T₀, (y t - yHat t) ^ 2) / (T₀ : ℝ)

/-- Definitional unfolding of `preRMSPE`. -/
theorem preRMSPE_def {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) :
    preRMSPE T₀ y yHat = (∑ t : Fin T with t.val < T₀, (y t - yHat t) ^ 2) / (T₀ : ℝ) :=
  rfl

/-- Pre-treatment RMSPE is non-negative. -/
theorem preRMSPE_nonneg {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) :
    0 ≤ preRMSPE T₀ y yHat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg T₀)

/-- Post-treatment Mean Square Prediction Error
$S_{\mathrm{post\text{-}RMSPE}}(y, \hat{y}) =
(T - T_0)^{-1} \sum_{t \ge T_0} (y_t - \hat{y}_t)^2$. -/
noncomputable def postRMSPE {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T with T₀ ≤ t.val, (y t - yHat t) ^ 2) / ((T - T₀ : ℕ) : ℝ)

/-- Definitional unfolding of `postRMSPE`. -/
theorem postRMSPE_def {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) :
    postRMSPE T₀ y yHat =
      (∑ t : Fin T with T₀ ≤ t.val, (y t - yHat t) ^ 2) / ((T - T₀ : ℕ) : ℝ) :=
  rfl

/-- Post-treatment RMSPE is non-negative. -/
theorem postRMSPE_nonneg {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) :
    0 ≤ postRMSPE T₀ y yHat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Post-to-pre Ratio of Mean Square Prediction Error
$S_{\mathrm{ratio\text{-}RMSPE}}(y, \hat{y}) =
S_{\mathrm{post\text{-}RMSPE}}(y, \hat{y}) / S_{\mathrm{pre\text{-}RMSPE}}(y, \hat{y})$. -/
noncomputable def ratioRMSPE {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) : ℝ :=
  postRMSPE T₀ y yHat / preRMSPE T₀ y yHat

/-- Definitional unfolding of `ratioRMSPE`. -/
theorem ratioRMSPE_def {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) :
    ratioRMSPE T₀ y yHat = postRMSPE T₀ y yHat / preRMSPE T₀ y yHat :=
  rfl

/-- Ratio RMSPE is non-negative. -/
theorem ratioRMSPE_nonneg {T : ℕ} (T₀ : ℕ) (y yHat : Fin T → ℝ) :
    0 ≤ ratioRMSPE T₀ y yHat :=
  div_nonneg (postRMSPE_nonneg T₀ y yHat) (preRMSPE_nonneg T₀ y yHat)

/-- Leave-out synthetic control residual
$R_{\mathrm{excluded}; k} = |S(\mathbf{Y}_k, \hat{\mathbf{Y}}_k^{-\mathrm{excluded}})|$
evaluating a goodness-of-fit statistic `S` on unit `k`'s observed trajectory and its synthetic
control prediction constructed using the weight rule `w excluded k`. -/
noncomputable def leaveOutResidual {N T : ℕ} (S : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (Y : Fin N → Fin T → ℝ) (w : Finset (Fin N) → Fin N → Fin N → ℝ)
    (excluded : Finset (Fin N)) (k : Fin N) : ℝ :=
  |S (Y k) (scPredict Y (w excluded k))|

/-- Definitional unfolding of `leaveOutResidual`. -/
theorem leaveOutResidual_def {N T : ℕ} (S : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (Y : Fin N → Fin T → ℝ) (w : Finset (Fin N) → Fin N → Fin N → ℝ)
    (excluded : Finset (Fin N)) (k : Fin N) :
    leaveOutResidual S Y w excluded k = |S (Y k) (scPredict Y (w excluded k))| :=
  rfl

/-- Leave-out residuals are non-negative. -/
theorem leaveOutResidual_nonneg {N T : ℕ} (S : (Fin T → ℝ) → (Fin T → ℝ) → ℝ)
    (Y : Fin N → Fin T → ℝ) (w : Finset (Fin N) → Fin N → Fin N → ℝ)
    (excluded : Finset (Fin N)) (k : Fin N) :
    0 ≤ leaveOutResidual S Y w excluded k :=
  abs_nonneg _

/-! ### Exact and Approximate Placebo $p$-Values -/

/-- Exact placebo $p$-value $p_{\mathrm{exact\text{-}placebo}}(I) =
N^{-1} \sum_{i=1}^N \mathbf{1}\{R_I \le R_i\}$ for treated unit $I$ given unit summary
statistics $R$. -/
noncomputable def exactPlaceboPValue {N : ℕ} (R : Fin N → ℝ) (I : Fin N) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `exactPlaceboPValue`. -/
theorem exactPlaceboPValue_def {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    exactPlaceboPValue R I =
      ((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) / (N : ℝ) :=
  rfl

/-- The exact placebo $p$-value is at least $1 / N$ since unit $I$ always satisfies
$R_I \le R_I$. -/
theorem one_div_le_exactPlaceboPValue {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    1 / (N : ℝ) ≤ exactPlaceboPValue R I := by
  rw [exactPlaceboPValue_def]
  have hmem : I ∈ Finset.univ.filter (fun i : Fin N ↦ R I ≤ R i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ I, le_rfl⟩
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨I, hmem⟩
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg N)

/-- The exact placebo $p$-value is at most $1$. -/
theorem exactPlaceboPValue_le_one {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    exactPlaceboPValue R I ≤ 1 := by
  rw [exactPlaceboPValue_def]
  have hcard : ((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun i : Fin N ↦ R I ≤ R i)).trans_eq
      (by simp)
  exact div_le_one_of_le₀ hcard (Nat.cast_nonneg N)

/-- Approximate (inexact) placebo $p$-value $p_{\mathrm{app\text{-}placebo}}(I) =
N^{-1} \sum_{i \neq I} \mathbf{1}\{R_I \le R_i\}$ excluding the treated unit $I$ from the
comparison set. -/
noncomputable def approxPlaceboPValue {N : ℕ} (R : Fin N → ℝ) (I : Fin N) : ℝ :=
  (((Finset.univ.erase I).filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `approxPlaceboPValue`. -/
theorem approxPlaceboPValue_def {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    approxPlaceboPValue R I =
      (((Finset.univ.erase I).filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) / (N : ℝ) :=
  rfl

/-- The approximate placebo $p$-value is non-negative. -/
theorem approxPlaceboPValue_nonneg {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    0 ≤ approxPlaceboPValue R I :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)

/-- The approximate placebo $p$-value equals the exact placebo $p$-value minus $1 / N$. -/
theorem approxPlaceboPValue_eq_sub {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    approxPlaceboPValue R I = exactPlaceboPValue R I - 1 / (N : ℝ) := by
  rw [approxPlaceboPValue_def, exactPlaceboPValue_def, ← sub_div, Finset.filter_erase]
  have hmem : I ∈ Finset.univ.filter (fun i : Fin N ↦ R I ≤ R i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ I, le_rfl⟩
  have hcard := Finset.card_erase_add_one hmem
  have hcast :
      (((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).erase I).card : ℝ) =
        ((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) - 1 := by
    have : (((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).erase I).card : ℝ) + 1 =
        ((Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hcast]

/-- Rejection probability
$\mathbb{P}(p(I) \le \alpha) = N^{-1} \sum_{I=1}^N \mathbf{1}\{p(I) \le \alpha\}$ under uniform
treatment assignment $I \sim \mathrm{Unif}(\{1, \ldots, N\})$. -/
noncomputable def uniformRejectProb {N : ℕ} (p : Fin N → ℝ) (α : ℝ) : ℝ :=
  ((Finset.univ.filter fun I : Fin N ↦ p I ≤ α).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `uniformRejectProb`. -/
theorem uniformRejectProb_def {N : ℕ} (p : Fin N → ℝ) (α : ℝ) :
    uniformRejectProb p α =
      ((Finset.univ.filter fun I : Fin N ↦ p I ≤ α).card : ℝ) / (N : ℝ) :=
  rfl

/-- The uniform rejection probability is non-negative. -/
theorem uniformRejectProb_nonneg {N : ℕ} (p : Fin N → ℝ) (α : ℝ) :
    0 ≤ uniformRejectProb p α :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)

/-- The uniform rejection probability is at most $1$. -/
theorem uniformRejectProb_le_one {N : ℕ} (p : Fin N → ℝ) (α : ℝ) :
    uniformRejectProb p α ≤ 1 := by
  rw [uniformRejectProb_def]
  have hcard : ((Finset.univ.filter fun I : Fin N ↦ p I ≤ α).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun I : Fin N ↦ p I ≤ α)).trans_eq
      (by simp)
  exact div_le_one_of_le₀ hcard (Nat.cast_nonneg N)

/-- The uniform rejection probability is monotone in the significance threshold $\alpha$. -/
theorem uniformRejectProb_mono {N : ℕ} (p : Fin N → ℝ) {α β : ℝ} (h : α ≤ β) :
    uniformRejectProb p α ≤ uniformRejectProb p β := by
  rw [uniformRejectProb_def, uniformRejectProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  refine Nat.cast_le.mpr (Finset.card_le_card fun I hI ↦ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ I, (Finset.mem_filter.mp hI).2.trans h⟩

private noncomputable def placeboRank {N : ℕ} (R : Fin N → ℝ) (I : Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ R I ≤ R i).card

private lemma one_le_placeboRank {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    1 ≤ placeboRank R I :=
  Finset.card_pos.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, le_rfl⟩⟩

private lemma placeboRank_le {N : ℕ} (R : Fin N → ℝ) (I : Fin N) :
    placeboRank R I ≤ N :=
  (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

private lemma card_filter_placeboRank_le_universal {N : ℕ} (R : Fin N → ℝ) (k : ℕ) :
    (Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ k).card ≤ k := by
  set S := Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ k
  rcases S.eq_empty_or_nonempty with hEmpty | hNonempty
  · simp [hEmpty]
  · obtain ⟨I₀, hI₀S, hmin⟩ := S.exists_min_image R hNonempty
    have hsub : S ⊆ Finset.univ.filter fun i : Fin N ↦ R I₀ ≤ R i := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmin i hi⟩
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hI₀S).2

private lemma placeboRank_lt_of_lt {N : ℕ} {R : Fin N → ℝ} {I₁ I₂ : Fin N}
    (h : R I₁ < R I₂) :
    placeboRank R I₂ < placeboRank R I₁ := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, h.le.trans hi.2⟩
  · intro hsub
    have hmem : I₁ ∈ Finset.univ.filter fun i : Fin N ↦ R I₁ ≤ R i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ I₁, le_rfl⟩
    have hmem2 := Finset.mem_filter.mp (hsub hmem)
    exact not_le_of_gt h hmem2.2

private lemma placeboRank_injective {N : ℕ} {R : Fin N → ℝ} (hR : Function.Injective R) :
    Function.Injective (placeboRank R) := by
  intro I₁ I₂ hEq
  by_contra hne
  have hRne : R I₁ ≠ R I₂ := fun h ↦ hne (hR h)
  rcases lt_or_gt_of_ne hRne with hlt | hgt
  · exact ne_of_gt (placeboRank_lt_of_lt hlt) hEq
  · exact ne_of_lt (placeboRank_lt_of_lt hgt) hEq

private lemma image_placeboRank {N : ℕ} {R : Fin N → ℝ} (hR : Function.Injective R) :
    Finset.univ.image (placeboRank R) = Finset.Icc 1 N := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨I, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨one_le_placeboRank R I, placeboRank_le R I⟩
  · rw [Finset.card_image_of_injective _ (placeboRank_injective hR), Finset.card_univ,
      Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_filter_placeboRank_eq_of_injective {N : ℕ} {R : Fin N → ℝ}
    (hR : Function.Injective R) {k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ k).card = k := by
  have himg :
      ((Finset.univ.image (placeboRank R)).filter fun m ↦ m ≤ k).card =
        (Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ k).card := by
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (placeboRank_injective hR)]
  rw [← himg, image_placeboRank hR]
  have hIcc : (Finset.Icc 1 N).filter (fun m ↦ m ≤ k) = Finset.Icc 1 k := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, _⟩, hmk⟩ ↦ ⟨h1, hmk⟩, fun ⟨h1, hmk⟩ ↦ ⟨⟨h1, hmk.trans hk⟩, hmk⟩⟩
  rw [hIcc, Nat.card_Icc, Nat.add_sub_cancel]

/-- Finite-sample Type-I error bound for the exact placebo $p$-value under uniform assignment:
for any summary statistics $R$ (even with ties) and level $\alpha \ge 0$,
$\mathbb{P}(p_{\mathrm{exact\text{-}placebo}}(I) \le \alpha) \le \lfloor N\alpha \rfloor / N$. -/
theorem uniformRejectProb_exactPlaceboPValue_le {N : ℕ} (R : Fin N → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    uniformRejectProb (exactPlaceboPValue R) α ≤ (⌊(N : ℝ) * α⌋₊ : ℝ) / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [uniformRejectProb]
  · rw [uniformRejectProb_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hfilter :
        (Finset.univ.filter fun I : Fin N ↦ exactPlaceboPValue R I ≤ α) =
          (Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ ⌊(N : ℝ) * α⌋₊) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [exactPlaceboPValue_def, div_le_iff₀ hNpos, mul_comm α (N : ℝ),
        ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg N) hα)]
      rfl
    rw [hfilter]
    exact_mod_cast card_filter_placeboRank_le_universal R ⌊(N : ℝ) * α⌋₊

/-- Finite-sample validity of the exact placebo $p$-value under uniform assignment:
$\mathbb{P}(p_{\mathrm{exact\text{-}placebo}}(I) \le \alpha) \le \alpha$ for all $\alpha \ge 0$. -/
theorem uniformRejectProb_exactPlaceboPValue_le_self {N : ℕ} (R : Fin N → ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    uniformRejectProb (exactPlaceboPValue R) α ≤ α := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [uniformRejectProb, hα]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    refine (uniformRejectProb_exactPlaceboPValue_le R hα).trans ?_
    rw [div_le_iff₀ hNpos, mul_comm α (N : ℝ)]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hα)

/-- When the summary statistics $R_1, \ldots, R_N$ are distinct and $\alpha \in [0, 1)$, the
uniform rejection probability of the exact placebo $p$-value is exactly
$\lfloor N\alpha \rfloor / N$. -/
theorem uniformRejectProb_exactPlaceboPValue_eq_of_injective {N : ℕ} {R : Fin N → ℝ}
    (hR : Function.Injective R) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    uniformRejectProb (exactPlaceboPValue R) α = (⌊(N : ℝ) * α⌋₊ : ℝ) / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [uniformRejectProb]
  · rw [uniformRejectProb_def]
    congr 1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hfilter :
        (Finset.univ.filter fun I : Fin N ↦ exactPlaceboPValue R I ≤ α) =
          (Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ ⌊(N : ℝ) * α⌋₊) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [exactPlaceboPValue_def, div_le_iff₀ hNpos, mul_comm α (N : ℝ),
        ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg N) hα0)]
      rfl
    have hk : ⌊(N : ℝ) * α⌋₊ ≤ N := by
      exact Nat.floor_le_of_le (by nlinarith)
    rw [hfilter, card_filter_placeboRank_eq_of_injective hR hk]

/-- In the small-sample regime $\alpha < 1 / N$, the exact placebo test never rejects and has
zero rejection probability under uniform assignment. -/
theorem uniformRejectProb_exactPlaceboPValue_eq_zero_of_lt {N : ℕ} (R : Fin N → ℝ) {α : ℝ}
    (hα : α < 1 / (N : ℝ)) :
    uniformRejectProb (exactPlaceboPValue R) α = 0 := by
  rw [uniformRejectProb_def]
  have hempty : (Finset.univ.filter fun I : Fin N ↦ exactPlaceboPValue R I ≤ α) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro I _
    exact not_le_of_gt (hα.trans_le (one_div_le_exactPlaceboPValue R I))
  simp [hempty]

/-- When the summary statistics $R_1, \ldots, R_N$ are distinct and
$\lfloor N\alpha \rfloor + 1 \le N$, the uniform rejection probability of the approximate
placebo $p$-value is $(\lfloor N\alpha \rfloor + 1) / N$. -/
theorem uniformRejectProb_approxPlaceboPValue_eq_of_injective {N : ℕ} {R : Fin N → ℝ}
    (hR : Function.Injective R) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : (⌊(N : ℝ) * α⌋₊ : ℝ) + 1 ≤ N) :
    uniformRejectProb (approxPlaceboPValue R) α = ((⌊(N : ℝ) * α⌋₊ : ℝ) + 1) / (N : ℝ) := by
  have hk : ⌊(N : ℝ) * α⌋₊ + 1 ≤ N := by exact_mod_cast hα1
  have hN : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [uniformRejectProb_def]
  have hfilter :
      (Finset.univ.filter fun I : Fin N ↦ approxPlaceboPValue R I ≤ α) =
        (Finset.univ.filter fun I : Fin N ↦ placeboRank R I ≤ ⌊(N : ℝ) * α⌋₊ + 1) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [approxPlaceboPValue_eq_sub, exactPlaceboPValue_def, ← sub_div, div_le_iff₀ hNpos]
    have h1 : 1 ≤ placeboRank R I := one_le_placeboRank R I
    have hsub :
        (placeboRank R I : ℝ) - 1 ≤ α * (N : ℝ) ↔
          ((placeboRank R I - 1 : ℕ) : ℝ) ≤ (N : ℝ) * α := by
      rw [Nat.cast_sub h1, Nat.cast_one, mul_comm]
    change (placeboRank R I : ℝ) - 1 ≤ α * (N : ℝ) ↔ placeboRank R I ≤ ⌊(N : ℝ) * α⌋₊ + 1
    rw [hsub, ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg N) hα0)]
    omega
  rw [hfilter, card_filter_placeboRank_eq_of_injective hR hk]
  push_cast
  rfl

/-! ### Impossibility of Power for Conditionally Valid Non-Randomized $p$-Values -/

/-- A non-randomized panel $p$-value `p : Fin N → (Fin N → Fin T → ℝ) → ℝ` is conditionally
valid at level $\alpha$ under uniform treatment assignment if for every fixed control potential
outcomes panel `D`, its conditional Type-I error under the sharp null is at most $\alpha$. -/
def IsConditionallyValidPValue {N T : ℕ} (p : Fin N → (Fin N → Fin T → ℝ) → ℝ) (α : ℝ) :
    Prop :=
  ∀ D : Fin N → Fin T → ℝ, uniformRejectProb (fun I ↦ p I D) α ≤ α

/-- Definitional characterization of `IsConditionallyValidPValue`. -/
theorem isConditionallyValidPValue_def {N T : ℕ}
    (p : Fin N → (Fin N → Fin T → ℝ) → ℝ) (α : ℝ) :
    IsConditionallyValidPValue p α ↔
      ∀ D : Fin N → Fin T → ℝ, uniformRejectProb (fun I ↦ p I D) α ≤ α :=
  Iff.rfl

@[simp]
theorem isConditionallyValidPValue_iff {N T : ℕ}
    (p : Fin N → (Fin N → Fin T → ℝ) → ℝ) (α : ℝ) :
    IsConditionallyValidPValue p α ↔
      ∀ D : Fin N → Fin T → ℝ, uniformRejectProb (fun I ↦ p I D) α ≤ α :=
  Iff.rfl

/-- If $0 < N$ and $\alpha < 1 / N$, any conditionally valid non-randomized $p$-value satisfies
$p(i, \mathcal{D}) > \alpha$ for every unit $i$ and every panel dataset $\mathcal{D}$. -/
theorem not_le_of_isConditionallyValidPValue {N T : ℕ}
    {p : Fin N → (Fin N → Fin T → ℝ) → ℝ} {α : ℝ}
    (hN : 0 < N) (hα : α < 1 / (N : ℝ)) (hp : IsConditionallyValidPValue p α)
    (D : Fin N → Fin T → ℝ) (i : Fin N) :
    ¬ p i D ≤ α := by
  intro hle
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmem : i ∈ Finset.univ.filter (fun I : Fin N ↦ p I D ≤ α) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun I : Fin N ↦ p I D ≤ α).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩
  have hdiv : 1 / (N : ℝ) ≤ uniformRejectProb (fun I ↦ p I D) α :=
    div_le_div_of_nonneg_right hcard hNpos.le
  exact not_lt_of_ge (hdiv.trans (hp D)) hα

/-- When $0 < N$ and $\alpha < 1 / N$, any conditionally finite-sample-valid non-randomized
$p$-value has zero conditional power under uniform treatment assignment against any additive
post-treatment alternative $\tau_{i,t} = \theta_t$. -/
theorem no_power_of_isConditionallyValidPValue {N T : ℕ}
    {p : Fin N → (Fin N → Fin T → ℝ) → ℝ} {α : ℝ}
    (hN : 0 < N) (hα : α < 1 / (N : ℝ)) (hp : IsConditionallyValidPValue p α)
    (y0 : Fin N → Fin T → ℝ) (T₀ : ℕ) (θ : Fin T → ℝ) :
    uniformRejectProb (fun I ↦ p I (shiftedPanel y0 T₀ I θ)) α = 0 := by
  rw [uniformRejectProb_def]
  have hempty :
      (Finset.univ.filter fun I : Fin N ↦ p I (shiftedPanel y0 T₀ I θ) ≤ α) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro I _
    exact not_le_of_isConditionallyValidPValue hN hα hp (shiftedPanel y0 T₀ I θ) I
  simp [hempty]

/-! ### Core Leave-Two-Out Definitions and Tournament Packing Bounds -/

/-- Leave-Two-Out reference residual
$R_{i,j,I}^{\mathrm{LTO}} = \max(R_{\{i,j,I\}; i}, R_{\{i,j,I\}; j})$ for control pair $(i, j)$
and treated unit $I$. -/
def ltoResidual {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (i j I : Fin N) : ℝ :=
  max (R {i, j, I} i) (R {i, j, I} j)

/-- Definitional unfolding of `ltoResidual`. -/
theorem ltoResidual_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (i j I : Fin N) :
    ltoResidual R i j I = max (R {i, j, I} i) (R {i, j, I} j) :=
  rfl

private lemma pair_insert_comm {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- `ltoResidual` is symmetric in the two control indices $i$ and $j$. -/
theorem ltoResidual_comm {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (i j I : Fin N) :
    ltoResidual R i j I = ltoResidual R j i I := by
  rw [ltoResidual_def, ltoResidual_def, pair_insert_comm i j I, max_comm]

/-- The 3-way Leave-Two-Out tournament win relation $k \succ i, j$, holding when unit $k$'s
leave-out residual $R_{\{i,j,k\}; k}$ strictly exceeds both $R_{\{i,j,k\}; i}$ and
$R_{\{i,j,k\}; j}$. -/
def ltoWins {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (k i j : Fin N) : Prop :=
  ltoResidual R i j k < R {i, j, k} k

/-- Definitional characterization of `ltoWins`. -/
theorem ltoWins_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (k i j : Fin N) :
    ltoWins R k i j ↔ ltoResidual R i j k < R {i, j, k} k :=
  Iff.rfl

@[simp]
theorem ltoWins_iff {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (k i j : Fin N) :
    ltoWins R k i j ↔ max (R {i, j, k} i) (R {i, j, k} j) < R {i, j, k} k :=
  Iff.rfl

/-- The win relation $k \succ i, j$ is symmetric in the opponent indices $i$ and $j$. -/
theorem ltoWins_comm {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (k i j : Fin N) :
    ltoWins R k i j ↔ ltoWins R k j i := by
  rw [ltoWins_def, ltoWins_def, ltoResidual_comm, pair_insert_comm i j k]

/-- Two units $k$ and $i$ cannot both strictly win the 3-way match on $\{i, j, k\}$. -/
theorem not_ltoWins_and_ltoWins_swap {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N) :
    ¬ (ltoWins R k i j ∧ ltoWins R i k j) := by
  rintro ⟨hk, hi⟩
  rw [ltoWins_iff, max_lt_iff] at hk hi
  have hset : ({k, j, i} : Finset (Fin N)) = {i, j, k} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset] at hi
  exact lt_asymm hk.1 hi.1

/-- Decidability of `ltoWins R k i j` from a decidable predicate on triples. -/
instance instDecidableLtoWins {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    [h : DecidablePred (fun x : Fin N × Fin N × Fin N ↦ ltoWins R x.1 x.2.1 x.2.2)]
    (k i j : Fin N) : Decidable (ltoWins R k i j) :=
  h (k, i, j)

/-- Pairwise tournament packing bound
$\mathbb{I}(k \succ i, j) + \mathbb{I}(i \succ k, j) \le 1$. -/
theorem ltoWins_ind_add_swap_le_one {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N)
    [DecidablePred (fun x : Fin N × Fin N × Fin N ↦ ltoWins R x.1 x.2.1 x.2.2)] :
    (if ltoWins R k i j then (1 : ℝ) else 0) +
      (if ltoWins R i k j then 1 else 0) ≤ 1 := by
  have hnot := not_ltoWins_and_ltoWins_swap R k i j
  split_ifs with h1 h2
  · exact False.elim (hnot ⟨h1, h2⟩)
  · norm_num
  · norm_num
  · norm_num

/-- Cyclic 3-way tournament packing bound: in any triple comparison among $(i, j, k)$, at most
one unit strictly wins, so
$\mathbb{I}(k \succ i, j) + \mathbb{I}(i \succ j, k) + \mathbb{I}(j \succ k, i) \le 1$. -/
theorem ltoWins_ind_add_cyclic_le_one {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N)
    [DecidablePred (fun x : Fin N × Fin N × Fin N ↦ ltoWins R x.1 x.2.1 x.2.2)] :
    (if ltoWins R k i j then (1 : ℝ) else 0) +
      (if ltoWins R i j k then 1 else 0) +
      (if ltoWins R j k i then 1 else 0) ≤ 1 := by
  have h12 : ¬ (ltoWins R k i j ∧ ltoWins R i j k) := by
    rintro ⟨hk, hi⟩
    exact not_ltoWins_and_ltoWins_swap R k i j ⟨hk, (ltoWins_comm R i j k).mp hi⟩
  have h23 : ¬ (ltoWins R i j k ∧ ltoWins R j k i) := by
    rintro ⟨hi, hj⟩
    exact not_ltoWins_and_ltoWins_swap R i j k ⟨hi, (ltoWins_comm R j k i).mp hj⟩
  have h31 : ¬ (ltoWins R j k i ∧ ltoWins R k i j) := by
    rintro ⟨hj, hk⟩
    exact not_ltoWins_and_ltoWins_swap R j k i ⟨hj, (ltoWins_comm R k i j).mp hk⟩
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  · exact False.elim (h12 ⟨h1, h2⟩)
  · exact False.elim (h12 ⟨h1, h2⟩)
  · exact False.elim (h31 ⟨h3, h1⟩)
  · norm_num
  · exact False.elim (h23 ⟨h2, h3⟩)
  · norm_num
  · norm_num
  · norm_num

/-- The set of ordered pairs $(i, j)$ of distinct control units in $[N] \setminus \{I\}$. -/
def ltoPairs {N : ℕ} (I : Fin N) : Finset (Fin N × Fin N) :=
  ((Finset.univ.erase I) ×ˢ (Finset.univ.erase I)).filter fun p ↦ p.1 ≠ p.2

/-- Definitional unfolding of `ltoPairs`. -/
theorem ltoPairs_def {N : ℕ} (I : Fin N) :
    ltoPairs I = ((Finset.univ.erase I) ×ˢ (Finset.univ.erase I)).filter fun p ↦ p.1 ≠ p.2 :=
  rfl

@[simp]
theorem mem_ltoPairs_iff {N : ℕ} {I : Fin N} {p : Fin N × Fin N} :
    p ∈ ltoPairs I ↔ p.1 ≠ I ∧ p.2 ≠ I ∧ p.1 ≠ p.2 := by
  simp [ltoPairs, and_assoc]

/-- The number of ordered distinct control pairs in $[N] \setminus \{I\}$ is
$(N - 1)(N - 2)$. -/
theorem card_ltoPairs {N : ℕ} (I : Fin N) :
    (ltoPairs I).card = (N - 1) * (N - 2) := by
  have hoff : ltoPairs I = (Finset.univ.erase I).offDiag := by
    ext ⟨a, b⟩
    simp [ltoPairs, Finset.mem_offDiag, and_assoc]
  rw [hoff, Finset.offDiag_card]
  have hcard : (Finset.univ.erase I).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ I), Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← Nat.mul_sub_one, Nat.sub_sub]

/-- The naive Leave-Two-Out placebo $p$-value
$p_{\mathrm{naive\text{-}LTO}}(I) =
((N-1)(N-2))^{-1} \sum_{i, j \in [N] \setminus \{I\}, i \neq j} \mathbb{I}(I \not\succ i, j)$. -/
noncomputable def naiveLTOPValue {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) : ℝ := by
  classical
  exact (((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card : ℝ) /
    (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ))

/-- Decidability of `ltoWins R I p.1 p.2` from a decidable predicate on pairs. -/
instance instDecidableLtoWinsPair {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N)
    [h : DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)]
    (p : Fin N × Fin N) : Decidable (ltoWins R I p.1 p.2) :=
  h p

/-- Definitional unfolding of `naiveLTOPValue`. -/
theorem naiveLTOPValue_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N)
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)] :
    naiveLTOPValue R I =
      (((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card : ℝ) /
        (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) := by
  unfold naiveLTOPValue
  rw [Finset.filter_congr_decidable]

/-- The naive LTO $p$-value is non-negative. -/
theorem naiveLTOPValue_nonneg {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    0 ≤ naiveLTOPValue R I := by
  unfold naiveLTOPValue
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The naive LTO $p$-value is at most $1$. -/
theorem naiveLTOPValue_le_one {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N) :
    naiveLTOPValue R I ≤ 1 := by
  classical
  rw [naiveLTOPValue_def]
  have hcard :
      (((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card : ℝ) ≤
        (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) := by
    have hle : ((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card ≤ (N - 1) * (N - 2) :=
      (Finset.card_filter_le _ _).trans_eq (card_ltoPairs I)
    exact_mod_cast hle
  exact div_le_one_of_le₀ hcard
    (mul_nonneg (Nat.cast_nonneg (N - 1)) (Nat.cast_nonneg (N - 2)))

/-- For $N \ge 3$, the naive LTO $p$-value equals $1$ minus the normalized count of matches in
`ltoPairs I` won by unit $I$. -/
theorem naiveLTOPValue_eq_one_sub_wins {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) (I : Fin N)
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R I p.1 p.2)] :
    naiveLTOPValue R I =
      1 - (((ltoPairs I).filter fun p ↦ ltoWins R I p.1 p.2).card : ℝ) /
        (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) := by
  rw [naiveLTOPValue_def]
  have hsum :
      ((ltoPairs I).filter fun p ↦ ltoWins R I p.1 p.2).card +
        ((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card = (N - 1) * (N - 2) := by
    rw [Finset.card_filter_add_card_filter_not, card_ltoPairs]
  have hdenom : (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) ≠ 0 := by
    have h1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    have h2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
    exact mul_ne_zero h1.ne' h2.ne'
  have hcast :
      (((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card : ℝ) =
        (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) -
          (((ltoPairs I).filter fun p ↦ ltoWins R I p.1 p.2).card : ℝ) := by
    have : (((ltoPairs I).filter fun p ↦ ltoWins R I p.1 p.2).card : ℝ) +
        (((ltoPairs I).filter fun p ↦ ¬ ltoWins R I p.1 p.2).card : ℝ) =
        (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) := by
      exact_mod_cast hsum
    linarith
  rw [hcast, sub_div, div_self hdenom]

/-- The finite-sample Type-I error bound function
$f(N, \alpha) = \frac{1}{2}(3 - 3/N -
\sqrt{9(1 - 1/N)^2 - 12(-4/(3N^2) + 1/N + \alpha(1 - 1/N)(1 - 2/N))})$
for the naive Leave-Two-Out placebo test. -/
noncomputable def ltoErrorBoundFn (N : ℕ) (α : ℝ) : ℝ :=
  (3 - 3 / (N : ℝ) -
    Real.sqrt (9 * (1 - 1 / (N : ℝ)) ^ 2 -
      12 * (-4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
        α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))))) / 2

/-- Definitional unfolding of `ltoErrorBoundFn`. -/
theorem ltoErrorBoundFn_def (N : ℕ) (α : ℝ) :
    ltoErrorBoundFn N α =
      (3 - 3 / (N : ℝ) -
        Real.sqrt (9 * (1 - 1 / (N : ℝ)) ^ 2 -
          12 * (-4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
            α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))))) / 2 :=
  rfl

end Papers.arxiv_2401_07152.SyntheticControl
end
