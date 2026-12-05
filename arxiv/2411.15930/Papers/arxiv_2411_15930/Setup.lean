module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parameter-Dependent SDEs, Pathwise Sensitivity Equations, and Euler–Maruyama Interpolations

Formalizes the standing mathematical setup of Sections 1–3 (`SDE_analysis.tex:103-209, 333-346`)
of Michael B. Giles, *Strong convergence of path sensitivities* (`arXiv:2411.15930v1`):
1. Uniform time-grid step floor $\underline{s} = \lfloor s / h \rfloor h$ (`floorStep h s`) and its
   measurability, monotonicity, and step-size lag bounds $0 \le s - \underline{s} \le h$.
2. Uniform first- and second-order partial derivative bounds (`SensitivityCoeffBounds`,
   `SDE_analysis.tex:195-200`) for parameter-dependent drift $a(\theta, S)$ and diffusion
   $b(\theta, S)$, together with derived global Lipschitz and linear-growth bounds via the Mean
   Value Theorem.
3. Canonical predicates on `TauCeti.Probability.IsFilteredPreBrownianReal` for:
   * the scalar state SDE
     $\mathrm{d}S_t = a(\theta, S_t)\,\mathrm{d}t + b(\theta, S_t)\,\mathrm{d}W_t$
     (`IsStateSDE`, `SDE_analysis.tex:105`),
   * its continuous Euler–Maruyama interpolation $\widehat{S}_t$ (`IsEulerStateSDE`,
     `SDE_analysis.tex:126`) and exact grid agreement with
     `ProbabilityTheory.eulerMaruyamaGrid` (`SDE_analysis.tex:112`),
   * the first-order pathwise sensitivity SDE
     $\mathrm{d}\dot{S}_t = (\dot{a}_t + a'_t \dot{S}_t)\,\mathrm{d}t
       + (\dot{b}_t + b'_t \dot{S}_t)\,\mathrm{d}W_t$
     (`IsSensitivitySDE`, `SDE_analysis.tex:136-138, 204`), and
   * the continuous Euler–Maruyama sensitivity interpolation $\widehat{\dot{S}}_t$
     (`IsEulerSensitivitySDE`, `SDE_analysis.tex:341-342`) and grid recurrence
     (`SDE_analysis.tex:142-144`).
4. Joint intended-domain non-vacuity witness (`exists_nontrivial_sensitivity_setup`) on the
   nonlinear trigonometric SDE $a(\theta, S) = \sin(\theta)\sin(S)$,
   $b(\theta, S) = \sin(\theta)\cos(S)$ with $L_a = L_b = 1$.

## Main declarations

* `Papers.«arxiv-2411.15930».floorStep`, `floorStep_le`, `sub_floorStep_le`,
  `floorStep_natMul`, `floorStep_eq_of_mem_Ico`, `monotone_floorStep`, `measurable_floorStep`.
* `Papers.«arxiv-2411.15930».SensitivityCoeffBounds`, `SensitivityCoeffBounds.abs_a_sub_le`,
  `SensitivityCoeffBounds.abs_a'_sub_le`, `SensitivityCoeffBounds.abs_da_sub_le`,
  `SensitivityCoeffBounds.abs_b_sub_le`, `SensitivityCoeffBounds.abs_b'_sub_le`,
  `SensitivityCoeffBounds.abs_db_sub_le`.
* `Papers.«arxiv-2411.15930».IsStateSDE`, `Papers.«arxiv-2411.15930».IsEulerStateSDE`,
  `Papers.«arxiv-2411.15930».IsSensitivitySDE`, `Papers.«arxiv-2411.15930».IsEulerSensitivitySDE`.
* `Papers.«arxiv-2411.15930».isEulerStateSDE_natMul_ae_eq_eulerMaruyamaGrid`,
  `Papers.«arxiv-2411.15930».eulerSensitivityGrid`,
  `Papers.«arxiv-2411.15930».isEulerSensitivitySDE_natMul_ae_eq_grid`.
* `Papers.«arxiv-2411.15930».exists_nontrivial_sensitivity_setup`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 1 (`SDE_analysis.tex:105-145`): `floorStep`, `IsStateSDE`, `IsEulerStateSDE`,
    `isEulerStateSDE_natMul_ae_eq_eulerMaruyamaGrid`, `IsSensitivitySDE`,
    `eulerSensitivityGrid`.
  * Section 2 (`SDE_analysis.tex:190-209`): `SensitivityCoeffBounds`, `IsSensitivitySDE`.
  * Section 3 (`SDE_analysis.tex:333-346`): `IsEulerSensitivitySDE`,
    `isEulerSensitivitySDE_natMul_ae_eq_grid`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Uniform timestep floor $\underline{s} = \lfloor s / h \rfloor h$ -/

section TimeGridFloor

/-- Uniform grid floor $\underline{s} = \lfloor s / h \rfloor h$ (`SDE_analysis.tex:128, 344`).
Returns `0` when `h = 0`. -/
def floorStep (h s : ℝ≥0) : ℝ≥0 :=
  Nat.floor (s / h) • h

/-- Unapplied definition of `floorStep`. -/
lemma floorStep_def (h : ℝ≥0) : floorStep h = fun s ↦ Nat.floor (s / h) • h := rfl

/-- Pointwise evaluation of `floorStep`. -/
@[simp] theorem floorStep_apply (h s : ℝ≥0) : floorStep h s = Nat.floor (s / h) • h := rfl

/-- At `h = 0`, `floorStep 0 s = 0`. -/
theorem floorStep_zero_left (s : ℝ≥0) : floorStep 0 s = 0 := by simp [floorStep]

/-- At `s = 0`, `floorStep h 0 = 0`. -/
theorem floorStep_zero_right (h : ℝ≥0) : floorStep h 0 = 0 := by simp [floorStep]

/-- The rounded-down grid time satisfies $\underline{s} \le s$. -/
theorem floorStep_le (h s : ℝ≥0) : floorStep h s ≤ s := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hh_pos : 0 < h := pos_iff_ne_zero.mpr hh
    rw [floorStep_apply, nsmul_eq_mul, ← le_div_iff₀ hh_pos]
    exact Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ s / h)

/-- On a positive uniform timestep `0 < h`, the grid lag
$(s : \mathbb{R}) - (\underline{s} : \mathbb{R})$ satisfies $0 \le s - \underline{s} \le h$. -/
theorem sub_floorStep_le {h : ℝ≥0} (hh : 0 < h) (s : ℝ≥0) :
    (s : ℝ) - (floorStep h s : ℝ) ≤ (h : ℝ) := by
  have hlt : s / h < (Nat.floor (s / h) : ℝ≥0) + 1 := Nat.lt_floor_add_one (s / h)
  rw [div_lt_iff₀ hh, add_mul, one_mul, ← nsmul_eq_mul] at hlt
  have hle : (s : ℝ) ≤ (floorStep h s : ℝ) + (h : ℝ) := by
    exact_mod_cast hlt.le
  linarith

/-- Evaluating `floorStep h` at a grid point $n \cdot h$ ($0 < h$) returns $n \cdot h$. -/
theorem floorStep_natMul {h : ℝ≥0} (hh : 0 < h) (n : ℕ) :
    floorStep h (n • h) = n • h := by
  rw [floorStep_apply]
  congr 1
  rw [nsmul_eq_mul, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]

/-- On a half-open grid cell $[n \cdot h, (n + 1) \cdot h)$ ($0 < h$), `floorStep h u = n • h`. -/
theorem floorStep_eq_of_mem_Ico {h : ℝ≥0} (hh : 0 < h) {n : ℕ} {u : ℝ≥0}
    (hu : u ∈ Set.Ico (n • h) ((n + 1) • h)) :
    floorStep h u = n • h := by
  apply le_antisymm
  · have hlt_div : u / h < (n : ℝ≥0) + 1 := by
      rw [div_lt_iff₀ hh, add_mul, one_mul, ← nsmul_eq_mul, ← succ_nsmul]
      exact hu.2
    have hfl_le : Nat.floor (u / h) ≤ n := Nat.lt_succ_iff.mp
      ((Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ u / h)).mpr
        (by simpa [Nat.cast_add, Nat.cast_one] using hlt_div))
    rw [floorStep_apply, nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfl_le) (zero_le : (0 : ℝ≥0) ≤ h)
  · rw [floorStep_apply, nsmul_eq_mul, nsmul_eq_mul]
    have hfl_ge : n ≤ Nat.floor (u / h) :=
      (Nat.le_floor_iff (zero_le : (0 : ℝ≥0) ≤ u / h)).mpr
        (by rw [le_div_iff₀ hh, ← nsmul_eq_mul]; exact hu.1)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfl_ge) (zero_le : (0 : ℝ≥0) ≤ h)

/-- `floorStep h` is monotone in $s \in \mathbb{R}_{\ge 0}$. -/
theorem monotone_floorStep (h : ℝ≥0) : Monotone (floorStep h) := by
  intro s t hst
  rw [floorStep_apply, floorStep_apply, nsmul_eq_mul, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right hst (zero_le : (0 : ℝ≥0) ≤ h))))
    (zero_le : (0 : ℝ≥0) ≤ h)

/-- `floorStep h : ℝ≥0 → ℝ≥0` is Borel measurable. -/
theorem measurable_floorStep (h : ℝ≥0) : Measurable (floorStep h) :=
  (monotone_floorStep h).measurable

end TimeGridFloor

/-! ### Uniform first- and second-order derivative bounds (`SDE_analysis.tex:195-200`) -/

section CoefficientBounds

/-- Uniform existence and boundedness of all first- and second-order partial derivatives of the
drift $a(\theta, S)$ and diffusion $b(\theta, S)$ (`SDE_analysis.tex:190-200`):
$$\max\bigl\{|a'(\theta,S)|,\, |\dot{a}(\theta,S)|,\, |a''(\theta,S)|,\,
  |\dot{a}'(\theta,S)|,\, |\ddot{a}(\theta,S)|\bigr\} \le L_a,$$
$$\max\bigl\{|b'(\theta,S)|,\, |\dot{b}(\theta,S)|,\, |b''(\theta,S)|,\,
  |\dot{b}'(\theta,S)|,\, |\ddot{b}(\theta,S)|\bigr\} \le L_b.$$ -/
structure SensitivityCoeffBounds
    (a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ) (L_a L_b : ℝ) : Prop where
  /-- Nonnegativity of the drift derivative bound $L_a$. -/
  L_a_nonneg : 0 ≤ L_a
  /-- Nonnegativity of the diffusion derivative bound $L_b$. -/
  L_b_nonneg : 0 ≤ L_b
  /-- State partial derivative $a' = \partial a / \partial S$. -/
  hasDerivAt_a_state : ∀ θ S, HasDerivAt (a θ) (a' θ S) S
  /-- Parameter partial derivative $\dot{a} = \partial a / \partial \theta$. -/
  hasDerivAt_a_param : ∀ θ S, HasDerivAt (fun θ' ↦ a θ' S) (da θ S) θ
  /-- Second state partial derivative $a'' = \partial^2 a / \partial S^2$. -/
  hasDerivAt_a'_state : ∀ θ S, HasDerivAt (a' θ) (a'' θ S) S
  /-- Mixed partial derivative $\dot{a}' = \partial^2 a / \partial S \partial \theta$. -/
  hasDerivAt_da_state : ∀ θ S, HasDerivAt (da θ) (da' θ S) S
  /-- Second parameter partial derivative $\ddot{a} = \partial^2 a / \partial \theta^2$. -/
  hasDerivAt_da_param : ∀ θ S, HasDerivAt (fun θ' ↦ da θ' S) (dda θ S) θ
  /-- State partial derivative $b' = \partial b / \partial S$. -/
  hasDerivAt_b_state : ∀ θ S, HasDerivAt (b θ) (b' θ S) S
  /-- Parameter partial derivative $\dot{b} = \partial b / \partial \theta$. -/
  hasDerivAt_b_param : ∀ θ S, HasDerivAt (fun θ' ↦ b θ' S) (db θ S) θ
  /-- Second state partial derivative $b'' = \partial^2 b / \partial S^2$. -/
  hasDerivAt_b'_state : ∀ θ S, HasDerivAt (b' θ) (b'' θ S) S
  /-- Mixed partial derivative $\dot{b}' = \partial^2 b / \partial S \partial \theta$. -/
  hasDerivAt_db_state : ∀ θ S, HasDerivAt (db θ) (db' θ S) S
  /-- Second parameter partial derivative $\ddot{b} = \partial^2 b / \partial \theta^2$. -/
  hasDerivAt_db_param : ∀ θ S, HasDerivAt (fun θ' ↦ db θ' S) (ddb θ S) θ
  /-- Uniform bound on first and second partial derivatives of $a$ (`SDE_analysis.tex:196-197`). -/
  bound_a : ∀ θ S,
    max (max (max (max |a' θ S| |da θ S|) |a'' θ S|) |da' θ S|) |dda θ S| ≤ L_a
  /-- Uniform bound on first and second partial derivatives of $b$ (`SDE_analysis.tex:198-199`). -/
  bound_b : ∀ θ S,
    max (max (max (max |b' θ S| |db θ S|) |b'' θ S|) |db' θ S|) |ddb θ S| ≤ L_b

namespace SensitivityCoeffBounds

variable {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}

/-- Uniform bound $|a'(\theta, S)| \le L_a$. -/
theorem abs_a'_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |a' θ S| ≤ L_a :=
  (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans (h.bound_a θ S))))

/-- Uniform bound $|\dot{a}(\theta, S)| \le L_a$. -/
theorem abs_da_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |da θ S| ≤ L_a :=
  (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans (h.bound_a θ S))))

/-- Uniform bound $|a''(\theta, S)| \le L_a$. -/
theorem abs_a''_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |a'' θ S| ≤ L_a :=
  (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (h.bound_a θ S)))

/-- Uniform bound $|\dot{a}'(\theta, S)| \le L_a$. -/
theorem abs_da'_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |da' θ S| ≤ L_a :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (h.bound_a θ S))

/-- Uniform bound $|\ddot{a}(\theta, S)| \le L_a$. -/
theorem abs_dda_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |dda θ S| ≤ L_a :=
  (le_max_right _ _).trans (h.bound_a θ S)

/-- Uniform bound $|b'(\theta, S)| \le L_b$. -/
theorem abs_b'_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |b' θ S| ≤ L_b :=
  (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans (h.bound_b θ S))))

/-- Uniform bound $|\dot{b}(\theta, S)| \le L_b$. -/
theorem abs_db_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |db θ S| ≤ L_b :=
  (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans (h.bound_b θ S))))

/-- Uniform bound $|b''(\theta, S)| \le L_b$. -/
theorem abs_b''_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |b'' θ S| ≤ L_b :=
  (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (h.bound_b θ S)))

/-- Uniform bound $|\dot{b}'(\theta, S)| \le L_b$. -/
theorem abs_db'_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |db' θ S| ≤ L_b :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (h.bound_b θ S))

/-- Uniform bound $|\ddot{b}(\theta, S)| \le L_b$. -/
theorem abs_ddb_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ S : ℝ) : |ddb θ S| ≤ L_b :=
  (le_max_right _ _).trans (h.bound_b θ S)

private lemma abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hbound : ∀ x, |f' x| ≤ L) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  have hlip : LipschitzWith ⟨L, hL⟩ f :=
    lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hf z).differentiableAt) fun z ↦ by
      change ‖deriv f z‖ ≤ L
      rw [Real.norm_eq_abs, (hf z).deriv]
      exact hbound z
  exact (hlip.dist_le_mul x y).trans_eq (by rw [Real.dist_eq]; rfl)

/-- Global Lipschitz bound $|a(\theta, x) - a(\theta, y)| \le L_a |x - y|$. -/
theorem abs_a_sub_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x y : ℝ) : |a θ x - a θ y| ≤ L_a * |x - y| :=
  abs_sub_le_of_hasDerivAt_bound h.L_a_nonneg (h.hasDerivAt_a_state θ) (h.abs_a'_le θ) x y

/-- Global Lipschitz bound $|a'(\theta, x) - a'(\theta, y)| \le L_a |x - y|$. -/
theorem abs_a'_sub_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x y : ℝ) : |a' θ x - a' θ y| ≤ L_a * |x - y| :=
  abs_sub_le_of_hasDerivAt_bound h.L_a_nonneg (h.hasDerivAt_a'_state θ) (h.abs_a''_le θ) x y

/-- Global Lipschitz bound $|\dot{a}(\theta, x) - \dot{a}(\theta, y)| \le L_a |x - y|$. -/
theorem abs_da_sub_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x y : ℝ) : |da θ x - da θ y| ≤ L_a * |x - y| :=
  abs_sub_le_of_hasDerivAt_bound h.L_a_nonneg (h.hasDerivAt_da_state θ) (h.abs_da'_le θ) x y

/-- Global Lipschitz bound $|b(\theta, x) - b(\theta, y)| \le L_b |x - y|$. -/
theorem abs_b_sub_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x y : ℝ) : |b θ x - b θ y| ≤ L_b * |x - y| :=
  abs_sub_le_of_hasDerivAt_bound h.L_b_nonneg (h.hasDerivAt_b_state θ) (h.abs_b'_le θ) x y

/-- Global Lipschitz bound $|b'(\theta, x) - b'(\theta, y)| \le L_b |x - y|$. -/
theorem abs_b'_sub_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x y : ℝ) : |b' θ x - b' θ y| ≤ L_b * |x - y| :=
  abs_sub_le_of_hasDerivAt_bound h.L_b_nonneg (h.hasDerivAt_b'_state θ) (h.abs_b''_le θ) x y

/-- Global Lipschitz bound $|\dot{b}(\theta, x) - \dot{b}(\theta, y)| \le L_b |x - y|$. -/
theorem abs_db_sub_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x y : ℝ) : |db θ x - db θ y| ≤ L_b * |x - y| :=
  abs_sub_le_of_hasDerivAt_bound h.L_b_nonneg (h.hasDerivAt_db_state θ) (h.abs_db'_le θ) x y

/-- Linear growth bound $|a(\theta, x)| \le |a(\theta, 0)| + L_a |x|$. -/
theorem abs_a_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x : ℝ) : |a θ x| ≤ |a θ 0| + L_a * |x| := by
  have h1 := h.abs_a_sub_le θ x 0
  simp only [sub_zero] at h1
  linarith [abs_sub_abs_le_abs_sub (a θ x) (a θ 0)]

/-- Linear growth bound $|b(\theta, x)| \le |b(\theta, 0)| + L_b |x|$. -/
theorem abs_b_le (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ x : ℝ) : |b θ x| ≤ |b θ 0| + L_b * |x| := by
  have h1 := h.abs_b_sub_le θ x 0
  simp only [sub_zero] at h1
  linarith [abs_sub_abs_le_abs_sub (b θ x) (b θ 0)]

/-- Continuity of $x \mapsto a(\theta, x)$. -/
theorem continuous_a (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) : Continuous (a θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_a_state θ x).continuousAt

/-- Continuity of $x \mapsto a'(\theta, x)$. -/
theorem continuous_a' (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) : Continuous (a' θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_a'_state θ x).continuousAt

/-- Continuity of $x \mapsto \dot{a}(\theta, x)$. -/
theorem continuous_da (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) : Continuous (da θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_da_state θ x).continuousAt

/-- Continuity of $x \mapsto b(\theta, x)$. -/
theorem continuous_b (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) : Continuous (b θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_b_state θ x).continuousAt

/-- Continuity of $x \mapsto b'(\theta, x)$. -/
theorem continuous_b' (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) : Continuous (b' θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_b'_state θ x).continuousAt

/-- Continuity of $x \mapsto \dot{b}(\theta, x)$. -/
theorem continuous_db (h : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) : Continuous (db θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasDerivAt_db_state θ x).continuousAt

end SensitivityCoeffBounds

end CoefficientBounds

/-! ### State SDE, Euler–Maruyama interpolation, and sensitivity SDEs -/

section SDEProcesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Strong $L^2$ Brownian Itô process solution $S_t$ to the autonomous parameter-dependent SDE
$$S_t = S_0 + \int_0^t a(\theta, S_s)\,\mathrm{d}s + \int_0^t b(\theta, S_s)\,\mathrm{d}W_s$$
(`SDE_analysis.tex:105`). -/
def IsStateSDE (hW : IsFilteredPreBrownianReal ℱ W P) (a b : ℝ → ℝ → ℝ) (θ : ℝ)
    (S₀ : Ω → ℝ) (S : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW S₀ (fun t ω ↦ a θ (S t ω)) (fun t ω ↦ b θ (S t ω)) S

/-- Unfolding lemma for `IsStateSDE`. -/
@[simp] theorem isStateSDE_iff (hW : IsFilteredPreBrownianReal ℱ W P) (a b : ℝ → ℝ → ℝ) (θ : ℝ)
    (S₀ : Ω → ℝ) (S : ℝ≥0 → Ω → ℝ) :
    IsStateSDE hW a b θ S₀ S ↔
      IsBrownianItoProcess hW S₀ (fun t ω ↦ a θ (S t ω)) (fun t ω ↦ b θ (S t ω)) S := Iff.rfl

/-- Continuous Euler–Maruyama interpolation $\widehat{S}_t$ with uniform timestep $h$
(`SDE_analysis.tex:126`):
$$\widehat{S}_t = S_0 + \int_0^t a(\theta, \widehat{S}_{\underline{s}})\,\mathrm{d}s
  + \int_0^t b(\theta, \widehat{S}_{\underline{s}})\,\mathrm{d}W_s.$$ -/
def IsEulerStateSDE (hW : IsFilteredPreBrownianReal ℱ W P) (a b : ℝ → ℝ → ℝ) (θ : ℝ)
    (h : ℝ≥0) (S₀ : Ω → ℝ) (Shat : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW S₀
    (fun t ω ↦ a θ (Shat (floorStep h t) ω))
    (fun t ω ↦ b θ (Shat (floorStep h t) ω)) Shat

/-- Unfolding lemma for `IsEulerStateSDE`. -/
@[simp] theorem isEulerStateSDE_iff (hW : IsFilteredPreBrownianReal ℱ W P) (a b : ℝ → ℝ → ℝ)
    (θ : ℝ) (h : ℝ≥0) (S₀ : Ω → ℝ) (Shat : ℝ≥0 → Ω → ℝ) :
    IsEulerStateSDE hW a b θ h S₀ Shat ↔
      IsBrownianItoProcess hW S₀
        (fun t ω ↦ a θ (Shat (floorStep h t) ω))
        (fun t ω ↦ b θ (Shat (floorStep h t) ω)) Shat := Iff.rfl

/-- First-order pathwise sensitivity SDE solution $\dot{S}_t$
(`SDE_analysis.tex:136-138, 204, 250`):
$$\dot{S}_t = \dot{S}_0
  + \int_0^t \bigl(\dot{a}(\theta, S_s) + a'(\theta, S_s)\dot{S}_s\bigr)\,\mathrm{d}s
  + \int_0^t \bigl(\dot{b}(\theta, S_s) + b'(\theta, S_s)\dot{S}_s\bigr)\,\mathrm{d}W_s.$$ -/
def IsSensitivitySDE (hW : IsFilteredPreBrownianReal ℱ W P) (a' da b' db : ℝ → ℝ → ℝ) (θ : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (dS₀ : Ω → ℝ) (dS : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW dS₀
    (fun t ω ↦ da θ (S t ω) + a' θ (S t ω) * dS t ω)
    (fun t ω ↦ db θ (S t ω) + b' θ (S t ω) * dS t ω) dS

/-- Unfolding lemma for `IsSensitivitySDE`. -/
@[simp] theorem isSensitivitySDE_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' da b' db : ℝ → ℝ → ℝ) (θ : ℝ) (S : ℝ≥0 → Ω → ℝ) (dS₀ : Ω → ℝ) (dS : ℝ≥0 → Ω → ℝ) :
    IsSensitivitySDE hW a' da b' db θ S dS₀ dS ↔
      IsBrownianItoProcess hW dS₀
        (fun t ω ↦ da θ (S t ω) + a' θ (S t ω) * dS t ω)
        (fun t ω ↦ db θ (S t ω) + b' θ (S t ω) * dS t ω) dS := Iff.rfl

/-- Continuous Euler–Maruyama discretization $\widehat{\dot{S}}_t$ of the first-order sensitivity
SDE with uniform timestep $h$ (`SDE_analysis.tex:341-342`):
$$\widehat{\dot{S}}_t = \widehat{\dot{S}}_0
  + \int_0^t \bigl(\dot{a}(\theta, \widehat{S}_{\underline{s}})
      + a'(\theta, \widehat{S}_{\underline{s}})\widehat{\dot{S}}_{\underline{s}}\bigr)\,\mathrm{d}s
  + \int_0^t \bigl(\dot{b}(\theta, \widehat{S}_{\underline{s}})
      + b'(\theta, \widehat{S}_{\underline{s}})\widehat{\dot{S}}_{\underline{s}}\bigr)
      \,\mathrm{d}W_s.$$ -/
def IsEulerSensitivitySDE (hW : IsFilteredPreBrownianReal ℱ W P) (a' da b' db : ℝ → ℝ → ℝ)
    (θ : ℝ) (h : ℝ≥0) (Shat : ℝ≥0 → Ω → ℝ) (hdS₀ : Ω → ℝ) (hdS : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW hdS₀
    (fun t ω ↦ da θ (Shat (floorStep h t) ω) +
      a' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω)
    (fun t ω ↦ db θ (Shat (floorStep h t) ω) +
      b' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω) hdS

/-- Unfolding lemma for `IsEulerSensitivitySDE`. -/
@[simp] theorem isEulerSensitivitySDE_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' da b' db : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0) (Shat : ℝ≥0 → Ω → ℝ)
    (hdS₀ : Ω → ℝ) (hdS : ℝ≥0 → Ω → ℝ) :
    IsEulerSensitivitySDE hW a' da b' db θ h Shat hdS₀ hdS ↔
      IsBrownianItoProcess hW hdS₀
        (fun t ω ↦ da θ (Shat (floorStep h t) ω) +
          a' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω)
        (fun t ω ↦ db θ (Shat (floorStep h t) ω) +
          b' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω) hdS := Iff.rfl

/-- Discrete Euler–Maruyama sensitivity grid sequence (`SDE_analysis.tex:142-144`):
$$\widehat{\dot{S}}_{(n+1)h} = \widehat{\dot{S}}_{nh}
  + \bigl(\dot{a}(\theta, \widehat{S}_{nh})
      + a'(\theta, \widehat{S}_{nh})\widehat{\dot{S}}_{nh}\bigr) h
  + \bigl(\dot{b}(\theta, \widehat{S}_{nh})
      + b'(\theta, \widehat{S}_{nh})\widehat{\dot{S}}_{nh}\bigr)
    (W_{(n+1)h} - W_{nh}).$$ -/
def eulerSensitivityGrid (a' da b' db : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (Sgrid : ℕ → Ω → ℝ) (hdS₀ : Ω → ℝ) : ℕ → Ω → ℝ :=
  Nat.rec hdS₀ fun n X ω ↦
    X ω + (da θ (Sgrid n ω) + a' θ (Sgrid n ω) * X ω) * (h : ℝ) +
      (db θ (Sgrid n ω) + b' θ (Sgrid n ω) * X ω) * (W ((n + 1) • h) ω - W (n • h) ω)

/-- Initial grid value of `eulerSensitivityGrid`. -/
@[simp] theorem eulerSensitivityGrid_zero (a' da b' db : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (Sgrid : ℕ → Ω → ℝ) (hdS₀ : Ω → ℝ) :
    eulerSensitivityGrid a' da b' db θ h W Sgrid hdS₀ 0 = hdS₀ := rfl

/-- One-step update of `eulerSensitivityGrid` (`SDE_analysis.tex:142-144`). -/
@[simp] theorem eulerSensitivityGrid_succ (a' da b' db : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) (Sgrid : ℕ → Ω → ℝ) (hdS₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    eulerSensitivityGrid a' da b' db θ h W Sgrid hdS₀ (n + 1) ω =
      eulerSensitivityGrid a' da b' db θ h W Sgrid hdS₀ n ω +
        (da θ (Sgrid n ω) + a' θ (Sgrid n ω) *
          eulerSensitivityGrid a' da b' db θ h W Sgrid hdS₀ n ω) * (h : ℝ) +
        (db θ (Sgrid n ω) + b' θ (Sgrid n ω) *
          eulerSensitivityGrid a' da b' db θ h W Sgrid hdS₀ n ω) *
          (W ((n + 1) • h) ω - W (n • h) ω) := rfl

private lemma isFiniteMeasure_timeMeasure (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := ⟨by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  exact (measure_mono (Set.subset_univ _)).trans_lt (by simp)⟩

private lemma timeMeasure_singleton_eq_zero (T x : ℝ≥0) : timeMeasure T {x} = 0 := by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
    Measure.restrict_apply
      (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_singleton x))]
  exact measure_mono_null Set.inter_subset_left (by simp)

private lemma timeMeasure_gridPts_eq_zero {h : ℝ≥0} (hh : 0 < h) (n : ℕ) :
    timeMeasure ((n + 1) • h) (⋃ k ∈ Finset.range (n + 2), {k • h}) = 0 := by
  rw [measure_biUnion_finset]
  · exact Finset.sum_eq_zero fun k _ ↦ timeMeasure_singleton_eq_zero _ _
  · intro i _ j _ hij
    refine disjoint_singleton.mpr fun heq ↦ hij ?_
    rw [nsmul_eq_mul, nsmul_eq_mul] at heq
    exact Nat.cast_injective (mul_right_cancel₀ hh.ne' heq)
  · exact fun _ _ ↦ measurableSet_singleton _

private lemma simpleHolding_natMul_eq_of_notMem_grid {h : ℝ≥0} (hh : 0 < h) (n : ℕ)
    (c : ℕ → Ω → ℝ) (F : ℝ≥0 → Ω → ℝ) (hF : ∀ k ≤ n, F (k • h) = c k)
    {u : ℝ≥0} (hu_le : u ≤ (n + 1) • h)
    (hu_not_grid : u ∉ ⋃ k ∈ Finset.range (n + 2), {k • h}) (ω : Ω) :
    simpleHolding (fun k ↦ k • h) (n + 1) c u ω = F (floorStep h u) ω := by
  let τ : ℕ → ℝ≥0 := fun k ↦ k • h
  have hτ : MonotoneOn τ (Set.Iic (n + 1)) := fun _ _ _ _ hij ↦ by
    dsimp [τ]; rw [nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (zero_le : (0 : ℝ≥0) ≤ h)
  have hlt_div : u / h < (n : ℝ≥0) + 1 := by
    rw [div_lt_iff₀ hh, add_mul, one_mul, ← nsmul_eq_mul, ← succ_nsmul]
    refine lt_of_le_of_ne hu_le fun heq ↦ hu_not_grid ?_
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))) ?_
    simp only [Set.mem_singleton_iff]
    exact heq
  let k := Nat.floor (u / h)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp
    ((Nat.floor_lt (zero_le : (0 : ℝ≥0) ≤ u / h)).mpr
      (by simpa [Nat.cast_add, Nat.cast_one] using hlt_div))
  have hk_gt : k • h < u := by
    refine lt_of_le_of_ne ?_ fun heq ↦ hu_not_grid ?_
    · rw [nsmul_eq_mul, ← le_div_iff₀ hh]
      exact Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ u / h)
    · refine Set.mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le hk_le))) ?_
      simp only [Set.mem_singleton_iff]
      exact heq.symm
  have hk_lt_succ : u < (k + 1) • h := by
    rw [succ_nsmul, nsmul_eq_mul, ← add_one_mul, ← div_lt_iff₀ hh]
    exact Nat.lt_floor_add_one (u / h)
  rw [simpleHolding_of_mem_Ioc hτ (Nat.lt_succ_of_le hk_le) ⟨hk_gt, hk_lt_succ.le⟩,
    floorStep_eq_of_mem_Ico hh ⟨hk_gt.le, hk_lt_succ⟩, hF k hk_le]

private lemma simpleHolding_natMul_ae_eq [IsProbabilityMeasure P] {h : ℝ≥0} (hh : 0 < h) (n : ℕ)
    (c : ℕ → Ω → ℝ) (F : ℝ≥0 → Ω → ℝ) (hF : ∀ k ≤ n, F (k • h) = c k) :
    Function.uncurry (simpleHolding (fun k ↦ k • h) (n + 1) c) =ᵐ[
      (timeMeasure ((n + 1) • h)).prod P]
      Function.uncurry (fun t ω ↦ F (floorStep h t) ω) := by
  let gridPts : Set ℝ≥0 := ⋃ k ∈ Finset.range (n + 2), {k • h}
  have hprod_null : ((timeMeasure ((n + 1) • h)).prod P) (gridPts ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_gridPts_eq_zero hh n, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hprod_null,
    Measure.quasiMeasurePreserving_fst.ae (by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc :
      ∀ᵐ u ∂(timeMeasure ((n + 1) • h)), u ∈ Set.Ioc 0 ((n + 1) • h))] with ⟨u, ω⟩ hnot hu_ioc
  exact simpleHolding_natMul_eq_of_notMem_grid hh n c F hF hu_ioc.2
    (fun hmem ↦ hnot ⟨hmem, trivial⟩) ω

private lemma simpleHolding_natMul_ae_eq_time {h : ℝ≥0} (hh : 0 < h) (n : ℕ)
    (c : ℕ → Ω → ℝ) (F : ℝ≥0 → Ω → ℝ) (hF : ∀ k ≤ n, F (k • h) = c k) (ω : Ω) :
    (fun u ↦ simpleHolding (fun k ↦ k • h) (n + 1) c u ω) =ᵐ[timeMeasure ((n + 1) • h)]
      fun u ↦ F (floorStep h u) ω := by
  filter_upwards [compl_mem_ae_iff.mpr (timeMeasure_gridPts_eq_zero hh n),
    (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc :
      ∀ᵐ u ∂(timeMeasure ((n + 1) • h)), u ∈ Set.Ioc 0 ((n + 1) • h))] with u hu_not hu_ioc
  exact simpleHolding_natMul_eq_of_notMem_grid hh n c F hF hu_ioc.2 hu_not ω

private lemma setIntegral_Ioc_natMul_const {h : ℝ≥0} (n : ℕ) (c : ℝ) :
    (∫ _ in Set.Ioc (n • h) ((n + 1) • h), c ∂(timeMeasure ((n + 1) • h))) = c * (h : ℝ) := by
  have hle : n • h ≤ (n + 1) • h := by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (zero_le : (0 : ℝ≥0) ≤ h)
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  rw [timeMeasure_def, Measure.real, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
    Measure.restrict_apply
      (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr
        measurableSet_Ioc)]
  have himg : NNReal.toReal '' Set.Ioc (n • h) ((n + 1) • h) =
      Set.Ioc ((n • h : ℝ≥0) : ℝ) (((n + 1) • h : ℝ≥0) : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨NNReal.coe_lt_coe.mpr hu1, NNReal.coe_le_coe.mpr hu2⟩
    · rintro ⟨hx1, hx2⟩
      have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ ((n • h : ℝ≥0) : ℝ)).trans hx1.le
      exact ⟨⟨x, hx0⟩, ⟨NNReal.coe_lt_coe.mp hx1, NNReal.coe_le_coe.mp hx2⟩, rfl⟩
  rw [himg, Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.mpr le_rfl)),
    Real.volume_Ioc, ENNReal.toReal_ofReal (by
      have hle_real : ((n • h : ℝ≥0) : ℝ) ≤ (((n + 1) • h : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hle
      linarith)]
  simp only [succ_nsmul, NNReal.coe_add]
  ring

private lemma integrable_simpleHolding_natMul {h : ℝ≥0} (m : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω)
    (T : ℝ≥0) :
    Integrable (fun u ↦ simpleHolding (fun k ↦ k • h) m c u ω) (timeMeasure T) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure T
  induction m with
  | zero =>
    simp [simpleHolding_def]
  | succ k ih =>
    have hsplit : (fun u ↦ simpleHolding (fun j ↦ j • h) (k + 1) c u ω) =
        fun u ↦ simpleHolding (fun j ↦ j • h) k c u ω +
          (Set.Ioc (k • h) ((k + 1) • h)).indicator (fun _ ↦ c k ω) u := by
      ext u; simp [simpleHolding_def, Finset.sum_range_succ]
    rw [hsplit]
    exact ih.add ((integrable_const (c k ω)).indicator measurableSet_Ioc)

private lemma integral_simpleHolding_natMul {h : ℝ≥0} (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) :
    (∫ u, simpleHolding (fun k ↦ k • h) n c u ω ∂(timeMeasure (n • h))) =
      ∑ k ∈ Finset.range n, c k ω * (h : ℝ) := by
  induction n with
  | zero =>
    simp [simpleHolding_def]
  | succ m ih =>
    have hsplit : (fun u ↦ simpleHolding (fun k ↦ k • h) (m + 1) c u ω) =
        fun u ↦ simpleHolding (fun k ↦ k • h) m c u ω +
          (Set.Ioc (m • h) ((m + 1) • h)).indicator (fun _ ↦ c m ω) u := by
      ext u; simp [simpleHolding_def, Finset.sum_range_succ]
    have hm_le : m • h ≤ (m + 1) • h := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) (zero_le : (0 : ℝ≥0) ≤ h)
    have : IsFiniteMeasure (timeMeasure ((m + 1) • h)) :=
      isFiniteMeasure_timeMeasure ((m + 1) • h)
    have hint1 : Integrable (fun u ↦ simpleHolding (fun k ↦ k • h) m c u ω)
        (timeMeasure ((m + 1) • h)) :=
      integrable_simpleHolding_natMul m c ω ((m + 1) • h)
    have hint2 : Integrable
        (fun u ↦ (Set.Ioc (m • h) ((m + 1) • h)).indicator (fun _ ↦ c m ω) u)
        (timeMeasure ((m + 1) • h)) :=
      (integrable_const (c m ω)).indicator measurableSet_Ioc
    have hrestrict : (timeMeasure ((m + 1) • h)).restrict (Set.Ioc 0 (m • h)) =
        timeMeasure (m • h) := by
      rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc zero_le hm_le), ← timeMeasure_def]
    have hterm1 : (∫ u, simpleHolding (fun k ↦ k • h) m c u ω ∂(timeMeasure ((m + 1) • h))) =
        ∫ u, simpleHolding (fun k ↦ k • h) m c u ω ∂(timeMeasure (m • h)) := by
      have hsupp : ∀ u ∉ Set.Ioc 0 (m • h), simpleHolding (fun k ↦ k • h) m c u ω = 0 := by
        intro u hu
        simp only [simpleHolding_def]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hk_le : (k + 1) • h ≤ m • h := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt) (zero_le : (0 : ℝ≥0) ≤ h)
        refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        have hmem' : u ∈ Set.Ioc (k • h) ((k + 1) • h) := hmem
        exact hu ⟨(by positivity : (0 : ℝ≥0) ≤ k • h).trans_lt hmem'.1, hmem'.2.trans hk_le⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, hrestrict]
    rw [hsplit, integral_add hint1 hint2, hterm1, ih, integral_indicator measurableSet_Ioc,
      setIntegral_Ioc_natMul_const m (c m ω), Finset.sum_range_succ]

private lemma piecewise_step_sde_natMul_ae_eq_sum (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {h : ℝ≥0} (hh : 0 < h)
    {X₀ : Ω → ℝ} {F G X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ (fun t ω ↦ F (floorStep h t) ω)
      (fun t ω ↦ G (floorStep h t) ω) X)
    (hG_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k • h)] (G (k • h)))
    (hG_lp : ∀ k : ℕ, MemLp (G (k • h)) 2 P) (m : ℕ) :
    X (m • h) =ᵐ[P] fun ω ↦
      X₀ ω + ∑ k ∈ Finset.range m, F (k • h) ω * (h : ℝ) +
        ∑ k ∈ Finset.range m, G (k • h) ω * (W ((k + 1) • h) ω - W (k • h) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, _, _, hG_bi, _, _, hX_eq⟩ := isBrownianItoProcess_iff.mp hX
  rcases m with _ | n
  · filter_upwards [hX_eq 0, hW.itoIntegral_zero_ae_eq hc hG_bi] with ω h0 hito0
    rw [zero_smul]
    have h0' : X 0 ω = X₀ ω + (∫ s, F (floorStep h s) ω ∂(timeMeasure 0)) +
        hW.itoIntegral (fun t ω ↦ G (floorStep h t) ω) 0 ω := h0
    have hito0' : hW.itoIntegral (fun t ω ↦ G (floorStep h t) ω) 0 ω = 0 := hito0
    rw [timeMeasure_zero, integral_zero_measure, hito0', add_zero, add_zero] at h0'
    simp [h0']
  · let τ : ℕ → ℝ≥0 := fun k ↦ k • h
    have hτ : MonotoneOn τ (Set.Iic (n + 1)) := fun _ _ _ _ hij ↦ by
      dsimp [τ]; rw [nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (zero_le : (0 : ℝ≥0) ≤ h)
    let cF : ℕ → Ω → ℝ := fun k ↦ F (k • h)
    let cG : ℕ → Ω → ℝ := fun k ↦ G (k • h)
    have hG_hold := hW.itoIntegral_simpleHolding_indist hc hτ
      (fun j _ ↦ hG_meas j) (fun j _ ↦ hG_lp j)
    have hG_bi_hold := brownianIntegrable_simpleHolding (τ := τ) (n := n + 1)
      (a := cG) (fun j _ ↦ hG_meas j) (fun j _ ↦ hG_lp j)
    have hae_G : hW.itoIntegral (fun t ω ↦ G (floorStep h t) ω) ((n + 1) • h) =ᵐ[P]
        simpleGains τ (n + 1) cG W ((n + 1) • h) := by
      have hsub := hW.itoIntegral_sub_indist hc hG_bi hG_bi_hold
      have hnorm0 : eLpNorm (hW.itoIntegral
          ((fun t ω ↦ G (floorStep h t) ω) - simpleHolding τ (n + 1) cG)
            ((n + 1) • h)) 2 P = 0 := by
        rw [hW.eLpNorm_itoIntegral_eq hc (hG_bi.sub hG_bi_hold) ((n + 1) • h)]
        have hae_diff : Function.uncurry
            ((fun t ω ↦ G (floorStep h t) ω) - simpleHolding τ (n + 1) cG) =ᵐ[
            (timeMeasure ((n + 1) • h)).prod P] 0 :=
          (simpleHolding_natMul_ae_eq hh n cG G (fun _ _ ↦ rfl)).mono fun ⟨u, ω⟩ hω ↦ by
            dsimp [τ]
            exact sub_eq_zero.mpr hω.symm
        rw [eLpNorm_congr_ae hae_diff, eLpNorm_zero]
      have hae_diff0 : hW.itoIntegral
          ((fun t ω ↦ G (floorStep h t) ω) - simpleHolding τ (n + 1) cG) ((n + 1) • h) =ᵐ[P] 0 :=
        (eLpNorm_eq_zero_iff two_ne_zero).mp hnorm0
      filter_upwards [hsub.ae_eq_eval ((n + 1) • h), hae_diff0,
        hG_hold.ae_eq_eval ((n + 1) • h)] with ω h1 h2 h3
      have h1' : hW.itoIntegral ((fun t ω ↦ G (floorStep h t) ω) - simpleHolding τ (n + 1) cG)
          ((n + 1) • h) ω =
        hW.itoIntegral (fun t ω ↦ G (floorStep h t) ω) ((n + 1) • h) ω -
          hW.itoIntegral (simpleHolding τ (n + 1) cG) ((n + 1) • h) ω := h1
      have h2' : hW.itoIntegral ((fun t ω ↦ G (floorStep h t) ω) - simpleHolding τ (n + 1) cG)
          ((n + 1) • h) ω = 0 := h2
      linarith [show hW.itoIntegral (simpleHolding τ (n + 1) cG) ((n + 1) • h) ω =
        simpleGains τ (n + 1) cG W ((n + 1) • h) ω from h3]
    filter_upwards [hX_eq ((n + 1) • h), hae_G] with ω h_succ hG_eq
    have hF_int_succ : (∫ s, F (floorStep h s) ω ∂(timeMeasure ((n + 1) • h))) =
        ∑ k ∈ Finset.range (n + 1), F (k • h) ω * (h : ℝ) := by
      rw [← integral_congr_ae (simpleHolding_natMul_ae_eq_time hh n cF F (fun _ _ ↦ rfl) ω)]
      exact integral_simpleHolding_natMul (n + 1) cF ω
    have hG_gains_succ : simpleGains τ (n + 1) cG W ((n + 1) • h) ω =
        ∑ k ∈ Finset.range (n + 1), G (k • h) ω * (W ((k + 1) • h) ω - W (k • h) ω) :=
      simpleGains_apply_eq_sum hτ (le_rfl : n + 1 ≤ n + 1) W ω
    rw [h_succ, hF_int_succ, hG_eq, hG_gains_succ]

/-- Exact grid agreement (`SDE_analysis.tex:112, 126`): at the uniform grid points $t_n = n h$
($0 < h$), the continuous Euler–Maruyama state interpolation $\widehat{S}_t$ agrees $P$-a.s.
with the canonical discrete `ProbabilityTheory.eulerMaruyamaGrid` recurrence. -/
theorem isEulerStateSDE_natMul_ae_eq_eulerMaruyamaGrid
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hb : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {h : ℝ≥0} (hh : 0 < h) {S₀ : Ω → ℝ} {Shat : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat) (n : ℕ) :
    Shat (n • h) =ᵐ[P]
      eulerMaruyamaGrid (a θ) (b θ) (fun k ↦ k • h) W S₀ n := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hShat' : IsBrownianItoProcess hW S₀
      (fun t ω ↦ a θ (Shat (floorStep h t) ω))
      (fun t ω ↦ b θ (Shat (floorStep h t) ω)) Shat :=
    (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  have hS_adap : StronglyAdapted ℱ Shat := hShat'.stronglyAdapted
  have hS_lp : ∀ t, MemLp (Shat t) 2 P := hShat'.memLp hc
  have hG_meas (k : ℕ) : StronglyMeasurable[ℱ (k • h)] (fun ω ↦ b θ (Shat (k • h) ω)) :=
    (hb.continuous_b θ).comp_stronglyMeasurable (hS_adap (k • h))
  have hG_lp (k : ℕ) : MemLp (fun ω ↦ b θ (Shat (k • h) ω)) 2 P := by
    refine ((memLp_const |b θ 0|).add ((hS_lp (k • h)).norm.const_mul L_b)).mono'
      ((hG_meas k).mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hb.abs_b_le θ (Shat (k • h) ω)).trans_eq (by simp [Real.norm_eq_abs])
  induction n with
  | zero =>
    filter_upwards [piecewise_step_sde_natMul_ae_eq_sum (F := fun t ω ↦ a θ (Shat t ω))
      (G := fun t ω ↦ b θ (Shat t ω)) hW hc hh hShat' hG_meas hG_lp 0] with ω h0
    simpa using h0
  | succ n ih =>
    filter_upwards [piecewise_step_sde_natMul_ae_eq_sum (F := fun t ω ↦ a θ (Shat t ω))
        (G := fun t ω ↦ b θ (Shat t ω)) hW hc hh hShat' hG_meas hG_lp (n + 1),
      piecewise_step_sde_natMul_ae_eq_sum (F := fun t ω ↦ a θ (Shat t ω))
        (G := fun t ω ↦ b θ (Shat t ω)) hW hc hh hShat' hG_meas hG_lp n, ih] with ω hsucc hcurr hrec
    rw [hsucc, Finset.sum_range_succ, Finset.sum_range_succ, eulerMaruyamaGrid_succ,
      eulerMaruyamaStep_apply, succ_nsmul, NNReal.coe_add, add_sub_cancel_left, ← hrec, hcurr]
    ring

/-- Exact grid agreement (`SDE_analysis.tex:142-144, 341-342`): at the uniform grid points
$t_n = n h$ ($0 < h$), the continuous Euler–Maruyama sensitivity interpolation $\widehat{\dot{S}}_t$
agrees $P$-a.s. with the discrete `eulerSensitivityGrid` recurrence. -/
theorem isEulerSensitivitySDE_natMul_ae_eq_grid
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ} {L_a L_b : ℝ}
    (hb : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b)
    (θ : ℝ) {h : ℝ≥0} (hh : 0 < h) {S₀ : Ω → ℝ} {Shat : ℝ≥0 → Ω → ℝ}
    (hShat : IsEulerStateSDE hW a b θ h S₀ Shat)
    {hdS₀ : Ω → ℝ} {hdS : ℝ≥0 → Ω → ℝ}
    (hdS_proc : IsEulerSensitivitySDE hW a' da b' db θ h Shat hdS₀ hdS) (n : ℕ) :
    hdS (n • h) =ᵐ[P]
      eulerSensitivityGrid a' da b' db θ h W (fun k ↦ Shat (k • h)) hdS₀ n := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hShat' := (isEulerStateSDE_iff hW a b θ h S₀ Shat).mp hShat
  have hdS' : IsBrownianItoProcess hW hdS₀
      (fun t ω ↦ da θ (Shat (floorStep h t) ω) +
        a' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω)
      (fun t ω ↦ db θ (Shat (floorStep h t) ω) +
        b' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω) hdS :=
    (isEulerSensitivitySDE_iff hW a' da b' db θ h Shat hdS₀ hdS).mp hdS_proc
  have hS_adap : StronglyAdapted ℱ Shat := hShat'.stronglyAdapted
  have hdS_adap : StronglyAdapted ℱ hdS := hdS'.stronglyAdapted
  have hdS_lp : ∀ t, MemLp (hdS t) 2 P := hdS'.memLp hc
  have hG_meas (k : ℕ) : StronglyMeasurable[ℱ (k • h)]
      (fun ω ↦ db θ (Shat (k • h) ω) + b' θ (Shat (k • h) ω) * hdS (k • h) ω) :=
    ((hb.continuous_db θ).comp_stronglyMeasurable (hS_adap (k • h))).add
      (((hb.continuous_b' θ).comp_stronglyMeasurable (hS_adap (k • h))).mul
        (hdS_adap (k • h)))
  have hG_lp (k : ℕ) : MemLp
      (fun ω ↦ db θ (Shat (k • h) ω) + b' θ (Shat (k • h) ω) * hdS (k • h) ω) 2 P := by
    refine ((memLp_const L_b).add ((hdS_lp (k • h)).norm.const_mul L_b)).mono'
      ((hG_meas k).mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have htri : |db θ (Shat (k • h) ω) + b' θ (Shat (k • h) ω) * hdS (k • h) ω| ≤
        |db θ (Shat (k • h) ω)| + |b' θ (Shat (k • h) ω) * hdS (k • h) ω| := abs_add_le _ _
    rw [abs_mul] at htri
    refine htri.trans (add_le_add (hb.abs_db_le θ _) ?_)
    exact mul_le_mul_of_nonneg_right (hb.abs_b'_le θ _) (abs_nonneg _)
  induction n with
  | zero =>
    filter_upwards [piecewise_step_sde_natMul_ae_eq_sum
      (F := fun t ω ↦ da θ (Shat t ω) + a' θ (Shat t ω) * hdS t ω)
      (G := fun t ω ↦ db θ (Shat t ω) + b' θ (Shat t ω) * hdS t ω)
      hW hc hh hdS' hG_meas hG_lp 0] with ω h0
    simpa using h0
  | succ n ih =>
    filter_upwards [piecewise_step_sde_natMul_ae_eq_sum
        (F := fun t ω ↦ da θ (Shat t ω) + a' θ (Shat t ω) * hdS t ω)
        (G := fun t ω ↦ db θ (Shat t ω) + b' θ (Shat t ω) * hdS t ω)
        hW hc hh hdS' hG_meas hG_lp (n + 1),
      piecewise_step_sde_natMul_ae_eq_sum
        (F := fun t ω ↦ da θ (Shat t ω) + a' θ (Shat t ω) * hdS t ω)
        (G := fun t ω ↦ db θ (Shat t ω) + b' θ (Shat t ω) * hdS t ω)
        hW hc hh hdS' hG_meas hG_lp n, ih] with ω hsucc hcurr hrec
    rw [hsucc, Finset.sum_range_succ, Finset.sum_range_succ, eulerSensitivityGrid_succ, ← hrec,
      hcurr]
    ring

end SDEProcesses

/-! ### Joint intended-domain non-vacuity on a nonlinear state-dependent SDE -/

section NonVacuity

/-- **Intended-domain non-vacuity witness**: on a nontrivial Wiener probability space
$(\Omega, \mathcal{F}, P, W)$, the nonlinear state-dependent trigonometric SDE
$a(\theta, S) = \sin(\theta)\sin(S)$, $b(\theta, S) = \sin(\theta)\cos(S)$ with $L_a = L_b = 1$,
$\theta = \pi / 2$, $S_0 = 1$, $\dot{S}_0 = 1$ satisfies `SensitivityCoeffBounds` and has
genuinely state-varying diffusion derivative $b'(\theta, 1) = -\sin(1) \ne 0 = b'(\theta, 0)$
(confirming that the coupled $(S_t, \dot{S}_t)$ system is non-Lipschitz as noted in
`SDE_analysis.tex:161-168`). -/
theorem exists_nontrivial_sensitivity_setup :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : @Filtration Ω ℝ≥0 _ mΩ) (W : ℝ≥0 → Ω → ℝ)
      (a a' da a'' da' dda b b' db b'' db' ddb : ℝ → ℝ → ℝ)
      (L_a L_b θ : ℝ) (S₀ dS₀ : Ω → ℝ),
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (fun t ↦ W t ω)) ∧
      SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb L_a L_b ∧
      b' θ 1 ≠ b' θ 0 ∧
      @StronglyMeasurable Ω ℝ _ (ℱ 0) S₀ ∧ MemLp S₀ 2 P ∧
      @StronglyMeasurable Ω ℝ _ (ℱ 0) dS₀ ∧ MemLp dS₀ 2 P ∧
      dS₀ ≠ 0 := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  have hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hFB : IsFilteredPreBrownianReal ℱ gluedWienerProcess P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hmeas
  let a : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.sin S
  let a' : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let da : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.sin S
  let a'' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let da' : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let dda : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let b : ℝ → ℝ → ℝ := fun θ S ↦ Real.sin θ * Real.cos S
  let b' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.sin S)
  let db : ℝ → ℝ → ℝ := fun θ S ↦ Real.cos θ * Real.cos S
  let b'' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.cos S)
  let db' : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.cos θ * Real.sin S)
  let ddb : ℝ → ℝ → ℝ := fun θ S ↦ -(Real.sin θ * Real.cos S)
  have htrig (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hbounds : SensitivityCoeffBounds a a' da a'' da' dda b b' db b'' db' ddb 1 1 := {
    L_a_nonneg := zero_le_one
    L_b_nonneg := zero_le_one
    hasDerivAt_a_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.sin θ)
    hasDerivAt_a_param := fun θ S ↦
      ((Real.hasDerivAt_sin θ).mul_const (Real.sin S)).congr_deriv (by dsimp [da])
    hasDerivAt_a'_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_da_state := fun θ S ↦ (Real.hasDerivAt_sin S).const_mul (Real.cos θ)
    hasDerivAt_da_param := fun θ S ↦
      ((Real.hasDerivAt_cos θ).mul_const (Real.sin S)).congr_deriv (neg_mul _ _)
    hasDerivAt_b_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.sin θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_b_param := fun θ S ↦
      ((Real.hasDerivAt_sin θ).mul_const (Real.cos S)).congr_deriv (by dsimp [db])
    hasDerivAt_b'_state := fun θ S ↦ ((Real.hasDerivAt_sin S).const_mul (Real.sin θ)).neg
    hasDerivAt_db_state := fun θ S ↦
      ((Real.hasDerivAt_cos S).const_mul (Real.cos θ)).congr_deriv (mul_neg _ _)
    hasDerivAt_db_param := fun θ S ↦
      ((Real.hasDerivAt_cos θ).mul_const (Real.cos S)).congr_deriv (neg_mul _ _)
    bound_a := fun θ S ↦ by
      refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
      · exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
      · exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
      · exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
    bound_b := fun θ S ↦ by
      refine max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_sin_le_one S)
      · exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_cos_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_cos_le_one θ) (Real.abs_sin_le_one S)
      · rw [abs_neg]; exact htrig _ _ (Real.abs_sin_le_one θ) (Real.abs_cos_le_one S)
  }
  refine ⟨Ω, inferInstance, inferInstance, P, inferInstance, ℱ, gluedWienerProcess,
    a, a', da, a'', da', dda, b, b', db, b'', db', ddb,
    1, 1, Real.pi / 2, fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ),
    hFB, fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩,
    hbounds, ?_, stronglyMeasurable_const, memLp_const (1 : ℝ),
    stronglyMeasurable_const, memLp_const (1 : ℝ), ?_⟩
  · simp only [b', Real.sin_pi_div_two, one_mul, Real.sin_zero, neg_zero, ne_eq, neg_eq_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
  · intro h0
    have := congrFun h0 (fun _ ↦ 0)
    norm_num at this

end NonVacuity

end Papers.arxiv_2411_15930
