module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli, Anastasios Tsiamis, John
   Lygeros, "Data-Driven Distributionally Robust System Level Synthesis", arXiv:2405.18142 (v1),
   https://arxiv.org/abs/2405.18142. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18142.TractableReformulation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Extensions: Arbitrary Initial Conditions & Affine SLS (`arXiv:2405.18142v1`, Section V)

This module formalizes both subsections of Section V of Micheli, Tsiamis, and Lygeros
(`arXiv:2405.18142v1`):

- **Subsection V-A (Arbitrary initial conditions, `sections/extensions_section.tex`, lines 2–55)**:
  - `initConditionShift` ($\tilde{\mathbf{x}}_0^i = [x_0 - x_0^i; 0_{nT \times 1}]$),
    `arbitraryInitPredictedTrajectory` ($\hat{\mathbf{y}}^i = \Phi(\hat{\mathbf{w}}^i +
    \tilde{\mathbf{x}}_0^i)$), `arbitraryInitPredictiveEmpiricalLaw`,
    `arbitraryInitEmpiricalClosedLoopLaw`, `shiftedTrueEmpiricalDisturbanceLaw`, and
    `arbitraryInitSmallGainRadius`.
  - Model-mismatch bound (`arbitraryInit_model_mismatch_bound`, lines 25–28),
    disturbance-uncertainty bound (`arbitraryInit_disturbance_uncertainty_bound`, lines 35–37,
    proving both the sharper $\|R_\Phi \Phi Z\|_1$ bound used in Lemma 5 and the unprojected
    $\|R_\Phi \Phi\|_1$ bound), and full distribution-shift bound
    (`arbitraryInit_distribution_shift_bound`).
  - **Lemma 5 (`small_gain_arbitrary_init`, lines 40–54)**.
- **Subsection V-B (Affine SLS formulation, `sections/extensions_section.tex`, lines 57–61)**:
  - Equivalence between causal affine state feedback
    $\mathbf{u} = \mathcal{K}\mathbf{x} + \mathbf{v}$ and causal linear state feedback
    $\mathbf{u} = \mathcal{K}' \mathbf{x}$ whenever $x_0 \ne 0$
    (`affine_feedback_eq_linear_of_init_ne_zero`).
  - Explicit state-augmentation reduction (`augmented_linear_sls_realizes_affine_feedback`) for
    arbitrary initial states (including $x_0 = 0$), augmenting $x_k \mapsto [1; x_k]$ so causal
    affine state feedback is realized by causal linear SLS feedback on the augmented LTI dynamics.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_18142

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

/-! ### 1. Subsection V-A: Arbitrary initial conditions and Lemma 5 -/

/-- Initial-condition shift vector
$\tilde{\mathbf{x}}_0^i := \begin{bmatrix} x_0 - x_0^i \\ 0_{nT \times 1} \end{bmatrix}$
between the new control initial condition $x_0$ and the $i$-th dataset trajectory initial condition
$x_0^i$ (`sections/extensions_section.tex`, lines 11–14). -/
def initConditionShift (T : ℕ) {n : ℕ} (x₀ x_i0 : Fin n → ℝ) : StateIdx T n → ℝ :=
  stackDisturbance (x₀ - x_i0) 0

/-- Definitional unfolding of `initConditionShift`. -/
theorem initConditionShift_def (T : ℕ) {n : ℕ} (x₀ x_i0 : Fin n → ℝ) :
    initConditionShift T x₀ x_i0 = stackDisturbance (x₀ - x_i0) 0 := by
  rfl

/-- Adding $\tilde{\mathbf{x}}_0^i$ to $\mathbf{w}^i = [x_0^i; w_{0:T-1}^i]$ replaces the dataset
initial condition $x_0^i$ by the new control initial condition $x_0$
(`sections/extensions_section.tex`, line 32). -/
@[simp]
theorem stackDisturbance_add_initConditionShift {T n : ℕ}
    (x₀ x_i0 : Fin n → ℝ) (w_i : Fin T → Fin n → ℝ) :
    stackDisturbance x_i0 w_i + initConditionShift T x₀ x_i0 = stackDisturbance x₀ w_i := by
  ext ⟨t, j⟩
  refine Fin.cases ?_ (fun k ↦ ?_) t
  · simp [initConditionShift_def]
  · simp [initConditionShift_def]

/-- Adapted nominal empirical trajectory prediction
$\hat{\mathbf{y}}^i := \Phi(\hat{\mathbf{w}}^i + \tilde{\mathbf{x}}_0^i)$ for arbitrary dataset
initial conditions (`sections/extensions_section.tex`, line 10). -/
def arbitraryInitPredictedTrajectory {T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ x_i0 : Fin n → ℝ)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ) :
    TrajIdx T n m → ℝ :=
  slsResponse Φ_x Φ_u *ᵥ
    (reconstructedDisturbance T A_hat B_hat x_i u_i + initConditionShift T x₀ x_i0)

/-- Definitional unfolding of `arbitraryInitPredictedTrajectory`. -/
theorem arbitraryInitPredictedTrajectory_def {T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ x_i0 : Fin n → ℝ)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ) :
    arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u x₀ x_i0 x_i u_i =
      slsResponse Φ_x Φ_u *ᵥ
        (reconstructedDisturbance T A_hat B_hat x_i u_i + initConditionShift T x₀ x_i0) := by
  rfl

/-- Empirical predictive trajectory distribution $\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ for
arbitrary dataset initial conditions (`sections/extensions_section.tex`, line 15). -/
def arbitraryInitPredictiveEmpiricalLaw {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) :
    Measure (L1Space (TrajIdx T n m)) :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦
    toL1 (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
      x₀ (x_init i) (x_sample i) (u_sample i)))

/-- Definitional unfolding of `arbitraryInitPredictiveEmpiricalLaw`. -/
theorem arbitraryInitPredictiveEmpiricalLaw_def {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) :
    arbitraryInitPredictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x₀ x_init x_sample u_sample =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦
        toL1 (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
          x₀ (x_init i) (x_sample i) (u_sample i))) :
        Measure (L1Space (TrajIdx T n m))) := by
  rfl

/-- Instance confirming `arbitraryInitPredictiveEmpiricalLaw` is a probability measure. -/
instance isProbabilityMeasure_arbitraryInitPredictiveEmpiricalLaw {N T n m : ℕ} [NeZero N]
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ) :
    IsProbabilityMeasure
      (arbitraryInitPredictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x₀ x_init x_sample u_sample) := by
  rw [arbitraryInitPredictiveEmpiricalLaw_def]
  infer_instance

/-- Shifted empirical closed-loop trajectory distribution $\bar{\mathbb{P}}_\pi^{\mathcal{M}}$ with
atoms $\mathbf{y}_{\mathrm{cl}}^i = R_\Phi \Phi (\mathbf{w}^i + \tilde{\mathbf{x}}_0^i)$
(`sections/extensions_section.tex`, lines 17–19). -/
def arbitraryInitEmpiricalClosedLoopLaw {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ) :
    Measure (L1Space (TrajIdx T n m)) :=
  empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
    (fun i ↦ stackDisturbance (x_init i) (w_sample i) + initConditionShift T x₀ (x_init i))

/-- Definitional unfolding of `arbitraryInitEmpiricalClosedLoopLaw`. -/
theorem arbitraryInitEmpiricalClosedLoopLaw_def {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ) :
    arbitraryInitEmpiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u x₀ x_init w_sample =
      empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
        (fun i ↦ stackDisturbance x₀ (w_sample i)) := by
  simp [arbitraryInitEmpiricalClosedLoopLaw]

/-- Instance confirming `arbitraryInitEmpiricalClosedLoopLaw` is a probability measure. -/
instance isProbabilityMeasure_arbitraryInitEmpiricalClosedLoopLaw {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ) :
    IsProbabilityMeasure
      (arbitraryInitEmpiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u x₀ x_init w_sample) := by
  rw [arbitraryInitEmpiricalClosedLoopLaw_def]
  infer_instance

/-- Shifted empirical disturbance distribution
$\bar{\mathbb{P}}_{\mathbf{w}} := \frac{1}{N} \sum_{i=1}^N \delta_{\mathbf{w}^i +
\tilde{\mathbf{x}}_0^i}$ (`sections/extensions_section.tex`, line 33). -/
def shiftedTrueEmpiricalDisturbanceLaw {N T n : ℕ} [NeZero N]
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ) :
    Measure (L1Space (StateIdx T n)) :=
  trueEmpiricalDisturbanceLaw
    (fun i ↦ stackDisturbance (x_init i) (w_sample i) + initConditionShift T x₀ (x_init i))

/-- `shiftedTrueEmpiricalDisturbanceLaw` equals `trueEmpiricalDisturbanceLaw` centered at $x_0$. -/
theorem shiftedTrueEmpiricalDisturbanceLaw_eq {N T n : ℕ} [NeZero N]
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ) :
    shiftedTrueEmpiricalDisturbanceLaw x₀ x_init w_sample =
      trueEmpiricalDisturbanceLaw (fun i ↦ stackDisturbance x₀ (w_sample i)) := by
  simp [shiftedTrueEmpiricalDisturbanceLaw]

/-- Small-gain ambiguity radius for arbitrary initial conditions (`Lemma 5`,
`sections/extensions_section.tex`, lines 48–51):
$$\varepsilon(\gamma, \Phi, \kappa) :=
\frac{\gamma}{1 - \gamma} \frac{1}{N} \sum_{i=1}^N
\left\|\Phi(\hat{\mathbf{w}}^i + \tilde{\mathbf{x}}_0^i) -
\begin{bmatrix}\mathbf{x}^i \\ \mathbf{u}^i\end{bmatrix}\right\|_1
+ \frac{\kappa}{1 - \gamma} \|\Phi Z\|_1.$$ -/
def arbitraryInitSmallGainRadius {N T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (γ : ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (κ : ℝ) : ℝ :=
  (γ / (1 - γ)) * ((1 / (N : ℝ)) * ∑ i : Fin N,
    ‖toL1 (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
      x₀ (x_init i) (x_sample i) (u_sample i) -
      stackStateInput (x_sample i) (u_sample i))‖) +
  (κ / (1 - γ)) * (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm

/-- Definitional unfolding of `arbitraryInitSmallGainRadius`. -/
theorem arbitraryInitSmallGainRadius_def {N T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (γ : ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (κ : ℝ) :
    arbitraryInitSmallGainRadius A_hat B_hat x₀ x_init x_sample u_sample γ Φ_x Φ_u κ =
      (γ / (1 - γ)) * ((1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
          x₀ (x_init i) (x_sample i) (u_sample i) -
          stackStateInput (x_sample i) (u_sample i))‖) +
      (κ / (1 - γ)) * (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm := by
  rfl

/-- Model-mismatch Wasserstein bound for arbitrary dataset initial conditions
(`sections/extensions_section.tex`, lines 25–28). -/
theorem arbitraryInit_model_mismatch_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x_init i ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k) :
    wassersteinDist1
      (arbitraryInitPredictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x₀ x_init x_sample u_sample)
      (arbitraryInitEmpiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u x₀ x_init w_sample) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
          (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
            x₀ (x_init i) (x_sample i) (u_sample i) -
            stackStateInput (x_sample i) (u_sample i)))‖ := by
  rw [arbitraryInitPredictiveEmpiricalLaw_def, arbitraryInitEmpiricalClosedLoopLaw_def,
    empiricalClosedLoopLaw_def]
  refine (wassersteinDist1_empirical_le_avg _ _).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set RΦ := slsResolvent T A B A_hat B_hat Φ_x Φ_u
  set Φ := slsResponse Φ_x Φ_u
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  set what_s := reconstructedDisturbance T A_hat B_hat (x_sample i) (u_sample i) +
    initConditionShift T x₀ (x_init i)
  set xu := stackStateInput (x_sample i) (u_sample i)
  have hw_base := trueDisturbance_eq_reconstructed_add_mismatch A B A_hat B_hat
    (x_init i) (x_sample i) (u_sample i) (w_sample i) (hdyn i)
  have hw : stackDisturbance x₀ (w_sample i) = what_s + (Z * ΔM) *ᵥ xu := by
    rw [← stackDisturbance_add_initConditionShift x₀ (x_init i) (w_sample i), hw_base]
    dsimp only [what_s]
    abel
  have h1sub := one_sub_slsResolvent_eq A B A_hat B_hat hΦx hΦu
  have hres :
      arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
        x₀ (x_init i) (x_sample i) (u_sample i) -
        empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
          (stackDisturbance x₀ (w_sample i)) =
        (RΦ * Φ * Z * ΔM) *ᵥ
          (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
            x₀ (x_init i) (x_sample i) (u_sample i) - xu) := by
    rw [arbitraryInitPredictedTrajectory_def, empiricalClosedLoopTrajectory_def, hw]
    change Φ *ᵥ what_s - (RΦ * Φ) *ᵥ (what_s + (Z * ΔM) *ᵥ xu) =
      (RΦ * Φ * Z * ΔM) *ᵥ (Φ *ᵥ what_s - xu)
    have hterm1 : (RΦ * Φ) *ᵥ what_s = RΦ *ᵥ (Φ *ᵥ what_s) :=
      (mulVec_mulVec what_s RΦ Φ).symm
    have hterm2 : (RΦ * Φ) *ᵥ ((Z * ΔM) *ᵥ xu) = (RΦ * Φ * Z * ΔM) *ᵥ xu := by
      rw [mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    have hassoc : RΦ * (Φ * Z * ΔM) = RΦ * Φ * Z * ΔM := by simp only [Matrix.mul_assoc]
    calc
      Φ *ᵥ what_s - (RΦ * Φ) *ᵥ (what_s + (Z * ΔM) *ᵥ xu)
          = (1 - RΦ) *ᵥ (Φ *ᵥ what_s) - (RΦ * Φ * Z * ΔM) *ᵥ xu := by
              rw [mulVec_add (RΦ * Φ), hterm1, hterm2, sub_mulVec, one_mulVec]
              abel
      _ = (RΦ * (Φ * Z * ΔM)) *ᵥ (Φ *ᵥ what_s) - (RΦ * Φ * Z * ΔM) *ᵥ xu := by rw [h1sub]
      _ = (RΦ * Φ * Z * ΔM) *ᵥ (Φ *ᵥ what_s - xu) := by rw [hassoc, ← mulVec_sub]
  have htoL1 :
      toL1 (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
        x₀ (x_init i) (x_sample i) (u_sample i)) -
        toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
          (stackDisturbance x₀ (w_sample i))) =
      toL1 (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
        x₀ (x_init i) (x_sample i) (u_sample i) -
        empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
          (stackDisturbance x₀ (w_sample i))) := by
    ext p
    rfl
  rw [htoL1, hres]

/-- Disturbance-uncertainty Wasserstein bounds for arbitrary dataset initial conditions
(`sections/extensions_section.tex`, lines 32–37): proves both the sharper column-excluded bound
$\|R_\Phi \Phi Z\|_1 \, d_W(\bar{\mathbb{P}}_{\mathbf{w}}, \mathbb{P}_{\mathbf{w}})$ (used in
Lemma 5) and the unprojected display $\|R_\Phi \Phi\|_1 \, d_W(\bar{\mathbb{P}}_{\mathbf{w}},
\mathbb{P}_{\mathbf{w}})$. -/
theorem arbitraryInit_disturbance_uncertainty_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w)) :
    wassersteinDist1
      (arbitraryInitEmpiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u x₀ x_init w_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm *
        wassersteinDist1
          (shiftedTrueEmpiricalDisturbanceLaw x₀ x_init w_sample)
          (liftedDisturbanceLaw x₀ P_w) ∧
    wassersteinDist1
      (arbitraryInitEmpiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u x₀ x_init w_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u).l1OpNorm *
        wassersteinDist1
          (shiftedTrueEmpiricalDisturbanceLaw x₀ x_init w_sample)
          (liftedDisturbanceLaw x₀ P_w) := by
  rw [arbitraryInitEmpiricalClosedLoopLaw_def, shiftedTrueEmpiricalDisturbanceLaw_eq]
  have hsharp := disturbance_uncertainty_bound A B A_hat B_hat Φ_x Φ_u x₀ w_sample P_w hMom
  refine ⟨hsharp, hsharp.trans ?_⟩
  have hZ_norm : (Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm ≤ 1 := by
    rw [l1OpNorm_le_iff zero_le_one]
    rintro ⟨t, j⟩
    simp only [Matrix.blockDownshift_apply, Fintype.sum_prod_type]
    by_cases hlt : t.val + 1 < T + 1
    · rw [Finset.sum_eq_single ⟨t.val + 1, hlt⟩]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      · intro s _ hs
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : s.val ≠ t.val + 1 := fun hv ↦ hs (Fin.ext hv)
        simp [hne]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
    · have hz :
          (∑ s : Fin (T + 1), ∑ k : Fin n,
            |if s.val = t.val + 1 then (1 : Matrix (Fin n) (Fin n) ℝ) k j else 0|) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : s.val ≠ t.val + 1 := by omega
        simp [hne]
      rw [hz]
      exact zero_le_one
  have hmul_le :
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm ≤
        (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u).l1OpNorm :=
    (l1OpNorm_mul_le _ _).trans
      (mul_le_of_le_one_right (Matrix.l1OpNorm_nonneg _) hZ_norm)
  exact mul_le_mul_of_nonneg_right hmul_le (wassersteinDist1_nonneg _ _)

/-- Distribution-shift bound for arbitrary dataset initial conditions combining the triangle
inequality, `arbitraryInit_model_mismatch_bound`, and `arbitraryInit_disturbance_uncertainty_bound`
(`sections/extensions_section.tex`, lines 21–38). -/
theorem arbitraryInit_distribution_shift_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x_init i ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w)) :
    wassersteinDist1
      (arbitraryInitPredictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x₀ x_init x_sample u_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
          (arbitraryInitPredictedTrajectory A_hat B_hat Φ_x Φ_u
            x₀ (x_init i) (x_sample i) (u_sample i) -
            stackStateInput (x_sample i) (u_sample i)))‖ +
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm *
        wassersteinDist1
          (shiftedTrueEmpiricalDisturbanceLaw x₀ x_init w_sample)
          (liftedDisturbanceLaw x₀ P_w) := by
  set P₁ := arbitraryInitPredictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x₀ x_init x_sample u_sample
    with hP₁_def
  set P₂ := arbitraryInitEmpiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u x₀ x_init w_sample
    with hP₂_def
  set P₃ := closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)
    with hP₃_def
  have htri_ed := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl P₁ P₂ P₃
  have hMom₁ : TauCeti.HasFiniteMoment 1 P₁ := by
    rw [hP₁_def, arbitraryInitPredictiveEmpiricalLaw_def]
    exact hasFiniteMoment_empirical _
  have hMom₂ : TauCeti.HasFiniteMoment 1 P₂ := by
    rw [hP₂_def, arbitraryInitEmpiricalClosedLoopLaw_def, empiricalClosedLoopLaw_def]
    exact hasFiniteMoment_empirical _
  let hCLM := matrixToL1CLM (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u)
  have hMom₃ : TauCeti.HasFiniteMoment 1 P₃ := by
    rw [hP₃_def, closedLoopLaw_def]
    exact hMom.map (fun y ↦ measurable_const.edist measurable_id)
      hCLM.continuous.measurable hCLM.lipschitzWith
  have h12_ne_top : TauCeti.wassersteinEDist 1 P₁ P₂ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hMom₁).mp hMom₂
  have h23_ne_top : TauCeti.wassersteinEDist 1 P₂ P₃ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hMom₂).mp hMom₃
  have htri : wassersteinDist1 P₁ P₃ ≤ wassersteinDist1 P₁ P₂ + wassersteinDist1 P₂ P₃ := by
    rw [wassersteinDist1_def, wassersteinDist1_def, wassersteinDist1_def,
      ← ENNReal.toReal_add h12_ne_top h23_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12_ne_top, h23_ne_top⟩) htri_ed
  exact htri.trans (add_le_add
    (arbitraryInit_model_mismatch_bound A B A_hat B_hat hΦx hΦu
      x₀ x_init x_sample u_sample w_sample hdyn)
    (arbitraryInit_disturbance_uncertainty_bound A B A_hat B_hat Φ_x Φ_u
      x₀ x_init w_sample P_w hMom).1)

/-- **Lemma 5 (Small-gain bound for arbitrary initial conditions, `sections/extensions_section.tex`,
lines 40–54)**: if $d_W(\bar{\mathbb{P}}_{\mathbf{w}}, \mathbb{P}_{\mathbf{w}}) \le \kappa$
($\kappa > 0$), $\gamma \in [0, 1)$, and $\max\{e_A, e_B\} \|\Phi Z\|_1 < \gamma$, then
$d_W(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}, \mathbb{P}_\pi^{\mathcal{M}}) \le
\varepsilon(\gamma, \Phi, \kappa)$ (`arbitraryInitSmallGainRadius`). -/
theorem small_gain_arbitrary_init {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ) (x_init : Fin N → Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x_init i ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w))
    {e_A e_B γ κ : ℝ} (he_A_nn : 0 ≤ e_A)
    (hA : (A_hat - A).l1OpNorm ≤ e_A) (hB : (B_hat - B).l1OpNorm ≤ e_B)
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ)
    (hdw : wassersteinDist1
      (shiftedTrueEmpiricalDisturbanceLaw x₀ x_init w_sample)
      (liftedDisturbanceLaw x₀ P_w) ≤ κ)
    (hsg : max e_A e_B *
      (slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm < γ) :
    wassersteinDist1
      (arbitraryInitPredictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x₀ x_init x_sample u_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      arbitraryInitSmallGainRadius A_hat B_hat x₀ x_init x_sample u_sample γ Φ_x Φ_u κ := by
  have hshift := arbitraryInit_distribution_shift_bound A B A_hat B_hat hΦx hΦu
    x₀ x_init x_sample u_sample w_sample hdyn P_w hMom
  obtain ⟨hΔ_le, hR_le⟩ := slsResolvent_l1OpNorm_le hΦx hΦu he_A_nn hA hB hγ hsg
  set RΦ := slsResolvent T A B A_hat B_hat Φ_x Φ_u
  set ΦZ := slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  have h1_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hprod1_le :
      (RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ * ΔM).l1OpNorm ≤
        γ / (1 - γ) := by
    have hassoc :
        RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ * ΔM =
          RΦ * (ΦZ * ΔM) := by
      dsimp only [ΦZ]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    calc
      (RΦ * (ΦZ * ΔM)).l1OpNorm ≤ RΦ.l1OpNorm * (ΦZ * ΔM).l1OpNorm := l1OpNorm_mul_le _ _
      _ ≤ (1 / (1 - γ)) * γ :=
          mul_le_mul hR_le hΔ_le (Matrix.l1OpNorm_nonneg _) (by positivity)
      _ = γ / (1 - γ) := by ring
  have hprod2_le :
      (RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm ≤
        (1 / (1 - γ)) * ΦZ.l1OpNorm := by
    have hassoc : RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ = RΦ * ΦZ := by
      dsimp only [ΦZ]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact (l1OpNorm_mul_le RΦ ΦZ).trans
      (mul_le_mul_of_nonneg_right hR_le (Matrix.l1OpNorm_nonneg ΦZ))
  refine hshift.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hdw (Matrix.l1OpNorm_nonneg _))).trans ?_)
  rw [arbitraryInitSmallGainRadius_def]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc, mul_comm (γ / (1 - γ)) (1 / (N : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (norm_toL1_mulVec_le _ _).trans
      (mul_le_mul_of_nonneg_right hprod1_le (norm_nonneg _))
  · calc
      (RΦ * slsResponse Φ_x Φ_u * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm * κ
          ≤ ((1 / (1 - γ)) * ΦZ.l1OpNorm) * κ :=
            mul_le_mul_of_nonneg_right hprod2_le hκ.le
      _ = (κ / (1 - γ)) * ΦZ.l1OpNorm := by ring

/-! ### 2. Subsection V-B: Affine SLS (`sections/extensions_section.tex`, lines 57–61) -/

/-- **Equivalence of affine and linear causal state feedback when $x_0 \ne 0$**
(`sections/extensions_section.tex`, line 60): whenever the initial state $x_0$ is nonzero, any
causal affine state-feedback policy $\mathbf{u} = \mathcal{K} \mathbf{x} + \mathbf{v}$ is realized
identically on all trajectories starting at $x_0$ by a causal linear state-feedback matrix
$\mathcal{K}'$ (`K'.IsBlockLowerTriangular`). -/
theorem affine_feedback_eq_linear_of_init_ne_zero {T n m : ℕ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ 0)
    {K : Matrix (InputIdx T m) (StateIdx T n) ℝ} (hK : K.IsBlockLowerTriangular)
    (v : Fin (T + 1) → Fin m → ℝ) :
    ∃ K' : Matrix (InputIdx T m) (StateIdx T n) ℝ,
      K'.IsBlockLowerTriangular ∧
      ∀ x : Fin (T + 1) → Fin n → ℝ, x 0 = x₀ →
        K' *ᵥ Matrix.stackVec x = K *ᵥ Matrix.stackVec x + Matrix.stackVec v := by
  have hex : ∃ j₀ : Fin n, x₀ j₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hx₀
    ext j
    exact hall j
  rcases hex with ⟨j₀, hj₀⟩
  let K_aff : Matrix (InputIdx T m) (StateIdx T n) ℝ :=
    Matrix.of fun p q ↦ if q.1 = 0 ∧ q.2 = j₀ then v p.1 p.2 / x₀ j₀ else 0
  have hK_aff_blt : K_aff.IsBlockLowerTriangular := by
    intro t s r c hts
    have hs_ne : s ≠ 0 := by
      intro hs0
      subst hs0
      simp at hts
    simp [K_aff, hs_ne]
  refine ⟨K + K_aff, hK.add hK_aff_blt, fun x hx ↦ ?_⟩
  rw [add_mulVec]
  congr 1
  ext ⟨t, r⟩
  simp only [K_aff, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (0 : Fin (T + 1))]
  · rw [Finset.sum_eq_single j₀]
    · simp only [true_and, ↓reduceIte, Matrix.stackVec_def, hx]
      exact div_mul_cancel₀ (v t r) hj₀
    · intro c _ hc
      simp [hc]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j₀))
  · intro s _ hs0
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [hs0]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

/-- Augmented state trajectory $x^{\mathrm{aug}}_k = [1; x_k] \in \mathbb{R}^{n+1}$ prepending a
constant unit coordinate (`sections/extensions_section.tex`, line 60). -/
def augState {T n : ℕ} (x : Fin (T + 1) → Fin n → ℝ) (t : Fin (T + 1)) : Fin (n + 1) → ℝ :=
  Fin.cases 1 (x t)

/-- Augmented state matrix
$A^{\mathrm{aug}} = \mathrm{diag}(1, A) \in \mathbb{R}^{(n+1)\times(n+1)}$ preserving the constant
unit coordinate (`sections/extensions_section.tex`, line 60). -/
def augStateMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i

/-- Augmented input matrix $B^{\mathrm{aug}} = [0; B] \in \mathbb{R}^{(n+1)\times m}$
(`sections/extensions_section.tex`, line 60). -/
def augInputMat {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 0 (fun i' ↦ B i' j) i

/-- Augmented disturbance trajectory $w^{\mathrm{aug}}_k = [0; w_k] \in \mathbb{R}^{n+1}$
(`sections/extensions_section.tex`, line 60). -/
def augDisturbance {T n : ℕ} (w : Fin T → Fin n → ℝ) (k : Fin T) : Fin (n + 1) → ℝ :=
  Fin.cases 0 (w k)

/-- Augmented causal linear state-feedback gain realizing causal affine feedback
$\mathbf{u} = \mathcal{K}\mathbf{x} + \mathbf{v}$ on `augState x` for arbitrary initial conditions
including $x_0 = 0$ (`sections/extensions_section.tex`, lines 60–61). -/
def augFeedbackGain {T n m : ℕ}
    (K : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (v : Fin (T + 1) → Fin m → ℝ) :
    Matrix (InputIdx T m) (StateIdx T (n + 1)) ℝ :=
  Matrix.of fun p q ↦
    Fin.cases (if q.1 = p.1 then v p.1 p.2 else 0) (fun c' ↦ K p (q.1, c')) q.2

/-- **State-augmentation affine SLS reduction (`sections/extensions_section.tex`, lines 59–61)**:
for any initial condition $x_0$ (including $x_0 = 0$), causal gain $\mathcal{K}$, and feedforward
sequence $\mathbf{v}$:
1. `augFeedbackGain K v` is causal (`IsBlockLowerTriangular`), so its SLS responses are nominally
   SLS-achievable on `(augStateMat A, augInputMat B)`,
2. `(augFeedbackGain K v) *ᵥ stackVec (augState x) = K *ᵥ stackVec x + stackVec v` holds
   identically, and
3. `(x, u, w)` satisfies the original LTI dynamics from $x_0$ iff
   `(augState x, u, augDisturbance w)` satisfies the augmented LTI dynamics from $[1; x_0]$. -/
theorem augmented_linear_sls_realizes_affine_feedback {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ)
    {K : Matrix (InputIdx T m) (StateIdx T n) ℝ} (hK : K.IsBlockLowerTriangular)
    (v : Fin (T + 1) → Fin m → ℝ) :
    (augFeedbackGain K v).IsBlockLowerTriangular ∧
    IsNominalSLSAchievable T (augStateMat A) (augInputMat B)
      (Matrix.slsStateResponse T (augStateMat A) (augInputMat B) (augFeedbackGain K v))
      (Matrix.slsInputResponse T (augStateMat A) (augInputMat B) (augFeedbackGain K v)) ∧
    (∀ x : Fin (T + 1) → Fin n → ℝ,
      augFeedbackGain K v *ᵥ Matrix.stackVec (augState x) =
        K *ᵥ Matrix.stackVec x + Matrix.stackVec v) ∧
    (∀ (x : Fin (T + 1) → Fin n → ℝ) (u : Fin (T + 1) → Fin m → ℝ)
      (w : Fin T → Fin n → ℝ),
      (x 0 = x₀ ∧ ∀ k : Fin T,
        x k.succ = A *ᵥ x k.castSucc + B *ᵥ u k.castSucc + w k) ↔
      (augState x 0 = Fin.cases 1 x₀ ∧ ∀ k : Fin T,
        augState x k.succ =
          augStateMat A *ᵥ augState x k.castSucc +
            augInputMat B *ᵥ u k.castSucc + augDisturbance w k)) := by
  have hblt : (augFeedbackGain K v).IsBlockLowerTriangular := by
    intro t s r c hts
    refine Fin.cases ?_ (fun c' ↦ ?_) c
    · have hne : s ≠ t := by omega
      simp [augFeedbackGain, hne]
    · simpa [augFeedbackGain] using hK t s r c' hts
  have hach : IsNominalSLSAchievable T (augStateMat A) (augInputMat B)
      (Matrix.slsStateResponse T (augStateMat A) (augInputMat B) (augFeedbackGain K v))
      (Matrix.slsInputResponse T (augStateMat A) (augInputMat B) (augFeedbackGain K v)) :=
    (Matrix.sls_achievable_of_feedback T (augStateMat A) (augInputMat B)
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) hblt).1
  refine ⟨hblt, hach, fun x ↦ ?_, fun x u w ↦ ?_⟩
  · ext ⟨t, r⟩
    simp only [augFeedbackGain, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Pi.add_apply]
    have hsplit :
        (∑ s : Fin (T + 1), ∑ c : Fin (n + 1),
          Fin.cases (if s = t then v t r else 0) (fun c' ↦ K (t, r) (s, c')) c *
            Matrix.stackVec (augState x) (s, c)) =
        (∑ s : Fin (T + 1), (if s = t then v t r else 0) *
          Matrix.stackVec (augState x) (s, 0)) +
        (∑ s : Fin (T + 1), ∑ c : Fin n,
          K (t, r) (s, c) * Matrix.stackVec (augState x) (s, c.succ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fin.sum_univ_succ]
      simp
    rw [hsplit]
    have hv_part :
        (∑ s : Fin (T + 1), (if s = t then v t r else 0) * Matrix.stackVec (augState x) (s, 0)) =
          Matrix.stackVec v (t, r) := by
      rw [Finset.sum_eq_single t]
      · simp [augState]
      · intro s _ hst
        simp [hst]
      · intro ht
        exact False.elim (ht (Finset.mem_univ t))
    have hK_part :
        (∑ s : Fin (T + 1), ∑ c : Fin n,
          K (t, r) (s, c) * Matrix.stackVec (augState x) (s, c.succ)) =
          ∑ s : Fin (T + 1), ∑ c : Fin n, K (t, r) (s, c) * Matrix.stackVec x (s, c) := by
      simp [augState]
    rw [hv_part, hK_part, add_comm]
  · constructor
    · rintro ⟨hx0, hstep⟩
      refine ⟨by ext j; simp [augState, hx0], fun k ↦ ?_⟩
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [augState, augStateMat, augInputMat, augDisturbance, mulVec, dotProduct,
          Fin.sum_univ_succ]
      · have hi := congrFun (hstep k) i
        simpa [augState, augStateMat, augInputMat, augDisturbance, mulVec, dotProduct,
          Fin.sum_univ_succ] using hi
    · rintro ⟨hx0, hstep⟩
      refine ⟨?_, fun k ↦ ?_⟩
      · ext i
        simpa [augState] using congrFun hx0 i.succ
      · ext i
        have hi := congrFun (hstep k) i.succ
        simpa [augState, augStateMat, augInputMat, augDisturbance, mulVec, dotProduct,
          Fin.sum_univ_succ] using hi

end Papers.arxiv_2405_18142
