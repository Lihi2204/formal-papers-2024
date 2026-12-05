module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18088.LargeEddySimulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Training Objectives, Euclidean Grid Norms, and LES Diagnostics

This module formalizes the unweighted discrete Euclidean grid norms, the a-priori commutator-error
objective $L^{\mathrm{prior}}$, the unrolled trajectory a-posteriori objective $L^{\mathrm{post}}$,
their one-step Forward Euler proportionality and unit no-closure identities, subsampled time
averages, all five Table 2 a-priori divergence and energy diagnostic ratios, and the discrete RMS
divergence diagnostic under standard Lean axioms from Syver Døving Agdestein and Benjamin Sanderse,
*Discretize first, filter next: learning divergence-consistent closure models for large-eddy
simulation* (`arXiv:2403.18088v2`).

## Main declarations

- **Unweighted Euclidean grid norms**:
  `StaggeredGrid.pressureEuclidNormSq`, `StaggeredGrid.pressureEuclidNorm`,
  `StaggeredGrid.velEuclidNormSq`, `StaggeredGrid.velEuclidNorm`.
- **A-priori and a-posteriori objective functions**:
  `priorLoss`, `relPriorError`, `priorLoss_and_relPriorError_nonneg`,
  `priorLoss_eq_zero_of_eq_commutator`, `priorLoss_noClosure_eq_one`,
  `relPriorError_noClosure_eq_one`, `postLoss`, `relPostError`,
  `postLoss_and_relPostError_nonneg`, `forwardEuler_rollout_one_lesRhsDIF_sub`,
  `forwardEuler_rollout_one_lesRhsDCF_sub`, `postLoss_forwardEuler_one_lesRhsDIF`,
  `postLoss_forwardEuler_one_eq_mul_priorLoss`.
- **Diagnostics and Table 2 ratios**:
  `subsampledTimeAvg`, `subsampledTimeAvg_eq_zero_of_forall`, `normDivRatio`,
  `nonDivFreeVelRatio`, `nonDivFreeCommRatio`, `commRhsRatio`, `resolvedEnergyRatio`,
  `table2_divergence_ratios_eq_zero_iff`, `table2_faceAvgFilter_divergence_ratios_eq_zero`,
  `rmsDivergence`, `rmsDivergence_eq_zero_iff`, `rmsDivergence_explicitRollout_lesRhsDCF_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 4.3 (`\label{sec:model_parameters}`, `\label{eq:Lprior}`, `\label{eq:Lpost}`):
    `priorLoss`, `postLoss`, `forwardEuler_rollout_one_lesRhsDIF_sub`,
    `forwardEuler_rollout_one_lesRhsDCF_sub`, `postLoss_forwardEuler_one_lesRhsDIF`,
    `postLoss_forwardEuler_one_eq_mul_priorLoss`.
  - Section 5.1.3 (`\label{tab:prioranalysis}`) and Section 5.2
    (`\label{fig:convergence_prior}`, `\label{fig:convergence}`,
    `\label{fig:divergence_evolution}`):
    `StaggeredGrid.velEuclidNorm`, `StaggeredGrid.pressureEuclidNorm`, `relPriorError`,
    `priorLoss_noClosure_eq_one`, `relPriorError_noClosure_eq_one`, `relPostError`,
    `subsampledTimeAvg`, `normDivRatio`, `nonDivFreeVelRatio`, `nonDivFreeCommRatio`,
    `commRhsRatio`, `resolvedEnergyRatio`, `table2_divergence_ratios_eq_zero_iff`,
    `table2_faceAvgFilter_divergence_ratios_eq_zero`, `rmsDivergence`,
    `rmsDivergence_explicitRollout_lesRhsDCF_eq_zero`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2403_18088
open scoped BigOperators

/-! ### Unweighted Euclidean Grid Norms -/

namespace StaggeredGrid

section EuclideanNorms

variable {d : ℕ} (G : StaggeredGrid d)

/-- Squared unweighted Euclidean norm $\|p\|^2 = \sum_I |p_I|^2$ of a cell-centered scalar field. -/
def pressureEuclidNormSq (p : G.PressureField) : ℝ := ∑ I : G.CellIdx, p I ^ 2

lemma pressureEuclidNormSq_def (p : G.PressureField) :
    G.pressureEuclidNormSq p = ∑ I : G.CellIdx, p I ^ 2 := rfl

lemma pressureEuclidNormSq_nonneg (p : G.PressureField) : 0 ≤ G.pressureEuclidNormSq p :=
  Finset.sum_nonneg fun I _ ↦ sq_nonneg (p I)

@[simp, grind =]
theorem pressureEuclidNormSq_eq_zero_iff (p : G.PressureField) :
    G.pressureEuclidNormSq p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [pressureEuclidNormSq]⟩
  have hI := (Finset.sum_eq_zero_iff_of_nonneg fun I _ ↦ sq_nonneg (p I)).mp h
  ext I
  exact sq_eq_zero_iff.mp (hI I (Finset.mem_univ I))

@[simp]
lemma pressureEuclidNormSq_zero : G.pressureEuclidNormSq 0 = 0 := by simp [pressureEuclidNormSq]

theorem pressureEuclidNormSq_smul (c : ℝ) (p : G.PressureField) :
    G.pressureEuclidNormSq (c • p) = c ^ 2 * G.pressureEuclidNormSq p := by
  simp only [pressureEuclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Unweighted Euclidean norm $\|p\| = \sqrt{\sum_I |p_I|^2}$ of a cell-centered scalar field. -/
def pressureEuclidNorm (p : G.PressureField) : ℝ := Real.sqrt (G.pressureEuclidNormSq p)

lemma pressureEuclidNorm_def (p : G.PressureField) :
    G.pressureEuclidNorm p = Real.sqrt (G.pressureEuclidNormSq p) := rfl

lemma pressureEuclidNorm_nonneg (p : G.PressureField) : 0 ≤ G.pressureEuclidNorm p :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem pressureEuclidNorm_eq_zero_iff (p : G.PressureField) :
    G.pressureEuclidNorm p = 0 ↔ p = 0 := by
  rw [pressureEuclidNorm, Real.sqrt_eq_zero (G.pressureEuclidNormSq_nonneg p),
    G.pressureEuclidNormSq_eq_zero_iff]

@[simp]
lemma pressureEuclidNorm_zero : G.pressureEuclidNorm 0 = 0 := by simp [pressureEuclidNorm]

theorem pressureEuclidNorm_smul (c : ℝ) (p : G.PressureField) :
    G.pressureEuclidNorm (c • p) = |c| * G.pressureEuclidNorm p := by
  rw [pressureEuclidNorm, G.pressureEuclidNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← pressureEuclidNorm]

/-- Squared unweighted Euclidean norm $\|u\|^2 = \sum_{\alpha = 1}^d \sum_I |u^\alpha_I|^2$ of a
staggered velocity field. -/
def velEuclidNormSq (u : G.VelocityField) : ℝ := ∑ α : Fin d, ∑ I : G.CellIdx, u α I ^ 2

lemma velEuclidNormSq_def (u : G.VelocityField) :
    G.velEuclidNormSq u = ∑ α : Fin d, ∑ I : G.CellIdx, u α I ^ 2 := rfl

lemma velEuclidNormSq_eq_sum_pressureEuclidNormSq (u : G.VelocityField) :
    G.velEuclidNormSq u = ∑ α : Fin d, G.pressureEuclidNormSq (u α) := rfl

lemma velEuclidNormSq_nonneg (u : G.VelocityField) : 0 ≤ G.velEuclidNormSq u :=
  Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun I _ ↦ sq_nonneg (u α I)

@[simp, grind =]
theorem velEuclidNormSq_eq_zero_iff (u : G.VelocityField) :
    G.velEuclidNormSq u = 0 ↔ u = 0 := by
  rw [velEuclidNormSq_eq_sum_pressureEuclidNormSq]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hα := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    G.pressureEuclidNormSq_nonneg (u α)).mp h
  ext α I
  have huα : u α = 0 :=
    (G.pressureEuclidNormSq_eq_zero_iff (u α)).mp (hα α (Finset.mem_univ α))
  exact congrFun huα I

@[simp]
lemma velEuclidNormSq_zero : G.velEuclidNormSq 0 = 0 := by simp [velEuclidNormSq]

lemma velEuclidNormSq_pos_of_ne_zero {u : G.VelocityField} (hu : u ≠ 0) :
    0 < G.velEuclidNormSq u :=
  lt_of_le_of_ne (G.velEuclidNormSq_nonneg u)
    (Ne.symm ((G.velEuclidNormSq_eq_zero_iff u).not.mpr hu))

/-- Quadratic scalar homogeneity $\|c \cdot u\|^2 = c^2 \|u\|^2$ of `velEuclidNormSq`. -/
theorem velEuclidNormSq_smul (c : ℝ) (u : G.VelocityField) :
    G.velEuclidNormSq (c • u) = c ^ 2 * G.velEuclidNormSq u := by
  simp only [velEuclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

@[simp]
lemma velEuclidNormSq_neg (u : G.VelocityField) :
    G.velEuclidNormSq (-u) = G.velEuclidNormSq u := by
  simpa using G.velEuclidNormSq_smul (-1) u

/-- Unweighted Euclidean norm $\|u\| = \sqrt{\sum_{\alpha = 1}^d \sum_I |u^\alpha_I|^2}$ of a
staggered velocity field. -/
def velEuclidNorm (u : G.VelocityField) : ℝ := Real.sqrt (G.velEuclidNormSq u)

lemma velEuclidNorm_def (u : G.VelocityField) :
    G.velEuclidNorm u = Real.sqrt (G.velEuclidNormSq u) := rfl

lemma velEuclidNorm_nonneg (u : G.VelocityField) : 0 ≤ G.velEuclidNorm u := Real.sqrt_nonneg _

@[simp, grind =]
theorem velEuclidNorm_eq_zero_iff (u : G.VelocityField) :
    G.velEuclidNorm u = 0 ↔ u = 0 := by
  rw [velEuclidNorm, Real.sqrt_eq_zero (G.velEuclidNormSq_nonneg u), G.velEuclidNormSq_eq_zero_iff]

@[simp]
lemma velEuclidNorm_zero : G.velEuclidNorm 0 = 0 := by simp [velEuclidNorm]

lemma velEuclidNorm_pos_of_ne_zero {u : G.VelocityField} (hu : u ≠ 0) :
    0 < G.velEuclidNorm u :=
  Real.sqrt_pos.mpr (G.velEuclidNormSq_pos_of_ne_zero hu)

lemma velEuclidNorm_sq (u : G.VelocityField) :
    G.velEuclidNorm u ^ 2 = G.velEuclidNormSq u :=
  Real.sq_sqrt (G.velEuclidNormSq_nonneg u)

/-- Scalar homogeneity $\|c \cdot u\| = |c| \, \|u\|$ of `velEuclidNorm`. -/
theorem velEuclidNorm_smul (c : ℝ) (u : G.VelocityField) :
    G.velEuclidNorm (c • u) = |c| * G.velEuclidNorm u := by
  rw [velEuclidNorm, G.velEuclidNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← velEuclidNorm]

@[simp]
lemma velEuclidNorm_neg (u : G.VelocityField) :
    G.velEuclidNorm (-u) = G.velEuclidNorm u := by
  simpa using G.velEuclidNorm_smul (-1) u

end EuclideanNorms

end StaggeredGrid

/-! ### Objective Functions and Table 2 Diagnostics -/

section ObjectivesAndDiagnostics

variable {d : ℕ} {Θ : Type*}

/-- Relative mean-squared a-priori commutator-error objective function
$L^{\mathrm{prior}}(\mathcal{B}, \theta) = \frac{1}{\#\mathcal{B}} \sum_{u \in \mathcal{B}}
\frac{\|m(\Phi u, \theta) - c(u)\|^2}{\|c(u)\|^2}$ over a finite snapshot batch $\mathcal{B}$. -/
def priorLoss (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField)
    (batch : Finset G.VelocityField) (θ : Θ) : ℝ :=
  (batch.card : ℝ)⁻¹ * ∑ u ∈ batch,
    G_bar.velEuclidNormSq (m (Φ u) θ - filteredDnsCommutator G_bar G Φ F F_bar u) /
      G_bar.velEuclidNormSq (filteredDnsCommutator G_bar G Φ F F_bar u)

lemma priorLoss_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField)
    (batch : Finset G.VelocityField) (θ : Θ) :
    priorLoss G_bar G Φ F F_bar m batch θ =
      (batch.card : ℝ)⁻¹ * ∑ u ∈ batch,
        G_bar.velEuclidNormSq (m (Φ u) θ - filteredDnsCommutator G_bar G Φ F F_bar u) /
          G_bar.velEuclidNormSq (filteredDnsCommutator G_bar G Φ F F_bar u) := rfl

/-- Average relative a-priori testing error
$\frac{1}{\#\mathcal{B}} \sum_{u \in \mathcal{B}} \frac{\|m(\Phi u, \theta) - c(u)\|}{\|c(u)\|}$. -/
def relPriorError (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField)
    (batch : Finset G.VelocityField) (θ : Θ) : ℝ :=
  (batch.card : ℝ)⁻¹ * ∑ u ∈ batch,
    G_bar.velEuclidNorm (m (Φ u) θ - filteredDnsCommutator G_bar G Φ F F_bar u) /
      G_bar.velEuclidNorm (filteredDnsCommutator G_bar G Φ F F_bar u)

lemma relPriorError_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField)
    (batch : Finset G.VelocityField) (θ : Θ) :
    relPriorError G_bar G Φ F F_bar m batch θ =
      (batch.card : ℝ)⁻¹ * ∑ u ∈ batch,
        G_bar.velEuclidNorm (m (Φ u) θ - filteredDnsCommutator G_bar G Φ F F_bar u) /
          G_bar.velEuclidNorm (filteredDnsCommutator G_bar G Φ F F_bar u) := rfl

/-- Non-negativity of `priorLoss` and `relPriorError`. -/
theorem priorLoss_and_relPriorError_nonneg (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField)
    (batch : Finset G.VelocityField) (θ : Θ) :
    0 ≤ priorLoss G_bar G Φ F F_bar m batch θ ∧
      0 ≤ relPriorError G_bar G Φ F F_bar m batch θ := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
      div_nonneg (G_bar.velEuclidNormSq_nonneg _) (G_bar.velEuclidNormSq_nonneg _)),
    mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
      div_nonneg (G_bar.velEuclidNorm_nonneg _) (G_bar.velEuclidNorm_nonneg _))⟩

/-- Exact vanishing of `priorLoss` and `relPriorError` when the closure matches the commutator
error on every snapshot in `batch`. -/
theorem priorLoss_eq_zero_of_eq_commutator (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField)
    (batch : Finset G.VelocityField) (θ : Θ)
    (hm : ∀ u ∈ batch, m (Φ u) θ = filteredDnsCommutator G_bar G Φ F F_bar u) :
    priorLoss G_bar G Φ F F_bar m batch θ = 0 ∧
      relPriorError G_bar G Φ F F_bar m batch θ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [priorLoss_def]
    have hsum : (∑ u ∈ batch,
        G_bar.velEuclidNormSq (m (Φ u) θ - filteredDnsCommutator G_bar G Φ F F_bar u) /
          G_bar.velEuclidNormSq (filteredDnsCommutator G_bar G Φ F F_bar u)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hm u hu, sub_self, G_bar.velEuclidNormSq_zero, zero_div]
    rw [hsum, mul_zero]
  · rw [relPriorError_def]
    have hsum : (∑ u ∈ batch,
        G_bar.velEuclidNorm (m (Φ u) θ - filteredDnsCommutator G_bar G Φ F F_bar u) /
          G_bar.velEuclidNorm (filteredDnsCommutator G_bar G Φ F F_bar u)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hm u hu, sub_self, G_bar.velEuclidNorm_zero, zero_div]
    rw [hsum, mul_zero]

/-- Exact unit a-priori loss identity for the zero baseline `noClosure`: on any nonempty batch with
non-vanishing commutator errors, $L^{\mathrm{prior}}(\mathcal{B}, m_0) = 1$. -/
theorem priorLoss_noClosure_eq_one (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {batch : Finset G.VelocityField} (hbatch : batch.Nonempty)
    (hc : ∀ u ∈ batch, filteredDnsCommutator G_bar G Φ F F_bar u ≠ 0) :
    priorLoss G_bar G Φ F F_bar (noClosure G_bar) batch () = 1 := by
  rw [priorLoss_def]
  have hterm : ∀ u ∈ batch,
      G_bar.velEuclidNormSq
          (noClosure G_bar (Φ u) () - filteredDnsCommutator G_bar G Φ F F_bar u) /
        G_bar.velEuclidNormSq (filteredDnsCommutator G_bar G Φ F F_bar u) = 1 := fun u hu ↦ by
    rw [noClosure_def, zero_sub, G_bar.velEuclidNormSq_neg]
    exact div_self (G_bar.velEuclidNormSq_pos_of_ne_zero (hc u hu)).ne'
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hbatch).ne')

/-- Exact unit relative a-priori error identity for the zero baseline `noClosure`: on any nonempty
batch with non-vanishing commutator errors,
$\frac{1}{\#\mathcal{B}} \sum_{u \in \mathcal{B}} \frac{\|0 - c(u)\|}{\|c(u)\|} = 1$. -/
theorem relPriorError_noClosure_eq_one (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    {batch : Finset G.VelocityField} (hbatch : batch.Nonempty)
    (hc : ∀ u ∈ batch, filteredDnsCommutator G_bar G Φ F F_bar u ≠ 0) :
    relPriorError G_bar G Φ F F_bar (noClosure G_bar) batch () = 1 := by
  rw [relPriorError_def]
  have hterm : ∀ u ∈ batch,
      G_bar.velEuclidNorm
          (noClosure G_bar (Φ u) () - filteredDnsCommutator G_bar G Φ F F_bar u) /
        G_bar.velEuclidNorm (filteredDnsCommutator G_bar G Φ F F_bar u) = 1 := fun u hu ↦ by
    rw [noClosure_def, zero_sub, G_bar.velEuclidNorm_neg]
    exact div_self (G_bar.velEuclidNorm_pos_of_ne_zero (hc u hu)).ne'
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hbatch).ne')

/-- Unrolled trajectory a-posteriori objective function
$L^{\mathrm{post}}(u_0, \theta) = \frac{1}{n_{\mathrm{unroll}}}
\sum_{i = 1}^{n_{\mathrm{unroll}}} \frac{\|\bar{v}_i - \bar{u}_i\|^2}{\|\bar{u}_i\|^2}$ for an
explicit Runge–Kutta tableau `T` (such as `rk4Tableau` or `wray3Tableau`), step size `Δt`, and
matched initial condition $\bar{v}_0 = \Phi u_0$. -/
def postLoss {s : ℕ} (G_bar G : StaggeredGrid d) (T : ButcherTableau s)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (lesRhs : Θ → G_bar.VelocityField → G_bar.VelocityField)
    (Δt : ℝ) (nUnroll : ℕ) (u₀ : G.VelocityField) (θ : Θ) : ℝ :=
  (nUnroll : ℝ)⁻¹ * ∑ k ∈ Finset.range nUnroll,
    let u_bar := Φ (T.explicitRollout (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ (k + 1))
    let v_bar := T.explicitRollout (lesRhs θ) (fun _ ↦ Δt) (Φ u₀) (k + 1)
    G_bar.velEuclidNormSq (v_bar - u_bar) / G_bar.velEuclidNormSq u_bar

lemma postLoss_def {s : ℕ} (G_bar G : StaggeredGrid d) (T : ButcherTableau s)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (lesRhs : Θ → G_bar.VelocityField → G_bar.VelocityField)
    (Δt : ℝ) (nUnroll : ℕ) (u₀ : G.VelocityField) (θ : Θ) :
    postLoss G_bar G T Φ F lesRhs Δt nUnroll u₀ θ =
      (nUnroll : ℝ)⁻¹ * ∑ k ∈ Finset.range nUnroll,
        let u_bar := Φ (T.explicitRollout (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ (k + 1))
        let v_bar := T.explicitRollout (lesRhs θ) (fun _ ↦ Δt) (Φ u₀) (k + 1)
        G_bar.velEuclidNormSq (v_bar - u_bar) / G_bar.velEuclidNormSq u_bar := rfl

/-- Average relative unrolled a-posteriori trajectory error
$\frac{1}{n_t} \sum_{i = 1}^{n_t} \frac{\|\bar{v}_i - \bar{u}_i\|}{\|\bar{u}_i\|}$ from matched
initial state $\bar{v}_0 = \Phi u_0$. -/
def relPostError {s : ℕ} (G_bar G : StaggeredGrid d) (T : ButcherTableau s)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (lesRhs : Θ → G_bar.VelocityField → G_bar.VelocityField)
    (Δt : ℝ) (nUnroll : ℕ) (u₀ : G.VelocityField) (θ : Θ) : ℝ :=
  (nUnroll : ℝ)⁻¹ * ∑ k ∈ Finset.range nUnroll,
    let u_bar := Φ (T.explicitRollout (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ (k + 1))
    let v_bar := T.explicitRollout (lesRhs θ) (fun _ ↦ Δt) (Φ u₀) (k + 1)
    G_bar.velEuclidNorm (v_bar - u_bar) / G_bar.velEuclidNorm u_bar

lemma relPostError_def {s : ℕ} (G_bar G : StaggeredGrid d) (T : ButcherTableau s)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (lesRhs : Θ → G_bar.VelocityField → G_bar.VelocityField)
    (Δt : ℝ) (nUnroll : ℕ) (u₀ : G.VelocityField) (θ : Θ) :
    relPostError G_bar G T Φ F lesRhs Δt nUnroll u₀ θ =
      (nUnroll : ℝ)⁻¹ * ∑ k ∈ Finset.range nUnroll,
        let u_bar := Φ (T.explicitRollout (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ (k + 1))
        let v_bar := T.explicitRollout (lesRhs θ) (fun _ ↦ Δt) (Φ u₀) (k + 1)
        G_bar.velEuclidNorm (v_bar - u_bar) / G_bar.velEuclidNorm u_bar := rfl

/-- Non-negativity of `postLoss` and `relPostError` for any explicit Runge–Kutta tableau `T`. -/
theorem postLoss_and_relPostError_nonneg {s : ℕ} (G_bar G : StaggeredGrid d)
    (T : ButcherTableau s) (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (lesRhs : Θ → G_bar.VelocityField → G_bar.VelocityField)
    (Δt : ℝ) (nUnroll : ℕ) (u₀ : G.VelocityField) (θ : Θ) :
    0 ≤ postLoss G_bar G T Φ F lesRhs Δt nUnroll u₀ θ ∧
      0 ≤ relPostError G_bar G T Φ F lesRhs Δt nUnroll u₀ θ := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      div_nonneg (G_bar.velEuclidNormSq_nonneg _) (G_bar.velEuclidNormSq_nonneg _)),
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      div_nonneg (G_bar.velEuclidNorm_nonneg _) (G_bar.velEuclidNorm_nonneg _))⟩

/-- One-step (`nUnroll = 1`) Forward Euler trajectory residual for $\mathcal{M}_{\mathrm{DIF}}$:
$\bar{v}_1 - \bar{u}_1 = \Delta t \cdot (m(\Phi u_0, \theta) - c(u_0))$. -/
theorem forwardEuler_rollout_one_lesRhsDIF_sub (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (Δt : ℝ) (u₀ : G.VelocityField) :
    forwardEulerTableau.explicitRollout (lesRhsDIF G_bar F_bar m θ) (fun _ ↦ Δt) (Φ u₀) 1 -
        Φ (forwardEulerTableau.explicitRollout
          (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ 1) =
      Δt • (m (Φ u₀) θ - filteredDnsCommutator G_bar G Φ F F_bar u₀) :=
  forwardEuler_rollout_one_closure_sub Φ (fun v ↦ G_bar.chorinProj (F_bar v)) (fun v ↦ m v θ)
    (fun u ↦ G.chorinProj (F u)) (filteredDnsCommutator G_bar G Φ F F_bar) Δt u₀
    (filter_chorinProj_eq_add_filteredDnsCommutator G_bar G Φ F F_bar u₀)

/-- One-step (`nUnroll = 1`) Forward Euler trajectory residual for $\mathcal{M}_{\mathrm{DCF}}$
under a divergence-consistent filter $\Phi$: $\bar{v}_1 - \bar{u}_1 = \Delta t \cdot
\bar{P}(m(\Phi u_0, \theta) - c(u_0))$, which reduces to $\Delta t \cdot (m(\Phi u_0, \theta) -
c(u_0))$ whenever $\bar{D}(m(\Phi u_0, \theta)) = 0$. -/
theorem forwardEuler_rollout_one_lesRhsDCF_sub {G_bar G : StaggeredGrid d}
    {Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField}
    (hΦ : IsDivergenceConsistent G_bar G Φ)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (Δt : ℝ) (u₀ : G.VelocityField) :
    forwardEulerTableau.explicitRollout (lesRhsDCF G_bar F_bar m θ) (fun _ ↦ Δt) (Φ u₀) 1 -
        Φ (forwardEulerTableau.explicitRollout
          (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ 1) =
      Δt • G_bar.chorinProj (m (Φ u₀) θ - filteredDnsCommutator G_bar G Φ F F_bar u₀) ∧
    (G_bar.divOp (m (Φ u₀) θ) = 0 →
      forwardEulerTableau.explicitRollout (lesRhsDCF G_bar F_bar m θ) (fun _ ↦ Δt) (Φ u₀) 1 -
          Φ (forwardEulerTableau.explicitRollout
            (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ 1) =
        Δt • (m (Φ u₀) θ - filteredDnsCommutator G_bar G Φ F F_bar u₀)) := by
  have hproj : forwardEulerTableau.explicitRollout (lesRhsDCF G_bar F_bar m θ)
        (fun _ ↦ Δt) (Φ u₀) 1 -
      Φ (forwardEulerTableau.explicitRollout (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ 1) =
      Δt • G_bar.chorinProj (m (Φ u₀) θ - filteredDnsCommutator G_bar G Φ F F_bar u₀) := by
    rw [forwardEulerTableau_explicitRollout_one_sub_map, lesRhsDCF_def,
      filtered_rhs_eq_chorinProj_add hΦ, ← map_sub, add_sub_add_left_eq_sub]
  refine ⟨hproj, fun hm ↦ ?_⟩
  rw [hproj, map_sub, (G_bar.chorinProj_eq_self_iff _).mpr hm,
    chorinProj_filteredDnsCommutator_eq_self hΦ]

/-- Exact one-step (`nUnroll = 1`) Forward Euler expression for `postLoss` in terms of the squared
commutator-prediction residual $\|m(\Phi u_0, \theta) - c(u_0)\|^2$. -/
theorem postLoss_forwardEuler_one_lesRhsDIF (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (Δt : ℝ) (u₀ : G.VelocityField) :
    let u_bar₁ := Φ (forwardEulerTableau.explicitRollout
      (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ 1)
    postLoss G_bar G forwardEulerTableau Φ F (lesRhsDIF G_bar F_bar m) Δt 1 u₀ θ =
      (Δt ^ 2 * G_bar.velEuclidNormSq
        (m (Φ u₀) θ - filteredDnsCommutator G_bar G Φ F F_bar u₀)) /
          G_bar.velEuclidNormSq u_bar₁ := by
  rw [postLoss_def, Finset.sum_range_one]
  simp only [Nat.cast_one, inv_one, one_mul, zero_add, forwardEuler_rollout_one_lesRhsDIF_sub,
    G_bar.velEuclidNormSq_smul]

/-- Exact proportionality between one-step (`nUnroll = 1`) Forward Euler `postLoss` and singleton
`priorLoss` on $\{u_0\}$ whenever $c(u_0) \neq 0$ (and identically for $\mathcal{M}_{\mathrm{DCF}}$
when $\bar{D}(m(\Phi u_0, \theta)) = 0$ and $\Phi$ is divergence-consistent). -/
theorem postLoss_forwardEuler_one_eq_mul_priorLoss (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (Δt : ℝ) {u₀ : G.VelocityField}
    (hc : filteredDnsCommutator G_bar G Φ F F_bar u₀ ≠ 0) :
    let u_bar₁ := Φ (forwardEulerTableau.explicitRollout
      (fun u ↦ G.chorinProj (F u)) (fun _ ↦ Δt) u₀ 1)
    postLoss G_bar G forwardEulerTableau Φ F (lesRhsDIF G_bar F_bar m) Δt 1 u₀ θ =
      (Δt ^ 2 * G_bar.velEuclidNormSq (filteredDnsCommutator G_bar G Φ F F_bar u₀) /
        G_bar.velEuclidNormSq u_bar₁) *
      priorLoss G_bar G Φ F F_bar m {u₀} θ := by
  intro u_bar₁
  have hc_ne : G_bar.velEuclidNormSq (filteredDnsCommutator G_bar G Φ F F_bar u₀) ≠ 0 :=
    (G_bar.velEuclidNormSq_pos_of_ne_zero hc).ne'
  rw [postLoss_forwardEuler_one_lesRhsDIF, priorLoss_def, Finset.card_singleton,
    Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
  change (Δt ^ 2 * G_bar.velEuclidNormSq
      (m (Φ u₀) θ - filteredDnsCommutator G_bar G Φ F F_bar u₀)) / G_bar.velEuclidNormSq u_bar₁ = _
  field_simp [hc_ne]

/-- Subsampled discrete time average
$\langle q \rangle_s = \frac{1}{n_t / s + 1} \sum_{i = 0}^{n_t / s} q(u_{s i})$ evaluated at
stride `stride` over steps `0, ..., nSteps`. -/
def subsampledTimeAvg {X : Type*} (q : X → ℝ) (traj : ℕ → X) (nSteps stride : ℕ) : ℝ :=
  ((nSteps / stride + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ Finset.range (nSteps / stride + 1), q (traj (stride * i))

lemma subsampledTimeAvg_def {X : Type*} (q : X → ℝ) (traj : ℕ → X) (nSteps stride : ℕ) :
    subsampledTimeAvg q traj nSteps stride =
      ((nSteps / stride + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (nSteps / stride + 1), q (traj (stride * i)) := rfl

lemma subsampledTimeAvg_eq_zero_of_forall {X : Type*} {q : X → ℝ} {traj : ℕ → X}
    (nSteps stride : ℕ) (hq : ∀ k : ℕ, q (traj k) = 0) :
    subsampledTimeAvg q traj nSteps stride = 0 := by
  simp [subsampledTimeAvg, hq]

/-- Table 2 normalized coarse divergence ratio $\frac{\|\bar{D}(\Phi u)\|}{\|\Phi u\|}$. -/
def normDivRatio (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) (u : G.VelocityField) : ℝ :=
  G_bar.pressureEuclidNorm (G_bar.divOp (Φ u)) / G_bar.velEuclidNorm (Φ u)

lemma normDivRatio_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) (u : G.VelocityField) :
    normDivRatio G_bar G Φ u =
      G_bar.pressureEuclidNorm (G_bar.divOp (Φ u)) / G_bar.velEuclidNorm (Φ u) := rfl

/-- Table 2 non-divergence-free filtered velocity ratio
$\frac{\|\Phi u - \bar{P}(\Phi u)\|}{\|\Phi u\|}$. -/
def nonDivFreeVelRatio (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) (u : G.VelocityField) : ℝ :=
  G_bar.velEuclidNorm (Φ u - G_bar.chorinProj (Φ u)) / G_bar.velEuclidNorm (Φ u)

lemma nonDivFreeVelRatio_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) (u : G.VelocityField) :
    nonDivFreeVelRatio G_bar G Φ u =
      G_bar.velEuclidNorm (Φ u - G_bar.chorinProj (Φ u)) / G_bar.velEuclidNorm (Φ u) := rfl

/-- Table 2 non-divergence-free commutator-error ratio
$\frac{\|c(u) - \bar{P} c(u)\|}{\|c(u)\|}$. -/
def nonDivFreeCommRatio (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField) (u : G.VelocityField) : ℝ :=
  let c := filteredDnsCommutator G_bar G Φ F F_bar u
  G_bar.velEuclidNorm (c - G_bar.chorinProj c) / G_bar.velEuclidNorm c

lemma nonDivFreeCommRatio_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField) (u : G.VelocityField) :
    nonDivFreeCommRatio G_bar G Φ F F_bar u =
      let c := filteredDnsCommutator G_bar G Φ F F_bar u
      G_bar.velEuclidNorm (c - G_bar.chorinProj c) / G_bar.velEuclidNorm c := rfl

/-- Table 2 commutator-to-total-filtered-RHS magnitude ratio
$\frac{\|c(u)\|}{\|\bar{P}\bar{F}(\Phi u) + c(u)\|}$. -/
def commRhsRatio (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField) (u : G.VelocityField) : ℝ :=
  let c := filteredDnsCommutator G_bar G Φ F F_bar u
  G_bar.velEuclidNorm c / G_bar.velEuclidNorm (G_bar.chorinProj (F_bar (Φ u)) + c)

lemma commRhsRatio_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField) (u : G.VelocityField) :
    commRhsRatio G_bar G Φ F F_bar u =
      let c := filteredDnsCommutator G_bar G Φ F F_bar u
      G_bar.velEuclidNorm c / G_bar.velEuclidNorm (G_bar.chorinProj (F_bar (Φ u)) + c) := rfl

/-- Table 2 resolved kinetic-energy ratio
$\frac{\|\Phi u\|^2_{\bar{\Omega}}}{\|u\|^2_\Omega}$. -/
def resolvedEnergyRatio (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) (u : G.VelocityField) : ℝ :=
  G_bar.velOmegaNormSq (Φ u) / G.velOmegaNormSq u

lemma resolvedEnergyRatio_def (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField) (u : G.VelocityField) :
    resolvedEnergyRatio G_bar G Φ u = G_bar.velOmegaNormSq (Φ u) / G.velOmegaNormSq u := rfl

/-- Exact vanishing characterizations of the three Table 2 divergence-consistency ratios: each
vanishes if and only if the corresponding coarse field ($\Phi u$ or $c(u)$) is discretely
divergence-free. -/
theorem table2_divergence_ratios_eq_zero_iff (G_bar G : StaggeredGrid d)
    (Φ : G.VelocityField →ₗ[ℝ] G_bar.VelocityField)
    (F : G.VelocityField → G.VelocityField)
    (F_bar : G_bar.VelocityField → G_bar.VelocityField) (u : G.VelocityField) :
    (normDivRatio G_bar G Φ u = 0 ↔ G_bar.divOp (Φ u) = 0) ∧
    (nonDivFreeVelRatio G_bar G Φ u = 0 ↔ G_bar.divOp (Φ u) = 0) ∧
    (nonDivFreeCommRatio G_bar G Φ F F_bar u = 0 ↔
      G_bar.divOp (filteredDnsCommutator G_bar G Φ F F_bar u) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [normDivRatio_def, div_eq_zero_iff, G_bar.pressureEuclidNorm_eq_zero_iff,
      G_bar.velEuclidNorm_eq_zero_iff]
    exact ⟨fun h ↦ h.elim id fun h0 ↦ by rw [h0, map_zero], Or.inl⟩
  · rw [nonDivFreeVelRatio_def, div_eq_zero_iff, G_bar.velEuclidNorm_eq_zero_iff,
      G_bar.velEuclidNorm_eq_zero_iff, sub_eq_zero, eq_comm, G_bar.chorinProj_eq_self_iff]
    exact ⟨fun h ↦ h.elim id fun h0 ↦ by rw [h0, map_zero], Or.inl⟩
  · rw [nonDivFreeCommRatio_def, div_eq_zero_iff, G_bar.velEuclidNorm_eq_zero_iff,
      G_bar.velEuclidNorm_eq_zero_iff, sub_eq_zero, eq_comm, G_bar.chorinProj_eq_self_iff]
    exact ⟨fun h ↦ h.elim id fun h0 ↦ by rw [h0, map_zero], Or.inl⟩

/-- For the face-averaging filter $\Phi^{\mathrm{FA}}$ on any nested coarsening `C`, all three
Table 2 divergence-error ratios vanish identically on every divergence-free fine field $D u = 0$
(and in subsampled time averages along any DNS rollout from $D u_0 = 0$). -/
theorem table2_faceAvgFilter_divergence_ratios_eq_zero {G : StaggeredGrid d}
    (C : GridCoarsening G) (F : G.VelocityField → G.VelocityField)
    (F_bar : C.coarseGrid.VelocityField → C.coarseGrid.VelocityField)
    {u : G.VelocityField} (hu : G.divOp u = 0) :
    normDivRatio C.coarseGrid G C.faceAvgFilter u = 0 ∧
      nonDivFreeVelRatio C.coarseGrid G C.faceAvgFilter u = 0 ∧
      nonDivFreeCommRatio C.coarseGrid G C.faceAvgFilter F F_bar u = 0 := by
  have hiff := table2_divergence_ratios_eq_zero_iff C.coarseGrid G C.faceAvgFilter F F_bar u
  have hdiv : C.coarseGrid.divOp (C.faceAvgFilter u) = 0 :=
    C.isDivergenceConsistent_faceAvgFilter u hu
  have hcomm : C.coarseGrid.divOp
      (filteredDnsCommutator C.coarseGrid G C.faceAvgFilter F F_bar u) = 0 :=
    divOp_filteredDnsCommutator_eq_zero C.isDivergenceConsistent_faceAvgFilter F F_bar u
  exact ⟨hiff.1.mpr hdiv, hiff.2.1.mpr hdiv, hiff.2.2.mpr hcomm⟩

/-- Root-mean-square discrete divergence diagnostic
$\sqrt{\frac{1}{\bar{N}} \sum_I (\bar{D}\bar{v})_I^2}$ tracking divergence evolution on a
staggered grid. -/
def rmsDivergence (G : StaggeredGrid d) (v : G.VelocityField) : ℝ :=
  Real.sqrt ((G.totalCells : ℝ)⁻¹ * ∑ I : G.CellIdx, G.divOp v I ^ 2)

lemma rmsDivergence_def (G : StaggeredGrid d) (v : G.VelocityField) :
    rmsDivergence G v =
      Real.sqrt ((G.totalCells : ℝ)⁻¹ * ∑ I : G.CellIdx, G.divOp v I ^ 2) := rfl

lemma rmsDivergence_nonneg (G : StaggeredGrid d) (v : G.VelocityField) :
    0 ≤ rmsDivergence G v := Real.sqrt_nonneg _

/-- Exact vanishing characterization of `rmsDivergence`: $\mathrm{rmsDivergence}(G, v) = 0$ if and
only if $D v = 0$. -/
@[simp, grind =]
theorem rmsDivergence_eq_zero_iff (G : StaggeredGrid d) (v : G.VelocityField) :
    rmsDivergence G v = 0 ↔ G.divOp v = 0 := by
  have hpos : 0 < (G.totalCells : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr G.totalCells_pos)
  rw [rmsDivergence_def, ← G.pressureEuclidNormSq_def,
    Real.sqrt_eq_zero (mul_nonneg hpos.le (G.pressureEuclidNormSq_nonneg _)),
    mul_eq_zero, or_iff_right hpos.ne', G.pressureEuclidNormSq_eq_zero_iff]

/-- Along any explicit Runge–Kutta rollout of $\mathcal{M}_{\mathrm{DCF}}$ starting from a
divergence-free initial state $\bar{D}\bar{v}_0 = 0$, `rmsDivergence` vanishes identically at every
step $n$. -/
theorem rmsDivergence_explicitRollout_lesRhsDCF_eq_zero {s : ℕ} (T : ButcherTableau s)
    (G_bar : StaggeredGrid d) (F_bar : G_bar.VelocityField → G_bar.VelocityField)
    (m : G_bar.VelocityField → Θ → G_bar.VelocityField) (θ : Θ)
    (Δts : ℕ → ℝ) {v₀ : G_bar.VelocityField} (hv₀ : G_bar.divOp v₀ = 0) (n : ℕ) :
    rmsDivergence G_bar
      (T.explicitRollout (lesRhsDCF G_bar F_bar m θ) Δts v₀ n) = 0 :=
  (rmsDivergence_eq_zero_iff G_bar _).mpr
    (G_bar.divOp_explicitRollout_chorinProj_eq_zero T (fun w ↦ F_bar w + m w θ) Δts hv₀ n)

end ObjectivesAndDiagnostics

end Papers.arxiv_2403_18088
