module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tau-Orthogonal Subgrid-Scale Surrogate and Single-Band Projection

Formalization of the general $d$-QoI tau-orthogonal subgrid-scale (SGS) surrogate framework and
the single-band 2-QoI orthogonal projection block from Rik Hoekstra, Daan Crommelin, and Wouter
Edeling, *Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics*
(`main.tex`, Section 3.1 and Appendix C), developed on an
arbitrary real inner product space `H`.

## Main declarations

- **General $d$-QoI tau-orthogonal projection system**:
  - `Papers.arxiv_2407_14132.IsTauOrthogonalPatterns`,
    `Papers.arxiv_2407_14132.tauSurrogate`,
    `Papers.arxiv_2407_14132.tauCoeff`,
    `Papers.arxiv_2407_14132.tauForcingCoeff`.
  - `Papers.arxiv_2407_14132.inner_tauSurrogate_eq_sum`,
    `Papers.arxiv_2407_14132.inner_tauSurrogate_eq_of_isTauOrthogonalPatterns`,
    `Papers.arxiv_2407_14132.neg_inner_tauSurrogate_tauCoeff`,
    `Papers.arxiv_2407_14132.inner_tauSurrogate_tauForcingCoeff`,
    `Papers.arxiv_2407_14132.tauSurrogate_tauForcingCoeff_eq_neg_tauCoeff`.
  - `Papers.arxiv_2407_14132.tauSurrogate_tauForcingCoeff_add`,
    `Papers.arxiv_2407_14132.tauSurrogate_tauForcingCoeff_smul`,
    `Papers.arxiv_2407_14132.smul_tauSurrogate_tauForcingCoeff_div`.
  - `Papers.arxiv_2407_14132.inner_pattern_eq_zero_iff_linear_system`,
    `Papers.arxiv_2407_14132.isTauOrthogonalPatterns_iff_linear_system`.
- **Single-band 2-QoI orthogonal projection block**:
  - `Papers.arxiv_2407_14132.bandEnergy`,
    `Papers.arxiv_2407_14132.bandEnstrophy`,
    `Papers.arxiv_2407_14132.bandStreamSq`,
    `Papers.arxiv_2407_14132.bandDiscrim`,
    `Papers.arxiv_2407_14132.bandProjCoeff12`,
    `Papers.arxiv_2407_14132.bandProjCoeff21`,
    `Papers.arxiv_2407_14132.bandPattern1`,
    `Papers.arxiv_2407_14132.bandPattern2`,
    `Papers.arxiv_2407_14132.bandAnalyticForcing`.
  - `Papers.arxiv_2407_14132.bandDiscrim_eq_half_gramDet`,
    `Papers.arxiv_2407_14132.bandDiscrim_nonneg`,
    `Papers.arxiv_2407_14132.bandDiscrim_pos_iff`,
    `Papers.arxiv_2407_14132.bandStreamSq_pos_of_bandDiscrim_ne_zero`,
    `Papers.arxiv_2407_14132.bandEnstrophy_pos_of_bandDiscrim_ne_zero`.
  - `Papers.arxiv_2407_14132.inner_omega_bandPattern1`,
    `Papers.arxiv_2407_14132.inner_neg_psi_bandPattern2`,
    `Papers.arxiv_2407_14132.inner_neg_psi_bandPattern1`,
    `Papers.arxiv_2407_14132.inner_omega_bandPattern2`,
    `Papers.arxiv_2407_14132.bandAnalyticForcing_eq_tauForcing`,
    `Papers.arxiv_2407_14132.inner_neg_psi_bandAnalyticForcing`,
    `Papers.arxiv_2407_14132.inner_omega_bandAnalyticForcing`.
  - `Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_band_eq_neg_bandAnalyticForcing`,
    `Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_band_ne_bandAnalyticForcing`,
    `Papers.arxiv_2407_14132.bandWitness_tauCoeff_ne_bandAnalyticForcing`.

## Source correspondence

Coverage of `main.tex`:
- Section 3.1 (`\label{section: TO method}`, `lines 314–423`):
  - Proposed surrogate ansatz (`\label{eq: proposed surrogate}`, `line 319`):
    `Papers.arxiv_2407_14132.tauSurrogate`.
  - QoI ODE expansion (`\label{eq: ODE q3}`, `lines 351–355`):
    `Papers.arxiv_2407_14132.inner_tauSurrogate_eq_sum`.
  - Tau-orthogonality constraint (`\label{eq: orthogonality constr}`, `lines 360–362`) and
    decoupled ODE (`line 366`):
    `Papers.arxiv_2407_14132.IsTauOrthogonalPatterns`,
    `Papers.arxiv_2407_14132.inner_tauSurrogate_eq_of_isTauOrthogonalPatterns`.
  - Unresolved tendency coefficient (`\label{eq: tau in terms of dq}`, `line 371`):
    `Papers.arxiv_2407_14132.tauCoeff`,
    `Papers.arxiv_2407_14132.neg_inner_tauSurrogate_tauCoeff`.
  - Linear combination patterns and closed linear systems (`\label{eq:Pi}`,
    `lines 376–397`): `Papers.arxiv_2407_14132.inner_pattern_eq_zero_iff_linear_system`,
    `Papers.arxiv_2407_14132.isTauOrthogonalPatterns_iff_linear_system`.
  - Nudging predictor-corrector linearity and $\Delta t$ cancellation (`\label{eq:dQu}`,
    `lines 412–420`): `Papers.arxiv_2407_14132.tauForcingCoeff`,
    `Papers.arxiv_2407_14132.tauSurrogate_tauForcingCoeff_add`,
    `Papers.arxiv_2407_14132.tauSurrogate_tauForcingCoeff_smul`,
    `Papers.arxiv_2407_14132.smul_tauSurrogate_tauForcingCoeff_div`.
- Appendix C (`\label{app:analytic}`, `lines 834–895`, single-band 2-QoI block):
  - Single-band squared stream function (`line 894`):
    `Papers.arxiv_2407_14132.bandStreamSq`.
  - Single-band analytic surrogate formula (`lines 883–892`):
    `Papers.arxiv_2407_14132.bandAnalyticForcing`,
    `Papers.arxiv_2407_14132.bandAnalyticForcing_eq_tauForcing`.

## Formalization Notes

In `main.tex`, the sign convention for the surrogate $\tilde{r}$
switches between the PDE formulation with $-\tilde{r}$ (`\label{eq: les2}`, `line 229`;
`\label{eq: ODE q3}`, `line 353`; `\label{eq: tau in terms of dq}`, `line 371`, giving
$\tau_i = -(\mathrm{d}Q_i^u/\mathrm{d}t)/(V_i, R_i P_i)$) and the additive forcing convention
$+\tilde{r}$ used in the nudging step (`line 418`), the analytic surrogate formula in Appendix C
(`lines 884–891`), and the error analysis in Appendix D (`lines 916, 927, 1004`), where
$\tau_i = +(\mathrm{d}Q_i^u/\mathrm{d}t)/(V_i, R_i P_i)$. Consequently, the formula in
Appendix C (`lines 884–891`) equals the exact negation of $\sum_j \tau_j P_j$ computed from
`\label{eq: tau in terms of dq}` (`line 371`). This sign reversal is proved in
`Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_band_eq_neg_bandAnalyticForcing` and witnessed
on a non-degenerate field in
`Papers.arxiv_2407_14132.bandWitness_tauCoeff_ne_bandAnalyticForcing`.
-/

namespace Papers.arxiv_2407_14132

public section

open scoped InnerProductSpace

/-! ### General $d$-QoI Tau-Orthogonal Projection System -/

section GeneralTauOrthogonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonality constraint for a family of $d$ surrogate patterns `P` relative to gradient
vectors `V` and linear scale-selective filters `R`: each pattern `P j` has zero inner product
against `V i` after filtering by `R i` whenever `i ≠ j`. -/
def IsTauOrthogonalPatterns {d : ℕ} (V : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H))
    (P : Fin d → H) : Prop :=
  ∀ i j, i ≠ j → ⟪V i, R i (P j)⟫_ℝ = 0

@[simp, grind =]
lemma isTauOrthogonalPatterns_iff {d : ℕ} {V : Fin d → H} {R : Fin d → (H →ₗ[ℝ] H)}
    {P : Fin d → H} :
    IsTauOrthogonalPatterns V R P ↔ ∀ i j, i ≠ j → ⟪V i, R i (P j)⟫_ℝ = 0 := by
  rfl

/-- The tau-orthogonal subgrid-scale surrogate field $\sum_{j=1}^d \tau_j P_j$ formed from
scalar coefficients `τ` and resolved full-field patterns `P`. -/
def tauSurrogate {d : ℕ} (τ : Fin d → ℝ) (P : Fin d → H) : H :=
  ∑ j, τ j • P j

lemma tauSurrogate_def {d : ℕ} (τ : Fin d → ℝ) (P : Fin d → H) :
    tauSurrogate τ P = ∑ j, τ j • P j := by
  rfl

@[simp]
lemma tauSurrogate_zero_left {d : ℕ} (P : Fin d → H) :
    tauSurrogate (0 : Fin d → ℝ) P = 0 := by
  simp [tauSurrogate_def]

@[simp]
lemma tauSurrogate_neg_left {d : ℕ} (τ : Fin d → ℝ) (P : Fin d → H) :
    tauSurrogate (-τ) P = -tauSurrogate τ P := by
  simp [tauSurrogate_def, Finset.sum_neg_distrib]

@[simp]
lemma tauSurrogate_add_left {d : ℕ} (τ₁ τ₂ : Fin d → ℝ) (P : Fin d → H) :
    tauSurrogate (τ₁ + τ₂) P = tauSurrogate τ₁ P + tauSurrogate τ₂ P := by
  simp [tauSurrogate_def, add_smul, Finset.sum_add_distrib]

@[simp]
lemma tauSurrogate_smul_left {d : ℕ} (a : ℝ) (τ : Fin d → ℝ) (P : Fin d → H) :
    tauSurrogate (a • τ) P = a • tauSurrogate τ P := by
  simp [tauSurrogate_def, mul_smul, Finset.smul_sum]

/-- Surrogate coefficients
$\tau_i = -(\mathrm{d}Q_i^u/\mathrm{d}t) / \langle V_i, R_i P_i\rangle$
under the subtractive SGS convention $-\tilde{r}$ in the filtered vorticity equation. -/
noncomputable def tauCoeff {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) (i : Fin d) : ℝ :=
  -(dQu i) / ⟪V i, R i (P i)⟫_ℝ

lemma tauCoeff_def {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H)) :
    tauCoeff dQu V P R = fun i ↦ -(dQu i) / ⟪V i, R i (P i)⟫_ℝ := by
  rfl

@[simp, grind =]
lemma tauCoeff_apply {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H))
    (i : Fin d) :
    tauCoeff dQu V P R i = -(dQu i) / ⟪V i, R i (P i)⟫_ℝ := by
  rfl

/-- Surrogate coefficients $\tau_i = (\mathrm{d}Q_i^u/\mathrm{d}t) / \langle V_i, R_i P_i\rangle$
under the additive forcing convention $+\tilde{r}$ used in nudging and analytic forcing forms. -/
noncomputable def tauForcingCoeff {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) (i : Fin d) : ℝ :=
  (dQu i) / ⟪V i, R i (P i)⟫_ℝ

lemma tauForcingCoeff_def {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauForcingCoeff dQu V P R = fun i ↦ (dQu i) / ⟪V i, R i (P i)⟫_ℝ := by
  rfl

@[simp, grind =]
lemma tauForcingCoeff_apply {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) (i : Fin d) :
    tauForcingCoeff dQu V P R i = (dQu i) / ⟪V i, R i (P i)⟫_ℝ := by
  rfl

lemma tauCoeff_eq_neg_tauForcingCoeff {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauCoeff dQu V P R = -tauForcingCoeff dQu V P R := by
  ext i
  simp [neg_div]

lemma tauForcingCoeff_eq_neg_tauCoeff {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauForcingCoeff dQu V P R = -tauCoeff dQu V P R := by
  rw [tauCoeff_eq_neg_tauForcingCoeff, neg_neg]

/-- Expansion of the projected QoI tendency $\langle V_i, R_i (\sum_j \tau_j P_j)\rangle$ into a
linear combination of pairwise pattern inner products. -/
theorem inner_tauSurrogate_eq_sum {d : ℕ} (τ : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) (i : Fin d) :
    ⟪V i, R i (tauSurrogate τ P)⟫_ℝ = ∑ j, τ j * ⟪V i, R i (P j)⟫_ℝ := by
  rw [tauSurrogate_def, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_right]

/-- Under tau-orthogonality of the pattern family `P`, the projected tendency for the `i`-th QoI
decouples completely to the single diagonal term $\tau_i \langle V_i, R_i P_i\rangle$. -/
theorem inner_tauSurrogate_eq_of_isTauOrthogonalPatterns {d : ℕ} {τ : Fin d → ℝ}
    {V P : Fin d → H} {R : Fin d → (H →ₗ[ℝ] H)} (hP : IsTauOrthogonalPatterns V R P)
    (i : Fin d) :
    ⟪V i, R i (tauSurrogate τ P)⟫_ℝ = τ i * ⟪V i, R i (P i)⟫_ℝ := by
  rw [inner_tauSurrogate_eq_sum]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rw [hP i j hji.symm, mul_zero]

/-- Exact reproduction of the unresolved QoI tendency under the subtractive SGS convention:
$-\langle V_i, R_i \tilde{r}\rangle = \mathrm{d}Q_i^u/\mathrm{d}t$ whenever the patterns are
tau-orthogonal and the `i`-th diagonal inner product is nonzero. -/
theorem neg_inner_tauSurrogate_tauCoeff {d : ℕ} {dQu : Fin d → ℝ} {V P : Fin d → H}
    {R : Fin d → (H →ₗ[ℝ] H)} (hP : IsTauOrthogonalPatterns V R P) (i : Fin d)
    (hdiag : ⟪V i, R i (P i)⟫_ℝ ≠ 0) :
    -(⟪V i, R i (tauSurrogate (tauCoeff dQu V P R) P)⟫_ℝ) = dQu i := by
  rw [inner_tauSurrogate_eq_of_isTauOrthogonalPatterns hP i, tauCoeff_apply, neg_div,
    neg_mul, neg_neg, div_mul_cancel₀ _ hdiag]

/-- Exact reproduction of the unresolved QoI tendency under the additive forcing convention:
$\langle V_i, R_i \tilde{r}\rangle = \mathrm{d}Q_i^u/\mathrm{d}t$ whenever the patterns are
tau-orthogonal and the `i`-th diagonal inner product is nonzero. -/
theorem inner_tauSurrogate_tauForcingCoeff {d : ℕ} {dQu : Fin d → ℝ} {V P : Fin d → H}
    {R : Fin d → (H →ₗ[ℝ] H)} (hP : IsTauOrthogonalPatterns V R P) (i : Fin d)
    (hdiag : ⟪V i, R i (P i)⟫_ℝ ≠ 0) :
    ⟪V i, R i (tauSurrogate (tauForcingCoeff dQu V P R) P)⟫_ℝ = dQu i := by
  rw [inner_tauSurrogate_eq_of_isTauOrthogonalPatterns hP i, tauForcingCoeff_apply,
    div_mul_cancel₀ _ hdiag]

/-- Exact sign relation between the additive forcing surrogate and the subtractive SGS
surrogate. -/
theorem tauSurrogate_tauForcingCoeff_eq_neg_tauCoeff {d : ℕ} (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauSurrogate (tauForcingCoeff dQu V P R) P = -tauSurrogate (tauCoeff dQu V P R) P := by
  rw [tauForcingCoeff_eq_neg_tauCoeff, tauSurrogate_neg_left]

/-- Additivity of the additive-forcing tau-orthogonal surrogate in the target tendency `dQu`. -/
theorem tauSurrogate_tauForcingCoeff_add {d : ℕ} (dQu₁ dQu₂ : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauSurrogate (tauForcingCoeff (dQu₁ + dQu₂) V P R) P =
      tauSurrogate (tauForcingCoeff dQu₁ V P R) P +
        tauSurrogate (tauForcingCoeff dQu₂ V P R) P := by
  have h : tauForcingCoeff (dQu₁ + dQu₂) V P R =
      tauForcingCoeff dQu₁ V P R + tauForcingCoeff dQu₂ V P R := by
    ext i
    simp [add_div]
  rw [h, tauSurrogate_add_left]

/-- Homogeneity of the additive-forcing tau-orthogonal surrogate in the target tendency `dQu`. -/
theorem tauSurrogate_tauForcingCoeff_smul {d : ℕ} (a : ℝ) (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauSurrogate (tauForcingCoeff (a • dQu) V P R) P =
      a • tauSurrogate (tauForcingCoeff dQu V P R) P := by
  have h : tauForcingCoeff (a • dQu) V P R = a • tauForcingCoeff dQu V P R := by
    ext i
    simp [mul_div_assoc]
  rw [h, tauSurrogate_smul_left]

/-- Additivity of the subtractive-SGS tau-orthogonal surrogate in the target tendency `dQu`. -/
theorem tauSurrogate_tauCoeff_add {d : ℕ} (dQu₁ dQu₂ : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauSurrogate (tauCoeff (dQu₁ + dQu₂) V P R) P =
      tauSurrogate (tauCoeff dQu₁ V P R) P + tauSurrogate (tauCoeff dQu₂ V P R) P := by
  rw [tauCoeff_eq_neg_tauForcingCoeff, tauCoeff_eq_neg_tauForcingCoeff,
    tauCoeff_eq_neg_tauForcingCoeff, tauSurrogate_neg_left, tauSurrogate_neg_left,
    tauSurrogate_neg_left, tauSurrogate_tauForcingCoeff_add, neg_add]

/-- Homogeneity of the subtractive-SGS tau-orthogonal surrogate in the target tendency `dQu`. -/
theorem tauSurrogate_tauCoeff_smul {d : ℕ} (a : ℝ) (dQu : Fin d → ℝ) (V P : Fin d → H)
    (R : Fin d → (H →ₗ[ℝ] H)) :
    tauSurrogate (tauCoeff (a • dQu) V P R) P = a • tauSurrogate (tauCoeff dQu V P R) P := by
  rw [tauCoeff_eq_neg_tauForcingCoeff, tauCoeff_eq_neg_tauForcingCoeff,
    tauSurrogate_neg_left, tauSurrogate_neg_left, tauSurrogate_tauForcingCoeff_smul, smul_neg]

/-- Time-step cancellation in the predictor-corrector nudging update: multiplying the
surrogate evaluated at the discrete tendency $\Delta Q_i / \Delta t$ by a nonzero time step
$\Delta t$ recovers the surrogate evaluated directly at $\Delta Q$. -/
theorem smul_tauSurrogate_tauForcingCoeff_div {d : ℕ} {Δt : ℝ} (hΔt : Δt ≠ 0)
    (ΔQ : Fin d → ℝ) (V P : Fin d → H) (R : Fin d → (H →ₗ[ℝ] H)) :
    Δt • tauSurrogate (tauForcingCoeff (fun i ↦ ΔQ i / Δt) V P R) P =
      tauSurrogate (tauForcingCoeff ΔQ V P R) P := by
  have hfun : (fun i ↦ ΔQ i / Δt) = Δt⁻¹ • ΔQ := by
    ext i
    simp [div_eq_inv_mul]
  rw [hfun, tauSurrogate_tauForcingCoeff_smul, smul_smul, mul_inv_cancel₀ hΔt, one_smul]

/-- Linear-system characterization of the orthogonality constraints for a single pattern
$P_i = \sum_k c_{i,k} T_k$ normalized by $c_{i,i} = 1$. -/
theorem inner_pattern_eq_zero_iff_linear_system {d : ℕ} {V T P : Fin d → H}
    {R : Fin d → (H →ₗ[ℝ] H)} {c : Fin d → Fin d → ℝ} {i : Fin d}
    (hP : P i = ∑ k, c i k • T k) (hc : c i i = 1) :
    (∀ j, j ≠ i → ⟪V j, R j (P i)⟫_ℝ = 0) ↔
      ∀ j, j ≠ i →
        ⟪V j, R j (T i)⟫_ℝ + ∑ k ∈ Finset.univ.erase i, c i k * ⟪V j, R j (T k)⟫_ℝ = 0 := by
  have hinner : ∀ j, ⟪V j, R j (P i)⟫_ℝ =
      ⟪V j, R j (T i)⟫_ℝ + ∑ k ∈ Finset.univ.erase i, c i k * ⟪V j, R j (T k)⟫_ℝ := by
    intro j
    rw [hP, map_sum, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [map_smul, real_inner_smul_right, hc, one_mul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
  exact ⟨fun h j hji ↦ by rw [← hinner j]; exact h j hji,
    fun h j hji ↦ by rw [hinner j]; exact h j hji⟩

/-- Global linear-system characterization of `IsTauOrthogonalPatterns` for basis-expanded
patterns $P_i = \sum_k c_{i,k} T_k$ normalized by $c_{i,i} = 1$. -/
theorem isTauOrthogonalPatterns_iff_linear_system {d : ℕ} {V T P : Fin d → H}
    {R : Fin d → (H →ₗ[ℝ] H)} {c : Fin d → Fin d → ℝ}
    (hP : ∀ i, P i = ∑ k, c i k • T k) (hc : ∀ i, c i i = 1) :
    IsTauOrthogonalPatterns V R P ↔
      ∀ i j, j ≠ i →
        ⟪V j, R j (T i)⟫_ℝ + ∑ k ∈ Finset.univ.erase i, c i k * ⟪V j, R j (T k)⟫_ℝ = 0 := by
  constructor
  · intro h i
    exact (inner_pattern_eq_zero_iff_linear_system (hP i) (hc i)).mp fun j hji ↦ h j i hji
  · intro h i j hij
    exact (inner_pattern_eq_zero_iff_linear_system (hP j) (hc j)).mpr (h j) i hij

end GeneralTauOrthogonal

/-! ### Single-Band 2-QoI Orthogonal Projection Block -/

section SingleBandBlock

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Band-filtered kinetic energy $E = -\frac{1}{2}\langle \psi, \omega\rangle$. -/
noncomputable def bandEnergy (ψ ω : H) : ℝ :=
  -(1 / 2 : ℝ) * ⟪ψ, ω⟫_ℝ

lemma bandEnergy_def (ψ ω : H) : bandEnergy ψ ω = -(1 / 2 : ℝ) * ⟪ψ, ω⟫_ℝ := by
  rfl

/-- Band-filtered enstrophy $Z = \frac{1}{2}\langle \omega, \omega\rangle$. -/
noncomputable def bandEnstrophy (ω : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪ω, ω⟫_ℝ

lemma bandEnstrophy_def (ω : H) : bandEnstrophy ω = (1 / 2 : ℝ) * ⟪ω, ω⟫_ℝ := by
  rfl

/-- Band-filtered squared stream function $S = \frac{1}{2}\langle \psi, \psi\rangle$. -/
noncomputable def bandStreamSq (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪ψ, ψ⟫_ℝ

lemma bandStreamSq_def (ψ : H) : bandStreamSq ψ = (1 / 2 : ℝ) * ⟪ψ, ψ⟫_ℝ := by
  rfl

/-- Single-band Gram discriminant $2SZ - 2E^2$ appearing in the denominator of the analytic
tau-orthogonal surrogate. -/
noncomputable def bandDiscrim (ψ ω : H) : ℝ :=
  2 * bandStreamSq ψ * bandEnstrophy ω - 2 * (bandEnergy ψ ω) ^ 2

lemma bandDiscrim_def (ψ ω : H) :
    bandDiscrim ψ ω = 2 * bandStreamSq ψ * bandEnstrophy ω - 2 * (bandEnergy ψ ω) ^ 2 := by
  rfl

/-- Non-negativity of the band enstrophy $Z = \frac{1}{2}\langle \omega, \omega\rangle$. -/
theorem bandEnstrophy_nonneg (ω : H) : 0 ≤ bandEnstrophy ω := by
  rw [bandEnstrophy_def]
  exact mul_nonneg (by norm_num) (real_inner_self_nonneg)

/-- Non-negativity of the band squared stream function
$S = \frac{1}{2}\langle \psi, \psi\rangle$. -/
theorem bandStreamSq_nonneg (ψ : H) : 0 ≤ bandStreamSq ψ := by
  rw [bandStreamSq_def]
  exact mul_nonneg (by norm_num) (real_inner_self_nonneg)

/-- Identity expressing `bandDiscrim ψ ω` as half the $2 \times 2$ Gram determinant
$\frac{1}{2}(\langle \psi, \psi\rangle \langle \omega, \omega\rangle -
\langle \psi, \omega\rangle^2)$. -/
theorem bandDiscrim_eq_half_gramDet (ψ ω : H) :
    bandDiscrim ψ ω = (1 / 2 : ℝ) * (⟪ψ, ψ⟫_ℝ * ⟪ω, ω⟫_ℝ - ⟪ψ, ω⟫_ℝ ^ 2) := by
  rw [bandDiscrim_def, bandStreamSq_def, bandEnstrophy_def, bandEnergy_def]
  ring

/-- Non-negativity of `bandDiscrim ψ ω` by the Cauchy-Schwarz inequality. -/
theorem bandDiscrim_nonneg (ψ ω : H) : 0 ≤ bandDiscrim ψ ω := by
  rw [bandDiscrim_eq_half_gramDet]
  have hcs : ⟪ψ, ω⟫_ℝ ^ 2 ≤ ⟪ψ, ψ⟫_ℝ * ⟪ω, ω⟫_ℝ := by
    have h := real_inner_mul_inner_self_le ψ ω
    linarith [sq ⟪ψ, ω⟫_ℝ]
  linarith

/-- Strict positivity of `bandDiscrim ψ ω` holds if and only if the Cauchy-Schwarz inequality for
`ψ` and `ω` is strict. -/
theorem bandDiscrim_pos_iff (ψ ω : H) :
    0 < bandDiscrim ψ ω ↔ ⟪ψ, ω⟫_ℝ ^ 2 < ⟪ψ, ψ⟫_ℝ * ⟪ω, ω⟫_ℝ := by
  rw [bandDiscrim_eq_half_gramDet]
  constructor <;> intro h <;> linarith

/-- A nonzero single-band discriminant forces strictly positive squared stream function
$S > 0$. -/
theorem bandStreamSq_pos_of_bandDiscrim_ne_zero {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) :
    0 < bandStreamSq ψ := by
  have hDpos : 0 < bandDiscrim ψ ω := lt_of_le_of_ne (bandDiscrim_nonneg ψ ω) hD.symm
  have hprod : 0 < bandStreamSq ψ * bandEnstrophy ω := by
    have hsq : 0 ≤ (bandEnergy ψ ω) ^ 2 := sq_nonneg _
    rw [bandDiscrim_def] at hDpos
    linarith
  rcases eq_or_lt_of_le (bandStreamSq_nonneg ψ) with h0 | hpos
  · exfalso
    rw [← h0, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  · exact hpos

/-- A nonzero single-band discriminant forces nonzero squared stream function $S \neq 0$. -/
theorem bandStreamSq_ne_zero_of_bandDiscrim_ne_zero {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) :
    bandStreamSq ψ ≠ 0 :=
  ne_of_gt (bandStreamSq_pos_of_bandDiscrim_ne_zero hD)

/-- A nonzero single-band discriminant forces strictly positive enstrophy $Z > 0$. -/
theorem bandEnstrophy_pos_of_bandDiscrim_ne_zero {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) :
    0 < bandEnstrophy ω := by
  have hDpos : 0 < bandDiscrim ψ ω := lt_of_le_of_ne (bandDiscrim_nonneg ψ ω) hD.symm
  have hprod : 0 < bandStreamSq ψ * bandEnstrophy ω := by
    have hsq : 0 ≤ (bandEnergy ψ ω) ^ 2 := sq_nonneg _
    rw [bandDiscrim_def] at hDpos
    linarith
  rcases eq_or_lt_of_le (bandEnstrophy_nonneg ω) with h0 | hpos
  · exfalso
    rw [← h0, mul_zero] at hprod
    exact lt_irrefl 0 hprod
  · exact hpos

/-- A nonzero single-band discriminant forces nonzero enstrophy $Z \neq 0$. -/
theorem bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) :
    bandEnstrophy ω ≠ 0 :=
  ne_of_gt (bandEnstrophy_pos_of_bandDiscrim_ne_zero hD)

/-- Orthogonal projection coefficient $c_{12} = -E/Z$ making the energy pattern orthogonal to
$\omega$. -/
noncomputable def bandProjCoeff12 (ψ ω : H) : ℝ :=
  -(bandEnergy ψ ω) / bandEnstrophy ω

lemma bandProjCoeff12_def (ψ ω : H) :
    bandProjCoeff12 ψ ω = -(bandEnergy ψ ω) / bandEnstrophy ω := by
  rfl

/-- Orthogonal projection coefficient $c_{21} = -E/S$ making the enstrophy pattern orthogonal to
$-\psi$. -/
noncomputable def bandProjCoeff21 (ψ ω : H) : ℝ :=
  -(bandEnergy ψ ω) / bandStreamSq ψ

lemma bandProjCoeff21_def (ψ ω : H) :
    bandProjCoeff21 ψ ω = -(bandEnergy ψ ω) / bandStreamSq ψ := by
  rfl

/-- First single-band orthogonal pattern $P_1 = -\psi - (E/Z)\omega$. -/
noncomputable def bandPattern1 (ψ ω : H) : H :=
  -ψ - (bandEnergy ψ ω / bandEnstrophy ω) • ω

lemma bandPattern1_def (ψ ω : H) :
    bandPattern1 ψ ω = -ψ - (bandEnergy ψ ω / bandEnstrophy ω) • ω := by
  rfl

/-- Second single-band orthogonal pattern $P_2 = \omega + (E/S)\psi$. -/
noncomputable def bandPattern2 (ψ ω : H) : H :=
  ω + (bandEnergy ψ ω / bandStreamSq ψ) • ψ

lemma bandPattern2_def (ψ ω : H) :
    bandPattern2 ψ ω = ω + (bandEnergy ψ ω / bandStreamSq ψ) • ψ := by
  rfl

/-- Expansion of `bandPattern1 ψ ω` as $(- \psi) + c_{12} \omega$. -/
theorem bandPattern1_eq_linear_comb (ψ ω : H) :
    bandPattern1 ψ ω = -ψ + bandProjCoeff12 ψ ω • ω := by
  rw [bandPattern1_def, bandProjCoeff12_def, neg_div, neg_smul, sub_eq_add_neg]

/-- Expansion of `bandPattern2 ψ ω` as $\omega + c_{21}(-\psi)$. -/
theorem bandPattern2_eq_linear_comb (ψ ω : H) :
    bandPattern2 ψ ω = ω + bandProjCoeff21 ψ ω • (-ψ) := by
  rw [bandPattern2_def, bandProjCoeff21_def, neg_div, neg_smul, smul_neg, neg_neg]

/-- Orthogonality of the first single-band pattern to $\omega$ when $Z \neq 0$. -/
theorem inner_omega_bandPattern1 {ψ ω : H} (hZ : bandEnstrophy ω ≠ 0) :
    ⟪ω, bandPattern1 ψ ω⟫_ℝ = 0 := by
  have hω : ⟪ω, ω⟫_ℝ = 2 * bandEnstrophy ω := by rw [bandEnstrophy_def]; ring
  have hψω : ⟪ω, ψ⟫_ℝ = -2 * bandEnergy ψ ω := by
    rw [real_inner_comm, bandEnergy_def]
    ring
  rw [bandPattern1_def, inner_sub_right, inner_neg_right, real_inner_smul_right, hψω, hω]
  field_simp [hZ]
  ring

/-- Orthogonality of the second single-band pattern to $-\psi$ when $S \neq 0$. -/
theorem inner_neg_psi_bandPattern2 {ψ ω : H} (hS : bandStreamSq ψ ≠ 0) :
    ⟪-ψ, bandPattern2 ψ ω⟫_ℝ = 0 := by
  have hψ : ⟪ψ, ψ⟫_ℝ = 2 * bandStreamSq ψ := by rw [bandStreamSq_def]; ring
  have hψω : ⟪ψ, ω⟫_ℝ = -2 * bandEnergy ψ ω := by rw [bandEnergy_def]; ring
  rw [bandPattern2_def, inner_neg_left, inner_add_right, real_inner_smul_right, hψω, hψ]
  field_simp [hS]
  ring

/-- Exact diagonal inner product $\langle -\psi, P_1\rangle = (2SZ - 2E^2)/Z$ when $Z \neq 0$. -/
theorem inner_neg_psi_bandPattern1 {ψ ω : H} (hZ : bandEnstrophy ω ≠ 0) :
    ⟪-ψ, bandPattern1 ψ ω⟫_ℝ = bandDiscrim ψ ω / bandEnstrophy ω := by
  have hψ : ⟪ψ, ψ⟫_ℝ = 2 * bandStreamSq ψ := by rw [bandStreamSq_def]; ring
  have hψω : ⟪ψ, ω⟫_ℝ = -2 * bandEnergy ψ ω := by rw [bandEnergy_def]; ring
  rw [bandPattern1_def, inner_neg_left, inner_sub_right, inner_neg_right, real_inner_smul_right,
    hψ, hψω, bandDiscrim_def]
  field_simp [hZ]
  ring

/-- Exact diagonal inner product $\langle \omega, P_2\rangle = (2SZ - 2E^2)/S$ when $S \neq 0$. -/
theorem inner_omega_bandPattern2 {ψ ω : H} (hS : bandStreamSq ψ ≠ 0) :
    ⟪ω, bandPattern2 ψ ω⟫_ℝ = bandDiscrim ψ ω / bandStreamSq ψ := by
  have hω : ⟪ω, ω⟫_ℝ = 2 * bandEnstrophy ω := by rw [bandEnstrophy_def]; ring
  have hψω : ⟪ω, ψ⟫_ℝ = -2 * bandEnergy ψ ω := by
    rw [real_inner_comm, bandEnergy_def]
    ring
  rw [bandPattern2_def, inner_add_right, real_inner_smul_right, hω, hψω, bandDiscrim_def]
  field_simp [hS]
  ring

/-- Analytic single-band tau-orthogonal forcing expression for energy tendency `dQ₁` and enstrophy
tendency `dQ₂`. -/
noncomputable def bandAnalyticForcing (dQ₁ dQ₂ : ℝ) (ψ ω : H) : H :=
  -(dQ₁ * (bandEnstrophy ω / bandDiscrim ψ ω)) •
      (ψ + (bandEnergy ψ ω / bandEnstrophy ω) • ω) +
    (dQ₂ * (bandStreamSq ψ / bandDiscrim ψ ω)) •
      (ω + (bandEnergy ψ ω / bandStreamSq ψ) • ψ)

lemma bandAnalyticForcing_def (dQ₁ dQ₂ : ℝ) (ψ ω : H) :
    bandAnalyticForcing dQ₁ dQ₂ ψ ω =
      -(dQ₁ * (bandEnstrophy ω / bandDiscrim ψ ω)) •
          (ψ + (bandEnergy ψ ω / bandEnstrophy ω) • ω) +
        (dQ₂ * (bandStreamSq ψ / bandDiscrim ψ ω)) •
          (ω + (bandEnergy ψ ω / bandStreamSq ψ) • ψ) := by
  rfl

/-- Equivalence between `bandAnalyticForcing` and the additive-forcing linear combination of
`bandPattern1` and `bandPattern2` whenever `bandDiscrim ψ ω ≠ 0`. -/
theorem bandAnalyticForcing_eq_tauForcing {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) (dQ₁ dQ₂ : ℝ) :
    bandAnalyticForcing dQ₁ dQ₂ ψ ω =
      (dQ₁ / ⟪-ψ, bandPattern1 ψ ω⟫_ℝ) • bandPattern1 ψ ω +
        (dQ₂ / ⟪ω, bandPattern2 ψ ω⟫_ℝ) • bandPattern2 ψ ω := by
  have hZ : bandEnstrophy ω ≠ 0 := bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD
  have hS : bandStreamSq ψ ≠ 0 := bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD
  rw [bandAnalyticForcing_def, inner_neg_psi_bandPattern1 hZ, inner_omega_bandPattern2 hS]
  have hP1 : bandPattern1 ψ ω = -(ψ + (bandEnergy ψ ω / bandEnstrophy ω) • ω) := by
    rw [bandPattern1_def, neg_add, sub_eq_add_neg]
  have hP2 : bandPattern2 ψ ω = ω + (bandEnergy ψ ω / bandStreamSq ψ) • ψ :=
    bandPattern2_def ψ ω
  have hc1 : dQ₁ / (bandDiscrim ψ ω / bandEnstrophy ω) =
      dQ₁ * (bandEnstrophy ω / bandDiscrim ψ ω) := by
    field_simp [hD, hZ]
  have hc2 : dQ₂ / (bandDiscrim ψ ω / bandStreamSq ψ) =
      dQ₂ * (bandStreamSq ψ / bandDiscrim ψ ω) := by
    field_simp [hD, hS]
  rw [hP1, hP2, hc1, hc2, smul_neg, neg_smul]

/-- Exact energy tendency reproduction by `bandAnalyticForcing` whenever `bandDiscrim ψ ω ≠ 0`. -/
theorem inner_neg_psi_bandAnalyticForcing {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) (dQ₁ dQ₂ : ℝ) :
    ⟪-ψ, bandAnalyticForcing dQ₁ dQ₂ ψ ω⟫_ℝ = dQ₁ := by
  have hZ : bandEnstrophy ω ≠ 0 := bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD
  have hS : bandStreamSq ψ ≠ 0 := bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD
  have hdiag : ⟪-ψ, bandPattern1 ψ ω⟫_ℝ ≠ 0 := by
    rw [inner_neg_psi_bandPattern1 hZ]
    exact div_ne_zero hD hZ
  rw [bandAnalyticForcing_eq_tauForcing hD, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_neg_psi_bandPattern2 hS, mul_zero, add_zero,
    div_mul_cancel₀ _ hdiag]

/-- Exact enstrophy tendency reproduction by `bandAnalyticForcing` whenever
`bandDiscrim ψ ω ≠ 0`. -/
theorem inner_omega_bandAnalyticForcing {ψ ω : H} (hD : bandDiscrim ψ ω ≠ 0) (dQ₁ dQ₂ : ℝ) :
    ⟪ω, bandAnalyticForcing dQ₁ dQ₂ ψ ω⟫_ℝ = dQ₂ := by
  have hZ : bandEnstrophy ω ≠ 0 := bandEnstrophy_ne_zero_of_bandDiscrim_ne_zero hD
  have hS : bandStreamSq ψ ≠ 0 := bandStreamSq_ne_zero_of_bandDiscrim_ne_zero hD
  have hdiag : ⟪ω, bandPattern2 ψ ω⟫_ℝ ≠ 0 := by
    rw [inner_omega_bandPattern2 hS]
    exact div_ne_zero hD hS
  rw [bandAnalyticForcing_eq_tauForcing hD, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_omega_bandPattern1 hZ, mul_zero, zero_add,
    div_mul_cancel₀ _ hdiag]

/-- Sign reversal between the subtractive-SGS surrogate built with `tauCoeff` and the single-band
analytic forcing `bandAnalyticForcing`: the two expressions are exact negatives of one another. -/
theorem tauSurrogate_tauCoeff_band_eq_neg_bandAnalyticForcing {ψ ω : H}
    (hD : bandDiscrim ψ ω ≠ 0) (dQ₁ dQ₂ : ℝ) :
    tauSurrogate
        (tauCoeff ![dQ₁, dQ₂] ![-ψ, ω] ![bandPattern1 ψ ω, bandPattern2 ψ ω]
          ![LinearMap.id, LinearMap.id])
        ![bandPattern1 ψ ω, bandPattern2 ψ ω] =
      -bandAnalyticForcing dQ₁ dQ₂ ψ ω := by
  have hfor :
      tauSurrogate
          (tauForcingCoeff ![dQ₁, dQ₂] ![-ψ, ω] ![bandPattern1 ψ ω, bandPattern2 ψ ω]
            ![LinearMap.id, LinearMap.id])
          ![bandPattern1 ψ ω, bandPattern2 ψ ω] =
        bandAnalyticForcing dQ₁ dQ₂ ψ ω := by
    rw [bandAnalyticForcing_eq_tauForcing hD, tauSurrogate_def, Fin.sum_univ_two]
    simp
  rw [← hfor, tauSurrogate_tauForcingCoeff_eq_neg_tauCoeff, neg_neg]

/-- Whenever `bandDiscrim ψ ω ≠ 0` and `(dQ₁, dQ₂) ≠ (0, 0)`, the subtractive-SGS surrogate built
with `tauCoeff` is strictly distinct from `bandAnalyticForcing`. -/
theorem tauSurrogate_tauCoeff_band_ne_bandAnalyticForcing {ψ ω : H}
    (hD : bandDiscrim ψ ω ≠ 0) {dQ₁ dQ₂ : ℝ} (hdQ : dQ₁ ≠ 0 ∨ dQ₂ ≠ 0) :
    tauSurrogate
        (tauCoeff ![dQ₁, dQ₂] ![-ψ, ω] ![bandPattern1 ψ ω, bandPattern2 ψ ω]
          ![LinearMap.id, LinearMap.id])
        ![bandPattern1 ψ ω, bandPattern2 ψ ω] ≠
      bandAnalyticForcing dQ₁ dQ₂ ψ ω := by
  rw [tauSurrogate_tauCoeff_band_eq_neg_bandAnalyticForcing hD]
  intro heq
  have hzero : bandAnalyticForcing dQ₁ dQ₂ ψ ω = 0 := by
    have h2 : (2 : ℝ) • bandAnalyticForcing dQ₁ dQ₂ ψ ω = 0 := by
      rw [two_smul]
      calc
        bandAnalyticForcing dQ₁ dQ₂ ψ ω + bandAnalyticForcing dQ₁ dQ₂ ψ ω =
            bandAnalyticForcing dQ₁ dQ₂ ψ ω + -bandAnalyticForcing dQ₁ dQ₂ ψ ω := by
          rw [heq]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rcases hdQ with h1 | h2
  · have := inner_neg_psi_bandAnalyticForcing hD dQ₁ dQ₂
    rw [hzero, inner_zero_right] at this
    exact h1 this.symm
  · have := inner_omega_bandAnalyticForcing hD dQ₁ dQ₂
    rw [hzero, inner_zero_right] at this
    exact h2 this.symm

/-- Non-degenerate two-mode stream function witness in `EuclideanSpace ℝ (Fin 2)` with unit
amplitude on modes $k_1 = 1$ and $k_2 = 2$. -/
def bandWitnessPsi : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

lemma bandWitnessPsi_def : bandWitnessPsi = WithLp.toLp 2 ![1, 1] := by
  rfl

/-- Non-degenerate two-mode vorticity witness in `EuclideanSpace ℝ (Fin 2)` satisfying
$\omega_k = -k^2 \psi_k$ for $k_1 = 1$ and $k_2 = 2$. -/
def bandWitnessOmega : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1, -4]

lemma bandWitnessOmega_def : bandWitnessOmega = WithLp.toLp 2 ![-1, -4] := by
  rfl

/-- The two-mode witness has strictly positive band discriminant `bandDiscrim = 9 / 2 > 0`. -/
theorem bandDiscrim_bandWitness_pos :
    0 < bandDiscrim bandWitnessPsi bandWitnessOmega := by
  rw [bandDiscrim_eq_half_gramDet]
  have hψψ : ⟪bandWitnessPsi, bandWitnessPsi⟫_ℝ = 2 := by
    rw [bandWitnessPsi_def, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hωω : ⟪bandWitnessOmega, bandWitnessOmega⟫_ℝ = 17 := by
    rw [bandWitnessOmega_def, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hψω : ⟪bandWitnessPsi, bandWitnessOmega⟫_ℝ = -5 := by
    simp [bandWitnessPsi_def, bandWitnessOmega_def, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  rw [hψψ, hωω, hψω]
  norm_num

/-- Concrete non-degenerate witness in `EuclideanSpace ℝ (Fin 2)` showing that the `tauCoeff`
surrogate and `bandAnalyticForcing` differ for every nonzero tendency pair `(dQ₁, dQ₂)`. -/
theorem bandWitness_tauCoeff_ne_bandAnalyticForcing {dQ₁ dQ₂ : ℝ} (hdQ : dQ₁ ≠ 0 ∨ dQ₂ ≠ 0) :
    tauSurrogate
        (tauCoeff ![dQ₁, dQ₂] ![-bandWitnessPsi, bandWitnessOmega]
          ![bandPattern1 bandWitnessPsi bandWitnessOmega,
            bandPattern2 bandWitnessPsi bandWitnessOmega]
          ![LinearMap.id, LinearMap.id])
        ![bandPattern1 bandWitnessPsi bandWitnessOmega,
          bandPattern2 bandWitnessPsi bandWitnessOmega] ≠
      bandAnalyticForcing dQ₁ dQ₂ bandWitnessPsi bandWitnessOmega :=
  tauSurrogate_tauCoeff_band_ne_bandAnalyticForcing (ne_of_gt bandDiscrim_bandWitness_pos) hdQ

end SingleBandBlock

end

end Papers.arxiv_2407_14132
