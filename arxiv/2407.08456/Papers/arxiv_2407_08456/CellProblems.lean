module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08456.CellCalculus

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Leading-Order and First-Order Periodic Cell Problems

Formalizes the unified zero-mean periodic cell-problem predicate `IsCellSol`, the leading-order
effective coefficients (`sigma0`, `gamma0`, `W0`), the leading-order and first-order Model 1 cell
problems (`P`, `Q`, `R`, `S`, `V`, `A`) from Appendix A.1–A.2 of `arXiv:2407.08456v1`, their
existence and uniqueness, the Appendix A integration-by-parts identities (`eq_IPP1`, `eq_IPP2`,
`eq_IPP4`, `eq_IPP6`, `eq_IPP8`), and the single-parameter reductions used in Sections 4.5 and 5.2.

## Main declarations

* `Papers.arxiv_2407_08456.IsCellSol`: unified zero-mean piecewise-$C^1$ $1$-periodic
  cell-problem predicate.
* `Papers.arxiv_2407_08456.sigma0`, `Papers.arxiv_2407_08456.gamma0`,
  `Papers.arxiv_2407_08456.W0`: leading-order effective coefficients
  (`\eqref{effective_parameters_zero_order}`).
* `Papers.arxiv_2407_08456.IsCellP`, `Papers.arxiv_2407_08456.IsCellQ`: leading-order
  cell problems (`\eqref{cell_pb_P}`, `\eqref{cell_pb_Q}`).
* `Papers.arxiv_2407_08456.IsCellR`, `Papers.arxiv_2407_08456.IsCellS`,
  `Papers.arxiv_2407_08456.IsCellV`, `Papers.arxiv_2407_08456.IsCellA`: first-order
  Model 1 cell problems (`\eqref{cell_pb_R}`–`\eqref{cell_pb_A}`).
* `Papers.arxiv_2407_08456.eq_IPP1`, `eq_IPP2`, `eq_IPP4`, `eq_IPP6`, `eq_IPP8`:
  Appendix A integration-by-parts identities.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Eq. `\eqref{effective_parameters_zero_order}` (L422): `sigma0`, `gamma0`, `W0`.
  * Appendix `\ref{app:cell_leading}` (L1018–L1050): `IsCellP`, `IsCellQ`,
    `sigma_mul_P'_add_one_eq_sigma0`, `eq_IPP1`.
  * Appendix `\ref{app:cell_first}` (L1051–L1113): `IsCellR`–`IsCellA`, `eq_IPP2`–`eq_IPP8`.
-/

public section

namespace Papers.arxiv_2407_08456

open MeasureTheory Set

/-! ### 1. General Cell-Problem Predicate and Master Integration by Parts -/

section CellSolAPI

/-- Unified predicate for a zero-mean piecewise-$C^1$ $1$-periodic solution $u$ of
$(\sigma u' + \text{shift})' = \text{rhs}$ with continuous $1$-periodic flux. -/
def IsCellSol (B : Finset ℝ) (σ shift rhs u u' : ℝ → ℝ) : Prop :=
  IsPiecewiseC1Periodic B u u' ∧ unitMean u = 0 ∧
    IsPiecewiseC1Periodic B (fun y ↦ σ y * u' y + shift y) rhs

theorem isCellSol_def (B : Finset ℝ) (σ shift rhs u u' : ℝ → ℝ) :
    IsCellSol B σ shift rhs u u' = (IsPiecewiseC1Periodic B u u' ∧ unitMean u = 0 ∧
      IsPiecewiseC1Periodic B (fun y ↦ σ y * u' y + shift y) rhs) := by
  unfold IsCellSol; rfl

@[simp]
theorem isCellSol_iff {B : Finset ℝ} {σ shift rhs u u' : ℝ → ℝ} :
    IsCellSol B σ shift rhs u u' ↔ IsPiecewiseC1Periodic B u u' ∧ unitMean u = 0 ∧
      IsPiecewiseC1Periodic B (fun y ↦ σ y * u' y + shift y) rhs := by
  unfold IsCellSol; exact Iff.rfl

theorem IsCellSol.c1 {B : Finset ℝ} {σ shift rhs u u' : ℝ → ℝ}
    (h : IsCellSol B σ shift rhs u u') : IsPiecewiseC1Periodic B u u' := h.1

theorem IsCellSol.mean_zero {B : Finset ℝ} {σ shift rhs u u' : ℝ → ℝ}
    (h : IsCellSol B σ shift rhs u u') : unitMean u = 0 := h.2.1

theorem IsCellSol.flux_c1 {B : Finset ℝ} {σ shift rhs u u' : ℝ → ℝ}
    (h : IsCellSol B σ shift rhs u u') :
    IsPiecewiseC1Periodic B (fun y ↦ σ y * u' y + shift y) rhs := h.2.2

theorem IsCellSol.mono {B₁ B₂ : Finset ℝ} {σ shift rhs u u' : ℝ → ℝ} (hsub : B₁ ⊆ B₂)
    (h : IsCellSol B₁ σ shift rhs u u') : IsCellSol B₂ σ shift rhs u u' :=
  ⟨h.c1.mono hsub, h.mean_zero, h.flux_c1.mono hsub⟩

theorem IsCellSol.unique {B : Finset ℝ} {σ shift rhs u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ)
    (h₁ : IsCellSol B σ shift rhs u₁ u₁') (h₂ : IsCellSol B σ shift rhs u₂ u₂') :
    (∀ y : ℝ, u₁ y = u₂ y) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → u₁' y = u₂' y) :=
  cellSol_unique hσ h₁.c1 h₁.mean_zero h₁.flux_c1 h₂.c1 h₂.mean_zero h₂.flux_c1

end CellSolAPI

/-! ### 2. Leading-Order Effective Parameters and Cell Problems (`P`, `Q`) -/

section LeadingCellProblems

/-- Effective harmonic conductivity $\sigma_0 = \langle 1 / \sigma \rangle^{-1}$
(`\eqref{eq:sigma0_rho1}`). -/
noncomputable def sigma0 (σ : ℝ → ℝ) : ℝ :=
  (unitMean (fun y ↦ (σ y)⁻¹))⁻¹

theorem sigma0_def (σ : ℝ → ℝ) :
    sigma0 σ = (unitMean (fun y ↦ (σ y)⁻¹))⁻¹ := by
  unfold sigma0; rfl

/-- Effective capacity $\gamma_0 = \langle \gamma \rangle$
(`\eqref{effective_parameters_zero_order}`). -/
noncomputable def gamma0 (γ : ℝ → ℝ) : ℝ :=
  unitMean γ

theorem gamma0_def (γ : ℝ → ℝ) : gamma0 γ = unitMean γ := by
  unfold gamma0; rfl

/-- Effective convective drift $W_0 = \langle \sigma Q' \rangle$
(`\eqref{effective_parameters_zero_order}`). -/
noncomputable def W0 (σ Q' : ℝ → ℝ) : ℝ :=
  unitMean (fun y ↦ σ y * Q' y)

theorem W0_def (σ Q' : ℝ → ℝ) : W0 σ Q' = unitMean (fun y ↦ σ y * Q' y) := by
  unfold W0; rfl

theorem sigma0_pos {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ) :
    0 < sigma0 σ :=
  inv_pos.mpr (IsPositiveLaminate.inv_unitMean_pos hσ)

theorem sigma0_ne_zero {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ) :
    sigma0 σ ≠ 0 := (sigma0_pos hσ).ne'

theorem gamma0_pos {B : Finset ℝ} {γ : ℝ → ℝ} (hγ : IsPositiveLaminate B γ) :
    0 < gamma0 γ := IsPositiveLaminate.unitMean_pos hγ

theorem gamma0_ne_zero {B : Finset ℝ} {γ : ℝ → ℝ} (hγ : IsPositiveLaminate B γ) :
    gamma0 γ ≠ 0 := (gamma0_pos hγ).ne'

theorem sigma0_const {c : ℝ} (hc : c ≠ 0) : sigma0 (fun _ ↦ c) = c := by
  rw [sigma0_def, unitMean_const]
  exact inv_eq_of_mul_eq_one_right (inv_mul_cancel₀ hc)

@[simp]
theorem sigma0_one : sigma0 (fun _ ↦ 1) = 1 :=
  sigma0_const one_ne_zero

@[simp]
theorem gamma0_const (c : ℝ) : gamma0 (fun _ ↦ c) = c := by
  simp [gamma0_def]

/-- Cell problem for $P$: $\partial_y[\sigma(P'+1)] = 0$, continuity of $P$ and $\sigma(P'+1)$,
$1$-periodicity and $\langle P \rangle = 0$ (`\eqref{cell_pb_P}`). -/
def IsCellP (B : Finset ℝ) (σ P P' : ℝ → ℝ) : Prop :=
  IsCellSol B σ σ (fun _ ↦ 0) P P'

theorem isCellP_def (B : Finset ℝ) (σ P P' : ℝ → ℝ) :
    IsCellP B σ P P' = IsCellSol B σ σ (fun _ ↦ 0) P P' := by
  unfold IsCellP; rfl

@[simp]
theorem isCellP_iff {B : Finset ℝ} {σ P P' : ℝ → ℝ} :
    IsCellP B σ P P' ↔ IsCellSol B σ σ (fun _ ↦ 0) P P' := by
  unfold IsCellP; exact Iff.rfl

/-- Cell problem for $Q$: $\partial_y[\sigma Q' + v\gamma] = 0$, continuity of $Q$ and
$\sigma Q' + v\gamma$, $1$-periodicity and $\langle Q \rangle = 0$ (`\eqref{cell_pb_Q}`). -/
def IsCellQ (B : Finset ℝ) (σ γ : ℝ → ℝ) (v : ℝ) (Q Q' : ℝ → ℝ) : Prop :=
  IsCellSol B σ (fun y ↦ v * γ y) (fun _ ↦ 0) Q Q'

theorem isCellQ_def (B : Finset ℝ) (σ γ : ℝ → ℝ) (v : ℝ) (Q Q' : ℝ → ℝ) :
    IsCellQ B σ γ v Q Q' = IsCellSol B σ (fun y ↦ v * γ y) (fun _ ↦ 0) Q Q' := by
  unfold IsCellQ; rfl

@[simp]
theorem isCellQ_iff {B : Finset ℝ} {σ γ : ℝ → ℝ} {v : ℝ} {Q Q' : ℝ → ℝ} :
    IsCellQ B σ γ v Q Q' ↔ IsCellSol B σ (fun y ↦ v * γ y) (fun _ ↦ 0) Q Q' := by
  unfold IsCellQ; exact Iff.rfl

theorem exists_isCellP {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ) :
    ∃ P P' : ℝ → ℝ, IsCellP B σ P P' :=
  exists_cellSol hσ (IsPositiveLaminate.reg hσ) (isPiecewiseReg_const B 0) unitMean_zero

theorem exists_isCellQ {B : Finset ℝ} {σ γ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ)
    (hγ : IsPiecewiseReg B γ) (v : ℝ) :
    ∃ Q Q' : ℝ → ℝ, IsCellQ B σ γ v Q Q' :=
  exists_cellSol hσ (hγ.const_mul v) (isPiecewiseReg_const B 0) unitMean_zero

/-- Identity `\eqref{eq:simpl_sigma0}`: $\sigma(y)(P'(y) + 1) = \sigma_0$ everywhere. -/
theorem sigma_mul_P'_add_one_eq_sigma0 {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (y : ℝ) :
    σ y * (P' y + 1) = sigma0 σ := by
  have hFc := flux_eq_const_of_deriv_eq_zero hP.flux_c1 fun _ _ _ ↦ rfl
  set C : ℝ := σ 0 * P' 0 + σ 0
  have hP'_eq : ∀ z : ℝ, P' z = C * (σ z)⁻¹ - 1 := fun z ↦ by
    have hne : σ z ≠ 0 := IsPositiveLaminate.ne_zero hσ z
    have hz : σ z * P' z + σ z = C := hFc z
    rw [eq_sub_iff_add_eq]
    calc P' z + 1 = (σ z * P' z + σ z) * (σ z)⁻¹ := by field_simp
      _ = C * (σ z)⁻¹ := by rw [hz]
  have hmean0 : unitMean P' = 0 := unitMean_deriv_eq_zero hP.c1
  have hC_eq : C = sigma0 σ := by
    have hP'_fun : P' = fun z ↦ C * (σ z)⁻¹ - 1 := funext hP'_eq
    have hsub : unitMean P' = C * unitMean (fun z ↦ (σ z)⁻¹) - 1 := by
      rw [hP'_fun, unitMean_sub ((IsPositiveLaminate.inv_reg hσ).const_mul C).intervalIntegrable
        intervalIntegrable_const, unitMean_smul, unitMean_const]
    rw [hmean0] at hsub
    have hpos : unitMean (fun z ↦ (σ z)⁻¹) ≠ 0 := (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
    have hmul : C * unitMean (fun z ↦ (σ z)⁻¹) = 1 := by linarith
    rw [sigma0_def]
    calc C = C * (unitMean (fun z ↦ (σ z)⁻¹) * (unitMean (fun z ↦ (σ z)⁻¹))⁻¹) := by
          rw [mul_inv_cancel₀ hpos, mul_one]
      _ = (C * unitMean (fun z ↦ (σ z)⁻¹)) * (unitMean (fun z ↦ (σ z)⁻¹))⁻¹ := by ring
      _ = (unitMean (fun z ↦ (σ z)⁻¹))⁻¹ := by rw [hmul, one_mul]
  calc σ y * (P' y + 1) = σ y * P' y + σ y := by ring
    _ = C := hFc y
    _ = sigma0 σ := hC_eq

theorem P'_eq_sigma0_mul_inv_sub_one {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (y : ℝ) :
    P' y = sigma0 σ * (σ y)⁻¹ - 1 := by
  have h := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
  have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
  rw [eq_sub_iff_add_eq]
  calc P' y + 1 = (σ y * (P' y + 1)) * (σ y)⁻¹ := by field_simp
    _ = sigma0 σ * (σ y)⁻¹ := by rw [h]

theorem unitMean_sigma_mul_P'_add_one_eq_sigma0 {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') :
    unitMean (fun y ↦ σ y * (P' y + 1)) = sigma0 σ := by
  simp_rw [sigma_mul_P'_add_one_eq_sigma0 hσ hP]
  exact unitMean_const (sigma0 σ)

/-- Identity $\langle \sigma P P' \rangle = -\langle \sigma P \rangle$. -/
theorem unitMean_sigma_mul_P_mul_P' {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') :
    unitMean (fun y ↦ σ y * P y * P' y) = -unitMean (fun y ↦ σ y * P y) := by
  have hreg := IsPositiveLaminate.reg hσ
  have heq : (fun y ↦ σ y * P y * P' y) = fun y ↦ sigma0 σ * P y - σ y * P y := by
    ext y
    have h := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    linear_combination P y * h
  rw [heq, unitMean_sub (hP.c1.toIsPiecewiseReg.const_mul (sigma0 σ)).intervalIntegrable
    (hreg.mul hP.c1.toIsPiecewiseReg).intervalIntegrable, unitMean_smul, hP.mean_zero,
    mul_zero, zero_sub]

/-- Identity used at L736: $\langle P / \sigma \rangle = 0$. -/
theorem unitMean_P_mul_inv_sigma_eq_zero {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') :
    unitMean (fun y ↦ P y * (σ y)⁻¹) = 0 := by
  have h1 : (fun y ↦ P y * (σ y)⁻¹) =
      fun y ↦ (sigma0 σ)⁻¹ * (P y * P' y + P y) := by
    ext y
    have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
    have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
    have h := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    calc P y * (σ y)⁻¹ = (sigma0 σ)⁻¹ * (P y * (σ y * (P' y + 1)) * (σ y)⁻¹) := by
          rw [h]; field_simp
      _ = (sigma0 σ)⁻¹ * (P y * P' y + P y) := by field_simp
  have hPP' : unitMean (fun y ↦ P y * P' y) = 0 := by
    have hibp := unitMean_mul_deriv_eq_neg hP.c1 hP.c1
    have hcomm : (fun y ↦ P' y * P y) = fun y ↦ P y * P' y := by ext y; ring
    rw [hcomm] at hibp
    linarith
  have hi1 : IntervalIntegrable (fun y ↦ P y * P' y) volume 0 1 :=
    (hP.c1.toIsPiecewiseReg.mul hP.c1.deriv_reg).intervalIntegrable
  have hi2 : IntervalIntegrable P volume 0 1 :=
    hP.c1.toIsPiecewiseReg.intervalIntegrable
  rw [h1, unitMean_smul, unitMean_add hi1 hi2, hPP', hP.mean_zero, add_zero, mul_zero]

/-- Explicit integral representation `\eqref{eq:P_rho1}` (L714):
$P(y) = \sigma_0 \int_0^y \frac{1}{\sigma(z)}\,\mathrm{d}z - y -
\sigma_0 \int_0^1 \left(\int_0^s \frac{1}{\sigma(z)}\,\mathrm{d}z\right)\mathrm{d}s +
\frac{1}{2}$. -/
theorem P_eq_explicit {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (y : ℝ) :
    P y = sigma0 σ * cellAntideriv (fun z ↦ (σ z)⁻¹) y - y -
      sigma0 σ * unitMean (cellAntideriv (fun z ↦ (σ z)⁻¹)) + 1 / 2 := by
  have hinv := IsPositiveLaminate.inv_reg hσ
  have hP0 : IsPiecewiseC1Periodic B (fun z ↦ P z - P 0) P' := by
    simpa [sub_eq_add_neg] using hP.c1.add_const (-P 0)
  have hanti : IsPiecewiseC1Periodic B
      (fun z ↦ sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z)
      (fun z ↦ sigma0 σ * (σ z)⁻¹ - 1) := by
    refine isPiecewiseC1Periodic_iff.mpr
      ⟨fun z ↦ ?_, ((cellAntideriv_continuous hinv).const_mul (sigma0 σ)).sub continuous_id,
      (hinv.const_mul (sigma0 σ)).sub (isPiecewiseReg_const B 1), fun z hz hzB ↦ ?_⟩
    · have hper := hinv.periodic
      have h1 : cellAntideriv (fun w ↦ (σ w)⁻¹) (z + 1) =
          unitMean (fun w ↦ (σ w)⁻¹) + cellAntideriv (fun w ↦ (σ w)⁻¹) z := by
        rw [cellAntideriv_def, unitMean_def,
          ← intervalIntegral.integral_add_adjacent_intervals hinv.intervalIntegrable
            (hinv.intervalIntegrable_any 1 (z + 1))]
        congr 1
        have hcomp := intervalIntegral.integral_comp_add_right (fun w ↦ (σ w)⁻¹) 1
          (a := (0 : ℝ)) (b := z)
        simp only [zero_add] at hcomp
        have hp : (fun w ↦ (σ (w + 1))⁻¹) = fun w ↦ (σ w)⁻¹ := funext hper
        rw [hp, ← cellAntideriv_def] at hcomp
        exact hcomp.symm
      dsimp only
      have hcancel : (unitMean fun y ↦ (σ y)⁻¹)⁻¹ * unitMean (fun w ↦ (σ w)⁻¹) = 1 :=
        inv_mul_cancel₀ (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
      rw [h1, sigma0_def, mul_add, hcancel]
      ring
    · exact ((cellAntideriv_hasDerivAt_off hinv hz hzB).const_mul (sigma0 σ)).sub
        (hasDerivAt_id z)
  have hdiff_c1 := hP0.sub hanti
  have hdiff_zero : ∀ z ∈ Ioo (0 : ℝ) 1, z ∉ B →
      P' z - (sigma0 σ * (σ z)⁻¹ - 1) = 0 := fun z _ _ ↦ by
    rw [P'_eq_sigma0_mul_inv_sub_one hσ hP z, sub_self]
  have hPy : ∀ z : ℝ, P z = sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z + P 0 := fun z ↦ by
    have hz := eq_const_of_isPiecewiseC1Periodic_deriv_eq_zero hdiff_c1 hdiff_zero z
    have hz0 : P z - P 0 - (sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z) = 0 := by
      simpa [cellAntideriv_zero] using hz
    linarith
  have hmean_id : unitMean (fun z ↦ sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z) =
      sigma0 σ * unitMean (cellAntideriv (fun w ↦ (σ w)⁻¹)) - 1 / 2 := by
    have hc1 : IntervalIntegrable (fun z ↦ sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z)
        volume 0 1 :=
      ((cellAntideriv_continuous hinv).const_mul (sigma0 σ)).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun z : ℝ ↦ z) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hid : unitMean (fun z : ℝ ↦ z) = 1 / 2 := by
      rw [unitMean_def]
      simp
    rw [unitMean_sub hc1 hc2, unitMean_smul, hid]
  have hP0_val : P 0 = -sigma0 σ * unitMean (cellAntideriv (fun w ↦ (σ w)⁻¹)) + 1 / 2 := by
    have hP_eq : P = fun z ↦ sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z + P 0 := funext hPy
    have hmean_P : unitMean P =
        unitMean (fun z ↦ sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z) + P 0 := by
      rw [hP_eq, unitMean_add hanti.toIsPiecewiseReg.intervalIntegrable intervalIntegrable_const,
        unitMean_const]
      dsimp only
      rw [cellAntideriv_zero]
      ring
    rw [hP.mean_zero, hmean_id] at hmean_P
    linarith
  have hy := hPy y
  linarith

/-- Master integration-by-parts identity against $P$: for any cell solution $u$ of
$(\sigma u' + \text{shift})' = \text{rhs}$,
$\langle \sigma u' \rangle = \langle \text{rhs} \cdot P \rangle +
\langle \text{shift} \cdot P' \rangle$. -/
theorem IsCellSol.unitMean_sigma_mul_deriv_eq {B : Finset ℝ} {σ shift rhs u u' P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hu : IsCellSol B σ shift rhs u u') :
    unitMean (fun y ↦ σ y * u' y) =
      unitMean (fun y ↦ rhs y * P y) + unitMean (fun y ↦ shift y * P' y) := by
  have hreg := IsPositiveLaminate.reg hσ
  have hF : unitMean (fun y ↦ (σ y * u' y + shift y) * P' y) =
      -unitMean (fun y ↦ rhs y * P y) :=
    unitMean_flux_ibp hu.flux_c1 hP.c1
  have h0 : unitMean (fun y ↦ σ y * u' y * (P' y + 1)) = 0 := by
    have heq : (fun y ↦ σ y * u' y * (P' y + 1)) = fun y ↦ sigma0 σ * u' y := by
      ext y
      have hs := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
      linear_combination u' y * hs
    rw [heq, unitMean_smul, unitMean_deriv_eq_zero hu.c1, mul_zero]
  have hsuP : IntervalIntegrable (fun y ↦ σ y * u' y * P' y) volume 0 1 :=
    ((hreg.mul hu.c1.deriv_reg).mul hP.c1.deriv_reg).intervalIntegrable
  have hsu : IntervalIntegrable (fun y ↦ σ y * u' y) volume 0 1 :=
    (hreg.mul hu.c1.deriv_reg).intervalIntegrable
  have hshift : IsPiecewiseReg B shift := by
    have h1 := hu.flux_c1.toIsPiecewiseReg.sub (hreg.mul hu.c1.deriv_reg)
    have heq : (fun y ↦ (σ y * u' y + shift y) - σ y * u' y) = shift := by ext y; ring
    simpa [heq] using h1
  have hshP : IntervalIntegrable (fun y ↦ shift y * P' y) volume 0 1 :=
    (hshift.mul hP.c1.deriv_reg).intervalIntegrable
  have hsplit1 : (fun y ↦ σ y * u' y * (P' y + 1)) =
      fun y ↦ σ y * u' y * P' y + σ y * u' y := by ext y; ring
  have hsplit2 : (fun y ↦ (σ y * u' y + shift y) * P' y) =
      fun y ↦ σ y * u' y * P' y + shift y * P' y := by ext y; ring
  rw [hsplit1, unitMean_add hsuP hsu] at h0
  rw [hsplit2, unitMean_add hsuP hshP] at hF
  linarith

/-- Eq. `\eqref{eq:IPP1}` (L1049): $\langle \sigma Q' \rangle = v \langle \gamma P' \rangle$. -/
theorem eq_IPP1 {B : Finset ℝ} {σ γ P P' Q Q' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q') :
    unitMean (fun y ↦ σ y * Q' y) = v * unitMean (fun y ↦ γ y * P' y) := by
  have h := hQ.unitMean_sigma_mul_deriv_eq hσ hP
  have h0 : unitMean (fun y ↦ (0 : ℝ) * P y) = 0 := by simp
  have hv : unitMean (fun y ↦ (v * γ y) * P' y) = v * unitMean (fun y ↦ γ y * P' y) := by
    simp_rw [mul_assoc]
    exact unitMean_smul v _
  rw [h0, zero_add, hv] at h
  exact h

/-- Explicit integral formula for $W_0$ (`\eqref{dim_eff_param}` dimensionless):
$W_0 = v(\langle \gamma/\sigma \rangle \sigma_0 - \gamma_0)$. -/
theorem W0_eq_dimless {B : Finset ℝ} {σ γ P P' Q Q' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q') :
    W0 σ Q' = v * (unitMean (fun y ↦ γ y * (σ y)⁻¹) * sigma0 σ - gamma0 γ) := by
  rw [W0_def, eq_IPP1 hσ hP hQ]
  have heq : (fun y ↦ γ y * P' y) = fun y ↦ sigma0 σ * (γ y * (σ y)⁻¹) - γ y := by
    ext y
    rw [P'_eq_sigma0_mul_inv_sub_one hσ hP y]
    ring
  rw [heq, unitMean_sub
    ((hγ.mul (IsPositiveLaminate.inv_reg hσ)).const_mul (sigma0 σ)).intervalIntegrable
    hγ.intervalIntegrable, unitMean_smul, gamma0_def]
  ring

/-- When $\sigma \equiv c > 0$, $P \equiv 0$ and $P' = 0$ everywhere. -/
theorem P_eq_zero_of_sigma_const {B : Finset ℝ} {c : ℝ} (hc : 0 < c) {P P' : ℝ → ℝ}
    (hP : IsCellP B (fun _ ↦ c) P P') :
    (∀ y : ℝ, P y = 0) ∧ (∀ y : ℝ, P' y = 0) := by
  have hσ := isPositiveLaminate_const B hc
  have h0 : IsCellP B (fun _ ↦ c) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨isPiecewiseC1Periodic_const B 0, unitMean_zero, by
      simpa using isPiecewiseC1Periodic_const B c⟩
  obtain ⟨hu, _⟩ := hP.unique hσ h0
  refine ⟨hu, fun y ↦ ?_⟩
  rw [P'_eq_sigma0_mul_inv_sub_one hσ hP y, sigma0_const hc.ne', mul_inv_cancel₀ hc.ne', sub_self]

/-- When $\gamma \equiv c$, $Q \equiv 0$, $Q' = 0$ off $B$, and $W_0 = 0$. -/
theorem Q_eq_zero_of_gamma_const {B : Finset ℝ} {σ P P' Q Q' : ℝ → ℝ} {c v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ c) v Q Q') :
    (∀ y : ℝ, Q y = 0) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → Q' y = 0) ∧ W0 σ Q' = 0 := by
  have h0 : IsCellQ B σ (fun _ ↦ c) v (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨isPiecewiseC1Periodic_const B 0, unitMean_zero, by
      simpa using isPiecewiseC1Periodic_const B (v * c)⟩
  obtain ⟨hu, hdu⟩ := hQ.unique hσ h0
  refine ⟨hu, hdu, ?_⟩
  rw [W0_def, eq_IPP1 hσ hP hQ, unitMean_smul, unitMean_deriv_eq_zero hP.c1, mul_zero, mul_zero]

/-- When $\sigma \equiv c > 0$, $W_0 = 0$ for any capacity $\gamma$. -/
theorem W0_eq_zero_of_sigma_const {B : Finset ℝ} {c v : ℝ} (hc : 0 < c)
    {γ P P' Q Q' : ℝ → ℝ} (hP : IsCellP B (fun _ ↦ c) P P')
    (hQ : IsCellQ B (fun _ ↦ c) γ v Q Q') : W0 (fun _ ↦ c) Q' = 0 := by
  obtain ⟨_, hP'0⟩ := P_eq_zero_of_sigma_const hc hP
  have hσ := isPositiveLaminate_const B hc
  rw [W0_def, eq_IPP1 hσ hP hQ]
  have heq : (fun y ↦ γ y * P' y) = fun _ ↦ 0 := by ext y; simp [hP'0 y]
  rw [heq, unitMean_zero, mul_zero]

/-- Identity `\eqref{eq:rhoQprim_sigma1}` (L582): when $\sigma \equiv 1$ and $v \neq 0$,
$\gamma(y) = -\frac{1}{v} Q'(y) + \gamma_0$. -/
theorem gamma_eq_sub_div_v_Q'_add_gamma0 {B : Finset ℝ} {γ Q Q' : ℝ → ℝ} {v : ℝ} (hv : v ≠ 0)
    (hγ : IsPiecewiseReg B γ) (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q') (y : ℝ) :
    γ y = -v⁻¹ * Q' y + gamma0 γ := by
  have hFc := flux_eq_const_of_deriv_eq_zero hQ.flux_c1 fun _ _ _ ↦ rfl
  set C : ℝ := 1 * Q' 0 + v * γ 0
  have hmean0 : unitMean Q' = 0 := unitMean_deriv_eq_zero hQ.c1
  have hC : C = v * gamma0 γ := by
    have h1 : unitMean (fun z ↦ 1 * Q' z + v * γ z) = C := by
      simp_rw [hFc]
      exact unitMean_const C
    rw [unitMean_add (hQ.c1.deriv_reg.const_mul 1).intervalIntegrable
      (hγ.const_mul v).intervalIntegrable, unitMean_smul, unitMean_smul, hmean0,
      ← gamma0_def] at h1
    linarith
  have hy : 1 * Q' y + v * γ y = C := hFc y
  rw [hC, one_mul] at hy
  calc γ y = v⁻¹ * (Q' y + v * γ y - Q' y) := by field_simp; ring
    _ = v⁻¹ * (v * gamma0 γ - Q' y) := by rw [hy]
    _ = -v⁻¹ * Q' y + gamma0 γ := by field_simp; ring

/-- Identity `\eqref{eq:rhoQ_zero}` (L481): when $\sigma \equiv 1$,
$\langle \gamma Q \rangle = 0$. -/
theorem unitMean_gamma_mul_Q_eq_zero {B : Finset ℝ} {γ Q Q' : ℝ → ℝ} {v : ℝ}
    (hγ : IsPiecewiseReg B γ) (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q') :
    unitMean (fun y ↦ γ y * Q y) = 0 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : IsCellQ B (fun _ ↦ 1) γ 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
      ⟨isPiecewiseC1Periodic_const B 0, unitMean_zero, by
        simpa using isPiecewiseC1Periodic_const B 0⟩
    obtain ⟨hQ0, _⟩ := hQ.unique (isPositiveLaminate_const B zero_lt_one) h0
    have heq : (fun y ↦ γ y * Q y) = fun _ ↦ 0 := by ext y; simp [hQ0 y]
    rw [heq, unitMean_zero]
  · have hQQ' : unitMean (fun y ↦ Q y * Q' y) = 0 := by
      have hibp := unitMean_mul_deriv_eq_neg hQ.c1 hQ.c1
      have hcomm : (fun y ↦ Q' y * Q y) = fun y ↦ Q y * Q' y := by ext y; ring
      rw [hcomm] at hibp
      linarith
    have heq : (fun y ↦ γ y * Q y) = fun y ↦ -v⁻¹ * (Q y * Q' y) + gamma0 γ * Q y := by
      ext y
      rw [gamma_eq_sub_div_v_Q'_add_gamma0 hv hγ hQ y]
      ring
    have hi1 : IntervalIntegrable (fun y ↦ -v⁻¹ * (Q y * Q' y)) volume 0 1 :=
      ((hQ.c1.toIsPiecewiseReg.mul hQ.c1.deriv_reg).const_mul (-v⁻¹)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y ↦ gamma0 γ * Q y) volume 0 1 :=
      (hQ.c1.toIsPiecewiseReg.const_mul (gamma0 γ)).intervalIntegrable
    rw [heq, unitMean_add hi1 hi2,
      unitMean_smul, unitMean_smul, hQQ', hQ.mean_zero, mul_zero, mul_zero, add_zero]

end LeadingCellProblems

/-! ### 3. First-Order Model 1 Cell Problems (`R`, `S`, `V`, `A`) -/

section FirstOrderCellProblems

/-- Cell problem for $R$ (`\eqref{cell_pb_R}`, L1054):
$\partial_y[\sigma R' + v\gamma P + \sigma Q - \frac{W_0}{\sigma_0}\sigma P] = -\sigma Q' + W_0$. -/
def IsCellR (B : Finset ℝ) (σ γ P Q Q' R R' : ℝ → ℝ) (v : ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y))
    (fun y ↦ -σ y * Q' y + W0 σ Q') R R'

theorem isCellR_def (B : Finset ℝ) (σ γ P Q Q' R R' : ℝ → ℝ) (v : ℝ) :
    IsCellR B σ γ P Q Q' R R' v = IsCellSol B σ
      (fun y ↦ v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y))
      (fun y ↦ -σ y * Q' y + W0 σ Q') R R' := by
  unfold IsCellR; rfl

@[simp]
theorem isCellR_iff {B : Finset ℝ} {σ γ P Q Q' R R' : ℝ → ℝ} {v : ℝ} :
    IsCellR B σ γ P Q Q' R R' v ↔ IsCellSol B σ
      (fun y ↦ v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y))
      (fun y ↦ -σ y * Q' y + W0 σ Q') R R' := by
  unfold IsCellR; exact Iff.rfl

/-- Cell problem for $S$ (`\eqref{cell_pb_S}`, L1064):
$\partial_y[\sigma S' + \frac{\gamma_0}{\sigma_0}\sigma P] = \gamma - \gamma_0$. -/
def IsCellS (B : Finset ℝ) (σ γ P S S' : ℝ → ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ gamma0 γ / sigma0 σ * (σ y * P y))
    (fun y ↦ γ y - gamma0 γ) S S'

theorem isCellS_def (B : Finset ℝ) (σ γ P S S' : ℝ → ℝ) :
    IsCellS B σ γ P S S' = IsCellSol B σ
      (fun y ↦ gamma0 γ / sigma0 σ * (σ y * P y))
      (fun y ↦ γ y - gamma0 γ) S S' := by
  unfold IsCellS; rfl

@[simp]
theorem isCellS_iff {B : Finset ℝ} {σ γ P S S' : ℝ → ℝ} :
    IsCellS B σ γ P S S' ↔ IsCellSol B σ
      (fun y ↦ gamma0 γ / sigma0 σ * (σ y * P y))
      (fun y ↦ γ y - gamma0 γ) S S' := by
  unfold IsCellS; exact Iff.rfl

/-- Cell problem for $V$ (`\eqref{cell_pb_V}`, L1074):
$\partial_y[\sigma V' + v\gamma Q] = 0$. -/
def IsCellV (B : Finset ℝ) (σ γ Q V V' : ℝ → ℝ) (v : ℝ) : Prop :=
  IsCellSol B σ (fun y ↦ v * γ y * Q y) (fun _ ↦ 0) V V'

theorem isCellV_def (B : Finset ℝ) (σ γ Q V V' : ℝ → ℝ) (v : ℝ) :
    IsCellV B σ γ Q V V' v = IsCellSol B σ (fun y ↦ v * γ y * Q y) (fun _ ↦ 0) V V' := by
  unfold IsCellV; rfl

@[simp]
theorem isCellV_iff {B : Finset ℝ} {σ γ Q V V' : ℝ → ℝ} {v : ℝ} :
    IsCellV B σ γ Q V V' v ↔ IsCellSol B σ (fun y ↦ v * γ y * Q y) (fun _ ↦ 0) V V' := by
  unfold IsCellV; exact Iff.rfl

/-- Cell problem for $A$ (`\eqref{cell_pb_A}`, L1084):
$\partial_y[\sigma A' - \frac{1}{\sigma_0}\sigma P] = 0$. -/
def IsCellA (B : Finset ℝ) (σ P A A' : ℝ → ℝ) : Prop :=
  IsCellSol B σ (fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y)) (fun _ ↦ 0) A A'

theorem isCellA_def (B : Finset ℝ) (σ P A A' : ℝ → ℝ) :
    IsCellA B σ P A A' =
      IsCellSol B σ (fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y)) (fun _ ↦ 0) A A' := by
  unfold IsCellA; rfl

@[simp]
theorem isCellA_iff {B : Finset ℝ} {σ P A A' : ℝ → ℝ} :
    IsCellA B σ P A A' ↔
      IsCellSol B σ (fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y)) (fun _ ↦ 0) A A' := by
  unfold IsCellA; exact Iff.rfl

theorem exists_isCellR {B : Finset ℝ} {σ γ P P' Q Q' : ℝ → ℝ} (v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q') :
    ∃ R R' : ℝ → ℝ, IsCellR B σ γ P Q Q' R R' v := by
  have hreg := IsPositiveLaminate.reg hσ
  have hshift : IsPiecewiseReg B
      (fun y ↦ v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y)) :=
    (((hγ.const_mul v).mul hP.c1.toIsPiecewiseReg).add (hreg.mul hQ.c1.toIsPiecewiseReg)).sub
      ((hreg.mul hP.c1.toIsPiecewiseReg).const_mul (W0 σ Q' / sigma0 σ))
  have hrhs : IsPiecewiseReg B (fun y ↦ -σ y * Q' y + W0 σ Q') := by
    have h1 := ((hreg.mul hQ.c1.deriv_reg).neg).add (isPiecewiseReg_const B (W0 σ Q'))
    have heq : (fun y ↦ -(σ y * Q' y) + W0 σ Q') = fun y ↦ -σ y * Q' y + W0 σ Q' := by ext y; ring
    rwa [heq] at h1
  have hmean : unitMean (fun y ↦ -σ y * Q' y + W0 σ Q') = 0 := by
    have heq : (fun y ↦ -σ y * Q' y + W0 σ Q') = fun y ↦ -(σ y * Q' y) + W0 σ Q' := by ext y; ring
    rw [heq,
      unitMean_add (hreg.mul hQ.c1.deriv_reg).neg.intervalIntegrable intervalIntegrable_const,
      unitMean_neg, unitMean_const, W0_def, neg_add_cancel]
  exact exists_cellSol hσ hshift hrhs hmean

theorem exists_isCellS {B : Finset ℝ} {σ γ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ) (hP : IsCellP B σ P P') :
    ∃ S S' : ℝ → ℝ, IsCellS B σ γ P S S' := by
  have hreg := IsPositiveLaminate.reg hσ
  have hshift := (hreg.mul hP.c1.toIsPiecewiseReg).const_mul (gamma0 γ / sigma0 σ)
  have hrhs := hγ.sub (isPiecewiseReg_const B (gamma0 γ))
  have hmean : unitMean (fun y ↦ γ y - gamma0 γ) = 0 := by
    rw [unitMean_sub hγ.intervalIntegrable intervalIntegrable_const, unitMean_const, gamma0_def,
      sub_self]
  exact exists_cellSol hσ hshift hrhs hmean

theorem exists_isCellV {B : Finset ℝ} {σ γ Q Q' : ℝ → ℝ} (v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ) (hQ : IsCellQ B σ γ v Q Q') :
    ∃ V V' : ℝ → ℝ, IsCellV B σ γ Q V V' v :=
  exists_cellSol hσ ((hγ.const_mul v).mul hQ.c1.toIsPiecewiseReg)
    (isPiecewiseReg_const B 0) unitMean_zero

theorem exists_isCellA {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') :
    ∃ A A' : ℝ → ℝ, IsCellA B σ P A A' :=
  exists_cellSol hσ ((IsPositiveLaminate.reg hσ).mul hP.c1.toIsPiecewiseReg |>.const_mul
    (-(sigma0 σ)⁻¹)) (isPiecewiseReg_const B 0) unitMean_zero

/-- Eq. `\eqref{eq:IPP2}` (L1097):
$\langle \sigma R' \rangle = v\langle \gamma P P' \rangle + \langle \sigma Q P' \rangle +
\frac{W_0}{\sigma_0}\langle \sigma P \rangle - \langle \sigma Q' P \rangle$. -/
theorem eq_IPP2 {B : Finset ℝ} {σ γ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q') (hR : IsCellR B σ γ P Q Q' R R' v) :
    unitMean (fun y ↦ σ y * R' y) =
      v * unitMean (fun y ↦ γ y * P y * P' y) + unitMean (fun y ↦ σ y * Q y * P' y) +
        W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y) -
          unitMean (fun y ↦ σ y * Q' y * P y) := by
  have hreg := IsPositiveLaminate.reg hσ
  have hm := hR.unitMean_sigma_mul_deriv_eq hσ hP
  have hrhs_eq : unitMean (fun y ↦ (-σ y * Q' y + W0 σ Q') * P y) =
      -unitMean (fun y ↦ σ y * Q' y * P y) := by
    have heq : (fun y ↦ (-σ y * Q' y + W0 σ Q') * P y) =
        fun y ↦ -(σ y * Q' y * P y) + W0 σ Q' * P y := by ext y; ring
    rw [heq,
      unitMean_add ((hreg.mul hQ.c1.deriv_reg).mul hP.c1.toIsPiecewiseReg).neg.intervalIntegrable
        (hP.c1.toIsPiecewiseReg.const_mul (W0 σ Q')).intervalIntegrable,
      unitMean_neg, unitMean_smul, hP.mean_zero, mul_zero, add_zero]
  have hsh_eq : unitMean (fun y ↦
      (v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y)) * P' y) =
      v * unitMean (fun y ↦ γ y * P y * P' y) + unitMean (fun y ↦ σ y * Q y * P' y) +
        W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y) := by
    have h1 : IsPiecewiseReg B (fun y ↦ v * γ y * P y * P' y) :=
      (((hγ.const_mul v).mul hP.c1.toIsPiecewiseReg).mul hP.c1.deriv_reg)
    have h2 : IsPiecewiseReg B (fun y ↦ σ y * Q y * P' y) :=
      ((hreg.mul hQ.c1.toIsPiecewiseReg).mul hP.c1.deriv_reg)
    have h3 : IsPiecewiseReg B (fun y ↦ W0 σ Q' / sigma0 σ * (σ y * P y * P' y)) :=
      ((hreg.mul hP.c1.toIsPiecewiseReg).mul hP.c1.deriv_reg).const_mul (W0 σ Q' / sigma0 σ)
    have heq : (fun y ↦
        (v * γ y * P y + σ y * Q y - W0 σ Q' / sigma0 σ * (σ y * P y)) * P' y) =
        fun y ↦ (v * γ y * P y * P' y + σ y * Q y * P' y) -
          W0 σ Q' / sigma0 σ * (σ y * P y * P' y) := by ext y; ring
    have hv_eq : unitMean (fun y ↦ v * γ y * P y * P' y) =
        v * unitMean (fun y ↦ γ y * P y * P' y) := by
      have ha : (fun y ↦ v * γ y * P y * P' y) = fun y ↦ v * (γ y * P y * P' y) := by ext y; ring
      rw [ha, unitMean_smul]
    rw [heq, unitMean_sub (h1.add h2).intervalIntegrable h3.intervalIntegrable,
      unitMean_add h1.intervalIntegrable h2.intervalIntegrable, hv_eq, unitMean_smul,
      unitMean_sigma_mul_P_mul_P' hσ hP]
    ring
  rw [hrhs_eq, hsh_eq] at hm
  linarith

/-- Eq. `\eqref{eq:IPP4}` (L1102):
$\langle \sigma S' \rangle = \langle \gamma P \rangle -
\frac{\gamma_0}{\sigma_0}\langle \sigma P \rangle$. -/
theorem eq_IPP4 {B : Finset ℝ} {σ γ P P' S S' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ γ P S S') :
    unitMean (fun y ↦ σ y * S' y) =
      unitMean (fun y ↦ γ y * P y) - gamma0 γ / sigma0 σ * unitMean (fun y ↦ σ y * P y) := by
  have hm := hS.unitMean_sigma_mul_deriv_eq hσ hP
  have hrhs_eq : unitMean (fun y ↦ (γ y - gamma0 γ) * P y) = unitMean (fun y ↦ γ y * P y) := by
    have heq : (fun y ↦ (γ y - gamma0 γ) * P y) = fun y ↦ γ y * P y - gamma0 γ * P y := by
      ext y; ring
    rw [heq, unitMean_sub (hγ.mul hP.c1.toIsPiecewiseReg).intervalIntegrable
      (hP.c1.toIsPiecewiseReg.const_mul (gamma0 γ)).intervalIntegrable,
      unitMean_smul, hP.mean_zero, mul_zero, sub_zero]
  have hsh_eq : unitMean (fun y ↦ gamma0 γ / sigma0 σ * (σ y * P y) * P' y) =
      -gamma0 γ / sigma0 σ * unitMean (fun y ↦ σ y * P y) := by
    have ha : (fun y ↦ gamma0 γ / sigma0 σ * (σ y * P y) * P' y) =
        fun y ↦ gamma0 γ / sigma0 σ * (σ y * P y * P' y) := by ext y; ring
    rw [ha, unitMean_smul, unitMean_sigma_mul_P_mul_P' hσ hP]
    ring
  rw [hrhs_eq, hsh_eq] at hm
  rw [hm]
  ring

/-- Eq. `\eqref{eq:IPP6}` (L1107):
$\langle \sigma V' \rangle = v \langle \gamma Q P' \rangle$. -/
theorem eq_IPP6 {B : Finset ℝ} {σ γ P P' Q V V' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hV : IsCellV B σ γ Q V V' v) :
    unitMean (fun y ↦ σ y * V' y) = v * unitMean (fun y ↦ γ y * Q y * P' y) := by
  have hm := hV.unitMean_sigma_mul_deriv_eq hσ hP
  have h0 : unitMean (fun y ↦ (0 : ℝ) * P y) = 0 := by simp
  have hv : unitMean (fun y ↦ (v * γ y * Q y) * P' y) =
      v * unitMean (fun y ↦ γ y * Q y * P' y) := by
    have ha : (fun y ↦ (v * γ y * Q y) * P' y) = fun y ↦ v * (γ y * Q y * P' y) := by ext y; ring
    rw [ha, unitMean_smul]
  rw [h0, zero_add, hv] at hm
  exact hm

/-- Eq. `\eqref{eq:IPP8}` (L1112):
$\langle \sigma A' \rangle = \frac{1}{\sigma_0} \langle \sigma P \rangle$. -/
theorem eq_IPP8 {B : Finset ℝ} {σ P P' A A' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hA : IsCellA B σ P A A') :
    unitMean (fun y ↦ σ y * A' y) = (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y) := by
  have hm := hA.unitMean_sigma_mul_deriv_eq hσ hP
  have h0 : unitMean (fun y ↦ (0 : ℝ) * P y) = 0 := by simp
  have hsh : unitMean (fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y) * P' y) =
      (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y) := by
    have ha : (fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y) * P' y) =
        fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y * P' y) := by ext y; ring
    rw [ha, unitMean_smul, unitMean_sigma_mul_P_mul_P' hσ hP]
    ring
  rw [h0, zero_add, hsh] at hm
  exact hm

/-- Identity `\eqref{eq:Rprim_sigma1}` (L577): when $\sigma \equiv 1$, $R' = -2 Q$ everywhere. -/
theorem R'_eq_neg_two_mul_Q {B : Finset ℝ} {γ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ}
    (hP : IsCellP B (fun _ ↦ 1) P P')
    (hQ : IsCellQ B (fun _ ↦ 1) γ v Q Q') (hR : IsCellR B (fun _ ↦ 1) γ P Q Q' R R' v) :
    ∀ y : ℝ, R' y = -2 * Q y := by
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  have hW0 : W0 (fun _ ↦ 1) Q' = 0 := W0_eq_zero_of_sigma_const zero_lt_one hP hQ
  have hsum : IsPiecewiseC1Periodic B
      (fun y ↦ (1 * R' y +
        (v * γ y * P y + 1 * Q y - W0 (fun _ ↦ 1) Q' / sigma0 (fun _ ↦ 1) * (1 * P y))) + Q y)
      (fun y ↦ (-1 * Q' y + W0 (fun _ ↦ 1) Q') + Q' y) :=
    hR.flux_c1.add hQ.c1
  have hFc := flux_eq_const_of_deriv_eq_zero hsum fun y _ _ ↦ by
    simp only [hW0]
    ring
  have hflux_simp : ∀ y : ℝ, R' y + 2 * Q y =
      (1 * R' y + (v * γ y * P y + 1 * Q y -
        W0 (fun _ ↦ 1) Q' / sigma0 (fun _ ↦ 1) * (1 * P y))) + Q y := fun y ↦ by
    simp only [hP0 y, hW0]
    ring
  set C : ℝ := (1 * R' 0 + (v * γ 0 * P 0 + 1 * Q 0 -
    W0 (fun _ ↦ 1) Q' / sigma0 (fun _ ↦ 1) * (1 * P 0))) + Q 0
  have hC0 : C = 0 := by
    have hmean : unitMean (fun y ↦ R' y + 2 * Q y) = C := by
      have heq : (fun y ↦ R' y + 2 * Q y) = fun _ ↦ C := funext fun y ↦ by
        rw [hflux_simp y, hFc y]
      rw [heq, unitMean_const]
    rw [unitMean_add hR.c1.deriv_reg.intervalIntegrable
      (hQ.c1.toIsPiecewiseReg.const_mul 2).intervalIntegrable,
      unitMean_deriv_eq_zero hR.c1, unitMean_smul, hQ.mean_zero] at hmean
    linarith
  intro y
  have hy : R' y + 2 * Q y = 0 := by rw [hflux_simp y, hFc y, hC0]
  linarith

/-- Identity `\eqref{eq:Sprim_rho1}` (L627): when $\gamma \equiv 1$,
$S'(y) = -\frac{1}{\sigma_0} P(y)$ everywhere. -/
theorem S'_eq_neg_inv_sigma0_mul_P {B : Finset ℝ} {σ P P' S S' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (y : ℝ) :
    S' y = -(sigma0 σ)⁻¹ * P y := by
  have hFc := flux_eq_const_of_deriv_eq_zero hS.flux_c1 fun _ _ _ ↦ by simp
  set C : ℝ := σ 0 * S' 0 + gamma0 (fun _ ↦ 1) / sigma0 σ * (σ 0 * P 0)
  have hS'_eq : ∀ z : ℝ, S' z = C * (σ z)⁻¹ - (sigma0 σ)⁻¹ * P z := fun z ↦ by
    have hne : σ z ≠ 0 := IsPositiveLaminate.ne_zero hσ z
    have hz := hFc z
    simp only [gamma0_const] at hz
    rw [eq_sub_iff_add_eq]
    calc S' z + (sigma0 σ)⁻¹ * P z =
          (σ z * S' z + 1 / sigma0 σ * (σ z * P z)) * (σ z)⁻¹ := by field_simp
      _ = C * (σ z)⁻¹ := by rw [hz]
  have hC0 : C = 0 := by
    have hS'_fun : S' = fun z ↦ C * (σ z)⁻¹ - (sigma0 σ)⁻¹ * P z := funext hS'_eq
    have hmean : unitMean S' = C * unitMean (fun z ↦ (σ z)⁻¹) - (sigma0 σ)⁻¹ * unitMean P := by
      rw [hS'_fun, unitMean_sub ((IsPositiveLaminate.inv_reg hσ).const_mul C).intervalIntegrable
        (hP.c1.toIsPiecewiseReg.const_mul (sigma0 σ)⁻¹).intervalIntegrable,
        unitMean_smul, unitMean_smul]
    rw [unitMean_deriv_eq_zero hS.c1, hP.mean_zero, mul_zero, sub_zero] at hmean
    exact (mul_eq_zero.mp hmean.symm).resolve_right (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
  rw [hS'_eq y, hC0, zero_mul, zero_sub]
  ring

/-- Identity `\eqref{eq:Rprim_rho1}` (L734): when $\gamma \equiv 1$,
$R'(y) = -\frac{v}{\sigma(y)} P(y)$ everywhere. -/
theorem R'_eq_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (y : ℝ) :
    R' y = -v * (σ y)⁻¹ * P y := by
  obtain ⟨hQ0, hQ'0, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have hFc := flux_eq_const_of_deriv_eq_zero hR.flux_c1 fun z hz hzB ↦ by
    simp [hW0, hQ'0 z hz hzB]
  set C : ℝ := σ 0 * R' 0 +
    (v * 1 * P 0 + σ 0 * Q 0 - W0 σ Q' / sigma0 σ * (σ 0 * P 0))
  have hR'_eq : ∀ z : ℝ, R' z = C * (σ z)⁻¹ - v * (σ z)⁻¹ * P z := fun z ↦ by
    have hne : σ z ≠ 0 := IsPositiveLaminate.ne_zero hσ z
    have hz := hFc z
    simp only [hQ0 z, hW0, mul_zero, zero_div, mul_one, add_zero] at hz
    rw [eq_sub_iff_add_eq]
    calc R' z + v * (σ z)⁻¹ * P z =
          R' z * (σ z * (σ z)⁻¹) + v * (σ z)⁻¹ * P z := by rw [mul_inv_cancel₀ hne, mul_one]
      _ = (σ z * R' z + (v * P z - 0 * (σ z * P z))) * (σ z)⁻¹ := by ring
      _ = C * (σ z)⁻¹ := by rw [hz]
  have hC0 : C = 0 := by
    have hR'_fun : R' = fun z ↦ C * (σ z)⁻¹ - v * (P z * (σ z)⁻¹) := funext fun z ↦ by
      rw [hR'_eq z]; ring
    have hmean : unitMean R' =
        C * unitMean (fun z ↦ (σ z)⁻¹) - v * unitMean (fun z ↦ P z * (σ z)⁻¹) := by
      have hi1 : IntervalIntegrable (fun z ↦ C * (σ z)⁻¹) volume 0 1 :=
        ((IsPositiveLaminate.inv_reg hσ).const_mul C).intervalIntegrable
      have hi2 : IntervalIntegrable (fun z ↦ v * (P z * (σ z)⁻¹)) volume 0 1 :=
        ((hP.c1.toIsPiecewiseReg.mul
          (IsPositiveLaminate.inv_reg hσ)).const_mul v).intervalIntegrable
      rw [hR'_fun, unitMean_sub hi1 hi2, unitMean_smul, unitMean_smul]
    rw [unitMean_deriv_eq_zero hR.c1, unitMean_P_mul_inv_sigma_eq_zero hσ hP,
      mul_zero, sub_zero] at hmean
    exact (mul_eq_zero.mp hmean.symm).resolve_right (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
  rw [hR'_eq y, hC0, zero_mul, zero_sub]
  ring

/-- Identity `\eqref{sigmaRprim_rho1}` (L617): when $\gamma \equiv 1$,
$\langle \sigma R' P \rangle = -v \langle P^2 \rangle$. -/
theorem unitMean_sigma_mul_R'_mul_P_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v) :
    unitMean (fun y ↦ σ y * R' y * P y) = -v * unitMean (fun y ↦ P y ^ 2) := by
  have heq : (fun y ↦ σ y * R' y * P y) = fun y ↦ -v * P y ^ 2 := by
    ext y
    have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
    rw [R'_eq_rho1 hσ hP hQ hR y]
    field_simp
  rw [heq, unitMean_smul]

/-- Identity `\eqref{sigmaPprim_rho1}` (L622):
$\langle \sigma P' R \rangle = -\langle \sigma R \rangle$. -/
theorem unitMean_sigma_mul_P'_mul_R {B : Finset ℝ} {σ P P' R : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hR_reg : IsPiecewiseReg B R)
    (hR_mean : unitMean R = 0) :
    unitMean (fun y ↦ σ y * P' y * R y) = -unitMean (fun y ↦ σ y * R y) := by
  have hreg := IsPositiveLaminate.reg hσ
  have heq : (fun y ↦ σ y * P' y * R y) = fun y ↦ sigma0 σ * R y - σ y * R y := by
    ext y
    have hs := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    linear_combination R y * hs
  rw [heq, unitMean_sub (hR_reg.const_mul (sigma0 σ)).intervalIntegrable
    (hreg.mul hR_reg).intervalIntegrable, unitMean_smul, hR_mean, mul_zero, zero_sub]

/-- Identity `\eqref{sigmaSprim_rho1}` (L632): when $\gamma \equiv 1$,
$\langle S' P \rangle = -\frac{1}{\sigma_0}\langle P^2 \rangle$. -/
theorem unitMean_S'_mul_P_rho1 {B : Finset ℝ} {σ P P' S S' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun _ ↦ 1) P S S') :
    unitMean (fun y ↦ S' y * P y) = -(sigma0 σ)⁻¹ * unitMean (fun y ↦ P y ^ 2) := by
  have heq : (fun y ↦ S' y * P y) = fun y ↦ -(sigma0 σ)⁻¹ * P y ^ 2 := by
    ext y
    rw [S'_eq_neg_inv_sigma0_mul_P hσ hP hS y]
    ring
  rw [heq, unitMean_smul]

end FirstOrderCellProblems

end Papers.arxiv_2407_08456
