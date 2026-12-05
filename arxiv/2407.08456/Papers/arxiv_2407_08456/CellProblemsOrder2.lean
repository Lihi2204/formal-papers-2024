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

public import Papers.arxiv_2407_08456.CellProblems

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Second-Order and Model 2 Periodic Cell Problems

Formalizes the second-order Model 1 cell problems (`L`, `N`, `M`, `O`, `B`, `C`) from Appendix A.3
and the Model 2 cell problems (`R_adv`, `L_adv`, `N_adv`, `B_adv`) from Appendix A.4 of
`arXiv:2407.08456v1`, together with existence theorems and the integration-by-parts identities
used in Sections 4.5, 5.2, and 6.

## Main declarations

* `Papers.arxiv_2407_08456.coeffC1`, `Papers.arxiv_2407_08456.coeffC2`: second-order
  solvability constants `\eqref{def_C_i}`.
* `Papers.arxiv_2407_08456.IsCellL`, `IsCellN`, `IsCellM`, `IsCellO`, `IsCellB`, `IsCellC`:
  second-order Model 1 cell problems (`\eqref{cell_pb_L}`–`\eqref{cell_pb_C}`).
* `Papers.arxiv_2407_08456.IsCellRAdv`, `IsCellLAdv`, `IsCellNAdv`, `IsCellBAdv`:
  Model 2 cell problems (`\eqref{cell_pb_R_adv}`–`\eqref{cell_pb_B_adv}`).
* `Papers.arxiv_2407_08456.eq_IPPM_rho1`, `eq_IPPN_rho1`, `eq_IPPL_rho1`: second-order
  single-parameter integration-by-parts identities.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Eq. `\eqref{def_C_i}` (L515–L516): `coeffC1`, `coeffC2`.
  * Eqs. `\eqref{eq:IPPLrho1}`, `\eqref{eq:IPPM_rho}`, `\eqref{eq:IPPN_rho}` (L612, L719, L729):
    `eq_IPPL_rho1`, `eq_IPPM_rho1`, `eq_IPPN_rho1`.
  * Appendix `\ref{app:cell_second}` (L1114–L1175): `IsCellL`–`IsCellC`.
  * Appendix `\ref{app:cell_Model2}` (L1176–L1217): `IsCellRAdv`–`IsCellBAdv`.

## Formalization Notes

* Eq. `\eqref{cell_pb_N}` continuity line (L1131) prints `W_0 / \sigma_0` inside the flux
  expression where the differential equation (L1130) has `W_0 / \gamma_0`; `IsCellN` enforces
  continuity of the exact L1130 flux `\sigma(N' + V + C_2 P) + v\gamma(R + (W_0 / \gamma_0) S)`.
-/

public section

namespace Papers.arxiv_2407_08456

open MeasureTheory Set

/-! ### 1. Second-Order Model 1 Cell Problems (`L`, `N`, `M`, `O`, `B`, `C`) -/

section SecondOrderCellProblems

/-- Coefficient $\mathcal{C}_1$ (`\eqref{def_C_i}`, L515). -/
noncomputable def coeffC1 (σ γ P Q Q' R' : ℝ → ℝ) : ℝ :=
  -(sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * (Q y + R' y)) +
    W0 σ Q' / sigma0 σ ^ 2 * unitMean (fun y ↦ σ y * P y) +
    (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y)

theorem coeffC1_def (σ γ P Q Q' R' : ℝ → ℝ) :
    coeffC1 σ γ P Q Q' R' =
      -(sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * (Q y + R' y)) +
        W0 σ Q' / sigma0 σ ^ 2 * unitMean (fun y ↦ σ y * P y) +
        (gamma0 γ)⁻¹ * unitMean (fun y ↦ γ y * Q y) := by
  unfold coeffC1; rfl

/-- Coefficient $\mathcal{C}_2$ (`\eqref{def_C_i}`, L516). -/
noncomputable def coeffC2 (σ γ P' Q Q' : ℝ → ℝ) (v : ℝ) : ℝ :=
  -v / sigma0 σ * unitMean (fun y ↦ γ y * Q y * P' y) +
    W0 σ Q' / (gamma0 γ * sigma0 σ) * unitMean (fun y ↦ γ y * Q y)

theorem coeffC2_def (σ γ P' Q Q' : ℝ → ℝ) (v : ℝ) :
    coeffC2 σ γ P' Q Q' v =
      -v / sigma0 σ * unitMean (fun y ↦ γ y * Q y * P' y) +
        W0 σ Q' / (gamma0 γ * sigma0 σ) * unitMean (fun y ↦ γ y * Q y) := by
  unfold coeffC2; rfl

/-- Cell problem for $L$ (`\eqref{cell_pb_L}`, L1117). -/
def IsCellL (B : Finset ℝ) (σ γ P Q Q' R R' S L L' : ℝ → ℝ) (v : ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ σ y * R y + sigma0 σ / gamma0 γ * v * γ y * S y +
      coeffC1 σ γ P Q Q' R' * (σ y * P y))
    (fun y ↦ -σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
      sigma0 σ / gamma0 γ * (γ y * Q y) - sigma0 σ * coeffC1 σ γ P Q Q' R') L L'

theorem isCellL_def (B : Finset ℝ) (σ γ P Q Q' R R' S L L' : ℝ → ℝ) (v : ℝ) :
    IsCellL B σ γ P Q Q' R R' S L L' v = IsCellSol B σ
      (fun y ↦ σ y * R y + sigma0 σ / gamma0 γ * v * γ y * S y +
        coeffC1 σ γ P Q Q' R' * (σ y * P y))
      (fun y ↦ -σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
        sigma0 σ / gamma0 γ * (γ y * Q y) - sigma0 σ * coeffC1 σ γ P Q Q' R') L L' := by
  unfold IsCellL; rfl

@[simp]
theorem isCellL_iff {B : Finset ℝ} {σ γ P Q Q' R R' S L L' : ℝ → ℝ} {v : ℝ} :
    IsCellL B σ γ P Q Q' R R' S L L' v ↔ IsCellSol B σ
      (fun y ↦ σ y * R y + sigma0 σ / gamma0 γ * v * γ y * S y +
        coeffC1 σ γ P Q Q' R' * (σ y * P y))
      (fun y ↦ -σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
        sigma0 σ / gamma0 γ * (γ y * Q y) - sigma0 σ * coeffC1 σ γ P Q Q' R') L L' := by
  unfold IsCellL; exact Iff.rfl

/-- Cell problem for $N$ (`\eqref{cell_pb_N}`, L1127, using consistent L1130 flux
$\sigma(N' + V + \mathcal{C}_2 P) + v\gamma(R + \frac{W_0}{\gamma_0} S)$). -/
def IsCellN (B : Finset ℝ) (σ γ P P' Q Q' R S V V' N N' : ℝ → ℝ) (v : ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ σ y * (V y + coeffC2 σ γ P' Q Q' v * P y) +
      v * γ y * (R y + W0 σ Q' / gamma0 γ * S y))
    (fun y ↦ -σ y * V' y + W0 σ Q' / gamma0 γ * (γ y * Q y) -
      sigma0 σ * coeffC2 σ γ P' Q Q' v) N N'

theorem isCellN_def (B : Finset ℝ) (σ γ P P' Q Q' R S V V' N N' : ℝ → ℝ) (v : ℝ) :
    IsCellN B σ γ P P' Q Q' R S V V' N N' v = IsCellSol B σ
      (fun y ↦ σ y * (V y + coeffC2 σ γ P' Q Q' v * P y) +
        v * γ y * (R y + W0 σ Q' / gamma0 γ * S y))
      (fun y ↦ -σ y * V' y + W0 σ Q' / gamma0 γ * (γ y * Q y) -
        sigma0 σ * coeffC2 σ γ P' Q Q' v) N N' := by
  unfold IsCellN; rfl

@[simp]
theorem isCellN_iff {B : Finset ℝ} {σ γ P P' Q Q' R S V V' N N' : ℝ → ℝ} {v : ℝ} :
    IsCellN B σ γ P P' Q Q' R S V V' N N' v ↔ IsCellSol B σ
      (fun y ↦ σ y * (V y + coeffC2 σ γ P' Q Q' v * P y) +
        v * γ y * (R y + W0 σ Q' / gamma0 γ * S y))
      (fun y ↦ -σ y * V' y + W0 σ Q' / gamma0 γ * (γ y * Q y) -
        sigma0 σ * coeffC2 σ γ P' Q Q' v) N N' := by
  unfold IsCellN; exact Iff.rfl

/-- Cell problem for $M$ (`\eqref{cell_pb_M}`, L1137). -/
def IsCellM (B : Finset ℝ) (σ γ P S S' M M' : ℝ → ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ σ y * S y)
    (fun y ↦ -σ y * S' y + γ y * P y - gamma0 γ / sigma0 σ * (σ y * P y)) M M'

theorem isCellM_def (B : Finset ℝ) (σ γ P S S' M M' : ℝ → ℝ) :
    IsCellM B σ γ P S S' M M' = IsCellSol B σ
      (fun y ↦ σ y * S y)
      (fun y ↦ -σ y * S' y + γ y * P y - gamma0 γ / sigma0 σ * (σ y * P y)) M M' := by
  unfold IsCellM; rfl

@[simp]
theorem isCellM_iff {B : Finset ℝ} {σ γ P S S' M M' : ℝ → ℝ} :
    IsCellM B σ γ P S S' M M' ↔ IsCellSol B σ
      (fun y ↦ σ y * S y)
      (fun y ↦ -σ y * S' y + γ y * P y - gamma0 γ / sigma0 σ * (σ y * P y)) M M' := by
  unfold IsCellM; exact Iff.rfl

/-- Cell problem for $O$ (`\eqref{cell_pb_O}`, L1147). -/
def IsCellO (B : Finset ℝ) (σ γ V O O' : ℝ → ℝ) (v : ℝ) : Prop :=
  IsCellSol B σ (fun y ↦ v * γ y * V y) (fun _ ↦ 0) O O'

theorem isCellO_def (B : Finset ℝ) (σ γ V O O' : ℝ → ℝ) (v : ℝ) :
    IsCellO B σ γ V O O' v = IsCellSol B σ (fun y ↦ v * γ y * V y) (fun _ ↦ 0) O O' := by
  unfold IsCellO; rfl

@[simp]
theorem isCellO_iff {B : Finset ℝ} {σ γ V O O' : ℝ → ℝ} {v : ℝ} :
    IsCellO B σ γ V O O' v ↔ IsCellSol B σ (fun y ↦ v * γ y * V y) (fun _ ↦ 0) O O' := by
  unfold IsCellO; exact Iff.rfl

/-- Cell problem for $B$ (`\eqref{cell_pb_B}`, L1157). -/
def IsCellB (B_set : Finset ℝ) (σ γ P Q S A B_sol B' : ℝ → ℝ) (v : ℝ) : Prop :=
  IsCellSol B_set σ
    (fun y ↦ σ y * (unitMean (fun z ↦ γ z * Q z) / (gamma0 γ * sigma0 σ) * P y) +
      v * γ y * (A y + (gamma0 γ)⁻¹ * S y))
    (fun y ↦ γ y / gamma0 γ * Q y - unitMean (fun z ↦ γ z * Q z) / gamma0 γ) B_sol B'

theorem isCellB_def (B_set : Finset ℝ) (σ γ P Q S A B_sol B' : ℝ → ℝ) (v : ℝ) :
    IsCellB B_set σ γ P Q S A B_sol B' v = IsCellSol B_set σ
      (fun y ↦ σ y * (unitMean (fun z ↦ γ z * Q z) / (gamma0 γ * sigma0 σ) * P y) +
        v * γ y * (A y + (gamma0 γ)⁻¹ * S y))
      (fun y ↦ γ y / gamma0 γ * Q y - unitMean (fun z ↦ γ z * Q z) / gamma0 γ) B_sol B' := by
  unfold IsCellB; rfl

@[simp]
theorem isCellB_iff {B_set : Finset ℝ} {σ γ P Q S A B_sol B' : ℝ → ℝ} {v : ℝ} :
    IsCellB B_set σ γ P Q S A B_sol B' v ↔ IsCellSol B_set σ
      (fun y ↦ σ y * (unitMean (fun z ↦ γ z * Q z) / (gamma0 γ * sigma0 σ) * P y) +
        v * γ y * (A y + (gamma0 γ)⁻¹ * S y))
      (fun y ↦ γ y / gamma0 γ * Q y - unitMean (fun z ↦ γ z * Q z) / gamma0 γ) B_sol B' := by
  unfold IsCellB; exact Iff.rfl

/-- Cell problem for $C$ (`\eqref{cell_pb_C}`, L1167). -/
def IsCellC (B : Finset ℝ) (σ P A A' C C' : ℝ → ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ σ y * A y)
    (fun y ↦ -σ y * A' y + (sigma0 σ)⁻¹ * (σ y * P y)) C C'

theorem isCellC_def (B : Finset ℝ) (σ P A A' C C' : ℝ → ℝ) :
    IsCellC B σ P A A' C C' = IsCellSol B σ
      (fun y ↦ σ y * A y)
      (fun y ↦ -σ y * A' y + (sigma0 σ)⁻¹ * (σ y * P y)) C C' := by
  unfold IsCellC; rfl

@[simp]
theorem isCellC_iff {B : Finset ℝ} {σ P A A' C C' : ℝ → ℝ} :
    IsCellC B σ P A A' C C' ↔ IsCellSol B σ
      (fun y ↦ σ y * A y)
      (fun y ↦ -σ y * A' y + (sigma0 σ)⁻¹ * (σ y * P y)) C C' := by
  unfold IsCellC; exact Iff.rfl

theorem exists_isCellL {B : Finset ℝ} {σ γ P P' Q Q' R R' S S' : ℝ → ℝ} (v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hγ : IsPositiveLaminate B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q')
    (hR : IsCellR B σ γ P Q Q' R R' v) (hS : IsCellS B σ γ P S S') :
    ∃ L L' : ℝ → ℝ, IsCellL B σ γ P Q Q' R R' S L L' v := by
  have hP0 := isCellP_iff.mp hP
  have hQ0 := isCellQ_iff.mp hQ
  have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS
  have hreg := IsPositiveLaminate.reg hσ
  have hgreg := IsPositiveLaminate.reg hγ
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hg0 : gamma0 γ ≠ 0 := gamma0_ne_zero hγ
  set c1 := coeffC1 σ γ P Q Q' R'
  have hshift : IsPiecewiseReg B
      (fun y ↦ σ y * R y + sigma0 σ / gamma0 γ * v * γ y * S y + c1 * (σ y * P y)) :=
    ((hreg.mul hR0.c1.toIsPiecewiseReg).add
      ((hgreg.const_mul (sigma0 σ / gamma0 γ * v)).mul hS0.c1.toIsPiecewiseReg)).add
      ((hreg.mul hP0.c1.toIsPiecewiseReg).const_mul c1)
  have ht1 : IsPiecewiseReg B (fun y ↦ -σ y * (Q y + R' y)) := by
    have h1 := (hreg.mul (hQ0.c1.toIsPiecewiseReg.add hR0.c1.deriv_reg)).neg
    have heq : (fun y ↦ -(σ y * (Q y + R' y))) = fun y ↦ -σ y * (Q y + R' y) := by ext y; ring
    rwa [heq] at h1
  have ht2 : IsPiecewiseReg B (fun y ↦ W0 σ Q' / sigma0 σ * (σ y * P y)) :=
    (hreg.mul hP0.c1.toIsPiecewiseReg).const_mul (W0 σ Q' / sigma0 σ)
  have ht3 : IsPiecewiseReg B (fun y ↦ sigma0 σ / gamma0 γ * (γ y * Q y)) :=
    (hgreg.mul hQ0.c1.toIsPiecewiseReg).const_mul (sigma0 σ / gamma0 γ)
  have hrhs : IsPiecewiseReg B (fun y ↦ -σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
      sigma0 σ / gamma0 γ * (γ y * Q y) - sigma0 σ * c1) :=
    ((ht1.add ht2).add ht3).sub (isPiecewiseReg_const B (sigma0 σ * c1))
  have hmean : unitMean (fun y ↦ -σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
      sigma0 σ / gamma0 γ * (γ y * Q y) - sigma0 σ * c1) = 0 := by
    rw [unitMean_sub ((ht1.add ht2).add ht3).intervalIntegrable intervalIntegrable_const,
      unitMean_add (ht1.add ht2).intervalIntegrable ht3.intervalIntegrable,
      unitMean_add ht1.intervalIntegrable ht2.intervalIntegrable, unitMean_const]
    have hm1 : unitMean (fun y ↦ -σ y * (Q y + R' y)) =
        -unitMean (fun y ↦ σ y * (Q y + R' y)) := by
      have heq : (fun y ↦ -σ y * (Q y + R' y)) = fun y ↦ -(σ y * (Q y + R' y)) := by ext y; ring
      rw [heq, unitMean_neg]
    rw [hm1, unitMean_smul, unitMean_smul]
    change -unitMean (fun y ↦ σ y * (Q y + R' y)) +
      W0 σ Q' / sigma0 σ * unitMean (fun y ↦ σ y * P y) +
      sigma0 σ / gamma0 γ * unitMean (fun y ↦ γ y * Q y) -
      sigma0 σ * coeffC1 σ γ P Q Q' R' = 0
    rw [coeffC1_def]
    field_simp
    ring
  obtain ⟨L, L', hL⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨L, L', isCellL_iff.mpr (isCellSol_iff.mpr hL)⟩

theorem exists_isCellN {B : Finset ℝ} {σ γ P P' Q Q' R R' S S' V V' : ℝ → ℝ} (v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hγ : IsPositiveLaminate B γ)
    (hP : IsCellP B σ P P') (hQ : IsCellQ B σ γ v Q Q')
    (hR : IsCellR B σ γ P Q Q' R R' v) (hS : IsCellS B σ γ P S S')
    (hV : IsCellV B σ γ Q V V' v) :
    ∃ N N' : ℝ → ℝ, IsCellN B σ γ P P' Q Q' R S V V' N N' v := by
  have hP0 := isCellP_iff.mp hP
  have hQ0 := isCellQ_iff.mp hQ
  have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS
  have hV0 := isCellV_iff.mp hV
  have hreg := IsPositiveLaminate.reg hσ
  have hgreg := IsPositiveLaminate.reg hγ
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hg0 : gamma0 γ ≠ 0 := gamma0_ne_zero hγ
  set c2 := coeffC2 σ γ P' Q Q' v
  have hshift : IsPiecewiseReg B
      (fun y ↦ σ y * (V y + c2 * P y) + v * γ y * (R y + W0 σ Q' / gamma0 γ * S y)) :=
    (hreg.mul (hV0.c1.toIsPiecewiseReg.add (hP0.c1.toIsPiecewiseReg.const_mul c2))).add
      ((hgreg.const_mul v).mul
        (hR0.c1.toIsPiecewiseReg.add (hS0.c1.toIsPiecewiseReg.const_mul (W0 σ Q' / gamma0 γ))))
  have ht1 : IsPiecewiseReg B (fun y ↦ -σ y * V' y) := by
    have h1 := (hreg.mul hV0.c1.deriv_reg).neg
    have heq : (fun y ↦ -(σ y * V' y)) = fun y ↦ -σ y * V' y := by ext y; ring
    rwa [heq] at h1
  have ht2 : IsPiecewiseReg B (fun y ↦ W0 σ Q' / gamma0 γ * (γ y * Q y)) :=
    (hgreg.mul hQ0.c1.toIsPiecewiseReg).const_mul (W0 σ Q' / gamma0 γ)
  have hrhs : IsPiecewiseReg B
      (fun y ↦ -σ y * V' y + W0 σ Q' / gamma0 γ * (γ y * Q y) - sigma0 σ * c2) :=
    (ht1.add ht2).sub (isPiecewiseReg_const B (sigma0 σ * c2))
  have hmean : unitMean
      (fun y ↦ -σ y * V' y + W0 σ Q' / gamma0 γ * (γ y * Q y) - sigma0 σ * c2) = 0 := by
    rw [unitMean_sub (ht1.add ht2).intervalIntegrable intervalIntegrable_const,
      unitMean_add ht1.intervalIntegrable ht2.intervalIntegrable, unitMean_const]
    have hm1 : unitMean (fun y ↦ -σ y * V' y) = -unitMean (fun y ↦ σ y * V' y) := by
      have heq : (fun y ↦ -σ y * V' y) = fun y ↦ -(σ y * V' y) := by ext y; ring
      rw [heq, unitMean_neg]
    rw [hm1, unitMean_smul, eq_IPP6 hσ hP hV]
    change -(v * unitMean (fun y ↦ γ y * Q y * P' y)) +
      W0 σ Q' / gamma0 γ * unitMean (fun y ↦ γ y * Q y) -
      sigma0 σ * coeffC2 σ γ P' Q Q' v = 0
    rw [coeffC2_def]
    field_simp
    ring
  obtain ⟨N, N', hN⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨N, N', isCellN_iff.mpr (isCellSol_iff.mpr hN)⟩

theorem exists_isCellM {B : Finset ℝ} {σ γ P P' S S' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ γ P S S') :
    ∃ M M' : ℝ → ℝ, IsCellM B σ γ P S S' M M' := by
  have hP0 := isCellP_iff.mp hP
  have hS0 := isCellS_iff.mp hS
  have hreg := IsPositiveLaminate.reg hσ
  have hshift := hreg.mul hS0.c1.toIsPiecewiseReg
  have ht1 : IsPiecewiseReg B (fun y ↦ -σ y * S' y) := by
    have h1 := (hreg.mul hS0.c1.deriv_reg).neg
    have heq : (fun y ↦ -(σ y * S' y)) = fun y ↦ -σ y * S' y := by ext y; ring
    rwa [heq] at h1
  have ht2 := hγ.mul hP0.c1.toIsPiecewiseReg
  have ht3 := (hreg.mul hP0.c1.toIsPiecewiseReg).const_mul (gamma0 γ / sigma0 σ)
  have hrhs := (ht1.add ht2).sub ht3
  have hmean : unitMean (fun y ↦ -σ y * S' y + γ y * P y - gamma0 γ / sigma0 σ * (σ y * P y)) =
      0 := by
    rw [unitMean_sub (ht1.add ht2).intervalIntegrable ht3.intervalIntegrable,
      unitMean_add ht1.intervalIntegrable ht2.intervalIntegrable, unitMean_smul]
    have hm1 : unitMean (fun y ↦ -σ y * S' y) = -unitMean (fun y ↦ σ y * S' y) := by
      have heq : (fun y ↦ -σ y * S' y) = fun y ↦ -(σ y * S' y) := by ext y; ring
      rw [heq, unitMean_neg]
    rw [hm1, eq_IPP4 hσ hγ hP hS]
    ring
  obtain ⟨M, M', hM⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨M, M', isCellM_iff.mpr (isCellSol_iff.mpr hM)⟩

theorem exists_isCellO {B : Finset ℝ} {σ γ Q V V' : ℝ → ℝ} (v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hγ : IsPiecewiseReg B γ) (hV : IsCellV B σ γ Q V V' v) :
    ∃ O O' : ℝ → ℝ, IsCellO B σ γ V O O' v := by
  have hV0 := isCellV_iff.mp hV
  obtain ⟨O, O', hO⟩ := exists_cellSol hσ ((hγ.const_mul v).mul hV0.c1.toIsPiecewiseReg)
    (isPiecewiseReg_const B 0) unitMean_zero
  exact ⟨O, O', isCellO_iff.mpr (isCellSol_iff.mpr hO)⟩

theorem exists_isCellB {B_set : Finset ℝ} {σ γ P P' Q Q' S S' A A' : ℝ → ℝ} (v : ℝ)
    (hσ : IsPositiveLaminate B_set σ) (hγ : IsPositiveLaminate B_set γ)
    (hP : IsCellP B_set σ P P') (hQ : IsCellQ B_set σ γ v Q Q')
    (hS : IsCellS B_set σ γ P S S') (hA : IsCellA B_set σ P A A') :
    ∃ B_sol B' : ℝ → ℝ, IsCellB B_set σ γ P Q S A B_sol B' v := by
  have hP0 := isCellP_iff.mp hP
  have hQ0 := isCellQ_iff.mp hQ
  have hS0 := isCellS_iff.mp hS
  have hA0 := isCellA_iff.mp hA
  have hreg := IsPositiveLaminate.reg hσ
  have hgreg := IsPositiveLaminate.reg hγ
  have hshift : IsPiecewiseReg B_set
      (fun y ↦ σ y * (unitMean (fun z ↦ γ z * Q z) / (gamma0 γ * sigma0 σ) * P y) +
        v * γ y * (A y + (gamma0 γ)⁻¹ * S y)) :=
    (hreg.mul (hP0.c1.toIsPiecewiseReg.const_mul
      (unitMean (fun z ↦ γ z * Q z) / (gamma0 γ * sigma0 σ)))).add
      ((hgreg.const_mul v).mul
        (hA0.c1.toIsPiecewiseReg.add (hS0.c1.toIsPiecewiseReg.const_mul (gamma0 γ)⁻¹)))
  have ht1 : IsPiecewiseReg B_set (fun y ↦ γ y / gamma0 γ * Q y) := by
    have h1 := (hgreg.mul hQ0.c1.toIsPiecewiseReg).const_mul (gamma0 γ)⁻¹
    have heq : (fun y ↦ (gamma0 γ)⁻¹ * (γ y * Q y)) = fun y ↦ γ y / gamma0 γ * Q y := by
      ext y; ring
    rwa [heq] at h1
  have hrhs := ht1.sub (isPiecewiseReg_const B_set (unitMean (fun z ↦ γ z * Q z) / gamma0 γ))
  have hmean : unitMean (fun y ↦ γ y / gamma0 γ * Q y - unitMean (fun z ↦ γ z * Q z) / gamma0 γ) =
      0 := by
    rw [unitMean_sub ht1.intervalIntegrable intervalIntegrable_const, unitMean_const]
    have ha : (fun y ↦ γ y / gamma0 γ * Q y) = fun y ↦ (gamma0 γ)⁻¹ * (γ y * Q y) := by
      ext y; ring
    rw [ha, unitMean_smul]
    ring
  obtain ⟨B_sol, B', hB⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨B_sol, B', isCellB_iff.mpr (isCellSol_iff.mpr hB)⟩

theorem exists_isCellC {B : Finset ℝ} {σ P P' A A' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (hA : IsCellA B σ P A A') :
    ∃ C C' : ℝ → ℝ, IsCellC B σ P A A' C C' := by
  have hP0 := isCellP_iff.mp hP
  have hA0 := isCellA_iff.mp hA
  have hreg := IsPositiveLaminate.reg hσ
  have hshift := hreg.mul hA0.c1.toIsPiecewiseReg
  have ht1 : IsPiecewiseReg B (fun y ↦ -σ y * A' y) := by
    have h1 := (hreg.mul hA0.c1.deriv_reg).neg
    have heq : (fun y ↦ -(σ y * A' y)) = fun y ↦ -σ y * A' y := by ext y; ring
    rwa [heq] at h1
  have ht2 := (hreg.mul hP0.c1.toIsPiecewiseReg).const_mul (sigma0 σ)⁻¹
  have hrhs := ht1.add ht2
  have hmean : unitMean (fun y ↦ -σ y * A' y + (sigma0 σ)⁻¹ * (σ y * P y)) = 0 := by
    rw [unitMean_add ht1.intervalIntegrable ht2.intervalIntegrable, unitMean_smul]
    have hm1 : unitMean (fun y ↦ -σ y * A' y) = -unitMean (fun y ↦ σ y * A' y) := by
      have heq : (fun y ↦ -σ y * A' y) = fun y ↦ -(σ y * A' y) := by ext y; ring
      rw [heq, unitMean_neg]
    rw [hm1, eq_IPP8 hσ hP hA, neg_add_cancel]
  obtain ⟨C, C', hC⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨C, C', isCellC_iff.mpr (isCellSol_iff.mpr hC)⟩

/-- Eq. `\eqref{eq:IPPM_rho}` (L719): when $\gamma \equiv 1$,
$\langle \sigma M' \rangle = \langle \sigma S P' \rangle - \langle \sigma S' P \rangle +
\langle P^2 \rangle - \frac{1}{\sigma_0}\langle \sigma P^2 \rangle$. -/
theorem eq_IPPM_rho1 {B : Finset ℝ} {σ P P' S S' M M' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hS : IsCellS B σ (fun _ ↦ 1) P S S') (hM : IsCellM B σ (fun _ ↦ 1) P S S' M M') :
    unitMean (fun y ↦ σ y * M' y) =
      unitMean (fun y ↦ σ y * S y * P' y) - unitMean (fun y ↦ σ y * S' y * P y) +
        unitMean (fun y ↦ P y ^ 2) - (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y ^ 2) := by
  have hP0 := isCellP_iff.mp hP
  have hS0 := isCellS_iff.mp hS
  have hM0 := isCellM_iff.mp hM
  have hreg := IsPositiveLaminate.reg hσ
  have hm := hM0.unitMean_sigma_mul_deriv_eq hσ hP
  have h1 : IsPiecewiseReg B (fun y ↦ σ y * S' y * P y) :=
    (hreg.mul hS0.c1.deriv_reg).mul hP0.c1.toIsPiecewiseReg
  have h2 : IsPiecewiseReg B (fun y ↦ P y ^ 2) := hP0.c1.toIsPiecewiseReg.sq
  have h3 : IsPiecewiseReg B (fun y ↦ (sigma0 σ)⁻¹ * (σ y * P y ^ 2)) :=
    (hreg.mul h2).const_mul (sigma0 σ)⁻¹
  have heq : (fun y ↦ (-σ y * S' y + 1 * P y - gamma0 (fun _ ↦ 1) / sigma0 σ * (σ y * P y)) * P y) =
      fun y ↦ (-(σ y * S' y * P y) + P y ^ 2) - (sigma0 σ)⁻¹ * (σ y * P y ^ 2) := by
    ext y
    simp only [gamma0_const]
    ring
  rw [heq, unitMean_sub (h1.neg.add h2).intervalIntegrable h3.intervalIntegrable,
    unitMean_add h1.neg.intervalIntegrable h2.intervalIntegrable,
    unitMean_neg, unitMean_smul] at hm
  linarith

/-- Eq. `\eqref{eq:IPPN_rho}` (L729): when $\gamma \equiv 1$,
$\langle \sigma N' \rangle = -v \langle P R' \rangle$. -/
theorem eq_IPPN_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' S V V' N N' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (hV : IsCellV B σ (fun _ ↦ 1) Q V V' v)
    (hN : IsCellN B σ (fun _ ↦ 1) P P' Q Q' R S V V' N N' v) :
    unitMean (fun y ↦ σ y * N' y) = -v * unitMean (fun y ↦ P y * R' y) := by
  have hP0 := isCellP_iff.mp hP
  have hR0 := isCellR_iff.mp hR
  have hV_sol := isCellV_iff.mp hV
  have hN0 := isCellN_iff.mp hN
  have hreg := IsPositiveLaminate.reg hσ
  obtain ⟨hQ0, _, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have hV0_sol : IsCellSol B σ (fun y ↦ v * 1 * Q y) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    isCellSol_iff.mpr ⟨isPiecewiseC1Periodic_const B 0, unitMean_zero, by
      have heq : (fun y ↦ σ y * (0 : ℝ) + v * 1 * Q y) = fun _ ↦ 0 := by ext y; simp [hQ0 y]
      rw [heq]
      exact isPiecewiseC1Periodic_const B 0⟩
  obtain ⟨hV0, hV'0⟩ := hV_sol.unique hσ hV0_sol
  have hC2 : coeffC2 σ (fun _ ↦ 1) P' Q Q' v = 0 := by
    rw [coeffC2_def]
    have h1 : (fun y ↦ (1 : ℝ) * Q y * P' y) = fun _ ↦ 0 := by ext y; simp [hQ0 y]
    have h2 : (fun y ↦ (1 : ℝ) * Q y) = fun _ ↦ 0 := by ext y; simp [hQ0 y]
    rw [h1, h2, unitMean_zero]
    ring
  have hm := hN0.unitMean_sigma_mul_deriv_eq hσ hP
  have hrhs_zero : unitMean (fun y ↦
      (-σ y * V' y + W0 σ Q' / gamma0 (fun _ ↦ 1) * (1 * Q y) -
        sigma0 σ * coeffC2 σ (fun _ ↦ 1) P' Q Q' v) * P y) = 0 := by
    have heq : (fun y ↦ (-σ y * V' y + W0 σ Q' / gamma0 (fun _ ↦ 1) * (1 * Q y) -
        sigma0 σ * coeffC2 σ (fun _ ↦ 1) P' Q Q' v) * P y) = fun y ↦ -σ y * V' y * P y := by
      ext y; simp [hQ0 y, hW0, hC2]
    have h0c1 : IsPiecewiseC1Periodic B (fun _ ↦ (0 : ℝ)) (fun y ↦ -σ y * V' y * P y) :=
      isPiecewiseC1Periodic_iff.mpr
        ⟨fun _ ↦ rfl, continuous_const,
          (hreg.neg.mul hV_sol.c1.deriv_reg).mul hP0.c1.toIsPiecewiseReg,
          fun y hy hyB ↦ by
            have hzero : -σ y * V' y * P y = 0 := by simp [hV'0 y hy hyB]
            rw [hzero]
            exact hasDerivAt_const y (0 : ℝ)⟩
    rw [heq, unitMean_deriv_eq_zero h0c1]
  have hsh_eq : unitMean (fun y ↦
      (σ y * (V y + coeffC2 σ (fun _ ↦ 1) P' Q Q' v * P y) +
        v * 1 * (R y + W0 σ Q' / gamma0 (fun _ ↦ 1) * S y)) * P' y) =
      v * unitMean (fun y ↦ R y * P' y) := by
    have heq : (fun y ↦ (σ y * (V y + coeffC2 σ (fun _ ↦ 1) P' Q Q' v * P y) +
        v * 1 * (R y + W0 σ Q' / gamma0 (fun _ ↦ 1) * S y)) * P' y) =
        fun y ↦ v * (R y * P' y) := by
      ext y; simp [hV0 y, hC2, hW0]; ring
    rw [heq, unitMean_smul]
  have hibp : unitMean (fun y ↦ R y * P' y) = -unitMean (fun y ↦ P y * R' y) := by
    have h := unitMean_mul_deriv_eq_neg hR0.c1 hP0.c1
    have hcomm : (fun y ↦ R' y * P y) = fun y ↦ P y * R' y := by ext y; ring
    rw [hcomm] at h
    linarith
  rw [hrhs_zero, zero_add, hsh_eq, hibp] at hm
  linarith

/-- Eq. `\eqref{eq:IPPLrho1}` (L612): when $\gamma \equiv 1$,
$\langle \sigma L' \rangle = \langle \sigma R P' \rangle - \langle \sigma R' P \rangle -
\sigma_0 v \langle S' P \rangle +
\frac{1}{\sigma_0} \langle \sigma R' \rangle \langle \sigma P \rangle$. -/
theorem eq_IPPL_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' S S' L L' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (hL : IsCellL B σ (fun _ ↦ 1) P Q Q' R R' S L L' v) :
    unitMean (fun y ↦ σ y * L' y) =
      unitMean (fun y ↦ σ y * R y * P' y) - unitMean (fun y ↦ σ y * R' y * P y) -
        sigma0 σ * v * unitMean (fun y ↦ S' y * P y) +
        (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * R' y) * unitMean (fun y ↦ σ y * P y) := by
  have hP0 := isCellP_iff.mp hP
  have hR0 := isCellR_iff.mp hR
  have hS0 := isCellS_iff.mp hS
  have hL0 := isCellL_iff.mp hL
  have hreg := IsPositiveLaminate.reg hσ
  obtain ⟨hQ0, _, hW0⟩ := Q_eq_zero_of_gamma_const hσ hP hQ
  have hC1 : coeffC1 σ (fun _ ↦ 1) P Q Q' R' =
      -(sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * R' y) := by
    rw [coeffC1_def]
    have h1 : (fun y ↦ σ y * (Q y + R' y)) = fun y ↦ σ y * R' y := by ext y; simp [hQ0 y]
    have h2 : (fun y ↦ (1 : ℝ) * Q y) = fun _ ↦ 0 := by ext y; simp [hQ0 y]
    rw [h1, h2, hW0, unitMean_zero]
    ring
  have hm := hL0.unitMean_sigma_mul_deriv_eq hσ hP
  have hrhs_eq : unitMean (fun y ↦
      (-σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
        sigma0 σ / gamma0 (fun _ ↦ 1) * (1 * Q y) -
        sigma0 σ * coeffC1 σ (fun _ ↦ 1) P Q Q' R') * P y) =
      -unitMean (fun y ↦ σ y * R' y * P y) := by
    have heq : (fun y ↦ (-σ y * (Q y + R' y) + W0 σ Q' / sigma0 σ * (σ y * P y) +
        sigma0 σ / gamma0 (fun _ ↦ 1) * (1 * Q y) -
        sigma0 σ * coeffC1 σ (fun _ ↦ 1) P Q Q' R') * P y) =
        fun y ↦ -(σ y * R' y * P y) - (sigma0 σ * coeffC1 σ (fun _ ↦ 1) P Q Q' R') * P y := by
      ext y; simp [hQ0 y, hW0]; ring
    rw [heq,
      unitMean_sub ((hreg.mul hR0.c1.deriv_reg).mul hP0.c1.toIsPiecewiseReg).neg.intervalIntegrable
        (hP0.c1.toIsPiecewiseReg.const_mul _).intervalIntegrable,
      unitMean_neg, unitMean_smul, hP0.mean_zero, mul_zero, sub_zero]
  have hsh_eq : unitMean (fun y ↦
      (σ y * R y + sigma0 σ / gamma0 (fun _ ↦ 1) * v * 1 * S y +
        coeffC1 σ (fun _ ↦ 1) P Q Q' R' * (σ y * P y)) * P' y) =
      unitMean (fun y ↦ σ y * R y * P' y) - sigma0 σ * v * unitMean (fun y ↦ S' y * P y) +
        (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * R' y) * unitMean (fun y ↦ σ y * P y) := by
    set c1 := coeffC1 σ (fun _ ↦ 1) P Q Q' R'
    have t1 : IsPiecewiseReg B (fun y ↦ σ y * R y * P' y) :=
      (hreg.mul hR0.c1.toIsPiecewiseReg).mul hP0.c1.deriv_reg
    have t2 : IsPiecewiseReg B (fun y ↦ (sigma0 σ * v) * (S y * P' y)) :=
      (hS0.c1.toIsPiecewiseReg.mul hP0.c1.deriv_reg).const_mul (sigma0 σ * v)
    have t3 : IsPiecewiseReg B (fun y ↦ c1 * (σ y * P y * P' y)) :=
      ((hreg.mul hP0.c1.toIsPiecewiseReg).mul hP0.c1.deriv_reg).const_mul c1
    have heq : (fun y ↦ (σ y * R y + sigma0 σ / gamma0 (fun _ ↦ 1) * v * 1 * S y +
        c1 * (σ y * P y)) * P' y) =
        fun y ↦ (σ y * R y * P' y + (sigma0 σ * v) * (S y * P' y)) +
          c1 * (σ y * P y * P' y) := by
      ext y; simp only [gamma0_const]; ring
    have hibp : unitMean (fun y ↦ S y * P' y) = -unitMean (fun y ↦ S' y * P y) :=
      unitMean_mul_deriv_eq_neg hS0.c1 hP0.c1
    rw [heq, unitMean_add (t1.add t2).intervalIntegrable t3.intervalIntegrable,
      unitMean_add t1.intervalIntegrable t2.intervalIntegrable,
      unitMean_smul, unitMean_smul, hibp, unitMean_sigma_mul_P_mul_P' hσ hP, hC1]
    ring
  rw [hrhs_eq, hsh_eq] at hm
  linarith

end SecondOrderCellProblems

/-! ### 2. Model 2 Cell Problems (`R_adv`, `L_adv`, `N_adv`, `B_adv`) -/

section Model2CellProblems

/-- Model 2 cell problem for $R_{\mathrm{adv}}$ (`\eqref{cell_pb_R_adv}`, L1179). -/
def IsCellRAdv (B : Finset ℝ) (σ ρ P RAdv RAdv' : ℝ → ℝ) (c v : ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ v * c * gamma0 ρ * P y)
    (fun y ↦ (ρ y - gamma0 ρ) * c * v) RAdv RAdv'

theorem isCellRAdv_def (B : Finset ℝ) (σ ρ P RAdv RAdv' : ℝ → ℝ) (c v : ℝ) :
    IsCellRAdv B σ ρ P RAdv RAdv' c v = IsCellSol B σ
      (fun y ↦ v * c * gamma0 ρ * P y)
      (fun y ↦ (ρ y - gamma0 ρ) * c * v) RAdv RAdv' := by
  unfold IsCellRAdv; rfl

@[simp]
theorem isCellRAdv_iff {B : Finset ℝ} {σ ρ P RAdv RAdv' : ℝ → ℝ} {c v : ℝ} :
    IsCellRAdv B σ ρ P RAdv RAdv' c v ↔ IsCellSol B σ
      (fun y ↦ v * c * gamma0 ρ * P y)
      (fun y ↦ (ρ y - gamma0 ρ) * c * v) RAdv RAdv' := by
  unfold IsCellRAdv; exact Iff.rfl

/-- Model 2 cell problem for $L_{\mathrm{adv}}$ (`\eqref{cell_pb_L_adv}`, L1189). -/
def IsCellLAdv (B : Finset ℝ) (σ ρ P S RAdv RAdv' LAdv LAdv' : ℝ → ℝ) (c v : ℝ) : Prop :=
  IsCellSol B σ
    (fun y ↦ v * sigma0 σ * S y + σ y * RAdv y)
    (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y) LAdv LAdv'

theorem isCellLAdv_def (B : Finset ℝ) (σ ρ P S RAdv RAdv' LAdv LAdv' : ℝ → ℝ) (c v : ℝ) :
    IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v = IsCellSol B σ
      (fun y ↦ v * sigma0 σ * S y + σ y * RAdv y)
      (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y) LAdv LAdv' := by
  unfold IsCellLAdv; rfl

@[simp]
theorem isCellLAdv_iff {B : Finset ℝ} {σ ρ P S RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v : ℝ} :
    IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v ↔ IsCellSol B σ
      (fun y ↦ v * sigma0 σ * S y + σ y * RAdv y)
      (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y) LAdv LAdv' := by
  unfold IsCellLAdv; exact Iff.rfl

/-- Model 2 cell problem for $N_{\mathrm{adv}}$ (`\eqref{cell_pb_N_adv}`, L1199). -/
def IsCellNAdv (B : Finset ℝ) (σ ρ RAdv NAdv NAdv' : ℝ → ℝ) (c v : ℝ) : Prop :=
  IsCellSol B σ (fun y ↦ gamma0 ρ * c * v * RAdv y) (fun _ ↦ 0) NAdv NAdv'

theorem isCellNAdv_def (B : Finset ℝ) (σ ρ RAdv NAdv NAdv' : ℝ → ℝ) (c v : ℝ) :
    IsCellNAdv B σ ρ RAdv NAdv NAdv' c v =
      IsCellSol B σ (fun y ↦ gamma0 ρ * c * v * RAdv y) (fun _ ↦ 0) NAdv NAdv' := by
  unfold IsCellNAdv; rfl

@[simp]
theorem isCellNAdv_iff {B : Finset ℝ} {σ ρ RAdv NAdv NAdv' : ℝ → ℝ} {c v : ℝ} :
    IsCellNAdv B σ ρ RAdv NAdv NAdv' c v ↔
      IsCellSol B σ (fun y ↦ gamma0 ρ * c * v * RAdv y) (fun _ ↦ 0) NAdv NAdv' := by
  unfold IsCellNAdv; exact Iff.rfl

/-- Model 2 cell problem for $B_{\mathrm{adv}}$ (`\eqref{cell_pb_B_adv}`, L1209). -/
def IsCellBAdv (B : Finset ℝ) (σ ρ A' S' BAdv BAdv' : ℝ → ℝ) (c v : ℝ) : Prop :=
  IsCellSol B σ (fun _ ↦ 0) (fun y ↦ -v * (gamma0 ρ * c * A' y + S' y)) BAdv BAdv'

theorem isCellBAdv_def (B : Finset ℝ) (σ ρ A' S' BAdv BAdv' : ℝ → ℝ) (c v : ℝ) :
    IsCellBAdv B σ ρ A' S' BAdv BAdv' c v =
      IsCellSol B σ (fun _ ↦ 0) (fun y ↦ -v * (gamma0 ρ * c * A' y + S' y)) BAdv BAdv' := by
  unfold IsCellBAdv; rfl

@[simp]
theorem isCellBAdv_iff {B : Finset ℝ} {σ ρ A' S' BAdv BAdv' : ℝ → ℝ} {c v : ℝ} :
    IsCellBAdv B σ ρ A' S' BAdv BAdv' c v ↔
      IsCellSol B σ (fun _ ↦ 0) (fun y ↦ -v * (gamma0 ρ * c * A' y + S' y)) BAdv BAdv' := by
  unfold IsCellBAdv; exact Iff.rfl

theorem exists_isCellRAdv {B : Finset ℝ} {σ ρ P P' : ℝ → ℝ} (c v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ) (hP : IsCellP B σ P P') :
    ∃ RAdv RAdv' : ℝ → ℝ, IsCellRAdv B σ ρ P RAdv RAdv' c v := by
  have hP0 := isCellP_iff.mp hP
  have hshift := hP0.c1.toIsPiecewiseReg.const_mul (v * c * gamma0 ρ)
  have hrhs : IsPiecewiseReg B (fun y ↦ (ρ y - gamma0 ρ) * c * v) := by
    have h1 := (hρ.sub (isPiecewiseReg_const B (gamma0 ρ))).const_mul (c * v)
    have heq : (fun y ↦ c * v * (ρ y - gamma0 ρ)) = fun y ↦ (ρ y - gamma0 ρ) * c * v := by
      ext y; ring
    rwa [heq] at h1
  have hmean : unitMean (fun y ↦ (ρ y - gamma0 ρ) * c * v) = 0 := by
    have heq : (fun y ↦ (ρ y - gamma0 ρ) * c * v) = fun y ↦ (c * v) * (ρ y - gamma0 ρ) := by
      ext y; ring
    rw [heq, unitMean_smul, unitMean_sub hρ.intervalIntegrable intervalIntegrable_const,
      unitMean_const, gamma0_def, sub_self, mul_zero]
  obtain ⟨RAdv, RAdv', hRAdv⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨RAdv, RAdv', isCellRAdv_iff.mpr (isCellSol_iff.mpr hRAdv)⟩

theorem exists_isCellLAdv {B : Finset ℝ} {σ ρ P P' S S' RAdv RAdv' : ℝ → ℝ} (c v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v) :
    ∃ LAdv LAdv' : ℝ → ℝ, IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v := by
  have hP0 := isCellP_iff.mp hP
  have hS0 := isCellS_iff.mp hS
  have hRAdv0 := isCellRAdv_iff.mp hRAdv
  have hreg := IsPositiveLaminate.reg hσ
  have hshift := (hS0.c1.toIsPiecewiseReg.const_mul (v * sigma0 σ)).add
    (hreg.mul hRAdv0.c1.toIsPiecewiseReg)
  have ht1 : IsPiecewiseReg B (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y) := by
    have h1 := (((hρ.sub (isPiecewiseReg_const B (gamma0 ρ))).const_mul (c * v)).mul
      hP0.c1.toIsPiecewiseReg)
    have heq : (fun y ↦ c * v * (ρ y - gamma0 ρ) * P y) =
        fun y ↦ (ρ y - gamma0 ρ) * c * v * P y := by ext y; ring
    rwa [heq] at h1
  have ht2 := hreg.mul hRAdv0.c1.deriv_reg
  have hrhs := ht1.sub ht2
  have hmean : unitMean (fun y ↦ (ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y) = 0 := by
    rw [unitMean_sub ht1.intervalIntegrable ht2.intervalIntegrable]
    have hR := hRAdv0.unitMean_sigma_mul_deriv_eq hσ hP
    have h0 : unitMean (fun y ↦ v * c * gamma0 ρ * P y * P' y) = 0 := by
      have ha : (fun y ↦ v * c * gamma0 ρ * P y * P' y) =
          fun y ↦ (v * c * gamma0 ρ) * (P y * P' y) := by ext y; ring
      have hPP' : unitMean (fun y ↦ P y * P' y) = 0 := by
        have hibp := unitMean_mul_deriv_eq_neg hP0.c1 hP0.c1
        have hcomm : (fun y ↦ P' y * P y) = fun y ↦ P y * P' y := by ext y; ring
        rw [hcomm] at hibp
        linarith
      rw [ha, unitMean_smul, hPP', mul_zero]
    rw [h0, add_zero] at hR
    linarith
  obtain ⟨LAdv, LAdv', hLAdv⟩ := exists_cellSol hσ hshift hrhs hmean
  exact ⟨LAdv, LAdv', isCellLAdv_iff.mpr (isCellSol_iff.mpr hLAdv)⟩

theorem exists_isCellNAdv {B : Finset ℝ} {σ ρ P RAdv RAdv' : ℝ → ℝ} (c v : ℝ)
    (hσ : IsPositiveLaminate B σ) (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v) :
    ∃ NAdv NAdv' : ℝ → ℝ, IsCellNAdv B σ ρ RAdv NAdv NAdv' c v := by
  have hRAdv0 := isCellRAdv_iff.mp hRAdv
  obtain ⟨NAdv, NAdv', hNAdv⟩ := exists_cellSol hσ
    (hRAdv0.c1.toIsPiecewiseReg.const_mul (gamma0 ρ * c * v))
    (isPiecewiseReg_const B 0) unitMean_zero
  exact ⟨NAdv, NAdv', isCellNAdv_iff.mpr (isCellSol_iff.mpr hNAdv)⟩

theorem exists_isCellBAdv {B : Finset ℝ} {σ ρ P A A' S S' : ℝ → ℝ} (c v : ℝ)
    (hσ : IsPositiveLaminate B σ)
    (hA : IsCellA B σ P A A') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S') :
    ∃ BAdv BAdv' : ℝ → ℝ, IsCellBAdv B σ ρ A' S' BAdv BAdv' c v := by
  have hA0 := isCellA_iff.mp hA
  have hS0 := isCellS_iff.mp hS
  have hrhs : IsPiecewiseReg B (fun y ↦ -v * (gamma0 ρ * c * A' y + S' y)) :=
    ((hA0.c1.deriv_reg.const_mul (gamma0 ρ * c)).add hS0.c1.deriv_reg).const_mul (-v)
  have hmean : unitMean (fun y ↦ -v * (gamma0 ρ * c * A' y + S' y)) = 0 := by
    rw [unitMean_smul,
      unitMean_add (hA0.c1.deriv_reg.const_mul (gamma0 ρ * c)).intervalIntegrable
        hS0.c1.deriv_reg.intervalIntegrable,
      unitMean_smul, unitMean_deriv_eq_zero hA0.c1, unitMean_deriv_eq_zero hS0.c1]
    ring
  obtain ⟨BAdv, BAdv', hBAdv⟩ := exists_cellSol hσ (isPiecewiseReg_const B 0) hrhs hmean
  exact ⟨BAdv, BAdv', isCellBAdv_iff.mpr (isCellSol_iff.mpr hBAdv)⟩

end Model2CellProblems

end Papers.arxiv_2407_08456
