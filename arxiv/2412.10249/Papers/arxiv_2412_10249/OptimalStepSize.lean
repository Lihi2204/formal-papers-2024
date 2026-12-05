module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Papers.arxiv_2412_10249.StepSizeRange

import Mathlib.Tactic.Positivity

/-!
# Optimal Step-Size Characterization for Primal-Dual SAGA

This module formalizes the global uniqueness and piecewise closed-form characterization of the
optimal step size minimizing the $(c, \rho)$-parameterized Lyapunov contraction factor
$\theta_{c,\rho}(\eta)$, existence of strictly contractive parameters $(\sigma, a, b)$ for
arbitrary operator constants and positive sampling probabilities, and the Balamurugan--Bach
baseline step size in `namespace Papers.arxiv_2412_10249`.

## Main declarations

* `optimalStepCond`, `optimalStepEta`: threshold condition and closed-form optimal step size
  $\eta^* \in (0, c]$ minimizing $\theta_{c,\rho}(\eta)$, with uniqueness and minimality theorems
  (`existsUnique_isMinOn_convThetaCRho_Icc`, `existsUnique_isMinOn_convThetaCRho_Ioc`,
  `existsUnique_isMinOn_convThetaCRho_univ`, `one_sub_min_le_convThetaCRho_optimalStepEta`,
  `convThetaCRho_optimalStepEta_of_cond`, `convThetaCRho_optimalStepEta_of_not_cond`,
  `optimalStepEta_eq_sub_div_of_not_cond`, `exists_strict_contraction_step`).
* `balamuruganStepSize`: baseline primal-dual SAGA step size $\sigma_B = (L^2 + 3\bar{L}^2)^{-1}$.

## Source correspondence

`arXiv:2412.10249v1` (`Sec3_Convergence_Analysis.tex`, Section 3.6):

* Section 3.6, Lemma 3.11:
  `existsUnique_isMinOn_convThetaCRho_Icc`, `existsUnique_isMinOn_convThetaCRho_univ`,
  `one_sub_min_le_convThetaCRho_optimalStepEta`.
* Section 3.6, Theorem 3.12:
  `optimalStepCond`, `optimalStepEta`, `optimalStepEta_mem_Ioc`,
  `existsUnique_isMinOn_convThetaCRho_Ioc`, `convThetaCRho_optimalStepEta_of_cond`,
  `convThetaCRho_optimalStepEta_of_not_cond`, `optimalStepEta_eq_sub_div_of_not_cond`,
  `optimalStepEta_eq_half_of_not_cond`, `exists_c_optimalStepCond`,
  `exists_strict_contraction_step`.
* Section 3.6 baseline step size (`Sec3_Convergence_Analysis.tex`, line 400):
  `balamuruganStepSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10249

/-! ### Optimal step-size characterization -/

/-- Threshold condition $p_{\min} > \left(\frac{\bar{L}^2}{\rho}
\frac{1 - (1 + L^2)c}{1 - (1 + L^2 + \bar{L}_p^2)c} + 1 - \rho\right)c$ characterizing when the
optimal step size saturates at $\eta^* = c$. -/
def optimalStepCond (L LbarP Lbar pMin c ρ : ℝ) : Prop :=
  pMin >
    (Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) + 1 - ρ) * c

theorem optimalStepCond_def (L LbarP Lbar pMin c ρ : ℝ) :
    optimalStepCond L LbarP Lbar pMin c ρ ↔
      pMin >
        (Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) + 1 - ρ) *
          c := by
  rfl

/-- For $c > 0$, `optimalStepCond` is equivalent to $\psi_{c,\rho}(c) < \phi_{c,\rho}(c)$. -/
theorem optimalStepCond_iff_convPsiCRho_lt_convPhiCRho {L LbarP Lbar pMin c ρ : ℝ} (hc : 0 < c) :
    optimalStepCond L LbarP Lbar pMin c ρ ↔
      convPsiCRho L LbarP Lbar pMin c ρ c < convPhiCRho c ρ c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hmul :
      alphaInv L LbarP Lbar c ρ * c ^ 2 =
        Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) * c := by
    rw [alphaInv_def]
    calc
      Lbar ^ 2 / (ρ * c) * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) * c ^ 2 =
          (Lbar ^ 2 * ρ⁻¹ * (c⁻¹ * c)) *
            ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) * c := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) * c := by
        rw [inv_mul_cancel₀ hc_ne]
        simp only [div_eq_mul_inv]
        ring
  rw [optimalStepCond, convPsiCRho_def, convPhiCRho_self, hmul]
  constructor <;> intro h <;> linarith

/-- Closed-form optimal step size $\eta^* \in (0, c]$ minimizing $\theta_{c,\rho}(\eta)$, written
in rationalized form so that the removable singularity $\alpha^{-1} = c^{-1}$ is handled
uniformly. -/
noncomputable def optimalStepEta (L LbarP Lbar pMin c ρ : ℝ) : ℝ := by
  classical
  exact if optimalStepCond L LbarP Lbar pMin c ρ then c
    else
      (pMin + ρ * c) /
        (1 + Real.sqrt (1 + (alphaInv L LbarP Lbar c ρ - c⁻¹) * (pMin + ρ * c)))

/-- When `optimalStepCond` holds, `optimalStepEta` evaluates to $c$. -/
theorem optimalStepEta_of_cond {L LbarP Lbar pMin c ρ : ℝ}
    (h : optimalStepCond L LbarP Lbar pMin c ρ) :
    optimalStepEta L LbarP Lbar pMin c ρ = c := by
  classical
  simp [optimalStepEta, h]

/-- When `optimalStepCond` fails, `optimalStepEta` evaluates to the rationalized positive quadratic
root. -/
theorem optimalStepEta_of_not_cond {L LbarP Lbar pMin c ρ : ℝ}
    (h : ¬ optimalStepCond L LbarP Lbar pMin c ρ) :
    optimalStepEta L LbarP Lbar pMin c ρ =
      (pMin + ρ * c) /
        (1 + Real.sqrt (1 + (alphaInv L LbarP Lbar c ρ - c⁻¹) * (pMin + ρ * c))) := by
  classical
  simp [optimalStepEta, h]

private lemma convPhiCRho_expand {c : ℝ} (hc : 0 < c) (ρ η : ℝ) :
    convPhiCRho c ρ η = c⁻¹ * η ^ 2 - 2 * η + 1 + ρ * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  calc
    convPhiCRho c ρ η =
        c⁻¹ * η ^ 2 - 2 * (c⁻¹ * c) * η + (c⁻¹ * c) * c + 1 - (1 - ρ) * c := by
      rw [convPhiCRho_def]
      ring
    _ = c⁻¹ * η ^ 2 - 2 * η + 1 + ρ * c := by
      rw [inv_mul_cancel₀ hc_ne]
      ring

private lemma convPsiCRho_sub_convPhiCRho {L LbarP Lbar pMin c ρ η : ℝ} (hc : 0 < c) :
    convPsiCRho L LbarP Lbar pMin c ρ η - convPhiCRho c ρ η =
      (alphaInv L LbarP Lbar c ρ - c⁻¹) * η ^ 2 + 2 * η - (pMin + ρ * c) := by
  rw [convPsiCRho_def, convPhiCRho_expand hc]
  ring

private lemma optimalStepRoot_properties {L LbarP Lbar pMin c ρ : ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hpMin : 0 < pMin) (hnot : ¬ optimalStepCond L LbarP Lbar pMin c ρ) :
    let δ := alphaInv L LbarP Lbar c ρ - c⁻¹
    let q := pMin + ρ * c
    let r := q / (1 + Real.sqrt (1 + δ * q))
    0 < 1 + δ * q ∧
      δ * r = Real.sqrt (1 + δ * q) - 1 ∧
      0 < r ∧ r ≤ c ∧
      convPhiCRho c ρ r = convPsiCRho L LbarP Lbar pMin c ρ r := by
  intro δ q r
  have hc_pos : 0 < c := hc.1
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hαInv : 0 < alphaInv L LbarP Lbar c ρ := alphaInv_pos hc hρ hLbar
  have hq_pos : 0 < q := add_pos hpMin (mul_pos hρ.1 hc_pos)
  have hle_at_c : convPhiCRho c ρ c ≤ convPsiCRho L LbarP Lbar pMin c ρ c :=
    not_lt.mp (mt (optimalStepCond_iff_convPsiCRho_lt_convPhiCRho hc_pos).mpr hnot)
  have hq_le : q ≤ δ * c ^ 2 + 2 * c := by
    have hdiff := convPsiCRho_sub_convPhiCRho (L := L) (LbarP := LbarP) (Lbar := Lbar)
      (pMin := pMin) (ρ := ρ) (η := c) hc_pos
    linarith
  have hδc : δ * c + 1 = alphaInv L LbarP Lbar c ρ * c := by
    dsimp [δ]
    calc
      (alphaInv L LbarP Lbar c ρ - c⁻¹) * c + 1 =
          alphaInv L LbarP Lbar c ρ * c - c⁻¹ * c + 1 := by ring
      _ = alphaInv L LbarP Lbar c ρ * c := by
        rw [inv_mul_cancel₀ hc_ne]
        ring
  have hdisc_pos : 0 < 1 + δ * q := by
    rcases le_or_gt 0 δ with hδ | hδ
    · nlinarith [mul_nonneg hδ hq_pos.le]
    · have hmul : δ * (δ * c ^ 2 + 2 * c) ≤ δ * q :=
        mul_le_mul_of_nonpos_left hq_le hδ.le
      have hsq_pos : 0 < (δ * c + 1) ^ 2 := by
        rw [hδc]
        exact sq_pos_of_pos (mul_pos hαInv hc_pos)
      nlinarith
  have hden_pos : 0 < 1 + Real.sqrt (1 + δ * q) := by positivity
  have hr_pos : 0 < r := div_pos hq_pos hden_pos
  have hδr : δ * r = Real.sqrt (1 + δ * q) - 1 := by
    have hprod :
        (1 + Real.sqrt (1 + δ * q)) * (Real.sqrt (1 + δ * q) - 1) = δ * q := by
      calc
        (1 + Real.sqrt (1 + δ * q)) * (Real.sqrt (1 + δ * q) - 1) =
            Real.sqrt (1 + δ * q) ^ 2 - 1 := by ring
        _ = δ * q := by
          rw [Real.sq_sqrt hdisc_pos.le]
          ring
    dsimp [r]
    rw [mul_div_assoc', div_eq_iff (ne_of_gt hden_pos)]
    linarith
  have hquad : δ * r ^ 2 + 2 * r = q := by
    calc
      δ * r ^ 2 + 2 * r = r * (δ * r + 2) := by ring
      _ = r * (1 + Real.sqrt (1 + δ * q)) := by
        rw [hδr]
        ring
      _ = q := div_mul_cancel₀ q (ne_of_gt hden_pos)
  have heq : convPhiCRho c ρ r = convPsiCRho L LbarP Lbar pMin c ρ r := by
    have hdiff := convPsiCRho_sub_convPhiCRho (L := L) (LbarP := LbarP) (Lbar := Lbar)
      (pMin := pMin) (ρ := ρ) (η := r) hc_pos
    linarith
  have hr_le : r ≤ c := by
    have hfactor :
        (c - r) * (alphaInv L LbarP Lbar c ρ * c + Real.sqrt (1 + δ * q)) =
          (δ * c ^ 2 + 2 * c) - (δ * r ^ 2 + 2 * r) := by
      have hsum :
          alphaInv L LbarP Lbar c ρ * c + Real.sqrt (1 + δ * q) = δ * (c + r) + 2 := by
        linarith [hδc, hδr]
      rw [hsum]
      ring
    have hpos_fac : 0 < alphaInv L LbarP Lbar c ρ * c + Real.sqrt (1 + δ * q) :=
      add_pos (mul_pos hαInv hc_pos) (Real.sqrt_pos.mpr hdisc_pos)
    have hnonneg_prod :
        0 ≤ (c - r) * (alphaInv L LbarP Lbar c ρ * c + Real.sqrt (1 + δ * q)) := by
      rw [hfactor, hquad]
      linarith
    have hsub_nonneg : 0 ≤ c - r := nonneg_of_mul_nonneg_left hnonneg_prod hpos_fac
    linarith
  exact ⟨hdisc_pos, hδr, hr_pos, hr_le, heq⟩

/-- For $c \in (0, \bar{c})$, $\rho \in (0, 1)$, $\bar{L} > 0$, and positive probabilities
$p_i > 0$, the optimal step size $\eta^*$ lies in $(0, c]$. -/
theorem optimalStepEta_mem_Ioc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ} {p : Fin n → ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hp : ∀ i, 0 < p i) :
    optimalStepEta L LbarP Lbar (minProb p) c ρ ∈ Set.Ioc 0 c := by
  classical
  by_cases hcond : optimalStepCond L LbarP Lbar (minProb p) c ρ
  · rw [optimalStepEta_of_cond hcond]
    exact ⟨hc.1, le_rfl⟩
  · obtain ⟨_, _, hr_pos, hr_le, _⟩ :=
      optimalStepRoot_properties hc hρ hLbar (minProb_pos hp) hcond
    rw [optimalStepEta_of_not_cond hcond]
    exact ⟨hr_pos, hr_le⟩

/-- For $c \in (0, \bar{c})$, $\rho \in (0, 1)$, $\bar{L} > 0$, and positive probabilities
$p_i > 0$, the optimal step size $\eta^*$ lies in $[0, c]$. -/
theorem optimalStepEta_mem_Icc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ} {p : Fin n → ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hp : ∀ i, 0 < p i) :
    optimalStepEta L LbarP Lbar (minProb p) c ρ ∈ Set.Icc 0 c :=
  Set.Ioc_subset_Icc_self (optimalStepEta_mem_Ioc hc hρ hLbar hp)

/-- Strict global optimality: for every $\eta \neq \eta^*$,
$\theta_{c,\rho}(\eta^*) < \theta_{c,\rho}(\eta)$. -/
theorem convThetaCRho_optimalStepEta_lt {n : ℕ} [NeZero n] {L LbarP Lbar c ρ η : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i)
    (hη : η ≠ optimalStepEta L LbarP Lbar (minProb p) c ρ) :
    convThetaCRho L LbarP Lbar (minProb p) c ρ (optimalStepEta L LbarP Lbar (minProb p) c ρ) <
      convThetaCRho L LbarP Lbar (minProb p) c ρ η := by
  classical
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc.1
  have hα_inv : 0 < alphaInv L LbarP Lbar c ρ := alphaInv_pos hc hρ hLbar
  by_cases hcond : optimalStepCond L LbarP Lbar (minProb p) c ρ
  · rw [optimalStepEta_of_cond hcond] at hη ⊢
    have hpsi_lt_phi : convPsiCRho L LbarP Lbar (minProb p) c ρ c < convPhiCRho c ρ c :=
      (optimalStepCond_iff_convPsiCRho_lt_convPhiCRho hc.1).mp hcond
    have htheta_c :
        convThetaCRho L LbarP Lbar (minProb p) c ρ c = convPhiCRho c ρ c := by
      rw [convThetaCRho_def, max_eq_left hpsi_lt_phi.le]
    have hphi_lt : convPhiCRho c ρ c < convPhiCRho c ρ η := by
      have hsq : 0 < c⁻¹ * (η - c) ^ 2 := mul_pos hc_inv (sq_pos_of_ne_zero (sub_ne_zero.mpr hη))
      rw [convPhiCRho_self, convPhiCRho_def]
      linarith
    rw [htheta_c, convThetaCRho_def]
    exact lt_of_lt_of_le hphi_lt (le_max_left _ _)
  · obtain ⟨_, _, hr_pos, hr_le, heq⟩ :=
      optimalStepRoot_properties hc hρ hLbar (minProb_pos hp) hcond
    set ηStar := optimalStepEta L LbarP Lbar (minProb p) c ρ
    have hηStar_eq :
        ηStar =
          (minProb p + ρ * c) /
            (1 + Real.sqrt (1 + (alphaInv L LbarP Lbar c ρ - c⁻¹) * (minProb p + ρ * c))) :=
      optimalStepEta_of_not_cond hcond
    rw [← hηStar_eq] at hr_pos hr_le heq
    have htheta_star :
        convThetaCRho L LbarP Lbar (minProb p) c ρ ηStar = convPhiCRho c ρ ηStar := by
      rw [convThetaCRho_def, ← heq, max_self]
    rcases lt_or_gt_of_ne hη with hlt | hgt
    · have hsq : (ηStar - c) ^ 2 < (η - c) ^ 2 := by
        nlinarith
      have hphi_lt : convPhiCRho c ρ ηStar < convPhiCRho c ρ η := by
        have hmul := mul_lt_mul_of_pos_left hsq hc_inv
        rw [convPhiCRho_def, convPhiCRho_def]
        linarith
      rw [htheta_star, convThetaCRho_def]
      exact lt_of_lt_of_le hphi_lt (le_max_left _ _)
    · have hsq : ηStar ^ 2 < η ^ 2 := by
        nlinarith
      have hpsi_lt :
          convPsiCRho L LbarP Lbar (minProb p) c ρ ηStar <
            convPsiCRho L LbarP Lbar (minProb p) c ρ η := by
        have hmul := mul_lt_mul_of_pos_left hsq hα_inv
        rw [convPsiCRho_def, convPsiCRho_def]
        linarith
      rw [htheta_star, heq, convThetaCRho_def]
      exact lt_of_lt_of_le hpsi_lt (le_max_right _ _)

private lemma existsUnique_isMinOn_of_mem {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} {s : Set ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i)
    (hmem : optimalStepEta L LbarP Lbar (minProb p) c ρ ∈ s) :
    IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) s
        (optimalStepEta L LbarP Lbar (minProb p) c ρ) ∧
      ∀ η ∈ s, IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) s η →
        η = optimalStepEta L LbarP Lbar (minProb p) c ρ := by
  refine ⟨fun η _ ↦ ?_, fun η _ hmin ↦ ?_⟩
  · by_cases hne : η = optimalStepEta L LbarP Lbar (minProb p) c ρ
    · rw [hne]
      exact le_rfl
    · exact (convThetaCRho_optimalStepEta_lt hc hρ hLbar hp hne).le
  · by_contra hne
    have hlt := convThetaCRho_optimalStepEta_lt hc hρ hLbar hp hne
    have hle : convThetaCRho L LbarP Lbar (minProb p) c ρ η ≤
        convThetaCRho L LbarP Lbar (minProb p) c ρ
          (optimalStepEta L LbarP Lbar (minProb p) c ρ) := hmin hmem
    linarith

/-- `optimalStepEta` minimizes $\theta_{c,\rho}$ globally on $\mathbb{R}$. -/
theorem isMinOn_convThetaCRho_univ {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ} {p : Fin n → ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hp : ∀ i, 0 < p i) :
    IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) Set.univ
      (optimalStepEta L LbarP Lbar (minProb p) c ρ) :=
  (existsUnique_isMinOn_of_mem hc hρ hLbar hp (Set.mem_univ _)).1

/-- `optimalStepEta` minimizes $\theta_{c,\rho}$ on $[0, c]$. -/
theorem isMinOn_convThetaCRho_Icc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ} {p : Fin n → ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hp : ∀ i, 0 < p i) :
    IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) (Set.Icc 0 c)
      (optimalStepEta L LbarP Lbar (minProb p) c ρ) :=
  (existsUnique_isMinOn_of_mem hc hρ hLbar hp (optimalStepEta_mem_Icc hc hρ hLbar hp)).1

/-- `optimalStepEta` minimizes $\theta_{c,\rho}$ on $(0, c]$. -/
theorem isMinOn_convThetaCRho_Ioc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ} {p : Fin n → ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hp : ∀ i, 0 < p i) :
    IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) (Set.Ioc 0 c)
      (optimalStepEta L LbarP Lbar (minProb p) c ρ) :=
  (existsUnique_isMinOn_of_mem hc hρ hLbar hp (optimalStepEta_mem_Ioc hc hρ hLbar hp)).1

/-- There is a unique $\eta^* \in [0, c]$ minimizing $\theta_{c,\rho}$ on $[0, c]$. -/
theorem existsUnique_isMinOn_convThetaCRho_Icc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i) :
    ∃! ηStar, ηStar ∈ Set.Icc 0 c ∧
      IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) (Set.Icc 0 c) ηStar := by
  have hmem := optimalStepEta_mem_Icc hc hρ hLbar hp
  obtain ⟨hmin, huniq⟩ := existsUnique_isMinOn_of_mem hc hρ hLbar hp hmem
  exact ⟨optimalStepEta L LbarP Lbar (minProb p) c ρ, ⟨hmem, hmin⟩,
    fun η ⟨hη_mem, hη_min⟩ ↦ huniq η hη_mem hη_min⟩

/-- There is a unique global minimizer $\eta^* \in \mathbb{R}$ of $\theta_{c,\rho}$ on
$\mathbb{R}$. -/
theorem existsUnique_isMinOn_convThetaCRho_univ {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i) :
    ∃! ηStar, IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) Set.univ ηStar := by
  obtain ⟨hmin, huniq⟩ := existsUnique_isMinOn_of_mem hc hρ hLbar hp (Set.mem_univ _)
  exact ⟨optimalStepEta L LbarP Lbar (minProb p) c ρ, hmin,
    fun η hη_min ↦ huniq η (Set.mem_univ η) hη_min⟩

/-- There is a unique $\eta^* \in (0, c]$ minimizing $\theta_{c,\rho}$ on $(0, c]$. -/
theorem existsUnique_isMinOn_convThetaCRho_Ioc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i) :
    ∃! ηStar, ηStar ∈ Set.Ioc 0 c ∧
      IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) (Set.Ioc 0 c) ηStar := by
  have hmem := optimalStepEta_mem_Ioc hc hρ hLbar hp
  obtain ⟨hmin, huniq⟩ := existsUnique_isMinOn_of_mem hc hρ hLbar hp hmem
  exact ⟨optimalStepEta L LbarP Lbar (minProb p) c ρ, ⟨hmem, hmin⟩,
    fun η ⟨hη_mem, hη_min⟩ ↦ huniq η hη_mem hη_min⟩

/-- Any global minimizer of $\theta_{c,\rho}$ on $\mathbb{R}$ equals `optimalStepEta`. -/
theorem eq_optimalStepEta_of_isMinOn_univ {n : ℕ} [NeZero n] {L LbarP Lbar c ρ η : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i)
    (hmin : IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) Set.univ η) :
    η = optimalStepEta L LbarP Lbar (minProb p) c ρ :=
  (existsUnique_isMinOn_of_mem hc hρ hLbar hp (Set.mem_univ _)).2 η (Set.mem_univ η) hmin

/-- Any minimizer of $\theta_{c,\rho}$ on $[0, c]$ equals `optimalStepEta`. -/
theorem eq_optimalStepEta_of_isMinOn_Icc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ η : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i) (hη : η ∈ Set.Icc 0 c)
    (hmin : IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) (Set.Icc 0 c) η) :
    η = optimalStepEta L LbarP Lbar (minProb p) c ρ :=
  (existsUnique_isMinOn_of_mem hc hρ hLbar hp (optimalStepEta_mem_Icc hc hρ hLbar hp)).2 η hη
    hmin

/-- Any minimizer of $\theta_{c,\rho}$ on $(0, c]$ equals `optimalStepEta`. -/
theorem eq_optimalStepEta_of_isMinOn_Ioc {n : ℕ} [NeZero n] {L LbarP Lbar c ρ η : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i) (hη : η ∈ Set.Ioc 0 c)
    (hmin : IsMinOn (convThetaCRho L LbarP Lbar (minProb p) c ρ) (Set.Ioc 0 c) η) :
    η = optimalStepEta L LbarP Lbar (minProb p) c ρ :=
  (existsUnique_isMinOn_of_mem hc hρ hLbar hp (optimalStepEta_mem_Ioc hc hρ hLbar hp)).2 η hη
    hmin

/-- Universal lower bound $\theta_{c,\rho}(\eta) \ge 1 - \min((1 - \rho)c, \min_i p_i)$ valid for
all $\eta \in \mathbb{R}$. -/
theorem one_sub_min_le_convThetaCRho {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (η : ℝ) :
    1 - min ((1 - ρ) * c) (minProb p) ≤ convThetaCRho L LbarP Lbar (minProb p) c ρ η := by
  have hphi : 1 - (1 - ρ) * c ≤ convPhiCRho c ρ η := by
    have hsq : 0 ≤ c⁻¹ * (η - c) ^ 2 := mul_nonneg (inv_pos.mpr hc.1).le (sq_nonneg _)
    rw [convPhiCRho_def]
    linarith
  have hpsi : 1 - minProb p ≤ convPsiCRho L LbarP Lbar (minProb p) c ρ η := by
    have hsq : 0 ≤ alphaInv L LbarP Lbar c ρ * η ^ 2 :=
      mul_nonneg (alphaInv_pos hc hρ hLbar).le (sq_nonneg _)
    rw [convPsiCRho_def]
    linarith
  rw [convThetaCRho_def]
  rcases le_total ((1 - ρ) * c) (minProb p) with hmin | hmin
  · rw [min_eq_left hmin]
    exact le_trans hphi (le_max_left _ _)
  · rw [min_eq_right hmin]
    exact le_trans hpsi (le_max_right _ _)

/-- Lower bound $\theta_{c,\rho}(\eta^*) \ge 1 - \min((1 - \rho)c, \min_i p_i)$ at the optimal
step size $\eta^*$. -/
theorem one_sub_min_le_convThetaCRho_optimalStepEta {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) :
    1 - min ((1 - ρ) * c) (minProb p) ≤
      convThetaCRho L LbarP Lbar (minProb p) c ρ
        (optimalStepEta L LbarP Lbar (minProb p) c ρ) :=
  one_sub_min_le_convThetaCRho hc hρ hLbar _

/-- When `optimalStepCond` holds, $\eta^* = c$ and the optimal convergence factor equals
$1 - (1 - \rho)c$. -/
theorem convThetaCRho_optimalStepEta_of_cond {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP))
    (hcond : optimalStepCond L LbarP Lbar (minProb p) c ρ) :
    convThetaCRho L LbarP Lbar (minProb p) c ρ
        (optimalStepEta L LbarP Lbar (minProb p) c ρ) =
      1 - (1 - ρ) * c := by
  rw [optimalStepEta_of_cond hcond]
  have hlt := (optimalStepCond_iff_convPsiCRho_lt_convPhiCRho hc.1).mp hcond
  rw [convThetaCRho_def, max_eq_left hlt.le, convPhiCRho_self]

/-- When `optimalStepCond` holds for $c \in (0, \bar{c})$ and $\rho \in (0, 1)$, the optimal
convergence factor satisfies $\theta_{c,\rho}(\eta^*) \in (0, 1)$. -/
theorem convThetaCRho_optimalStepEta_mem_Ioo_of_cond {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hcond : optimalStepCond L LbarP Lbar (minProb p) c ρ) :
    convThetaCRho L LbarP Lbar (minProb p) c ρ
        (optimalStepEta L LbarP Lbar (minProb p) c ρ) ∈ Set.Ioo 0 1 := by
  rw [convThetaCRho_optimalStepEta_of_cond hc hcond]
  have hc_le_one : c < 1 := lt_of_lt_of_le hc.2 (cBar_le_one L LbarP)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have h1ρ_lt_one : 1 - ρ < 1 := by linarith [hρ.1]
  refine ⟨?_, ?_⟩
  · nlinarith [hc.1]
  · nlinarith [mul_pos h1ρ_pos hc.1]

/-- When `optimalStepCond` holds for $c \in (0, \bar{c})$ and $\rho \in (0, 1)$, the optimal
convergence factor is strictly less than $1$. -/
theorem convThetaCRho_optimalStepEta_lt_one_of_cond {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hcond : optimalStepCond L LbarP Lbar (minProb p) c ρ) :
    convThetaCRho L LbarP Lbar (minProb p) c ρ
      (optimalStepEta L LbarP Lbar (minProb p) c ρ) < 1 :=
  (convThetaCRho_optimalStepEta_mem_Ioo_of_cond hc hρ hcond).2

/-- When `optimalStepCond` fails, the two branches balance at $\eta^*$:
$\theta_{c,\rho}(\eta^*) = \phi_{c,\rho}(\eta^*) = \psi_{c,\rho}(\eta^*)$. -/
theorem convThetaCRho_optimalStepEta_of_not_cond {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i)
    (hnot : ¬ optimalStepCond L LbarP Lbar (minProb p) c ρ) :
    convThetaCRho L LbarP Lbar (minProb p) c ρ
        (optimalStepEta L LbarP Lbar (minProb p) c ρ) =
      convPhiCRho c ρ (optimalStepEta L LbarP Lbar (minProb p) c ρ) ∧
    convPhiCRho c ρ (optimalStepEta L LbarP Lbar (minProb p) c ρ) =
      convPsiCRho L LbarP Lbar (minProb p) c ρ
        (optimalStepEta L LbarP Lbar (minProb p) c ρ) := by
  obtain ⟨_, _, _, _, heq⟩ :=
    optimalStepRoot_properties hc hρ hLbar (minProb_pos hp) hnot
  rw [← optimalStepEta_of_not_cond hnot] at heq
  exact ⟨by rw [convThetaCRho_def, ← heq, max_self], heq⟩

/-- When `optimalStepCond` fails and $\alpha^{-1} \neq c^{-1}$, the optimal step size satisfies
$\eta^* = \frac{\sqrt{1 + (\alpha^{-1} - c^{-1})(\min_i p_i + \rho c)} - 1}{\alpha^{-1} - c^{-1}}$.
-/
theorem optimalStepEta_eq_sub_div_of_not_cond {n : ℕ} [NeZero n] {L LbarP Lbar c ρ : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 < p i)
    (hnot : ¬ optimalStepCond L LbarP Lbar (minProb p) c ρ)
    (hne : alphaInv L LbarP Lbar c ρ ≠ c⁻¹) :
    optimalStepEta L LbarP Lbar (minProb p) c ρ =
      (Real.sqrt (1 + (alphaInv L LbarP Lbar c ρ - c⁻¹) * (minProb p + ρ * c)) - 1) /
        (alphaInv L LbarP Lbar c ρ - c⁻¹) := by
  obtain ⟨_, hδr, _, _, _⟩ :=
    optimalStepRoot_properties hc hρ hLbar (minProb_pos hp) hnot
  rw [← optimalStepEta_of_not_cond hnot] at hδr
  have hsub_ne : alphaInv L LbarP Lbar c ρ - c⁻¹ ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hsub_ne, mul_comm]
  exact hδr

/-- At the removable limit $\alpha^{-1} = c^{-1}$ when `optimalStepCond` fails, the optimal step
size simplifies to $\eta^* = (\min_i p_i + \rho c) / 2$. -/
theorem optimalStepEta_eq_half_of_not_cond {L LbarP Lbar pMin c ρ : ℝ}
    (hnot : ¬ optimalStepCond L LbarP Lbar pMin c ρ)
    (heq : alphaInv L LbarP Lbar c ρ = c⁻¹) :
    optimalStepEta L LbarP Lbar pMin c ρ = (pMin + ρ * c) / 2 := by
  rw [optimalStepEta_of_not_cond hnot, heq, sub_self, zero_mul, add_zero, Real.sqrt_one]
  ring

/-- For any $L, \bar{L}_p, \bar{L} \in \mathbb{R}$, $\rho \in (0, 1)$, and positive probabilities
$p_i > 0$, `optimalStepCond` holds for all sufficiently small $c \in (0, \bar{c})$. -/
theorem exists_c_optimalStepCond {n : ℕ} [NeZero n] (L LbarP Lbar : ℝ) {ρ : ℝ}
    {p : Fin n → ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (hp : ∀ i, 0 < p i) :
    ∃ c₀ ∈ Set.Ioo 0 (cBar L LbarP),
      ∀ c ∈ Set.Ioc 0 c₀, optimalStepCond L LbarP Lbar (minProb p) c ρ := by
  have hpMin : 0 < minProb p := minProb_pos hp
  have hcBar_pos : 0 < cBar L LbarP := cBar_pos L LbarP
  let M : ℝ := 2 * (Lbar ^ 2 / ρ) + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    have hdiv_nonneg : 0 ≤ Lbar ^ 2 / ρ := div_nonneg (sq_nonneg Lbar) hρ.1.le
    linarith
  let c₀ : ℝ := min (cBar L LbarP / 2) (minProb p / (2 * M))
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hcBar_pos) (div_pos hpMin (by positivity))
  have hc₀_lt : c₀ < cBar L LbarP :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hcBar_pos)
  refine ⟨c₀, ⟨hc₀_pos, hc₀_lt⟩, fun c hc ↦ ?_⟩
  have hc_pos : 0 < c := hc.1
  have hc_le_half : c ≤ cBar L LbarP / 2 := le_trans hc.2 (min_le_left _ _)
  have hc_le_prob : c ≤ minProb p / (2 * M) := le_trans hc.2 (min_le_right _ _)
  have hmul_half : (1 + L ^ 2 + LbarP ^ 2) * c ≤ 1 / 2 := by
    have hpos : 0 < 1 + L ^ 2 + LbarP ^ 2 := by positivity
    calc
      (1 + L ^ 2 + LbarP ^ 2) * c ≤ (1 + L ^ 2 + LbarP ^ 2) * (cBar L LbarP / 2) :=
        mul_le_mul_of_nonneg_left hc_le_half hpos.le
      _ = 1 / 2 := by
        rw [cBar_def]
        field_simp [ne_of_gt hpos]
  have hden_ge : 1 / 2 ≤ 1 - (1 + L ^ 2 + LbarP ^ 2) * c := by linarith
  have hnum_le : 1 - (1 + L ^ 2) * c ≤ 1 := by
    nlinarith [sq_nonneg L]
  have hfrac_le : (1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcoeff_le :
      Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) + 1 - ρ ≤ M := by
    have hdiv_nonneg : 0 ≤ Lbar ^ 2 / ρ := div_nonneg (sq_nonneg Lbar) hρ.1.le
    have hmul := mul_le_mul_of_nonneg_left hfrac_le hdiv_nonneg
    dsimp [M]
    linarith [hρ.1]
  have hrhs_le :
      (Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) + 1 - ρ) * c ≤
        minProb p / 2 := by
    calc
      (Lbar ^ 2 / ρ * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) + 1 - ρ) * c ≤
          M * c := mul_le_mul_of_nonneg_right hcoeff_le hc_pos.le
      _ ≤ M * (minProb p / (2 * M)) := mul_le_mul_of_nonneg_left hc_le_prob hM_pos.le
      _ = minProb p / 2 := by
        field_simp [ne_of_gt hM_pos]
  rw [optimalStepCond]
  linarith

/-- For any operator constants $L, \bar{L}_p, \bar{L} \in \mathbb{R}$ and positive sampling
probabilities $p_i > 0$, there exist a step size $\sigma > 0$ and Lyapunov parameters $a, b > 0$
yielding a strictly contractive convergence factor $\theta_{a,b}(\eta) < 1$ with
$\eta = \sigma / (1 + \sigma)$. -/
theorem exists_strict_contraction_step {n : ℕ} [NeZero n] (L LbarP Lbar : ℝ)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ σ > 0, ∃ a > 0, ∃ b > 0,
      convThetaAB L LbarP Lbar (minProb p) a b (stepEta σ) < 1 := by
  have hpMin : 0 < minProb p := minProb_pos hp
  let K : ℝ := 1 + L ^ 2 + 2 * LbarP ^ 2 + 4 * Lbar ^ 2 / minProb p
  have hK_ge_one : 1 ≤ K := by
    dsimp [K]
    have hdiv : 0 ≤ 4 * Lbar ^ 2 / minProb p := by positivity
    nlinarith [sq_nonneg L, sq_nonneg LbarP]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  let η : ℝ := (2 * K)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (by positivity)
  have hη_lt_one : η < 1 := by
    dsimp [η]
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hη_mem : η ∈ Set.Ioo 0 1 := ⟨hη_pos, hη_lt_one⟩
  let σ : ℝ := stepSigma η
  let b : ℝ := 4 / minProb p * η ^ 2
  have hb_pos : 0 < b := by
    dsimp [b]
    positivity
  refine ⟨σ, stepSigma_pos hη_mem, 1, zero_lt_one, b, hb_pos, ?_⟩
  rw [stepEta_stepSigma hη_mem, convThetaAB_def, max_lt_iff]
  refine ⟨?_, ?_⟩
  · have hc_ne : cParam L LbarP 1 ≠ 0 := ne_of_gt (cParam_pos zero_lt_one)
    have hphi_eq : convPhiAB L LbarP Lbar 1 b η = 1 - 2 * η + K * η ^ 2 := by
      calc
        convPhiAB L LbarP Lbar 1 b η =
            (cParam L LbarP 1)⁻¹ * η ^ 2 -
              2 * ((cParam L LbarP 1)⁻¹ * cParam L LbarP 1) * η +
              ((cParam L LbarP 1)⁻¹ * cParam L LbarP 1) * cParam L LbarP 1 +
              1 + b * Lbar ^ 2 - cParam L LbarP 1 := by
          rw [convPhiAB_def]
          ring
        _ = (1 + L ^ 2 + (1 + 1) * LbarP ^ 2) * η ^ 2 - 2 * η + 1 +
              (4 / minProb p * η ^ 2) * Lbar ^ 2 := by
          rw [inv_mul_cancel₀ hc_ne, cParam_def, inv_inv]
          dsimp [b]
          ring
        _ = 1 - 2 * η + K * η ^ 2 := by
          dsimp [K]
          ring
    have hKη : K * η = 1 / 2 := by
      dsimp [η]
      field_simp [ne_of_gt hK_pos]
    have hphi_val : 1 - 2 * η + K * η ^ 2 = 1 - 3 / 2 * η := by
      calc
        1 - 2 * η + K * η ^ 2 = 1 - 2 * η + (K * η) * η := by ring
        _ = 1 - 3 / 2 * η := by
          rw [hKη]
          ring
    rw [hphi_eq, hphi_val]
    linarith
  · have hpsi_eq : convPsiAB (minProb p) 1 b η = 1 - minProb p / 2 := by
      rw [convPsiAB_def]
      dsimp [b]
      have hp_ne : minProb p ≠ 0 := ne_of_gt hpMin
      have hη_ne : η ≠ 0 := ne_of_gt hη_pos
      field_simp [hp_ne, hη_ne]
      ring
    rw [hpsi_eq]
    linarith

/-- Baseline primal-dual SAGA step size $\sigma_B = (L^2 + 3\bar{L}^2)^{-1}$ of Balamurugan and
Bach. -/
noncomputable def balamuruganStepSize (L Lbar : ℝ) : ℝ :=
  (L ^ 2 + 3 * Lbar ^ 2)⁻¹

theorem balamuruganStepSize_def (L Lbar : ℝ) :
    balamuruganStepSize L Lbar = (L ^ 2 + 3 * Lbar ^ 2)⁻¹ := by
  rfl

/-- The baseline step size $\sigma_B = (L^2 + 3\bar{L}^2)^{-1}$ is nonnegative. -/
theorem balamuruganStepSize_nonneg (L Lbar : ℝ) : 0 ≤ balamuruganStepSize L Lbar := by
  rw [balamuruganStepSize]
  positivity

/-- Whenever $L \neq 0$ or $\bar{L} \neq 0$, the baseline step size
$\sigma_B = (L^2 + 3\bar{L}^2)^{-1}$ is strictly positive. -/
theorem balamuruganStepSize_pos {L Lbar : ℝ} (h : L ≠ 0 ∨ Lbar ≠ 0) :
    0 < balamuruganStepSize L Lbar := by
  rw [balamuruganStepSize, inv_pos]
  rcases h with hL | hLbar
  · have hpos : 0 < L ^ 2 := sq_pos_of_ne_zero hL
    nlinarith [sq_nonneg Lbar]
  · have hpos : 0 < Lbar ^ 2 := sq_pos_of_ne_zero hLbar
    nlinarith [sq_nonneg L]

end Papers.arxiv_2412_10249

end
