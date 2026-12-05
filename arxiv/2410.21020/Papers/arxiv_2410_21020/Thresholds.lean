module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21020.ChannelModel

/-!
# Instantaneous SINRs, Auxiliary Thresholds, and Event Equivalences

Formalizes the SINR definitions (`γ_{2,1}`, `γ_{2,2}`, `γ_{1,1}`, `γ_{1,2}`, `γ_1`), auxiliary
thresholds (`φ₁`, `φ₂`, `τ₁`, `τ₂`, `β₂`, `β₃`, `θ₁`, `τ₁*`, `τ₂*`, `τ₃*`, `β₁*`, `β₂*`, `β₃*`),
monotonicity of `γ_{2,1}` (giving null equality boundaries), and exact equivalences between SINR
threshold events and channel-gain intervals from Sections II-III of Demirkol and Kucur
(`arXiv:2410.21020v1`).

## Main declarations

* `sinr21`, `sinr22`, `sinr11`, `sinr12`, `sinr1`
* `phi1`, `phi2`, `tau1`, `tau2`, `beta2`, `beta3`, `theta1`,
  `tau1Star`, `tau2Star`, `tau3Star`, `beta1Star`, `beta2Star`, `beta3Star`
* `sinr21_gt_iff_of_le_beta1`, `sinr21_lt_iff_of_le_beta1`, `sinr22_gt_iff_of_le_beta1`,
  `not_sinr22_gt_of_le_beta1`, `sinr21_gt_iff_of_gt_beta1`, `sinr21_lt_iff_of_gt_beta1`,
  `sinr22_gt_iff_of_gt_beta1`, `beta1_lt_beta2_iff_beta1_lt_tau1`,
  `beta2_lt_beta1_iff_tau1_lt_beta1`
* `strictMonoOn_sinr21`, `measureReal_sinr21_eq_zero`, `sinr11_lt_iff`,
  `sinr12_lt_iff_of_pos_le_beta1`, `sinr12_lt_iff_of_gt_beta1`,
  `sinr1_lt_iff_of_pos_le_beta1`, `sinr1_lt_iff_of_gt_beta1`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section II
  (lines 118-130) and Section III (lines 138-203).

## Formalization Notes

* Line 138 omits the feasibility requirement `a₂ > 2 * φ₁ * γ_{th_2}` needed for `τ₂ > 0` and
  for `γ_{2,2} > γ_{th_2}` to hold inside `P_in ≤ P_th`.
* Line 166 leaves `β₃*` undefined (`max β₁ β₂`), and line 194 compares `β₁` with `β₂*` instead
  of `τ₁` for the linear-EH decoding region `P_in ≤ P_th`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_21020

/-! ### Instantaneous SINRs -/

/-- SINR `γ_{2,1}` at `U₂` when decoding `U₁`'s symbol via SIC. -/
def sinr21 (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 : ℝ) : ℝ :=
  a1 * (P_S / 2) * (1 - ρ) * x2 /
    (a2 * (P_S / 2) * (1 - ρ) * x2 +
      ϖ * (1 - ρ) * σSI2 * harvestedPower η ρ ϖ σSI2 P_S P_th x2 + σ2)

/-- SINR `γ_{2,2}` at `U₂` when decoding its own symbol after SIC. -/
def sinr22 (a2 ρ η ϖ σSI2 σ2 P_S P_th x2 : ℝ) : ℝ :=
  a2 * (P_S / 2) * (1 - ρ) * x2 /
    (ϖ * (1 - ρ) * σSI2 * harvestedPower η ρ ϖ σSI2 P_S P_th x2 + σ2)

/-- Direct-link SINR `γ_{1,1}` at `U₁` from the BS. -/
def sinr11 (a1 a2 σ2 P_S x1 : ℝ) : ℝ :=
  a1 * (P_S / 2) * x1 / (a2 * (P_S / 2) * x1 + σ2)

/-- Relay-link SNR `γ_{1,2}` at `U₁` from `U₂`. -/
def sinr12 (η ρ ϖ σSI2 σ2 P_S P_th x2 x0 : ℝ) : ℝ :=
  harvestedPower η ρ ϖ σSI2 P_S P_th x2 * x0 / σ2

/-- Combined MRC SINR `γ₁ = γ_{1,1} + γ_{1,2}` at `U₁` with direct link. -/
def sinr1 (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 x1 x0 : ℝ) : ℝ :=
  sinr11 a1 a2 σ2 P_S x1 + sinr12 η ρ ϖ σSI2 σ2 P_S P_th x2 x0

theorem sinr21_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 : ℝ) :
    sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 =
      a1 * (P_S / 2) * (1 - ρ) * x2 /
        (a2 * (P_S / 2) * (1 - ρ) * x2 +
          ϖ * (1 - ρ) * σSI2 * harvestedPower η ρ ϖ σSI2 P_S P_th x2 + σ2) := by rfl

theorem sinr22_def (a2 ρ η ϖ σSI2 σ2 P_S P_th x2 : ℝ) :
    sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 =
      a2 * (P_S / 2) * (1 - ρ) * x2 /
        (ϖ * (1 - ρ) * σSI2 * harvestedPower η ρ ϖ σSI2 P_S P_th x2 + σ2) := by rfl

theorem sinr11_def (a1 a2 σ2 P_S x1 : ℝ) :
    sinr11 a1 a2 σ2 P_S x1 = a1 * (P_S / 2) * x1 / (a2 * (P_S / 2) * x1 + σ2) := by rfl

theorem sinr12_def (η ρ ϖ σSI2 σ2 P_S P_th x2 x0 : ℝ) :
    sinr12 η ρ ϖ σSI2 σ2 P_S P_th x2 x0 =
      harvestedPower η ρ ϖ σSI2 P_S P_th x2 * x0 / σ2 := by rfl

theorem sinr1_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 x1 x0 : ℝ) :
    sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 x1 x0 =
      sinr11 a1 a2 σ2 P_S x1 + sinr12 η ρ ϖ σSI2 σ2 P_S P_th x2 x0 := by rfl

@[fun_prop]
theorem measurable_sinr21 (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th : ℝ) :
    Measurable (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th) := by
  unfold sinr21
  fun_prop

@[fun_prop]
theorem measurable_sinr22 (a2 ρ η ϖ σSI2 σ2 P_S P_th : ℝ) :
    Measurable (sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th) := by
  unfold sinr22
  fun_prop

@[fun_prop]
theorem measurable_sinr11 (a1 a2 σ2 P_S : ℝ) :
    Measurable (sinr11 a1 a2 σ2 P_S) := by
  unfold sinr11
  fun_prop

@[fun_prop]
theorem measurable_sinr12 (η ρ ϖ σSI2 σ2 P_S P_th : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ sinr12 η ρ ϖ σSI2 σ2 P_S P_th p.1 p.2) := by
  unfold sinr12
  fun_prop

@[fun_prop]
theorem measurable_sinr1 (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th p.1.1 p.1.2 p.2) := by
  unfold sinr1
  fun_prop

/-! ### Auxiliary thresholds -/

/-- Dimensionless self-interference coupling `φ₁ = η ρ ϖ σ_SI² / (1 - η ρ ϖ σ_SI²)`. -/
def phi1 (η ρ ϖ σSI2 : ℝ) : ℝ :=
  η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2)

/-- Effective harvested-power coefficient `φ₂ = η ρ / (σ² (1 - η ρ ϖ σ_SI²))`. -/
def phi2 (η ρ ϖ σSI2 σ2 : ℝ) : ℝ :=
  η * ρ / (σ2 * (1 - η * ρ * ϖ * σSI2))

/-- Linear-EH threshold `τ₁` for `γ_{2,1} > γ_{th_1}`. -/
def tau1 (a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 : ℝ) : ℝ :=
  2 * γth1 / ((P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))

/-- Linear-EH threshold `τ₂` for `γ_{2,2} > γ_{th_2}`. -/
def tau2 (a2 ρ η ϖ σSI2 σ2 P_S γth2 : ℝ) : ℝ :=
  2 * γth2 / ((P_S / σ2) * (1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2))

/-- Saturated-EH threshold `β₂` for `γ_{2,1} > γ_{th_1}`. -/
def beta2 (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
    (P_S * (1 - ρ) * (a1 - a2 * γth1))

/-- Saturated-EH threshold `β₃` for `γ_{2,2} > γ_{th_2}`. -/
def beta3 (a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 : ℝ) : ℝ :=
  2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
    (a2 * P_S * (1 - ρ))

/-- Direct-link threshold `θ₁` for `γ_{1,1} < γ_{th_1}`. -/
def theta1 (a1 a2 σ2 P_S γth1 : ℝ) : ℝ :=
  2 * γth1 / ((P_S / σ2) * (a1 - a2 * γth1))

/-- Composite threshold `τ₁* = max 0 (max τ₁ τ₂)`. -/
def tau1Star (a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 : ℝ) : ℝ :=
  max 0 (max (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) (tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2))

/-- Composite threshold `τ₂* = min τ₁ β₁`. -/
def tau2Star (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  min (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) (beta1 η ρ ϖ σSI2 P_S P_th)

/-- Composite threshold `τ₃* = max 0 τ₁`. -/
def tau3Star (a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 : ℝ) : ℝ :=
  max 0 (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1)

/-- Composite threshold `β₁* = max β₁ (max β₂ β₃)`. -/
def beta1Star (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ) : ℝ :=
  max (beta1 η ρ ϖ σSI2 P_S P_th)
    (max (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) (beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2))

/-- Composite threshold `β₂* = max 0 β₂`. -/
def beta2Star (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  max 0 (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)

/-- Composite threshold `β₃* = max β₁ β₂` (used in `Υ₄` and `χ₂`). -/
def beta3Star (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  max (beta1 η ρ ϖ σSI2 P_S P_th) (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)

theorem phi1_def (η ρ ϖ σSI2 : ℝ) :
    phi1 η ρ ϖ σSI2 = η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2) := by rfl

theorem phi2_def (η ρ ϖ σSI2 σ2 : ℝ) :
    phi2 η ρ ϖ σSI2 σ2 = η * ρ / (σ2 * (1 - η * ρ * ϖ * σSI2)) := by rfl

theorem tau1_def (a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 : ℝ) :
    tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 =
      2 * γth1 / ((P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1)) := by rfl

theorem tau2_def (a2 ρ η ϖ σSI2 σ2 P_S γth2 : ℝ) :
    tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 =
      2 * γth2 / ((P_S / σ2) * (1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2)) := by rfl

theorem beta2_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) /
        (P_S * (1 - ρ) * (a1 - a2 * γth1)) := by rfl

theorem beta3_def (a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 : ℝ) :
    beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 =
      2 * γth2 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (a2 * P_S * (1 - ρ)) := by rfl

theorem theta1_def (a1 a2 σ2 P_S γth1 : ℝ) :
    theta1 a1 a2 σ2 P_S γth1 = 2 * γth1 / ((P_S / σ2) * (a1 - a2 * γth1)) := by rfl

theorem tau1Star_def (a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 : ℝ) :
    tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 =
      max 0 (max (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) (tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2)) := by rfl

theorem tau2Star_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      min (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) (beta1 η ρ ϖ σSI2 P_S P_th) := by rfl

theorem tau3Star_def (a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 : ℝ) :
    tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 =
      max 0 (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) := by rfl

theorem beta1Star_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ) :
    beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 =
      max (beta1 η ρ ϖ σSI2 P_S P_th)
        (max (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
          (beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2)) := by rfl

theorem beta2Star_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    beta2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      max 0 (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) := by rfl

theorem beta3Star_def (a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      max (beta1 η ρ ϖ σSI2 P_S P_th) (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) := by rfl

theorem phi1_nonneg {η ρ ϖ σSI2 : ℝ} (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hloop : η * ρ * ϖ * σSI2 < 1) : 0 ≤ phi1 η ρ ϖ σSI2 := by
  rw [phi1_def]
  exact div_nonneg (by positivity) (sub_pos.mpr hloop).le

theorem phi2_pos {η ρ ϖ σSI2 σ2 : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hσ2 : 0 < σ2)
    (hloop : η * ρ * ϖ * σSI2 < 1) : 0 < phi2 η ρ ϖ σSI2 σ2 := by
  rw [phi2_def]
  exact div_pos (mul_pos hη hρ) (mul_pos hσ2 (sub_pos.mpr hloop))

theorem tau1_pos {a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 : ℝ} (hρ1 : ρ < 1) (hσ2 : 0 < σ2)
    (hPS : 0 < P_S) (hγ1 : 0 < γth1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := by
  rw [tau1_def]
  exact div_pos (by positivity) (mul_pos (mul_pos (div_pos hPS hσ2) (sub_pos.mpr hρ1))
    (sub_pos.mpr ha))

theorem tau2_pos {a2 ρ η ϖ σSI2 σ2 P_S γth2 : ℝ} (hρ1 : ρ < 1) (hσ2 : 0 < σ2)
    (hPS : 0 < P_S) (hγ2 : 0 < γth2) (ha2 : 2 * phi1 η ρ ϖ σSI2 * γth2 < a2) :
    0 < tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 := by
  rw [tau2_def]
  exact div_pos (by positivity) (mul_pos (mul_pos (div_pos hPS hσ2) (sub_pos.mpr hρ1))
    (sub_pos.mpr ha2))

theorem beta2_pos {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ} (hη : 0 ≤ η) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (hγ1 : 0 < γth1) (ha : a2 * γth1 < a1) :
    0 < beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  rw [beta2_def]
  have h1 : 0 < σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th := by
    have hρ' : 0 ≤ 1 - ρ := (sub_pos.mpr hρ1).le
    positivity
  exact div_pos (mul_pos (by positivity) h1) (mul_pos (mul_pos hPS (sub_pos.mpr hρ1))
    (sub_pos.mpr ha))

theorem beta3_pos {a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 : ℝ} (ha2 : 0 < a2) (hη : 0 ≤ η)
    (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (hγ2 : 0 < γth2) :
    0 < beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 := by
  rw [beta3_def]
  have h1 : 0 < σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th := by
    have hρ' : 0 ≤ 1 - ρ := (sub_pos.mpr hρ1).le
    positivity
  exact div_pos (mul_pos (by positivity) h1) (mul_pos (mul_pos ha2 hPS) (sub_pos.mpr hρ1))

theorem theta1_pos {a1 a2 σ2 P_S γth1 : ℝ} (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hγ1 : 0 < γth1)
    (ha : a2 * γth1 < a1) :
    0 < theta1 a1 a2 σ2 P_S γth1 := by
  rw [theta1_def]
  exact div_pos (by positivity) (mul_pos (div_pos hPS hσ2) (sub_pos.mpr ha))

/-! ### SINR-to-threshold equivalences and monotonicity -/

private lemma sinr21_linear_denom {a2 ρ η ϖ σSI2 : ℝ} (σ2 : ℝ) {P_S P_th x2 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (hx0 : 0 ≤ x2) (hxle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    a2 * (P_S / 2) * (1 - ρ) * x2 +
        ϖ * (1 - ρ) * σSI2 * harvestedPower η ρ ϖ σSI2 P_S P_th x2 + σ2 =
      (P_S / 2) * (1 - ρ) * (a2 + 2 * phi1 η ρ ϖ σSI2) * x2 + σ2 := by
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  rw [harvestedPower_of_le hxle, max_eq_right (div_nonneg (by positivity) hden.le), phi1_def]
  field_simp [hden.ne']

private lemma sinr22_linear_denom {ρ η ϖ σSI2 : ℝ} (σ2 : ℝ) {P_S P_th x2 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (hx0 : 0 ≤ x2) (hxle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    ϖ * (1 - ρ) * σSI2 * harvestedPower η ρ ϖ σSI2 P_S P_th x2 + σ2 =
      (P_S / 2) * (1 - ρ) * (2 * phi1 η ρ ϖ σSI2) * x2 + σ2 := by
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  rw [harvestedPower_of_le hxle, max_eq_right (div_nonneg (by positivity) hden.le), phi1_def]
  field_simp [hden.ne']

/-- In the linear-EH region `0 ≤ x₂ ≤ β₁`, `γ_{2,1} > γ_{th_1} ↔ x₂ > τ₁`. -/
theorem sinr21_gt_iff_of_le_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    (hx0 : 0 ≤ x2) (hxle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 ↔
      tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < x2 := by
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlin := sinr21_linear_denom (a2 := a2) σ2 hη hρ hPS hloop hx0 hxle
  have hden_pos : 0 < (P_S / 2) * (1 - ρ) * (a2 + 2 * phi1 η ρ ϖ σSI2) * x2 + σ2 := by positivity
  rw [sinr21_def, hlin, lt_div_iff₀ hden_pos, tau1_def, div_lt_iff₀
    (mul_pos (mul_pos (div_pos hPS hσ2) h1ρ) (sub_pos.mpr ha))]
  constructor <;> intro h
  · have hmul :
        2 * γth1 * σ2 < P_S * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) * x2 := by
      linarith
    have hdiv :
        2 * γth1 < (P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) * x2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hσ2]
      linarith
    linarith
  · have hdiv :
        2 * γth1 < (P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) * x2 := by
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hσ2] at hdiv
    linarith

/-- In the linear-EH region `0 ≤ x₂ ≤ β₁`, `γ_{2,1} < γ_{th_1} ↔ x₂ < τ₁`. -/
theorem sinr21_lt_iff_of_le_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    (hx0 : 0 ≤ x2) (hxle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 < γth1 ↔
      x2 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := by
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlin := sinr21_linear_denom (a2 := a2) σ2 hη hρ hPS hloop hx0 hxle
  have hden_pos : 0 < (P_S / 2) * (1 - ρ) * (a2 + 2 * phi1 η ρ ϖ σSI2) * x2 + σ2 := by positivity
  rw [sinr21_def, hlin, div_lt_iff₀ hden_pos, tau1_def, lt_div_iff₀
    (mul_pos (mul_pos (div_pos hPS hσ2) h1ρ) (sub_pos.mpr ha))]
  constructor <;> intro h
  · have hmul :
        P_S * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) * x2 < 2 * γth1 * σ2 := by
      linarith
    have hdiv :
        (P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) * x2 < 2 * γth1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hσ2]
      linarith
    linarith
  · have hdiv :
        (P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) * x2 < 2 * γth1 := by
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hσ2] at hdiv
    linarith

/-- In the linear-EH region `0 ≤ x₂ ≤ β₁`, under `a₂ > 2 * φ₁ * γ_{th_2}`,
`γ_{2,2} > γ_{th_2} ↔ x₂ > τ₂`. -/
theorem sinr22_gt_iff_of_le_beta1 {a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 x2 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (ha2 : 2 * phi1 η ρ ϖ σSI2 * γth2 < a2)
    (hx0 : 0 ≤ x2) (hxle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 ↔
      tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 < x2 := by
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlin := sinr22_linear_denom σ2 hη hρ hPS hloop hx0 hxle
  have hden_pos : 0 < (P_S / 2) * (1 - ρ) * (2 * phi1 η ρ ϖ σSI2) * x2 + σ2 := by positivity
  rw [sinr22_def, hlin, lt_div_iff₀ hden_pos, tau2_def, div_lt_iff₀
    (mul_pos (mul_pos (div_pos hPS hσ2) h1ρ) (sub_pos.mpr ha2))]
  constructor <;> intro h
  · have hmul : 2 * γth2 * σ2 < P_S * (1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2) * x2 := by
      linarith
    have hdiv : 2 * γth2 < (P_S / σ2) * (1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2) * x2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hσ2]
      linarith
    linarith
  · have hdiv : 2 * γth2 < (P_S / σ2) * (1 - ρ) * (a2 - 2 * phi1 η ρ ϖ σSI2 * γth2) * x2 := by
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hσ2] at hdiv
    linarith

/-- If `a₂ ≤ 2 * φ₁ * γ_{th_2}`, `γ_{2,2} > γ_{th_2}` cannot hold in `0 ≤ x₂ ≤ β₁`. -/
theorem not_sinr22_gt_of_le_beta1 {a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 x2 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (ha2 : a2 ≤ 2 * phi1 η ρ ϖ σSI2 * γth2) (hγ2 : 0 ≤ γth2)
    (hx0 : 0 ≤ x2) (hxle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    ¬ (γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th x2) := by
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlin := sinr22_linear_denom σ2 hη hρ hPS hloop hx0 hxle
  have hden_pos : 0 < (P_S / 2) * (1 - ρ) * (2 * phi1 η ρ ϖ σSI2) * x2 + σ2 := by positivity
  rw [sinr22_def, hlin, lt_div_iff₀ hden_pos]
  intro hlt
  have h1 : (P_S / 2) * (1 - ρ) * a2 * x2 ≤
      (P_S / 2) * (1 - ρ) * (2 * phi1 η ρ ϖ σSI2 * γth2) * x2 := by
    have hcoeff : 0 ≤ (P_S / 2) * (1 - ρ) * x2 := by positivity
    nlinarith
  have h2 : γth2 * ((P_S / 2) * (1 - ρ) * (2 * phi1 η ρ ϖ σSI2) * x2 + σ2) =
      (P_S / 2) * (1 - ρ) * (2 * phi1 η ρ ϖ σSI2 * γth2) * x2 + γth2 * σ2 := by ring
  nlinarith [mul_nonneg hγ2 hσ2.le]

/-- In the saturated-EH region `x₂ > β₁`, `γ_{2,1} > γ_{th_1} ↔ x₂ > β₂`. -/
theorem sinr21_gt_iff_of_gt_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th) (ha : a2 * γth1 < a1)
    (hx0 : 0 ≤ x2) (hxgt : beta1 η ρ ϖ σSI2 P_S P_th < x2) :
    γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 ↔
      beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 < x2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden_pos : 0 < a2 * (P_S / 2) * (1 - ρ) * x2 +
      ϖ * (1 - ρ) * σSI2 * (η * P_th) + σ2 := by positivity
  rw [sinr21_def, harvestedPower_of_gt hxgt, lt_div_iff₀ hden_pos, beta2_def,
    div_lt_iff₀ (mul_pos (mul_pos hPS h1ρ) (sub_pos.mpr ha))]
  constructor <;> intro h <;> linarith

/-- In the saturated-EH region `x₂ > β₁`, `γ_{2,1} < γ_{th_1} ↔ x₂ < β₂`. -/
theorem sinr21_lt_iff_of_gt_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th) (ha : a2 * γth1 < a1)
    (hx0 : 0 ≤ x2) (hxgt : beta1 η ρ ϖ σSI2 P_S P_th < x2) :
    sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 < γth1 ↔
      x2 < beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden_pos : 0 < a2 * (P_S / 2) * (1 - ρ) * x2 +
      ϖ * (1 - ρ) * σSI2 * (η * P_th) + σ2 := by positivity
  rw [sinr21_def, harvestedPower_of_gt hxgt, div_lt_iff₀ hden_pos, beta2_def,
    lt_div_iff₀ (mul_pos (mul_pos hPS h1ρ) (sub_pos.mpr ha))]
  constructor <;> intro h <;> linarith

/-- In the saturated-EH region `x₂ > β₁`, `γ_{2,2} > γ_{th_2} ↔ x₂ > β₃`. -/
theorem sinr22_gt_iff_of_gt_beta1 {a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 x2 : ℝ}
    (ha2 : 0 < a2) (hη : 0 ≤ η) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (hxgt : beta1 η ρ ϖ σSI2 P_S P_th < x2) :
    γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 ↔
      beta3 a2 ρ η ϖ σSI2 σ2 P_S P_th γth2 < x2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden_pos : 0 < ϖ * (1 - ρ) * σSI2 * (η * P_th) + σ2 := by positivity
  rw [sinr22_def, harvestedPower_of_gt hxgt, lt_div_iff₀ hden_pos, beta3_def,
    div_lt_iff₀ (mul_pos (mul_pos ha2 hPS) h1ρ)]
  constructor <;> intro h <;> linarith

private lemma beta1_sub_beta2_factor {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ} :
    P_th * (1 - η * ρ * ϖ * σSI2) * (P_S * (1 - ρ) * (a1 - a2 * γth1)) -
      2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) * (ρ * P_S) =
      P_S * (P_th * (1 - η * ρ * ϖ * σSI2) * (1 - ρ) * (a1 - a2 * γth1) -
        2 * γth1 * P_th * (1 - ρ) * (η * ρ * ϖ * σSI2) - 2 * γth1 * ρ * σ2) := by
  ring

private lemma beta1_sub_tau1_factor {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hσ2 : σ2 ≠ 0) (hden : 1 - η * ρ * ϖ * σSI2 ≠ 0) :
    P_th * (1 - η * ρ * ϖ * σSI2) * ((P_S / σ2) * (1 - ρ) *
      (a1 - (a2 + 2 * (η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2))) * γth1)) -
      2 * γth1 * (ρ * P_S) =
      (P_S / σ2) * (P_th * (1 - η * ρ * ϖ * σSI2) * (1 - ρ) * (a1 - a2 * γth1) -
        2 * γth1 * P_th * (1 - ρ) * (η * ρ * ϖ * σSI2) - 2 * γth1 * ρ * σ2) := by
  field_simp [hσ2, hden]
  ring

/-- Ordering equivalence at the saturation boundary `x₂ = β₁`:
`β₁ < β₂ ↔ β₁ < τ₁`. -/
theorem beta1_lt_beta2_iff_beta1_lt_tau1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hγ1 : 0 ≤ γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    beta1 η ρ ϖ σSI2 P_S P_th < beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ↔
      beta1 η ρ ϖ σSI2 P_S P_th < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := by
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  rw [beta1_def, beta2_def, tau1_def, phi1_def]
  have hden_b2 : 0 < P_S * (1 - ρ) * (a1 - a2 * γth1) :=
    mul_pos (mul_pos hPS h1ρ) (sub_pos.mpr ha')
  have hden_t1 : 0 < (P_S / σ2) * (1 - ρ) *
      (a1 - (a2 + 2 * (η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2))) * γth1) := by
    rw [← phi1_def]
    exact mul_pos (mul_pos (div_pos hPS hσ2) h1ρ) (sub_pos.mpr ha)
  rw [div_lt_div_iff₀ (mul_pos hρ hPS) hden_b2, div_lt_div_iff₀ (mul_pos hρ hPS) hden_t1]
  have hb1 : P_th * (1 - η * ρ * ϖ * σSI2) * (P_S * (1 - ρ) * (a1 - a2 * γth1)) <
      2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) * (ρ * P_S) ↔
      P_th * (1 - η * ρ * ϖ * σSI2) * (1 - ρ) * (a1 - a2 * γth1) -
        2 * γth1 * P_th * (1 - ρ) * (η * ρ * ϖ * σSI2) - 2 * γth1 * ρ * σ2 < 0 := by
    rw [← sub_neg, beta1_sub_beta2_factor]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hPS h⟩
  have hb2 : P_th * (1 - η * ρ * ϖ * σSI2) * ((P_S / σ2) * (1 - ρ) *
      (a1 - (a2 + 2 * (η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2))) * γth1)) <
      2 * γth1 * (ρ * P_S) ↔
      P_th * (1 - η * ρ * ϖ * σSI2) * (1 - ρ) * (a1 - a2 * γth1) -
        2 * γth1 * P_th * (1 - ρ) * (η * ρ * ϖ * σSI2) - 2 * γth1 * ρ * σ2 < 0 := by
    rw [← sub_neg, beta1_sub_tau1_factor hσ2.ne' hden.ne']
    have hpos : 0 < P_S / σ2 := div_pos hPS hσ2
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩
  exact hb1.trans hb2.symm

/-- Symmetric ordering equivalence at `β₁`: `β₂ < β₁ ↔ τ₁ < β₁`. -/
theorem beta2_lt_beta1_iff_tau1_lt_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hγ1 : 0 ≤ γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 < beta1 η ρ ϖ σSI2 P_S P_th ↔
      tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th := by
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  rw [beta1_def, beta2_def, tau1_def, phi1_def]
  have hden_b2 : 0 < P_S * (1 - ρ) * (a1 - a2 * γth1) :=
    mul_pos (mul_pos hPS h1ρ) (sub_pos.mpr ha')
  have hden_t1 : 0 < (P_S / σ2) * (1 - ρ) *
      (a1 - (a2 + 2 * (η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2))) * γth1) := by
    rw [← phi1_def]
    exact mul_pos (mul_pos (div_pos hPS hσ2) h1ρ) (sub_pos.mpr ha)
  rw [div_lt_div_iff₀ hden_b2 (mul_pos hρ hPS), div_lt_div_iff₀ hden_t1 (mul_pos hρ hPS)]
  have hb1 : 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) * (ρ * P_S) <
      P_th * (1 - η * ρ * ϖ * σSI2) * (P_S * (1 - ρ) * (a1 - a2 * γth1)) ↔
      0 < P_th * (1 - η * ρ * ϖ * σSI2) * (1 - ρ) * (a1 - a2 * γth1) -
        2 * γth1 * P_th * (1 - ρ) * (η * ρ * ϖ * σSI2) - 2 * γth1 * ρ * σ2 := by
    rw [← sub_pos, beta1_sub_beta2_factor, mul_pos_iff_of_pos_left hPS]
  have hb2 : 2 * γth1 * (ρ * P_S) < P_th * (1 - η * ρ * ϖ * σSI2) * ((P_S / σ2) * (1 - ρ) *
      (a1 - (a2 + 2 * (η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2))) * γth1)) ↔
      0 < P_th * (1 - η * ρ * ϖ * σSI2) * (1 - ρ) * (a1 - a2 * γth1) -
        2 * γth1 * P_th * (1 - ρ) * (η * ρ * ϖ * σSI2) - 2 * γth1 * ρ * σ2 := by
    rw [← sub_pos, beta1_sub_tau1_factor hσ2.ne' hden.ne',
      mul_pos_iff_of_pos_left (div_pos hPS hσ2)]
  exact hb1.trans hb2.symm

/-- `γ_{2,1}(x₂)` is strictly increasing on `[0, ∞)`, so the boundary `{x₂ ≥ 0 | γ_{2,1}(x₂) = γ}`
is at most a singleton. -/
theorem strictMonoOn_sinr21 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) :
    StrictMonoOn (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th) (Ici 0) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη hρ.le hϖ hSI hloop
  have hlin_mono : StrictMonoOn (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th)
      (Icc 0 (beta1 η ρ ϖ σSI2 P_S P_th)) := by
    intro x hx y hy hxy
    rw [sinr21_def, sinr21_def,
      sinr21_linear_denom (a2 := a2) σ2 hη hρ hPS hloop hx.1 hx.2,
      sinr21_linear_denom (a2 := a2) σ2 hη hρ hPS hloop hy.1 hy.2]
    have hdx : 0 < (P_S / 2) * (1 - ρ) * (a2 + 2 * phi1 η ρ ϖ σSI2) * x + σ2 := by
      have hx0 : 0 ≤ x := hx.1
      positivity
    have hdy : 0 < (P_S / 2) * (1 - ρ) * (a2 + 2 * phi1 η ρ ϖ σSI2) * y + σ2 := by
      have hy0 : 0 ≤ y := hy.1
      positivity
    rw [div_lt_div_iff₀ hdx hdy]
    have hc : 0 < a1 * (P_S / 2) * (1 - ρ) * σ2 := by positivity
    nlinarith
  have hsat_mono : StrictMonoOn (sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th)
      (Ici (beta1 η ρ ϖ σSI2 P_S P_th)) := by
    intro x hx y hy hxy
    have hb0 : 0 ≤ beta1 η ρ ϖ σSI2 P_S P_th := by
      rw [beta1_def]
      exact div_nonneg (mul_nonneg hPth hden.le) (mul_pos hρ hPS).le
    have hx0 : 0 ≤ x := hb0.trans hx
    have hy0 : 0 ≤ y := hx0.trans hxy.le
    have hsat : ∀ z, beta1 η ρ ϖ σSI2 P_S P_th ≤ z →
        harvestedPower η ρ ϖ σSI2 P_S P_th z = η * P_th := by
      intro z hz
      rcases eq_or_lt_of_le hz with rfl | hgt
      · rw [harvestedPower_of_le le_rfl, beta1_def]
        have h1 : η * ρ * P_S * (P_th * (1 - η * ρ * ϖ * σSI2) / (ρ * P_S)) /
            (1 - η * ρ * ϖ * σSI2) = η * P_th := by
          field_simp [hρ.ne', hPS.ne', hden.ne']
        rw [h1, max_eq_right (mul_nonneg hη hPth)]
      · exact harvestedPower_of_gt hgt
    have hbx := hsat x hx
    have hby := hsat y hy
    have hdx : 0 < a2 * (P_S / 2) * (1 - ρ) * x +
        ϖ * (1 - ρ) * σSI2 * (η * P_th) + σ2 := by positivity
    have hdy : 0 < a2 * (P_S / 2) * (1 - ρ) * y +
        ϖ * (1 - ρ) * σSI2 * (η * P_th) + σ2 := by positivity
    rw [sinr21_def, sinr21_def, hbx, hby, div_lt_div_iff₀ hdx hdy]
    have hpos : 0 < a1 * (P_S / 2) * (1 - ρ) * (ϖ * (1 - ρ) * σSI2 * (η * P_th) + σ2) := by
      positivity
    nlinarith
  intro x hx y hy hxy
  let b := beta1 η ρ ϖ σSI2 P_S P_th
  rcases le_or_gt x b with hxb | hxb
  · rcases le_or_gt y b with hyb | hyb
    · exact hlin_mono ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · rcases eq_or_lt_of_le hxb with rfl | hxlt
      · exact hsat_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hyb.le) hxy
      · exact (hlin_mono ⟨hx, hxb⟩ ⟨(hx.trans hxb), le_rfl⟩ hxlt).trans
          (hsat_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hyb.le) hyb)
  · exact hsat_mono (mem_Ici.mpr hxb.le) (mem_Ici.mpr (hxb.le.trans hxy.le)) hxy

/-- If `X₂` has a Gamma law, `P(γ_{2,1}(X₂) = γ_{th_1}) = 0`. -/
theorem measureReal_sinr21_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X2 : Ω → ℝ} {k r : ℝ} (hX2 : HasLaw X2 (gammaMeasure k r) P)
    {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) :
    P.real {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) = γth1} = 0 := by
  have _ : NullSingletonClass (gammaMeasure k r) := inferInstance
  have hmono := strictMonoOn_sinr21 (a1 := a1) (a2 := a2) (P_th := P_th)
    ha1 ha2 hη hρ hρ1 hϖ hSI hσ2 hPS hPth hloop
  let S : Set ℝ := Ioi 0 ∩ {x | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x = γth1}
  have hsub : S.Subsingleton := by
    intro x hx y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hmono hx.1.le hy.1.le hlt).ne (hx.2.trans hy.2.symm)
    · exact (hmono hy.1.le hx.1.le hgt).ne (hy.2.trans hx.2.symm)
  have hae : ∀ᵐ ω ∂P, 0 < X2 ω := by
    rw [ae_iff]
    have h0 := ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure k r)
    have hpre : {ω | ¬ 0 < X2 ω} = X2 ⁻¹' (Ioi (0 : ℝ))ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hX2.aemeasurable measurableSet_Ioi.compl,
      hX2.map_eq]
    exact h0
  have hsub_ae : {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) = γth1} ≤ᵐ[P]
      {ω | X2 ω ∈ S} := by
    filter_upwards [hae] with ω hω hsinr
    exact ⟨hω, hsinr⟩
  have hzero : P {ω | X2 ω ∈ S} = 0 := by
    rcases hsub.eq_empty_or_singleton with hS | ⟨x0, hS⟩
    · simp [hS]
    · have hm : MeasurableSet ({x0} : Set ℝ) := measurableSet_singleton x0
      have hpre : {ω | X2 ω ∈ S} = X2 ⁻¹' {x0} := by
        ext ω; simp [hS]
      rw [hpre, ← Measure.map_apply_of_aemeasurable hX2.aemeasurable hm, hX2.map_eq]
      exact measure_singleton x0
  have hle : P {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) = γth1} ≤
      P {ω | X2 ω ∈ S} := measure_mono_ae hsub_ae
  rw [measureReal_def, le_antisymm (hle.trans hzero.le) (bot_le), ENNReal.toReal_zero]

/-- Direct-link SINR equivalence: for `x₁ ≥ 0` and `a₁ > a₂ * γ_{th_1}`,
`γ_{1,1}(x₁) < γ_{th_1} ↔ x₁ < θ₁`. -/
theorem sinr11_lt_iff {a1 a2 σ2 P_S γth1 x1 : ℝ}
    (ha2 : 0 ≤ a2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (ha : a2 * γth1 < a1) (hx1 : 0 ≤ x1) :
    sinr11 a1 a2 σ2 P_S x1 < γth1 ↔ x1 < theta1 a1 a2 σ2 P_S γth1 := by
  have hden : 0 < a2 * (P_S / 2) * x1 + σ2 := by positivity
  rw [sinr11_def, div_lt_iff₀ hden, theta1_def,
    lt_div_iff₀ (mul_pos (div_pos hPS hσ2) (sub_pos.mpr ha))]
  constructor <;> intro h
  · have hmul : P_S * (a1 - a2 * γth1) * x1 < 2 * γth1 * σ2 := by linarith
    have hdiv : (P_S / σ2) * (a1 - a2 * γth1) * x1 < 2 * γth1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hσ2]
      linarith
    linarith
  · have hdiv : (P_S / σ2) * (a1 - a2 * γth1) * x1 < 2 * γth1 := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hσ2] at hdiv
    linarith

/-- If `x₁ ≥ θ₁` (with `a₁ > a₂ * γ_{th_1}`), then `γ_{th_1} ≤ γ_{1,1}(x₁)`. -/
theorem sinr11_ge_of_ge_theta1 {a1 a2 σ2 P_S γth1 x1 : ℝ}
    (ha2 : 0 ≤ a2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hγ1 : 0 < γth1) (ha : a2 * γth1 < a1)
    (hx1 : theta1 a1 a2 σ2 P_S γth1 ≤ x1) :
    γth1 ≤ sinr11 a1 a2 σ2 P_S x1 := by
  have hx0 : 0 ≤ x1 := (theta1_pos hσ2 hPS hγ1 ha).le.trans hx1
  exact not_lt.mp ((not_iff_not.mpr (sinr11_lt_iff ha2 hσ2 hPS ha hx0)).mpr (not_lt.mpr hx1))

/-- Relay-link SINR equivalence in the linear-EH region `0 < x₂ ≤ β₁`:
`γ_{1,2}(x₂, x₀) < t ↔ x₀ < t / (φ₂ * P_S * x₂)`. -/
theorem sinr12_lt_iff_of_pos_le_beta1 {η ρ ϖ σSI2 σ2 P_S P_th x2 x0 t : ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hloop : η * ρ * ϖ * σSI2 < 1)
    (hx2pos : 0 < x2) (hx2le : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    sinr12 η ρ ϖ σSI2 σ2 P_S P_th x2 x0 < t ↔
      x0 < t / (phi2 η ρ ϖ σSI2 σ2 * P_S * x2) := by
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  have hp2 : 0 < phi2 η ρ ϖ σSI2 σ2 := phi2_pos hη hρ hσ2 hloop
  rw [sinr12_def, harvestedPower_of_le hx2le,
    max_eq_right (div_nonneg (by positivity) hden.le), phi2_def]
  have heq : (η * ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2)) * x0 / σ2 =
      (η * ρ / (σ2 * (1 - η * ρ * ϖ * σSI2)) * P_S * x2) * x0 := by
    field_simp [hden.ne', hσ2.ne']
  rw [heq, mul_comm _ x0, ← lt_div_iff₀ (by positivity)]

/-- Relay-link SINR equivalence in the saturated-EH region `x₂ > β₁`:
`γ_{1,2}(x₂, x₀) < t ↔ x₀ < t * σ² / (η * P_th)`. -/
theorem sinr12_lt_iff_of_gt_beta1 {η ρ ϖ σSI2 σ2 P_S P_th x2 x0 t : ℝ}
    (hη : 0 < η) (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hx2gt : beta1 η ρ ϖ σSI2 P_S P_th < x2) :
    sinr12 η ρ ϖ σSI2 σ2 P_S P_th x2 x0 < t ↔ x0 < t * σ2 / (η * P_th) := by
  rw [sinr12_def, harvestedPower_of_gt hx2gt, div_lt_iff₀ hσ2, mul_comm (η * P_th) x0,
    ← lt_div_iff₀ (mul_pos hη hPth)]

/-- Combined MRC SINR bound: for `x₂, x₁, x₀ ≥ 0`, `γ₁ < γ_{th_1}` implies `x₁ < θ₁`. -/
theorem lt_theta1_of_sinr1_lt {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 x1 x0 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 ≤ η) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (ha : a2 * γth1 < a1) (hx1 : 0 ≤ x1) (hx0 : 0 ≤ x0)
    (h : sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 x1 x0 < γth1) :
    x1 < theta1 a1 a2 σ2 P_S γth1 := by
  rw [sinr1_def, sinr12_def] at h
  have hs12 : 0 ≤ harvestedPower η ρ ϖ σSI2 P_S P_th x2 * x0 / σ2 :=
    div_nonneg (mul_nonneg (harvestedPower_nonneg hη hPth) hx0) hσ2.le
  exact (sinr11_lt_iff ha2 hσ2 hPS ha hx1).mp (by linarith)

/-- Combined MRC SINR equivalence in `0 < x₂ ≤ β₁` (for `x₁ ≥ 0`):
`γ₁ < γ_{th_1} ↔ x₁ < θ₁ ∧ x₀ < (γ_{th_1} - γ_{1,1}(x₁)) / (φ₂ * P_S * x₂)`. -/
theorem sinr1_lt_iff_of_pos_le_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 x1 x0 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 < η) (hρ : 0 < ρ) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 ≤ P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : a2 * γth1 < a1)
    (hx2pos : 0 < x2) (hx2le : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) (hx1 : 0 ≤ x1) (hx0 : 0 ≤ x0) :
    sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 x1 x0 < γth1 ↔
      x1 < theta1 a1 a2 σ2 P_S γth1 ∧
        x0 < (γth1 - sinr11 a1 a2 σ2 P_S x1) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x2) := by
  constructor
  · intro h
    have hx1lt := lt_theta1_of_sinr1_lt ha2 hη.le hσ2 hPS hPth ha hx1 hx0 h
    refine ⟨hx1lt, ?_⟩
    rw [sinr1_def] at h
    exact (sinr12_lt_iff_of_pos_le_beta1 hη hρ hσ2 hPS hloop hx2pos hx2le).mp (by linarith)
  · rintro ⟨_, hx0lt⟩
    rw [sinr1_def]
    have h12 := (sinr12_lt_iff_of_pos_le_beta1 hη hρ hσ2 hPS hloop hx2pos hx2le).mpr hx0lt
    linarith

/-- Combined MRC SINR equivalence in `x₂ > β₁` (for `x₁ ≥ 0, x₀ ≥ 0`):
`γ₁ < γ_{th_1} ↔ x₁ < θ₁ ∧ x₀ < σ² * (γ_{th_1} - γ_{1,1}(x₁)) / (η * P_th)`. -/
theorem sinr1_lt_iff_of_gt_beta1 {a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 x2 x1 x0 : ℝ}
    (ha2 : 0 ≤ a2) (hη : 0 < η) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (ha : a2 * γth1 < a1)
    (hx2gt : beta1 η ρ ϖ σSI2 P_S P_th < x2) (hx1 : 0 ≤ x1) (hx0 : 0 ≤ x0) :
    sinr1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th x2 x1 x0 < γth1 ↔
      x1 < theta1 a1 a2 σ2 P_S γth1 ∧
        x0 < (γth1 - sinr11 a1 a2 σ2 P_S x1) * σ2 / (η * P_th) := by
  constructor
  · intro h
    have hx1lt := lt_theta1_of_sinr1_lt ha2 hη.le hσ2 hPS hPth.le ha hx1 hx0 h
    refine ⟨hx1lt, ?_⟩
    rw [sinr1_def] at h
    exact (sinr12_lt_iff_of_gt_beta1 hη hσ2 hPth hx2gt).mp (by linarith)
  · rintro ⟨_, hx0lt⟩
    rw [sinr1_def]
    have h12 := (sinr12_lt_iff_of_gt_beta1 hη hσ2 hPth hx2gt).mpr hx0lt
    linarith

end Papers.arxiv_2410_21020

end
