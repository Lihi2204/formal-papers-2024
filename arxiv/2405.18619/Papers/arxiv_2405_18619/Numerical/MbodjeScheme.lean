module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.TimeIntegration.Newmark

import Mathlib.Algebra.Order.Star.Real

/-!
# Conservative Newmark–Crank–Nicolson Discretization of the Mbodje Model

Formalization of the Mbodje Newmark–Crank–Nicolson scheme and discrete energy analysis in
Section 5 (`\eqref{702}`–`\eqref{ener_Mbodje}`) of Ammari, Komornik, Sepúlveda, and Vera.

## Main declarations

- `Papers.arxiv_2405_18619.midpointVec`, `Papers.arxiv_2405_18619.mbodje_cn_explicit_update`,
  `Papers.arxiv_2405_18619.mechanicalEnergy_step_of_midpoint_balance`.
- `Papers.arxiv_2405_18619.discreteMbodjeEnergy`,
  `Papers.arxiv_2405_18619.discreteMbodjeEnergy_step_sub`,
  `Papers.arxiv_2405_18619.discreteMbodjeEnergy_antitone`,
  `Papers.arxiv_2405_18619.discreteMbodjeEnergy_conserved_of_damping_zero`,
  `Papers.arxiv_2405_18619.discreteMbodjeEnergy_conserved_of_weight_zero`.
- `Papers.arxiv_2405_18619.mbodjeEffectiveMatrix`,
  `Papers.arxiv_2405_18619.mbodjeEffectiveMatrix_posDef`,
  `Papers.arxiv_2405_18619.mbodjeEffectiveMatrix_isUnit`,
  `Papers.arxiv_2405_18619.mbodje_explicit_step_equiv`,
  `Papers.arxiv_2405_18619.literal_ener_Mbodje_counterexample`,
  `Papers.arxiv_2405_18619.literal_ExplicitWay_counterexample`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_18619

/-! ### 2. Conservative Newmark–Crank–Nicolson Discretization of the Mbodje Model -/

section MidpointHelpers

/-- Midpoint average `(x + y) / 2` of two vectors. -/
noncomputable def midpointVec {ι : Type*} (x y : ι → ℝ) : ι → ℝ :=
  (1 / 2 : ℝ) • (x + y)

theorem midpointVec_def {ι : Type*} (x y : ι → ℝ) :
    midpointVec x y = (1 / 2 : ℝ) • (x + y) := rfl

@[simp, grind =]
theorem midpointVec_apply {ι : Type*} (x y : ι → ℝ) (i : ι) :
    midpointVec x y i = (1 / 2) * (x i + y i) := rfl

/-- Exact explicit algebraic solution of the Crank–Nicolson diffusive update
`\eqref{ConservNumerical}`$_2$ into `\eqref{ExplicitWay}`$_2$. -/
theorem mbodje_cn_explicit_update {ι : Type*} (δt ξ η μ : ℝ)
    (hden : 2 + δt * (ξ ^ 2 + η) ≠ 0) (Φ0 Φ1 V0 V1 : ι → ℝ) :
    Φ1 - Φ0 = -(δt * (ξ ^ 2 + η)) • midpointVec Φ0 Φ1 + (δt * μ) • midpointVec V0 V1 ↔
      Φ1 = ((2 - δt * (ξ ^ 2 + η)) / (2 + δt * (ξ ^ 2 + η))) • Φ0 +
        ((2 * δt * μ) / (2 + δt * (ξ ^ 2 + η))) • midpointVec V0 V1 := by
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, midpointVec_apply] at hi ⊢
    field_simp [hden]; linarith
  · have hi := congr_fun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, midpointVec_apply] at hi ⊢
    have hmul : (2 + δt * (ξ ^ 2 + η)) * Φ1 i =
        (2 - δt * (ξ ^ 2 + η)) * Φ0 i + (2 * δt * μ) * (1 / 2 * (V0 i + V1 i)) := by
      rw [hi]; field_simp [hden]
    linarith

theorem mechanicalEnergy_step_of_midpoint_balance {ι : Type*} [Fintype ι]
    {M K : Matrix ι ι ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (δt : ℝ)
    {U0 V0 A0 U1 V1 A1 F : ι → ℝ}
    (hV : V1 = (averageAccelerationScheme δt).velUpdate V0 A0 A1)
    (hU : U1 = (averageAccelerationScheme δt).displUpdate U0 V0 A0 A1)
    (hmid : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 + F = 0) :
    discreteMechanicalEnergy M K U1 V1 - discreteMechanicalEnergy M K U0 V0 =
      -δt * (midpointVec V0 V1 ⬝ᵥ F) := by
  have hVsub : V1 - V0 = δt • midpointVec A0 A1 := by
    have h := velUpdate_averageAccelerationScheme_sub δt V0 A0 A1
    rw [← hV] at h; rw [h, midpointVec_def, smul_smul]; congr 1; ring
  have hUsub : U1 - U0 = δt • midpointVec V0 V1 := by
    have h := displUpdate_averageAccelerationScheme_sub δt U0 V0 A0 A1
    rw [← hV, ← hU] at h; rw [h, midpointVec_def, smul_smul]; congr 1; ring
  have hkin : (1 / 2) * (V1 ⬝ᵥ (M *ᵥ V1)) - (1 / 2) * (V0 ⬝ᵥ (M *ᵥ V0)) =
      δt * (midpointVec V0 V1 ⬝ᵥ (M *ᵥ midpointVec A0 A1)) := by
    rw [half_dotProduct_mulVec_sub_of_isSymm hM V0 V1, hVsub, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    have hadd : V1 + V0 = (2 : ℝ) • midpointVec V0 V1 := by
      ext i; simp [midpointVec_apply]; ring
    rw [hadd, smul_dotProduct, smul_eq_mul]; ring
  have hpot : (1 / 2) * (U1 ⬝ᵥ (K *ᵥ U1)) - (1 / 2) * (U0 ⬝ᵥ (K *ᵥ U0)) =
      δt * (midpointVec V0 V1 ⬝ᵥ (K *ᵥ midpointVec U0 U1)) := by
    rw [half_dotProduct_mulVec_sub_of_isSymm hK U0 U1, hUsub, hK.dotProduct_mulVec_comm]
    have hadd : U1 + U0 = (2 : ℝ) • midpointVec U0 U1 := by
      ext i; simp [midpointVec_apply]; ring
    rw [hadd, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hpair : midpointVec V0 V1 ⬝ᵥ (M *ᵥ midpointVec A0 A1) +
      midpointVec V0 V1 ⬝ᵥ (K *ᵥ midpointVec U0 U1) + midpointVec V0 V1 ⬝ᵥ F = 0 := by
    have h := congrArg (dotProduct (midpointVec V0 V1)) hmid
    simpa only [dotProduct_add, dotProduct_zero] using h
  have hsplit : discreteMechanicalEnergy M K U1 V1 - discreteMechanicalEnergy M K U0 V0 =
      ((1 / 2) * (V1 ⬝ᵥ (M *ᵥ V1)) - (1 / 2) * (V0 ⬝ᵥ (M *ᵥ V0))) +
        ((1 / 2) * (U1 ⬝ᵥ (K *ᵥ U1)) - (1 / 2) * (U0 ⬝ᵥ (K *ᵥ U0))) := by
    simp only [discreteMechanicalEnergy_apply]; ring
  rw [hsplit, hkin, hpot]
  have hmul : δt * (midpointVec V0 V1 ⬝ᵥ (M *ᵥ midpointVec A0 A1) +
      midpointVec V0 V1 ⬝ᵥ (K *ᵥ midpointVec U0 U1) + midpointVec V0 V1 ⬝ᵥ F) = 0 := by
    rw [hpair, mul_zero]
  linarith

end MidpointHelpers

section MbodjeScheme

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The exact discrete Mbodje energy
`E_Δ^{Mbodje}(U, U̇, Φ) = (1/2) U̇ᵀ M U̇ + (1/2) Uᵀ K U + (C / 2) ∑_ℓ ‖Φ_ℓ‖₂²`,
matching `(3.13)` without the extraneous `μ_ℓ` factor mistyped in `\eqref{ener_Mbodje}`. -/
noncomputable def discreteMbodjeEnergy (M K : Matrix ι ι ℝ) (C : ℝ) (U Udot : ι → ℝ)
    (Φ : κ → ι → ℝ) : ℝ :=
  discreteMechanicalEnergy M K U Udot + (C / 2) * ∑ l : κ, Φ l ⬝ᵥ Φ l

theorem discreteMbodjeEnergy_def (M K : Matrix ι ι ℝ) (C : ℝ) (U Udot : ι → ℝ)
    (Φ : κ → ι → ℝ) :
    discreteMbodjeEnergy M K C U Udot Φ =
      discreteMechanicalEnergy M K U Udot + (C / 2) * ∑ l : κ, Φ l ⬝ᵥ Φ l := rfl

@[simp, grind =]
theorem discreteMbodjeEnergy_apply (M K : Matrix ι ι ℝ) (C : ℝ) (U Udot : ι → ℝ)
    (Φ : κ → ι → ℝ) :
    discreteMbodjeEnergy M K C U Udot Φ =
      (1 / 2) * (Udot ⬝ᵥ (M *ᵥ Udot)) + (1 / 2) * (U ⬝ᵥ (K *ᵥ U)) +
        (C / 2) * ∑ l : κ, Φ l ⬝ᵥ Φ l := rfl

/-- Nonnegativity of `discreteMbodjeEnergy` for positive semidefinite `M`, `K` and `C ≥ 0`. -/
theorem discreteMbodjeEnergy_nonneg {M K : Matrix ι ι ℝ} {C : ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) (hC : 0 ≤ C)
    (U Udot : ι → ℝ) (Φ : κ → ι → ℝ) :
    0 ≤ discreteMbodjeEnergy M K C U Udot Φ := by
  rw [discreteMbodjeEnergy_def]
  have hmech := discreteMechanicalEnergy_nonneg hM hK U Udot
  have hphi : 0 ≤ ∑ l : κ, Φ l ⬝ᵥ Φ l :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  nlinarith

/-- **Exact one-step discrete energy dissipation identity for the average-acceleration Newmark
(`β̃ = 1/4, γ̃ = 1/2`) + Crank–Nicolson Mbodje scheme**:
`E_Δ^{Mbodje, n+1} - E_Δ^{Mbodje, n} = -δt C ∑_ℓ (ξ_ℓ² + η) ‖Φ_ℓ^{n+1/2}‖₂²`. -/
theorem discreteMbodjeEnergy_step_sub {M K : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (δt C η : ℝ) (ξ μ : κ → ℝ)
    {U0 V0 A0 U1 V1 A1 : ι → ℝ} {Φ0 Φ1 : κ → ι → ℝ}
    (hV : V1 = (averageAccelerationScheme δt).velUpdate V0 A0 A1)
    (hU : U1 = (averageAccelerationScheme δt).displUpdate U0 V0 A0 A1)
    (hmid : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 +
      C • ∑ l : κ, μ l • midpointVec (Φ0 l) (Φ1 l) = 0)
    (hCN : ∀ l : κ,
      Φ1 l - Φ0 l =
        -(δt * (ξ l ^ 2 + η)) • midpointVec (Φ0 l) (Φ1 l) +
          (δt * μ l) • midpointVec V0 V1) :
    discreteMbodjeEnergy M K C U1 V1 Φ1 - discreteMbodjeEnergy M K C U0 V0 Φ0 =
      -(δt * C) * ∑ l : κ, (ξ l ^ 2 + η) *
        (midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) := by
  have hmech_raw := mechanicalEnergy_step_of_midpoint_balance hM hK δt hV hU hmid
  have hsumdot : midpointVec V0 V1 ⬝ᵥ (C • ∑ l : κ, μ l • midpointVec (Φ0 l) (Φ1 l)) =
      C * ∑ l : κ, μ l * (midpointVec V0 V1 ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) := by
    rw [dotProduct_smul, smul_eq_mul]; congr 1
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hmech : discreteMechanicalEnergy M K U1 V1 - discreteMechanicalEnergy M K U0 V0 =
      -(δt * C) * ∑ l : κ, μ l * (midpointVec V0 V1 ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) := by
    rw [hmech_raw, hsumdot]; ring
  have hdiff : (C / 2) * (∑ l : κ, Φ1 l ⬝ᵥ Φ1 l) - (C / 2) * (∑ l : κ, Φ0 l ⬝ᵥ Φ0 l) =
      -(δt * C) * ∑ l : κ, (ξ l ^ 2 + η) *
        (midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) +
      (δt * C) * ∑ l : κ, μ l * (midpointVec V0 V1 ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) := by
    have hterm : ∀ l : κ,
        (1 / 2 : ℝ) * (Φ1 l ⬝ᵥ Φ1 l - Φ0 l ⬝ᵥ Φ0 l) =
          -(δt * (ξ l ^ 2 + η)) * (midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) +
            (δt * μ l) * (midpointVec V0 V1 ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) := fun l ↦ by
      have hpol : (1 / 2 : ℝ) * (Φ1 l ⬝ᵥ Φ1 l - Φ0 l ⬝ᵥ Φ0 l) =
          midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ (Φ1 l - Φ0 l) := by
        simp only [dotProduct, midpointVec_apply, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpol, hCN l, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, dotProduct_comm (midpointVec (Φ0 l) (Φ1 l)) (midpointVec V0 V1)]
    have hCsum : (C / 2) * (∑ l : κ, Φ1 l ⬝ᵥ Φ1 l) - (C / 2) * (∑ l : κ, Φ0 l ⬝ᵥ Φ0 l) =
        C * ∑ l : κ, (1 / 2 : ℝ) * (Φ1 l ⬝ᵥ Φ1 l - Φ0 l ⬝ᵥ Φ0 l) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hCsum]; simp_rw [hterm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have htot : discreteMbodjeEnergy M K C U1 V1 Φ1 - discreteMbodjeEnergy M K C U0 V0 Φ0 =
      (discreteMechanicalEnergy M K U1 V1 - discreteMechanicalEnergy M K U0 V0) +
        ((C / 2) * (∑ l : κ, Φ1 l ⬝ᵥ Φ1 l) - (C / 2) * (∑ l : κ, Φ0 l ⬝ᵥ Φ0 l)) := by
    simp only [discreteMbodjeEnergy_def]; ring
  rw [htot, hmech, hdiff]; ring

/-- **Unconditional discrete energy decay** of the average-acceleration Newmark + Crank–Nicolson
Mbodje scheme for `δt ≥ 0`, `C ≥ 0`, `η ≥ 0`. -/
theorem discreteMbodjeEnergy_antitone {M K : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) {δt C η : ℝ}
    (hδt : 0 ≤ δt) (hC : 0 ≤ C) (hη : 0 ≤ η) (ξ μ : κ → ℝ)
    {U0 V0 A0 U1 V1 A1 : ι → ℝ} {Φ0 Φ1 : κ → ι → ℝ}
    (hV : V1 = (averageAccelerationScheme δt).velUpdate V0 A0 A1)
    (hU : U1 = (averageAccelerationScheme δt).displUpdate U0 V0 A0 A1)
    (hmid : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 +
      C • ∑ l : κ, μ l • midpointVec (Φ0 l) (Φ1 l) = 0)
    (hCN : ∀ l : κ,
      Φ1 l - Φ0 l =
        -(δt * (ξ l ^ 2 + η)) • midpointVec (Φ0 l) (Φ1 l) +
          (δt * μ l) • midpointVec V0 V1) :
    discreteMbodjeEnergy M K C U1 V1 Φ1 ≤ discreteMbodjeEnergy M K C U0 V0 Φ0 := by
  have hstep := discreteMbodjeEnergy_step_sub hM hK δt C η ξ μ hV hU hmid hCN
  have hsum_nn : 0 ≤ ∑ l : κ, (ξ l ^ 2 + η) *
      (midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (by nlinarith [sq_nonneg (ξ l)])
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hdiss : 0 ≤ (δt * C) * ∑ l : κ, (ξ l ^ 2 + η) *
      (midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) :=
    mul_nonneg (mul_nonneg hδt hC) hsum_nn
  linarith

/-- **Exact discrete energy conservation in the non-dissipative limit `C = 0`**. -/
theorem discreteMbodjeEnergy_conserved_of_damping_zero {M K : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (δt η : ℝ) (ξ μ : κ → ℝ)
    {U0 V0 A0 U1 V1 A1 : ι → ℝ} {Φ0 Φ1 : κ → ι → ℝ}
    (hV : V1 = (averageAccelerationScheme δt).velUpdate V0 A0 A1)
    (hU : U1 = (averageAccelerationScheme δt).displUpdate U0 V0 A0 A1)
    (hmid : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 = 0)
    (hCN : ∀ l : κ,
      Φ1 l - Φ0 l =
        -(δt * (ξ l ^ 2 + η)) • midpointVec (Φ0 l) (Φ1 l) +
          (δt * μ l) • midpointVec V0 V1) :
    discreteMbodjeEnergy M K 0 U1 V1 Φ1 = discreteMbodjeEnergy M K 0 U0 V0 Φ0 := by
  have hmid' : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 +
      (0 : ℝ) • ∑ l : κ, μ l • midpointVec (Φ0 l) (Φ1 l) = 0 := by simpa using hmid
  have hstep := discreteMbodjeEnergy_step_sub hM hK δt 0 η ξ μ hV hU hmid' hCN
  simp only [mul_zero, neg_zero, zero_mul] at hstep; linarith

/-- **Exact mechanical energy conservation when the coupling weights vanish (`μ = 0`)**. -/
theorem discreteMbodjeEnergy_conserved_of_weight_zero {M K : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (δt : ℝ)
    {U0 V0 A0 U1 V1 A1 : ι → ℝ}
    (hV : V1 = (averageAccelerationScheme δt).velUpdate V0 A0 A1)
    (hU : U1 = (averageAccelerationScheme δt).displUpdate U0 V0 A0 A1)
    (hmid : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 = 0) :
    discreteMechanicalEnergy M K U1 V1 = discreteMechanicalEnergy M K U0 V0 := by
  have hmid' : M *ᵥ midpointVec A0 A1 + K *ᵥ midpointVec U0 U1 + (0 : ι → ℝ) = 0 := by
    simpa using hmid
  have hstep := mechanicalEnergy_step_of_midpoint_balance hM hK δt hV hU hmid'
  simp only [dotProduct_zero, mul_zero] at hstep; linarith

/-- Exact augmented damping scalar `c_augm = δt C ∑_ℓ (2 μ_ℓ² / (2 + δt (ξ_ℓ² + η)))`
(using `μ_ℓ²`, correcting the printed `μ̃_ℓ²` typo in line 922 of the source). -/
noncomputable def mbodjeAugmScalar (δt C η : ℝ) (ξ μ : κ → ℝ) : ℝ :=
  δt * C * ∑ l : κ, (2 * μ l ^ 2) / (2 + δt * (ξ l ^ 2 + η))

theorem mbodjeAugmScalar_def (δt C η : ℝ) (ξ μ : κ → ℝ) :
    mbodjeAugmScalar δt C η ξ μ =
      δt * C * ∑ l : κ, (2 * μ l ^ 2) / (2 + δt * (ξ l ^ 2 + η)) := rfl

/-- Nonnegativity of `mbodjeAugmScalar` for `δt, C, η ≥ 0`. -/
theorem mbodjeAugmScalar_nonneg {δt C η : ℝ} (hδt : 0 ≤ δt) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (ξ μ : κ → ℝ) : 0 ≤ mbodjeAugmScalar δt C η ξ μ := by
  rw [mbodjeAugmScalar_def]
  refine mul_nonneg (mul_nonneg hδt hC) (Finset.sum_nonneg fun l _ ↦ ?_)
  have hden : 0 < 2 + δt * (ξ l ^ 2 + η) := by nlinarith [sq_nonneg (ξ l)]
  positivity

omit [Fintype ι] in
/-- Exact effective linear-system matrix `M + ((γ̃ δt) / 2) c_augm I + β̃ δt² K` for the
eliminated Newmark–Mbodje acceleration update `\eqref{ExplicitWay}`$_1$. -/
noncomputable def mbodjeEffectiveMatrix [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β γ δt C η : ℝ) (ξ μ : κ → ℝ) : Matrix ι ι ℝ :=
  M + (((γ * δt) / 2) * mbodjeAugmScalar δt C η ξ μ) • (1 : Matrix ι ι ℝ) + (β * δt ^ 2) • K

omit [Fintype ι] in
theorem mbodjeEffectiveMatrix_def [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β γ δt C η : ℝ) (ξ μ : κ → ℝ) :
    mbodjeEffectiveMatrix M K β γ δt C η ξ μ =
      M + (((γ * δt) / 2) * mbodjeAugmScalar δt C η ξ μ) • (1 : Matrix ι ι ℝ) +
        (β * δt ^ 2) • K := rfl

/-- **Exact algebraic elimination into `\eqref{ExplicitWay}`$_1$**: combining the Newmark update
`\eqref{702}`–`\eqref{703}`, the momentum balance `\eqref{ConservNumerical}`$_1$, and the
Crank–Nicolson update `\eqref{ConservNumerical}`$_2$ yields the eliminated linear system for
`Ü^{n+1}` with effective matrix `mbodjeEffectiveMatrix`. -/
theorem mbodje_explicit_step_equiv [DecidableEq ι]
    (M K : Matrix ι ι ℝ) (β γ δt C η : ℝ) (ξ μ : κ → ℝ)
    (hden : ∀ l : κ, 2 + δt * (ξ l ^ 2 + η) ≠ 0)
    {U0 V0 A0 V1 A1 : ι → ℝ} {Φ0 Φ1 : κ → ι → ℝ}
    (hV : V1 = V0 + ((1 - γ) * δt) • A0 + (γ * δt) • A1)
    (hCN : ∀ l : κ,
      Φ1 l - Φ0 l =
        -(δt * (ξ l ^ 2 + η)) • midpointVec (Φ0 l) (Φ1 l) +
          (δt * μ l) • midpointVec V0 V1) :
    (M + (β * δt ^ 2) • K) *ᵥ A1 + C • ∑ l : κ, μ l • Φ1 l =
      -(K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0)) ↔
    mbodjeEffectiveMatrix M K β γ δt C η ξ μ *ᵥ A1 =
      -(C • ∑ l : κ,
          (((2 - δt * (ξ l ^ 2 + η)) / (2 + δt * (ξ l ^ 2 + η))) * μ l) • Φ0 l) -
        mbodjeAugmScalar δt C η ξ μ • (V0 + (((1 - γ) / 2) * δt) • A0) -
        K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0) := by
  have hΦ : ∀ l : κ,
      Φ1 l = ((2 - δt * (ξ l ^ 2 + η)) / (2 + δt * (ξ l ^ 2 + η))) • Φ0 l +
        ((2 * δt * μ l) / (2 + δt * (ξ l ^ 2 + η))) • midpointVec V0 V1 := fun l ↦
    (mbodje_cn_explicit_update δt (ξ l) η (μ l) (hden l) (Φ0 l) (Φ1 l) V0 V1).mp (hCN l)
  have hmidV : midpointVec V0 V1 = V0 + (((1 - γ) / 2) * δt) • A0 + ((γ * δt) / 2) • A1 := by
    ext i; have hi := congr_fun hV i
    simp only [midpointVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi]; ring
  have hsum : C • ∑ l : κ, μ l • Φ1 l =
      C • ∑ l : κ, (((2 - δt * (ξ l ^ 2 + η)) / (2 + δt * (ξ l ^ 2 + η))) * μ l) • Φ0 l +
        mbodjeAugmScalar δt C η ξ μ • midpointVec V0 V1 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mbodjeAugmScalar_def]
    simp_rw [hΦ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hlhs : mbodjeEffectiveMatrix M K β γ δt C η ξ μ *ᵥ A1 =
      (M + (β * δt ^ 2) • K) *ᵥ A1 + (((γ * δt) / 2) * mbodjeAugmScalar δt C η ξ μ) • A1 := by
    ext i
    simp only [mbodjeEffectiveMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, hmidV, smul_add, smul_smul, hlhs]
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

omit [Fintype ι] in
/-- **Strict positive definiteness of `mbodjeEffectiveMatrix`** for positive definite `M`,
positive semidefinite `K`, and nonnegative `β, γ, δt, C, η`. -/
theorem mbodjeEffectiveMatrix_posDef [DecidableEq ι]
    {M K : Matrix ι ι ℝ} {β γ δt C η : ℝ} (ξ μ : κ → ℝ)
    (hM : M.PosDef) (hK : K.PosSemidef)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδt : 0 ≤ δt) (hC : 0 ≤ C) (hη : 0 ≤ η) :
    (mbodjeEffectiveMatrix M K β γ δt C η ξ μ).PosDef := by
  rw [mbodjeEffectiveMatrix_def]
  have hc1 : 0 ≤ ((γ * δt) / 2) * mbodjeAugmScalar δt C η ξ μ :=
    mul_nonneg (by positivity) (mbodjeAugmScalar_nonneg hδt hC hη ξ μ)
  have hc2 : 0 ≤ β * δt ^ 2 := by positivity
  exact (hM.add_posSemidef (Matrix.PosDef.one.posSemidef.smul hc1)).add_posSemidef (hK.smul hc2)

/-- Invertibility (unique solvability of every Newmark–Mbodje step) of `mbodjeEffectiveMatrix`. -/
theorem mbodjeEffectiveMatrix_isUnit [DecidableEq ι]
    {M K : Matrix ι ι ℝ} {β γ δt C η : ℝ} (ξ μ : κ → ℝ)
    (hM : M.PosDef) (hK : K.PosSemidef)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδt : 0 ≤ δt) (hC : 0 ≤ C) (hη : 0 ≤ η) :
    IsUnit (mbodjeEffectiveMatrix M K β γ δt C η ξ μ) :=
  (mbodjeEffectiveMatrix_posDef ξ μ hM hK hβ hγ hδt hC hη).isUnit

end MbodjeScheme

section MbodjeCounterexample

/-- **Refutation of the literal printed `\eqref{ener_Mbodje}` identity**:
with the extraneous `μ_ℓ` factor in `E_Δ^{Mbodje}` (line 939) and missing `δt` on the RHS
(line 956), the printed identity fails on an exact 1-DOF average-acceleration
Newmark–Crank–Nicolson step satisfying all standing Mbodje parameter relations
(`α = 3/4 ∈ (0, 1)`, `C = sin(απ)/π`, `ξ₁ = 16 > 0`, `μ₁ = ξ₁^{(2α-1)/2} = 2`, `δt = 2`,
`η = 0`). -/
theorem literal_ener_Mbodje_counterexample :
    ∃ (α δt C η : ℝ) (ξ μ : Fin 1 → ℝ)
      (U0 V0 A0 U1 V1 A1 : Fin 1 → ℝ) (Φ0 Φ1 : Fin 1 → Fin 1 → ℝ),
      0 < α ∧ α < 1 ∧ 0 < δt ∧ C = Real.sin (α * Real.pi) / Real.pi ∧ 0 < C ∧ 0 ≤ η ∧
      (∀ l : Fin 1, 0 < ξ l ∧ μ l = (ξ l) ^ ((2 * α - 1) / 2)) ∧
      V1 = (averageAccelerationScheme δt).velUpdate V0 A0 A1 ∧
      U1 = (averageAccelerationScheme δt).displUpdate U0 V0 A0 A1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ midpointVec A0 A1 +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ midpointVec U0 U1 +
        C • ∑ l : Fin 1, μ l • midpointVec (Φ0 l) (Φ1 l) = 0 ∧
      (∀ l : Fin 1,
        Φ1 l - Φ0 l =
          -(δt * (ξ l ^ 2 + η)) • midpointVec (Φ0 l) (Φ1 l) +
            (δt * μ l) • midpointVec V0 V1) ∧
      (discreteMechanicalEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 U1 V1 +
          (C / 2) * ∑ l : Fin 1, μ l * (Φ1 l ⬝ᵥ Φ1 l)) -
        (discreteMechanicalEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 U0 V0 +
          (C / 2) * ∑ l : Fin 1, μ l * (Φ0 l ⬝ᵥ Φ0 l)) ≠
      -C * ∑ l : Fin 1, (ξ l ^ 2 + η) *
        (midpointVec (Φ0 l) (Φ1 l) ⬝ᵥ midpointVec (Φ0 l) (Φ1 l)) := by
  let C : ℝ := Real.sin ((3 / 4 : ℝ) * Real.pi) / Real.pi
  have hC : 0 < C := by
    apply div_pos _ Real.pi_pos
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h16 : (16 : ℝ) ^ ((2 * (3 / 4 : ℝ) - 1) / 2) = 2 := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [hpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨3 / 4, 2, C, 0, fun _ ↦ 16, fun _ ↦ 2,
    fun _ ↦ -257 - 2 * C, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ -2 * C, fun _ ↦ 257, fun _ ↦ 257,
    fun _ _ ↦ 0, fun _ _ ↦ 2,
    by norm_num, by norm_num, by norm_num, rfl, hC, by norm_num,
    fun _ ↦ ⟨by norm_num, h16.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp [GeneralizedAlphaScheme.velUpdate_apply, averageAccelerationScheme_gamma,
      averageAccelerationScheme_dt]
  · ext i; simp [GeneralizedAlphaScheme.displUpdate_apply, averageAccelerationScheme_beta,
      averageAccelerationScheme_dt]; ring
  · ext i; simp [midpointVec_apply]; ring
  · intro l; ext i; simp [midpointVec_apply]; norm_num
  · simp [discreteMechanicalEnergy_apply, midpointVec_apply, dotProduct]
    linarith

/-- **Refutation of the literal printed `\eqref{ExplicitWay}` system
(`AKSO-RAO-NAKRA-2023.tex`, lines 891–922)**: on a genuine 1-DOF average-acceleration
Newmark–Crank–Nicolson step satisfying all standing Mbodje assumptions (`M = K = I₁`,
`α = 1/2`, `C = sin(απ)/π = π⁻¹`, `β = 1/4`, `γ = 1/2`, `δt = 1`, `ξ = 1`, `η = 0`,
`μ = ξ^{(2α-1)/2} = 1`) with `A0 ≠ 0` and `A1 ≠ 0` satisfying `\eqref{702}` and
`\eqref{ConservNumerical}`:
1. the literal `\eqref{ExplicitWay}` equation (using `μ̃_ℓ²` in `C_{augm}` at line 922, missing
   `/ 2` in `γ̃ δt C_{augm}` at line 895, and missing `/ 2` in `(1 - γ̃) δt A0` at lines 905–906)
   fails;
2. even after fixing `μ̃_ℓ²` to `μ_ℓ²` and `(1 - γ̃) δt` to `((1 - γ̃) / 2) δt`, omitting `/ 2` on
   `γ̃ δt` (line 895) fails;
3. even after fixing `μ̃_ℓ²` to `μ_ℓ²` and `γ̃ δt` to `(γ̃ δt) / 2`, omitting `/ 2` on `(1 - γ̃) δt`
   (lines 905–906) fails;
4. even after restoring both `/ 2` factors, using `μ̃_ℓ²` instead of `μ_ℓ²` in `C_{augm}`
   (line 922) fails. -/
theorem literal_ExplicitWay_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    let δt : ℝ := 1
    let C : ℝ := Real.sin (α * Real.pi) / Real.pi
    let η : ℝ := 0
    let ξ : Fin 1 → ℝ := fun _ ↦ 1
    let μ : Fin 1 → ℝ := fun l ↦ (ξ l) ^ ((2 * α - 1) / 2)
    let μTilde : Fin 1 → ℝ := fun l ↦
      ((2 - δt * (ξ l ^ 2 + η)) / (2 + δt * (ξ l ^ 2 + η))) * μ l
    let cLit : ℝ := δt * C * ∑ l : Fin 1, (2 * μTilde l ^ 2) / (2 + δt * (ξ l ^ 2 + η))
    let cFix : ℝ := mbodjeAugmScalar δt C η ξ μ
    ∃ (U0 V0 A0 V1 A1 : Fin 1 → ℝ) (Φ0 Φ1 : Fin 1 → Fin 1 → ℝ),
      A0 ≠ 0 ∧ A1 ≠ 0 ∧
      V1 = V0 + ((1 - γ) * δt) • A0 + (γ * δt) • A1 ∧
      (M + (β * δt ^ 2) • K) *ᵥ A1 + C • ∑ l : Fin 1, μ l • Φ1 l =
        -(K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0)) ∧
      (∀ l : Fin 1,
        Φ1 l - Φ0 l =
          -(δt * (ξ l ^ 2 + η)) • midpointVec (Φ0 l) (Φ1 l) +
            (δt * μ l) • midpointVec V0 V1) ∧
      ((M + (γ * δt * cLit) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (β * δt ^ 2) • K) *ᵥ A1 ≠
        -(C • ∑ l : Fin 1, μTilde l • Φ0 l) -
          cLit • (V0 + ((1 - γ) * δt) • A0) -
          K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0)) ∧
      ((M + (γ * δt * cFix) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (β * δt ^ 2) • K) *ᵥ A1 ≠
        -(C • ∑ l : Fin 1, μTilde l • Φ0 l) -
          cFix • (V0 + (((1 - γ) / 2) * δt) • A0) -
          K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0)) ∧
      ((M + (((γ * δt) / 2) * cFix) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (β * δt ^ 2) • K) *ᵥ A1 ≠
        -(C • ∑ l : Fin 1, μTilde l • Φ0 l) -
          cFix • (V0 + ((1 - γ) * δt) • A0) -
          K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0)) ∧
      ((M + (((γ * δt) / 2) * cLit) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (β * δt ^ 2) • K) *ᵥ A1 ≠
        -(C • ∑ l : Fin 1, μTilde l • Φ0 l) -
          cLit • (V0 + (((1 - γ) / 2) * δt) • A0) -
          K *ᵥ (U0 + δt • V0 + ((1 / 2 - β) * δt ^ 2) • A0)) := by
  intro M K α β γ δt C η ξ μ μTilde cLit cFix
  have hC : 0 < C := by
    change 0 < Real.sin ((1 / 2 : ℝ) * Real.pi) / Real.pi
    rw [one_div_mul_eq_div, Real.sin_pi_div_two]
    exact div_pos one_pos Real.pi_pos
  have hμ : ∀ l : Fin 1, μ l = 1 := by
    intro l
    change (1 : ℝ) ^ ((2 * (1 / 2 : ℝ) - 1) / 2) = 1
    norm_num
  refine ⟨fun _ ↦ -18 - 4 * C, fun _ ↦ 0, fun _ ↦ 12, fun _ ↦ 12, fun _ ↦ 12,
    fun _ _ ↦ 0, fun _ _ ↦ 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · intro h; have h0 := congr_fun h 0; norm_num at h0
  · ext i; simp [γ, δt]; norm_num
  · ext i; simp [M, K, β, δt, hμ, Matrix.add_mulVec, Matrix.smul_mulVec]; ring
  · intro l; ext i; simp [δt, ξ, η, hμ, midpointVec_apply]; norm_num
  · intro h
    have h0 := congr_fun h 0
    simp [M, K, β, γ, δt, η, ξ, μTilde, cLit, hμ, Matrix.add_mulVec, Matrix.smul_mulVec] at h0
    linarith
  · intro h
    have h0 := congr_fun h 0
    simp [M, K, β, γ, δt, η, ξ, μTilde, cFix, mbodjeAugmScalar_def, hμ,
      Matrix.add_mulVec, Matrix.smul_mulVec] at h0
    linarith
  · intro h
    have h0 := congr_fun h 0
    simp [M, K, β, γ, δt, η, ξ, μTilde, cFix, mbodjeAugmScalar_def, hμ,
      Matrix.add_mulVec, Matrix.smul_mulVec] at h0
    linarith
  · intro h
    have h0 := congr_fun h 0
    simp [M, K, β, γ, δt, η, ξ, μTilde, cLit, hμ, Matrix.add_mulVec, Matrix.smul_mulVec] at h0
    linarith

end MbodjeCounterexample

end Papers.arxiv_2405_18619
