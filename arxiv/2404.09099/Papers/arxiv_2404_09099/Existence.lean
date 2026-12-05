module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuo Aoki, Vincent Giovangigli, François
   Golse, Shingo Kosuge, "The Physisorbate-Layer Problem Arising in Kinetic Theory of
   Gas-Surface Interaction", arXiv:2404.09099v1, https://arxiv.org/abs/2404.09099v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09099.Monotonicity
public import Papers.arxiv_2404_09099.Uniqueness

import all Papers.arxiv_2404_09099.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Existence, Uniqueness, and Far-Field Limits for (HS-2) and (HS-3) (Theorem 1)

This module proves Theorem 1 (`thm-exist`, Section 3.1 and Sections 3.3.5–3.3.6 of Aoki,
Giovangigli, Golse, and Kosuge, arXiv:2404.09099):

1. Complete existence, uniqueness, and far-field limits for the energy-coordinate half-space
   problem (HS-3) (`thm_exist_HS3`).
2. Reconstruction of the velocity-space solution `FLim` in `(ζ, c_z)` coordinates and verification
   of its measurability, Maxwellian bounds, density identity, and (HS-3) solution property.
3. Far-field convergence as `ζ → +∞` at fixed velocity `c_z < 0` (`tendsto_FLim_atTop_neg`) and
   `c_z > 0` (`tendsto_FLim_atTop_pos`) under continuity of `F_∞` on `(-∞, 0)`, via a `δ`-cutoff
   continuity argument for the turning-point transport integral.
4. Main Theorem 1 (`thm_exist`) and a counterexample (`counterexample_thm_exist_discontinuous`)
   showing that continuity of `F_∞` on `(-∞, 0)` cannot be omitted for the fixed-`c_z` far-field
   boundary condition (23d).
-/

public section

namespace Papers.arxiv_2404_09099

open MeasureTheory Set Filter Topology Real

/-! ### Private utility helpers -/

private lemma toEnergyPlus_eq (P : Potential) (F : ℝ → ℝ → ℝ) (ζ ε : ℝ) :
    toEnergyPlus P F ζ ε = F ζ (Real.sqrt (2 * (ε - P.W ζ))) := rfl

private lemma toEnergyMinus_eq (P : Potential) (F : ℝ → ℝ → ℝ) (ζ ε : ℝ) :
    toEnergyMinus P F ζ ε = F ζ (-Real.sqrt (2 * (ε - P.W ζ))) := rfl

private lemma fromEnergy_eq (P : Potential) (Fp Fm : ℝ → ℝ → ℝ) (ζ cz : ℝ) :
    fromEnergy P Fp Fm ζ cz =
      if 0 ≤ cz then Fp ζ (cz ^ 2 / 2 + P.W ζ) else Fm ζ (cz ^ 2 / 2 + P.W ζ) := rfl

private lemma measurable_W_indicator (P : Potential) :
    Measurable (fun ζ => if 0 < ζ then P.W ζ else 0) := by
  classical
  have h1 : (fun ζ => if 0 < ζ then P.W ζ else 0) = (Ioi (0 : ℝ)).indicator P.W := by
    ext ζ; simp [Set.indicator]
  rw [h1]
  refine measurable_of_isOpen fun U hU => ?_
  rw [show (Ioi (0 : ℝ)).indicator P.W ⁻¹' U =
      (Ioi (0 : ℝ) ∩ P.W ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Ioi (0 : ℝ))ᶜ else ∅) by
    ext x; by_cases hx : (0 : ℝ) < x <;> simp [Set.indicator, hx, not_lt.mp]]
  refine (P.continuousOn_W.isOpen_inter_preimage isOpen_Ioi hU).measurableSet.union ?_
  split_ifs
  · exact isOpen_Ioi.measurableSet.compl
  · exact MeasurableSet.empty

private lemma integrable_maxwellian1D : Integrable maxwellian1D := by
  rw [show maxwellian1D = fun cz => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * cz ^ 2)
    by ext cz; rw [maxwellian1D_def]; ring_nf]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private lemma energy_bound_of_eqMaxwellian_bound {P : Potential} {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hbdd : ∀ ζ > 0, ∀ cz, |F ζ cz| ≤ C * eqMaxwellian P ζ cz) :
    ∀ ζ > 0, ∀ ε > P.W ζ,
      |toEnergyPlus P F ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |toEnergyMinus P F ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) := by
  intro ζ hζ ε hε
  have hsq : Real.sqrt (2 * (ε - P.W ζ)) ^ 2 / 2 + P.W ζ = ε := by
    rw [Real.sq_sqrt (by linarith)]; ring
  refine ⟨?_, ?_⟩
  · have h := hbdd ζ hζ (Real.sqrt (2 * (ε - P.W ζ)))
    rw [eqMaxwellian_eq_exp_energy, hsq] at h
    rw [toEnergyPlus_eq]; linarith [mul_assoc C (Real.sqrt (2 * Real.pi))⁻¹ (Real.exp (-ε))]
  · have h := hbdd ζ hζ (-Real.sqrt (2 * (ε - P.W ζ)))
    rw [eqMaxwellian_eq_exp_energy, neg_sq, hsq] at h
    rw [toEnergyMinus_eq]; linarith [mul_assoc C (Real.sqrt (2 * Real.pi))⁻¹ (Real.exp (-ε))]

private lemma nLim_mul_energyMaxwellian_le (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A : ℝ} (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (s ε : ℝ) :
    nLim P R Finf s * energyMaxwellian P s ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  have hn := nLim_le_bound P R hFinf_meas hA hFinf s
  refine (mul_le_mul_of_nonneg_right hn (energyMaxwellian_pos P s ε).le).trans_eq ?_
  rw [energyMaxwellian_def]
  have hexp : Real.exp (-P.W s) * Real.exp (-ε + P.W s) = Real.exp (-ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc A * Real.exp (-P.W s) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε + P.W s))
      = A * (Real.exp (-P.W s) * Real.exp (-ε + P.W s)) * (Real.sqrt (2 * Real.pi))⁻¹ := by ring
    _ = A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by rw [hexp, div_eq_mul_inv]

private lemma Finf_energy_bound_of_cz_bound {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf : ∀ cz < 0, 0 ≤ Finf cz ∧
      Finf cz ≤ (A / Real.sqrt (2 * Real.pi)) * Real.exp (-cz ^ 2 / 2)) :
    ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by
  intro ε hε
  have hneg : -Real.sqrt (2 * ε) < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨h1, h2⟩ := hFinf (-Real.sqrt (2 * ε)) hneg
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [neg_sq, Real.sq_sqrt (by linarith)]
  have hrew : -(2 * ε) / 2 = -ε := by ring
  rw [hrew]; ring

/-! ### 1. Complete (HS-3) Existence, Uniqueness, and Far-Field Limits -/

/-- Complete existence, uniqueness, Maxwellian bounds, and far-field limits for the transformed
half-space problem (HS-3) (Sections 3.3.5–3.3.6). -/
theorem thm_exist_HS3 (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 < A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    IsSolutionHS3 P R Finf (FplusLim P R Finf) (FminusLim P R Finf) (nLim P R Finf) ∧
    (∀ ζ ε, 0 ≤ FplusLim P R Finf ζ ε ∧
      FplusLim P R Finf ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) ∧
    (∀ ζ ε, 0 ≤ FminusLim P R Finf ζ ε ∧
      FminusLim P R Finf ζ ε ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) ∧
    (∀ {Fp' Fm' : ℝ → ℝ → ℝ} {n' : ℝ → ℝ},
      IsSolutionHS3 P R Finf Fp' Fm' n' →
      (∃ C', ∀ ζ > 0, ∀ ε > P.W ζ,
        |Fp' ζ ε| ≤ C' * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
        |Fm' ζ ε| ≤ C' * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε)) →
      (∀ ζ > 0, n' ζ = nLim P R Finf ζ) ∧
      (∀ ε > P.WMin, ε ≠ 0 → ∀ ζ, P.ζa ε ≤ ζ → (ε < 0 → ζ ≤ P.ζb ε) →
        Fp' ζ ε = FplusLim P R Finf ζ ε ∧ Fm' ζ ε = FminusLim P R Finf ζ ε)) ∧
    (∀ ε > 0, Tendsto (fun ζ => FminusLim P R Finf ζ ε) atTop
      (𝓝 (Finf (-Real.sqrt (2 * ε))))) ∧
    (∀ ε > 0, Tendsto (fun ζ => FplusLim P R Finf ζ ε) atTop
      (𝓝 ((θInf P R (P.ζa ε) ε) ^ 2 * Finf (-Real.sqrt (2 * ε)) +
        ∫ s in Ioi (P.ζa ε),
          μ P R s ε * (θInf P R s ε + θInf P R (P.ζa ε) ε * θ P R (P.ζa ε) s ε) *
            nLim P R Finf s * energyMaxwellian P s ε))) := by
  have hsol := isSolutionHS3_lim P R hFinf_meas hA.le hFinf
  have hbdd_lim : ∃ C, ∀ ζ > 0, ∀ ε > P.W ζ,
      |FplusLim P R Finf ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |FminusLim P R Finf ζ ε| ≤ C * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) := by
    refine ⟨A, fun ζ _ ε _ => ?_⟩
    rw [abs_of_nonneg (FplusLim_nonneg P R hFinf_meas hA.le hFinf ζ ε),
      abs_of_nonneg (FminusLim_nonneg P R hFinf_meas hA.le hFinf ζ ε)]
    have heq : A * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) =
        A * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by ring
    rw [heq]
    exact ⟨FplusLim_le_bound P R hFinf_meas hA.le hFinf ζ ε,
      FminusLim_le_bound P R hFinf_meas hA.le hFinf ζ ε⟩
  refine ⟨hsol,
    fun ζ ε => ⟨FplusLim_nonneg P R hFinf_meas hA.le hFinf ζ ε,
      FplusLim_le_bound P R hFinf_meas hA.le hFinf ζ ε⟩,
    fun ζ ε => ⟨FminusLim_nonneg P R hFinf_meas hA.le hFinf ζ ε,
      FminusLim_le_bound P R hFinf_meas hA.le hFinf ζ ε⟩,
    fun hsol' hbdd' => lem_unique_hs3 P R hsol' hsol hbdd' hbdd_lim,
    fun _ hε => tendsto_FminusLim_atTop P R hFinf_meas hA.le hFinf hε,
    fun _ hε => tendsto_FplusLim_atTop P R hFinf_meas hA.le hFinf hε⟩

/-! ### 2. Reconstructed `(ζ, c_z)` Solution `FLim` -/

/-- Reconstructed solution `F(ζ, c_z)` of (HS-2) obtained from the monotone limits
`(FplusLim, FminusLim)` via `ε = c_z² / 2 + W(ζ)` for `ζ > 0` (and `0` for `ζ ≤ 0`). -/
noncomputable def FLim (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ cz : ℝ) : ℝ :=
  if 0 < ζ then fromEnergy P (FplusLim P R Finf) (FminusLim P R Finf) ζ cz else 0

lemma FLim_def (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) (ζ cz : ℝ) :
    FLim P R Finf ζ cz =
      if 0 < ζ then fromEnergy P (FplusLim P R Finf) (FminusLim P R Finf) ζ cz else 0 := by
  rw [FLim]

/-- Joint measurability of `FLim` on `ℝ × ℝ`. -/
lemma measurable_FLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    (hFinf_meas : Measurable Finf) :
    Measurable (Function.uncurry (FLim P R Finf)) := by
  let Wind : ℝ → ℝ := fun ζ => if 0 < ζ then P.W ζ else 0
  have hWind : Measurable Wind := measurable_W_indicator P
  have henergy : Measurable (fun p : ℝ × ℝ => (p.1, p.2 ^ 2 / 2 + Wind p.1)) :=
    measurable_fst.prodMk
      (((measurable_snd.pow_const 2).div_const 2).add (hWind.comp measurable_fst))
  have hrew : Function.uncurry (FLim P R Finf) = fun p : ℝ × ℝ =>
      if 0 < p.1 then
        if 0 ≤ p.2 then Function.uncurry (FplusLim P R Finf) (p.1, p.2 ^ 2 / 2 + Wind p.1)
        else Function.uncurry (FminusLim P R Finf) (p.1, p.2 ^ 2 / 2 + Wind p.1)
      else 0 := by
    ext ⟨ζ, cz⟩
    simp only [Function.uncurry, FLim_def, fromEnergy_eq, Wind]
    split_ifs <;> rfl
  rw [hrew]
  refine Measurable.ite (isOpen_lt continuous_const continuous_fst).measurableSet ?_
    measurable_const
  exact Measurable.ite (isClosed_le continuous_const continuous_snd).measurableSet
    ((measurable_FplusLim P R hFinf_meas).comp henergy)
    ((measurable_FminusLim P R hFinf_meas).comp henergy)

/-- Non-negativity of `FLim`. -/
lemma FLim_nonneg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (ζ cz : ℝ) :
    0 ≤ FLim P R Finf ζ cz := by
  rw [FLim_def]
  split_ifs with hζ
  · rw [fromEnergy_eq]
    split_ifs
    · exact FplusLim_nonneg P R hFinf_meas hA hFinf ζ _
    · exact FminusLim_nonneg P R hFinf_meas hA hFinf ζ _
  · exact le_rfl

/-- Maxwellian upper bound `FLim ζ cz ≤ A * eqMaxwellian P ζ cz` for `ζ > 0`. -/
lemma FLim_le_bound (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {ζ : ℝ} (hζ : 0 < ζ) (cz : ℝ) :
    FLim P R Finf ζ cz ≤ A * eqMaxwellian P ζ cz := by
  rw [FLim_def, ite_eq_left_iff.mpr (fun h => absurd hζ h), fromEnergy_eq,
    eqMaxwellian_eq_exp_energy]
  have heq : A * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(cz ^ 2 / 2 + P.W ζ))) =
      A * Real.exp (-(cz ^ 2 / 2 + P.W ζ)) / Real.sqrt (2 * Real.pi) := by ring
  rw [heq]
  split_ifs
  · exact FplusLim_le_bound P R hFinf_meas hA hFinf ζ _
  · exact FminusLim_le_bound P R hFinf_meas hA hFinf ζ _

/-- Outgoing energy recovery `toEnergyPlus P (FLim P R Finf) ζ ε = FplusLim P R Finf ζ ε`
for `ζ > 0` and `W(ζ) ≤ ε`. -/
lemma toEnergyPlus_FLim (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) {ζ ε : ℝ}
    (hζ : 0 < ζ) (hW : P.W ζ ≤ ε) :
    toEnergyPlus P (FLim P R Finf) ζ ε = FplusLim P R Finf ζ ε := by
  rw [toEnergyPlus_eq, FLim_def, ite_eq_left_iff.mpr (fun h => absurd hζ h)]
  exact toEnergyPlus_fromEnergy P (FplusLim P R Finf) (FminusLim P R Finf) hW

/-- Incoming energy recovery `toEnergyMinus P (FLim P R Finf) ζ ε = FminusLim P R Finf ζ ε`
for `ζ > 0` and `W(ζ) < ε`. -/
lemma toEnergyMinus_FLim (P : Potential) (R : RelaxationTime) (Finf : ℝ → ℝ) {ζ ε : ℝ}
    (hζ : 0 < ζ) (hW : P.W ζ < ε) :
    toEnergyMinus P (FLim P R Finf) ζ ε = FminusLim P R Finf ζ ε := by
  rw [toEnergyMinus_eq, FLim_def, ite_eq_left_iff.mpr (fun h => absurd hζ h)]
  exact toEnergyMinus_fromEnergy P (FplusLim P R Finf) (FminusLim P R Finf) hW

/-- Incoming energy recovery at turning points `W(ζ) = ε` (`ε > W_min`, `ε ≠ 0`) using
turning-point continuity `F_+ = F_-` at `ζ_a(ε)` and `ζ_b(ε)`. -/
lemma toEnergyMinus_FLim_of_W_eq (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {ζ ε : ℝ} (hζ : 0 < ζ) (hW : P.W ζ = ε) (hε_lo : P.WMin < ε) (hε_ne : ε ≠ 0) :
    toEnergyMinus P (FLim P R Finf) ζ ε = FminusLim P R Finf ζ ε := by
  have hsol := isSolutionHS3_lim P R hFinf_meas hA hFinf
  have h0 : -Real.sqrt (2 * (ε - P.W ζ)) = 0 := by
    rw [hW, sub_self, mul_zero, Real.sqrt_zero, neg_zero]
  rw [toEnergyMinus_eq, h0, FLim_def, ite_eq_left_iff.mpr (fun h => absurd hζ h), fromEnergy_eq]
  simp only [le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_add, hW]
  rcases le_total ζ P.ζMin with hle | hge
  · have hza : P.ζa ε = ζ := P.ζa_eq_of_W_eq ⟨hζ, hle⟩ hW
    rw [← hza]
    exact hsol.bc_ζa ε hε_lo hε_ne
  · have hε_hi : ε < 0 := hW ▸ P.W_neg_of_ge_ζMin hge
    have hzb : P.ζb ε = ζ := P.ζb_eq_of_W_eq hge hW
    rw [← hzb]
    exact (hsol.bc_ζb ε hε_lo hε_hi).symm

private lemma toEnergyMinus_FLim_of_W_le (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ}
    {A : ℝ} (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {ζ ε : ℝ} (hζ : 0 < ζ) (hW : P.W ζ ≤ ε) (hε_lo : P.WMin < ε) (hε_ne : ε ≠ 0) :
    toEnergyMinus P (FLim P R Finf) ζ ε = FminusLim P R Finf ζ ε := by
  rcases lt_or_eq_of_le hW with hlt | heq
  · exact toEnergyMinus_FLim P R Finf hζ hlt
  · exact toEnergyMinus_FLim_of_W_eq P R hFinf_meas hA hFinf hζ heq hε_lo hε_ne

private lemma W_le_of_char_bounds (P : Potential) {ε ζ : ℝ} (hε : P.WMin < ε) (hε0 : ε ≠ 0)
    (hζa : P.ζa ε ≤ ζ) (hζb : ε < 0 → ζ ≤ P.ζb ε) :
    0 < ζ ∧ P.W ζ ≤ ε := by
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (P.ζa_pos hε.le) hζa
  refine ⟨hζ_pos, ?_⟩
  rcases le_total ζ P.ζMin with hle | hge
  · have h := P.strictAntiOn_left.antitoneOn (P.ζa_mem hε.le) ⟨hζ_pos, hle⟩ hζa
    rwa [P.W_ζa hε.le] at h
  · rcases lt_or_gt_of_ne hε0 with hneg | hpos
    · have h := P.strictMonoOn_right.monotoneOn hge (P.ζb_mem hε.le hneg) (hζb hneg)
      rwa [P.W_ζb hε.le hneg] at h
    · exact (lt_trans (P.W_neg_of_ge_ζMin hge) hpos).le

/-- Number density identity `∫ c_z, FLim ζ c_z = nLim ζ` for every `ζ > 0`. -/
lemma integral_FLim_eq_nLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∫ cz : ℝ, FLim P R Finf ζ cz = nLim P R Finf ζ := by
  have hint : Integrable (fun cz : ℝ => FLim P R Finf ζ cz) := by
    refine (integrable_maxwellian1D.const_mul (A * Real.exp (-P.W ζ))).mono'
      ((measurable_FLim P R hFinf_meas).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun cz => ?_)
    rw [Real.norm_of_nonneg (FLim_nonneg P R hFinf_meas hA hFinf ζ cz)]
    calc FLim P R Finf ζ cz ≤ A * eqMaxwellian P ζ cz :=
          FLim_le_bound P R hFinf_meas hA hFinf hζ cz
      _ = A * Real.exp (-P.W ζ) * maxwellian1D cz := by rw [eqMaxwellian_def]; ring
  rw [integral_eq_integral_energy P ζ hint, nLim_eq_density P R hFinf_meas hA hFinf ζ,
    densityOf_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun ε hε => ?_
  have h1 : FLim P R Finf ζ (-Real.sqrt (2 * (ε - P.W ζ))) = FminusLim P R Finf ζ ε := by
    simpa only [toEnergyMinus_eq] using toEnergyMinus_FLim P R Finf hζ (mem_Ioi.mp hε)
  have h2 : FLim P R Finf ζ (Real.sqrt (2 * (ε - P.W ζ))) = FplusLim P R Finf ζ ε := by
    simpa only [toEnergyPlus_eq] using toEnergyPlus_FLim P R Finf hζ (mem_Ioi.mp hε).le
  rw [h1, h2]

/-- The energy-coordinate representation of `FLim` satisfies (HS-3) with density `∫ F dc_z`. -/
theorem isSolutionHS3_FLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    IsSolutionHS3 P R Finf (toEnergyPlus P (FLim P R Finf)) (toEnergyMinus P (FLim P R Finf))
      (fun ζ => ∫ cz : ℝ, FLim P R Finf ζ cz) := by
  have hsol := isSolutionHS3_lim P R hFinf_meas hA hFinf
  have hFLim_meas := measurable_FLim P R hFinf_meas
  let Wind : ℝ → ℝ := fun ζ => if 0 < ζ then P.W ζ else 0
  have hWind : Measurable Wind := measurable_W_indicator P
  have hmeas_sqrt : Measurable (fun p : ℝ × ℝ => Real.sqrt (2 * (p.2 - Wind p.1))) :=
    ((measurable_snd.sub (hWind.comp measurable_fst)).const_mul 2).sqrt
  have hmeas_p : Measurable (Function.uncurry (toEnergyPlus P (FLim P R Finf))) := by
    have hrew : Function.uncurry (toEnergyPlus P (FLim P R Finf)) =
        fun p : ℝ × ℝ => Function.uncurry (FLim P R Finf)
          (p.1, Real.sqrt (2 * (p.2 - Wind p.1))) := by
      ext ⟨ζ, ε⟩
      simp only [Function.uncurry, toEnergyPlus_eq, FLim_def, Wind]
      split_ifs <;> rfl
    rw [hrew]
    exact hFLim_meas.comp (measurable_fst.prodMk hmeas_sqrt)
  have hmeas_m : Measurable (Function.uncurry (toEnergyMinus P (FLim P R Finf))) := by
    have hrew : Function.uncurry (toEnergyMinus P (FLim P R Finf)) =
        fun p : ℝ × ℝ => Function.uncurry (FLim P R Finf)
          (p.1, -Real.sqrt (2 * (p.2 - Wind p.1))) := by
      ext ⟨ζ, ε⟩
      simp only [Function.uncurry, toEnergyMinus_eq, FLim_def, Wind]
      split_ifs <;> rfl
    rw [hrew]
    exact hFLim_meas.comp (measurable_fst.prodMk hmeas_sqrt.neg)
  have hmeas_n : Measurable (fun ζ => ∫ cz : ℝ, FLim P R Finf ζ cz) := by
    simpa [Function.uncurry] using
      (hFLim_meas.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine
    { measurable_Fplus := hmeas_p
      measurable_Fminus := hmeas_m
      measurable_n := hmeas_n
      density_eq := fun ζ hζ => by
        rw [integral_FLim_eq_nLim P R hFinf_meas hA hFinf hζ, hsol.density_eq ζ hζ]
        refine setIntegral_congr_fun measurableSet_Ioi fun ε hε => ?_
        rw [toEnergyMinus_FLim P R Finf hζ (mem_Ioi.mp hε),
          toEnergyPlus_FLim P R Finf hζ (mem_Ioi.mp hε).le]
      mild_plus := fun ε hε hε0 ζ hζa hζb => by
        obtain ⟨hζ_pos, hW⟩ := W_le_of_char_bounds P hε hε0 hζa hζb
        rw [toEnergyPlus_FLim P R Finf hζ_pos hW,
          toEnergyMinus_FLim_of_W_eq P R hFinf_meas hA hFinf (P.ζa_pos hε.le) (P.W_ζa hε.le)
            hε hε0,
          hsol.mild_plus ε hε hε0 ζ hζa hζb]
        congr 2
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
        rw [uIoc_of_le hζa] at hs
        rw [integral_FLim_eq_nLim P R hFinf_meas hA hFinf (lt_trans (P.ζa_pos hε.le) hs.1)]
      mild_minus_pos := fun ε hε ζ hζa => by
        have hε_lo : P.WMin < ε := lt_trans P.WMin_neg' hε
        obtain ⟨hζ_pos, hW⟩ := W_le_of_char_bounds P hε_lo hε.ne' hζa
          (fun h => absurd h (not_lt.mpr hε.le))
        rw [toEnergyMinus_FLim_of_W_le P R hFinf_meas hA hFinf hζ_pos hW hε_lo hε.ne',
          hsol.mild_minus_pos ε hε ζ hζa]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        rw [integral_FLim_eq_nLim P R hFinf_meas hA hFinf (lt_trans hζ_pos (mem_Ioi.mp hs))]
      mild_minus_neg := fun ε hε_lo hε_hi ζ hζ => by
        obtain ⟨hζ_pos, hW⟩ := W_le_of_char_bounds P hε_lo hε_hi.ne hζ.1 (fun _ => hζ.2)
        rw [toEnergyMinus_FLim_of_W_le P R hFinf_meas hA hFinf hζ_pos hW hε_lo hε_hi.ne,
          toEnergyPlus_FLim P R Finf (P.ζb_pos hε_lo.le hε_hi) (P.W_ζb hε_lo.le hε_hi).le,
          hsol.mild_minus_neg ε hε_lo hε_hi ζ hζ]
        congr 2
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
        rw [uIoc_of_le hζ.2] at hs
        rw [integral_FLim_eq_nLim P R hFinf_meas hA hFinf (lt_trans hζ_pos hs.1)]
      bc_ζa := fun ε hε hε0 => by
        rw [toEnergyPlus_FLim P R Finf (P.ζa_pos hε.le) (P.W_ζa hε.le).le,
          toEnergyMinus_FLim_of_W_eq P R hFinf_meas hA hFinf (P.ζa_pos hε.le) (P.W_ζa hε.le)
            hε hε0]
        exact hsol.bc_ζa ε hε hε0
      bc_ζb := fun ε hε_lo hε_hi => by
        rw [toEnergyMinus_FLim_of_W_eq P R hFinf_meas hA hFinf (P.ζb_pos hε_lo.le hε_hi)
            (P.W_ζb hε_lo.le hε_hi) hε_lo hε_hi.ne,
          toEnergyPlus_FLim P R Finf (P.ζb_pos hε_lo.le hε_hi) (P.W_ζb hε_lo.le hε_hi).le]
        exact hsol.bc_ζb ε hε_lo hε_hi
      bc_inf := fun ε hε => by
        refine (hsol.bc_inf ε hε).congr' ?_
        filter_upwards [eventually_gt_atTop (P.ζa ε)] with ζ hζ
        have hζ_pos : 0 < ζ := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε).le) hζ
        exact (toEnergyMinus_FLim P R Finf hζ_pos ((P.W_lt_iff_ζa_lt hζ_pos hε.le).mpr hζ)).symm }

/-! ### 3. Far-Field Limits in `(ζ, c_z)` Coordinates and Turning-Point Continuity -/

private lemma tendsto_integral_inv_τ_Ioi (R : RelaxationTime) :
    Tendsto (fun a => ∫ s in Ioi a, (R.τ s)⁻¹) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fun s => (R.τ s)⁻¹)
    (s := fun n : ℕ => Ioi ((n : ℝ) + 1))
    (fun _ => measurableSet_Ioi)
    (fun _ _ hmn => Ioi_subset_Ioi (by gcongr))
    ⟨0, R.integrableOn_inv.mono_set (Ioi_subset_Ioi (by norm_num))⟩
  have hempty : ⋂ n : ℕ, Ioi ((n : ℝ) + 1) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, by linarith⟩
  rw [hempty, setIntegral_empty] at h
  rw [Metric.tendsto_atTop] at h ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨(N : ℝ) + 1, fun a ha => ?_⟩
  have hnonneg : 0 ≤ ∫ s in Ioi a, (R.τ s)⁻¹ :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => (R.inv_τ_pos (by linarith [mem_Ioi.mp hs])).le
  have hle : ∫ s in Ioi a, (R.τ s)⁻¹ ≤ ∫ s in Ioi ((N : ℝ) + 1), (R.τ s)⁻¹ :=
    setIntegral_mono_set
      (R.integrableOn_inv.mono_set (Ioi_subset_Ioi (by positivity)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        (R.inv_τ_pos (by linarith [mem_Ioi.mp hs])).le)
      (Ioi_subset_Ioi ha).eventuallySubset
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hN_lt ⊢
  rw [abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hN_lt)

private lemma tendsto_θInf_along_W (P : Potential) (R : RelaxationTime) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun ζ => θInf P R ζ (ε₀ + P.W ζ)) atTop (𝓝 1) := by
  have htend_ε : Tendsto (fun ζ => ε₀ + P.W ζ) atTop (𝓝 ε₀) := by
    simpa using tendsto_const_nhds.add P.tendsto_atTop
  have hev_ε : ∀ᶠ ζ in atTop, ε₀ / 2 < ε₀ + P.W ζ :=
    htend_ε.eventually (Ioi_mem_nhds (by linarith))
  have htend_int : Tendsto (fun ζ => ∫ s in Ioi ζ, μ P R s (ε₀ + P.W ζ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_integral_inv_τ_Ioi R).const_mul (Real.sqrt ε₀)⁻¹)
      (by
        filter_upwards [eventually_gt_atTop P.ζMin] with ζ hζ
        exact setIntegral_nonneg measurableSet_Ioi fun s hs =>
          μ_nonneg P R (lt_trans P.ζMin_pos (lt_trans hζ (mem_Ioi.mp hs))).le)
      (by
        filter_upwards [eventually_gt_atTop P.ζMin, hev_ε] with ζ hζ hε_gt
        have hε_pos : 0 < ε₀ + P.W ζ := by linarith
        have hζa : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
          (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
        have hint_lhs : IntegrableOn (fun s => μ P R s (ε₀ + P.W ζ)) (Ioi ζ) :=
          (integrableOn_μ_Ioi P R hε_pos).mono_set (Ioi_subset_Ioi hζa)
        have hint_rhs : IntegrableOn (fun s => (Real.sqrt ε₀)⁻¹ * (R.τ s)⁻¹) (Ioi ζ) :=
          (R.integrableOn_inv.mono_set (Ioi_subset_Ioi (lt_trans P.ζMin_pos hζ).le)).const_mul _
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s hs => ?_
        have hs_gt : P.ζMin < s := lt_trans hζ (mem_Ioi.mp hs)
        have hs_pos : 0 < s := lt_trans P.ζMin_pos hs_gt
        have hWs : P.W s < 0 := P.W_neg_of_ge_ζMin hs_gt.le
        rw [μ_def]
        have hsqrt_le : Real.sqrt ε₀ ≤ Real.sqrt (2 * (ε₀ + P.W ζ - P.W s)) :=
          Real.sqrt_le_sqrt (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hsqrt_le (R.τ_pos hs_pos.le).le
        have hinv := inv_anti₀ (mul_pos (R.τ_pos hs_pos.le) (Real.sqrt_pos.mpr hε₀)) hmul
        simpa [mul_inv, mul_comm] using hinv)
  have hexp : Tendsto (fun ζ => Real.exp (-(∫ s in Ioi ζ, μ P R s (ε₀ + P.W ζ))))
      atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto (-0)).comp htend_int.neg
  simpa [θInf_def] using hexp

private lemma tendsto_Kminus_integral_along_W (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A ε₀ : ℝ} (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hε₀ : 0 < ε₀) :
    Tendsto (fun ζ => ∫ s in Ioi (0 : ℝ),
        Kminus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ))
      atTop (𝓝 0) := by
  have htend_ε : Tendsto (fun ζ => ε₀ + P.W ζ) atTop (𝓝 ε₀) := by
    simpa using tendsto_const_nhds.add P.tendsto_atTop
  have hev_ε : ∀ᶠ ζ in atTop, ε₀ / 2 < ε₀ + P.W ζ :=
    htend_ε.eventually (Ioi_mem_nhds (by linarith))
  have hn_meas := measurable_nLim P R hFinf_meas
  have hn_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  have hupper : Tendsto (fun ζ => (1 - θInf P R ζ (ε₀ + P.W ζ)) * (A / Real.sqrt (2 * Real.pi)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_θInf_along_W P R hε₀)).mul
      (tendsto_const_nhds (x := A / Real.sqrt (2 * Real.pi)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun ζ => setIntegral_nonneg measurableSet_Ioi fun s _ =>
      mul_nonneg (mul_nonneg (Kminus_nonneg P R ζ s _) (nLim_nonneg P R hFinf_meas hA hFinf s))
        (energyMaxwellian_pos P s _).le) ?_
  filter_upwards [eventually_gt_atTop P.ζMin, hev_ε] with ζ hζ hε_gt
  have hε_pos : 0 < ε₀ + P.W ζ := by linarith
  have hζa : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
    (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
  set M : ℝ := A / Real.sqrt (2 * Real.pi)
  have hint_lhs := integrableOn_Kminus_mul P R hn_meas hn_abs ζ (ε₀ + P.W ζ)
  have hint_rhs : IntegrableOn (fun s => Kminus P R ζ s (ε₀ + P.W ζ) * M) (Ioi 0) :=
    (integrableOn_Kminus P R ζ (ε₀ + P.W ζ)).mul_const M
  calc ∫ s in Ioi (0 : ℝ),
        Kminus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ)
      ≤ ∫ s in Ioi (0 : ℝ), Kminus P R ζ s (ε₀ + P.W ζ) * M := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun s _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Kminus_nonneg P R ζ s _)
        refine (nLim_mul_energyMaxwellian_le P R hFinf_meas hA hFinf s (ε₀ + P.W ζ)).trans ?_
        have hexp : Real.exp (-(ε₀ + P.W ζ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h1 : A * Real.exp (-(ε₀ + P.W ζ)) ≤ A := by nlinarith
        exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = (∫ s in Ioi (0 : ℝ), Kminus P R ζ s (ε₀ + P.W ζ)) * M := integral_mul_const _ _
    _ = (1 - θInf P R ζ (ε₀ + P.W ζ)) * M := by rw [integral_Kminus_of_pos P R hε_pos hζa]

/-- Far-field incoming boundary condition (eq. (23d)) in `(ζ, c_z)` coordinates under continuity
of `F_∞` on `(-∞, 0)`: for every `c_z < 0`, `FLim ζ c_z → F_∞(c_z)` as `ζ → +∞`. -/
theorem tendsto_FLim_atTop_neg (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hFinf_cont : ContinuousOn Finf (Iio 0)) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {cz : ℝ} (hcz : cz < 0) :
    Tendsto (fun ζ => FLim P R Finf ζ cz) atTop (𝓝 (Finf cz)) := by
  set ε₀ : ℝ := cz ^ 2 / 2
  have hε₀ : 0 < ε₀ := div_pos (sq_pos_of_neg hcz) zero_lt_two
  have htend_ε : Tendsto (fun ζ => ε₀ + P.W ζ) atTop (𝓝 ε₀) := by
    simpa using tendsto_const_nhds.add P.tendsto_atTop
  have hev_ε : ∀ᶠ ζ in atTop, ε₀ / 2 < ε₀ + P.W ζ :=
    htend_ε.eventually (Ioi_mem_nhds (by linarith))
  have htend_arg : Tendsto (fun ζ => -Real.sqrt (2 * (ε₀ + P.W ζ))) atTop (𝓝 cz) := by
    have h1 : Tendsto (fun ζ => -Real.sqrt (2 * (ε₀ + P.W ζ))) atTop
        (𝓝 (-Real.sqrt (2 * ε₀))) :=
      (Real.continuous_sqrt.tendsto (2 * ε₀)).comp (tendsto_const_nhds.mul htend_ε) |>.neg
    have heq : -Real.sqrt (2 * ε₀) = cz := by
      rw [show 2 * ε₀ = cz ^ 2 by dsimp [ε₀]; ring, Real.sqrt_sq_eq_abs, abs_of_neg hcz, neg_neg]
    rwa [heq] at h1
  have htend_Finf : Tendsto (fun ζ => Finf (-Real.sqrt (2 * (ε₀ + P.W ζ))))
      atTop (𝓝 (Finf cz)) :=
    (hFinf_cont.continuousAt (Iio_mem_nhds hcz)).tendsto.comp htend_arg
  have hmain : Tendsto (fun ζ =>
      θInf P R ζ (ε₀ + P.W ζ) * Finf (-Real.sqrt (2 * (ε₀ + P.W ζ))) +
        ∫ s in Ioi (0 : ℝ),
          Kminus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ))
      atTop (𝓝 (Finf cz)) := by
    simpa using ((tendsto_θInf_along_W P R hε₀).mul htend_Finf).add
      (tendsto_Kminus_integral_along_W P R hFinf_meas hA hFinf hε₀)
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop P.ζMin, hev_ε] with ζ hζ hε_gt
  have hζ_pos : 0 < ζ := lt_trans P.ζMin_pos hζ
  have hε_pos : 0 < ε₀ + P.W ζ := by linarith
  have hζa : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
    (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
  rw [FLim_def, ite_eq_left_iff.mpr (fun h => absurd hζ_pos h), fromEnergy_eq,
    ite_eq_right_iff.mpr (fun h => absurd hcz (not_lt.mpr h)),
    FminusLim_eq_step P R hFinf_meas hA hFinf, FminusStep_def]
  simp only [ε₀, hε_pos, hζa, and_self, ↓reduceIte]

/-- Existence of a solution `FLim` to the half-space problem (HS-2) under continuity of `F_∞`
on `(-∞, 0)`. -/
theorem isSolutionHS2_FLim (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hFinf_cont : ContinuousOn Finf (Iio 0)) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi)) :
    IsSolutionHS2 P R Finf (FLim P R Finf) :=
  { measurable_F := measurable_FLim P R hFinf_meas
    hs3 := isSolutionHS3_FLim P R hFinf_meas hA hFinf
    bc_inf_cz := fun _ hcz => tendsto_FLim_atTop_neg P R hFinf_meas hFinf_cont hA hFinf hcz }

/-! #### Turning-point continuity in `ε` via the `δ`-cutoff argument -/

private lemma integral_μ_Ioo_ζa_le (P : Potential) (R : RelaxationTime) {ε b : ℝ}
    (hε : 0 < ε) (hb1 : P.ζa ε ≤ b) (hb2 : b ≤ P.ζMin) :
    ∫ s in Ioo (P.ζa ε) b, μ P R s ε ≤
      (2 * (R.τ 0)⁻¹ * Real.sqrt (P.ζMin / (2 * (-P.WMin)))) * Real.sqrt (b - P.ζa ε) := by
  have hε_lo : P.WMin < ε := lt_trans P.WMin_neg' hε
  have hWmin_pos : 0 < -P.WMin := neg_pos.mpr P.WMin_neg'
  set C₀ : ℝ := (R.τ 0)⁻¹ * Real.sqrt (P.ζMin / (2 * (-P.WMin)))
  rcases eq_or_lt_of_le hb1 with rfl | hlt
  · simp
  have hint_rpow : IntegrableOn (fun s : ℝ => (s - P.ζa ε) ^ (-(1 / 2 : ℝ))) (Ioo (P.ζa ε) b) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (b - P.ζa ε) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ => (s - P.ζa ε) ^ (-(1 / 2 : ℝ))) volume
        (P.ζa ε) b := by
      simpa using h1.comp_sub_right (P.ζa ε)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp h2
  have hdom : IntegrableOn (fun s => C₀ * (s - P.ζa ε) ^ (-(1 / 2 : ℝ))) (Ioo (P.ζa ε) b) :=
    hint_rpow.const_mul C₀
  have hμ_int : IntegrableOn (fun s => μ P R s ε) (Ioo (P.ζa ε) b) :=
    (integrableOn_μ_Ioo_left P R hε_lo).mono_set (Ioo_subset_Ioo_right hb2)
  have hle : ∫ s in Ioo (P.ζa ε) b, μ P R s ε ≤
      ∫ s in Ioo (P.ζa ε) b, C₀ * (s - P.ζa ε) ^ (-(1 / 2 : ℝ)) := by
    refine setIntegral_mono_on hμ_int hdom measurableSet_Ioo fun s hs => ?_
    have hs_pos : 0 < s := lt_trans (P.ζa_pos hε_lo.le) hs.1
    have hsub_pos : 0 < s - P.ζa ε := sub_pos.mpr hs.1
    have hchord := P.sub_W_ge_chord hε_lo hs.1.le (le_trans hs.2.le hb2)
    have hslope : (-P.WMin) / P.ζMin ≤ (ε - P.WMin) / (P.ζMin - P.ζa ε) :=
      div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr (P.ζa_lt_ζMin hε_lo))
        (by linarith [P.ζa_pos hε_lo.le])
    have hgap : (2 * (-P.WMin) / P.ζMin) * (s - P.ζa ε) ≤ 2 * (ε - P.W s) := by
      have h1 : ((-P.WMin) / P.ζMin) * (s - P.ζa ε) ≤ ε - P.W s :=
        le_trans (mul_le_mul_of_nonneg_right hslope hsub_pos.le) hchord
      calc (2 * (-P.WMin) / P.ζMin) * (s - P.ζa ε)
          = 2 * (((-P.WMin) / P.ζMin) * (s - P.ζa ε)) := by ring
        _ ≤ 2 * (ε - P.W s) := by linarith
    have hpos_coef : 0 < 2 * (-P.WMin) / P.ζMin := div_pos (by linarith) P.ζMin_pos
    rw [μ_def]
    have hsqrt_le : Real.sqrt ((2 * (-P.WMin) / P.ζMin) * (s - P.ζa ε)) ≤
        Real.sqrt (2 * (ε - P.W s)) := Real.sqrt_le_sqrt hgap
    have hmul_le : R.τ 0 * Real.sqrt ((2 * (-P.WMin) / P.ζMin) * (s - P.ζa ε)) ≤
        R.τ s * Real.sqrt (2 * (ε - P.W s)) :=
      mul_le_mul (R.τ_ge_zero hs_pos.le) hsqrt_le (Real.sqrt_nonneg _) (R.τ_pos hs_pos.le).le
    have hinv := inv_anti₀ (mul_pos R.τ_zero_pos
      (Real.sqrt_pos.mpr (mul_pos hpos_coef hsub_pos))) hmul_le
    refine hinv.trans_eq ?_
    rw [Real.sqrt_mul hpos_coef.le, mul_inv, mul_inv, mul_assoc]
    congr 1
    rw [Real.sqrt_div (by linarith), inv_div, ← Real.sqrt_div P.ζMin_pos.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hsub_pos.le]
  refine hle.trans_eq ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlt.le,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (P.ζa ε),
    sub_self, integral_rpow (Or.inl (by norm_num))]
  have hpow : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [hpow, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  simp only [C₀]; ring

private lemma μ_le_inv_sqrt_mul_inv_τ (P : Potential) (R : RelaxationTime) {ε₀ s ε : ℝ}
    (hε₀ : 0 < ε₀) (hs : P.ζa ε₀ < s)
    (hε : ε₀ - min ((ε₀ - P.W s) / 2) (ε₀ / 2) < ε) {t : ℝ} (ht : s < t) :
    μ P R t ε ≤ (Real.sqrt (2 * min ((ε₀ - P.W s) / 2) (ε₀ / 2)))⁻¹ * (R.τ t)⁻¹ := by
  set m : ℝ := min ((ε₀ - P.W s) / 2) (ε₀ / 2)
  have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε₀).le) hs
  have ht_pos : 0 < t := lt_trans hs_pos ht
  have hWs : P.W s < ε₀ := (P.W_lt_iff_ζa_lt hs_pos hε₀.le).mpr hs
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  have hm1 : m ≤ (ε₀ - P.W s) / 2 := min_le_left _ _
  have hm2 : m ≤ ε₀ / 2 := min_le_right _ _
  have hgap : m ≤ ε - P.W t := by
    rcases le_total t P.ζMin with hle | hge
    · have hWt : P.W t < P.W s := P.strictAntiOn_left ⟨hs_pos, le_trans ht.le hle⟩ ⟨ht_pos, hle⟩ ht
      linarith
    · have hWt : P.W t < 0 := P.W_neg_of_ge_ζMin hge
      linarith
  rw [μ_def]
  have hsqrt_le : Real.sqrt (2 * m) ≤ Real.sqrt (2 * (ε - P.W t)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (R.τ_pos ht_pos.le).le
  have hinv := inv_anti₀ (mul_pos (R.τ_pos ht_pos.le) (Real.sqrt_pos.mpr (by positivity))) hmul
  simpa [mul_inv, mul_comm] using hinv

private lemma continuousAt_μ_energy (P : Potential) (R : RelaxationTime) {s ε₀ : ℝ}
    (hs : 0 < s) (hW : P.W s < ε₀) :
    ContinuousAt (fun ε => μ P R s ε) ε₀ := by
  have hfun : (fun ε => μ P R s ε) = fun ε => (R.τ s * Real.sqrt (2 * (ε - P.W s)))⁻¹ :=
    funext fun ε => μ_def P R s ε
  rw [hfun]
  have hden_ne : R.τ s * Real.sqrt (2 * (ε₀ - P.W s)) ≠ 0 :=
    (mul_pos (R.τ_pos hs.le) (Real.sqrt_pos.mpr (by linarith))).ne'
  have h1 : ContinuousAt (fun ε => R.τ s * Real.sqrt (2 * (ε - P.W s))) ε₀ :=
    continuousAt_const.mul ((((continuousAt_id.sub continuousAt_const).const_mul 2)).sqrt)
  exact h1.inv₀ hden_ne

private lemma continuousAt_integral_μ_Ioi_of_gt (P : Potential) (R : RelaxationTime)
    {ε₀ s : ℝ} (hε₀ : 0 < ε₀) (hs : P.ζa ε₀ < s) :
    ContinuousAt (fun ε => ∫ t in Ioi s, μ P R t ε) ε₀ := by
  have hs_pos : 0 < s := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε₀).le) hs
  have hWs : P.W s < ε₀ := (P.W_lt_iff_ζa_lt hs_pos hε₀.le).mpr hs
  set m : ℝ := min ((ε₀ - P.W s) / 2) (ε₀ / 2)
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  have hdom : IntegrableOn (fun t => (Real.sqrt (2 * m))⁻¹ * (R.τ t)⁻¹) (Ioi s) :=
    (R.integrableOn_inv.mono_set (Ioi_subset_Ioi hs_pos.le)).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => (Real.sqrt (2 * m))⁻¹ * (R.τ t)⁻¹) ?_ ?_ hdom ?_
  · filter_upwards [Ioi_mem_nhds (show ε₀ - m < ε₀ by linarith),
      ((P.continuousOn_ζa.continuousAt (Ici_mem_nhds (lt_trans P.WMin_neg' hε₀))).eventually
        (Iio_mem_nhds hs))] with ε hε_gt hζa_lt
    have hε_pos : 0 < ε := by
      linarith [mem_Ioi.mp hε_gt, min_le_right ((ε₀ - P.W s) / 2) (ε₀ / 2)]
    exact ((integrableOn_μ_Ioi P R hε_pos).mono_set (Ioi_subset_Ioi hζa_lt.le)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show ε₀ - m < ε₀ by linarith)] with ε hε_gt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hs_pos (mem_Ioi.mp ht)
    rw [Real.norm_of_nonneg (μ_nonneg P R ht_pos.le)]
    exact μ_le_inv_sqrt_mul_inv_τ P R hε₀ hs hε_gt (mem_Ioi.mp ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans hs_pos (mem_Ioi.mp ht)
    have hWt : P.W t < ε₀ := (P.W_lt_iff_ζa_lt ht_pos hε₀.le).mpr (lt_trans hs (mem_Ioi.mp ht))
    exact continuousAt_μ_energy P R ht_pos hWt

/-- Continuity of the turning-point transport integral `ε ↦ ∫_{ζ_a(ε)}^∞ μ(s, ε) ds` at every
`ε₀ > 0`, proved via a `δ`-cutoff around `ζ_a(ε₀)`. -/
lemma continuousAt_integral_μ_Ioi_ζa (P : Potential) (R : RelaxationTime) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ContinuousAt (fun ε => ∫ s in Ioi (P.ζa ε), μ P R s ε) ε₀ := by
  rw [Metric.continuousAt_iff]
  intro η hη
  have hε₀_lo : P.WMin < ε₀ := lt_trans P.WMin_neg' hε₀
  have hlt_min : P.ζa ε₀ < P.ζMin := P.ζa_lt_ζMin hε₀_lo
  set C₁ : ℝ := 2 * (R.τ 0)⁻¹ * Real.sqrt (P.ζMin / (2 * (-P.WMin)))
  have hC₁_pos : 0 < C₁ := by
    have : 0 < -P.WMin := neg_pos.mpr P.WMin_neg'
    have := P.ζMin_pos; have := R.τ_zero_pos; positivity
  set δ : ℝ := min ((P.ζMin - P.ζa ε₀) / 2) ((η / (4 * C₁)) ^ 2 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  set s₀ : ℝ := P.ζa ε₀ + δ
  have hs₀_gt : P.ζa ε₀ < s₀ := by dsimp [s₀]; linarith
  have hs₀_le : s₀ ≤ P.ζMin := by
    dsimp [s₀]; linarith [min_le_left ((P.ζMin - P.ζa ε₀) / 2) ((η / (4 * C₁)) ^ 2 / 2)]
  have htail_bd : C₁ * Real.sqrt (2 * δ) ≤ η / 4 := by
    have h2δ : 2 * δ ≤ (η / (4 * C₁)) ^ 2 := by
      linarith [min_le_right ((P.ζMin - P.ζa ε₀) / 2) ((η / (4 * C₁)) ^ 2 / 2)]
    calc C₁ * Real.sqrt (2 * δ) ≤ C₁ * Real.sqrt ((η / (4 * C₁)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2δ) hC₁_pos.le
      _ = C₁ * (η / (4 * C₁)) := by rw [Real.sqrt_sq (by positivity)]
      _ = η / 4 := by field_simp [hC₁_pos.ne']
  have hcont_s₀ := continuousAt_integral_μ_Ioi_of_gt P R hε₀ hs₀_gt
  have hcont_ζa : ContinuousAt P.ζa ε₀ := P.continuousOn_ζa.continuousAt (Ici_mem_nhds hε₀_lo)
  have hev1 : ∀ᶠ ε in 𝓝 ε₀, 0 < ε := Ioi_mem_nhds hε₀
  have hev2 : ∀ᶠ ε in 𝓝 ε₀, |P.ζa ε - P.ζa ε₀| < δ / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hcont_ζa (δ / 2) (by linarith)
  have hev3 : ∀ᶠ ε in 𝓝 ε₀,
      |(∫ s in Ioi s₀, μ P R s ε) - ∫ s in Ioi s₀, μ P R s ε₀| < η / 3 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hcont_s₀ (η / 3) (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3))
  refine ⟨r, hr_pos, fun ε hdist => ?_⟩
  obtain ⟨hε_pos, hζa_dist, hs₀_dist⟩ := hr hdist
  have hζa_lt : P.ζa ε < s₀ := by
    have := (abs_lt.mp hζa_dist).2; dsimp [s₀]; linarith
  have hsub_lt : s₀ - P.ζa ε ≤ 2 * δ := by
    have := (abs_lt.mp hζa_dist).1; dsimp [s₀]; linarith
  have hsplit : ∀ {e : ℝ}, 0 < e → P.ζa e < s₀ →
      ∫ s in Ioi (P.ζa e), μ P R s e =
        (∫ s in Ioo (P.ζa e) s₀, μ P R s e) + ∫ s in Ioi s₀, μ P R s e := fun {e} he hlt => by
    have hdisj : Disjoint (Ioc (P.ζa e) s₀) (Ioi s₀) :=
      Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
    have hint := integrableOn_μ_Ioi P R he
    rw [← Ioc_union_Ioi_eq_Ioi hlt.le,
      setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hlt.le)),
      integral_Ioc_eq_integral_Ioo]
  have hnn_ε : 0 ≤ ∫ s in Ioo (P.ζa ε) s₀, μ P R s ε :=
    setIntegral_nonneg measurableSet_Ioo fun s hs =>
      μ_nonneg P R (lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε_pos).le) hs.1).le
  have hnn_0 : 0 ≤ ∫ s in Ioo (P.ζa ε₀) s₀, μ P R s ε₀ :=
    setIntegral_nonneg measurableSet_Ioo fun s hs =>
      μ_nonneg P R (lt_trans (P.ζa_pos hε₀_lo.le) hs.1).le
  have hle_ε : ∫ s in Ioo (P.ζa ε) s₀, μ P R s ε ≤ η / 4 :=
    (integral_μ_Ioo_ζa_le P R hε_pos hζa_lt.le hs₀_le).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_lt) hC₁_pos.le).trans htail_bd)
  have hle_0 : ∫ s in Ioo (P.ζa ε₀) s₀, μ P R s ε₀ ≤ η / 4 :=
    (integral_μ_Ioo_ζa_le P R hε₀ hs₀_gt.le hs₀_le).trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp [s₀]; linarith))
        hC₁_pos.le).trans htail_bd)
  rw [Real.dist_eq, hsplit hε_pos hζa_lt, hsplit hε₀ hs₀_gt]
  have htri : |((∫ s in Ioo (P.ζa ε) s₀, μ P R s ε) + ∫ s in Ioi s₀, μ P R s ε) -
      ((∫ s in Ioo (P.ζa ε₀) s₀, μ P R s ε₀) + ∫ s in Ioi s₀, μ P R s ε₀)| ≤
      |∫ s in Ioo (P.ζa ε) s₀, μ P R s ε| + |∫ s in Ioo (P.ζa ε₀) s₀, μ P R s ε₀| +
      |(∫ s in Ioi s₀, μ P R s ε) - ∫ s in Ioi s₀, μ P R s ε₀| := by
    set a1 := ∫ s in Ioo (P.ζa ε) s₀, μ P R s ε
    set a2 := ∫ s in Ioo (P.ζa ε₀) s₀, μ P R s ε₀
    set b1 := ∫ s in Ioi s₀, μ P R s ε
    set b2 := ∫ s in Ioi s₀, μ P R s ε₀
    calc |(a1 + b1) - (a2 + b2)| = |(a1 - a2) + (b1 - b2)| := by ring_nf
      _ ≤ |a1 - a2| + |b1 - b2| := abs_add_le _ _
      _ ≤ |a1| + |a2| + |b1 - b2| := by linarith [abs_sub a1 a2]
  rw [abs_of_nonneg hnn_ε, abs_of_nonneg hnn_0] at htri
  linarith

/-- Continuity of `ε ↦ θ(ζ_a(ε), ∞; ε)` at every `ε₀ > 0`. -/
lemma continuousAt_θInf_ζa (P : Potential) (R : RelaxationTime) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContinuousAt (fun ε => θInf P R (P.ζa ε) ε) ε₀ := by
  have hfun : (fun ε => θInf P R (P.ζa ε) ε) =
      fun ε => Real.exp (-(∫ s in Ioi (P.ζa ε), μ P R s ε)) :=
    funext fun ε => θInf_def P R (P.ζa ε) ε
  rw [hfun]
  exact Real.continuous_exp.continuousAt.comp (continuousAt_integral_μ_Ioi_ζa P R hε₀).neg

/-- Continuity of `ε ↦ θ(s, ∞; ε)` at every `ε₀ > 0` for fixed `s > ζ_a(ε₀)`. -/
lemma continuousAt_θInf_at (P : Potential) (R : RelaxationTime) {ε₀ s : ℝ}
    (hε₀ : 0 < ε₀) (hs : P.ζa ε₀ < s) :
    ContinuousAt (fun ε => θInf P R s ε) ε₀ := by
  have hfun : (fun ε => θInf P R s ε) = fun ε => Real.exp (-(∫ t in Ioi s, μ P R t ε)) :=
    funext fun ε => θInf_def P R s ε
  rw [hfun]
  exact Real.continuous_exp.continuousAt.comp (continuousAt_integral_μ_Ioi_of_gt P R hε₀ hs).neg

/-- Continuity of `ε ↦ θ(ζ_a(ε), s; ε)` at every `ε₀ > 0` for fixed `s > ζ_a(ε₀)`. -/
lemma continuousAt_θ_ζa_right (P : Potential) (R : RelaxationTime) {ε₀ s : ℝ}
    (hε₀ : 0 < ε₀) (hs : P.ζa ε₀ < s) :
    ContinuousAt (fun ε => θ P R (P.ζa ε) s ε) ε₀ := by
  have hprod : ContinuousAt (fun ε => θInf P R (P.ζa ε) ε * (θInf P R s ε)⁻¹) ε₀ :=
    (continuousAt_θInf_ζa P R hε₀).mul
      ((continuousAt_θInf_at P R hε₀ hs).inv₀ (θInf_pos P R s ε₀).ne')
  refine hprod.congr ?_
  filter_upwards [Ioi_mem_nhds hε₀,
    (P.continuousOn_ζa.continuousAt (Ici_mem_nhds (lt_trans P.WMin_neg' hε₀))).eventually
      (Iio_mem_nhds hs)] with ε hε hζa
  have hmul := θ_mul_θInf P R hε le_rfl hζa.le
  rw [← hmul, mul_inv_cancel_right₀ (θInf_pos P R s ε).ne']

private lemma Kplus_le_two_mul_μ_of_pos (P : Potential) (R : RelaxationTime) {ζ s ε : ℝ}
    (hε : 0 < ε) (hζ : P.ζa ε ≤ ζ) (hs : P.ζa ε < s) :
    Kplus P R ζ s ε ≤ 2 * μ P R s ε := by
  have ha := P.ζa_pos (lt_trans P.WMin_neg' hε).le
  have hs_pos : 0 < s := lt_trans ha hs
  have hμ_nn : 0 ≤ μ P R s ε := μ_nonneg P R hs_pos.le
  rw [Kplus_of_pos P R hε hζ]
  simp only [hs, ↓reduceIte, true_and]
  have h1 : θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε * μ P R s ε ≤ μ P R s ε := by
    have hθ1 : θ P R (P.ζa ε) ζ ε ≤ 1 := θ_le_one_of_le P R hζ ha.le
    have hθ2 : θ P R (P.ζa ε) s ε ≤ 1 := θ_le_one_of_le P R hs.le ha.le
    have hprod : θ P R (P.ζa ε) ζ ε * θ P R (P.ζa ε) s ε ≤ 1 := by
      nlinarith [θ_pos P R (P.ζa ε) ζ ε, θ_pos P R (P.ζa ε) s ε]
    exact mul_le_of_le_one_left hμ_nn hprod
  have h2 : (if s < ζ then θ P R s ζ ε * μ P R s ε else 0) ≤ μ P R s ε := by
    split_ifs with hsz
    · exact mul_le_of_le_one_left hμ_nn (θ_le_one_of_le P R hsz.le hs_pos.le)
    · exact hμ_nn
  linarith

private lemma integrableOn_outgoing_limit_integrand (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A ε₀ : ℝ} (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hε₀ : 0 < ε₀) :
    IntegrableOn (fun s =>
      μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
        nLim P R Finf s * energyMaxwellian P s ε₀) (Ioi (P.ζa ε₀)) := by
  have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε₀).le
  set M₀ : ℝ := A / Real.sqrt (2 * Real.pi)
  have hcont_θ : ContinuousOn (fun s => θ P R (P.ζa ε₀) s ε₀) (Ioi (P.ζa ε₀)) := fun s hs => by
    have hs_pos : 0 < s := lt_trans ha_pos hs
    exact (hasDerivAt_θ_right P R hs_pos ((P.W_lt_iff_ζa_lt hs_pos hε₀.le).mpr hs)
      (intervalIntegrable_μ_of_pos P R hε₀ le_rfl hs.le)).continuousAt.continuousWithinAt
  have hcont_θInf : ContinuousOn (fun s => θInf P R s ε₀) (Ioi (P.ζa ε₀)) := by
    refine ((continuousOn_const (c := θInf P R (P.ζa ε₀) ε₀)).mul
      (hcont_θ.inv₀ fun s _ => (θ_pos P R (P.ζa ε₀) s ε₀).ne')).congr fun s hs => ?_
    have hmul := θ_mul_θInf P R hε₀ le_rfl (mem_Ioi.mp hs).le
    dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [← hmul, mul_comm (θ P R (P.ζa ε₀) s ε₀), mul_inv_cancel_right₀ (θ_pos _ _ _ _ _).ne']
  have hcont_μ : ContinuousOn (fun s => μ P R s ε₀) (Ioi (P.ζa ε₀)) := fun s hs => by
    have hs_pos : 0 < s := lt_trans ha_pos hs
    exact (continuousAt_μ P R hs_pos ((P.W_lt_iff_ζa_lt hs_pos hε₀.le).mpr hs)).continuousWithinAt
  have hcont_M : ContinuousOn (fun s => energyMaxwellian P s ε₀) (Ioi (P.ζa ε₀)) := by
    have hfun : (fun s => energyMaxwellian P s ε₀) =
        fun s => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε₀ + P.W s) :=
      funext fun s => energyMaxwellian_def P s ε₀
    rw [hfun]
    exact continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.add (P.continuousOn_W.mono (Ioi_subset_Ioi ha_pos.le))))
  have hmeas : AEStronglyMeasurable (fun s =>
      μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
        nLim P R Finf s * energyMaxwellian P s ε₀) (volume.restrict (Ioi (P.ζa ε₀))) :=
    (((hcont_μ.mul (hcont_θInf.add (continuousOn_const.mul hcont_θ))).aestronglyMeasurable
      measurableSet_Ioi).mul (measurable_nLim P R hFinf_meas).aestronglyMeasurable).mul
      (hcont_M.aestronglyMeasurable measurableSet_Ioi)
  refine ((integrableOn_μ_Ioi P R hε₀).const_mul (2 * M₀)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := lt_trans ha_pos hs
  have hμ_nn : 0 ≤ μ P R s ε₀ := μ_nonneg P R hs_pos.le
  have hfac_nn : 0 ≤ θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀ :=
    add_nonneg (θInf_pos _ _ _ _).le (mul_nonneg (θInf_pos _ _ _ _).le (θ_pos _ _ _ _ _).le)
  have hnn : 0 ≤ μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
      nLim P R Finf s * energyMaxwellian P s ε₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg hμ_nn hfac_nn)
      (nLim_nonneg P R hFinf_meas hA hFinf s)) (energyMaxwellian_pos P s ε₀).le
  rw [Real.norm_of_nonneg hnn]
  have hfac : θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀ ≤ 2 := by
    have h1 := (θInf_lt_one P R hε₀ hs.le).le
    have h2 := (θInf_lt_one P R hε₀ le_rfl).le
    have h3 : θ P R (P.ζa ε₀) s ε₀ ≤ 1 := θ_le_one_of_le P R hs.le ha_pos.le
    nlinarith [θInf_pos P R (P.ζa ε₀) ε₀, θ_pos P R (P.ζa ε₀) s ε₀]
  have hnm : nLim P R Finf s * energyMaxwellian P s ε₀ ≤ M₀ := by
    refine (nLim_mul_energyMaxwellian_le P R hFinf_meas hA hFinf s ε₀).trans ?_
    have hexp : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  calc μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
        nLim P R Finf s * energyMaxwellian P s ε₀
      = (μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀)) *
          (nLim P R Finf s * energyMaxwellian P s ε₀) := by ring
    _ ≤ (μ P R s ε₀ * 2) * M₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac hμ_nn) hnm
          (mul_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s) (energyMaxwellian_pos P s ε₀).le)
          (by positivity)
    _ = 2 * M₀ * μ P R s ε₀ := by ring

private lemma tendsto_outgoing_integral_Ioi_fixed (P : Potential) (R : RelaxationTime)
    {Finf : ℝ → ℝ} {A ε₀ s₀ : ℝ} (hFinf_meas : Measurable Finf) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    (hε₀ : 0 < ε₀) (hs₀ : P.ζa ε₀ < s₀) :
    Tendsto (fun ζ => ∫ s in Ioi s₀,
        Kplus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ))
      atTop
      (𝓝 (∫ s in Ioi s₀,
        μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
          nLim P R Finf s * energyMaxwellian P s ε₀)) := by
  have hs₀_pos : 0 < s₀ := lt_trans (P.ζa_pos (lt_trans P.WMin_neg' hε₀).le) hs₀
  have hWs₀ : P.W s₀ < ε₀ := (P.W_lt_iff_ζa_lt hs₀_pos hε₀.le).mpr hs₀
  set m : ℝ := min ((ε₀ - P.W s₀) / 2) (ε₀ / 2)
  have hm_pos : 0 < m := lt_min (by linarith) (by linarith)
  set M₀ : ℝ := A / Real.sqrt (2 * Real.pi)
  have htend_ε : Tendsto (fun ζ => ε₀ + P.W ζ) atTop (𝓝 ε₀) := by
    simpa using tendsto_const_nhds.add P.tendsto_atTop
  have hev_m : ∀ᶠ ζ in atTop, ε₀ - m < ε₀ + P.W ζ :=
    htend_ε.eventually (Ioi_mem_nhds (by linarith))
  have hev_ζa : ∀ᶠ ζ in atTop, P.ζa (ε₀ + P.W ζ) < s₀ :=
    ((P.continuousOn_ζa.continuousAt (Ici_mem_nhds (lt_trans P.WMin_neg' hε₀))).tendsto.comp
      htend_ε).eventually (Iio_mem_nhds hs₀)
  have hn_meas := measurable_nLim P R hFinf_meas
  have hn_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  have hdom : IntegrableOn (fun s => (2 * M₀ * (Real.sqrt (2 * m))⁻¹) * (R.τ s)⁻¹) (Ioi s₀) :=
    (R.integrableOn_inv.mono_set (Ioi_subset_Ioi hs₀_pos.le)).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => (2 * M₀ * (Real.sqrt (2 * m))⁻¹) * (R.τ s)⁻¹) ?_ ?_ hdom ?_
  · refine Filter.Eventually.of_forall fun ζ => ?_
    exact ((integrableOn_Kplus_mul P R hn_meas hn_abs ζ (ε₀ + P.W ζ)).mono_set
      (Ioi_subset_Ioi hs₀_pos.le)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop P.ζMin, hev_m, hev_ζa] with ζ hζ hε_m hζa_lt
    have hε_pos : 0 < ε₀ + P.W ζ := by linarith [min_le_right ((ε₀ - P.W s₀) / 2) (ε₀ / 2)]
    have hζa_le : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
      (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := lt_trans hs₀_pos (mem_Ioi.mp hs)
    have hnn : 0 ≤ Kplus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s *
        energyMaxwellian P s (ε₀ + P.W ζ) :=
      mul_nonneg (mul_nonneg (Kplus_nonneg P R ζ s _) (nLim_nonneg P R hFinf_meas hA hFinf s))
        (energyMaxwellian_pos P s _).le
    rw [Real.norm_of_nonneg hnn]
    have hK_le : Kplus P R ζ s (ε₀ + P.W ζ) ≤ 2 * μ P R s (ε₀ + P.W ζ) :=
      Kplus_le_two_mul_μ_of_pos P R hε_pos hζa_le (lt_trans hζa_lt (mem_Ioi.mp hs))
    have hμ_le := μ_le_inv_sqrt_mul_inv_τ P R hε₀ hs₀ hε_m (mem_Ioi.mp hs)
    have hnm : nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ) ≤ M₀ := by
      refine (nLim_mul_energyMaxwellian_le P R hFinf_meas hA hFinf s (ε₀ + P.W ζ)).trans ?_
      have hexp : Real.exp (-(ε₀ + P.W ζ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
    have hτ_inv_nn : 0 ≤ (R.τ s)⁻¹ := (R.inv_τ_pos hs_pos.le).le
    calc Kplus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ)
        = Kplus P R ζ s (ε₀ + P.W ζ) * (nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ)) := by
          ring
      _ ≤ (2 * ((Real.sqrt (2 * m))⁻¹ * (R.τ s)⁻¹)) * M₀ :=
          mul_le_mul (hK_le.trans (by linarith)) hnm
            (mul_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s) (energyMaxwellian_pos P s _).le)
            (mul_nonneg zero_le_two (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hτ_inv_nn))
      _ = 2 * M₀ * (Real.sqrt (2 * m))⁻¹ * (R.τ s)⁻¹ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_gt : P.ζa ε₀ < s := lt_trans hs₀ (mem_Ioi.mp hs)
    have hs_pos : 0 < s := lt_trans hs₀_pos (mem_Ioi.mp hs)
    have hWs : P.W s < ε₀ := (P.W_lt_iff_ζa_lt hs_pos hε₀.le).mpr hs_gt
    have htend_μ : Tendsto (fun ζ => μ P R s (ε₀ + P.W ζ)) atTop (𝓝 (μ P R s ε₀)) :=
      (continuousAt_μ_energy P R hs_pos hWs).tendsto.comp htend_ε
    have htend_θInf_ζa : Tendsto (fun ζ => θInf P R (P.ζa (ε₀ + P.W ζ)) (ε₀ + P.W ζ))
        atTop (𝓝 (θInf P R (P.ζa ε₀) ε₀)) :=
      (continuousAt_θInf_ζa P R hε₀).tendsto.comp htend_ε
    have htend_θInf_s : Tendsto (fun ζ => θInf P R s (ε₀ + P.W ζ))
        atTop (𝓝 (θInf P R s ε₀)) :=
      (continuousAt_θInf_at P R hε₀ hs_gt).tendsto.comp htend_ε
    have htend_θ_ζa_s : Tendsto (fun ζ => θ P R (P.ζa (ε₀ + P.W ζ)) s (ε₀ + P.W ζ))
        atTop (𝓝 (θ P R (P.ζa ε₀) s ε₀)) :=
      (continuousAt_θ_ζa_right P R hε₀ hs_gt).tendsto.comp htend_ε
    have htend_θ_ζa_ζ : Tendsto (fun ζ => θ P R (P.ζa (ε₀ + P.W ζ)) ζ (ε₀ + P.W ζ))
        atTop (𝓝 (θInf P R (P.ζa ε₀) ε₀)) := by
      have h1 : Tendsto (fun ζ => θInf P R (P.ζa (ε₀ + P.W ζ)) (ε₀ + P.W ζ) *
          (θInf P R ζ (ε₀ + P.W ζ))⁻¹) atTop (𝓝 (θInf P R (P.ζa ε₀) ε₀)) := by
        simpa using htend_θInf_ζa.mul ((tendsto_θInf_along_W P R hε₀).inv₀ one_ne_zero)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop P.ζMin, hev_m] with ζ hζ hε_m
      have hε_pos : 0 < ε₀ + P.W ζ := by linarith [min_le_right ((ε₀ - P.W s₀) / 2) (ε₀ / 2)]
      have hζa_le : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
        (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
      have hmul := θ_mul_θInf P R hε_pos le_rfl hζa_le
      rw [← hmul, mul_inv_cancel_right₀ (θInf_pos P R ζ _).ne']
    have htend_θ_s_ζ : Tendsto (fun ζ => θ P R s ζ (ε₀ + P.W ζ))
        atTop (𝓝 (θInf P R s ε₀)) := by
      have h1 : Tendsto (fun ζ => θInf P R s (ε₀ + P.W ζ) *
          (θInf P R ζ (ε₀ + P.W ζ))⁻¹) atTop (𝓝 (θInf P R s ε₀)) := by
        simpa using htend_θInf_s.mul ((tendsto_θInf_along_W P R hε₀).inv₀ one_ne_zero)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop P.ζMin, hev_m, hev_ζa] with ζ hζ hε_m hζa_lt
      have hε_pos : 0 < ε₀ + P.W ζ := by linarith [min_le_right ((ε₀ - P.W s₀) / 2) (ε₀ / 2)]
      have hζa_le : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
        (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
      have hmul := θ_mul_θInf P R hε_pos (lt_trans hζa_lt (mem_Ioi.mp hs)).le hζa_le
      rw [← hmul, mul_inv_cancel_right₀ (θInf_pos P R ζ _).ne']
    have htend_K : Tendsto (fun ζ => Kplus P R ζ s (ε₀ + P.W ζ)) atTop
        (𝓝 (μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀))) := by
      have hsum := ((htend_θ_ζa_ζ.mul htend_θ_ζa_s).mul htend_μ).add (htend_θ_s_ζ.mul htend_μ)
      have heq : θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀ * μ P R s ε₀ +
          θInf P R s ε₀ * μ P R s ε₀ =
          μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) := by ring
      rw [heq] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (max s P.ζMin), hev_m, hev_ζa] with ζ hζ hε_m hζa_lt
      have hε_pos : 0 < ε₀ + P.W ζ := by linarith [min_le_right ((ε₀ - P.W s₀) / 2) (ε₀ / 2)]
      have hs_lt_ζ : s < ζ := lt_of_le_of_lt (le_max_left _ _) hζ
      have hsa : P.ζa (ε₀ + P.W ζ) < s := lt_trans hζa_lt (mem_Ioi.mp hs)
      rw [Kplus_of_pos P R hε_pos (le_trans hsa.le hs_lt_ζ.le)]
      simp [hsa, hs_lt_ζ]
    have htend_M : Tendsto (fun ζ => energyMaxwellian P s (ε₀ + P.W ζ))
        atTop (𝓝 (energyMaxwellian P s ε₀)) := by
      have hfun : (fun ζ => energyMaxwellian P s (ε₀ + P.W ζ)) =
          fun ζ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ε₀ + P.W ζ) + P.W s) :=
        funext fun ζ => energyMaxwellian_def P s (ε₀ + P.W ζ)
      rw [hfun, energyMaxwellian_def]
      exact tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp (htend_ε.neg.add tendsto_const_nhds))
    exact (htend_K.mul tendsto_const_nhds).mul htend_M

/-- Far-field outgoing limit in `(ζ, c_z)` coordinates (Theorem 1): under continuity of `F_∞`
on `(-∞, 0)`, for every `c_z > 0`, `FLim ζ c_z` converges as `ζ → +∞` to the explicit formula
at `ε₀ = c_z² / 2`. -/
theorem tendsto_FLim_atTop_pos (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hFinf_meas : Measurable Finf) (hFinf_cont : ContinuousOn Finf (Iio 0)) (hA : 0 ≤ A)
    (hFinf : ∀ ε > 0, 0 ≤ Finf (-Real.sqrt (2 * ε)) ∧
      Finf (-Real.sqrt (2 * ε)) ≤ A * Real.exp (-ε) / Real.sqrt (2 * Real.pi))
    {cz : ℝ} (hcz : 0 < cz) :
    let ε₀ := cz ^ 2 / 2
    Tendsto (fun ζ => FLim P R Finf ζ cz) atTop
      (𝓝 ((θInf P R (P.ζa ε₀) ε₀) ^ 2 * Finf (-cz) +
        ∫ s in Ioi (P.ζa ε₀),
          μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
            nLim P R Finf s * energyMaxwellian P s ε₀)) := by
  dsimp only
  set ε₀ : ℝ := cz ^ 2 / 2
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀_lo : P.WMin < ε₀ := lt_trans P.WMin_neg' hε₀
  have htend_ε : Tendsto (fun ζ => ε₀ + P.W ζ) atTop (𝓝 ε₀) := by
    simpa using tendsto_const_nhds.add P.tendsto_atTop
  have hev_ε : ∀ᶠ ζ in atTop, ε₀ / 2 < ε₀ + P.W ζ :=
    htend_ε.eventually (Ioi_mem_nhds (by linarith))
  -- Part 1: convergence of the boundary-reflection term.
  have htend_term1 : Tendsto (fun ζ =>
      θ P R (P.ζa (ε₀ + P.W ζ)) ζ (ε₀ + P.W ζ) *
        θInf P R (P.ζa (ε₀ + P.W ζ)) (ε₀ + P.W ζ) *
        Finf (-Real.sqrt (2 * (ε₀ + P.W ζ))))
      atTop (𝓝 ((θInf P R (P.ζa ε₀) ε₀) ^ 2 * Finf (-cz))) := by
    have htend_θInf_ζa : Tendsto (fun ζ => θInf P R (P.ζa (ε₀ + P.W ζ)) (ε₀ + P.W ζ))
        atTop (𝓝 (θInf P R (P.ζa ε₀) ε₀)) :=
      (continuousAt_θInf_ζa P R hε₀).tendsto.comp htend_ε
    have htend_θ_ζa_ζ : Tendsto (fun ζ => θ P R (P.ζa (ε₀ + P.W ζ)) ζ (ε₀ + P.W ζ))
        atTop (𝓝 (θInf P R (P.ζa ε₀) ε₀)) := by
      have h1 : Tendsto (fun ζ => θInf P R (P.ζa (ε₀ + P.W ζ)) (ε₀ + P.W ζ) *
          (θInf P R ζ (ε₀ + P.W ζ))⁻¹) atTop (𝓝 (θInf P R (P.ζa ε₀) ε₀)) := by
        simpa using htend_θInf_ζa.mul ((tendsto_θInf_along_W P R hε₀).inv₀ one_ne_zero)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop P.ζMin, hev_ε] with ζ hζ hε_gt
      have hε_pos : 0 < ε₀ + P.W ζ := by linarith
      have hζa_le : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
        (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
      have hmul := θ_mul_θInf P R hε_pos le_rfl hζa_le
      rw [← hmul, mul_inv_cancel_right₀ (θInf_pos P R ζ _).ne']
    have htend_arg : Tendsto (fun ζ => -Real.sqrt (2 * (ε₀ + P.W ζ))) atTop (𝓝 (-cz)) := by
      have h1 : Tendsto (fun ζ => -Real.sqrt (2 * (ε₀ + P.W ζ))) atTop
          (𝓝 (-Real.sqrt (2 * ε₀))) :=
        (Real.continuous_sqrt.tendsto (2 * ε₀)).comp (tendsto_const_nhds.mul htend_ε) |>.neg
      have heq : -Real.sqrt (2 * ε₀) = -cz := by
        rw [show 2 * ε₀ = cz ^ 2 by dsimp [ε₀]; ring, Real.sqrt_sq hcz.le]
      rwa [heq] at h1
    have htend_Finf : Tendsto (fun ζ => Finf (-Real.sqrt (2 * (ε₀ + P.W ζ))))
        atTop (𝓝 (Finf (-cz))) :=
      (hFinf_cont.continuousAt (Iio_mem_nhds (neg_lt_zero.mpr hcz))).tendsto.comp htend_arg
    simpa [sq] using (htend_θ_ζa_ζ.mul htend_θInf_ζa).mul htend_Finf
  -- Part 2: convergence of the collision integral via the `δ`-cutoff around `ζ_a(ε₀)`.
  let g₀ : ℝ → ℝ := fun s =>
    μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀) *
      nLim P R Finf s * energyMaxwellian P s ε₀
  have hg₀_int : IntegrableOn g₀ (Ioi (P.ζa ε₀)) :=
    integrableOn_outgoing_limit_integrand P R hFinf_meas hA hFinf hε₀
  have hn_meas := measurable_nLim P R hFinf_meas
  have hn_abs : ∀ s > 0, |nLim P R Finf s| ≤ A * Real.exp (-P.W s) := fun s _ => by
    rw [abs_of_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)]
    exact nLim_le_bound P R hFinf_meas hA hFinf s
  have htend_term2 : Tendsto (fun ζ => ∫ s in Ioi (0 : ℝ),
      Kplus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ))
      atTop (𝓝 (∫ s in Ioi (P.ζa ε₀), g₀ s)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set M₀ : ℝ := A / Real.sqrt (2 * Real.pi)
    set C₁ : ℝ := 2 * (R.τ 0)⁻¹ * Real.sqrt (P.ζMin / (2 * (-P.WMin)))
    set C₂ : ℝ := 2 * M₀ * C₁ + 1
    have hC₁_pos : 0 < C₁ := by
      have : 0 < -P.WMin := neg_pos.mpr P.WMin_neg'
      have := P.ζMin_pos; have := R.τ_zero_pos; positivity
    have hC₂_pos : 0 < C₂ := by positivity
    set δ : ℝ := min ((P.ζMin - P.ζa ε₀) / 2) ((η / (4 * C₂)) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by linarith [P.ζa_lt_ζMin hε₀_lo]) (by positivity)
    set s₀ : ℝ := P.ζa ε₀ + δ
    have hs₀_gt : P.ζa ε₀ < s₀ := by dsimp [s₀]; linarith
    have hs₀_le : s₀ ≤ P.ζMin := by
      dsimp [s₀]; linarith [min_le_left ((P.ζMin - P.ζa ε₀) / 2) ((η / (4 * C₂)) ^ 2)]
    have htail_bd : 2 * M₀ * C₁ * Real.sqrt δ ≤ η / 4 := by
      have hδ_le : δ ≤ (η / (4 * C₂)) ^ 2 :=
        min_le_right ((P.ζMin - P.ζa ε₀) / 2) ((η / (4 * C₂)) ^ 2)
      calc 2 * M₀ * C₁ * Real.sqrt δ ≤ C₂ * Real.sqrt δ := by
            have hsqrt_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
            nlinarith
        _ ≤ C₂ * Real.sqrt ((η / (4 * C₂)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ_le) hC₂_pos.le
        _ = C₂ * (η / (4 * C₂)) := by rw [Real.sqrt_sq (by positivity)]
        _ = η / 4 := by field_simp [hC₂_pos.ne']
    have htend_s₀ := tendsto_outgoing_integral_Ioi_fixed P R hFinf_meas hA hFinf hε₀ hs₀_gt
    have hev_s₀ : ∀ᶠ ζ in atTop,
        |(∫ s in Ioi s₀, Kplus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s *
            energyMaxwellian P s (ε₀ + P.W ζ)) - ∫ s in Ioi s₀, g₀ s| < η / 3 := by
      simpa [Real.dist_eq, g₀] using Metric.tendsto_nhds.mp htend_s₀ (η / 3) (by linarith)
    have hev_ζa : ∀ᶠ ζ in atTop, P.ζa (ε₀ + P.W ζ) < s₀ :=
      ((P.continuousOn_ζa.continuousAt (Ici_mem_nhds hε₀_lo)).tendsto.comp
        htend_ε).eventually (Iio_mem_nhds hs₀_gt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_gt_atTop P.ζMin).and (hev_ε.and (hev_ζa.and hev_s₀)))
    refine ⟨N, fun ζ hζN => ?_⟩
    obtain ⟨hζ_gt, hε_gt, hζa_lt, hs₀_dist⟩ := hN ζ hζN
    have hε_pos : 0 < ε₀ + P.W ζ := by linarith
    have hWζ_neg : P.W ζ < 0 := P.W_neg_of_ge_ζMin hζ_gt.le
    have hζa_gt : P.ζa ε₀ < P.ζa (ε₀ + P.W ζ) :=
      P.strictAntiOn_ζa (lt_trans P.WMin_neg' hε_pos).le hε₀_lo.le (by linarith)
    have hζa_le : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
      (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ_gt).le
    have ha_pos := P.ζa_pos (lt_trans P.WMin_neg' hε_pos).le
    let fζ : ℝ → ℝ := fun s =>
      Kplus P R ζ s (ε₀ + P.W ζ) * nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ)
    have hfζ_int : IntegrableOn fζ (Ioi 0) :=
      integrableOn_Kplus_mul P R hn_meas hn_abs ζ (ε₀ + P.W ζ)
    have hfζ_eq : ∫ s in Ioi (0 : ℝ), fζ s =
        (∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s) + ∫ s in Ioi s₀, fζ s := by
      have hzero : ∫ s in Ioi (0 : ℝ), fζ s = ∫ s in Ioi (P.ζa (ε₀ + P.W ζ)), fζ s := by
        have hind : ∀ s ∈ Ioi (0 : ℝ),
            fζ s = (Ioi (P.ζa (ε₀ + P.W ζ))).indicator fζ s := fun s _ => by
          rw [indicator_apply]
          split_ifs with hs
          · rfl
          · have hnot : ¬ (P.ζa (ε₀ + P.W ζ) < s) := hs
            dsimp [fζ]; rw [Kplus_of_pos P R hε_pos hζa_le]; simp [hnot]
        rw [setIntegral_congr_fun measurableSet_Ioi hind,
          setIntegral_indicator measurableSet_Ioi,
          inter_eq_self_of_subset_right (Ioi_subset_Ioi ha_pos.le)]
      have hdisj : Disjoint (Ioc (P.ζa (ε₀ + P.W ζ)) s₀) (Ioi s₀) :=
        Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
      rw [hzero, ← Ioc_union_Ioi_eq_Ioi hζa_lt.le,
        setIntegral_union hdisj measurableSet_Ioi
          (hfζ_int.mono_set (fun _ hx => lt_trans ha_pos hx.1))
          (hfζ_int.mono_set (Ioi_subset_Ioi (lt_trans ha_pos hζa_lt).le)),
        integral_Ioc_eq_integral_Ioo]
    have hg₀_eq : ∫ s in Ioi (P.ζa ε₀), g₀ s =
        (∫ s in Ioo (P.ζa ε₀) s₀, g₀ s) + ∫ s in Ioi s₀, g₀ s := by
      have hdisj : Disjoint (Ioc (P.ζa ε₀) s₀) (Ioi s₀) :=
        Set.disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy
      rw [← Ioc_union_Ioi_eq_Ioi hs₀_gt.le,
        setIntegral_union hdisj measurableSet_Ioi
          (hg₀_int.mono_set Ioc_subset_Ioi_self) (hg₀_int.mono_set (Ioi_subset_Ioi hs₀_gt.le)),
        integral_Ioc_eq_integral_Ioo]
    have hnn_f : 0 ≤ ∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s :=
      setIntegral_nonneg measurableSet_Ioo fun s _ =>
        mul_nonneg (mul_nonneg (Kplus_nonneg P R ζ s _) (nLim_nonneg P R hFinf_meas hA hFinf s))
          (energyMaxwellian_pos P s _).le
    have hle_f : ∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s ≤ η / 4 := by
      have hμ_int : IntegrableOn (fun s => (2 * M₀) * μ P R s (ε₀ + P.W ζ))
          (Ioo (P.ζa (ε₀ + P.W ζ)) s₀) :=
        ((integrableOn_μ_Ioo_left P R (lt_trans P.WMin_neg' hε_pos)).mono_set
          (Ioo_subset_Ioo_right hs₀_le)).const_mul _
      have hmono : ∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s ≤
          (2 * M₀) * ∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, μ P R s (ε₀ + P.W ζ) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hfζ_int.mono_set (fun _ hx => lt_trans ha_pos hx.1))
          hμ_int measurableSet_Ioo fun s hs => ?_
        have hK := Kplus_le_two_mul_μ_of_pos P R hε_pos hζa_le hs.1
        have hnm : nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ) ≤ M₀ := by
          refine (nLim_mul_energyMaxwellian_le P R hFinf_meas hA hFinf s (ε₀ + P.W ζ)).trans ?_
          have hexp : Real.exp (-(ε₀ + P.W ζ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
        calc fζ s = Kplus P R ζ s (ε₀ + P.W ζ) *
              (nLim P R Finf s * energyMaxwellian P s (ε₀ + P.W ζ)) := by dsimp [fζ]; ring
          _ ≤ (2 * μ P R s (ε₀ + P.W ζ)) * M₀ :=
              mul_le_mul hK hnm
                (mul_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)
                  (energyMaxwellian_pos P s _).le)
                (mul_nonneg zero_le_two (μ_nonneg P R (lt_trans ha_pos hs.1).le))
          _ = 2 * M₀ * μ P R s (ε₀ + P.W ζ) := by ring
      have hsub_le : s₀ - P.ζa (ε₀ + P.W ζ) ≤ δ := by dsimp [s₀]; linarith
      calc ∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s
          ≤ (2 * M₀) * (C₁ * Real.sqrt (s₀ - P.ζa (ε₀ + P.W ζ))) :=
            hmono.trans (mul_le_mul_of_nonneg_left
              (integral_μ_Ioo_ζa_le P R hε_pos hζa_lt.le hs₀_le) (by positivity))
        _ ≤ (2 * M₀) * (C₁ * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_le) hC₁_pos.le) (by positivity)
        _ = 2 * M₀ * C₁ * Real.sqrt δ := by ring
        _ ≤ η / 4 := htail_bd
    have hnn_g : 0 ≤ ∫ s in Ioo (P.ζa ε₀) s₀, g₀ s :=
      setIntegral_nonneg measurableSet_Ioo fun s hs =>
        mul_nonneg (mul_nonneg
          (mul_nonneg (μ_nonneg P R (lt_trans (P.ζa_pos hε₀_lo.le) hs.1).le)
            (add_nonneg (θInf_pos _ _ _ _).le
              (mul_nonneg (θInf_pos _ _ _ _).le (θ_pos _ _ _ _ _).le)))
          (nLim_nonneg P R hFinf_meas hA hFinf s)) (energyMaxwellian_pos P s ε₀).le
    have hle_g : ∫ s in Ioo (P.ζa ε₀) s₀, g₀ s ≤ η / 4 := by
      have ha₀ := P.ζa_pos hε₀_lo.le
      have hμ_int : IntegrableOn (fun s => (2 * M₀) * μ P R s ε₀) (Ioo (P.ζa ε₀) s₀) :=
        ((integrableOn_μ_Ioo_left P R hε₀_lo).mono_set (Ioo_subset_Ioo_right hs₀_le)).const_mul _
      have hmono : ∫ s in Ioo (P.ζa ε₀) s₀, g₀ s ≤
          (2 * M₀) * ∫ s in Ioo (P.ζa ε₀) s₀, μ P R s ε₀ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hg₀_int.mono_set Ioo_subset_Ioi_self)
          hμ_int measurableSet_Ioo fun s hs => ?_
        have hμ_nn : 0 ≤ μ P R s ε₀ := μ_nonneg P R (lt_trans ha₀ hs.1).le
        have hfac : θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ * θ P R (P.ζa ε₀) s ε₀ ≤ 2 := by
          have h1 := (θInf_lt_one P R hε₀ hs.1.le).le
          have h2 := (θInf_lt_one P R hε₀ le_rfl).le
          have h3 : θ P R (P.ζa ε₀) s ε₀ ≤ 1 := θ_le_one_of_le P R hs.1.le ha₀.le
          nlinarith [θInf_pos P R (P.ζa ε₀) ε₀, θ_pos P R (P.ζa ε₀) s ε₀]
        have hnm : nLim P R Finf s * energyMaxwellian P s ε₀ ≤ M₀ := by
          refine (nLim_mul_energyMaxwellian_le P R hFinf_meas hA hFinf s ε₀).trans ?_
          have hexp : Real.exp (-ε₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
        calc g₀ s = (μ P R s ε₀ * (θInf P R s ε₀ + θInf P R (P.ζa ε₀) ε₀ *
              θ P R (P.ζa ε₀) s ε₀)) * (nLim P R Finf s * energyMaxwellian P s ε₀) := by
              dsimp [g₀]; ring
          _ ≤ (μ P R s ε₀ * 2) * M₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac hμ_nn) hnm
                (mul_nonneg (nLim_nonneg P R hFinf_meas hA hFinf s)
                  (energyMaxwellian_pos P s ε₀).le) (by positivity)
          _ = 2 * M₀ * μ P R s ε₀ := by ring
      calc ∫ s in Ioo (P.ζa ε₀) s₀, g₀ s
          ≤ (2 * M₀) * (C₁ * Real.sqrt (s₀ - P.ζa ε₀)) :=
            hmono.trans (mul_le_mul_of_nonneg_left
              (integral_μ_Ioo_ζa_le P R hε₀ hs₀_gt.le hs₀_le) (by positivity))
        _ = 2 * M₀ * C₁ * Real.sqrt δ := by simp only [s₀, add_sub_cancel_left]; ring
        _ ≤ η / 4 := htail_bd
    rw [Real.dist_eq]
    change |(∫ s in Ioi (0 : ℝ), fζ s) - ∫ s in Ioi (P.ζa ε₀), g₀ s| < η
    rw [hfζ_eq, hg₀_eq]
    have htri : |((∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s) + ∫ s in Ioi s₀, fζ s) -
        ((∫ s in Ioo (P.ζa ε₀) s₀, g₀ s) + ∫ s in Ioi s₀, g₀ s)| ≤
        |∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s| + |∫ s in Ioo (P.ζa ε₀) s₀, g₀ s| +
        |(∫ s in Ioi s₀, fζ s) - ∫ s in Ioi s₀, g₀ s| := by
      set a1 := ∫ s in Ioo (P.ζa (ε₀ + P.W ζ)) s₀, fζ s
      set a2 := ∫ s in Ioo (P.ζa ε₀) s₀, g₀ s
      set b1 := ∫ s in Ioi s₀, fζ s
      set b2 := ∫ s in Ioi s₀, g₀ s
      calc |(a1 + b1) - (a2 + b2)| = |(a1 - a2) + (b1 - b2)| := by ring_nf
        _ ≤ |a1 - a2| + |b1 - b2| := abs_add_le _ _
        _ ≤ |a1| + |a2| + |b1 - b2| := by linarith [abs_sub a1 a2]
    rw [abs_of_nonneg hnn_f, abs_of_nonneg hnn_g] at htri
    linarith
  refine (htend_term1.add htend_term2).congr' ?_
  filter_upwards [eventually_gt_atTop P.ζMin, hev_ε] with ζ hζ hε_gt
  have hζ_pos : 0 < ζ := lt_trans P.ζMin_pos hζ
  have hε_pos : 0 < ε₀ + P.W ζ := by linarith
  have hζa : P.ζa (ε₀ + P.W ζ) ≤ ζ :=
    (lt_trans (P.ζa_lt_ζMin (lt_trans P.WMin_neg' hε_pos)) hζ).le
  rw [FLim_def, ite_eq_left_iff.mpr (fun h => absurd hζ_pos h), fromEnergy_eq,
    ite_eq_left_iff.mpr (fun h => absurd hcz.le h),
    FplusLim_eq_step P R hFinf_meas hA hFinf, FplusStep_def]
  simp only [ε₀, hε_pos, hζa, and_self, ↓reduceIte]

/-! ### 4. Main Theorem 1 (`thm-exist`) and Discontinuous-`F_∞` Counterexample -/

/-- Theorem 1 (`thm-exist`, Section 3.1): under `0 ≤ F_∞(c_z) ≤ (A / √(2π)) exp(-c_z² / 2)` for
`c_z < 0` with `F_∞` measurable and continuous on `(-∞, 0)`, the half-space problem (HS-2) admits
a solution `F` satisfying `0 ≤ F(ζ, c_z) ≤ C e^{-W(ζ)} 𝓜(c_z)`, unique among Maxwellian-bounded
solutions off the separatrix and potential minimum (and a.e. for every `ζ > 0` with identical
density), and the outgoing limit `lim_{ζ → +∞} F(ζ, c_z)` exists for every `c_z > 0`. -/
theorem thm_exist (P : Potential) (R : RelaxationTime) {Finf : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hFinf_meas : Measurable Finf) (hFinf_cont : ContinuousOn Finf (Iio 0))
    (hFinf : ∀ cz < 0, 0 ≤ Finf cz ∧
      Finf cz ≤ (A / Real.sqrt (2 * Real.pi)) * Real.exp (-cz ^ 2 / 2)) :
    ∃ F : ℝ → ℝ → ℝ,
      IsSolutionHS2 P R Finf F ∧
      (∃ C, ∀ ζ > 0, ∀ cz, 0 ≤ F ζ cz ∧ F ζ cz ≤ C * eqMaxwellian P ζ cz) ∧
      (∀ F' : ℝ → ℝ → ℝ, IsSolutionHS2 P R Finf F' →
        (∃ C', ∀ ζ > 0, ∀ cz, |F' ζ cz| ≤ C' * eqMaxwellian P ζ cz) →
        (∀ ζ > 0, ∀ cz, cz ^ 2 / 2 + P.W ζ ≠ 0 → (ζ, cz) ≠ (P.ζMin, 0) →
          F' ζ cz = F ζ cz) ∧
        (∀ ζ > 0, (∫ cz, F' ζ cz) = ∫ cz, F ζ cz) ∧
        (∀ ζ > 0, F' ζ =ᵐ[volume] F ζ)) ∧
      (∀ cz > 0, ∃ L, Tendsto (fun ζ => F ζ cz) atTop (𝓝 L)) := by
  have hFinf_e := Finf_energy_bound_of_cz_bound hFinf
  have hsol := isSolutionHS2_FLim P R hFinf_meas hFinf_cont hA.le hFinf_e
  have hbdd : ∃ C, ∀ ζ > 0, ∀ cz, |FLim P R Finf ζ cz| ≤ C * eqMaxwellian P ζ cz :=
    ⟨A, fun ζ hζ cz => by
      rw [abs_of_nonneg (FLim_nonneg P R hFinf_meas hA.le hFinf_e ζ cz)]
      exact FLim_le_bound P R hFinf_meas hA.le hFinf_e hζ cz⟩
  refine ⟨FLim P R Finf, hsol,
    ⟨A, fun ζ hζ cz => ⟨FLim_nonneg P R hFinf_meas hA.le hFinf_e ζ cz,
      FLim_le_bound P R hFinf_meas hA.le hFinf_e hζ cz⟩⟩,
    fun F' hsol' hbdd' => lem_unique P R hsol' hsol hbdd' hbdd,
    fun cz hcz => ⟨_, tendsto_FLim_atTop_pos P R hFinf_meas hFinf_cont hA.le hFinf_e hcz⟩⟩

/-- Counterexample showing that continuity of `F_∞` on `(-∞, 0)` is necessary for the fixed-`c_z`
incoming boundary condition (23d) in (HS-2): for any potential `P` and relaxation time `R`, the
discontinuous step-Maxwellian datum `F_∞(c_z) = 1_{c_z ≤ -1} 𝓜(c_z)` satisfies the measurability
and Maxwellian upper-bound hypotheses of Theorem 1 with `A = 1`, yet (HS-2) admits no
Maxwellian-bounded solution. -/
theorem counterexample_thm_exist_discontinuous (P : Potential) (R : RelaxationTime) :
    let Finf_step : ℝ → ℝ := fun cz => if cz ≤ -1 then maxwellian1D cz else 0
    Measurable Finf_step ∧
    (∀ cz : ℝ, 0 ≤ Finf_step cz ∧
      Finf_step cz ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-cz ^ 2 / 2)) ∧
    ¬ ∃ F : ℝ → ℝ → ℝ, IsSolutionHS2 P R Finf_step F ∧
      ∃ C, ∀ ζ > 0, ∀ cz, |F ζ cz| ≤ C * eqMaxwellian P ζ cz := by
  dsimp only
  let Finf_step : ℝ → ℝ := fun cz => if cz ≤ -1 then maxwellian1D cz else 0
  have hmeas_maxw : Measurable maxwellian1D := by
    have hfun : maxwellian1D = fun cz => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-cz ^ 2 / 2) :=
      funext maxwellian1D_def
    rw [hfun]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp
      (((measurable_id.pow_const 2).neg).div_const 2))
  have hmeas_step : Measurable Finf_step :=
    Measurable.ite measurableSet_Iic hmeas_maxw measurable_const
  have hbd_step : ∀ cz : ℝ, 0 ≤ Finf_step cz ∧
      Finf_step cz ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-cz ^ 2 / 2) := fun cz => by
    dsimp [Finf_step]
    have hM_eq : maxwellian1D cz = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-cz ^ 2 / 2) := by
      rw [maxwellian1D_def, one_div]
    split_ifs
    · exact ⟨(maxwellian1D_pos cz).le, hM_eq.le⟩
    · exact ⟨le_rfl, hM_eq ▸ (maxwellian1D_pos cz).le⟩
  refine ⟨hmeas_step, hbd_step, ?_⟩
  rintro ⟨F, hF, C, hC⟩
  have hFinf_e : ∀ ε > 0, 0 ≤ Finf_step (-Real.sqrt (2 * ε)) ∧
      Finf_step (-Real.sqrt (2 * ε)) ≤ 1 * Real.exp (-ε) / Real.sqrt (2 * Real.pi) :=
    Finf_energy_bound_of_cz_bound (fun cz _ => hbd_step cz)
  have hsol_lim := isSolutionHS3_lim P R hmeas_step zero_le_one hFinf_e
  have hbdd_lim : ∃ C', ∀ ζ > 0, ∀ ε > P.W ζ,
      |FplusLim P R Finf_step ζ ε| ≤ C' * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) ∧
      |FminusLim P R Finf_step ζ ε| ≤ C' * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) := by
    refine ⟨1, fun ζ _ ε _ => ?_⟩
    rw [abs_of_nonneg (FplusLim_nonneg P R hmeas_step zero_le_one hFinf_e ζ ε),
      abs_of_nonneg (FminusLim_nonneg P R hmeas_step zero_le_one hFinf_e ζ ε)]
    have heq : 1 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-ε) =
        1 * Real.exp (-ε) / Real.sqrt (2 * Real.pi) := by ring
    rw [heq]
    exact ⟨FplusLim_le_bound P R hmeas_step zero_le_one hFinf_e ζ ε,
      FminusLim_le_bound P R hmeas_step zero_le_one hFinf_e ζ ε⟩
  obtain ⟨_, hF_eq⟩ := lem_unique_hs3 P R hF.hs3 hsol_lim
    ⟨C, energy_bound_of_eqMaxwellian_bound hC⟩ hbdd_lim
  have hε₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have htend_ε : Tendsto (fun ζ => (1 / 2 : ℝ) + P.W ζ) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using tendsto_const_nhds.add P.tendsto_atTop
  have hev_ε : ∀ᶠ ζ in atTop, (1 / 4 : ℝ) < (1 / 2 : ℝ) + P.W ζ :=
    htend_ε.eventually (Ioi_mem_nhds (by norm_num))
  have htend_zero : Tendsto (fun ζ => F ζ (-1)) atTop (𝓝 0) := by
    refine (tendsto_Kminus_integral_along_W P R hmeas_step zero_le_one hFinf_e hε₀).congr' ?_
    filter_upwards [eventually_gt_atTop P.ζMin, hev_ε] with ζ hζ hε_gt
    set ε : ℝ := (1 / 2 : ℝ) + P.W ζ
    have hε_pos : 0 < ε := by linarith
    have hε_lo : P.WMin < ε := lt_trans P.WMin_neg' hε_pos
    have hWζ_neg : P.W ζ < 0 := P.W_neg_of_ge_ζMin hζ.le
    have hζa_le : P.ζa ε ≤ ζ := (lt_trans (P.ζa_lt_ζMin hε_lo) hζ).le
    have hstep0 : Finf_step (-Real.sqrt (2 * ε)) = 0 := by
      have h2ε : 2 * ε < 1 := by dsimp [ε]; linarith
      have hsqrt_lt : Real.sqrt (2 * ε) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by linarith) h2ε
      have hnot : ¬ (-Real.sqrt (2 * ε) ≤ -1) := by linarith
      dsimp [Finf_step]; exact ite_eq_right_iff.mpr fun h => absurd h hnot
    have hF_eq_Fm : F ζ (-1) = FminusLim P R Finf_step ζ ε := by
      have huniq := (hF_eq ε hε_lo hε_pos.ne' ζ hζa_le
        (fun h => absurd h (not_lt.mpr hε_pos.le))).2
      have harg : -Real.sqrt (2 * (ε - P.W ζ)) = -1 := by
        rw [show 2 * (ε - P.W ζ) = 1 by dsimp [ε]; ring, Real.sqrt_one]
      rw [toEnergyMinus_eq, harg] at huniq
      exact huniq
    rw [hF_eq_Fm, FminusLim_eq_step P R hmeas_step zero_le_one hFinf_e ζ ε, FminusStep_def]
    simp only [hε_pos, hζa_le, and_self, ↓reduceIte, hstep0, mul_zero, zero_add]
  have htend_val : Tendsto (fun ζ => F ζ (-1)) atTop (𝓝 (Finf_step (-1))) :=
    hF.bc_inf_cz (-1) (by norm_num)
  have heq0 : (0 : ℝ) = Finf_step (-1) := tendsto_nhds_unique htend_zero htend_val
  have hpos : 0 < Finf_step (-1) := by
    dsimp [Finf_step]; simp only [le_refl, ↓reduceIte]; exact maxwellian1D_pos (-1)
  linarith

end Papers.arxiv_2404_09099

end
