module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghdad Saeedian, Chengyi Tu, Fabio
   Menegazzo, Paolo D'Odorico, Sandro Azaele, Samir Suweis, "Modelling co-evolution of resource
   feedback and social network dynamics in human-environmental systems", arXiv:2403.10938 (v1),
   https://arxiv.org/abs/2403.10938v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10938.Defs
public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resource Dynamics and No-Social (`NS`) Coupled ODE System

Formalizes the logistic common-pool resource dynamics (Section 2.1), the Euler update step
(Section 2.4), exponential depletion and sustainability bounds, the cooperator-majority depletion
threshold (Section 3.5, Appendix F), and well-posedness, box invariance, equilibria, and global
exponential convergence of the no-social (`NS`) coupled ODE system (Section 3.1) under standard
Lean axioms.

## Source correspondence

Formalizes `Draft.tex` (`arXiv:2403.10938v1`): Section 2.1,
Section 2.4, Section 3.1, Section 3.5, and Appendix F.

## Formalization notes

- `effectiveGrowthRate_endpoint_boundary` witnesses the boundary equalities at `x = 0` and `x = 1`
  for `effectiveGrowthRate` and `effectiveCarryingCapacity` on the valid parameter vector
  `ResourceParams.unit (1 / 2) (3 / 2)`, complementing the non-strict (`0 ≤ x ≤ 1`) and strict
  (`0 < x < 1`) bounds for `Draft.tex:222, 224`.
- `nsCoopSteady_unit_boundary` records that `nsCoopSteady 0 1 = 1 / 2` under
  `(ResourceParams.unit 0 1).IsValid`, complementing the sharp strict threshold
  `1 / 2 < nsCoopSteady eC eD ↔ 1 < eD` for the Section 3.1 steady state.
-/

namespace Papers.arxiv_2403_10938

open Filter Set Topology

public section

noncomputable section

/-! ### 1. Unit Resource Parameters and Effective Logistic Form -/

/-- Unit-normalized resource parameters `(T = 1, K = 1, eC, eD)`. -/
def ResourceParams.unit (eC eD : ℝ) : ResourceParams := ⟨1, 1, eC, eD⟩

/-- Definitional unfolding of `ResourceParams.unit`. -/
theorem ResourceParams.unit_def (eC eD : ℝ) :
    ResourceParams.unit eC eD = ⟨1, 1, eC, eD⟩ := by rfl

@[simp] theorem ResourceParams.unit_T (eC eD : ℝ) : (ResourceParams.unit eC eD).T = 1 := by rfl
@[simp] theorem ResourceParams.unit_K (eC eD : ℝ) : (ResourceParams.unit eC eD).K = 1 := by rfl
@[simp] theorem ResourceParams.unit_eC (eC eD : ℝ) : (ResourceParams.unit eC eD).eC = eC := by rfl
@[simp] theorem ResourceParams.unit_eD (eC eD : ℝ) : (ResourceParams.unit eC eD).eD = eD := by rfl

/-- Validity characterization for `ResourceParams.unit`. -/
theorem ResourceParams.isValid_unit_iff (eC eD : ℝ) :
    (ResourceParams.unit eC eD).IsValid ↔ 0 ≤ eC ∧ eC < 1 ∧ 1 ≤ eD := by
  rw [ResourceParams.isValid_def]
  simp only [unit_T, unit_K, unit_eC, unit_eD, zero_lt_one, true_and]

/-- `ResourceParams.unit eC eD` satisfies `ResourceParams.IsValid` whenever `0 ≤ eC < 1 ≤ eD`. -/
theorem ResourceParams.isValid_unit {eC eD : ℝ} (heC0 : 0 ≤ eC) (heC1 : eC < 1)
    (heD1 : 1 ≤ eD) : (ResourceParams.unit eC eD).IsValid :=
  (ResourceParams.isValid_unit_iff eC eD).mpr ⟨heC0, heC1, heD1⟩

/-- Simplified form of the effective growth rate `T' = T - (x * eC + (1 - x) * eD)`. -/
theorem effectiveGrowthRate_eq {p : ResourceParams} (hT : p.T ≠ 0) (x : ℝ) :
    effectiveGrowthRate p x = p.T - (x * p.eC + (1 - x) * p.eD) := by
  rw [effectiveGrowthRate_def]; field_simp

/-- Simplified effective growth rate for unit parameters `T = K = 1`. -/
theorem effectiveGrowthRate_unit (eC eD x : ℝ) :
    effectiveGrowthRate (ResourceParams.unit eC eD) x = 1 - (x * eC + (1 - x) * eD) := by
  simpa using effectiveGrowthRate_eq (p := ResourceParams.unit eC eD) one_ne_zero x

/-- Simplified unnormalized resource RHS for unit parameters `T = K = 1`. -/
theorem resourceRHS_unit (eC eD x R : ℝ) :
    resourceRHS (ResourceParams.unit eC eD) x R = R * (1 - R - x * eC - (1 - x) * eD) := by
  rw [resourceRHS_def]; simp only [ResourceParams.unit_T, ResourceParams.unit_K,
    ResourceParams.unit_eC, ResourceParams.unit_eD]; ring

/-- Effective logistic form `T' * R * (1 - R / K')` when `T ≠ 0`, `K ≠ 0`, and `T' ≠ 0`. -/
theorem resourceRHS_eq_effective_logistic {p : ResourceParams} (hT : p.T ≠ 0) (hK : p.K ≠ 0)
    {x R : ℝ} (hTp : effectiveGrowthRate p x ≠ 0) :
    resourceRHS p x R = effectiveGrowthRate p x * R * (1 - R / effectiveCarryingCapacity p x) := by
  rw [effectiveGrowthRate_eq hT] at hTp
  have hfac : 1 - (x * p.eC + (1 - x) * p.eD) / p.T ≠ 0 := fun h ↦ hTp (by
    linarith only [(div_eq_one_iff_eq hT).mp (by linarith : (x * p.eC + (1 - x) * p.eD) / p.T = 1)])
  rw [resourceRHS_def, effectiveGrowthRate_def, effectiveCarryingCapacity_def]
  field_simp [hT, hK, hfac]; ring

/-- Quadratic decay form `-(T / K) * R ^ 2` when the effective growth rate vanishes (`T' = 0`). -/
theorem resourceRHS_zero_growth {p : ResourceParams} (hT : p.T ≠ 0) (hK : p.K ≠ 0)
    {x R : ℝ} (hTp : effectiveGrowthRate p x = 0) :
    resourceRHS p x R = -(p.T / p.K) * R ^ 2 := by
  rw [effectiveGrowthRate_eq hT] at hTp
  have hextr : x * p.eC + (1 - x) * p.eD = p.T := by linarith
  rw [resourceRHS_def, hextr]; field_simp; ring

/-- Bounds `T - eD ≤ effectiveGrowthRate p x ≤ T - eC` for `0 ≤ x ≤ 1` and `eC ≤ eD`. -/
theorem effectiveGrowthRate_bounds {p : ResourceParams} (hT : 0 < p.T) (he : p.eC ≤ p.eD)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    p.T - p.eD ≤ effectiveGrowthRate p x ∧ effectiveGrowthRate p x ≤ p.T - p.eC := by
  rw [effectiveGrowthRate_eq hT.ne']; constructor <;> nlinarith

/-- Strict bounds `T - eD < effectiveGrowthRate p x < T - eC` for `0 < x < 1` and `eC < eD`. -/
theorem effectiveGrowthRate_strict_bounds {p : ResourceParams} (hT : 0 < p.T) (he : p.eC < p.eD)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    p.T - p.eD < effectiveGrowthRate p x ∧ effectiveGrowthRate p x < p.T - p.eC := by
  rw [effectiveGrowthRate_eq hT.ne']; constructor <;> nlinarith

/-- Bounds `(1 - eD / T) * K ≤ effectiveCarryingCapacity p x ≤ (1 - eC / T) * K`. -/
theorem effectiveCarryingCapacity_bounds {p : ResourceParams} (hT : 0 < p.T) (hK : 0 ≤ p.K)
    (he : p.eC ≤ p.eD) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - p.eD / p.T) * p.K ≤ effectiveCarryingCapacity p x ∧
      effectiveCarryingCapacity p x ≤ (1 - p.eC / p.T) * p.K := by
  have hKeq : effectiveCarryingCapacity p x = (effectiveGrowthRate p x / p.T) * p.K := by
    rw [effectiveCarryingCapacity_def, effectiveGrowthRate_def]; field_simp
  obtain ⟨hlo, hhi⟩ := effectiveGrowthRate_bounds hT he hx0 hx1
  rw [hKeq, show (1 - p.eD / p.T) * p.K = ((p.T - p.eD) / p.T) * p.K by field_simp,
    show (1 - p.eC / p.T) * p.K = ((p.T - p.eC) / p.T) * p.K by field_simp]
  exact ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlo hT.le) hK,
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hhi hT.le) hK⟩

/-- Strict bounds `(1 - eD / T) * K < effectiveCarryingCapacity p x < (1 - eC / T) * K`. -/
theorem effectiveCarryingCapacity_strict_bounds {p : ResourceParams} (hT : 0 < p.T) (hK : 0 < p.K)
    (he : p.eC < p.eD) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (1 - p.eD / p.T) * p.K < effectiveCarryingCapacity p x ∧
      effectiveCarryingCapacity p x < (1 - p.eC / p.T) * p.K := by
  have hKeq : effectiveCarryingCapacity p x = (effectiveGrowthRate p x / p.T) * p.K := by
    rw [effectiveCarryingCapacity_def, effectiveGrowthRate_def]; field_simp
  obtain ⟨hlo, hhi⟩ := effectiveGrowthRate_strict_bounds hT he hx0 hx1
  rw [hKeq, show (1 - p.eD / p.T) * p.K = ((p.T - p.eD) / p.T) * p.K by field_simp,
    show (1 - p.eC / p.T) * p.K = ((p.T - p.eC) / p.T) * p.K by field_simp]
  exact ⟨mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlo hT) hK,
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hhi hT) hK⟩

/-- Boundary equalities at `x = 0` and `x = 1` for `effectiveGrowthRate` and
`effectiveCarryingCapacity` on the valid unit parameter vector
`ResourceParams.unit (1 / 2) (3 / 2)`. -/
theorem effectiveGrowthRate_endpoint_boundary :
    let p := ResourceParams.unit (1 / 2) (3 / 2)
    p.IsValid ∧
      effectiveGrowthRate p 0 = p.T - p.eD ∧
      effectiveGrowthRate p 1 = p.T - p.eC ∧
      effectiveCarryingCapacity p 0 = (1 - p.eD / p.T) * p.K ∧
      effectiveCarryingCapacity p 1 = (1 - p.eC / p.T) * p.K := by
  refine ⟨ResourceParams.isValid_unit (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [effectiveGrowthRate_def]; simp
  · rw [effectiveGrowthRate_def]; simp
  · rw [effectiveCarryingCapacity_def]; simp
  · rw [effectiveCarryingCapacity_def]; simp

/-- Normalized resource `R' = R / ((1 - eC / T) * K)` lies in `(0, 1]` iff
`0 < R ≤ (1 - eC / T) * K`. -/
theorem normalizedResource_mem_Ioc_iff {p : ResourceParams} (hT : 0 < p.T) (hK : 0 < p.K)
    (heC : p.eC < p.T) (R : ℝ) :
    (0 < normalizedResource p R ∧ normalizedResource p R ≤ 1) ↔
      (0 < R ∧ R ≤ (1 - p.eC / p.T) * p.K) := by
  have hc_pos : 0 < (1 - p.eC / p.T) * p.K :=
    mul_pos (sub_pos.mpr ((div_lt_one hT).mpr heC)) hK
  rw [normalizedResource_def, lt_div_iff₀ hc_pos, zero_mul, div_le_iff₀ hc_pos, one_mul]

/-- Normalized resource expression `R / (1 - eC)` for unit parameters `T = K = 1`. -/
@[simp] theorem normalizedResource_unit (eC eD R : ℝ) :
    normalizedResource (ResourceParams.unit eC eD) R = R / (1 - eC) := by
  simp [normalizedResource_def]

/-- General rescaled ODE satisfied by `normalizedResource p (R s)` for `p.T > 0`, `p.K > 0`,
and `p.eC < p.T`. -/
theorem hasDerivAt_normalizedResource_scaled {p : ResourceParams} (hT : 0 < p.T) (hK : 0 < p.K)
    (heC : p.eC < p.T) {R x : ℝ → ℝ} {t : ℝ}
    (hR : HasDerivAt R (resourceRHS p (x t) (R t)) t) :
    HasDerivAt (fun s ↦ normalizedResource p (R s))
      (p.T * normalizedResourceRHS (p.eC / p.T) (p.eD / p.T) (x t)
        (normalizedResource p (R t))) t := by
  have hc_pos : 0 < (1 - p.eC / p.T) * p.K := mul_pos (sub_pos.mpr ((div_lt_one hT).mpr heC)) hK
  have hfn : (fun s ↦ normalizedResource p (R s)) = fun s ↦ R s * ((1 - p.eC / p.T) * p.K)⁻¹ := by
    ext s; rw [normalizedResource_def, div_eq_mul_inv]
  rw [hfn]; refine (hR.mul_const (((1 - p.eC / p.T) * p.K)⁻¹)).congr_deriv ?_
  rw [resourceRHS_def, normalizedResourceRHS_def, normalizedResource_def]
  field_simp [hT.ne', hK.ne', hc_pos.ne']; ring

/-- Normalized resource ODE `normalizedResourceRHS eC eD (x t) (R' t)` for unit parameters. -/
theorem hasDerivAt_normalizedResource {eC eD : ℝ} (heC : eC < 1) {R x : ℝ → ℝ} {t : ℝ}
    (hR : HasDerivAt R (resourceRHS (ResourceParams.unit eC eD) (x t) (R t)) t) :
    HasDerivAt (fun s ↦ normalizedResource (ResourceParams.unit eC eD) (R s))
      (normalizedResourceRHS eC eD (x t) (normalizedResource (ResourceParams.unit eC eD) (R t)))
      t := by
  simpa using hasDerivAt_normalizedResource_scaled (p := ResourceParams.unit eC eD)
    one_pos one_pos (by simpa using heC) hR

/-- Algebraic identity for the Section 2.4 Euler update step of the unit resource dynamics. -/
theorem euler_resource_step (eC eD dt x R : ℝ) :
    R + dt * resourceRHS (ResourceParams.unit eC eD) x R =
      (1 + dt * (1 - R - (x * eC + (1 - x) * eD))) * R := by
  rw [resourceRHS_unit]; ring

/-- The Euler resource step stays in `[0, 1]` for `dt ≥ 0` satisfying `dt * (1 + eD) ≤ 1`. -/
theorem euler_resource_step_nonneg {eC eD dt x R : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt * (1 + eD) ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (heC0 : 0 ≤ eC) (heCD : eC ≤ eD) :
    0 ≤ R + dt * resourceRHS (ResourceParams.unit eC eD) x R ∧
      R + dt * resourceRHS (ResourceParams.unit eC eD) x R ≤ 1 := by
  have heD0 : 0 ≤ eD := heC0.trans heCD
  have hdt_le : dt ≤ 1 := by nlinarith
  have hextr_nonneg : 0 ≤ x * eC + (1 - x) * eD := by nlinarith
  have hextr_le : x * eC + (1 - x) * eD ≤ eD := by nlinarith
  rw [euler_resource_step]
  refine ⟨mul_nonneg (by nlinarith : 0 ≤ 1 + dt * (1 - R - (x * eC + (1 - x) * eD))) hR0, ?_⟩
  have h1 := mul_nonneg (mul_nonneg hdt0 hR0) hextr_nonneg
  have h2 : (1 + dt * (1 - R - (x * eC + (1 - x) * eD))) * R ≤ R + dt * R * (1 - R) := by
    linarith only [h1, show (1 + dt * (1 - R - (x * eC + (1 - x) * eD))) * R =
      R + dt * R * (1 - R) - dt * R * (x * eC + (1 - x) * eD) by ring]
  have h3 : 0 ≤ (1 - R) * (1 - dt * R) := mul_nonneg (by linarith) (by nlinarith)
  linarith only [h2, h3]

/-- For Monte-Carlo step size `dt = 1 / M` with `1 + eD ≤ M`, the Euler resource step preserves
`[0, 1]`. -/
theorem euler_resource_step_mem_Icc_of_size {eC eD R x : ℝ} {M : ℕ} (hM : 1 + eD ≤ (M : ℝ))
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (heC0 : 0 ≤ eC) (heCD : eC ≤ eD) :
    0 ≤ R + (1 / (M : ℝ)) * resourceRHS (ResourceParams.unit eC eD) x R ∧
      R + (1 / (M : ℝ)) * resourceRHS (ResourceParams.unit eC eD) x R ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [heC0.trans heCD]
  have hdt1 : (1 / (M : ℝ)) * (1 + eD) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hM_pos]
    exact hM
  exact euler_resource_step_nonneg (by positivity) hdt1 hR0 hR1 hx0 hx1 heC0 heCD

/-! ### 2. Qualitative Resource Bounds, Exponential Depletion, and Majority Threshold -/

private theorem exists_neg_bound_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M ≥ 0, ∀ s ∈ Icc a b, -M ≤ f s := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hf).bddBelow
  exact ⟨max (-M₀) 0, le_max_right _ _, fun s hs ↦ by
    have := hM₀ ⟨s, hs, rfl⟩; linarith [le_max_left (-M₀) 0]⟩

private theorem tendsto_const_mul_exp_neg (C : ℝ) {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) Filter.tendsto_id)
  simpa using tendsto_const_nhds.mul hexp

/-- Local linear-growth lower-barrier preservation via `ODE.le_of_hasDerivWithinAt_nonpos_of_gt`. -/
private theorem nonneg_of_hasDerivWithinAt_lower_linear {y y' : ℝ → ℝ} {T : ℝ}
    (hy_cont : ContinuousOn y (Ico 0 T))
    (hy_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s) (hy0 : 0 ≤ y 0)
    (hbound : ∀ T' ∈ Ioo 0 T, ∃ C : ℝ, ∀ s ∈ Ico 0 T', y s < 0 → C * y s ≤ y' s) :
    ∀ t ∈ Ico 0 T, 0 ≤ y t := fun t₁ ht₁ ↦ by
  let T' : ℝ := (t₁ + T) / 2
  have ht₁_lt : t₁ < T' := by dsimp [T']; linarith [ht₁.2]
  have hT'_lt : T' < T := by dsimp [T']; linarith [ht₁.2]
  obtain ⟨C, hC⟩ := hbound T' ⟨ht₁.1.trans_lt ht₁_lt, hT'_lt⟩
  let u : ℝ → ℝ := fun s ↦ -y s * Real.exp (-C * s)
  have hu_cont : ContinuousOn u (Ico 0 T') := (hy_cont.mono
    (Ico_subset_Ico_right hT'_lt.le)).fun_neg.fun_mul (Continuous.continuousOn (by fun_prop))
  have hu_deriv : ∀ s ∈ Ico 0 T', HasDerivWithinAt u ((-y' s + C * y s) * Real.exp (-C * s))
      (Ici s) s := fun s hs ↦ by
    have hdExp : HasDerivWithinAt (fun r ↦ Real.exp (-C * r)) (-C * Real.exp (-C * s)) (Ici s) s :=
      by simpa [mul_comm] using (((hasDerivAt_id' s).const_mul (-C)).exp).hasDerivWithinAt
    exact ((hy_deriv s ⟨hs.1, hs.2.trans hT'_lt⟩).fun_neg.fun_mul hdExp).congr_deriv (by ring)
  have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (B := 0) hu_cont hu_deriv
    (by dsimp [u]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith) (fun s hs _ ↦ by
      have hys_neg : y s < 0 := by
        by_contra hge
        have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (not_lt.mp hge))
          (Real.exp_pos (-C * s)).le
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hC s hs hys_neg]) (Real.exp_pos _).le)
    t₁ ⟨ht₁.1, ht₁_lt⟩
  dsimp [u] at hle; nlinarith [Real.exp_pos (-C * t₁)]

/-- Exponential Gronwall decay on `[0, ∞)` via `ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici`. -/
private theorem le_mul_exp_neg_of_hasDerivWithinAt_Ici {V V' : ℝ → ℝ} {α : ℝ}
    (hV_cont : ContinuousOn V (Ici 0))
    (hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -α * V s) :
    ∀ t ∈ Ici (0 : ℝ), V t ≤ V 0 * Real.exp (-α * t) := fun t ht ↦ by
  let z : ℝ → ℝ := fun s ↦ V s * Real.exp (α * s)
  have hz_cont : ContinuousOn z (Ici 0) := hV_cont.fun_mul (Continuous.continuousOn (by fun_prop))
  have hz_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt z ((V' s + α * V s) * Real.exp (α * s))
      (Ici s) s := fun s hs ↦ by
    have hdExp : HasDerivWithinAt (fun r ↦ Real.exp (α * r)) (α * Real.exp (α * s)) (Ici s) s :=
      by simpa [mul_comm] using (((hasDerivAt_id' s).const_mul α).exp).hasDerivWithinAt
    exact ((hV_deriv s hs).fun_mul hdExp).congr_deriv (by ring)
  have hle_z := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := V 0) hz_cont hz_deriv
    (by simp [z]) (fun s hs _ ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hle s hs])
      (Real.exp_pos _).le) t ht
  have hexp : V t = z t * Real.exp (-α * t) := by
    dsimp [z]
    rw [mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
  exact hexp ▸ mul_le_mul_of_nonneg_right hle_z (Real.exp_pos _).le

/-- Shared nonnegativity lemma for `normalizedResourceRHS` when `x` is locally bounded. -/
private theorem normalizedResource_nonneg_of_bounded {eC eD : ℝ} (heC1 : eC < 1)
    {R' x : ℝ → ℝ} {T : ℝ} (hR_cont : ContinuousOn R' (Ico 0 T))
    (hR_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt R' (normalizedResourceRHS eC eD (x s) (R' s)) (Ici s) s)
    (hR0 : 0 ≤ R' 0) (hx_bdd : ∀ T' ∈ Ioo 0 T, ∃ Bx : ℝ, ∀ s ∈ Ico 0 T', |x s| ≤ Bx) :
    ∀ t ∈ Ico 0 T, 0 ≤ R' t := by
  refine nonneg_of_hasDerivWithinAt_lower_linear hR_cont hR_deriv hR0 (fun T' hT' ↦ ?_)
  obtain ⟨M, _, hR_lb⟩ :=
    exists_neg_bound_on_Icc (hR_cont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT'.2⟩)
  obtain ⟨Bx, hBx⟩ := hx_bdd T' hT'
  let C : ℝ := 1 + (1 - eC) * M + Bx * (|eC| + |eD|) + |eD|
  refine ⟨C, fun s hs hRs_neg ↦ ?_⟩
  have hRs_lb : -R' s ≤ M := by linarith only [hR_lb s (Ico_subset_Icc_self hs)]
  have hx1 : -x s * eC ≤ Bx * |eC| := (le_abs_self _).trans
    (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (hBx s hs) (abs_nonneg _))
  have hx2 : x s * eD ≤ Bx * |eD| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hBx s hs) (abs_nonneg _))
  have hfac_le : 1 - (1 - eC) * R' s - x s * eC - (1 - x s) * eD ≤ C := by
    dsimp [C]; nlinarith only [hx1, hx2, neg_le_abs eD, hRs_lb, heC1]
  rw [normalizedResourceRHS_def]; nlinarith only [hRs_neg, hfac_le]

/-- Nonnegativity preservation for the unnormalized resource flow with `0 ≤ x(t) ≤ 1`. -/
theorem resource_nonneg_of_flow {p : ResourceParams} (hT : 0 < p.T) (hK : 0 < p.K)
    {R x : ℝ → ℝ} (hR0 : 0 ≤ R 0) (hx : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t ∧ x t ≤ 1)
    (hR : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (resourceRHS p (x t) (R t)) t) :
    ∀ t ∈ Ici (0 : ℝ), 0 ≤ R t := fun t ht ↦ by
  have hcont : ContinuousOn R (Ici 0) := fun s hs ↦ (hR s hs).continuousAt.continuousWithinAt
  refine nonneg_of_hasDerivWithinAt_lower_linear (T := t + 1) (hcont.mono Ico_subset_Ici_self)
    (fun s hs ↦ (hR s hs.1).hasDerivWithinAt) hR0 (fun T' _ ↦ ?_) t ⟨ht, lt_add_one t⟩
  obtain ⟨M, _, hR_lb⟩ := exists_neg_bound_on_Icc (hcont.mono Icc_subset_Ici_self)
  let C : ℝ := p.T * (1 + M / p.K) + |p.eC| + |p.eD|
  refine ⟨C, fun s hs hRs_neg ↦ ?_⟩
  have hRs_lb : -R s ≤ M := by linarith only [hR_lb s (Ico_subset_Icc_self hs)]
  have hxs := hx s hs.1; have h0 := abs_nonneg p.eC; have h0' := abs_nonneg p.eD
  have hextr_lb : -(|p.eC| + |p.eD|) ≤ x s * p.eC + (1 - x s) * p.eD := by
    nlinarith only [hxs.1, hxs.2, neg_abs_le p.eC, neg_abs_le p.eD, h0, h0']
  have hfac_le : p.T * (1 - R s / p.K) - (x s * p.eC + (1 - x s) * p.eD) ≤ C := by
    have hsub := div_le_div_of_nonneg_right hRs_lb hK.le
    dsimp [C]; nlinarith only [hT.le, hsub, show -R s / p.K = -(R s / p.K) by ring, hextr_lb]
  rw [resourceRHS_def]; nlinarith only [hRs_neg, hfac_le]

/-- Exponential resource depletion when the effective growth rate stays bounded below `-c < 0`. -/
theorem resource_depletion_of_neg_growth {p : ResourceParams} (hT : 0 < p.T) (hK : 0 < p.K)
    {R x : ℝ → ℝ} (hR0 : 0 ≤ R 0) {c : ℝ} (hc : 0 < c)
    (hgrowth : ∀ t ∈ Ici (0 : ℝ), effectiveGrowthRate p (x t) ≤ -c)
    (hR : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (resourceRHS p (x t) (R t)) t) :
    (∀ t ∈ Ici (0 : ℝ), 0 ≤ R t ∧ R t ≤ R 0 * Real.exp (-c * t)) ∧
      Filter.Tendsto R Filter.atTop (nhds 0) := by
  have hcont : ContinuousOn R (Ici 0) := fun s hs ↦ (hR s hs).continuousAt.continuousWithinAt
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ R t := fun t ht ↦ by
    refine nonneg_of_hasDerivWithinAt_lower_linear (T := t + 1) (hcont.mono Ico_subset_Ici_self)
      (fun s hs ↦ (hR s hs.1).hasDerivWithinAt) hR0 (fun T' _ ↦ ?_) t ⟨ht, lt_add_one t⟩
    obtain ⟨M, _, hR_lb⟩ := exists_neg_bound_on_Icc (hcont.mono Icc_subset_Ici_self)
    refine ⟨(p.T / p.K) * M, fun s hs hRs_neg ↦ ?_⟩
    have hRs_lb : -R s ≤ M := by linarith only [hR_lb s (Ico_subset_Icc_self hs)]
    have hrewrite : (p.T / p.K) * M * R s - resourceRHS p (x s) (R s) =
        (-R s) * effectiveGrowthRate p (x s) + (-R s) * ((p.T / p.K) * (-R s - M)) := by
      rw [resourceRHS_def, effectiveGrowthRate_eq hT.ne']; field_simp; ring
    have h1 := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hRs_neg.le)
      ((hgrowth s hs.1).trans (by linarith only [hc]))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hRs_neg.le)
      (mul_nonpos_of_nonneg_of_nonpos (div_pos hT hK).le (by linarith only [hRs_lb] : -R s - M ≤ 0))
    linarith only [hrewrite, h1, h2]
  have hupper : ∀ t ∈ Ici (0 : ℝ), R t ≤ R 0 * Real.exp (-c * t) :=
    le_mul_exp_neg_of_hasDerivWithinAt_Ici hcont (fun s hs ↦ (hR s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        have hrhs_eq : resourceRHS p (x s) (R s) =
            effectiveGrowthRate p (x s) * R s - (p.T / p.K) * R s ^ 2 := by
          rw [resourceRHS_def, effectiveGrowthRate_eq hT.ne']; field_simp; ring
        have hTK : 0 ≤ p.T / p.K := (div_pos hT hK).le
        nlinarith only [hrhs_eq, hgrowth s hs, hnonneg s hs, hTK])
  exact ⟨fun t ht ↦ ⟨hnonneg t ht, hupper t ht⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_mul_exp_neg (R 0) hc)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hnonneg t ht)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hupper t ht)⟩

/-- Uniform positive lower and upper bounds when effective growth stays bounded above `c > 0`. -/
theorem resource_pos_bounded_of_pos_growth {p : ResourceParams} (hT : 0 < p.T) (hK : 0 < p.K)
    (heC : p.eC < p.T) (heCD : p.eC ≤ p.eD) {R x : ℝ → ℝ} (hR0 : 0 < R 0) {c : ℝ}
    (hc : 0 < c) (hx : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t ∧ x t ≤ 1)
    (hgrowth : ∀ t ∈ Ici (0 : ℝ), c ≤ effectiveGrowthRate p (x t))
    (hR : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (resourceRHS p (x t) (R t)) t) :
    ∀ t ∈ Ici (0 : ℝ),
      min (R 0) ((c / p.T) * p.K) ≤ R t ∧ R t ≤ max (R 0) ((1 - p.eC / p.T) * p.K) := by
  have hnonneg := resource_nonneg_of_flow hT hK hR0.le hx hR
  have hcont : ContinuousOn R (Ici 0) := fun s hs ↦ (hR s hs).continuousAt.continuousWithinAt
  have hrhs_fac : ∀ s, resourceRHS p (x s) (R s) =
      R s * (effectiveGrowthRate p (x s) - (p.T / p.K) * R s) := fun s ↦ by
    rw [resourceRHS_def, effectiveGrowthRate_eq hT.ne']; field_simp; ring
  have hlower : ∀ t ∈ Ici (0 : ℝ), min (R 0) ((c / p.T) * p.K) ≤ R t := fun t ht ↦ by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := -min (R 0) ((c / p.T) * p.K))
      hcont.fun_neg (fun s hs ↦ (hR s hs).neg.hasDerivWithinAt)
      (neg_le_neg (min_le_left (R 0) ((c / p.T) * p.K))) (fun s hs hys ↦ by
        have hRs_cap : R s < (c / p.T) * p.K :=
          lt_of_lt_of_le (neg_lt_neg_iff.mp hys) (min_le_right _ _)
        have hTK : (p.T / p.K) * R s < c :=
          (mul_lt_mul_of_pos_left hRs_cap (div_pos hT hK)).trans_eq (by field_simp [hT.ne', hK.ne'])
        have hnn : 0 ≤ resourceRHS p (x s) (R s) := by
          rw [hrhs_fac]; exact mul_nonneg (hnonneg s hs) (by linarith only [hgrowth s hs, hTK])
        exact neg_nonpos.mpr hnn) t ht
    exact neg_le_neg_iff.mp hle
  have hupper : ∀ t ∈ Ici (0 : ℝ), R t ≤ max (R 0) ((1 - p.eC / p.T) * p.K) :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := max (R 0) ((1 - p.eC / p.T) * p.K)) hcont
      (fun s hs ↦ (hR s hs).hasDerivWithinAt) (le_max_left _ _) (fun s hs hRs_gt ↦ by
        have hRs_pos : 0 < R s := (lt_of_lt_of_le hR0 (le_max_left _ _)).trans hRs_gt
        have hRs_cap : (1 - p.eC / p.T) * p.K < R s := lt_of_le_of_lt (le_max_right _ _) hRs_gt
        have hgr_le := (effectiveGrowthRate_bounds hT heCD (hx s hs).1 (hx s hs).2).2
        have hTK : p.T - p.eC < (p.T / p.K) * R s :=
          (by field_simp [hT.ne', hK.ne'] : p.T - p.eC = (p.T / p.K) * ((1 - p.eC / p.T) * p.K)) ▸
            mul_lt_mul_of_pos_left hRs_cap (div_pos hT hK)
        rw [hrhs_fac]
        exact mul_nonpos_of_nonneg_of_nonpos hRs_pos.le (by linarith only [hgr_le, hTK]))
  exact fun t ht ↦ ⟨hlower t ht, hupper t ht⟩

/-- Private `HasDerivWithinAt` version of `(0, 1]` invariance for the normalized resource ODE. -/
private theorem normalizedResource_mem_Ioc_of_hasDerivWithinAt {eC eD : ℝ} (heC0 : 0 ≤ eC)
    (heC1 : eC < 1) (heD1 : 1 ≤ eD) {R' x : ℝ → ℝ} (hR0_pos : 0 < R' 0) (hR0_le : R' 0 ≤ 1)
    (hx : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t ∧ x t ≤ 1)
    (hR : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt R' (normalizedResourceRHS eC eD (x t) (R' t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), 0 < R' t ∧ R' t ≤ 1 := by
  have hcont : ContinuousOn R' (Ici 0) := fun s hs ↦ (hR s hs).continuousWithinAt
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ R' t := fun t ht ↦
    normalizedResource_nonneg_of_bounded heC1 (hcont.mono Ico_subset_Ici_self)
      (fun s hs ↦ (hR s hs.1).mono (Ici_subset_Ici.mpr hs.1)) hR0_pos.le
      (fun _ _ ↦ ⟨1, fun s hs ↦ abs_le.mpr ⟨by linarith [(hx s hs.1).1], (hx s hs.1).2⟩⟩)
      t ⟨ht, lt_add_one t⟩
  have hupper : ∀ t ∈ Ici (0 : ℝ), R' t ≤ 1 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := 1) hcont
      (fun s hs ↦ (hR s hs).mono (Ici_subset_Ici.mpr hs)) hR0_le (fun s hs _ ↦ by
        have hxs := hx s hs
        rw [normalizedResourceRHS_def, show 1 - (1 - eC) * R' s - x s * eC - (1 - x s) * eD =
          (1 - eC) * (1 - R' s) - (1 - x s) * (eD - eC) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith [heC1, heD1]))
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < R' t := fun t ht ↦ by
    have hneg_le := le_mul_exp_neg_of_hasDerivWithinAt_Ici (V := fun s ↦ -R' s)
      (V' := fun s ↦ -normalizedResourceRHS eC eD (x s) (R' s)) (α := 1 + eD)
      hcont.fun_neg (fun s hs ↦ ((hR s hs).mono (Ici_subset_Ici.mpr hs)).fun_neg)
      (fun s hs ↦ by
        have hxs := hx s hs; rw [normalizedResourceRHS_def]
        have hfac : -(1 + eD) ≤ 1 - (1 - eC) * R' s - x s * eC - (1 - x s) * eD := by
          have := hupper s hs; nlinarith [heC0]
        linarith only [mul_le_mul_of_nonneg_left hfac (hnonneg s hs)]) t ht
    nlinarith [Real.exp_pos (-(1 + eD) * t)]
  exact fun t ht ↦ ⟨hpos t ht, hupper t ht⟩

/-- Forward invariance of `(0, 1]` for the normalized resource ODE with `0 ≤ eC < 1 ≤ eD`. -/
theorem normalizedResource_mem_Ioc_of_flow {eC eD : ℝ} (heC0 : 0 ≤ eC) (heC1 : eC < 1)
    (heD1 : 1 ≤ eD) {R' x : ℝ → ℝ} (hR0_pos : 0 < R' 0) (hR0_le : R' 0 ≤ 1)
    (hx : ∀ t ∈ Ici (0 : ℝ), 0 ≤ x t ∧ x t ≤ 1)
    (hR : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R' (normalizedResourceRHS eC eD (x t) (R' t)) t) :
    ∀ t ∈ Ici (0 : ℝ), 0 < R' t ∧ R' t ≤ 1 :=
  normalizedResource_mem_Ioc_of_hasDerivWithinAt heC0 heC1 heD1 hR0_pos hR0_le hx
    (fun t ht ↦ (hR t ht).hasDerivWithinAt)

/-- For constant cooperator fraction `x₀` with positive effective growth rate `T' > 0`, any
resource trajectory `R` with `R 0 > 0` stays strictly positive on `[0, ∞)` and converges to
`effectiveCarryingCapacity p x₀`. -/
theorem resource_tendsto_carryingCapacity_of_const {p : ResourceParams} (hT : 0 < p.T)
    (hK : 0 < p.K)
    {x₀ : ℝ} (hTp : 0 < effectiveGrowthRate p x₀) {R : ℝ → ℝ} (hR0 : 0 < R 0)
    (hR : ∀ t ∈ Ici (0 : ℝ), HasDerivAt R (resourceRHS p x₀ (R t)) t) :
    (∀ t ∈ Ici (0 : ℝ), 0 < R t) ∧
      Filter.Tendsto R Filter.atTop (nhds (effectiveCarryingCapacity p x₀)) := by
  let T' : ℝ := effectiveGrowthRate p x₀
  let K' : ℝ := effectiveCarryingCapacity p x₀
  have hK'_eq : K' = (T' / p.T) * p.K := by
    dsimp [K', T']; rw [effectiveCarryingCapacity_def, effectiveGrowthRate_def]; field_simp
  have hK'_pos : 0 < K' := by rw [hK'_eq]; exact mul_pos (div_pos hTp hT) hK
  have hrhs_log : ∀ r, resourceRHS p x₀ r = T' * r * (1 - r / K') := fun r ↦
    resourceRHS_eq_effective_logistic hT.ne' hK.ne' hTp.ne'
  have hcont : ContinuousOn R (Ici 0) := fun s hs ↦ (hR s hs).continuousAt.continuousWithinAt
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ R t := fun t ht ↦ by
    refine nonneg_of_hasDerivWithinAt_lower_linear (T := t + 1) (hcont.mono Ico_subset_Ici_self)
      (fun s hs ↦ (hR s hs.1).hasDerivWithinAt) hR0.le (fun T'₁ _ ↦ ?_) t ⟨ht, lt_add_one t⟩
    obtain ⟨M, _, hR_lb⟩ := exists_neg_bound_on_Icc (hcont.mono Icc_subset_Ici_self)
    refine ⟨T' + (p.T / p.K) * M, fun s hs hRs_neg ↦ ?_⟩
    have hRs_lb : -R s ≤ M := by linarith only [hR_lb s (Ico_subset_Icc_self hs)]
    have hrewrite : resourceRHS p x₀ (R s) - (T' + (p.T / p.K) * M) * R s =
        (p.T / p.K) * (-R s) * (M - (-R s)) := by
      dsimp [T']; rw [resourceRHS_def, effectiveGrowthRate_eq hT.ne']; field_simp; ring
    have hnn : 0 ≤ (p.T / p.K) * (-R s) * (M - (-R s)) :=
      mul_nonneg (mul_nonneg (div_pos hT hK).le (by linarith only [hRs_neg]))
        (by linarith only [hRs_lb])
    linarith only [hrewrite, hnn]
  have hupper : ∀ t ∈ Ici (0 : ℝ), R t ≤ max (R 0) K' :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici (B := max (R 0) K') hcont
      (fun s hs ↦ (hR s hs).hasDerivWithinAt) (le_max_left _ _) (fun s hs hRs_gt ↦ by
        have hRs_pos : 0 < R s := (lt_of_lt_of_le hR0 (le_max_left _ _)).trans hRs_gt
        have hRs_cap : K' < R s := lt_of_le_of_lt (le_max_right _ _) hRs_gt
        rw [hrhs_log]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hTp.le hRs_pos.le)
          (sub_nonpos.mpr ((one_le_div hK'_pos).mpr hRs_cap.le)))
  let Rmax : ℝ := max (R 0) K'
  have hRmax_pos : 0 < Rmax := lt_of_lt_of_le hR0 (le_max_left _ _)
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < R t := fun t ht ↦ by
    let α : ℝ := T' * (Rmax / K')
    have hα_pos : 0 < α := mul_pos hTp (div_pos hRmax_pos hK'_pos)
    have hneg_le := le_mul_exp_neg_of_hasDerivWithinAt_Ici (V := fun s ↦ -R s)
      (V' := fun s ↦ -resourceRHS p x₀ (R s)) (α := α) hcont.fun_neg
      (fun s hs ↦ (hR s hs).fun_neg.hasDerivWithinAt) (fun s hs ↦ by
        rw [hrhs_log]
        have hfac : -(Rmax / K') ≤ 1 - R s / K' := by
          have := div_le_div_of_nonneg_right (hupper s hs) hK'_pos.le
          linarith
        have hmul := mul_le_mul_of_nonneg_left hfac (mul_nonneg hTp.le (hnonneg s hs))
        dsimp [α]; linarith only [hmul, show T' * R s * -(Rmax / K') =
          -(T' * (Rmax / K') * R s) by ring]) t ht
    nlinarith [Real.exp_pos (-α * t)]
  let u : ℝ → ℝ := fun t ↦ 1 - K' / R t
  have hu_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u (-T' * u t) t := fun t ht ↦ by
    have hdiv : HasDerivAt (fun s ↦ K' / R s)
        (K' * (-resourceRHS p x₀ (R t) / R t ^ 2)) t := by
      simpa [div_eq_mul_inv] using ((hR t ht).inv (hpos t ht).ne').const_mul K'
    refine ((hasDerivAt_const t (1 : ℝ)).sub hdiv).congr_deriv ?_
    rw [hrhs_log]; dsimp [u]; field_simp [(hpos t ht).ne', hK'_pos.ne']; ring
  have hu_cont : ContinuousOn u (Ici 0) :=
    fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt
  have hu_ub : ∀ t ∈ Ici (0 : ℝ), u t ≤ u 0 * Real.exp (-T' * t) :=
    le_mul_exp_neg_of_hasDerivWithinAt_Ici hu_cont (fun s hs ↦ (hu_deriv s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hu_lb : ∀ t ∈ Ici (0 : ℝ), -u t ≤ -u 0 * Real.exp (-T' * t) :=
    le_mul_exp_neg_of_hasDerivWithinAt_Ici hu_cont.fun_neg
      (fun s hs ↦ (hu_deriv s hs).fun_neg.hasDerivWithinAt) (fun _ _ ↦ by linarith)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
    (tendsto_const_mul_exp_neg (u 0) hTp).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (le_antisymm (hu_ub t ht) (by linarith only [hu_lb t ht])).symm)
  have hratio_lim : Filter.Tendsto (fun t ↦ K' / R t) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun t ↦ 1 - u t) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hu_lim
    simpa [u] using hsub
  have hR_lim : Filter.Tendsto R Filter.atTop (nhds K') := by
    have hdiv : Filter.Tendsto (fun t ↦ K' / (K' / R t)) Filter.atTop (nhds (K' / 1)) :=
      tendsto_const_nhds.div hratio_lim one_ne_zero
    have hev : (fun t ↦ K' / (K' / R t)) =ᶠ[Filter.atTop] R :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by field_simp [hK'_pos.ne', (hpos t ht).ne']
    simpa using hdiv.congr' hev
  exact ⟨hpos, hR_lim⟩

/-- For `0 < T` and `eC < T < eD`, the effective growth rate at cooperator density
`x = cooperatorDensity ρ` is strictly negative iff `x < (eD - T) / (eD - eC)`. -/
theorem cooperator_majority_depletion_threshold (p : ResourceParams) (hT : 0 < p.T)
    (heC : p.eC < p.T) (heD : p.T < p.eD) (ρ : PairType → ℝ) :
    effectiveGrowthRate p (cooperatorDensity ρ) < 0 ↔
      cooperatorDensity ρ < (p.eD - p.T) / (p.eD - p.eC) := by
  have hdiff : 0 < p.eD - p.eC := by linarith
  rw [effectiveGrowthRate_eq hT.ne', lt_div_iff₀ hdiff]
  constructor <;> intro h <;> linarith

/-- Unit-parameter specialization (`T = K = 1`) of `cooperator_majority_depletion_threshold`. -/
theorem cooperator_majority_depletion_threshold_unit {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 < eD)
    (ρ : PairType → ℝ) :
    effectiveGrowthRate (ResourceParams.unit eC eD) (cooperatorDensity ρ) < 0 ↔
      cooperatorDensity ρ < (eD - 1) / (eD - eC) :=
  cooperator_majority_depletion_threshold (ResourceParams.unit eC eD) zero_lt_one heC1 heD1 ρ

/-- Concrete depletion-despite-cooperator-majority witness on `densitySimplex`
(`eC = 9/10`, `eD = 19/10`, `ρ = initialPairDensity (17/20) (1/2)`): 85% cooperators
strictly exceeds 80%, yet the effective growth rate is `-1/20 < 0`. -/
theorem cooperator_majority_depletion_witness :
    let p := ResourceParams.unit (9 / 10) (19 / 10)
    let ρ := initialPairDensity (17 / 20) (1 / 2)
    p.IsValid ∧ ρ ∈ densitySimplex ∧
      (4 / 5 : ℝ) < cooperatorDensity ρ ∧ cooperatorDensity ρ < 1 ∧
      effectiveGrowthRate p (cooperatorDensity ρ) = -(1 / 20) ∧
      effectiveGrowthRate p (cooperatorDensity ρ) < 0 := by
  dsimp only
  have hvalid : (ResourceParams.unit (9 / 10) (19 / 10)).IsValid :=
    ResourceParams.isValid_unit (by norm_num) (by norm_num) (by norm_num)
  have hsimplex : initialPairDensity (17 / 20) (1 / 2) ∈ densitySimplex :=
    initialPairDensity_mem_densitySimplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx : cooperatorDensity (initialPairDensity (17 / 20) (1 / 2)) = 17 / 20 :=
    cooperatorDensity_initialPairDensity (17 / 20) (1 / 2)
  have hgr : effectiveGrowthRate (ResourceParams.unit (9 / 10) (19 / 10))
      (cooperatorDensity (initialPairDensity (17 / 20) (1 / 2))) = -(1 / 20) := by
    rw [hx, effectiveGrowthRate_unit]; norm_num
  refine ⟨hvalid, hsimplex, ?_, ?_, hgr, ?_⟩ <;> linarith

/-! ### 3. No-Social (`NS`) Coupled ODE System -/

/-- Coupled vector field of the no-social (`NS`) system on `(R', x) ∈ ℝ × ℝ`. -/
def nsVectorField (eC eD : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (normalizedResourceRHS eC eD z.2 z.1, nsCoopRHS z.1 z.2)

/-- Definitional unfolding of `nsVectorField`. -/
theorem nsVectorField_def (eC eD : ℝ) (z : ℝ × ℝ) :
    nsVectorField eC eD z = (normalizedResourceRHS eC eD z.2 z.1, nsCoopRHS z.1 z.2) := by rfl

@[simp]
theorem nsVectorField_fst (eC eD : ℝ) (z : ℝ × ℝ) :
    (nsVectorField eC eD z).1 = normalizedResourceRHS eC eD z.2 z.1 := by rfl

@[simp]
theorem nsVectorField_snd (eC eD : ℝ) (z : ℝ × ℝ) :
    (nsVectorField eC eD z).2 = nsCoopRHS z.1 z.2 := by rfl

/-- `nsVectorField eC eD` is `C¹` smooth on `ℝ × ℝ`. -/
theorem nsVectorField_contDiff (eC eD : ℝ) : ContDiff ℝ 1 (nsVectorField eC eD) := by
  have heq : nsVectorField eC eD = fun z : ℝ × ℝ ↦
      (z.1 * (1 - (1 - eC) * z.1 - z.2 * eC - (1 - z.2) * eD), 1 - z.1 - z.2) := by
    ext z <;> simp [nsVectorField_def, normalizedResourceRHS_def, nsCoopRHS_eq]
  rw [heq]
  exact (contDiff_fst.mul (((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub
    (contDiff_snd.mul contDiff_const)).sub ((contDiff_const.sub contDiff_snd).mul
      contDiff_const))).prodMk ((contDiff_const.sub contDiff_fst).sub contDiff_snd)

private theorem ns_component_hasDerivWithinAt {eC eD : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (nsVectorField eC eD (γ t)) s t) :
    HasDerivWithinAt (fun r ↦ (γ r).1) (normalizedResourceRHS eC eD (γ t).2 (γ t).1) s t ∧
      HasDerivWithinAt (fun r ↦ (γ r).2) (nsCoopRHS (γ t).1 (γ t).2) s t :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ |>.congr_deriv
    (nsVectorField_fst eC eD (γ t)),
   (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ |>.congr_deriv
    (nsVectorField_snd eC eD (γ t))⟩

/-- Forward invariance of `[0, 1] × [0, 1]` for the `NS` vector field on `[0, T)`. -/
theorem ns_box_invariant {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD)
    {T : ℝ} {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (nsVectorField eC eD (γ t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hx_cont : ContinuousOn (fun s ↦ (γ s).2) (Ico 0 T) := fun s hs ↦
    (ns_component_hasDerivWithinAt (hγ s hs)).2.continuousWithinAt.mono (fun _ hr ↦ hr.1)
  have hR_cont : ContinuousOn (fun s ↦ (γ s).1) (Ico 0 T) := fun s hs ↦
    (ns_component_hasDerivWithinAt (hγ s hs)).1.continuousWithinAt.mono (fun _ hr ↦ hr.1)
  have hR_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ (γ t).1 := normalizedResource_nonneg_of_bounded heC1 hR_cont
    (fun s hs ↦ (ns_component_hasDerivWithinAt (hγ s hs)).1.mono (Ici_subset_Ici.mpr hs.1))
    hγ0.1.1 (fun T' hT' ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn
        (hx_cont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT'.2⟩))).bddAbove
      exact ⟨M, fun s hs ↦ hM ⟨s, Ico_subset_Icc_self hs, rfl⟩⟩)
  have hx_le_one : ∀ t ∈ Ico 0 T, (γ t).2 ≤ 1 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (B := 1)
    hx_cont (fun s hs ↦ (ns_component_hasDerivWithinAt (hγ s hs)).2.mono (Ici_subset_Ici.mpr hs.1))
    hγ0.2.2 (fun s hs _ ↦ by rw [nsCoopRHS_eq]; linarith [hR_nonneg s hs])
  have hR_le_one : ∀ t ∈ Ico 0 T, (γ t).1 ≤ 1 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (B := 1)
    hR_cont (fun s hs ↦ (ns_component_hasDerivWithinAt (hγ s hs)).1.mono (Ici_subset_Ici.mpr hs.1))
    hγ0.1.2 (fun s hs _ ↦ by
      rw [normalizedResourceRHS_def, show 1 - (1 - eC) * (γ s).1 - (γ s).2 * eC -
        (1 - (γ s).2) * eD = (1 - eC) * (1 - (γ s).1) - (1 - (γ s).2) * (eD - eC) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by nlinarith [hx_le_one s hs, heC1, heD1]))
  have hx_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ (γ t).2 := fun t ht ↦ by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (B := 0) hx_cont.fun_neg
      (fun s hs ↦ ((ns_component_hasDerivWithinAt (hγ s hs)).2.mono
        (Ici_subset_Ici.mpr hs.1)).fun_neg)
      (by linarith [hγ0.2.1]) (fun s hs _ ↦ by rw [nsCoopRHS_eq]; linarith [hR_le_one s hs]) t ht
    linarith
  exact fun t ht ↦ ⟨⟨hR_nonneg t ht, hR_le_one t ht⟩, ⟨hx_nonneg t ht, hx_le_one t ht⟩⟩

/-- Global forward existence and uniqueness on `[0, ∞)` for the `NS` coupled ODE system
remaining in the compact trapping box `K = [0, 1] × [0, 1]`. -/
theorem ns_existsUnique_globalForward {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD)
    {R₀' x₀ : ℝ} (h₀ : (R₀', x₀) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = (R₀', x₀) ∧
      (∀ t ∈ Ici (0 : ℝ),
        γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ HasDerivAt γ (nsVectorField eC eD (γ t)) t) ∧
      ∀ δ : ℝ → ℝ × ℝ, δ 0 = (R₀', x₀) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (nsVectorField eC eD (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨γ, hγ0, hγ_sol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (nsVectorField_contDiff eC eD).contDiffOn (mem_univ (R₀', x₀))
    (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    (fun T γ _ hγ0' hγ' t ht ↦
      ns_box_invariant heC1 heD1 (hγ0' ▸ h₀) (fun s hs ↦ (hγ' s hs).2) t ht)
  exact ⟨γ, hγ0, fun t ht ↦ ⟨(hγ_sol t ht).2.1, (hγ_sol t ht).2.2⟩,
    fun δ hδ0 hδ ↦ huniq δ hδ0 (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)⟩

/-- Interior steady-state normalized resource level `R'^{st} = (1 - eC) / (1 - 2 * eC + eD)`. -/
def nsResourceSteady (eC eD : ℝ) : ℝ := (1 - eC) / (1 - 2 * eC + eD)

/-- Definitional unfolding of `nsResourceSteady`. -/
theorem nsResourceSteady_def (eC eD : ℝ) :
    nsResourceSteady eC eD = (1 - eC) / (1 - 2 * eC + eD) := by rfl

/-- Interior steady-state cooperator fraction `x^{st} = (eD - eC) / (1 - 2 * eC + eD)`. -/
def nsCoopSteady (eC eD : ℝ) : ℝ := (eD - eC) / (1 - 2 * eC + eD)

/-- Definitional unfolding of `nsCoopSteady`. -/
theorem nsCoopSteady_def (eC eD : ℝ) :
    nsCoopSteady eC eD = (eD - eC) / (1 - 2 * eC + eD) := by rfl

private theorem ns_denom_pos {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) :
    0 < 1 - 2 * eC + eD := by linarith

/-- Characterization of all equilibria of `nsVectorField eC eD` under `eC < 1 ≤ eD`. -/
theorem nsVectorField_eq_zero_iff {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) (R' x : ℝ) :
    nsVectorField eC eD (R', x) = (0, 0) ↔
      (R' = 0 ∧ x = 1) ∨ (R' = nsResourceSteady eC eD ∧ x = nsCoopSteady eC eD) := by
  have hden' : 1 - 2 * eC + eD ≠ 0 := (ns_denom_pos heC1 heD1).ne'
  have hden2 : 1 - eC * 2 + eD ≠ 0 := fun h ↦ hden' (by linarith only [h])
  rw [nsVectorField_def, Prod.ext_iff, normalizedResourceRHS_def, nsCoopRHS_eq]
  constructor
  · rintro ⟨hR, hx⟩
    have hx_eq : x = 1 - R' := by linarith only [hx]
    rcases mul_eq_zero.mp hR with hR0 | hfac
    · exact Or.inl ⟨hR0, by linarith only [hR0, hx_eq]⟩
    · have hR_eq : R' = nsResourceSteady eC eD := by
        rw [nsResourceSteady_def, eq_div_iff hden']; rw [hx_eq] at hfac; linarith only [hfac]
      refine Or.inr ⟨hR_eq, ?_⟩
      rw [nsCoopSteady_def, hx_eq, hR_eq, nsResourceSteady_def]; field_simp [hden', hden2]; ring
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · constructor <;> ring
    · rw [nsResourceSteady_def, nsCoopSteady_def]
      refine ⟨?_, by field_simp [hden', hden2]; ring⟩
      rw [show 1 - (1 - eC) * ((1 - eC) / (1 - 2 * eC + eD)) - (eD - eC) / (1 - 2 * eC + eD) * eC
        - (1 - (eD - eC) / (1 - 2 * eC + eD)) * eD = 0 by field_simp [hden', hden2]; ring, mul_zero]

/-- Positivity of the interior steady-state normalized resource `nsResourceSteady eC eD > 0`. -/
theorem nsResourceSteady_pos {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) :
    0 < nsResourceSteady eC eD := by
  rw [nsResourceSteady_def]; exact div_pos (by linarith) (ns_denom_pos heC1 heD1)

/-- Upper bound `nsResourceSteady eC eD ≤ 1 / 2` for `eC < 1 ≤ eD`. -/
theorem nsResourceSteady_le_half {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) :
    nsResourceSteady eC eD ≤ 1 / 2 := by
  rw [nsResourceSteady_def, div_le_iff₀ (ns_denom_pos heC1 heD1)]; linarith

/-- Complementarity identity `nsCoopSteady eC eD = 1 - nsResourceSteady eC eD`. -/
theorem nsCoopSteady_eq_one_sub {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) :
    nsCoopSteady eC eD = 1 - nsResourceSteady eC eD := by
  have hden : 1 - 2 * eC + eD ≠ 0 := (ns_denom_pos heC1 heD1).ne'
  rw [nsCoopSteady_def, nsResourceSteady_def, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hden]; ring

/-- Cooperator density at the `NS` steady state is at least `1 / 2` for `eC < 1 ≤ eD`. -/
theorem nsCoopSteady_ge_half {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) :
    1 / 2 ≤ nsCoopSteady eC eD := by
  rw [nsCoopSteady_eq_one_sub heC1 heD1]; linarith only [nsResourceSteady_le_half heC1 heD1]

/-- Sharp strict majority characterization `1 / 2 < nsCoopSteady eC eD ↔ 1 < eD`. -/
theorem nsCoopSteady_gt_half_iff {eC eD : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) :
    1 / 2 < nsCoopSteady eC eD ↔ 1 < eD := by
  rw [nsCoopSteady_def, lt_div_iff₀ (ns_denom_pos heC1 heD1)]; constructor <;> intro h <;> linarith

/-- Boundary counterexample at `eC = 0, eD = 1`: `(ResourceParams.unit 0 1).IsValid` holds, yet
`nsCoopSteady 0 1 = 1 / 2`, disproving the strict claim `x^{st} > 0.5` in Section 3.1. -/
theorem nsCoopSteady_unit_boundary :
    (ResourceParams.unit 0 1).IsValid ∧ nsCoopSteady 0 1 = 1 / 2 :=
  ⟨ResourceParams.isValid_unit le_rfl zero_lt_one le_rfl, by rw [nsCoopSteady_def]; norm_num⟩

/-- Lyapunov functional `V(R', x) = (R' - R* - R* * log (R' / R*)) + ((eD - eC)/2) * (x - x*)^2`
for the no-social (`NS`) coupled ODE system. -/
def nsLyapunov (eC eD R' x : ℝ) : ℝ :=
  (R' - nsResourceSteady eC eD -
    nsResourceSteady eC eD * Real.log (R' / nsResourceSteady eC eD)) +
    ((eD - eC) / 2) * (x - nsCoopSteady eC eD) ^ 2

/-- Definitional unfolding of `nsLyapunov`. -/
theorem nsLyapunov_def (eC eD R' x : ℝ) :
    nsLyapunov eC eD R' x =
      (R' - nsResourceSteady eC eD -
        nsResourceSteady eC eD * Real.log (R' / nsResourceSteady eC eD)) +
        ((eD - eC) / 2) * (x - nsCoopSteady eC eD) ^ 2 := by rfl

/-- Nonnegativity of `nsLyapunov` on `R' > 0` for `eC < 1 ≤ eD`. -/
theorem nsLyapunov_nonneg {eC eD R' x : ℝ} (heC1 : eC < 1) (heD1 : 1 ≤ eD) (hR : 0 < R') :
    0 ≤ nsLyapunov eC eD R' x := by
  have hRs : 0 < nsResourceSteady eC eD := nsResourceSteady_pos heC1 heD1
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hR hRs)) hRs.le
  have hid : nsResourceSteady eC eD * (R' / nsResourceSteady eC eD - 1) =
      R' - nsResourceSteady eC eD := by field_simp [hRs.ne']
  have hquad : 0 ≤ ((eD - eC) / 2) * (x - nsCoopSteady eC eD) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [nsLyapunov_def]; linarith only [hlog, hid, hquad]

private theorem hasDerivAt_bregman {Rstar r : ℝ} (hRs : 0 < Rstar) (hr : 0 < r) :
    HasDerivAt (fun u ↦ u - Rstar - Rstar * Real.log (u / Rstar)) (1 - Rstar / r) r := by
  have hdiv : HasDerivAt (fun u ↦ u / Rstar) (1 / Rstar) r := (hasDerivAt_id' r).div_const Rstar
  have hlog : HasDerivAt (fun u ↦ Real.log (u / Rstar)) (r⁻¹) r := by
    refine (hdiv.log (div_pos hr hRs).ne').congr_deriv ?_; field_simp [hRs.ne', hr.ne']
  refine (((hasDerivAt_id' r).sub_const Rstar).sub (hlog.const_mul Rstar)).congr_deriv ?_
  field_simp [hr.ne']

private theorem nonneg_of_hasDerivAt_sign_change {φ φ' : ℝ → ℝ} {a b x₀ x : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hφ₀ : φ x₀ = 0)
    (hd : ∀ r ∈ Icc a b, HasDerivAt φ (φ' r) r)
    (hlo : ∀ r ∈ Ioo a x₀, φ' r ≤ 0) (hhi : ∀ r ∈ Ioo x₀ b, 0 ≤ φ' r) :
    0 ≤ φ x := by
  rcases le_total x x₀ with hle | hge
  · exact hφ₀ ▸ antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x x₀)
      (fun r hr ↦ (hd r ⟨hx.1.trans hr.1, hr.2.trans hx₀.2⟩).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r ⟨hx.1.trans (interior_subset hr).1,
        (interior_subset hr).2.trans hx₀.2⟩).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Icc] at hr; exact hlo r ⟨hx.1.trans_lt hr.1, hr.2⟩)
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · exact hφ₀ ▸ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₀ x)
      (fun r hr ↦ (hd r ⟨hx₀.1.trans hr.1, hr.2.trans hx.2⟩).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r ⟨hx₀.1.trans (interior_subset hr).1,
        (interior_subset hr).2.trans hx.2⟩).hasDerivWithinAt)
      (fun r hr ↦ by rw [interior_Icc] at hr; exact hhi r ⟨hr.1, hr.2.trans_le hx.2⟩)
      ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge

private theorem bregman_ge_half_sq {Rstar R' : ℝ} (hRs_pos : 0 < Rstar) (hRs_le : Rstar ≤ 1)
    (hR_pos : 0 < R') (hR_le : R' ≤ 1) :
    (1 / 2 : ℝ) * (R' - Rstar) ^ 2 ≤ R' - Rstar - Rstar * Real.log (R' / Rstar) := by
  have ha_pos : 0 < min R' Rstar := lt_min hR_pos hRs_pos
  let f : ℝ → ℝ := fun r ↦ r - Rstar - Rstar * Real.log (r / Rstar) - (1 / 2 : ℝ) * (r - Rstar) ^ 2
  have hf_nn : 0 ≤ f R' := nonneg_of_hasDerivAt_sign_change (φ := f)
    (φ' := fun r ↦ ((r - Rstar) * (1 - r)) / r) ⟨min_le_right _ _, hRs_le⟩
    ⟨min_le_left _ _, hR_le⟩ (by dsimp [f]; simp [hRs_pos.ne'])
    (fun r hr ↦ by
      have hr_pos : 0 < r := ha_pos.trans_le hr.1
      have hsq : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u - Rstar) ^ 2) (r - Rstar) r := by
        refine ((((hasDerivAt_id' r).sub_const Rstar).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
      refine ((hasDerivAt_bregman hRs_pos hr_pos).sub hsq).congr_deriv ?_; field_simp [hr_pos.ne'])
    (fun r hr ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hr.2]) (by linarith only [hr.2, hRs_le])) (ha_pos.trans hr.1).le)
    (fun r hr ↦ div_nonneg (mul_nonneg (by linarith only [hr.1]) (by linarith only [hr.2]))
      (hRs_pos.trans hr.1).le)
  dsimp [f] at hf_nn; linarith only [hf_nn]

private theorem bregman_le_inv_two_rmin_sq {rMin Rstar R' : ℝ} (hrMin : 0 < rMin)
    (hRs_ge : rMin ≤ Rstar) (hR_ge : rMin ≤ R') :
    R' - Rstar - Rstar * Real.log (R' / Rstar) ≤ (1 / (2 * rMin)) * (R' - Rstar) ^ 2 := by
  let g : ℝ → ℝ := fun r ↦
    (1 / (2 * rMin)) * (r - Rstar) ^ 2 - (r - Rstar - Rstar * Real.log (r / Rstar))
  have hg_nn : 0 ≤ g R' := nonneg_of_hasDerivAt_sign_change (φ := g) (b := max Rstar R')
    (φ' := fun r ↦ ((r - Rstar) * (r - rMin)) / (r * rMin)) ⟨hRs_ge, le_max_left _ _⟩
    ⟨hR_ge, le_max_right _ _⟩ (by dsimp [g]; simp [(hrMin.trans_le hRs_ge).ne'])
    (fun r hr ↦ by
      have hr_pos : 0 < r := hrMin.trans_le hr.1
      have hsq :
          HasDerivAt (fun u ↦ (1 / (2 * rMin)) * (u - Rstar) ^ 2) ((r - Rstar) / rMin) r := by
        refine ((((hasDerivAt_id' r).sub_const Rstar).pow 2).const_mul (1 / (2 * rMin))).congr_deriv
          ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; field_simp [hrMin.ne']
      refine (hsq.sub (hasDerivAt_bregman (hrMin.trans_le hRs_ge) hr_pos)).congr_deriv ?_
      field_simp [hr_pos.ne', hrMin.ne'])
    (fun r hr ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hr.2]) (by linarith only [hr.1])) (mul_pos (hrMin.trans hr.1) hrMin).le)
    (fun r hr ↦ div_nonneg (mul_nonneg (by linarith only [hr.1]) (by linarith only [hr.1, hRs_ge]))
      (mul_pos ((hrMin.trans_le hRs_ge).trans hr.1) hrMin).le)
  dsimp [g] at hg_nn; linarith only [hg_nn]

private theorem tendsto_of_sq_le_mul_exp {f : ℝ → ℝ} {c C α : ℝ} (hα : 0 < α)
    (hle : ∀ t ∈ Ici (0 : ℝ), (f t - c) ^ 2 ≤ C * Real.exp (-α * t)) :
    Filter.Tendsto f Filter.atTop (nhds c) := by
  have hsq : Filter.Tendsto (fun t ↦ (f t - c) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_mul_exp_neg C hα)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hle t ht)
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun t ht ↦ ?_⟩
  have hlt : (f t - c) ^ 2 < ε ^ 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (f t - c))] using hN t ht
  rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith

/-- Global invariance of `(0, 1] × [0, 1]`, exponential Lyapunov decay, and global convergence to
`(nsResourceSteady eC eD, nsCoopSteady eC eD)` for the `NS` coupled ODE system starting at any
`(R₀', x₀) ∈ (0, 1] × [0, 1]`. -/
theorem ns_tendsto_steady {eC eD : ℝ} (heC0 : 0 ≤ eC) (heC1 : eC < 1) (heD1 : 1 ≤ eD)
    {R₀' x₀ : ℝ} (hR0_pos : 0 < R₀') (hR0_le : R₀' ≤ 1) (hx0_nonneg : 0 ≤ x₀) (hx0_le : x₀ ≤ 1)
    {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 = (R₀', x₀))
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (nsVectorField eC eD (γ t)) t) :
    (∀ t ∈ Ici (0 : ℝ), 0 < (γ t).1 ∧ (γ t).1 ≤ 1 ∧ 0 ≤ (γ t).2 ∧ (γ t).2 ≤ 1) ∧
    (∃ α > 0, ∀ t ∈ Ici (0 : ℝ),
      nsLyapunov eC eD (γ t).1 (γ t).2 ≤ nsLyapunov eC eD R₀' x₀ * Real.exp (-α * t)) ∧
    Filter.Tendsto γ Filter.atTop (nhds (nsResourceSteady eC eD, nsCoopSteady eC eD)) := by
  let Rstar : ℝ := nsResourceSteady eC eD
  let xstar : ℝ := nsCoopSteady eC eD
  have hRstar_pos : 0 < Rstar := nsResourceSteady_pos heC1 heD1
  have hRstar_le : Rstar ≤ 1 := (nsResourceSteady_le_half heC1 heD1).trans (by norm_num)
  have hR_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ (γ s).1) (normalizedResourceRHS eC eD (γ t).2 (γ t).1) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)).congr_deriv
      (nsVectorField_fst eC eD (γ t))
  have hx_d : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ (γ s).2) (nsCoopRHS (γ t).1 (γ t).2) t :=
    fun t ht ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγ t ht)).congr_deriv (nsVectorField_snd eC eD (γ t))
  have hbox : ∀ t ∈ Ici (0 : ℝ), γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun t ht ↦
    ns_box_invariant heC1 heD1
      (by rw [hγ0]; exact ⟨⟨hR0_pos.le, hR0_le⟩, ⟨hx0_nonneg, hx0_le⟩⟩)
      (fun s hs ↦ (hγ s hs.1).hasDerivWithinAt) t ⟨ht, lt_add_one t⟩
  have hR_pos : ∀ t ∈ Ici (0 : ℝ), 0 < (γ t).1 := fun t ht ↦
    (normalizedResource_mem_Ioc_of_flow heC0 heC1 heD1 (by rw [hγ0]; exact hR0_pos)
      (by rw [hγ0]; exact hR0_le) (fun s hs ↦ (hbox s hs).2) hR_d t ht).1
  let V : ℝ → ℝ := fun t ↦ nsLyapunov eC eD (γ t).1 (γ t).2
  let V' : ℝ → ℝ := fun t ↦ -(1 - eC) * ((γ t).1 - Rstar) ^ 2 - (eD - eC) * ((γ t).2 - xstar) ^ 2
  have hV_d : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 := (hasDerivAt_bregman hRstar_pos (hR_pos t ht)).comp t (hR_d t ht)
    have h2 := (((hx_d t ht).sub_const xstar).pow 2).const_mul ((eD - eC) / 2)
    rw [show V = fun s ↦ ((γ s).1 - Rstar - Rstar * Real.log ((γ s).1 / Rstar)) +
        ((eD - eC) / 2) * ((γ s).2 - xstar) ^ 2 by
      ext s; dsimp [V, Rstar, xstar]; rw [nsLyapunov_def]]
    refine (h1.add h2).congr_deriv ?_
    have hRne : (γ t).1 ≠ 0 := (hR_pos t ht).ne'
    have hden : 1 - 2 * eC + eD ≠ 0 := (ns_denom_pos heC1 heD1).ne'
    have hden2 : 1 - eC * 2 + eD ≠ 0 := fun h ↦ hden (by linarith only [h])
    dsimp [V', Rstar, xstar]; rw [normalizedResourceRHS_def, nsCoopRHS_eq, nsResourceSteady_def,
      nsCoopSteady_def]; simp only [pow_one]; field_simp [hRne, hden, hden2]; ring
  have hV_cont : ContinuousOn V (Ici 0) := fun s hs ↦ (hV_d s hs).continuousAt.continuousWithinAt
  have hV_le0 : ∀ t ∈ Ici (0 : ℝ), V t ≤ V 0 := fun t ht ↦ by
    simpa using le_mul_exp_neg_of_hasDerivWithinAt_Ici (α := 0) hV_cont (fun s hs ↦
      (hV_d s hs).hasDerivWithinAt) (fun s _ ↦ by
        dsimp [V']; nlinarith [sq_nonneg ((γ s).1 - Rstar), sq_nonneg ((γ s).2 - xstar)]) t ht
  let rMin : ℝ := Rstar * Real.exp (-(V 0 + Rstar) / Rstar)
  have hrMin_pos : 0 < rMin := mul_pos hRstar_pos (Real.exp_pos _)
  have hrMin_le_Rs : rMin ≤ Rstar := mul_le_of_le_one_right hRstar_pos.le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by
      linarith only [nsLyapunov_nonneg (x := (γ 0).2) heC1 heD1 (hR_pos 0 le_rfl), hRstar_pos])
      hRstar_pos.le))
  have hquad : ∀ t, 0 ≤ ((eD - eC) / 2) * ((γ t).2 - xstar) ^ 2 := fun _ ↦
    mul_nonneg (by linarith only [heC1, heD1]) (sq_nonneg _)
  have hrMin_le_R : ∀ t ∈ Ici (0 : ℝ), rMin ≤ (γ t).1 := fun t ht ↦ by
    have hlog_le : -(V 0 + Rstar) / Rstar ≤ Real.log ((γ t).1 / Rstar) := by
      have hVt := hV_le0 t ht; rw [div_le_iff₀ hRstar_pos]; dsimp [V] at hVt
      rw [nsLyapunov_def] at hVt; linarith only [hVt, hquad t, (hR_pos t ht).le]
    exact (le_div_iff₀' hRstar_pos).mp
      ((Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (div_pos (hR_pos t ht) hRstar_pos)))
  let α : ℝ := min (2 * rMin * (1 - eC)) 2
  have hα_pos : 0 < α := lt_min (by positivity) zero_lt_two
  have hV_exp : ∀ t ∈ Ici (0 : ℝ), V t ≤ V 0 * Real.exp (-α * t) :=
    le_mul_exp_neg_of_hasDerivWithinAt_Ici hV_cont (fun s hs ↦ (hV_d s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        have hbreg := bregman_le_inv_two_rmin_sq hrMin_pos hrMin_le_Rs (hrMin_le_R s hs)
        have hV_ub : V s ≤ (1 / (2 * rMin)) * ((γ s).1 - Rstar) ^ 2 +
            ((eD - eC) / 2) * ((γ s).2 - xstar) ^ 2 := by
          dsimp [V]; rw [nsLyapunov_def]; linarith only [hbreg]
        have h1 : α * (1 / (2 * rMin)) ≤ 1 - eC := (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (by positivity)).trans_eq (by field_simp [hrMin_pos.ne'])
        have h2 : α * ((eD - eC) / 2) ≤ eD - eC := (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (by linarith only [heC1, heD1])).trans_eq (by ring)
        dsimp [V']; linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ((γ s).1 - Rstar)),
          mul_le_mul_of_nonneg_right h2 (sq_nonneg ((γ s).2 - xstar)),
          mul_le_mul_of_nonneg_left hV_ub hα_pos.le])
  have hV_unfold : ∀ t ∈ Ici (0 : ℝ), ((γ t).1 - Rstar - Rstar * Real.log ((γ t).1 / Rstar)) +
      ((eD - eC) / 2) * ((γ t).2 - xstar) ^ 2 ≤ V 0 * Real.exp (-α * t) := fun t ht ↦ by
    have hVt := hV_exp t ht; dsimp [V, Rstar, xstar] at hVt ⊢; rwa [nsLyapunov_def] at hVt
  have hR_lim : Filter.Tendsto (fun t ↦ (γ t).1) Filter.atTop (nhds Rstar) :=
    tendsto_of_sq_le_mul_exp (C := 2 * V 0) hα_pos fun t ht ↦ by
      linarith only [bregman_ge_half_sq hRstar_pos hRstar_le (hR_pos t ht) (hbox t ht).1.2,
        hquad t, hV_unfold t ht]
  have hx_lim : Filter.Tendsto (fun t ↦ (γ t).2) Filter.atTop (nhds xstar) :=
    tendsto_of_sq_le_mul_exp (C := 2 * V 0 / (eD - eC)) hα_pos fun t ht ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < eD - eC by linarith only [heC1, heD1])]
      linarith only [bregman_ge_half_sq hRstar_pos hRstar_le (hR_pos t ht) (hbox t ht).1.2,
        sq_nonneg ((γ t).1 - Rstar), hV_unfold t ht,
        show (2 * V 0) * Real.exp (-α * t) = 2 * (V 0 * Real.exp (-α * t)) by ring]
  exact ⟨fun t ht ↦ ⟨hR_pos t ht, (hbox t ht).1.2, (hbox t ht).2.1, (hbox t ht).2.2⟩,
    ⟨α, hα_pos, fun t ht ↦ by simpa only [V, hγ0] using hV_exp t ht⟩,
    by rw [nhds_prod_eq]; exact hR_lim.prodMk hx_lim⟩

/-- When the initial normalized resource vanishes (`R' 0 = 0`), the `NS` flow stays identically on
the depleted boundary `R'(t) = 0` with `x(t) = 1 - (1 - x₀) * exp (-t)` and converges to
`(0, 1)`. -/
theorem ns_zero_resource_tendsto (eC eD x₀ : ℝ) {γ : ℝ → ℝ × ℝ} (hγ0 : γ 0 = (0, x₀))
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (nsVectorField eC eD (γ t)) t) :
    (∀ t ∈ Ici (0 : ℝ), γ t = (0, 1 - (1 - x₀) * Real.exp (-t))) ∧
      Filter.Tendsto γ Filter.atTop (nhds (0, 1)) := by
  have hR_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ (γ s).1) (normalizedResourceRHS eC eD (γ t).2 (γ t).1) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht)).congr_deriv
      (nsVectorField_fst eC eD (γ t))
  have hx_d : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ (γ s).2) (nsCoopRHS (γ t).1 (γ t).2) t :=
    fun t ht ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγ t ht)).congr_deriv (nsVectorField_snd eC eD (γ t))
  have hR_cont : ContinuousOn (fun s ↦ (γ s).1) (Ici 0) :=
    fun s hs ↦ (hR_d s hs).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn (fun s ↦ (γ s).2) (Ici 0) :=
    fun s hs ↦ (hx_d s hs).continuousAt.continuousWithinAt
  have hR0 : (γ 0).1 = 0 := congrArg Prod.fst hγ0
  have hx0 : (γ 0).2 = x₀ := congrArg Prod.snd hγ0
  have hfac_bound : ∀ T' : ℝ, ∃ C : ℝ, ∀ s ∈ Ico 0 T',
      1 - (1 - eC) * (γ s).1 - (γ s).2 * eC - (1 - (γ s).2) * eD ≤ C := fun T' ↦ by
    obtain ⟨M, _, hR_lb⟩ := exists_neg_bound_on_Icc (hR_cont.mono Icc_subset_Ici_self)
    obtain ⟨M', _, hR_ub⟩ := exists_neg_bound_on_Icc (hR_cont.fun_neg.mono Icc_subset_Ici_self)
    obtain ⟨Bx, _, hx_lb⟩ := exists_neg_bound_on_Icc (hx_cont.mono Icc_subset_Ici_self)
    obtain ⟨Bx', _, hx_ub⟩ := exists_neg_bound_on_Icc (hx_cont.fun_neg.mono Icc_subset_Ici_self)
    let MR : ℝ := max M M'
    let BX : ℝ := max Bx Bx'
    let C : ℝ := 1 + |1 - eC| * MR + BX * (|eC| + |eD|) + |eD|
    refine ⟨C, fun s hs ↦ ?_⟩
    have hs_cc := Ico_subset_Icc_self hs
    have hRs_abs : |(γ s).1| ≤ MR := abs_le.mpr
      ⟨by linarith only [hR_lb s hs_cc, le_max_left M M'],
       by linarith only [hR_ub s hs_cc, le_max_right M M']⟩
    have hxs_abs : |(γ s).2| ≤ BX := abs_le.mpr
      ⟨by linarith only [hx_lb s hs_cc, le_max_left Bx Bx'],
       by linarith only [hx_ub s hs_cc, le_max_right Bx Bx']⟩
    have h1 : -(1 - eC) * (γ s).1 ≤ |1 - eC| * MR := (le_abs_self _).trans
      (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hRs_abs (abs_nonneg _))
    have h2 : -(γ s).2 * eC ≤ BX * |eC| := (le_abs_self _).trans
      (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hxs_abs (abs_nonneg _))
    have h3 : (γ s).2 * eD ≤ BX * |eD| := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hxs_abs (abs_nonneg _))
    dsimp [C]; linarith only [h1, h2, h3, neg_le_abs eD]
  have hR_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ (γ t).1 := fun t ht ↦ by
    refine nonneg_of_hasDerivWithinAt_lower_linear (T := t + 1) (hR_cont.mono Ico_subset_Ici_self)
      (fun s hs ↦ (hR_d s hs.1).hasDerivWithinAt) (by linarith only [hR0]) (fun T' _ ↦ ?_)
      t ⟨ht, lt_add_one t⟩
    obtain ⟨C, hC⟩ := hfac_bound T'
    refine ⟨C, fun s hs hRs_neg ↦ ?_⟩
    rw [normalizedResourceRHS_def]; nlinarith only [hRs_neg, hC s hs]
  have hR_nonpos : ∀ t ∈ Ici (0 : ℝ), (γ t).1 ≤ 0 := fun t ht ↦ by
    have hle := nonneg_of_hasDerivWithinAt_lower_linear (T := t + 1)
      (hR_cont.fun_neg.mono Ico_subset_Ici_self)
      (fun s hs ↦ (hR_d s hs.1).fun_neg.hasDerivWithinAt) (by linarith only [hR0])
      (fun T' _ ↦ ?_) t ⟨ht, lt_add_one t⟩
    · linarith only [hle]
    obtain ⟨C, hC⟩ := hfac_bound T'
    refine ⟨C, fun s hs hRs_pos ↦ ?_⟩
    rw [normalizedResourceRHS_def]; nlinarith only [hRs_pos, hC s hs]
  have hR_zero : ∀ t ∈ Ici (0 : ℝ), (γ t).1 = 0 := fun t ht ↦
    le_antisymm (hR_nonpos t ht) (hR_nonneg t ht)
  let w : ℝ → ℝ := fun t ↦ (γ t).2 - 1
  have hw_d : ∀ t ∈ Ici (0 : ℝ), HasDerivAt w (-1 * w t) t := fun t ht ↦
    ((hx_d t ht).sub_const 1).congr_deriv (by
      dsimp [w]; rw [nsCoopRHS_eq, hR_zero t ht]; ring)
  have hw_cont : ContinuousOn w (Ici 0) := fun s hs ↦ (hw_d s hs).continuousAt.continuousWithinAt
  have hw_ub : ∀ t ∈ Ici (0 : ℝ), w t ≤ w 0 * Real.exp (-1 * t) :=
    le_mul_exp_neg_of_hasDerivWithinAt_Ici hw_cont (fun s hs ↦ (hw_d s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hw_lb : ∀ t ∈ Ici (0 : ℝ), -w t ≤ -w 0 * Real.exp (-1 * t) :=
    le_mul_exp_neg_of_hasDerivWithinAt_Ici hw_cont.fun_neg
      (fun s hs ↦ (hw_d s hs).fun_neg.hasDerivWithinAt) (fun _ _ ↦ by linarith)
  have hx_formula : ∀ t ∈ Ici (0 : ℝ), (γ t).2 = 1 - (1 - x₀) * Real.exp (-t) := fun t ht ↦ by
    have hweq : w t = w 0 * Real.exp (-1 * t) :=
      le_antisymm (hw_ub t ht) (by linarith only [hw_lb t ht])
    dsimp [w] at hweq
    rw [hx0] at hweq
    linarith only [hweq, show (x₀ - 1) * Real.exp (-1 * t) = -((1 - x₀) * Real.exp (-t)) by
      rw [neg_one_mul]; ring]
  have hγ_formula : ∀ t ∈ Ici (0 : ℝ), γ t = (0, 1 - (1 - x₀) * Real.exp (-t)) := fun t ht ↦
    Prod.ext (hR_zero t ht) (hx_formula t ht)
  have hR_lim : Filter.Tendsto (fun t ↦ (γ t).1) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hR_zero t ht).symm)
  have hx_lim : Filter.Tendsto (fun t ↦ (γ t).2) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun t ↦ 1 - (1 - x₀) * Real.exp (-1 * t)) Filter.atTop
        (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_mul_exp_neg (1 - x₀) zero_lt_one)
    refine (by simpa using hsub : Filter.Tendsto (fun t ↦ 1 - (1 - x₀) * Real.exp (-t))
      Filter.atTop (nhds 1)).congr' ?_
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hx_formula t ht).symm
  exact ⟨hγ_formula, by rw [nhds_prod_eq]; exact hR_lim.prodMk hx_lim⟩
end
end
end Papers.arxiv_2403_10938
