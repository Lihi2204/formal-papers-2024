module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Mengshi Lu, Pengyi Shi, "Patient
   Assignment and Prioritization for Multi-Stage Care with Reentrance", arXiv:2406.12135,
   https://arxiv.org/abs/2406.12135. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2406_12135.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Single-Nurse Priority Cost Monotonicity and Convexity (`arXiv:2406.12135v1`)

Formalization of Lemma 1 and Appendix B proof from Section 3 of
`arXiv:2406.12135v1` (*Patient Assignment and Prioritization for Multi-Stage Care with Reentrance*
by Wei Liu, Mengshi Lu, and Pengyi Shi), together with reusable monotonicity and convexity helpers
for nonnegative linear combinations of exponential functions `a ↦ b x ^ a`, and intended-domain
`R = 5`, two-nurse non-vacuity witnesses matching Section 5. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_12135.monotone_finset_sum_mul_rpow`: monotonicity of finite nonnegative
  combinations of `a ↦ b x ^ a` when `1 ≤ b x`.
- `Papers.arxiv_2406_12135.convexOn_finset_sum_mul_rpow`: convexity on `ℝ` of finite nonnegative
  combinations of `a ↦ b x ^ a` when `0 < b x`.
- `Papers.arxiv_2406_12135.nurseExpectedCost_eq_sum_holdingCost`: exact linearity decomposition
  of `nurseExpectedCost` into `∑ r, holdingCost r a * E[∑ t, X_{r,i,ns}^π(t)]`.
- `Papers.arxiv_2406_12135.monotone_nurseExpectedCost`,
  `Papers.arxiv_2406_12135.monotoneOn_nurseExpectedCost_Ici_zero`,
  `Papers.arxiv_2406_12135.convexOn_nurseExpectedCost`,
  `Papers.arxiv_2406_12135.convexOn_nurseExpectedCost_Ici_zero`: monotonicity and convexity of
  the single-nurse expected cost in the holding-cost exponent `a` for any `a`-independent policy.
- `Papers.arxiv_2406_12135.section5CareParameters`, `Papers.arxiv_2406_12135.witnessQueueState`:
  intended-domain `R = 5`, two-nurse stability, distinct `shortestFirstAction` vs.
  `longestFirstAction`, and strictly positive `nurseExpectedCost` witnesses.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2406_12135

/-! ### 1. Reusable Weighted-Exponential Monotonicity and Convexity Helpers -/

section WeightedExponential

/-- A finite nonnegative linear combination of exponential functions `a ↦ b x ^ a` with bases
`1 ≤ b x` is monotone increasing in `a`. -/
lemma monotone_finset_sum_mul_rpow {ι : Type*} (s : Finset ι) {b : ι → ℝ}
    (hb : ∀ x ∈ s, 1 ≤ b x) {w : ι → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) :
    Monotone fun a : ℝ ↦ ∑ x ∈ s, b x ^ a * w x := by
  intro a₁ a₂ ha
  refine Finset.sum_le_sum fun x hx ↦ ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hb x hx) ha) (hw x hx)

/-- A finite nonnegative linear combination of exponential functions `a ↦ b x ^ a` with positive
bases `0 < b x` is convex on `ℝ`. -/
lemma convexOn_finset_sum_mul_rpow {ι : Type*} (s : Finset ι) {b : ι → ℝ}
    (hb : ∀ x ∈ s, 0 < b x) {w : ι → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) :
    ConvexOn ℝ Set.univ fun a : ℝ ↦ ∑ x ∈ s, b x ^ a * w x := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hconv := (convexOn_rpow_left (hb i hi)).2 (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
  simp only [smul_eq_mul] at hconv
  calc
    b i ^ (p * x + q * y) * w i ≤ (p * b i ^ x + q * b i ^ y) * w i :=
      mul_le_mul_of_nonneg_right hconv (hw i hi)
    _ = p * (b i ^ x * w i) + q * (b i ^ y * w i) := by ring

end WeightedExponential

/-! ### 2. Lemma 1: Monotonicity and Convexity of Single-Nurse Expected Cost -/

section Lemma1

/-- Decomposition of the single-nurse expected cost into holding-cost factors `holdingCost r a`
multiplied by policy-dependent expected total needy visits `E[∑ t, X_{r,i,ns}^π(t)]`, which
are nonnegative and independent of `a`. -/
lemma nurseExpectedCost_eq_sum_holdingCost {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) (a : ℝ) :
    nurseExpectedCost T s₀ arr harr β γ π a =
      ∑ r : Fin R, holdingCost r a *
        ∫ ω, (∑ t : Fin T, ((ω t).needy r : ℝ)) ∂
          (singleNurseTrajPMF T s₀ arr harr β γ π).toMeasure := by
  let p := singleNurseTrajPMF T s₀ arr harr β γ π
  have hsupp : p.support.Finite := support_finite_singleNurseTrajPMF T s₀ arr harr β γ π
  rw [nurseExpectedCost_def, integral_toMeasure_eq_sum p hsupp]
  have hlhs :
      (∑ ω ∈ hsupp.toFinset, (p ω).toReal * ∑ t : Fin T, (ω t).periodCost a) =
        ∑ r : Fin R, ∑ ω ∈ hsupp.toFinset, ∑ t : Fin T,
          (p ω).toReal * (holdingCost r a * ((ω t).needy r : ℝ)) := by
    calc
      ∑ ω ∈ hsupp.toFinset, (p ω).toReal * ∑ t : Fin T, (ω t).periodCost a
          = ∑ ω ∈ hsupp.toFinset, ∑ t : Fin T, ∑ r : Fin R,
              (p ω).toReal * (holdingCost r a * ((ω t).needy r : ℝ)) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            simp_rw [NurseQueueState.periodCost_def, Finset.mul_sum]
      _ = ∑ ω ∈ hsupp.toFinset, ∑ r : Fin R, ∑ t : Fin T,
              (p ω).toReal * (holdingCost r a * ((ω t).needy r : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin R, ∑ ω ∈ hsupp.toFinset, ∑ t : Fin T,
              (p ω).toReal * (holdingCost r a * ((ω t).needy r : ℝ)) :=
            Finset.sum_comm
  rw [hlhs]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_toMeasure_eq_sum p hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- Lemma 1 (monotonicity, `arXiv:2406.12135v1`, Section 3): for any policy `π` independent of `a`,
the single-nurse expected cost `nurseExpectedCost` is monotone increasing in `a` on `ℝ`. -/
theorem monotone_nurseExpectedCost {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    Monotone (nurseExpectedCost T s₀ arr harr β γ π) := by
  have hfun : nurseExpectedCost T s₀ arr harr β γ π =
      fun a ↦ ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) ^ a *
        ∫ ω, (∑ t : Fin T, ((ω t).needy r : ℝ)) ∂
          (singleNurseTrajPMF T s₀ arr harr β γ π).toMeasure := by
    ext a
    rw [nurseExpectedCost_eq_sum_holdingCost]
    simp_rw [holdingCost_def]
  rw [hfun]
  refine monotone_finset_sum_mul_rpow Finset.univ ?_ ?_
  · intro r _
    exact_mod_cast Nat.succ_pos r.val
  · intro r _
    exact MeasureTheory.integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Lemma 1 (monotonicity on `[0, ∞)`): for any policy `π` independent of `a`,
`nurseExpectedCost` is monotone increasing on `Set.Ici 0`. -/
theorem monotoneOn_nurseExpectedCost_Ici_zero {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    MonotoneOn (nurseExpectedCost T s₀ arr harr β γ π) (Set.Ici 0) :=
  (monotone_nurseExpectedCost T s₀ arr harr β γ π).monotoneOn _

/-- Lemma 1 (convexity, `arXiv:2406.12135v1`, Section 3): for any policy `π` independent of `a`,
the single-nurse expected cost `nurseExpectedCost` is convex in `a` on `ℝ`. -/
theorem convexOn_nurseExpectedCost {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    ConvexOn ℝ Set.univ (nurseExpectedCost T s₀ arr harr β γ π) := by
  have hfun : nurseExpectedCost T s₀ arr harr β γ π =
      fun a ↦ ∑ r : Fin R, ((r.val + 1 : ℕ) : ℝ) ^ a *
        ∫ ω, (∑ t : Fin T, ((ω t).needy r : ℝ)) ∂
          (singleNurseTrajPMF T s₀ arr harr β γ π).toMeasure := by
    ext a
    rw [nurseExpectedCost_eq_sum_holdingCost]
    simp_rw [holdingCost_def]
  rw [hfun]
  refine convexOn_finset_sum_mul_rpow Finset.univ ?_ ?_
  · intro r _
    positivity
  · intro r _
    exact MeasureTheory.integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Lemma 1 (convexity on `[0, ∞)`): for any policy `π` independent of `a`,
`nurseExpectedCost` is convex on `Set.Ici 0`. -/
theorem convexOn_nurseExpectedCost_Ici_zero {R : ℕ} (T : ℕ) (s₀ : NurseQueueState R)
    (arr : ℕ → NurseQueueState R → PMF (Option (Fin R)))
    (harr : ∀ t s, (arr t s).support.Finite) (β γ : I)
    (π : (t : ℕ) → (Fin (t + 1) → NurseQueueState R) → PMF (Option (Fin R))) :
    ConvexOn ℝ (Set.Ici 0) (nurseExpectedCost T s₀ arr harr β γ π) :=
  (convexOn_nurseExpectedCost T s₀ arr harr β γ π).subset (Set.subset_univ _) (convex_Ici 0)

end Lemma1

/-! ### 3. Intended-Domain Non-Vacuity Witnesses (Section 5, `R = 5`, Two Nurses) -/

section NonVacuityWitnesses

/-- Normalized initial patient-type probabilities from Section 5 of `arXiv:2406.12135v1`,
obtained by normalizing `[0, 0.3380, 0.2238, 0.1481, 0.0981]` by `0.8080`. -/
def section5ThetaWeights : Fin 5 → ℝ :=
  ![0, 3380 / 8080, 2238 / 8080, 1481 / 8080, 981 / 8080]

/-- Nonnegativity of each weight in `section5ThetaWeights`. -/
lemma section5ThetaWeights_nonneg (r : Fin 5) : 0 ≤ section5ThetaWeights r := by
  fin_cases r <;> norm_num [section5ThetaWeights]

/-- Unit-sum normalization of `section5ThetaWeights`. -/
lemma section5ThetaWeights_sum : ∑ r : Fin 5, section5ThetaWeights r = 1 := by
  rw [Fin.sum_univ_five]
  norm_num [section5ThetaWeights]

/-- Initial patient-type probability mass function `θ` for `R = 5` matching Section 5. -/
def section5Theta : PMF (Fin 5) :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (section5ThetaWeights r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ section5ThetaWeights_nonneg r),
      section5ThetaWeights_sum, ENNReal.ofReal_one])

/-- Category 1 patients (`r = 0 : Fin 5`) have zero arrival probability under `section5Theta`. -/
@[simp]
lemma section5Theta_zero : section5Theta 0 = 0 := by
  simp [section5Theta, section5ThetaWeights]

/-- Category 2 patients (`r = 1 : Fin 5`) have positive probability under `section5Theta`. -/
lemma section5Theta_one_ne_zero : section5Theta 1 ≠ 0 := by
  simp [section5Theta, section5ThetaWeights]

/-- Concrete `R = 5` queueing parameters matching Section 5 (`α = 0.2`, `β = 0.8`, `γ = 0.1`)
and normalized `θ`. -/
def section5CareParameters : CareParameters 5 where
  α := ⟨1 / 5, by norm_num⟩
  β := ⟨4 / 5, by norm_num⟩
  γ := ⟨1 / 10, by norm_num⟩
  θ := section5Theta

/-- All rate probabilities `α, β, γ` in `section5CareParameters` are strictly positive. -/
lemma section5CareParameters_pos :
    0 < (section5CareParameters.α : ℝ) ∧
      0 < (section5CareParameters.β : ℝ) ∧
      0 < (section5CareParameters.γ : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [section5CareParameters]

/-- Category 1 patients (`r = 0 : Fin 5`) have zero initial probability in
`section5CareParameters`. -/
lemma section5CareParameters_theta_zero : section5CareParameters.θ 0 = 0 :=
  section5Theta_zero

/-- Expected number of visits for `section5CareParameters` equals `24303 / 8080`. -/
lemma section5CareParameters_expectedStages :
    section5CareParameters.expectedStages = 24303 / 8080 := by
  rw [CareParameters.expectedStages_def, Fin.sum_univ_five]
  have hθ : ∀ r : Fin 5, (section5CareParameters.θ r).toReal = section5ThetaWeights r := fun r ↦ by
    change (section5Theta r).toReal = section5ThetaWeights r
    simp [section5Theta, ENNReal.toReal_ofReal (section5ThetaWeights_nonneg r)]
  simp only [hθ, Fin.val_zero, Fin.val_one, section5ThetaWeights]
  norm_num

/-- The `R = 5`, two-nurse system with `section5CareParameters` satisfies `IsStable 2`. -/
theorem section5CareParameters_isStable_two : section5CareParameters.IsStable 2 := by
  rw [CareParameters.isStable_def, section5CareParameters_expectedStages]
  norm_num [section5CareParameters]

/-- A multi-stage `R = 5` queue state containing needy patients at stages `2` and `4` (`r = 1`
and `r = 3` in `Fin 5`) as well as a content patient at stage `2`. -/
def witnessQueueState : NurseQueueState 5 where
  needy := ![0, 1, 0, 1, 0]
  content := ![0, 1, 0, 0]

/-- On `witnessQueueState`, `shortestFirstAction` selects stage `2` (`r = 1 : Fin 5`). -/
lemma shortestFirstAction_witnessQueueState :
    shortestFirstAction witnessQueueState = some 1 := by
  rw [shortestFirstAction_def]
  dsimp only
  set active := (Finset.univ : Finset (Fin 5)).filter (fun r ↦ 0 < witnessQueueState.needy r)
  have h1 : (1 : Fin 5) ∈ active := by
    simp only [active, witnessQueueState]
    decide
  have hne : active.Nonempty := ⟨1, h1⟩
  simp only [hne, ↓reduceDIte]
  congr 1

/-- On `witnessQueueState`, `longestFirstAction` selects stage `4` (`r = 3 : Fin 5`). -/
lemma longestFirstAction_witnessQueueState :
    longestFirstAction witnessQueueState = some 3 := by
  rw [longestFirstAction_def]
  dsimp only
  set active := (Finset.univ : Finset (Fin 5)).filter (fun r ↦ 0 < witnessQueueState.needy r)
  have h3 : (3 : Fin 5) ∈ active := by
    simp only [active, witnessQueueState]
    decide
  have hne : active.Nonempty := ⟨3, h3⟩
  simp only [hne, ↓reduceDIte]
  congr 1

/-- `shortestFirstAction` and `longestFirstAction` disagree on `witnessQueueState`. -/
theorem shortestFirstAction_ne_longestFirstAction_witness :
    shortestFirstAction witnessQueueState ≠ longestFirstAction witnessQueueState := by
  rw [shortestFirstAction_witnessQueueState, longestFirstAction_witnessQueueState]
  decide

/-- Deterministic stationary shortest-first policy for `R = 5`. -/
def witnessShortestFirstPolicy :
    (t : ℕ) → (Fin (t + 1) → NurseQueueState 5) → PMF (Option (Fin 5)) :=
  fun t hist ↦ PMF.pure (shortestFirstAction (hist (Fin.last t)))

/-- Non-vacuity of `nurseExpectedCost` for `T = 1` under `section5CareParameters`,
`witnessQueueState`, and `witnessShortestFirstPolicy`: the expected holding cost is strictly
positive for every exponent `a : ℝ`. -/
theorem witnessNurseExpectedCost_pos (a : ℝ) :
    0 < nurseExpectedCost 1 witnessQueueState
      (fun _ _ ↦ arrivalPMF section5CareParameters.α section5CareParameters.θ)
      (fun _ _ ↦ support_finite_arrivalPMF _ _)
      section5CareParameters.β section5CareParameters.γ
      witnessShortestFirstPolicy a := by
  let arr : ℕ → NurseQueueState 5 → PMF (Option (Fin 5)) :=
    fun _ _ ↦ arrivalPMF section5CareParameters.α section5CareParameters.θ
  let harr : ∀ t s, (arr t s).support.Finite := fun _ _ ↦ support_finite_arrivalPMF _ _
  let p := singleNurseTrajPMF 1 witnessQueueState arr harr
    section5CareParameters.β section5CareParameters.γ witnessShortestFirstPolicy
  have hsupp : p.support.Finite :=
    support_finite_singleNurseTrajPMF 1 witnessQueueState arr harr
      section5CareParameters.β section5CareParameters.γ witnessShortestFirstPolicy
  rw [nurseExpectedCost_def, integral_toMeasure_eq_sum p hsupp]
  have harr_supp : (some (1 : Fin 5)) ∈ (arr 0 witnessQueueState).support := by
    change (some (1 : Fin 5)) ∈
      (arrivalPMF section5CareParameters.α section5CareParameters.θ).support
    rw [arrivalPMF_def, PMF.mem_support_bind_iff]
    refine ⟨true, ?_, ?_⟩
    · rw [PMF.mem_support_iff, bernoulliBoolPMF_true]
      norm_num [section5CareParameters]
    · simp only [↓reduceIte, PMF.mem_support_map_iff]
      exact ⟨1, (PMF.mem_support_iff _ _).mpr section5Theta_one_ne_zero, rfl⟩
  let ω₀ : Fin 1 → NurseQueueState 5 := fun _ ↦ witnessQueueState.addArrival (some 1)
  have hω₀_supp : ω₀ ∈ p.support := by
    change ω₀ ∈ (singleNurseTrajPMF 1 witnessQueueState arr harr
      section5CareParameters.β section5CareParameters.γ witnessShortestFirstPolicy).support
    rw [singleNurseTrajPMF_succ, singleNursePrefixPMF_zero, PMF.mem_support_map_iff]
    exact ⟨some 1, harr_supp, rfl⟩
  have hω₀_mem : ω₀ ∈ hsupp.toFinset := hsupp.mem_toFinset.mpr hω₀_supp
  have hp_pos : 0 < (p ω₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p ω₀).mp hω₀_supp) (p.apply_ne_top ω₀)
  have hcost_ω₀ : 0 < ∑ t : Fin 1, (ω₀ t).periodCost a := by
    rw [Fin.sum_univ_one, NurseQueueState.periodCost_def]
    have hterm_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin 5)),
        0 ≤ holdingCost r a * (((ω₀ 0).needy r : ℕ) : ℝ) := fun r _ ↦ by
      rw [holdingCost_def]
      positivity
    have hterm_pos : 0 < holdingCost (1 : Fin 5) a * (((ω₀ 0).needy 1 : ℕ) : ℝ) := by
      have hneedy : (ω₀ 0).needy 1 = 2 := by
        simp [ω₀, witnessQueueState]
      rw [holdingCost_def, hneedy]
      positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum hterm_nonneg (Finset.mem_univ (1 : Fin 5)))
  have hsum_nonneg : ∀ ω ∈ hsupp.toFinset,
      0 ≤ (p ω).toReal * ∑ t : Fin 1, (ω t).periodCost a := fun ω _ ↦ by
    refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun t _ ↦ ?_)
    rw [NurseQueueState.periodCost_def]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    rw [holdingCost_def]
    positivity
  exact lt_of_lt_of_le (mul_pos hp_pos hcost_ω₀) (Finset.single_le_sum hsum_nonneg hω₀_mem)

end NonVacuityWitnesses

end Papers.arxiv_2406_12135
