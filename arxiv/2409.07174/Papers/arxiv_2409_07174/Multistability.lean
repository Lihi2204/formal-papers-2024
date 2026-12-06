module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, Janardhan Chevala,
   Prashant M. Gade, "Dynamical Analysis Of Fractional Order Generalized Logistic Map",
   arXiv:2409.07174, https://arxiv.org/abs/2409.07174v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07174.MapAndEquilibria

import Mathlib.Basic.Real.Basic

/-!
# Periodic Orbit Absence, Stability Monotonicity, and Multistability

Formalizes the analytical results of Sections 4 and 7 of S. Bhalekar, J. Chevala, and P. M. Gade,
*Dynamical Analysis Of Fractional Order Generalized Logistic Map* (`arXiv:2409.07174v1`,
`GLM-Arxiv.tex`, lines 187–305 and 438–476) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2409_07174.glm_periodic_orbit_eq_const`,
  `Papers.arxiv_2409_07174.glm_no_nontrivial_periodic_orbit`: non-existence of non-constant exact
  periodic orbits for fractional orders `0 < α < 1`.
- `Papers.arxiv_2409_07174.glmLinearStableSet`,
  `Papers.arxiv_2409_07174.glmLinearStableSet_mono`,
  `Papers.arxiv_2409_07174.glmLinearStableSet_eq1_strictMono`: monotonicity and strict inclusion
  of the linear stability region as the fractional order `α` increases.
- `Papers.arxiv_2409_07174.HasCoexistingStableEquilibria`,
  `Papers.arxiv_2409_07174.hasCoexistingStableEquilibria_for_all_alpha`,
  `Papers.arxiv_2409_07174.glm_multistability_basin_separation`: coexisting asymptotically stable
  equilibria across `0 < α ≤ 1` and exact basin separation at `r = -97 / 100`.

## Source correspondence

- `GLM-Arxiv.tex:188, 205, 252`: `glm_periodic_orbit_eq_const`, `glm_no_nontrivial_periodic_orbit`,
  `glmLinearStableSet_mono`, `glmLinearStableSet_eq1_strictMono`, `glm_sec4_convergent_eq1`, and
  `glm_sec4_convergent_eq2` (note that at `μ = 2, r = 1 / 10` in `GLM-Arxiv.tex:252`, `glmEq1 = 0`
  has multiplier `2 > 1` while `glmEq2 2 (1 / 10)` is the asymptotically stable equilibrium).
- `GLM-Arxiv.tex:438–456`: integer-order reduction `glm_sol_one_iff_eq9` and
  `glm_orbit_one_eq_iterate`, stability criteria `isAsymptoticallyStable_one_of_deriv_mem_Ioo` and
  `isAsymptoticallyStable_one_glmEq1`, multistability theorems
  `hasCoexistingStableEquilibria_for_all_alpha` and
  `hasCoexistingStableEquilibria_one_three_halves`,
  and basin separation `glm_multistability_basin_separation` at `r = -97 / 100` between
  `x₀ = 9 / 10` and `x₀ = 11 / 10`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07174

open DiscreteFractional Dynamics Filter
open scoped Topology

/-! ### Section 4: Periodic Orbit Absence, Stability Region Monotonicity, and Examples -/

section Section4Results

/-- Every exact periodic Volterra trajectory of `glmMap μ r` for fractional order `0 < α < 1`
and period `T > 0` is constant at an equilibrium point. -/
theorem glm_periodic_orbit_eq_const {α μ r : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {x : ℕ → ℝ} {T : ℕ} (hT : 0 < T) (hsol : volterraMapSol α (glmMap μ r) x)
    (hper : ∀ t : ℕ, x (t + T) = x t) :
    (∀ t : ℕ, x t = x 0) ∧ IsEquilibrium (glmMap μ r) (x 0) :=
  eq_const_of_periodic_volterraMapSol h0 h1 hT hsol hper

/-- There is no non-constant exact periodic trajectory of `glmMap μ r` for fractional order
`0 < α < 1` and period `T > 0`. -/
theorem glm_no_nontrivial_periodic_orbit {α μ r : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {T : ℕ} (hT : 0 < T) :
    ¬ ∃ x : ℕ → ℝ, volterraMapSol α (glmMap μ r) x ∧
      (∀ t : ℕ, x (t + T) = x t) ∧ (∃ t : ℕ, x t ≠ x 0) := by
  rintro ⟨x, hsol, hper, t, ht⟩
  exact ht ((glm_periodic_orbit_eq_const h0 h1 hT hsol hper).1 t)

/-- Linear asymptotic stability region in the `(μ, r)`-plane at fractional order `α` for an
equilibrium family `eqPt μ r`. -/
@[expose] def glmLinearStableSet (α : ℝ) (eqPt : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | IsEquilibrium (glmMap p.1 p.2) (eqPt p.1 p.2) ∧
    glmDenom p.1 p.2 (eqPt p.1 p.2) ≠ 0 ∧
    1 - (2 : ℝ) ^ α < deriv (glmMap p.1 p.2) (eqPt p.1 p.2) ∧
    deriv (glmMap p.1 p.2) (eqPt p.1 p.2) < 1}

/-- Set-comprehension form of `glmLinearStableSet`. -/
theorem glmLinearStableSet_def (α : ℝ) (eqPt : ℝ → ℝ → ℝ) :
    glmLinearStableSet α eqPt =
      {p | IsEquilibrium (glmMap p.1 p.2) (eqPt p.1 p.2) ∧
        glmDenom p.1 p.2 (eqPt p.1 p.2) ≠ 0 ∧
        1 - (2 : ℝ) ^ α < deriv (glmMap p.1 p.2) (eqPt p.1 p.2) ∧
        deriv (glmMap p.1 p.2) (eqPt p.1 p.2) < 1} := rfl

/-- Membership characterization for `glmLinearStableSet`. -/
@[simp, grind =]
theorem mem_glmLinearStableSet_iff (α : ℝ) (eqPt : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ glmLinearStableSet α eqPt ↔
      IsEquilibrium (glmMap p.1 p.2) (eqPt p.1 p.2) ∧
        glmDenom p.1 p.2 (eqPt p.1 p.2) ≠ 0 ∧
        1 - (2 : ℝ) ^ α < deriv (glmMap p.1 p.2) (eqPt p.1 p.2) ∧
        deriv (glmMap p.1 p.2) (eqPt p.1 p.2) < 1 := Iff.rfl

/-- Monotonicity of the linear stability region `glmLinearStableSet α eqPt` in `α`: increasing
`α` enlarges the stability region. -/
theorem glmLinearStableSet_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (eqPt : ℝ → ℝ → ℝ) :
    glmLinearStableSet α₁ eqPt ⊆ glmLinearStableSet α₂ eqPt := by
  intro p hp
  rcases (mem_glmLinearStableSet_iff α₁ eqPt p).mp hp with ⟨heq, hden, hlo, hhi⟩
  have hpow : (2 : ℝ) ^ α₁ ≤ (2 : ℝ) ^ α₂ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα
  exact (mem_glmLinearStableSet_iff α₂ eqPt p).mpr ⟨heq, hden, by linarith, hhi⟩

/-- Strict monotonicity of the linear stability region for `glmEq1` with respect to `0 < α₁ < α₂`:
`glmLinearStableSet α₁ (fun _ _ ↦ glmEq1) ⊂ glmLinearStableSet α₂ (fun _ _ ↦ glmEq1)`. -/
theorem glmLinearStableSet_eq1_strictMono {α₁ α₂ : ℝ} (h0 : 0 < α₁) (hlt : α₁ < α₂) :
    glmLinearStableSet α₁ (fun _ _ ↦ glmEq1) ⊂ glmLinearStableSet α₂ (fun _ _ ↦ glmEq1) := by
  refine ⟨glmLinearStableSet_mono hlt.le _, fun hsub ↦ ?_⟩
  let μ₀ : ℝ := (1 - (2 : ℝ) ^ α₁ + (1 - (2 : ℝ) ^ α₂)) / 2
  have hpow_lt : (2 : ℝ) ^ α₁ < (2 : ℝ) ^ α₂ :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ α₁ := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) h0
  have hmem₂ : (μ₀, (0 : ℝ)) ∈ glmLinearStableSet α₂ (fun _ _ ↦ glmEq1) := by
    rw [mem_glmLinearStableSet_iff]
    refine ⟨isEquilibrium_glmEq1 μ₀ 0, ?_, ?_, ?_⟩
    · simp [glmEq1_eq_zero]
    · simp only [glmEq1_eq_zero, deriv_glmMap_zero]
      dsimp [μ₀]; linarith
    · simp only [glmEq1_eq_zero, deriv_glmMap_zero]
      dsimp [μ₀]; linarith
  have hmem₁ := hsub hmem₂
  rw [mem_glmLinearStableSet_iff] at hmem₁
  have hlo₁ : 1 - (2 : ℝ) ^ α₁ < μ₀ := by
    have h := hmem₁.2.2.1
    rwa [glmEq1_eq_zero, deriv_glmMap_zero] at h
  dsimp [μ₀] at hlo₁
  linarith

private lemma two_rpow_one_fifth_gt : (21 / 20 : ℝ) < (2 : ℝ) ^ (1 / 5 : ℝ) := by
  by_contra hle
  push Not at hle
  have hpow : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) ≤ (21 / 20 : ℝ) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 5
  have htwo : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [htwo] at hpow
  norm_num at hpow

/-- Asymptotic stability of `glmEq1 = 0` at `α = 1 / 5`, `r = 7 / 2`, `μ = -1 / 20`. -/
theorem glm_sec4_convergent_eq1 :
    IsAsymptoticallyStable (1 / 5) (glmMap (-1 / 20) (7 / 2)) glmEq1 := by
  refine isAsymptoticallyStable_glmEq1 (by norm_num) (by norm_num) ?_ (by norm_num) (7 / 2)
  linarith [two_rpow_one_fifth_gt]

/-- Asymptotic stability of `glmEq2 2 (1 / 10)` at `α = 4 / 5`, `r = 1 / 10`, `μ = 2`. -/
theorem glm_sec4_convergent_eq2 :
    IsAsymptoticallyStable (4 / 5) (glmMap 2 (1 / 10)) (glmEq2 2 (1 / 10)) := by
  have hΔ : glmDiscriminant 2 (1 / 10) = 101 / 25 := by
    rw [glmDiscriminant_apply]; norm_num
  have hs_lo : (2 : ℝ) < Real.sqrt (glmDiscriminant 2 (1 / 10)) := by
    rw [hΔ, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : Real.sqrt (glmDiscriminant 2 (1 / 10)) < 101 / 50 := by
    rw [hΔ, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 101 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden_gt : (1 / 5 : ℝ) < 2 * (1 / 10 - 1) + Real.sqrt (glmDiscriminant 2 (1 / 10)) := by
    linarith
  have hden_sq :
      (1 / 25 : ℝ) < (2 * (1 / 10 - 1) + Real.sqrt (glmDiscriminant 2 (1 / 10))) ^ 2 := by
    nlinarith
  have hderiv_pos : 0 < glmDerivEq2 2 (1 / 10) := by
    rw [glmDerivEq2_apply]
    exact div_pos (by linarith) (by linarith)
  have hderiv_lt : glmDerivEq2 2 (1 / 10) < 1 := by
    rw [glmDerivEq2_apply, div_lt_one (by linarith)]
    linarith
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4 / 5)
  exact isAsymptoticallyStable_glmEq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hderiv_lt

end Section4Results

/-! ### Section 7: Integer-Order Reduction and Multistability -/

section Multistability

/-- Integer-order (`α = 1`) reduction: a Volterra solution of order `1` for `glmMap μ r` is
equivalent to the classical difference equation `x (t + 1) = glmMap μ r (x t)`. -/
theorem glm_sol_one_iff_eq9 (μ r : ℝ) (x : ℕ → ℝ) :
    volterraMapSol 1 (glmMap μ r) x ↔ ∀ t : ℕ, x (t + 1) = glmMap μ r (x t) :=
  volterraMapSol_one_iff (glmMap μ r) x

/-- Integer-order (`α = 1`) Volterra orbit of `glmMap μ r` equals the discrete iterate
`(glmMap μ r)^[t] x₀`. -/
theorem glm_orbit_one_eq_iterate (μ r x₀ : ℝ) (t : ℕ) :
    volterraMapOrbit 1 (glmMap μ r) x₀ t = (glmMap μ r)^[t] x₀ :=
  volterraMapOrbit_one_eq_iterate (glmMap μ r) x₀ t

/-- Integer-order (`α = 1`) local asymptotic stability criterion `-1 < f'(x*) < 1` for any
equilibrium `xStar` of `glmMap μ r`. -/
theorem isAsymptoticallyStable_one_of_deriv_mem_Ioo {μ r xStar : ℝ}
    (heq : IsEquilibrium (glmMap μ r) xStar)
    (hlo : -1 < deriv (glmMap μ r) xStar) (hhi : deriv (glmMap μ r) xStar < 1) :
    IsAsymptoticallyStable 1 (glmMap μ r) xStar := by
  have hd := glmDenom_ne_zero_of_isEquilibrium heq
  have hderiv : HasDerivAt (glmMap μ r) (deriv (glmMap μ r) xStar) xStar :=
    (hasDerivAt_glmMap hd).differentiableAt.hasDerivAt
  refine isAsymptoticallyStable_of_deriv_mem_Ioo zero_lt_one le_rfl heq hderiv ?_ hhi
  rw [Real.rpow_one]; norm_num; exact hlo

/-- Integer-order (`α = 1`) asymptotic stability of `glmEq1 = 0` for `-1 < μ < 1`. -/
theorem isAsymptoticallyStable_one_glmEq1 {μ : ℝ} (hlo : -1 < μ) (hhi : μ < 1) (r : ℝ) :
    IsAsymptoticallyStable 1 (glmMap μ r) glmEq1 :=
  isAsymptoticallyStable_glmEq1 zero_lt_one le_rfl (by rw [Real.rpow_one]; linarith) hhi r

/-- Existence of at least two distinct asymptotically stable equilibria of `glmMap μ r` at
fractional or integer order `α`. -/
@[expose] def HasCoexistingStableEquilibria (α μ r : ℝ) : Prop :=
  ∃ xStar yStar : ℝ, xStar ≠ yStar ∧
    IsAsymptoticallyStable α (glmMap μ r) xStar ∧
    IsAsymptoticallyStable α (glmMap μ r) yStar

/-- Definitional expansion of `HasCoexistingStableEquilibria`. -/
theorem hasCoexistingStableEquilibria_def (α μ r : ℝ) :
    HasCoexistingStableEquilibria α μ r =
      (∃ xStar yStar : ℝ, xStar ≠ yStar ∧
        IsAsymptoticallyStable α (glmMap μ r) xStar ∧
        IsAsymptoticallyStable α (glmMap μ r) yStar) := rfl

/-- Characterization of `HasCoexistingStableEquilibria`. -/
@[simp]
theorem hasCoexistingStableEquilibria_iff (α μ r : ℝ) :
    HasCoexistingStableEquilibria α μ r ↔
      ∃ xStar yStar : ℝ, xStar ≠ yStar ∧
        IsAsymptoticallyStable α (glmMap μ r) xStar ∧
        IsAsymptoticallyStable α (glmMap μ r) yStar := Iff.rfl

private lemma glmDiscriminant_six_fifths :
    glmDiscriminant (6 / 5) (-97 / 100) = 58281 / 62500 := by
  rw [glmDiscriminant_apply]; norm_num

private lemma sqrt_glmDiscriminant_six_fifths_gt :
    (241 / 250 : ℝ) < Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100)) := by
  rw [glmDiscriminant_six_fifths, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 241 / 250)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_glmDiscriminant_six_fifths_lt :
    Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100)) < 242 / 250 := by
  rw [glmDiscriminant_six_fifths, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 242 / 250)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- At `μ = 6 / 5` and `r = -97 / 100`, `glmEq2` is asymptotically stable for every `0 < α ≤ 1`. -/
theorem isAsymptoticallyStable_glmEq2_six_fifths {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    IsAsymptoticallyStable α (glmMap (6 / 5) (-97 / 100)) (glmEq2 (6 / 5) (-97 / 100)) := by
  have hΔ : 0 ≤ glmDiscriminant (6 / 5) (-97 / 100) := by
    rw [glmDiscriminant_six_fifths]; norm_num
  have hs_lo := sqrt_glmDiscriminant_six_fifths_gt
  have hs_hi := sqrt_glmDiscriminant_six_fifths_lt
  have hden_lt : (6 / 5 : ℝ) * (-97 / 100 - 1) +
      Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100)) < -1 := by linarith
  have hden_sq : (1 : ℝ) < ((6 / 5 : ℝ) * (-97 / 100 - 1) +
      Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100))) ^ 2 := by nlinarith
  have hderiv_pos : 0 < glmDerivEq2 (6 / 5) (-97 / 100) := by
    rw [glmDerivEq2_apply]
    exact div_pos (by nlinarith) (by linarith)
  have hderiv_lt : glmDerivEq2 (6 / 5) (-97 / 100) < 1 := by
    rw [glmDerivEq2_apply, div_lt_one (by linarith)]
    linarith
  have hpow : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) h0
  exact isAsymptoticallyStable_glmEq2 h0 h1 (by norm_num) (by norm_num) hΔ
    (by linarith) hderiv_lt

/-- At `μ = 6 / 5` and `r = -97 / 100`, `glmEq3` is asymptotically stable for every `0 < α ≤ 1`. -/
theorem isAsymptoticallyStable_glmEq3_six_fifths {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    IsAsymptoticallyStable α (glmMap (6 / 5) (-97 / 100)) (glmEq3 (6 / 5) (-97 / 100)) := by
  have hΔ : 0 ≤ glmDiscriminant (6 / 5) (-97 / 100) := by
    rw [glmDiscriminant_six_fifths]; norm_num
  have hs_lo := sqrt_glmDiscriminant_six_fifths_gt
  have hs_hi := sqrt_glmDiscriminant_six_fifths_lt
  have hden_gt : (3 : ℝ) < -((6 / 5 : ℝ) * (-97 / 100 - 1)) +
      Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100)) := by linarith
  have hden_sq : (9 : ℝ) < (-((6 / 5 : ℝ) * (-97 / 100 - 1)) +
      Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100))) ^ 2 := by nlinarith
  have hderiv_pos : 0 < glmDerivEq3 (6 / 5) (-97 / 100) := by
    rw [glmDerivEq3_apply]
    exact div_pos (by nlinarith) (by linarith)
  have hderiv_lt : glmDerivEq3 (6 / 5) (-97 / 100) < 1 := by
    rw [glmDerivEq3_apply, div_lt_one (by linarith)]
    linarith
  have hpow : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) h0
  exact isAsymptoticallyStable_glmEq3 h0 h1 (by norm_num) (by norm_num) hΔ
    (by linarith) hderiv_lt

/-- Multistability for all fractional and integer orders `0 < α ≤ 1`: at `μ = 6 / 5` and
`r = -97 / 100`, `glmEq2` and `glmEq3` are distinct and simultaneously asymptotically stable. -/
theorem hasCoexistingStableEquilibria_for_all_alpha {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    HasCoexistingStableEquilibria α (6 / 5) (-97 / 100) := by
  refine ⟨glmEq2 (6 / 5) (-97 / 100), glmEq3 (6 / 5) (-97 / 100), ?_,
    isAsymptoticallyStable_glmEq2_six_fifths h0 h1,
    isAsymptoticallyStable_glmEq3_six_fifths h0 h1⟩
  have hs_pos : 0 < Real.sqrt (glmDiscriminant (6 / 5) (-97 / 100)) :=
    lt_trans (by norm_num) sqrt_glmDiscriminant_six_fifths_gt
  rw [glmEq2_apply, glmEq3_apply]
  intro heq
  have hmul := congrArg (· * (2 * (-97 / 100 : ℝ) * (6 / 5))) heq
  rw [div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num)] at hmul
  linarith

/-- Integer-order (`α = 1`) multistability at `μ = 3 / 2` and `r = -97 / 100`: `glmEq2` and
`glmEq3` are distinct and simultaneously asymptotically stable. -/
theorem hasCoexistingStableEquilibria_one_three_halves :
    HasCoexistingStableEquilibria 1 (3 / 2) (-97 / 100) := by
  have hΔ : glmDiscriminant (3 / 2) (-97 / 100) = 116481 / 40000 := by
    rw [glmDiscriminant_apply]; norm_num
  have hs_lo : (1706 / 1000 : ℝ) < Real.sqrt (glmDiscriminant (3 / 2) (-97 / 100)) := by
    rw [hΔ, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1706 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : Real.sqrt (glmDiscriminant (3 / 2) (-97 / 100)) < 1707 / 1000 := by
    rw [hΔ, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1707 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hΔ_nn : 0 ≤ glmDiscriminant (3 / 2) (-97 / 100) := by rw [hΔ]; norm_num
  have hden2_lt : (3 / 2 : ℝ) * (-97 / 100 - 1) +
      Real.sqrt (glmDiscriminant (3 / 2) (-97 / 100)) < -6 / 5 := by linarith
  have hden2_sq : (36 / 25 : ℝ) < ((3 / 2 : ℝ) * (-97 / 100 - 1) +
      Real.sqrt (glmDiscriminant (3 / 2) (-97 / 100))) ^ 2 := by nlinarith
  have h2_lo : (1 - (2 : ℝ) ^ (1 : ℝ)) < glmDerivEq2 (3 / 2) (-97 / 100) := by
    rw [Real.rpow_one, show (1 - 2 : ℝ) = -1 by norm_num, glmDerivEq2_apply,
      lt_div_iff₀ (by linarith)]
    linarith
  have h2_hi : glmDerivEq2 (3 / 2) (-97 / 100) < 1 := by
    rw [glmDerivEq2_apply, div_lt_one (by linarith)]
    linarith
  have hden3_gt : (4 : ℝ) < -((3 / 2 : ℝ) * (-97 / 100 - 1)) +
      Real.sqrt (glmDiscriminant (3 / 2) (-97 / 100)) := by linarith
  have hden3_sq : (16 : ℝ) < (-((3 / 2 : ℝ) * (-97 / 100 - 1)) +
      Real.sqrt (glmDiscriminant (3 / 2) (-97 / 100))) ^ 2 := by nlinarith
  have h3_lo : (1 - (2 : ℝ) ^ (1 : ℝ)) < glmDerivEq3 (3 / 2) (-97 / 100) := by
    rw [Real.rpow_one, show (1 - 2 : ℝ) = -1 by norm_num, glmDerivEq3_apply,
      lt_div_iff₀ (by linarith)]
    linarith
  have h3_hi : glmDerivEq3 (3 / 2) (-97 / 100) < 1 := by
    rw [glmDerivEq3_apply, div_lt_one (by linarith)]
    linarith
  refine ⟨glmEq2 (3 / 2) (-97 / 100), glmEq3 (3 / 2) (-97 / 100), ?_,
    isAsymptoticallyStable_glmEq2 zero_lt_one le_rfl (by norm_num) (by norm_num) hΔ_nn
      h2_lo h2_hi,
    isAsymptoticallyStable_glmEq3 zero_lt_one le_rfl (by norm_num) (by norm_num) hΔ_nn
      h3_lo h3_hi⟩
  rw [glmEq2_apply, glmEq3_apply]
  intro heq
  have hmul := congrArg (· * (2 * (-97 / 100 : ℝ) * (3 / 2))) heq
  rw [div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num)] at hmul
  linarith

private lemma glmDiscriminant_pos_of_basin {μ : ℝ} (hμ₁ : 1 < μ) :
    0 < glmDiscriminant μ (-97 / 100) := by
  rw [glmDiscriminant_eq_factored]
  have hfac : 0 < 4 * (-97 / 100 : ℝ) + μ * (1 - (-97 / 100 : ℝ)) ^ 2 := by nlinarith
  exact mul_pos (by linarith) hfac

private lemma glmEq3_neg_of_basin {μ : ℝ} (hμ₁ : 1 < μ) :
    glmEq3 μ (-97 / 100) < 0 := by
  have hΔ := glmDiscriminant_pos_of_basin hμ₁
  have hnum : 0 < μ + (-97 / 100 : ℝ) * μ + Real.sqrt (glmDiscriminant μ (-97 / 100)) :=
    add_pos (by nlinarith) (Real.sqrt_pos.mpr hΔ)
  have hden : 2 * (-97 / 100 : ℝ) * μ < 0 := by linarith
  rw [glmEq3_apply]
  exact div_neg_of_pos_of_neg hnum hden

private lemma glmEq2_pos_of_basin {μ : ℝ} (hμ₁ : 1 < μ) :
    0 < glmEq2 μ (-97 / 100) := by
  have hΔ := glmDiscriminant_pos_of_basin hμ₁
  have hsq : (μ + (-97 / 100 : ℝ) * μ) ^ 2 < glmDiscriminant μ (-97 / 100) := by
    rw [glmDiscriminant_apply]; nlinarith
  have hlt : μ + (-97 / 100 : ℝ) * μ < Real.sqrt (glmDiscriminant μ (-97 / 100)) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ μ + (-97 / 100 : ℝ) * μ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hnum : μ + (-97 / 100 : ℝ) * μ - Real.sqrt (glmDiscriminant μ (-97 / 100)) < 0 := by
    linarith
  have hden : 2 * (-97 / 100 : ℝ) * μ < 0 := by linarith
  rw [glmEq2_apply]
  exact div_pos_of_neg_of_neg hnum hden

private lemma glmMap_mapsTo_unitInterval_basin {μ : ℝ} (hμ₁ : 1 < μ) (hμ₂ : μ ≤ 2) :
    Set.MapsTo (glmMap μ (-97 / 100)) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  have hg_lo : 0 ≤ logisticMap μ x := by
    rw [logisticMap_apply]
    exact mul_nonneg (mul_nonneg (by linarith) hx.1) (sub_nonneg.mpr hx.2)
  have hg_hi : logisticMap μ x ≤ 1 / 2 := by
    rw [logisticMap_eq_vertex_form]
    have hsq : 0 ≤ μ * (x - 1 / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hden_pos : 0 < glmDenom μ (-97 / 100) x := by
    rw [glmDenom_apply]; linarith
  refine ⟨div_nonneg hg_lo hden_pos.le, ?_⟩
  rw [glmMap_apply, div_le_one hden_pos, glmDenom_apply]
  linarith

private lemma glmDenom_ge_one_of_nonpos {μ : ℝ} (hμ₁ : 1 < μ) {x : ℝ} (hx : x ≤ 0) :
    1 ≤ glmDenom μ (-97 / 100) x := by
  have hg : logisticMap μ x ≤ 0 := by
    rw [logisticMap_apply]
    have h1 : 0 ≤ μ * (1 - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [glmDenom_apply]
  linarith

private lemma glmMap_neg_of_neg {μ : ℝ} (hμ₁ : 1 < μ) {x : ℝ} (hx : x < 0) :
    glmMap μ (-97 / 100) x < 0 := by
  have hg : logisticMap μ x < 0 := by
    rw [logisticMap_apply]
    have h1 : 0 < μ * (1 - x) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hd : 0 < glmDenom μ (-97 / 100) x :=
    lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hx.le)
  rw [glmMap_apply]
  exact div_neg_of_neg_of_pos hg hd

private lemma glmMap_strictMonoOn_nonpos {μ : ℝ} (hμ₁ : 1 < μ) :
    StrictMonoOn (glmMap μ (-97 / 100)) (Set.Iic 0) := by
  intro x hx y hy hxy
  have hx0 : x ≤ 0 := hx
  have hy0 : y ≤ 0 := hy
  have hdx : 0 < glmDenom μ (-97 / 100) x :=
    lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hx0)
  have hdy : 0 < glmDenom μ (-97 / 100) y :=
    lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hy0)
  have hsub : glmMap μ (-97 / 100) y - glmMap μ (-97 / 100) x =
      (logisticMap μ y - logisticMap μ x) /
        (glmDenom μ (-97 / 100) y * glmDenom μ (-97 / 100) x) := by
    rw [glmMap_apply, glmMap_apply, div_sub_div _ _ hdy.ne' hdx.ne', glmDenom_apply, glmDenom_apply]
    congr 1; ring
  have hnum : 0 < logisticMap μ y - logisticMap μ x := by
    rw [logisticMap_apply, logisticMap_apply,
      show μ * y * (1 - y) - μ * x * (1 - x) = μ * (y - x) * (1 - x - y) by ring]
    exact mul_pos (mul_pos (by linarith) (sub_pos.mpr hxy)) (by linarith)
  exact sub_pos.mp (hsub ▸ div_pos hnum (mul_pos hdy hdx))

private lemma glmMap_sub_self_eq_basin {μ : ℝ} (hμ₁ : 1 < μ) {x : ℝ} (hx : x ≤ 0) :
    glmMap μ (-97 / 100) x - x =
      x * ((-97 / 100 : ℝ) * μ * (x - glmEq3 μ (-97 / 100)) *
        (x - glmEq2 μ (-97 / 100))) / glmDenom μ (-97 / 100) x := by
  have hd : glmDenom μ (-97 / 100) x ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hx)).ne'
  have hΔ := (glmDiscriminant_pos_of_basin hμ₁).le
  let a : ℝ := μ + (-97 / 100 : ℝ) * μ
  let s : ℝ := Real.sqrt (glmDiscriminant μ (-97 / 100))
  let d : ℝ := 2 * (-97 / 100 : ℝ) * μ
  have hd_ne : d ≠ 0 := by dsimp [d]; linarith
  have hquad_step :
      (-97 / 100 : ℝ) * μ * (x - (a + s) / d) * (x - (a - s) / d) =
        (-97 / 100 : ℝ) * μ * ((d * x - a) ^ 2 - s ^ 2) / d ^ 2 := by
    field_simp; ring
  have hquad : (-97 / 100 : ℝ) * μ * (x - glmEq3 μ (-97 / 100)) *
      (x - glmEq2 μ (-97 / 100)) =
      (-97 / 100 : ℝ) * μ * x ^ 2 - μ * (1 + (-97 / 100 : ℝ)) * x + (μ - 1) := by
    rw [glmEq2_apply, glmEq3_apply]
    change (-97 / 100 : ℝ) * μ * (x - (a + s) / d) * (x - (a - s) / d) = _
    rw [hquad_step]
    have hs2 : s ^ 2 = glmDiscriminant μ (-97 / 100) := Real.sq_sqrt hΔ
    rw [hs2, glmDiscriminant_apply]
    dsimp [a, d]
    field_simp; ring
  rw [glmMap_apply, hquad, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd,
    logisticMap_apply, glmDenom_eq_expanded]
  ring

private lemma le_glmMap_of_le_glmEq3 {μ : ℝ} (hμ₁ : 1 < μ) {x : ℝ}
    (hx : x ≤ glmEq3 μ (-97 / 100)) : x ≤ glmMap μ (-97 / 100) x := by
  have hx3 := glmEq3_neg_of_basin hμ₁
  have hx2 := glmEq2_pos_of_basin hμ₁
  have hx0 : x < 0 := lt_of_le_of_lt hx hx3
  have hd : 0 < glmDenom μ (-97 / 100) x :=
    lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hx0.le)
  rw [← sub_nonneg, glmMap_sub_self_eq_basin hμ₁ hx0.le]
  refine div_nonneg ?_ hd.le
  have h1 : 0 ≤ (-97 / 100 : ℝ) * μ * (x - glmEq2 μ (-97 / 100)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h2 : 0 ≤ x * (x - glmEq3 μ (-97 / 100)) :=
    mul_nonneg_of_nonpos_of_nonpos hx0.le (by linarith)
  nlinarith

private lemma glmMap_le_of_glmEq3_le {μ : ℝ} (hμ₁ : 1 < μ) {x : ℝ}
    (hlo : glmEq3 μ (-97 / 100) ≤ x) (hx0 : x ≤ 0) : glmMap μ (-97 / 100) x ≤ x := by
  have hx2 := glmEq2_pos_of_basin hμ₁
  have hd : 0 < glmDenom μ (-97 / 100) x :=
    lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hx0)
  rw [← sub_nonpos, glmMap_sub_self_eq_basin hμ₁ hx0]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hd.le
  have h1 : 0 ≤ (-97 / 100 : ℝ) * μ * (x - glmEq2 μ (-97 / 100)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h2 : x * (x - glmEq3 μ (-97 / 100)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hx0 (by linarith)
  nlinarith

private lemma tendsto_glmMap_eleven_tenths_eq3 {μ : ℝ} (hμ₁ : 1 < μ) :
    Tendsto (fun t : ℕ ↦ (glmMap μ (-97 / 100))^[t] (11 / 10))
      atTop (𝓝 (glmEq3 μ (-97 / 100))) := by
  let f : ℝ → ℝ := glmMap μ (-97 / 100)
  let x₃ : ℝ := glmEq3 μ (-97 / 100)
  have hx₃_neg : x₃ < 0 := glmEq3_neg_of_basin hμ₁
  have heq₃ : f x₃ = x₃ := by
    rw [← isEquilibrium_iff]
    exact isEquilibrium_glmEq3 (by norm_num) (by linarith) (glmDiscriminant_pos_of_basin hμ₁).le
  have hmono_f : MonotoneOn f (Set.Iic 0) := (glmMap_strictMonoOn_nonpos hμ₁).monotoneOn
  have hx₁_neg : f (11 / 10) < 0 := by
    have hg : logisticMap μ (11 / 10) < 0 := by
      rw [logisticMap_apply]; linarith
    have hd : 0 < glmDenom μ (-97 / 100) (11 / 10) := by
      rw [glmDenom_apply]; linarith
    exact div_neg_of_neg_of_pos hg hd
  let y : ℕ → ℝ := fun t ↦ f^[t] (f (11 / 10))
  have hy_succ : ∀ t : ℕ, y (t + 1) = f (y t) := fun t ↦ Function.iterate_succ_apply' f t _
  have hy_nonpos : ∀ t : ℕ, y t < 0 := by
    intro t
    induction t with
    | zero => exact hx₁_neg
    | succ t ih => rw [hy_succ]; exact glmMap_neg_of_neg hμ₁ ih
  have hcont_f : ∀ z : ℝ, z ≤ 0 → ContinuousAt f z := by
    intro z hz
    have hd : glmDenom μ (-97 / 100) z ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (glmDenom_ge_one_of_nonpos hμ₁ hz)).ne'
    exact (hasDerivAt_glmMap hd).continuousAt
  have hlim_unique : ∀ L : ℝ, L < 0 → Tendsto y atTop (𝓝 L) → L = x₃ := by
    intro L hL_neg hL
    have hfL : Tendsto (fun t ↦ f (y t)) atTop (𝓝 (f L)) :=
      (hcont_f L hL_neg.le).tendsto.comp hL
    have hy_shift : Tendsto (fun t ↦ y (t + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    have heqL : f L = L := tendsto_nhds_unique (by simpa [hy_succ] using hfL) hy_shift
    have heq_iff := isEquilibrium_glmMap_iff (μ := μ) (r := -97 / 100) (x := L)
      (by norm_num) (by linarith) (glmDiscriminant_pos_of_basin hμ₁).le
    rcases heq_iff.mp ((isEquilibrium_iff.mpr heqL)) with rfl | rfl | rfl
    · exact absurd hL_neg (by simp)
    · exact absurd hL_neg (not_lt.mpr (glmEq2_pos_of_basin hμ₁).le)
    · rfl
  have hy_tendsto : Tendsto y atTop (𝓝 x₃) := by
    rcases le_or_gt (f (11 / 10)) x₃ with hx₁_le | hx₃_lt
    · have hy_le : ∀ t : ℕ, y t ≤ x₃ := by
        intro t
        induction t with
        | zero => exact hx₁_le
        | succ t ih =>
          rw [hy_succ, ← heq₃]
          exact hmono_f (hy_nonpos t).le hx₃_neg.le ih
      have hy_mono : Monotone y := by
        refine monotone_nat_of_le_succ fun t ↦ ?_
        rw [hy_succ]
        exact le_glmMap_of_le_glmEq3 hμ₁ (hy_le t)
      have hbdd : BddAbove (Set.range y) := ⟨x₃, Set.forall_mem_range.mpr hy_le⟩
      have hsup := tendsto_atTop_ciSup hy_mono hbdd
      have hL_lt : ⨆ t, y t < 0 := lt_of_le_of_lt (ciSup_le hy_le) hx₃_neg
      rwa [hlim_unique (⨆ t, y t) hL_lt hsup] at hsup
    · have hy_bounds : ∀ t : ℕ, x₃ ≤ y t ∧ y t ≤ f (11 / 10) := by
        intro t
        induction t with
        | zero => exact ⟨hx₃_lt.le, le_rfl⟩
        | succ t ih =>
          rw [hy_succ]
          refine ⟨?_, ?_⟩
          · rw [← heq₃]
            exact hmono_f hx₃_neg.le (hy_nonpos t).le ih.1
          · exact le_trans (glmMap_le_of_glmEq3_le hμ₁ ih.1 (hy_nonpos t).le) ih.2
      have hy_anti : Antitone y := by
        refine antitone_nat_of_succ_le fun t ↦ ?_
        rw [hy_succ]
        exact glmMap_le_of_glmEq3_le hμ₁ (hy_bounds t).1 (hy_nonpos t).le
      have hbdd : BddBelow (Set.range y) := ⟨x₃, Set.forall_mem_range.mpr fun t ↦ (hy_bounds t).1⟩
      have hinf := tendsto_atTop_ciInf hy_anti hbdd
      have hL_lt : ⨅ t, y t < 0 :=
        lt_of_le_of_lt (ciInf_le hbdd 0) hx₁_neg
      rwa [hlim_unique (⨅ t, y t) hL_lt hinf] at hinf
  have hy_eq : (fun t ↦ (glmMap μ (-97 / 100))^[t + 1] (11 / 10)) = y := by
    ext t; exact Function.iterate_succ_apply f t (11 / 10)
  exact (tendsto_add_atTop_iff_nat 1).mp (hy_eq ▸ hy_tendsto)

/-- Exact basin separation at `r = -97 / 100` for every `μ ∈ Set.Ioc 1 2`:
1) `glmEq3 μ (-97 / 100) < 0`;
2) starting at `x₀ = 9 / 10`, all iterates remain in `[0, 1]` and hence cannot converge to
   `glmEq3 μ (-97 / 100)`;
3) starting at `x₀ = 11 / 10`, the iterates converge to `glmEq3 μ (-97 / 100)`. -/
theorem glm_multistability_basin_separation {μ : ℝ} (hμ : μ ∈ Set.Ioc (1 : ℝ) 2) :
    glmEq3 μ (-97 / 100) < 0 ∧
      ((∀ t : ℕ, (glmMap μ (-97 / 100))^[t] (9 / 10) ∈ Set.Icc 0 1) ∧
        ¬ Tendsto (fun t ↦ (glmMap μ (-97 / 100))^[t] (9 / 10))
          atTop (𝓝 (glmEq3 μ (-97 / 100)))) ∧
      Tendsto (fun t ↦ (glmMap μ (-97 / 100))^[t] (11 / 10))
        atTop (𝓝 (glmEq3 μ (-97 / 100))) := by
  have hμ₁ : 1 < μ := hμ.1
  have hμ₂ : μ ≤ 2 := hμ.2
  have hx₃_neg : glmEq3 μ (-97 / 100) < 0 := glmEq3_neg_of_basin hμ₁
  have hmaps := glmMap_mapsTo_unitInterval_basin hμ₁ hμ₂
  have htrap : ∀ t : ℕ, (glmMap μ (-97 / 100))^[t] (9 / 10) ∈ Set.Icc 0 1 := by
    intro t
    induction t with
    | zero => exact ⟨by norm_num, by norm_num⟩
    | succ t ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  refine ⟨hx₃_neg, ⟨htrap, fun htend ↦ ?_⟩, tendsto_glmMap_eleven_tenths_eq3 hμ₁⟩
  have hmem : glmEq3 μ (-97 / 100) ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto htend (Eventually.of_forall htrap)
  linarith [hmem.1]

end Multistability

end Papers.arxiv_2409_07174
