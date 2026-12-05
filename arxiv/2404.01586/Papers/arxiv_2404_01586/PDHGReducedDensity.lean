module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.PDHGPrimalProx

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Reduced Onsager-Boltzmann Density Minimization and Brent Coordinate Subproblems

Formalizes the nonnegative-quadrant extension of the logarithmic-mean reaction mobility, convexity,
strict convexity, and box continuity of the reduced Onsager-Boltzmann density objective `(3.18)`,
and existence and uniqueness of the global minimizer on `[ε_min, M_max]^N` as well as each
1D sequential Brent coordinate minimizer (`arXiv:2404.01586v1`, Section 3.2.3, eq. `(3.18)`, and
Section 4). All declarations depend only on standard Lean axioms.

## Main declarations

* `nonnegOnsagerReactionMobility`, `nonnegOnsagerReactionMobility_nonneg`: nonnegative-quadrant
  extension of `onsagerReactionMobility` vanishing when either density is nonpositive.
* `convexOn_pdhgReducedDensityObj_onsagerBoltzmann`, `continuousOn_pdhgReducedDensityObj_box`,
  `strictConvexOn_pdhgReducedDensityObj_onsagerBoltzmann`,
  `existsUnique_min_pdhgReducedDensityObj_onsagerBoltzmann`: convexity, strict convexity, compact
  box continuity, and existence and uniqueness of the reduced Onsager-Boltzmann density minimizer.
* `pdhgBrentCoordObj`, `strictConvexOn_pdhgBrentCoordObj_onsagerBoltzmann`,
  `existsUnique_min_pdhgBrentCoordObj_onsagerBoltzmann`: 1D Brent coordinate objective, strict
  convexity on `(0, ∞)`, and unique minimizer on `[ε_min, M_max]`.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.2.3, eq. `(3.18)` and Section 4 (Brent search interval
  `[10^{-6}, 40]`): `nonnegOnsagerReactionMobility`,
  `convexOn_pdhgReducedDensityObj_onsagerBoltzmann`, `continuousOn_pdhgReducedDensityObj_box`,
  `strictConvexOn_pdhgReducedDensityObj_onsagerBoltzmann`,
  `existsUnique_min_pdhgReducedDensityObj_onsagerBoltzmann`, `pdhgBrentCoordObj`,
  `strictConvexOn_pdhgBrentCoordObj_onsagerBoltzmann`,
  `existsUnique_min_pdhgBrentCoordObj_onsagerBoltzmann`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-! ### 1. Reduced Onsager-Boltzmann Density Objective and 1D Brent Subproblems -/

section ReducedDensity

variable {d N : ℕ}

/-- Nonnegative-quadrant extension of `onsagerReactionMobility α` vanishing when either density
argument is nonpositive. -/
def nonnegOnsagerReactionMobility (α r₁ r₂ : ℝ) : ℝ :=
  if r₁ ≤ 0 ∨ r₂ ≤ 0 then 0 else onsagerReactionMobility α r₁ r₂

theorem nonnegOnsagerReactionMobility_def (α r₁ r₂ : ℝ) :
    nonnegOnsagerReactionMobility α r₁ r₂ =
      if r₁ ≤ 0 ∨ r₂ ≤ 0 then 0 else onsagerReactionMobility α r₁ r₂ := by rfl

@[simp, grind =] theorem nonnegOnsagerReactionMobility_of_pos (α : ℝ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) : nonnegOnsagerReactionMobility α r₁ r₂ = onsagerReactionMobility α r₁ r₂ := by
  simp [nonnegOnsagerReactionMobility_def, not_le.mpr h₁, not_le.mpr h₂]

/-- Nonnegativity of `nonnegOnsagerReactionMobility` for `0 ≤ α`. -/
theorem nonnegOnsagerReactionMobility_nonneg {α : ℝ} (hα : 0 ≤ α) (r₁ r₂ : ℝ) :
    0 ≤ nonnegOnsagerReactionMobility α r₁ r₂ := by
  rw [nonnegOnsagerReactionMobility_def]; split_ifs with h
  · exact le_rfl
  · push Not at h; exact onsagerReactionMobility_nonneg hα h.1 h.2

/-- Convexity of the reduced Onsager-Boltzmann density objective `(3.18)` on the positive orthant
`{ρ | ∀ i, 0 < ρ i}` for all `0 < σ_u`, `0 ≤ α`, and `∀ i, 0 ≤ β i`. -/
theorem convexOn_pdhgReducedDensityObj_onsagerBoltzmann {σ_u α : ℝ} (hσ_u : 0 < σ_u)
    (hα : 0 ≤ α) {β : Fin N → ℝ} (hβ : ∀ i, 0 ≤ β i) (ρBar : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ) :
    ConvexOn ℝ {ρ : Fin N → ℝ | ∀ i, 0 < ρ i}
      (pdhgReducedDensityObj (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
        (fun i ↦ boltzmannPotentialDensity (β i)) σ_u ρBar mBar sBar) := by
  have hC : Convex ℝ {ρ : Fin N → ℝ | ∀ i, 0 < ρ i} := fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab i ↦ by
    rcases ha.eq_or_lt with rfl | hap
    · rw [zero_add] at hab; simpa [hab] using h₂ i
    · exact add_pos_of_pos_of_nonneg (mul_pos hap (h₁ i)) (mul_nonneg hb (h₂ i).le)
  refine ⟨hC, fun ρ₁ h₁ ρ₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [pdhgReducedDensityObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd_term : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
      ‖mBar i‖ ^ 2 / (2 * (σ_u + onsagerDriftMobility (ρ i))) :=
    convexOn_const_div_two_mul_add_of_concaveOn
      (V := fun ρ : Fin N → ℝ ↦ onsagerDriftMobility (ρ i))
      ⟨hC, fun r₁ _ r₂ _ x y _ _ _ ↦ by
        simp only [onsagerDriftMobility_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_refl]⟩
      (fun ρ hρ ↦ by rw [onsagerDriftMobility_apply]; exact (hρ i).le) hσ_u (sq_nonneg _)
  have hs_term : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
      (sBar i) ^ 2 / (2 * (σ_u + onsagerReactionMobility α (ρ i) (ρ (cycNext i)))) := by
    refine convexOn_const_div_two_mul_add_of_concaveOn ⟨hC, fun r₁ hr₁ r₂ hr₂ x y hx hy hxy ↦ ?_⟩
      (fun r hr ↦ onsagerReactionMobility_nonneg hα (hr i) (hr (cycNext i))) hσ_u (sq_nonneg _)
    have hp₁ : (r₁ i, r₁ (cycNext i)) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := ⟨hr₁ i, hr₁ _⟩
    have hp₂ : (r₂ i, r₂ (cycNext i)) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := ⟨hr₂ i, hr₂ _⟩
    simpa [smul_eq_mul] using (concaveOn_onsagerReactionMobility hα).2 hp₁ hp₂ hx hy hxy
  have hq_term : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
      (1 / (2 * σ_u)) * (ρ i - ρBar i) ^ 2 := by
    refine ⟨hC, fun r₁ _ r₂ _ x y hx hy hxy ↦ ?_⟩
    have hsq := (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).2
      (Set.mem_univ (r₁ i - ρBar i)) (Set.mem_univ (r₂ i - ρBar i)) hx hy hxy
    have hlin : x * (r₁ i - ρBar i) + y * (r₂ i - ρBar i) =
        (x • r₁ + y • r₂) i - ρBar i := by
      simp [smul_eq_mul]
      linarith [show x * ρBar i + y * ρBar i = ρBar i by rw [← add_mul, hxy, one_mul]]
    simp only [smul_eq_mul] at hsq ⊢; rw [hlin] at hsq
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * σ_u))
    linarith
  have hp_term : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
      -boltzmannPotentialDensity (β i) (ρ i) :=
    ⟨hC, fun r₁ hr₁ r₂ hr₂ x y hx hy hxy ↦
      (convexOn_neg_boltzmannPotentialDensity (hβ i)).2 (hr₁ i).le (hr₂ i).le hx hy hxy⟩
  have c1 := hd_term.2 h₁ h₂ ha hb hab
  have c2 := hs_term.2 h₁ h₂ ha hb hab
  have c3 := hq_term.2 h₁ h₂ ha hb hab
  have c4 := hp_term.2 h₁ h₂ ha hb hab
  simp only [smul_eq_mul] at c1 c2 c3 c4 ⊢; linarith

/-- **Strict convexity of the reduced Onsager-Boltzmann density objective `(3.18)`** on the
positive orthant `{ρ | ∀ i, 0 < ρ i}` for ALL `0 < σ_u`, `0 ≤ α`, and `∀ i, 0 ≤ β i`. -/
theorem strictConvexOn_pdhgReducedDensityObj_onsagerBoltzmann {σ_u α : ℝ} (hσ_u : 0 < σ_u)
    (hα : 0 ≤ α) {β : Fin N → ℝ} (hβ : ∀ i, 0 ≤ β i) (ρBar : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ) :
    StrictConvexOn ℝ {ρ : Fin N → ℝ | ∀ i, 0 < ρ i}
      (pdhgReducedDensityObj (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
        (fun i ↦ boltzmannPotentialDensity (β i)) σ_u ρBar mBar sBar) := by
  have hconv := convexOn_pdhgReducedDensityObj_onsagerBoltzmann hσ_u hα hβ ρBar mBar sBar
  refine ⟨hconv.1, fun ρ₁ h₁ ρ₂ h₂ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hrest : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ i, 0 < ρ i} fun ρ ↦ ∑ i : Fin N,
      (‖mBar i‖ ^ 2 / (2 * (σ_u + onsagerDriftMobility (ρ i))) +
        (sBar i) ^ 2 / (2 * (σ_u + onsagerReactionMobility α (ρ i) (ρ (cycNext i)))) -
        boltzmannPotentialDensity (β i) (ρ i)) := by
    refine ⟨hconv.1, fun r₁ hr₁ r₂ hr₂ x y hx hy hxy ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
        ‖mBar i‖ ^ 2 / (2 * (σ_u + onsagerDriftMobility (ρ i))) :=
      convexOn_const_div_two_mul_add_of_concaveOn
        (V := fun ρ : Fin N → ℝ ↦ onsagerDriftMobility (ρ i))
        ⟨hconv.1, fun q₁ _ q₂ _ u v _ _ _ ↦ by
          simp only [onsagerDriftMobility_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_refl]⟩
        (fun ρ hρ ↦ by rw [onsagerDriftMobility_apply]; exact (hρ i).le) hσ_u (sq_nonneg _)
    have hs : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
        (sBar i) ^ 2 / (2 * (σ_u + onsagerReactionMobility α (ρ i) (ρ (cycNext i)))) := by
      refine convexOn_const_div_two_mul_add_of_concaveOn
        ⟨hconv.1, fun q₁ hq₁ q₂ hq₂ u v hu hv huv ↦ ?_⟩
        (fun r hr ↦ onsagerReactionMobility_nonneg hα (hr i) (hr (cycNext i))) hσ_u (sq_nonneg _)
      have hp₁ : (q₁ i, q₁ (cycNext i)) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := ⟨hq₁ i, hq₁ _⟩
      have hp₂ : (q₂ i, q₂ (cycNext i)) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := ⟨hq₂ i, hq₂ _⟩
      simpa [smul_eq_mul] using (concaveOn_onsagerReactionMobility hα).2 hp₁ hp₂ hu hv huv
    have hp : ConvexOn ℝ {ρ : Fin N → ℝ | ∀ j, 0 < ρ j} fun ρ ↦
        -boltzmannPotentialDensity (β i) (ρ i) :=
      ⟨hconv.1, fun q₁ hq₁ q₂ hq₂ u v hu hv huv ↦
        (convexOn_neg_boltzmannPotentialDensity (hβ i)).2 (hq₁ i).le (hq₂ i).le hu hv huv⟩
    have c1 := hd.2 hr₁ hr₂ hx hy hxy
    have c2 := hs.2 hr₁ hr₂ hx hy hxy
    have c3 := hp.2 hr₁ hr₂ hx hy hxy
    simp only [smul_eq_mul] at c1 c2 c3 ⊢; linarith
  have hq_strict : (∑ i : Fin N, (1 / (2 * σ_u)) * ((a • ρ₁ + b • ρ₂) i - ρBar i) ^ 2) <
      a * (∑ i : Fin N, (1 / (2 * σ_u)) * (ρ₁ i - ρBar i) ^ 2) +
        b * (∑ i : Fin N, (1 / (2 * σ_u)) * (ρ₂ i - ρBar i) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hsq := (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).2
        (Set.mem_univ (ρ₁ i - ρBar i)) (Set.mem_univ (ρ₂ i - ρBar i)) ha.le hb.le hab
      have hlin : a * (ρ₁ i - ρBar i) + b * (ρ₂ i - ρBar i) =
          (a • ρ₁ + b • ρ₂) i - ρBar i := by
        simp [smul_eq_mul]
        linarith [show a * ρBar i + b * ρBar i = ρBar i by rw [← add_mul, hab, one_mul]]
      simp only [smul_eq_mul] at hsq ⊢; rw [hlin] at hsq
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * σ_u)); linarith
    · have hne' : ρ₁ i₀ - ρBar i₀ ≠ ρ₂ i₀ - ρBar i₀ := fun h ↦ hi₀ (by linarith)
      have hsq := (Even.strictConvexOn_pow (by decide : Even 2) (by omega)).2
        (Set.mem_univ (ρ₁ i₀ - ρBar i₀)) (Set.mem_univ (ρ₂ i₀ - ρBar i₀)) hne' ha hb hab
      have hlin : a * (ρ₁ i₀ - ρBar i₀) + b * (ρ₂ i₀ - ρBar i₀) =
          (a • ρ₁ + b • ρ₂) i₀ - ρBar i₀ := by
        simp [smul_eq_mul]
        linarith [show a * ρBar i₀ + b * ρBar i₀ = ρBar i₀ by rw [← add_mul, hab, one_mul]]
      simp only [smul_eq_mul] at hsq ⊢; rw [hlin] at hsq
      have := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 1 / (2 * σ_u)); linarith
  have h1 := hrest.2 h₁ h₂ ha.le hb.le hab
  have hid (r : Fin N → ℝ) :
      pdhgReducedDensityObj (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
          (fun i ↦ boltzmannPotentialDensity (β i)) σ_u ρBar mBar sBar r =
        (∑ i : Fin N, (‖mBar i‖ ^ 2 / (2 * (σ_u + onsagerDriftMobility (r i))) +
          (sBar i) ^ 2 / (2 * (σ_u + onsagerReactionMobility α (r i) (r (cycNext i)))) -
          boltzmannPotentialDensity (β i) (r i))) +
        ∑ i : Fin N, (1 / (2 * σ_u)) * (r i - ρBar i) ^ 2 := by
    simp only [pdhgReducedDensityObj_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hid, hid ρ₁, hid ρ₂]; simp only [smul_eq_mul] at h1 ⊢; linarith

/-- Continuity of the reduced Onsager-Boltzmann density objective `(3.18)` on any positive
coordinate box `[ε_min, M_max]^N` (`0 < ε_min`, `0 < σ_u`, `0 ≤ α`). -/
theorem continuousOn_pdhgReducedDensityObj_box {ε_min M_max σ_u α : ℝ} (hε : 0 < ε_min)
    (hσ_u : 0 < σ_u) (hα : 0 ≤ α) (β : Fin N → ℝ) (ρBar : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ) :
    ContinuousOn (pdhgReducedDensityObj (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i)) σ_u ρBar
        mBar sBar) {ρ : Fin N → ℝ | ∀ i, ρ i ∈ Set.Icc ε_min M_max} := by
  have hpos (ρ : Fin N → ℝ) (hρ : ρ ∈ {ρ : Fin N → ℝ | ∀ i, ρ i ∈ Set.Icc ε_min M_max})
      (i : Fin N) : 0 < ρ i := lt_of_lt_of_le hε (hρ i).1
  have hfun : pdhgReducedDensityObj (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i)) σ_u ρBar
      mBar sBar = fun ρ ↦ ∑ i : Fin N, (‖mBar i‖ ^ 2 / (2 * (σ_u + onsagerDriftMobility (ρ i))) +
        (sBar i) ^ 2 / (2 * (σ_u + onsagerReactionMobility α (ρ i) (ρ (cycNext i)))) +
        (1 / (2 * σ_u)) * (ρ i - ρBar i) ^ 2 - boltzmannPotentialDensity (β i) (ρ i)) :=
    funext (pdhgReducedDensityObj_def _ _ _ _ _ _ _)
  rw [hfun]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  have hc_eval : ContinuousOn (fun ρ : Fin N → ℝ ↦ ρ i)
      {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} := (continuous_apply i).continuousOn
  have hc_next : ContinuousOn (fun ρ : Fin N → ℝ ↦ ρ (cycNext i))
      {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} :=
    (continuous_apply (cycNext i)).continuousOn
  have hd : ContinuousOn (fun ρ : Fin N → ℝ ↦
      ‖mBar i‖ ^ 2 / (2 * (σ_u + onsagerDriftMobility (ρ i))))
      {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} := by
    simp_rw [onsagerDriftMobility_apply]
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add hc_eval))
      fun ρ hρ ↦ (mul_pos zero_lt_two (add_pos hσ_u (hpos ρ hρ i))).ne'
  have hs : ContinuousOn (fun ρ : Fin N → ℝ ↦
      (sBar i) ^ 2 / (2 * (σ_u + onsagerReactionMobility α (ρ i) (ρ (cycNext i)))))
      {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add ?_))
      fun ρ hρ ↦ (mul_pos zero_lt_two (add_pos_of_pos_of_nonneg hσ_u
        (onsagerReactionMobility_nonneg hα (hpos ρ hρ i) (hpos ρ hρ _)))).ne'
    have hl : ContinuousOn (fun ρ : Fin N → ℝ ↦
        α * Real.logMean (ρ i) (ρ (cycNext i)))
        {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} :=
      continuousOn_const.mul (Real.continuousOn_logMean.comp (hc_eval.prodMk hc_next)
        fun ρ hρ ↦ ⟨hpos ρ hρ i, hpos ρ hρ (cycNext i)⟩)
    simpa [onsagerReactionMobility_apply] using hl
  have hq : ContinuousOn (fun ρ : Fin N → ℝ ↦ (1 / (2 * σ_u)) * (ρ i - ρBar i) ^ 2)
      {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} :=
    continuousOn_const.mul ((hc_eval.sub continuousOn_const).pow 2)
  have hp : ContinuousOn (fun ρ : Fin N → ℝ ↦ boltzmannPotentialDensity (β i) (ρ i))
      {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} := by
    have hlog : ContinuousOn (fun ρ : Fin N → ℝ ↦ -β i * (ρ i * Real.log (ρ i)))
        {ρ : Fin N → ℝ | ∀ j, ρ j ∈ Set.Icc ε_min M_max} :=
      continuousOn_const.mul (hc_eval.mul (Real.continuousOn_log.comp hc_eval
        fun ρ hρ ↦ (hpos ρ hρ i).ne'))
    simpa [boltzmannPotentialDensity_apply] using hlog
  exact ((hd.add hs).add hq).sub hp

/-- **Existence and uniqueness of the reduced Onsager-Boltzmann density minimizer** on any
nonempty compact box `[ε_min, M_max]^N` (`0 < ε_min ≤ M_max`, covering `[10^{-6}, 40]^N` in
Section 4) for all `0 < σ_u`, `0 ≤ α`, and `∀ i, 0 ≤ β i`. -/
theorem existsUnique_min_pdhgReducedDensityObj_onsagerBoltzmann {ε_min M_max σ_u α : ℝ}
    (hε : 0 < ε_min) (hεM : ε_min ≤ M_max) (hσ_u : 0 < σ_u) (hα : 0 ≤ α) {β : Fin N → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d))
    (sBar : Fin N → ℝ) :
    ∃! ρ_star : Fin N → ℝ, (∀ i, ρ_star i ∈ Set.Icc ε_min M_max) ∧
      IsMinOn (pdhgReducedDensityObj (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i)) σ_u ρBar
          mBar sBar)
        {ρ : Fin N → ℝ | ∀ i, ρ i ∈ Set.Icc ε_min M_max} ρ_star := by
  let B : Set (Fin N → ℝ) := {ρ : Fin N → ℝ | ∀ i, ρ i ∈ Set.Icc ε_min M_max}
  have hB_eq : B = Set.univ.pi (fun _ : Fin N ↦ Set.Icc ε_min M_max) := by
    ext ρ; simp [B, Pi.le_def, forall_and]
  have hB_cpt : IsCompact B := hB_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_ne : B.Nonempty := ⟨fun _ ↦ ε_min, fun _ ↦ ⟨le_rfl, hεM⟩⟩
  obtain ⟨ρ_star, hρ_star, hmin⟩ := hB_cpt.exists_isMinOn hB_ne
    (continuousOn_pdhgReducedDensityObj_box hε hσ_u hα β ρBar mBar sBar)
  have hsc :=
    (strictConvexOn_pdhgReducedDensityObj_onsagerBoltzmann hσ_u hα hβ ρBar mBar sBar).subset
      (fun (ρ : Fin N → ℝ) (hρ : ρ ∈ B) i ↦ lt_of_lt_of_le hε (hρ i).1)
      (hB_eq ▸ convex_pi fun _ _ ↦ convex_Icc ε_min M_max)
  refine ⟨ρ_star, ⟨hρ_star, hmin⟩, fun ρ' ⟨hρ', hmin'⟩ ↦ ?_⟩
  by_contra hne
  have h1 := hsc.2 hρ' hρ_star hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : ((1 / 2 : ℝ) • ρ' + (1 / 2 : ℝ) • ρ_star) ∈ B :=
    (hB_eq ▸ convex_pi fun _ _ ↦ convex_Icc ε_min M_max) hρ' hρ_star
      (by norm_num) (by norm_num) (by norm_num)
  have h2 := isMinOn_iff.mp hmin _ hmid
  have h3 := isMinOn_iff.mp hmin' _ hρ_star
  have h4 := isMinOn_iff.mp hmin _ hρ'
  simp only [smul_eq_mul] at h1
  linarith

/-- 1D coordinate subproblem objective solved by Brent's method for species `i` in `(3.18)`. -/
def pdhgBrentCoordObj (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ)
    (ρ_curr : Fin N → ℝ) (i : Fin N) (r : ℝ) : ℝ :=
  pdhgReducedDensityObj V₁ V₂ F σ_u ρBar mBar sBar (Function.update ρ_curr i r)

theorem pdhgBrentCoordObj_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ)
    (ρ_curr : Fin N → ℝ) (i : Fin N) (r : ℝ) :
    pdhgBrentCoordObj V₁ V₂ F σ_u ρBar mBar sBar ρ_curr i r =
      pdhgReducedDensityObj V₁ V₂ F σ_u ρBar mBar sBar (Function.update ρ_curr i r) := by rfl

@[simp, grind =] theorem pdhgBrentCoordObj_apply (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d))
    (sBar ρ_curr : Fin N → ℝ) (i : Fin N) (r : ℝ) :
    pdhgBrentCoordObj V₁ V₂ F σ_u ρBar mBar sBar ρ_curr i r =
      pdhgReducedDensityObj V₁ V₂ F σ_u ρBar mBar sBar (Function.update ρ_curr i r) := by rfl

/-- Strict convexity of each 1D sequential Brent coordinate objective on `(0, ∞)`. -/
theorem strictConvexOn_pdhgBrentCoordObj_onsagerBoltzmann {σ_u α : ℝ} (hσ_u : 0 < σ_u)
    (hα : 0 ≤ α) {β : Fin N → ℝ} (hβ : ∀ j, 0 ≤ β j) (ρBar : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ) {ρ_curr : Fin N → ℝ}
    (hρ : ∀ j, 0 < ρ_curr j) (i : Fin N) :
    StrictConvexOn ℝ (Set.Ioi 0) (pdhgBrentCoordObj (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun j ↦ boltzmannPotentialDensity (β j)) σ_u ρBar
      mBar sBar ρ_curr i) := by
  have hsc := strictConvexOn_pdhgReducedDensityObj_onsagerBoltzmann hσ_u hα hβ ρBar mBar sBar
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb : Function.update ρ_curr i (a * x + b * y) =
      a • Function.update ρ_curr i x + b • Function.update ρ_curr i y := by
    ext j; by_cases hj : j = i
    · subst hj; simp [smul_eq_mul]
    · simp [hj, smul_eq_mul, ← add_mul, hab]
  have hupd_pos (z : ℝ) (hz : 0 < z) : ∀ j, 0 < Function.update ρ_curr i z j := fun j ↦ by
    by_cases hj : j = i <;> simp [hj, hz, hρ j]
  have hne : Function.update ρ_curr i x ≠ Function.update ρ_curr i y := fun h ↦
    hxy (by have := congrFun h i; simpa using this)
  have hlt := hsc.2 (hupd_pos x hx) (hupd_pos y hy) hne ha hb hab
  simpa only [pdhgBrentCoordObj_apply, smul_eq_mul, hcomb] using hlt

/-- Existence and uniqueness of the 1D Brent coordinate minimizer on `[ε_min, M_max]` (covering
`[10^{-6}, 40]` in Section 4) for all `0 < σ_u`, `0 ≤ α`, and `∀ j, 0 ≤ β j`. -/
theorem existsUnique_min_pdhgBrentCoordObj_onsagerBoltzmann {ε_min M_max σ_u α : ℝ}
    (hε : 0 < ε_min) (hεM : ε_min ≤ M_max) (hσ_u : 0 < σ_u) (hα : 0 ≤ α) {β : Fin N → ℝ}
    (hβ : ∀ j, 0 ≤ β j) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d))
    (sBar : Fin N → ℝ) {ρ_curr : Fin N → ℝ} (hρ : ∀ j, ρ_curr j ∈ Set.Icc ε_min M_max)
    (i : Fin N) :
    ∃! r_star : ℝ, r_star ∈ Set.Icc ε_min M_max ∧
      IsMinOn (pdhgBrentCoordObj (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
          (fun j ↦ boltzmannPotentialDensity (β j)) σ_u ρBar mBar sBar ρ_curr i)
        (Set.Icc ε_min M_max) r_star := by
  let f := pdhgBrentCoordObj (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility α)
    (fun j ↦ boltzmannPotentialDensity (β j)) σ_u ρBar mBar sBar ρ_curr i
  have hcont : ContinuousOn f (Set.Icc ε_min M_max) := by
    have hu : ContinuousOn (fun r : ℝ ↦ Function.update ρ_curr i r) (Set.Icc ε_min M_max) :=
      (continuous_pi fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using continuous_id'
        · simpa only [Function.update_of_ne hj] using continuous_const).continuousOn
    exact (continuousOn_pdhgReducedDensityObj_box hε hσ_u hα β ρBar mBar sBar).comp hu
      fun r hr j ↦ by
        by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using hr
        · simpa only [Function.update_of_ne hj] using hρ j
  obtain ⟨r_star, hr_star, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨ε_min, ⟨le_rfl, hεM⟩⟩ hcont
  have hsc := (strictConvexOn_pdhgBrentCoordObj_onsagerBoltzmann hσ_u hα hβ ρBar mBar sBar
    (fun j ↦ lt_of_lt_of_le hε (hρ j).1) i).subset
    (fun (_ : ℝ) (hr : _ ∈ Set.Icc ε_min M_max) ↦ lt_of_lt_of_le hε hr.1)
    (convex_Icc ε_min M_max)
  refine ⟨r_star, ⟨hr_star, hmin⟩, fun r' ⟨hr', hmin'⟩ ↦ ?_⟩
  by_contra hne
  have h1 := hsc.2 hr' hr_star hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * r' + (1 / 2 : ℝ) * r_star ∈ Set.Icc ε_min M_max :=
    (convex_Icc ε_min M_max) hr' hr_star
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := isMinOn_iff.mp hmin _ hmid
  have h3 := isMinOn_iff.mp hmin' _ hr_star
  have h4 := isMinOn_iff.mp hmin _ hr'
  dsimp only [f] at h2 h4
  simp only [smul_eq_mul] at h1
  linarith

end ReducedDensity

end Papers.arxiv_2404_01586
end
end
