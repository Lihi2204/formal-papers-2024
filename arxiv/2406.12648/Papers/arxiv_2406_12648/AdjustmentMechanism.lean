module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munther A. Dahleh, Thibaut Horel, M. Umar
   B. Niazi, "Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents",
   arXiv:2406.12648 (v1), https://arxiv.org/abs/2406.12648. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12648.SingleStage

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Topology.UniformSpace.Compact

/-!
# Two-Stage Contract with Adjustment Mechanism

Two-stage principal-agent contracts with second-stage action observation and an extended-real
adjustment mechanism, the consistency curve, truthful play under curve-supported adjustment
functions, inconsistency-penalizing mechanisms, and exact repairs and counterexamples for Section 4
of `arXiv:2406.12648v1`.

## Main declarations

- `Papers.arxiv_2406_12648.AdjustedContract`,
  `Papers.arxiv_2406_12648.adjustedCumulUtility`,
  `Papers.arxiv_2406_12648.consistencyCurve`,
  `Papers.arxiv_2406_12648.InducesTruthfulAdjustedPlay`: two-stage contract with adjustment,
  agent cumulative utility `V_a(a₁, a₂; θ)`, consistency curve `c(a₁)`, and truthful play.
- `Papers.arxiv_2406_12648.curvePenalty`,
  `Papers.arxiv_2406_12648.inducesTruthfulAdjustedPlay_curve_iff`,
  `Papers.arxiv_2406_12648.hasDerivAt_of_inducesTruthfulAdjustedPlay_curve`,
  `Papers.arxiv_2406_12648.inducesTruthfulAdjustedPlay_curve_iff_deriv`,
  `Papers.arxiv_2406_12648.inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn`,
  `Papers.arxiv_2406_12648.inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn_u₂`,
  `Papers.arxiv_2406_12648.counterexample_prop3_decreasing`: characterization of truthful play
  for curve-supported penalties, necessity of the ODE for `f`, sharp equivalence via
  `0 ≤ u₁ + u₂(a₁) c'(a₁)`, monotone corollaries, and counterexample when `c` decreases too fast.
- `Papers.arxiv_2406_12648.PenalizesInconsistency`,
  `Papers.arxiv_2406_12648.extremePenalty`,
  `Papers.arxiv_2406_12648.secondStageMax_iff_asymmetric_bound`,
  `Papers.arxiv_2406_12648.secondStageMax_bestResponse_iff_asymmetric_bound`,
  `Papers.arxiv_2406_12648.secondStageMax_iff_extreme_of_symmetric`,
  `Papers.arxiv_2406_12648.secondStageMax_bestResponse_iff_extreme_of_symmetric`,
  `Papers.arxiv_2406_12648.counterexample_prop4_asymmetric`: inconsistency-penalizing
  mechanisms, exact asymmetric second-stage optimality characterizations, repaired characterizations
  under symmetry around `c(a₁)`, and asymmetric counterexample with finite upward penalty.

## Source correspondence

- `main.tex` (`arXiv:2406.12648v1`, Section 4):
  Section 4, Proposition 3, eq. (16), Definition 2, Proposition 4, and eq. (18).

## Formalization Notes

- In Section 4.1 (Proposition 3 of `arXiv:2406.12648v1`), the sufficiency proof claims
  that convexity of `\phi` gives `\phi'(z) \ge \phi'(a_1)` for `z \ge a_1` (misprinted as
  `\phi(a_1)`) and concludes that the integrand ratio times `(\phi \circ c)'(z)` is at least
  `(\phi \circ c)'(z)`, which requires `(\phi \circ c)'(z) \ge 0` (i.e., `c` non-decreasing).
  The exact necessary and sufficient condition alongside eq. (16) is
  `0 \le u_1 + u_2(a_1) c'(a_1)` (`inducesTruthfulAdjustedPlay_curve_iff_deriv`); when `c`
  decreases rapidly enough to violate this bound, eq. (16) is necessary but not sufficient
  (`counterexample_prop3_decreasing`).
- In Section 4.2 (Proposition 4 of `arXiv:2406.12648v1`), the necessity proof claims that
  `\pi(a_1, \hat{a}_2) \ge \theta [\phi(a_2) - \phi(\hat{a}_2)] - u_2(a_1)(a_2 - \hat{a}_2)`
  forces `\pi(a_1, \hat{a}_2) = +\infty` as `\theta \to +\infty` for all `\hat{a}_2 \neq a_2`.
  This holds only when `\phi(\hat{a}_2) < \phi(a_2)`; when `\phi(a_2) \le \phi(\hat{a}_2)`, the
  first term is non-positive for all `\theta > 0`, and finite asymmetric penalties satisfying
  `\pi(a_1, \hat{a}_2) \ge u_2(a_1)(\hat{a}_2 - a_2)` suffice (`counterexample_prop4_asymmetric`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2406_12648

/-! ### Two-stage contract with adjustment and consistency curve -/

/-- A two-stage principal-agent contract with second-stage observation, consisting of a
first-stage marginal incentive `u₁ : ℝ`, a second-stage incentive schedule `u₂ : ℝ → ℝ`, and an
extended-real adjustment function `π : ℝ → ℝ → EReal`. -/
@[ext]
structure AdjustedContract where
  /-- First-stage marginal incentive `u₁`. -/
  u₁ : ℝ
  /-- Second-stage incentive schedule `u₂ : ℝ → ℝ`. -/
  u₂ : ℝ → ℝ
  /-- Extended-real adjustment penalty `π : ℝ → ℝ → EReal`. -/
  π : ℝ → ℝ → EReal

/-- Agent's cumulative utility
`V_a(a₁, a₂; θ) = u₁ * a₁ - θ * φ(a₁) + u₂(a₁) * a₂ - θ * φ(a₂) - π(a₁, a₂)`
under an adjusted two-stage contract. -/
@[expose] def adjustedCumulUtility (φ : ℝ → ℝ) (c : AdjustedContract) (θ a₁ a₂ : ℝ) : EReal :=
  ((c.u₁ * a₁ - θ * φ a₁ + c.u₂ a₁ * a₂ - θ * φ a₂ : ℝ) : EReal) - c.π a₁ a₂

theorem adjustedCumulUtility_def (φ : ℝ → ℝ) (c : AdjustedContract) (θ a₁ a₂ : ℝ) :
    adjustedCumulUtility φ c θ a₁ a₂ =
      ((c.u₁ * a₁ - θ * φ a₁ + c.u₂ a₁ * a₂ - θ * φ a₂ : ℝ) : EReal) - c.π a₁ a₂ :=
  rfl

/-- Consistency curve `c(a₁) = (φ')⁻¹((u₂(a₁) / u₁) * φ'(a₁))` relating truthful first- and
second-stage actions. -/
@[expose] def consistencyCurve (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (a₁ : ℝ) : ℝ :=
  derivInv A φ (u₂ a₁ / u₁ * deriv φ a₁)

theorem consistencyCurve_def (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (a₁ : ℝ) :
    consistencyCurve A φ u₁ u₂ a₁ = derivInv A φ (u₂ a₁ / u₁ * deriv φ a₁) :=
  rfl

namespace IsContractSetting

theorem div_mul_deriv_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {u₁ u₂ a₁ : ℝ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (ha₁ : a₁ ∈ A) :
    u₂ / u₁ * deriv φ a₁ ∈ U := by
  have hda₁ : deriv φ a₁ ∈ U := h.deriv_mem_U ha₁
  rcases h.u_cases with rfl | rfl
  · trivial
  · exact mul_pos (div_pos hu₂ hu₁) hda₁

theorem consistencyCurve_mem_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (u₁ : ℝ) (u₂ : ℝ → ℝ) (hu₁ : u₁ ∈ U) {a₁ : ℝ} (ha₁ : a₁ ∈ A) (hu₂ : u₂ a₁ ∈ U) :
    consistencyCurve A φ u₁ u₂ a₁ ∈ A :=
  h.derivInv_mem_A (h.div_mul_deriv_mem_U hu₁ hu₂ ha₁)

theorem deriv_consistencyCurve {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (u₁ : ℝ) (u₂ : ℝ → ℝ) (hu₁ : u₁ ∈ U) {a₁ : ℝ} (ha₁ : a₁ ∈ A) (hu₂ : u₂ a₁ ∈ U) :
    deriv φ (consistencyCurve A φ u₁ u₂ a₁) = u₂ a₁ / u₁ * deriv φ a₁ :=
  h.deriv_derivInv (h.div_mul_deriv_mem_U hu₁ hu₂ ha₁)

theorem deriv_div_eq_deriv_consistencyCurve {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {u₁ : ℝ} (hu₁ : u₁ ∈ U) (hu₁ne : u₁ ≠ 0)
    (u₂ : ℝ → ℝ) {a₁ : ℝ} (ha₁ : a₁ ∈ A) (hu₂ : u₂ a₁ ∈ U) (hu₂ne : u₂ a₁ ≠ 0) :
    deriv φ a₁ / u₁ = deriv φ (consistencyCurve A φ u₁ u₂ a₁) / u₂ a₁ := by
  rw [h.deriv_consistencyCurve u₁ u₂ hu₁ ha₁ hu₂]
  field_simp

theorem consistencyCurve_bestResponse {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u₁ : ℝ} (hθ : θ ∈ Θ) (hu₁ : u₁ ∈ U)
    (hu₁ne : u₁ ≠ 0) (u₂ : ℝ → ℝ) :
    consistencyCurve A φ u₁ u₂ (bestResponse A φ θ u₁) =
      bestResponse A φ θ (u₂ (bestResponse A φ θ u₁)) := by
  rw [consistencyCurve_def, h.deriv_bestResponse hθ hu₁, bestResponse_def]
  congr 1
  field_simp

theorem continuousOn_consistencyCurve {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (hu₁ : u₁ ∈ U)
    (hu₂ : ∀ a ∈ A, u₂ a ∈ U) (hu₂cont : ContinuousOn u₂ A) :
    ContinuousOn (consistencyCurve A φ u₁ u₂) A := by
  refine h.continuousOn_derivInv.comp
    ((hu₂cont.div_const u₁).mul h.continuousOn_deriv) fun a ha ↦ ?_
  exact h.div_mul_deriv_mem_U hu₁ (hu₂ a ha) ha

theorem monotoneOn_consistencyCurve {A Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) Θ φ) (u₁ : ℝ) (u₂ : ℝ → ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hu₂mono : MonotoneOn u₂ A) :
    MonotoneOn (consistencyCurve A φ u₁ u₂) A := by
  intro a ha b hb hab
  rw [consistencyCurve_def, consistencyCurve_def]
  refine h.strictMonoOn_derivInv.monotoneOn
    (h.div_mul_deriv_mem_U hu₁ (hu₂ a ha) ha)
    (h.div_mul_deriv_mem_U hu₁ (hu₂ b hb) hb) ?_
  have hda_pos : 0 < deriv φ a := h.deriv_mem_U ha
  have hda_le : deriv φ a ≤ deriv φ b := (h.strictMonoOn_deriv.monotoneOn) ha hb hab
  have hu₂_nonneg : 0 ≤ u₂ b / u₁ := (div_pos (hu₂ b hb) hu₁).le
  exact mul_le_mul (div_le_div_of_nonneg_right (hu₂mono ha hb hab) hu₁.le)
    hda_le hda_pos.le hu₂_nonneg

end IsContractSetting

/-- An adjusted two-stage contract `c` induces truthful play if for every type `θ ∈ Θ`, playing
the myopic first-stage best response `a_θ(u₁)` followed by the second-stage best response
`a_θ(u₂(a_θ(u₁)))` maximizes cumulative utility over `A × A`. -/
def InducesTruthfulAdjustedPlay (A : Set ℝ) (φ : ℝ → ℝ) (Θ : Set ℝ)
    (c : AdjustedContract) : Prop :=
  ∀ θ ∈ Θ, ∀ aHat₁ ∈ A, ∀ aHat₂ ∈ A,
    adjustedCumulUtility φ c θ aHat₁ aHat₂ ≤
      adjustedCumulUtility φ c θ (bestResponse A φ θ c.u₁)
        (bestResponse A φ θ (c.u₂ (bestResponse A φ θ c.u₁)))

theorem inducesTruthfulAdjustedPlay_def (A : Set ℝ) (φ : ℝ → ℝ) (Θ : Set ℝ)
    (c : AdjustedContract) :
    InducesTruthfulAdjustedPlay A φ Θ c ↔
      ∀ θ ∈ Θ, ∀ aHat₁ ∈ A, ∀ aHat₂ ∈ A,
        adjustedCumulUtility φ c θ aHat₁ aHat₂ ≤
          adjustedCumulUtility φ c θ (bestResponse A φ θ c.u₁)
            (bestResponse A φ θ (c.u₂ (bestResponse A φ θ c.u₁))) :=
  Iff.rfl

/-! ### Section 4.1: Truthful play via curve-supported adjustment functions -/

/-- Curve-supported adjustment penalty equal to `f(a₁)` on the consistency curve
`a₂ = consistencyCurve A φ u₁ u₂ a₁` and `⊤` everywhere else. -/
def curvePenalty (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ f : ℝ → ℝ) (a₁ a₂ : ℝ) : EReal :=
  by classical exact if a₂ = consistencyCurve A φ u₁ u₂ a₁ then (f a₁ : EReal) else ⊤

theorem curvePenalty_def (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ f : ℝ → ℝ) (a₁ a₂ : ℝ)
    [Decidable (a₂ = consistencyCurve A φ u₁ u₂ a₁)] :
    curvePenalty A φ u₁ u₂ f a₁ a₂ =
      if a₂ = consistencyCurve A φ u₁ u₂ a₁ then (f a₁ : EReal) else ⊤ := by
  classical
  simp only [curvePenalty]
  congr!

@[simp, grind =]
theorem curvePenalty_self (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ f : ℝ → ℝ) (a₁ : ℝ) :
    curvePenalty A φ u₁ u₂ f a₁ (consistencyCurve A φ u₁ u₂ a₁) = (f a₁ : EReal) := by
  classical
  simp [curvePenalty]

@[simp, grind =]
theorem curvePenalty_of_ne (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ f : ℝ → ℝ) {a₁ a₂ : ℝ}
    (hne : a₂ ≠ consistencyCurve A φ u₁ u₂ a₁) :
    curvePenalty A φ u₁ u₂ f a₁ a₂ = ⊤ := by
  classical
  simp [curvePenalty, hne]

@[simp]
theorem curvePenalty_ne_bot (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ f : ℝ → ℝ) (a₁ a₂ : ℝ) :
    curvePenalty A φ u₁ u₂ f a₁ a₂ ≠ ⊥ := by
  classical
  by_cases h : a₂ = consistencyCurve A φ u₁ u₂ a₁ <;> simp [curvePenalty, h]

/-- Variational Bregman characterization of truthful play under a curve-supported adjustment
penalty `curvePenalty A φ u₁ u₂ f` on `Θ = (0, ∞)` and `U = (0, ∞)`. -/
theorem inducesTruthfulAdjustedPlay_curve_iff {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ)) :
    InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ ↔
      ∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat ∈ A,
        let a₁ := bestResponse A φ θ u₁
        let c := consistencyCurve A φ u₁ u₂
        u₂ aHat * c aHat - u₂ a₁ * c a₁ -
            (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤
          f aHat - f a₁ := by
  have hu₁ne : u₁ ≠ 0 := (hu₁ : 0 < u₁).ne'
  have hrew : ∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat : ℝ,
      let a₁ := bestResponse A φ θ u₁
      let c := consistencyCurve A φ u₁ u₂
      (u₂ aHat * c aHat - u₂ a₁ * c a₁ -
          (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤ f aHat - f a₁) ↔
        (u₁ * aHat - θ * φ aHat + u₂ aHat * c aHat - θ * φ (c aHat) - f aHat ≤
          u₁ * a₁ - θ * φ a₁ + u₂ a₁ * c a₁ - θ * φ (c a₁) - f a₁) := by
    intro θ hθ aHat
    dsimp only
    set a₁ := bestResponse A φ θ u₁
    have ha₁ : a₁ ∈ A := h.bestResponse_mem_A hθ hu₁
    have hda₁ : deriv φ a₁ = u₁ / θ := h.deriv_bestResponse hθ hu₁
    have hda₁_ne : deriv φ a₁ ≠ 0 := (h.deriv_mem_U ha₁ : 0 < deriv φ a₁).ne'
    have hθ_eq : θ = u₁ / deriv φ a₁ := by
      rw [hda₁]
      field_simp
    rw [bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi ha₁), hda₁]
    have hident :
        (u₁ / (u₁ / θ)) *
            (φ aHat - φ a₁ - (u₁ / θ) * (aHat - a₁) +
              φ (consistencyCurve A φ u₁ u₂ aHat) - φ (consistencyCurve A φ u₁ u₂ a₁)) =
          θ * (φ aHat - φ a₁ +
            φ (consistencyCurve A φ u₁ u₂ aHat) - φ (consistencyCurve A φ u₁ u₂ a₁)) -
            u₁ * (aHat - a₁) := by
      have hθne : θ ≠ 0 := (hθ : 0 < θ).ne'
      field_simp
      ring
    rw [hident]
    constructor <;> intro hle <;> linarith
  rw [inducesTruthfulAdjustedPlay_def]
  constructor
  · intro htruth θ hθ aHat haHat
    dsimp only
    set a₁ := bestResponse A φ θ u₁
    set c := consistencyCurve A φ u₁ u₂
    have hcHat : c aHat ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ haHat (hu₂ aHat haHat)
    have hbr₂ : bestResponse A φ θ (u₂ a₁) = c a₁ :=
      (h.consistencyCurve_bestResponse hθ hu₁ hu₁ne u₂).symm
    have hle := htruth θ hθ aHat haHat (c aHat) hcHat
    dsimp only [adjustedCumulUtility] at hle
    rw [hbr₂, curvePenalty_self, curvePenalty_self, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle
    exact (hrew θ hθ aHat).2 hle
  · intro hineq θ hθ aHat₁ haHat₁ aHat₂ _
    set a₁ := bestResponse A φ θ u₁
    set c := consistencyCurve A φ u₁ u₂
    have hbr₂ : bestResponse A φ θ (u₂ a₁) = c a₁ :=
      (h.consistencyCurve_bestResponse hθ hu₁ hu₁ne u₂).symm
    rw [hbr₂]
    by_cases hca : aHat₂ = c aHat₁
    · subst hca
      dsimp only [adjustedCumulUtility]
      rw [curvePenalty_self, curvePenalty_self, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact (hrew θ hθ aHat₁).1 (hineq θ hθ aHat₁ haHat₁)
    · dsimp only [adjustedCumulUtility]
      rw [curvePenalty_of_ne A φ u₁ u₂ f hca]
      simp

/-- Action-indexed reformulation of `inducesTruthfulAdjustedPlay_curve_iff`. -/
theorem inducesTruthfulAdjustedPlay_curve_iff_mem {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ)) :
    InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ ↔
      ∀ a₁ ∈ A, ∀ aHat ∈ A,
        let c := consistencyCurve A φ u₁ u₂
        u₂ aHat * c aHat - u₂ a₁ * c a₁ -
            (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤
          f aHat - f a₁ := by
  rw [inducesTruthfulAdjustedPlay_curve_iff h u₁ hu₁ u₂ f hu₂]
  constructor
  · intro hθ a₁ ha₁ aHat haHat
    have hda₁_pos : 0 < deriv φ a₁ := h.deriv_mem_U ha₁
    have hθ_mem : u₁ / deriv φ a₁ ∈ Set.Ioi (0 : ℝ) := div_pos hu₁ hda₁_pos
    have hbr : bestResponse A φ (u₁ / deriv φ a₁) u₁ = a₁ := by
      rw [bestResponse_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hu₁.ne',
        h.derivInv_deriv ha₁]
    simpa [hbr] using hθ (u₁ / deriv φ a₁) hθ_mem aHat haHat
  · intro ha θ hθ aHat haHat
    exact ha (bestResponse A φ θ u₁) (h.bestResponse_mem_A hθ hu₁) aHat haHat

private lemma bregmanDiv_le_abs_mul_abs {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    bregmanDiv φ x y ≤ |deriv φ x - deriv φ y| * |x - y| := by
  have hconv := add_deriv_mul_sub_le_of_convexOn h.isOpen_A h.strictConvex_phi.convexOn
    h.diff_phi hy hx
  rw [bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hy)]
  have h1 : φ x - φ y - deriv φ y * (x - y) ≤ (deriv φ x - deriv φ y) * (x - y) := by linarith
  exact h1.trans ((le_abs_self _).trans_eq (abs_mul _ _))

private def partitionPt (x y : ℝ) (N k : ℕ) : ℝ :=
  x + (k : ℝ) / (N : ℝ) * (y - x)

@[simp]
private lemma partitionPt_zero (x y : ℝ) (N : ℕ) : partitionPt x y N 0 = x := by
  simp [partitionPt]

@[simp]
private lemma partitionPt_self (x y : ℝ) {N : ℕ} (hN : 0 < N) :
    partitionPt x y N N = y := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp [partitionPt, hNne]

private lemma partitionPt_mem_Icc {a b x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    {N k : ℕ} (hk : k ≤ N) (hN : 0 < N) :
    partitionPt x y N k ∈ Icc a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
  have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).2 (Nat.cast_le.2 hk)
  have hzx : x ≤ partitionPt x y N k := by
    dsimp only [partitionPt]
    nlinarith [sub_nonneg.2 hxy]
  have hzy : partitionPt x y N k ≤ y := by
    dsimp only [partitionPt]
    nlinarith [sub_nonneg.2 hxy]
  exact ⟨hax.trans hzx, hzy.trans hyb⟩

private lemma partitionPt_mono {x y : ℝ} (hxy : x ≤ y) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    partitionPt x y N k ≤ partitionPt x y N (k + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  dsimp only [partitionPt]
  nlinarith [div_le_div_of_nonneg_right hk hNpos.le, sub_nonneg.2 hxy]

private lemma partitionPt_sub (x y : ℝ) (N k : ℕ) :
    partitionPt x y N (k + 1) - partitionPt x y N k = (y - x) / (N : ℝ) := by
  dsimp only [partitionPt]
  push_cast
  ring

private lemma curve_step_bounds {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hineq : ∀ a₁ ∈ A, ∀ aHat ∈ A,
      let c := consistencyCurve A φ u₁ u₂
      u₂ aHat * c aHat - u₂ a₁ * c a₁ -
          (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤
        f aHat - f a₁)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) :
    let c := consistencyCurve A φ u₁ u₂
    (u₂ y - u₂ x) * c y - (u₁ / deriv φ x) * (bregmanDiv φ y x + bregmanDiv φ (c y) (c x)) ≤
        f y - f x ∧
      f y - f x ≤
        (u₂ y - u₂ x) * c x +
          (u₁ / deriv φ y) * (bregmanDiv φ x y + bregmanDiv φ (c x) (c y)) := by
  dsimp only
  set c := consistencyCurve A φ u₁ u₂
  have hcx : c x ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hx (hu₂ x hx)
  have hcy : c y ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hy (hu₂ y hy)
  have hdx_ne : deriv φ x ≠ 0 := (h.deriv_mem_U hx : 0 < deriv φ x).ne'
  have hdy_ne : deriv φ y ≠ 0 := (h.deriv_mem_U hy : 0 < deriv φ y).ne'
  have hu₁_ne : u₁ ≠ 0 := (hu₁ : 0 < u₁).ne'
  have hdcx : u₁ / deriv φ x * deriv φ (c x) = u₂ x := by
    rw [h.deriv_consistencyCurve u₁ u₂ hu₁ hx (hu₂ x hx)]
    field_simp
  have hdcy : u₁ / deriv φ y * deriv φ (c y) = u₂ y := by
    rw [h.deriv_consistencyCurve u₁ u₂ hu₁ hy (hu₂ y hy)]
    field_simp
  have h1 := hineq x hx y hy
  have h2 := hineq y hy x hx
  dsimp only at h1 h2
  rw [bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hcx)]
  rw [bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hcy)]
  constructor
  · have hid1 :
        (u₂ y - u₂ x) * c y -
            (u₁ / deriv φ x) *
              (bregmanDiv φ y x + (φ (c y) - φ (c x) - deriv φ (c x) * (c y - c x))) =
          u₂ y * c y - u₂ x * c x - (u₁ / deriv φ x) * (bregmanDiv φ y x + φ (c y) - φ (c x)) +
            (u₁ / deriv φ x * deriv φ (c x) - u₂ x) * (c y - c x) := by
      ring
    rw [hid1, hdcx, sub_self, zero_mul, add_zero]
    exact h1
  · have hid2 :
        (u₂ y - u₂ x) * c x +
            (u₁ / deriv φ y) *
              (bregmanDiv φ x y + (φ (c x) - φ (c y) - deriv φ (c y) * (c x - c y))) =
          -(u₂ x * c x - u₂ y * c y - (u₁ / deriv φ y) * (bregmanDiv φ x y + φ (c x) - φ (c y))) -
            (u₁ / deriv φ y * deriv φ (c y) - u₂ y) * (c x - c y) := by
      ring
    rw [hid2, hdcy, sub_self, zero_mul, sub_zero]
    linarith

private lemma phi_consistencyCurve_sub_le {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ)
    (hineq : ∀ a₁ ∈ A, ∀ aHat ∈ A,
      let c := consistencyCurve A φ u₁ u₂
      u₂ aHat * c aHat - u₂ a₁ * c a₁ -
          (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤
        f aHat - f a₁)
    {x y : ℝ} (hxA : x ∈ A) (hyA : y ∈ A) (hlt : x < y) :
    φ (consistencyCurve A φ u₁ u₂ x) - φ (consistencyCurve A φ u₁ u₂ y) ≤
      deriv φ y * (y - x) := by
  set c := consistencyCurve A φ u₁ u₂
  have hdx_pos : 0 < deriv φ x := h.deriv_mem_U hxA
  have hdy_pos : 0 < deriv φ y := h.deriv_mem_U hyA
  have hdxy : deriv φ x < deriv φ y := h.strictMonoOn_deriv hxA hyA hlt
  have h1 := hineq x hxA y hyA
  have h2 := hineq y hyA x hxA
  dsimp only at h1 h2
  set θx := u₁ / deriv φ x; set θy := u₁ / deriv φ y
  have hθx_pos : 0 < θx := div_pos hu₁ hdx_pos
  have hθyx : θy < θx := div_lt_div_of_pos_left hu₁ hdx_pos hdxy
  have hb_xy_nn : 0 ≤ bregmanDiv φ x y :=
    bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi hxA hyA
  have hsum_b : bregmanDiv φ y x + bregmanDiv φ x y = (deriv φ y - deriv φ x) * (y - x) := by
    rw [bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hxA),
      bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi hyA)]; ring
  have hdiff_φc : (θx - θy) * (φ (c x) - φ (c y)) ≤
      θx * (deriv φ y - deriv φ x) * (y - x) := by
    have hmul : θy * bregmanDiv φ x y ≤ θx * bregmanDiv φ x y :=
      mul_le_mul_of_nonneg_right hθyx.le hb_xy_nn
    have hstep : (θx - θy) * (φ (c x) - φ (c y)) ≤ θx * (bregmanDiv φ y x + bregmanDiv φ x y) := by
      linarith [h1, h2, hmul]
    rw [hsum_b, ← mul_assoc] at hstep; exact hstep
  have hθ_sub : θx - θy = θx * ((deriv φ y - deriv φ x) / deriv φ y) := by
    have hdx_ne : deriv φ x ≠ 0 := hdx_pos.ne'
    have hdy_ne : deriv φ y ≠ 0 := hdy_pos.ne'
    simp only [θx, θy]; field_simp
  have hfac_pos : 0 < θx * (deriv φ y - deriv φ x) := mul_pos hθx_pos (sub_pos.2 hdxy)
  have hcomb' : (θx * (deriv φ y - deriv φ x)) * ((φ (c x) - φ (c y)) / deriv φ y) ≤
      (θx * (deriv φ y - deriv φ x)) * (y - x) := by
    have hid : (θx * (deriv φ y - deriv φ x)) * ((φ (c x) - φ (c y)) / deriv φ y) =
        (θx - θy) * (φ (c x) - φ (c y)) := by rw [hθ_sub]; ring
    exact hid.symm ▸ hdiff_φc
  have := (div_le_iff₀ hdy_pos).1 (le_of_mul_le_mul_left hcomb' hfac_pos)
  linarith

private lemma consistencyCurve_sub_le_on_Icc {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hu₂cont : ContinuousOn u₂ A)
    (hineq : ∀ a₁ ∈ A, ∀ aHat ∈ A,
      let c := consistencyCurve A φ u₁ u₂
      u₂ aHat * c aHat - u₂ a₁ * c a₁ -
          (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤
        f aHat - f a₁)
    {a b : ℝ} (hIcc : Icc a b ⊆ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      consistencyCurve A φ u₁ u₂ x - consistencyCurve A φ u₁ u₂ y ≤ M * (y - x) := by
  set c := consistencyCurve A φ u₁ u₂
  have hc_cont : ContinuousOn c A := h.continuousOn_consistencyCurve u₁ u₂ hu₁ hu₂ hu₂cont
  have hratio_cont : ContinuousOn (fun y ↦ deriv φ y / deriv φ (c y)) (Icc a b) := by
    refine (h.continuousOn_deriv.mono hIcc).div ?_ fun y hy ↦ ?_
    · exact h.continuousOn_deriv.comp (hc_cont.mono hIcc) fun y hy ↦
        h.consistencyCurve_mem_A u₁ u₂ hu₁ (hIcc hy) (hu₂ y (hIcc hy))
    · exact (h.deriv_mem_U (h.consistencyCurve_mem_A u₁ u₂ hu₁ (hIcc hy) (hu₂ y (hIcc hy))) :
        0 < deriv φ (c y)).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hratio_cont
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx y hy hxy ↦ ?_⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  by_cases hcxy : c x ≤ c y
  · exact (sub_nonpos.2 hcxy).trans (mul_nonneg (le_max_right _ _) (sub_nonneg.2 hlt.le))
  · push Not at hcxy
    have hxA : x ∈ A := hIcc hx
    have hyA : y ∈ A := hIcc hy
    have hcxA : c x ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hxA (hu₂ x hxA)
    have hcyA : c y ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hyA (hu₂ y hyA)
    have hφc_le : φ (c x) - φ (c y) ≤ deriv φ y * (y - x) :=
      phi_consistencyCurve_sub_le h u₁ hu₁ u₂ f hineq hxA hyA hlt
    have hconv := add_deriv_mul_sub_le_of_convexOn h.isOpen_A h.strictConvex_phi.convexOn
      h.diff_phi hcxA hcyA
    have hdcy_pos : 0 < deriv φ (c y) := h.deriv_mem_U hcyA
    have hc_div : c x - c y ≤ (deriv φ y / deriv φ (c y)) * (y - x) := by
      rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hdcy_pos]
      linarith
    have hM_bound : deriv φ y / deriv φ (c y) ≤ max M₀ 0 := by
      have hnorm := hM₀ y hy
      rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self _).trans (hnorm.trans (le_max_left _ _))
    exact hc_div.trans (mul_le_mul_of_nonneg_right hM_bound (sub_nonneg.2 hlt.le))

private lemma c_abs_variation_le {a b x y M : ℝ} (c : ℝ → ℝ) (hMnn : 0 ≤ M)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
    (hM : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → c u - c v ≤ M * (v - u))
    (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range N, |c (partitionPt x y N (k + 1)) - c (partitionPt x y N k)| ≤
      (c y - c x) + 2 * M * (y - x) := by
  set z := partitionPt x y N
  have hterm : ∀ k ∈ Finset.range N,
      |c (z (k + 1)) - c (z k)| ≤ (c (z (k + 1)) - c (z k)) + 2 * M * (z (k + 1) - z k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk0 := partitionPt_mem_Icc hax hxy hyb hk.le hN
    have hk1 := partitionPt_mem_Icc hax hxy hyb hk hN
    have hmono := partitionPt_mono hxy hN k
    have hsub := hM (z k) hk0 (z (k + 1)) hk1 hmono
    have hMz : 0 ≤ M * (z (k + 1) - z k) := mul_nonneg hMnn (sub_nonneg.2 hmono)
    rcases le_total (c (z k)) (c (z (k + 1))) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hle)]
      linarith
  calc
    ∑ k ∈ Finset.range N, |c (z (k + 1)) - c (z k)|
        ≤ ∑ k ∈ Finset.range N, ((c (z (k + 1)) - c (z k)) + 2 * M * (z (k + 1) - z k)) :=
      Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range N, (c (z (k + 1)) - c (z k))) +
          2 * M * ∑ k ∈ Finset.range N, (z (k + 1) - z k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (c y - c x) + 2 * M * (y - x) := by
      rw [Finset.sum_range_sub (fun k ↦ c (z k)) N, Finset.sum_range_sub (fun k ↦ z k) N]
      simp [z, partitionPt_self _ _ hN]

private lemma sum_u₂_mul_c_sub_bound (u₂ c : ℝ → ℝ) {a₁ x y K V : ℝ}
    (hKnn : 0 ≤ K) (hxy : x ≤ y) (hend : x = a₁ ∨ y = a₁)
    (hu₂_bound : ∀ z : ℝ, z ∈ Icc x y → |u₂ z - u₂ a₁| ≤ K * (y - x))
    (N : ℕ) (hN : 0 < N)
    (hc_var : ∑ k ∈ Finset.range N,
      |c (partitionPt x y N (k + 1)) - c (partitionPt x y N k)| ≤ V)
    (idx : ℕ → ℕ) (hidx : ∀ k < N, idx k = k + 1 ∨ idx k = k) :
    |(∑ k ∈ Finset.range N,
        (u₂ (partitionPt x y N (k + 1)) - u₂ (partitionPt x y N k)) *
          c (partitionPt x y N (idx k))) - (u₂ y - u₂ x) * c a₁| ≤
      |u₂ y - u₂ x| * |c y - c x| + K * (y - x) * V := by
  set z := partitionPt x y N
  set d : ℕ → ℝ := fun k ↦ u₂ (z k) - u₂ a₁
  have hend_bound : |(d N * c y - d 0 * c x) - (u₂ y - u₂ x) * c a₁| ≤
      |u₂ y - u₂ x| * |c y - c x| := by
    rcases hend with hxa | hya
    · have hd0 : d 0 = 0 := by simp [d, z, hxa]
      have hdN : d N = u₂ y - u₂ x := by simp [d, z, partitionPt_self _ _ hN, hxa]
      rw [hd0, hdN, zero_mul, sub_zero, ← hxa, ← mul_sub, abs_mul]
    · have hdN : d N = 0 := by simp [d, z, partitionPt_self _ _ hN, hya]
      have hd0 : d 0 = u₂ x - u₂ y := by simp [d, z, hya]
      rw [hdN, hd0, zero_mul, zero_sub, ← hya]
      have hid : -((u₂ x - u₂ y) * c x) - (u₂ y - u₂ x) * c y =
          (u₂ y - u₂ x) * (c x - c y) := by ring
      rw [hid, abs_mul, abs_sub_comm (c x) (c y)]
  have hid : (∑ k ∈ Finset.range N, (u₂ (z (k + 1)) - u₂ (z k)) * c (z (idx k))) =
      (∑ k ∈ Finset.range N, (d (k + 1) * c (z (k + 1)) - d k * c (z k))) -
        ∑ k ∈ Finset.range N,
          ((if idx k = k + 1 then d k else d (k + 1)) * (c (z (k + 1)) - c (z k))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [d]
    rcases hidx k (Finset.mem_range.1 hk) with h | h <;> simp [h] <;> ring
  rw [hid, Finset.sum_range_sub (fun k ↦ d k * c (z k)) N]
  simp only [z, partitionPt_zero, partitionPt_self _ _ hN]
  set w : ℕ → ℝ := fun k ↦ if idx k = k + 1 then d k else d (k + 1)
  set dc : ℕ → ℝ := fun k ↦ c (z (k + 1)) - c (z k)
  set S := ∑ k ∈ Finset.range N, w k * dc k
  have hS : |S| ≤ K * (y - x) * V := by
    calc
      |S| ≤ ∑ k ∈ Finset.range N, |w k * dc k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range N, |w k| * |dc k| := by simp_rw [abs_mul]
      _ ≤ ∑ k ∈ Finset.range N, (K * (y - x)) * |dc k| := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [Finset.mem_range] at hk
        dsimp only [w]
        split_ifs
        · exact hu₂_bound (z k) (partitionPt_mem_Icc le_rfl hxy le_rfl hk.le hN)
        · exact hu₂_bound (z (k + 1)) (partitionPt_mem_Icc le_rfl hxy le_rfl hk hN)
      _ = K * (y - x) * ∑ k ∈ Finset.range N, |dc k| := (Finset.mul_sum _ _ _).symm
      _ ≤ K * (y - x) * V := mul_le_mul_of_nonneg_left hc_var (mul_nonneg hKnn (sub_nonneg.2 hxy))
  calc
    |d N * c y - d 0 * c x - S - (u₂ y - u₂ x) * c a₁|
        = |((d N * c y - d 0 * c x) - (u₂ y - u₂ x) * c a₁) - S| := by ring_nf
    _ ≤ |(d N * c y - d 0 * c x) - (u₂ y - u₂ x) * c a₁| + |S| := abs_sub _ _
    _ ≤ |u₂ y - u₂ x| * |c y - c x| + K * (y - x) * V := add_le_add hend_bound hS

private lemma bregmanDiv_weighted_pair_le {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ Mθ : ℝ) (hMθnn : 0 ≤ Mθ)
    {u v cu cv : ℝ} (hu : u ∈ A) (hv : v ∈ A) (hcu : cu ∈ A) (hcv : cv ∈ A)
    (huv : u ≤ v) (huM : u₁ / deriv φ u ≤ Mθ) (hvM : u₁ / deriv φ v ≤ Mθ) :
    let E := Mθ * (v - u) * (deriv φ v - deriv φ u) +
      Mθ * (|deriv φ cv - deriv φ cu| * |cv - cu|)
    (u₁ / deriv φ u) * (bregmanDiv φ v u + bregmanDiv φ cv cu) ≤ E ∧
      (u₁ / deriv φ v) * (bregmanDiv φ u v + bregmanDiv φ cu cv) ≤ E := by
  dsimp only
  have hd : deriv φ u ≤ deriv φ v := h.strictMonoOn_deriv.monotoneOn hu hv huv
  have hb1 : bregmanDiv φ v u ≤ (v - u) * (deriv φ v - deriv φ u) := by
    have hle := bregmanDiv_le_abs_mul_abs h hv hu
    rwa [abs_of_nonneg (sub_nonneg.2 hd), abs_of_nonneg (sub_nonneg.2 huv), mul_comm] at hle
  have hb2 : bregmanDiv φ u v ≤ (v - u) * (deriv φ v - deriv φ u) := by
    have hle := bregmanDiv_le_abs_mul_abs h hu hv
    rwa [abs_sub_comm (deriv φ u), abs_sub_comm u,
      abs_of_nonneg (sub_nonneg.2 hd), abs_of_nonneg (sub_nonneg.2 huv), mul_comm] at hle
  have hbc1 := bregmanDiv_le_abs_mul_abs h hcv hcu
  have hbc2 : bregmanDiv φ cu cv ≤ |deriv φ cv - deriv φ cu| * |cv - cu| := by
    simpa only [abs_sub_comm] using bregmanDiv_le_abs_mul_abs h hcu hcv
  have nn := fun {a b} (ha : a ∈ A) (hb : b ∈ A) ↦
    bregmanDiv_nonneg h.isOpen_A h.strictConvex_phi.convexOn h.diff_phi ha hb
  constructor
  · have ha := mul_le_mul huM hb1 (nn hv hu) hMθnn
    have hb := mul_le_mul huM hbc1 (nn hcv hcu) hMθnn
    linarith
  · have ha := mul_le_mul hvM hb2 (nn hu hv) hMθnn
    have hb := mul_le_mul hvM hbc2 (nn hcu hcv) hMθnn
    linarith

private lemma partition_sum_bound {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hineq : ∀ a₁ ∈ A, ∀ aHat ∈ A,
      let c := consistencyCurve A φ u₁ u₂
      u₂ aHat * c aHat - u₂ a₁ * c a₁ -
          (u₁ / deriv φ a₁) * (bregmanDiv φ aHat a₁ + φ (c aHat) - φ (c a₁)) ≤
        f aHat - f a₁)
    {a b a₁ M Mθ K : ℝ} (hMnn : 0 ≤ M) (hMθnn : 0 ≤ Mθ) (hKnn : 0 ≤ K)
    (hIcc_sub : Icc a b ⊆ A)
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      consistencyCurve A φ u₁ u₂ x - consistencyCurve A φ u₁ u₂ y ≤ M * (y - x))
    (hMθ : ∀ x ∈ Icc a b, u₁ / deriv φ x ≤ Mθ)
    {x y : ℝ} (hxIcc : x ∈ Icc a b) (hyIcc : y ∈ Icc a b) (hxy : x ≤ y)
    (hend : x = a₁ ∨ y = a₁)
    (hu₂_bound : ∀ z : ℝ, z ∈ Icc x y → |u₂ z - u₂ a₁| ≤ K * (y - x))
    (N : ℕ) (hN : 0 < N) :
    let c := consistencyCurve A φ u₁ u₂
    let z := partitionPt x y N
    let V := (c y - c x) + 2 * M * (y - x)
    let B := |u₂ y - u₂ x| * |c y - c x| + K * (y - x) * V
    let E₁ := Mθ * ((y - x) / (N : ℝ)) * (deriv φ y - deriv φ x)
    let E₂ := Mθ * ∑ k ∈ Finset.range N,
      |deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)|
    |(f y - f x) - (u₂ y - u₂ x) * c a₁| ≤ B + (E₁ + E₂) := by
  dsimp only
  set c := consistencyCurve A φ u₁ u₂
  set z := partitionPt x y N
  set V := (c y - c x) + 2 * M * (y - x)
  set B := |u₂ y - u₂ x| * |c y - c x| + K * (y - x) * V
  have hc_var : ∑ k ∈ Finset.range N, |c (z (k + 1)) - c (z k)| ≤ V :=
    c_abs_variation_le c hMnn hxIcc.1 hxy hyIcc.2 hM N hN
  have hstep : ∀ k ∈ Finset.range N,
      (u₂ (z (k + 1)) - u₂ (z k)) * c (z (k + 1)) -
        (Mθ * ((y - x) / (N : ℝ)) * (deriv φ (z (k + 1)) - deriv φ (z k)) +
          Mθ * (|deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)|)) ≤
        f (z (k + 1)) - f (z k) ∧
      f (z (k + 1)) - f (z k) ≤
        (u₂ (z (k + 1)) - u₂ (z k)) * c (z k) +
        (Mθ * ((y - x) / (N : ℝ)) * (deriv φ (z (k + 1)) - deriv φ (z k)) +
          Mθ * (|deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)|)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk0 := partitionPt_mem_Icc hxIcc.1 hxy hyIcc.2 hk.le hN
    have hk1 := partitionPt_mem_Icc hxIcc.1 hxy hyIcc.2 hk hN
    have hk0A : z k ∈ A := hIcc_sub hk0
    have hk1A : z (k + 1) ∈ A := hIcc_sub hk1
    have hck0A : c (z k) ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hk0A (hu₂ _ hk0A)
    have hck1A : c (z (k + 1)) ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hk1A (hu₂ _ hk1A)
    obtain ⟨hlo, hhi⟩ := curve_step_bounds h u₁ hu₁ u₂ f hu₂ hineq hk0A hk1A
    obtain ⟨hp1, hp2⟩ := bregmanDiv_weighted_pair_le h u₁ Mθ hMθnn hk0A hk1A hck0A hck1A
      (partitionPt_mono hxy hN k) (hMθ (z k) hk0) (hMθ (z (k + 1)) hk1)
    rw [partitionPt_sub] at hp1 hp2
    exact ⟨by linarith, by linarith⟩
  have hL_bound := sum_u₂_mul_c_sub_bound u₂ c hKnn hxy hend hu₂_bound N hN hc_var
    (fun k ↦ k + 1) (fun _ _ ↦ Or.inl rfl)
  have hU_bound := sum_u₂_mul_c_sub_bound u₂ c hKnn hxy hend hu₂_bound N hN hc_var
    (fun k ↦ k) (fun _ _ ↦ Or.inr rfl)
  have hsum_f : ∑ k ∈ Finset.range N, (f (z (k + 1)) - f (z k)) = f y - f x := by
    rw [Finset.sum_range_sub (fun k ↦ f (z k)) N]; simp [z, partitionPt_self _ _ hN]
  have hsum_dφ : ∑ k ∈ Finset.range N, (deriv φ (z (k + 1)) - deriv φ (z k)) =
      deriv φ y - deriv φ x := by
    rw [Finset.sum_range_sub (fun k ↦ deriv φ (z k)) N]; simp [z, partitionPt_self _ _ hN]
  have hsum_lo : (∑ k ∈ Finset.range N, (u₂ (z (k + 1)) - u₂ (z k)) * c (z (k + 1))) -
      (Mθ * ((y - x) / (N : ℝ)) * (deriv φ y - deriv φ x) +
        Mθ * ∑ k ∈ Finset.range N,
          |deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)|) ≤
      f y - f x := by
    have hsum := Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
    rwa [hsum_f, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_dφ] at hsum
  have hsum_hi : f y - f x ≤
      (∑ k ∈ Finset.range N, (u₂ (z (k + 1)) - u₂ (z k)) * c (z k)) +
      (Mθ * ((y - x) / (N : ℝ)) * (deriv φ y - deriv φ x) +
        Mθ * ∑ k ∈ Finset.range N,
          |deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)|) := by
    have hsum := Finset.sum_le_sum fun k hk ↦ (hstep k hk).2
    rwa [hsum_f, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_dφ] at hsum
  rw [abs_le]
  exact ⟨by linarith [(abs_le.1 hL_bound).1], by linarith [(abs_le.1 hU_bound).2]⟩

/-- Unconditional necessity for curve-supported adjustment penalties: if `(u₁, u₂, curvePenalty)`
induces truthful play on `Θ = (0, ∞)`, `U = (0, ∞)` and `u₂` is differentiable on `A`, then `f` is
differentiable on `A` with `HasDerivAt f (deriv u₂ a₁ * consistencyCurve A φ u₁ u₂ a₁) a₁`. -/
theorem hasDerivAt_of_inducesTruthfulAdjustedPlay_curve {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hu₂diff : DifferentiableOn ℝ u₂ A)
    (htruth : InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩)
    {a₁ : ℝ} (ha₁ : a₁ ∈ A) :
    HasDerivAt f (deriv u₂ a₁ * consistencyCurve A φ u₁ u₂ a₁) a₁ := by
  have hineq := (inducesTruthfulAdjustedPlay_curve_iff_mem h u₁ hu₁ u₂ f hu₂).1 htruth
  set c := consistencyCurve A φ u₁ u₂
  have hc_cont : ContinuousOn c A :=
    h.continuousOn_consistencyCurve u₁ u₂ hu₁ hu₂ hu₂diff.continuousOn
  obtain ⟨r', hr'pos, hr'ball⟩ := Metric.isOpen_iff.1 h.isOpen_A a₁ ha₁
  set r := r' / 2
  have hrpos : 0 < r := half_pos hr'pos
  have hIcc_sub : Icc (a₁ - r) (a₁ + r) ⊆ A := fun x hx ↦ hr'ball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, show r = r' / 2 from rfl])
  obtain ⟨M, hMnn, hM⟩ :=
    consistencyCurve_sub_le_on_Icc h u₁ hu₁ u₂ f hu₂ hu₂diff.continuousOn hineq hIcc_sub
  have hθ_cont : ContinuousOn (fun x ↦ u₁ / deriv φ x) (Icc (a₁ - r) (a₁ + r)) :=
    continuousOn_const.div (h.continuousOn_deriv.mono hIcc_sub) fun x hx ↦
      (h.deriv_mem_U (hIcc_sub hx) : 0 < deriv φ x).ne'
  obtain ⟨Mθ₀, hMθ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont
  set Mθ := max Mθ₀ 0
  have hMθnn : 0 ≤ Mθ := le_max_right _ _
  have hMθ : ∀ x ∈ Icc (a₁ - r) (a₁ + r), u₁ / deriv φ x ≤ Mθ := fun x hx ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMθ₀ x hx).trans (le_max_left _ _))
  have hu₂_at : DifferentiableAt ℝ u₂ a₁ :=
    (hu₂diff a₁ ha₁).differentiableAt (h.isOpen_A.mem_nhds ha₁)
  have hslope_lim : Tendsto (fun x ↦ (u₂ x - u₂ a₁) / (x - a₁)) (𝓝[≠] a₁) (𝓝 (deriv u₂ a₁)) :=
    hasDerivAt_iff_tendsto_slope.1 hu₂_at.hasDerivAt |>.congr fun x ↦ by simp [slope_def_field]
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.1 hslope_lim 1 zero_lt_one
  set K := |deriv u₂ a₁| + 1
  have hKpos : 0 < K := by positivity
  have hu₂_lip : ∀ x : ℝ, |x - a₁| < δ₁ → |u₂ x - u₂ a₁| ≤ K * |x - a₁| := by
    intro x hx
    rcases eq_or_ne x a₁ with rfl | hne
    · simp
    · have hdist := hδ₁ hne (by simpa [Real.dist_eq] using hx)
      rw [Real.dist_eq] at hdist
      have hdiv : |(u₂ x - u₂ a₁) / (x - a₁)| ≤ K := by
        linarith [abs_sub_abs_le_abs_sub ((u₂ x - u₂ a₁) / (x - a₁)) (deriv u₂ a₁)]
      rwa [abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))] at hdiv
  have hφc_ucont : UniformContinuousOn (fun x ↦ deriv φ (c x)) (Icc (a₁ - r) (a₁ + r)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (h.continuousOn_deriv.comp (hc_cont.mono hIcc_sub) fun x hx ↦
        h.consistencyCurve_mem_A u₁ u₂ hu₁ (hIcc_sub hx) (hu₂ x (hIcc_sub hx)))
  have hpart_bound : ∀ x y : ℝ, x ∈ Icc (a₁ - r) (a₁ + r) → y ∈ Icc (a₁ - r) (a₁ + r) →
      x ≤ y → (x = a₁ ∨ y = a₁) → y - x < δ₁ →
      |(f y - f x) - (u₂ y - u₂ x) * c a₁| ≤
        |u₂ y - u₂ x| * |c y - c x| + K * (y - x) * ((c y - c x) + 2 * M * (y - x)) := by
    intro x y hxIcc hyIcc hxy hend hyxδ
    set V := (c y - c x) + 2 * M * (y - x)
    have hVnn : 0 ≤ V := by
      have := hM x hxIcc y hyIcc hxy; linarith [mul_nonneg hMnn (sub_nonneg.2 hxy)]
    set B := |u₂ y - u₂ x| * |c y - c x| + K * (y - x) * V
    have hu₂_sub : ∀ z : ℝ, z ∈ Icc x y → |u₂ z - u₂ a₁| ≤ K * (y - x) := by
      intro z hz
      have hdist : |z - a₁| ≤ y - x := by
        rcases hend with rfl | rfl
        · rw [abs_of_nonneg (sub_nonneg.2 hz.1)]; exact sub_le_sub_right hz.2 x
        · rw [abs_of_nonpos (sub_nonpos.2 hz.2)]; linarith [hz.1]
      exact (hu₂_lip z (hdist.trans_lt hyxδ)).trans (mul_le_mul_of_nonneg_left hdist hKpos.le)
    by_contra! hlt
    set ε₀ := |(f y - f x) - (u₂ y - u₂ x) * c a₁| - B
    have hε₀ : 0 < ε₀ := sub_pos.2 hlt
    have hdiv : Tendsto (fun N : ℕ ↦ (y - x) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hE₁_lim : Tendsto
        (fun N : ℕ ↦ Mθ * ((y - x) / (N : ℝ)) * (deriv φ y - deriv φ x)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hdiv).mul tendsto_const_nhds
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hE₁_lim) (ε₀ / 3) (by positivity)
    set η := ε₀ / (3 * (Mθ * V + 1))
    have hη : 0 < η := by positivity
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1 hφc_ucont η hη
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((y - x) / δ₂)
    set N := max (max N₁ N₂) 1
    have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
    have hE₁_bound : Mθ * ((y - x) / (N : ℝ)) * (deriv φ y - deriv φ x) < ε₀ / 3 := by
      have hd := hN₁ N ((le_max_left _ _).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
    have hstep_lt : (y - x) / (N : ℝ) < δ₂ := by
      have hN2_lt : (y - x) / δ₂ < (N : ℝ) :=
        hN₂.trans_le (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_left _ _)))
      exact (div_lt_comm₀ hδ₂pos hN_pos).1 hN2_lt
    set z := partitionPt x y N
    have hE₂_bound : Mθ * (∑ k ∈ Finset.range N,
        |deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)|) ≤ ε₀ / 3 := by
      have hterm : ∀ k ∈ Finset.range N,
          |deriv φ (c (z (k + 1))) - deriv φ (c (z k))| * |c (z (k + 1)) - c (z k)| ≤
            η * |c (z (k + 1)) - c (z k)| := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        have hk0 := partitionPt_mem_Icc hxIcc.1 hxy hyIcc.2 hk.le hNpos
        have hk1 := partitionPt_mem_Icc hxIcc.1 hxy hyIcc.2 hk hNpos
        have hdist : dist (z (k + 1)) (z k) < δ₂ := by
          rwa [Real.dist_eq, partitionPt_sub,
            abs_of_nonneg (div_nonneg (sub_nonneg.2 hxy) hN_pos.le)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using hδ₂ _ hk1 _ hk0 hdist |>.le)
          (abs_nonneg _)
      have hsum1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hMθnn
      rw [← Finset.mul_sum] at hsum1
      have hsum2 : Mθ * (η * ∑ k ∈ Finset.range N, |c (z (k + 1)) - c (z k)|) ≤ Mθ * η * V := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left
          (c_abs_variation_le c hMnn hxIcc.1 hxy hyIcc.2 hM N hNpos) (mul_nonneg hMθnn hη.le)
      have hsum3 : Mθ * η * V ≤ (Mθ * V + 1) * η := by nlinarith [hη.le]
      have hpos : Mθ * V + 1 ≠ 0 := by positivity
      linarith [hsum1, hsum2, hsum3, show (Mθ * V + 1) * η = ε₀ / 3 by simp only [η]; field_simp]
    have hN_bound := partition_sum_bound h u₁ hu₁ u₂ f hu₂ hineq hMnn hMθnn hKpos.le hIcc_sub hM hMθ
      hxIcc hyIcc hxy hend hu₂_sub N hNpos
    dsimp only at hN_bound; linarith
  rw [hasDerivAt_iff_tendsto_slope]
  have heq_slope : (fun x ↦ slope f a₁ x) =ᶠ[𝓝[≠] a₁]
      fun x ↦ ((f x - f a₁) - (u₂ x - u₂ a₁) * c a₁) / (x - a₁) +
        ((u₂ x - u₂ a₁) / (x - a₁)) * c a₁ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - a₁ ≠ 0 := sub_ne_zero.2 hx; rw [slope_def_field]; field_simp; ring
  rw [tendsto_congr' heq_slope]
  have hrem_zero : Tendsto
      (fun x ↦ ((f x - f a₁) - (u₂ x - u₂ a₁) * c a₁) / (x - a₁)) (𝓝[≠] a₁) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc_at : ContinuousAt c a₁ := (hc_cont a₁ ha₁).continuousAt (h.isOpen_A.mem_nhds ha₁)
    obtain ⟨δc, hδcpos, hδc⟩ := Metric.continuousAt_iff.1 hc_at (ε / (4 * K)) (by positivity)
    set δ := min (min r δ₁) (min δc (ε / (4 * K * (M + 1))))
    refine ⟨δ, lt_min (lt_min hrpos hδ₁pos) (lt_min hδcpos (by positivity)), fun x hxne hxdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]; rw [Real.dist_eq] at hxdist
    have hxr : |x - a₁| < r := hxdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hxδ₁ : |x - a₁| < δ₁ := hxdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hxδc : |x - a₁| < δc := hxdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hxM : |x - a₁| < ε / (4 * K * (M + 1)) :=
      hxdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ha₁Icc : a₁ ∈ Icc (a₁ - r) (a₁ + r) := ⟨by linarith, by linarith⟩
    have hxIcc : x ∈ Icc (a₁ - r) (a₁ + r) := by
      rw [abs_lt] at hxr; exact ⟨by linarith, by linarith⟩
    have hc_dist : |c x - c a₁| < ε / (4 * K) := by
      simpa [Real.dist_eq] using hδc (by simpa [Real.dist_eq] using hxδc)
    have hu₂_x : |u₂ x - u₂ a₁| ≤ K * |x - a₁| := hu₂_lip x hxδ₁
    have hnum_le : |(f x - f a₁) - (u₂ x - u₂ a₁) * c a₁| ≤
        K * |x - a₁| * (2 * |c x - c a₁| + 2 * M * |x - a₁|) := by
      rcases le_total x a₁ with hle | hle
      · have hp := hpart_bound x a₁ hxIcc ha₁Icc hle (Or.inr rfl)
          (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hxδ₁)
        have hax : a₁ - x = |x - a₁| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
        have habs_f : |(f x - f a₁) - (u₂ x - u₂ a₁) * c a₁| =
            |(f a₁ - f x) - (u₂ a₁ - u₂ x) * c a₁| := by rw [abs_sub_comm]; congr 1; ring
        have hux' : |u₂ a₁ - u₂ x| ≤ K * |x - a₁| := by rwa [abs_sub_comm]
        have hcx' : c a₁ - c x ≤ |c x - c a₁| := by rw [abs_sub_comm]; exact le_abs_self _
        rw [hax, abs_sub_comm (c a₁) (c x)] at hp
        rw [habs_f]
        nlinarith [mul_nonneg hKpos.le (abs_nonneg (x - a₁)), abs_nonneg (c x - c a₁)]
      · have hp := hpart_bound a₁ x ha₁Icc hxIcc hle (Or.inl rfl)
          (by rwa [abs_of_nonneg (sub_nonneg.2 hle)] at hxδ₁)
        have hxa : x - a₁ = |x - a₁| := (abs_of_nonneg (sub_nonneg.2 hle)).symm
        have hcx' : c x - c a₁ ≤ |c x - c a₁| := le_abs_self _
        rw [hxa] at hp
        nlinarith [mul_nonneg hKpos.le (abs_nonneg (x - a₁)), abs_nonneg (c x - c a₁)]
    have hx_abs_pos : 0 < |x - a₁| := abs_pos.2 (sub_ne_zero.2 hxne)
    rw [abs_div, div_lt_iff₀ hx_abs_pos]
    have hKne : K ≠ 0 := hKpos.ne'
    have hM1ne : M + 1 ≠ 0 := by positivity
    have hterm1 : K * (2 * |c x - c a₁|) < ε / 2 := by
      calc K * (2 * |c x - c a₁|) < K * (2 * (ε / (4 * K))) := by gcongr
        _ = ε / 2 := by field_simp; norm_num
    have hterm2 : K * (2 * M * |x - a₁|) < ε / 2 := by
      calc K * (2 * M * |x - a₁|) ≤ K * (2 * (M + 1) * |x - a₁|) := by gcongr; linarith
        _ < K * (2 * (M + 1) * (ε / (4 * K * (M + 1)))) := by gcongr
        _ = ε / 2 := by field_simp; norm_num
    nlinarith [hnum_le, hterm1, hterm2, hx_abs_pos]
  simpa using hrem_zero.add (hslope_lim.mul_const (c a₁))

/-- Derivative identity matching eq. (16) whenever both `u₂` and `consistencyCurve` are
differentiable at `a₁ ∈ A`. -/
theorem deriv_curve_eq {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    {a₁ : ℝ} (ha₁ : a₁ ∈ A) (hu₂at : DifferentiableAt ℝ u₂ a₁)
    (hcat : DifferentiableAt ℝ (consistencyCurve A φ u₁ u₂) a₁) :
    deriv u₂ a₁ * consistencyCurve A φ u₁ u₂ a₁ =
      deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ -
        u₁ * (deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ / deriv φ a₁) := by
  set c := consistencyCurve A φ u₁ u₂
  have hca₁ : c a₁ ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ ha₁ (hu₂ a₁ ha₁)
  have hφ_at : DifferentiableAt ℝ φ (c a₁) := h.differentiableAt_phi hca₁
  have hmul : deriv (fun x ↦ u₂ x * c x) a₁ = deriv u₂ a₁ * c a₁ + u₂ a₁ * deriv c a₁ :=
    deriv_mul hu₂at hcat
  have hcomp : deriv (φ ∘ c) a₁ = deriv φ (c a₁) * deriv c a₁ :=
    deriv_comp a₁ hφ_at hcat
  have hdc : deriv φ (c a₁) = u₂ a₁ / u₁ * deriv φ a₁ :=
    h.deriv_consistencyCurve u₁ u₂ hu₁ ha₁ (hu₂ a₁ ha₁)
  have hda₁_ne : deriv φ a₁ ≠ 0 := (h.deriv_mem_U ha₁ : 0 < deriv φ a₁).ne'
  have hu₁_ne : u₁ ≠ 0 := (hu₁ : 0 < u₁).ne'
  rw [hmul, hcomp, hdc]
  field_simp
  ring

/-- Sharp characterization of truthful play under a curve-supported adjustment penalty when `u₂`
and `consistencyCurve` are differentiable on `A`: `(u₂, curvePenalty)` induces truthful play iff
`f` is differentiable on `A`, satisfies eq. (16), and `0 ≤ u₁ + u₂(a₁) * c'(a₁)` holds
for all `a₁ ∈ A`. -/
theorem inducesTruthfulAdjustedPlay_curve_iff_deriv {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hu₂diff : DifferentiableOn ℝ u₂ A)
    (hcdiff : DifferentiableOn ℝ (consistencyCurve A φ u₁ u₂) A) :
    InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ ↔
      DifferentiableOn ℝ f A ∧
        (∀ a₁ ∈ A,
          deriv f a₁ =
            deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ -
              u₁ * (deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ / deriv φ a₁)) ∧
        ∀ a₁ ∈ A, 0 ≤ u₁ + u₂ a₁ * deriv (consistencyCurve A φ u₁ u₂) a₁ := by
  set c := consistencyCurve A φ u₁ u₂
  constructor
  · intro htruth
    have hderiv : ∀ a₁ ∈ A, HasDerivAt f (deriv u₂ a₁ * c a₁) a₁ := fun a₁ ha₁ ↦
      hasDerivAt_of_inducesTruthfulAdjustedPlay_curve h u₁ hu₁ u₂ f hu₂ hu₂diff htruth ha₁
    refine ⟨fun a₁ ha₁ ↦ (hderiv a₁ ha₁).differentiableAt.differentiableWithinAt,
      fun a₁ ha₁ ↦ ?_, fun a₁ ha₁ ↦ ?_⟩
    · rw [(hderiv a₁ ha₁).deriv]
      exact deriv_curve_eq h u₁ hu₁ u₂ hu₂ ha₁
        ((hu₂diff a₁ ha₁).differentiableAt (h.isOpen_A.mem_nhds ha₁))
        ((hcdiff a₁ ha₁).differentiableAt (h.isOpen_A.mem_nhds ha₁))
    · have hineq := (inducesTruthfulAdjustedPlay_curve_iff_mem h u₁ hu₁ u₂ f hu₂).1 htruth
      have hca₁ : c a₁ ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ ha₁ (hu₂ a₁ ha₁)
      have hc_at : HasDerivAt c (deriv c a₁) a₁ :=
        ((hcdiff a₁ ha₁).differentiableAt (h.isOpen_A.mem_nhds ha₁)).hasDerivAt
      have hslope : Tendsto (fun y ↦ (c y - c a₁) / (y - a₁)) (𝓝[>] a₁) (𝓝 (deriv c a₁)) :=
        (hasDerivAt_iff_tendsto_slope.1 hc_at |>.congr fun y ↦ by
          simp [slope_def_field]).mono_left (nhdsGT_le_nhdsNE a₁)
      have hu₂_lim : Tendsto u₂ (𝓝[>] a₁) (𝓝 (u₂ a₁)) :=
        ((hu₂diff a₁ ha₁).differentiableAt (h.isOpen_A.mem_nhds ha₁)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto (tendsto_const_nhds.add (hu₂_lim.mul hslope)) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.isOpen_A.mem_nhds ha₁)]
        with y hy hyA
      rw [mem_Ioi] at hy
      have hcy : c y ∈ A := h.consistencyCurve_mem_A u₁ u₂ hu₁ hyA (hu₂ y hyA)
      have hφc_le := phi_consistencyCurve_sub_le h u₁ hu₁ u₂ f hineq ha₁ hyA hy
      have hconv := add_deriv_mul_sub_le_of_convexOn h.isOpen_A h.strictConvex_phi.convexOn
        h.diff_phi hca₁ hcy
      have hdc := h.deriv_consistencyCurve u₁ u₂ hu₁ hyA (hu₂ y hyA)
      have hdy_pos : 0 < deriv φ y := h.deriv_mem_U hyA
      have hmul : deriv φ y * (u₂ y / u₁ * (c a₁ - c y)) ≤ deriv φ y * (y - a₁) := by
        rw [hdc] at hconv; linarith [hφc_le, hconv]
      have hdiv_y : u₂ y * (c a₁ - c y) ≤ u₁ * (y - a₁) := by
        have h1 : (u₂ y * (c a₁ - c y)) / u₁ ≤ y - a₁ := by
          have := le_of_mul_le_mul_left hmul hdy_pos
          rwa [div_mul_eq_mul_div] at this
        linarith [(div_le_iff₀ hu₁).1 h1]
      have hdiv : -(u₂ y * ((c y - c a₁) / (y - a₁))) ≤ u₁ := by
        have := (div_le_iff₀ (sub_pos.2 hy)).2 hdiv_y
        linarith [show -(u₂ y * ((c y - c a₁) / (y - a₁))) = u₂ y * (c a₁ - c y) / (y - a₁) by ring]
      linarith
  · rintro ⟨hfdiff, hf_eq, hfac⟩
    rw [inducesTruthfulAdjustedPlay_curve_iff_mem h u₁ hu₁ u₂ f hu₂]
    intro a₁ ha₁ aHat haHat
    have hfat : ∀ x ∈ A, HasDerivAt f (deriv u₂ x * c x) x := fun x hx ↦ by
      have hfx : DifferentiableAt ℝ f x := (hfdiff x hx).differentiableAt (h.isOpen_A.mem_nhds hx)
      have hu₂x : DifferentiableAt ℝ u₂ x :=
        (hu₂diff x hx).differentiableAt (h.isOpen_A.mem_nhds hx)
      have hcx : DifferentiableAt ℝ c x := (hcdiff x hx).differentiableAt (h.isOpen_A.mem_nhds hx)
      have hderiv_eq : deriv f x = deriv u₂ x * c x := by
        rw [hf_eq x hx, ← deriv_curve_eq h u₁ hu₁ u₂ hu₂ hx hu₂x hcx]
      exact hderiv_eq ▸ hfx.hasDerivAt
    set θ₁ := u₁ / deriv φ a₁
    set ψ : ℝ → ℝ := fun x ↦ f x - u₂ x * c x + θ₁ * (bregmanDiv φ x a₁ + φ (c x))
    have hψ_deriv : ∀ x ∈ A, HasDerivAt ψ
        ((deriv φ x - deriv φ a₁) / deriv φ a₁ * (u₁ + u₂ x * deriv c x)) x := fun x hx ↦ by
      have hu₂x := ((hu₂diff x hx).differentiableAt (h.isOpen_A.mem_nhds hx)).hasDerivAt
      have hcx := ((hcdiff x hx).differentiableAt (h.isOpen_A.mem_nhds hx)).hasDerivAt
      have hφcx := (h.differentiableAt_phi (h.consistencyCurve_mem_A u₁ u₂ hu₁ hx
        (hu₂ x hx))).hasDerivAt.comp x hcx
      have hbreg : HasDerivAt (fun z ↦ bregmanDiv φ z a₁) (deriv φ x - deriv φ a₁) x := by
        convert ((h.differentiableAt_phi hx).hasDerivAt.sub_const (φ a₁)).sub
          (((hasDerivAt_id x).sub_const a₁).const_mul (deriv φ a₁)) using 1
        · ext z; exact bregmanDiv_eq_of_differentiableAt (h.differentiableAt_phi ha₁) z
        · ring
      convert ((hfat x hx).sub (hu₂x.mul hcx)).add ((hbreg.add hφcx).const_mul θ₁) using 1
      · rfl
      · have hdc := h.deriv_consistencyCurve u₁ u₂ hu₁ hx (hu₂ x hx)
        have hda₁_ne : deriv φ a₁ ≠ 0 := (h.deriv_mem_U ha₁ : 0 < deriv φ a₁).ne'
        have hu₁_ne : u₁ ≠ 0 := (hu₁ : 0 < u₁).ne'
        simp only [θ₁]; rw [hdc]; field_simp; ring
    have hψ_le : ψ a₁ ≤ ψ aHat := by
      have hcont : ∀ s ⊆ A, ContinuousOn ψ s := fun s hs x hx ↦
        (hψ_deriv x (hs hx)).continuousAt.continuousWithinAt
      have hdiff : ∀ s ⊆ A, DifferentiableOn ℝ ψ (interior s) := fun s hs x hx ↦
        (hψ_deriv x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
      rcases le_total a₁ aHat with hle | hle
      · have hIcc : Icc a₁ aHat ⊆ A := h.ordConnected_A.out ha₁ haHat
        refine (monotoneOn_of_deriv_nonneg (convex_Icc a₁ aHat) (hcont _ hIcc) (hdiff _ hIcc)
          fun x hx ↦ ?_) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
        have hxA : x ∈ A := hIcc (interior_subset hx)
        rw [(hψ_deriv x hxA).deriv]
        exact mul_nonneg (div_nonneg (sub_nonneg.2
          (h.strictMonoOn_deriv.monotoneOn ha₁ hxA (interior_subset hx).1))
          (h.deriv_mem_U ha₁).le) (hfac x hxA)
      · have hIcc : Icc aHat a₁ ⊆ A := h.ordConnected_A.out haHat ha₁
        refine (antitoneOn_of_deriv_nonpos (convex_Icc aHat a₁) (hcont _ hIcc) (hdiff _ hIcc)
          fun x hx ↦ ?_) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
        have hxA : x ∈ A := hIcc (interior_subset hx)
        rw [(hψ_deriv x hxA).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2
          (h.strictMonoOn_deriv.monotoneOn hxA ha₁ (interior_subset hx).2))
          (h.deriv_mem_U ha₁).le) (hfac x hxA)
    dsimp only [ψ] at hψ_le; rw [bregmanDiv_self, zero_add] at hψ_le; linarith

/-- Repaired characterization of truthful play under a curve-supported adjustment penalty when `u₂`
and `consistencyCurve` are differentiable on `A` and `consistencyCurve` is monotone on `A`. -/
theorem inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hu₂diff : DifferentiableOn ℝ u₂ A)
    (hcdiff : DifferentiableOn ℝ (consistencyCurve A φ u₁ u₂) A)
    (hcmono : MonotoneOn (consistencyCurve A φ u₁ u₂) A) :
    InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ ↔
      DifferentiableOn ℝ f A ∧
        ∀ a₁ ∈ A,
          deriv f a₁ =
            deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ -
              u₁ * (deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ / deriv φ a₁) := by
  rw [inducesTruthfulAdjustedPlay_curve_iff_deriv h u₁ hu₁ u₂ f hu₂ hu₂diff hcdiff]
  refine ⟨fun ⟨hf, hderiv, _⟩ ↦ ⟨hf, hderiv⟩, fun ⟨hf, hderiv⟩ ↦ ⟨hf, hderiv, fun x hxA ↦ ?_⟩⟩
  have hcx_at := (hcdiff x hxA).differentiableAt (h.isOpen_A.mem_nhds hxA)
  have hdc_nn : 0 ≤ deriv (consistencyCurve A φ u₁ u₂) x := by
    refine ge_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.1 hcx_at.hasDerivAt).mono_left (nhdsGT_le_nhdsNE x)) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.isOpen_A.mem_nhds hxA)]
      with y hy hyA
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hcmono hxA hyA (mem_Ioi.1 hy).le)) (sub_pos.2 hy).le
  exact add_nonneg hu₁.le (mul_nonneg (hu₂ x hxA : 0 < u₂ x).le hdc_nn)

/-- Repaired characterization of truthful play under a curve-supported adjustment penalty when `u₂`
and `consistencyCurve` are differentiable on `A` and `u₂` is monotone on `A`. -/
theorem inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn_u₂ {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) (u₁ : ℝ)
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ f : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (hu₂diff : DifferentiableOn ℝ u₂ A)
    (hcdiff : DifferentiableOn ℝ (consistencyCurve A φ u₁ u₂) A)
    (hu₂mono : MonotoneOn u₂ A) :
    InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ ↔
      DifferentiableOn ℝ f A ∧
        ∀ a₁ ∈ A,
          deriv f a₁ =
            deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ -
              u₁ * (deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ / deriv φ a₁) :=
  inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn h u₁ hu₁ u₂ f hu₂ hu₂diff hcdiff
    (h.monotoneOn_consistencyCurve u₁ u₂ hu₁ hu₂ hu₂mono)

/-- Counterexample showing that the ODE characterization fails when `consistencyCurve` is
decreasing: for `A = U = Θ = (0, ∞)`, `φ(a) = a ^ 2 / 2`, `u₁ = 1`, `u₂(a) = a⁻¹ ^ 2`, and
`f(a) = (2 / 3) * a⁻¹ ^ 3`, the ODE holds on all of `A` yet `(u₂, curvePenalty)` does not induce
truthful play (witnessed at `θ = 1`, `a₁ = 1 / 2`, `a₂ = 2`). -/
theorem counterexample_prop3_decreasing :
    let A : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
    let u₁ : ℝ := 1
    let u₂ : ℝ → ℝ := fun a ↦ a⁻¹ ^ 2
    let f : ℝ → ℝ := fun a ↦ (2 / 3) * a⁻¹ ^ 3
    DifferentiableOn ℝ f A ∧
      (∀ a₁ ∈ A,
        deriv f a₁ =
          deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ -
            u₁ * (deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ / deriv φ a₁)) ∧
      ¬ InducesTruthfulAdjustedPlay A φ (Set.Ioi 0) ⟨u₁, u₂, curvePenalty A φ u₁ u₂ f⟩ := by
  dsimp only
  set A : Set ℝ := Set.Ioi 0
  set φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
  set u₁ : ℝ := 1
  set u₂ : ℝ → ℝ := fun a ↦ a⁻¹ ^ 2
  set f : ℝ → ℝ := fun a ↦ (2 / 3) * a⁻¹ ^ 3
  have hsetting := isContractSetting_halfSq_pos
  have hdφ : ∀ a : ℝ, deriv φ a = a := fun a ↦
    (by simpa [φ] using (hasDerivAt_pow 2 a).div_const 2 : HasDerivAt φ a a).deriv
  have hdInv : ∀ u ∈ Set.Ioi (0 : ℝ), derivInv A φ u = u := fun u hu ↦ by
    simpa [hdφ u] using hsetting.derivInv_deriv hu
  have hc_eq : ∀ a ∈ A, consistencyCurve A φ u₁ u₂ a = a⁻¹ := fun a ha ↦ by
    rw [consistencyCurve_def, hdφ a]
    have ha_pos : 0 < a := ha
    have hmem : u₂ a / u₁ * a ∈ Set.Ioi (0 : ℝ) := by
      simp only [u₂, u₁, div_one, Set.mem_Ioi]; positivity
    rw [hdInv _ hmem]
    simp only [u₂, u₁, div_one]
    field_simp
  have hf_deriv : ∀ a ∈ A, HasDerivAt f (-2 * a⁻¹ ^ 4) a := fun a ha ↦ by
    have ha_ne : a ≠ 0 := (ha : 0 < a).ne'
    have hmul := (hasDerivAt_zpow (-3) a (Or.inl ha_ne)).const_mul (2 / 3 : ℝ)
    convert hmul using 1
    · ext x; simp [f, zpow_neg]
    · rw [show (-3 - 1 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num; ring
  refine ⟨fun a ha ↦ (hf_deriv a ha).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro a₁ ha₁
    have ha₁_ne : a₁ ≠ 0 := (ha₁ : 0 < a₁).ne'
    have hevA : ∀ᶠ x in 𝓝 a₁, x ∈ A := isOpen_Ioi.mem_nhds ha₁
    have hg_eq : (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) =ᶠ[𝓝 a₁]
        fun x : ℝ ↦ x ^ (-3 : ℤ) := by
      filter_upwards [hevA] with x hx
      rw [hc_eq x hx]; simp [u₂, zpow_neg, inv_pow]; ring
    have hg_deriv : deriv (fun x ↦ u₂ x * consistencyCurve A φ u₁ u₂ x) a₁ = -3 * a₁⁻¹ ^ 4 := by
      rw [hg_eq.deriv_eq, (hasDerivAt_zpow (-3) a₁ (Or.inl ha₁_ne)).deriv,
        show (-3 - 1 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num
    have hφc_eq : (φ ∘ consistencyCurve A φ u₁ u₂) =ᶠ[𝓝 a₁]
        fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-2 : ℤ) := by
      filter_upwards [hevA] with x hx
      simp [Function.comp_apply, hc_eq x hx, φ, zpow_neg, inv_pow]; ring
    have hφc_deriv : deriv (φ ∘ consistencyCurve A φ u₁ u₂) a₁ = -a₁⁻¹ ^ 3 := by
      rw [hφc_eq.deriv_eq, ((hasDerivAt_zpow (-2) a₁ (Or.inl ha₁_ne)).const_mul (1 / 2)).deriv,
        show (-2 - 1 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow]
      norm_num; ring
    rw [(hf_deriv a₁ ha₁).deriv, hg_deriv, hφc_deriv, hdφ a₁]
    simp only [u₁]; field_simp; ring
  · intro htruth
    rw [inducesTruthfulAdjustedPlay_def] at htruth
    have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
    have ha₁ : (1 / 2 : ℝ) ∈ A := by norm_num [A]
    have ha₂ : (2 : ℝ) ∈ A := by norm_num [A]
    have hle := htruth 1 h1 (1 / 2) ha₁ 2 ha₂
    have hbr₁ : bestResponse A φ 1 u₁ = 1 := by
      rw [bestResponse_def, div_one]; exact hdInv 1 h1
    have hbr₂ : bestResponse A φ 1 (u₂ 1) = 1 := by
      rw [show u₂ 1 = 1 by norm_num [u₂], bestResponse_def, div_one]; exact hdInv 1 h1
    have hc_half : consistencyCurve A φ u₁ u₂ (1 / 2) = 2 := by
      rw [hc_eq (1 / 2) ha₁]; norm_num
    have hc_one : consistencyCurve A φ u₁ u₂ 1 = 1 := by
      rw [hc_eq 1 h1]; norm_num
    have hp1 : curvePenalty A φ u₁ u₂ f (1 / 2) 2 = (f (1 / 2) : EReal) := by
      conv_lhs => rhs; rw [← hc_half]
      exact curvePenalty_self A φ u₁ u₂ f (1 / 2)
    have hp2 : curvePenalty A φ u₁ u₂ f 1 1 = (f 1 : EReal) := by
      conv_lhs => rhs; rw [← hc_one]
      exact curvePenalty_self A φ u₁ u₂ f 1
    dsimp only [adjustedCumulUtility] at hle
    rw [hbr₁, hbr₂, hp1, hp2, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
    norm_num [φ, u₁, u₂, f] at hle

/-! ### Section 4.2: Inconsistency-penalizing mechanisms and second-stage optimality -/

/-- An adjustment function `π : ℝ → ℝ → EReal` penalizes inconsistency on `A` if it is
non-negative on `A × A` and vanishes on `A × A` if and only if
`a₂ = consistencyCurve A φ u₁ u₂ a₁`. -/
def PenalizesInconsistency (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ)
    (π : ℝ → ℝ → EReal) : Prop :=
  (∀ a₁ ∈ A, ∀ a₂ ∈ A, 0 ≤ π a₁ a₂) ∧
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, π a₁ a₂ = 0 ↔ a₂ = consistencyCurve A φ u₁ u₂ a₁

theorem penalizesInconsistency_def (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ)
    (π : ℝ → ℝ → EReal) :
    PenalizesInconsistency A φ u₁ u₂ π ↔
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, 0 ≤ π a₁ a₂) ∧
        ∀ a₁ ∈ A, ∀ a₂ ∈ A, π a₁ a₂ = 0 ↔ a₂ = consistencyCurve A φ u₁ u₂ a₁ :=
  Iff.rfl

theorem penalizesInconsistency_iff (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ)
    (π : ℝ → ℝ → EReal) :
    PenalizesInconsistency A φ u₁ u₂ π ↔
      ∀ a₁ ∈ A, ∀ a₂ ∈ A,
        0 ≤ π a₁ a₂ ∧ (π a₁ a₂ = 0 ↔ a₂ = consistencyCurve A φ u₁ u₂ a₁) := by
  rw [penalizesInconsistency_def]
  aesop

/-- Extreme inconsistency penalty equal to `0` on the consistency curve
`a₂ = consistencyCurve A φ u₁ u₂ a₁` and `⊤` everywhere else. -/
def extremePenalty (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (a₁ a₂ : ℝ) : EReal :=
  by classical exact if a₂ = consistencyCurve A φ u₁ u₂ a₁ then 0 else ⊤

theorem extremePenalty_def (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (a₁ a₂ : ℝ)
    [Decidable (a₂ = consistencyCurve A φ u₁ u₂ a₁)] :
    extremePenalty A φ u₁ u₂ a₁ a₂ =
      if a₂ = consistencyCurve A φ u₁ u₂ a₁ then 0 else ⊤ := by
  classical
  simp only [extremePenalty]
  congr!

@[simp, grind =]
theorem extremePenalty_self (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (a₁ : ℝ) :
    extremePenalty A φ u₁ u₂ a₁ (consistencyCurve A φ u₁ u₂ a₁) = 0 := by
  classical
  simp [extremePenalty]

@[simp, grind =]
theorem extremePenalty_of_ne (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) {a₁ a₂ : ℝ}
    (hne : a₂ ≠ consistencyCurve A φ u₁ u₂ a₁) :
    extremePenalty A φ u₁ u₂ a₁ a₂ = ⊤ := by classical simp [extremePenalty, hne]

@[simp]
theorem extremePenalty_ne_bot (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) (a₁ a₂ : ℝ) :
    extremePenalty A φ u₁ u₂ a₁ a₂ ≠ ⊥ := by
  classical by_cases h : a₂ = consistencyCurve A φ u₁ u₂ a₁ <;> simp [extremePenalty, h]

theorem penalizesInconsistency_extremePenalty (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ) :
    PenalizesInconsistency A φ u₁ u₂ (extremePenalty A φ u₁ u₂) := by
  classical
  refine ⟨fun a₁ _ a₂ _ ↦ ?_, fun a₁ _ a₂ _ ↦ ?_⟩ <;>
    (by_cases h : a₂ = consistencyCurve A φ u₁ u₂ a₁ <;> simp [extremePenalty, h])

theorem secondStageMax_of_extremePenalty (A : Set ℝ) (φ : ℝ → ℝ) (u₁ : ℝ) (u₂ : ℝ → ℝ)
    (θ a₁ aHat₂ : ℝ) :
    adjustedCumulUtility φ ⟨u₁, u₂, extremePenalty A φ u₁ u₂⟩ θ a₁ aHat₂ ≤
      adjustedCumulUtility φ ⟨u₁, u₂, extremePenalty A φ u₁ u₂⟩ θ a₁
        (consistencyCurve A φ u₁ u₂ a₁) := by
  by_cases h : aHat₂ = consistencyCurve A φ u₁ u₂ a₁
  · subst h; exact le_rfl
  · dsimp only [adjustedCumulUtility]; rw [extremePenalty_of_ne A φ u₁ u₂ h]; simp

private lemma ereal_coe_sub_le_coe_iff {x y : ℝ} {p : EReal} (hp : p ≠ ⊥) :
    ((x : ℝ) : EReal) - p ≤ ((y : ℝ) : EReal) ↔ ((x - y : ℝ) : EReal) ≤ p := by
  induction p using EReal.rec with
  | bot => exact (hp rfl).elim
  | coe q =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  | top => simp

/-- Exact asymmetric characterization of second-stage cumulative-utility maximization by
`consistencyCurve A φ u₁ u₂ a₁` across all types `θ ∈ (0, ∞)` for any inconsistency-penalizing
mechanism `π`: downward deviations (`φ(aHat₂) < φ(c(a₁))`) require infinite penalty `⊤`, whereas
upward/iso-cost deviations (`φ(c(a₁)) ≤ φ(aHat₂)`) require only `u₂(a₁) * (aHat₂ - c(a₁)) ≤ π`. -/
theorem secondStageMax_iff_asymmetric_bound {A : Set ℝ} (φ : ℝ → ℝ) (u₁ : ℝ)
    (u₂ : ℝ → ℝ) (π : ℝ → ℝ → EReal) (hπ : PenalizesInconsistency A φ u₁ u₂ π)
    {a₁ : ℝ} (ha₁ : a₁ ∈ A) (hc₁ : consistencyCurve A φ u₁ u₂ a₁ ∈ A) :
    (∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat₂ ∈ A,
      adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
        adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ (consistencyCurve A φ u₁ u₂ a₁)) ↔
      ∀ aHat₂ ∈ A,
        (φ aHat₂ < φ (consistencyCurve A φ u₁ u₂ a₁) → π a₁ aHat₂ = ⊤) ∧
          (φ (consistencyCurve A φ u₁ u₂ a₁) ≤ φ aHat₂ →
            ((u₂ a₁ * (aHat₂ - consistencyCurve A φ u₁ u₂ a₁) : ℝ) : EReal) ≤ π a₁ aHat₂) := by
  set c₁ := consistencyCurve A φ u₁ u₂ a₁
  have hπc₁ : π a₁ c₁ = 0 := (hπ.2 a₁ ha₁ c₁ hc₁).2 rfl
  have hπ_ne_bot : ∀ aHat₂ ∈ A, π a₁ aHat₂ ≠ ⊥ := fun aHat₂ haHat₂ hbot ↦ by
    have hnn := hπ.1 a₁ ha₁ aHat₂ haHat₂
    rw [hbot] at hnn
    exact absurd hnn (by decide)
  have hineq_iff : ∀ θ : ℝ, ∀ aHat₂ ∈ A,
      (adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
          adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ c₁) ↔
        ((θ * (φ c₁ - φ aHat₂) + u₂ a₁ * (aHat₂ - c₁) : ℝ) : EReal) ≤ π a₁ aHat₂ := by
    intro θ aHat₂ haHat₂
    dsimp only [adjustedCumulUtility]
    rw [hπc₁, sub_zero, ereal_coe_sub_le_coe_iff (hπ_ne_bot aHat₂ haHat₂)]
    have hid : (u₁ * a₁ - θ * φ a₁ + u₂ a₁ * aHat₂ - θ * φ aHat₂) -
        (u₁ * a₁ - θ * φ a₁ + u₂ a₁ * c₁ - θ * φ c₁) =
        θ * (φ c₁ - φ aHat₂) + u₂ a₁ * (aHat₂ - c₁) := by ring
    rw [hid]
  constructor
  · intro hmax aHat₂ haHat₂
    constructor
    · intro hφlt
      rw [EReal.eq_top_iff_forall_lt]
      intro M
      have hdiff_pos : 0 < φ c₁ - φ aHat₂ := sub_pos.2 hφlt
      set θ := max 1 ((M + 1 - u₂ a₁ * (aHat₂ - c₁)) / (φ c₁ - φ aHat₂))
      have hθ_pos : θ ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hle := (hineq_iff θ aHat₂ haHat₂).1 (hmax θ hθ_pos aHat₂ haHat₂)
      have hmul : M + 1 - u₂ a₁ * (aHat₂ - c₁) ≤ θ * (φ c₁ - φ aHat₂) :=
        (div_le_iff₀ hdiff_pos).1 (le_max_right _ _)
      exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hle
    · intro hφle
      by_contra! hlt
      have hπ_cases : ∃ q : ℝ, π a₁ aHat₂ = (q : EReal) := by
        induction hpi : π a₁ aHat₂ using EReal.rec with
        | bot => exact (hπ_ne_bot aHat₂ haHat₂ hpi).elim
        | coe q => exact ⟨q, rfl⟩
        | top => rw [hpi] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      rcases hπ_cases with ⟨q, hπq⟩
      have hqlt : q < u₂ a₁ * (aHat₂ - c₁) := EReal.coe_lt_coe_iff.1 (hπq ▸ hlt)
      rcases eq_or_lt_of_le hφle with hφeq | hφlt
      · have hle := (hineq_iff 1 aHat₂ haHat₂).1 (hmax 1 zero_lt_one aHat₂ haHat₂)
        rw [hπq, EReal.coe_le_coe_iff] at hle; linarith
      · have hdiff_pos : 0 < φ aHat₂ - φ c₁ := sub_pos.2 hφlt
        set θ := (u₂ a₁ * (aHat₂ - c₁) - q) / (2 * (φ aHat₂ - φ c₁))
        have hθ_pos : θ ∈ Set.Ioi (0 : ℝ) := by rw [Set.mem_Ioi]; positivity
        have hle := (hineq_iff θ aHat₂ haHat₂).1 (hmax θ hθ_pos aHat₂ haHat₂)
        rw [hπq, EReal.coe_le_coe_iff] at hle
        have hcalc : θ * (φ c₁ - φ aHat₂) + u₂ a₁ * (aHat₂ - c₁) =
            (u₂ a₁ * (aHat₂ - c₁) + q) / 2 := by
          simp only [θ]; have hne : φ aHat₂ - φ c₁ ≠ 0 := hdiff_pos.ne'; field_simp; ring
        linarith
  · intro hbound θ hθ aHat₂ haHat₂
    rw [hineq_iff θ aHat₂ haHat₂]
    rcases lt_or_ge (φ aHat₂) (φ c₁) with hφlt | hφle
    · rw [(hbound aHat₂ haHat₂).1 hφlt]; exact le_top
    · have hterm_nonpos : θ * (φ c₁ - φ aHat₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hθ : 0 < θ).le (sub_nonpos.2 hφle)
      exact (EReal.coe_le_coe_iff.2 (by linarith)).trans ((hbound aHat₂ haHat₂).2 hφle)

/-- First-stage best-response quantified form of `secondStageMax_iff_asymmetric_bound` matching
`a₁ = a_{θHat}(u₁)` over `θHat ∈ (0, ∞)`. -/
theorem secondStageMax_bestResponse_iff_asymmetric_bound {A : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A (Set.Ioi 0) (Set.Ioi 0) φ) {u₁ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ : ℝ → ℝ) (hu₂ : ∀ a ∈ A, u₂ a ∈ Set.Ioi (0 : ℝ))
    (π : ℝ → ℝ → EReal) (hπ : PenalizesInconsistency A φ u₁ u₂ π) :
    (∀ θHat ∈ Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat₂ ∈ A,
      let a₁ := bestResponse A φ θHat u₁
      adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
        adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ (consistencyCurve A φ u₁ u₂ a₁)) ↔
      ∀ a₁ ∈ A, ∀ aHat₂ ∈ A,
        (φ aHat₂ < φ (consistencyCurve A φ u₁ u₂ a₁) → π a₁ aHat₂ = ⊤) ∧
          (φ (consistencyCurve A φ u₁ u₂ a₁) ≤ φ aHat₂ →
            ((u₂ a₁ * (aHat₂ - consistencyCurve A φ u₁ u₂ a₁) : ℝ) : EReal) ≤ π a₁ aHat₂) := by
  have hiff : ∀ a₁ ∈ A, (∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat₂ ∈ A,
      adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
        adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ (consistencyCurve A φ u₁ u₂ a₁)) ↔
      ∀ aHat₂ ∈ A, (φ aHat₂ < φ (consistencyCurve A φ u₁ u₂ a₁) → π a₁ aHat₂ = ⊤) ∧
        (φ (consistencyCurve A φ u₁ u₂ a₁) ≤ φ aHat₂ →
          ((u₂ a₁ * (aHat₂ - consistencyCurve A φ u₁ u₂ a₁) : ℝ) : EReal) ≤ π a₁ aHat₂) :=
    fun a₁ ha₁ ↦ secondStageMax_iff_asymmetric_bound φ u₁ u₂ π hπ ha₁
      (h.consistencyCurve_mem_A u₁ u₂ hu₁ ha₁ (hu₂ a₁ ha₁))
  constructor
  · intro hmax a₁ ha₁
    have hθ_mem : u₁ / deriv φ a₁ ∈ Set.Ioi (0 : ℝ) := div_pos hu₁ (h.deriv_mem_U ha₁)
    have hbr : bestResponse A φ (u₁ / deriv φ a₁) u₁ = a₁ := by
      rw [bestResponse_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hu₁.ne',
        h.derivInv_deriv ha₁]
    exact (hiff a₁ ha₁).1 fun θ hθ aHat₂ haHat₂ ↦ by
      simpa [hbr] using hmax (u₁ / deriv φ a₁) hθ_mem θ hθ aHat₂ haHat₂
  · intro hbound θHat hθHat
    exact (hiff _ (h.bestResponse_mem_A hθHat hu₁)).2
      (hbound _ (h.bestResponse_mem_A hθHat hu₁))

/-- Repaired characterization of second-stage optimality under symmetry: when `A = ℝ`, `U = (0, ∞)`,
`Θ = (0, ∞)`, `π` penalizes inconsistency, and `π(a₁, c(a₁) + d) = π(a₁, c(a₁) - d)`, `c(a₁)`
maximizes second-stage cumulative utility across all `θ > 0` if and only if `π = extremePenalty`. -/
theorem secondStageMax_iff_extreme_of_symmetric {φ : ℝ → ℝ}
    (h : IsContractSetting Set.univ (Set.Ioi 0) (Set.Ioi 0) φ)
    (u₁ : ℝ) (u₂ : ℝ → ℝ) (π : ℝ → ℝ → EReal)
    (hπ : PenalizesInconsistency Set.univ φ u₁ u₂ π)
    (hsym : ∀ a₁ d : ℝ,
      π a₁ (consistencyCurve Set.univ φ u₁ u₂ a₁ + d) =
        π a₁ (consistencyCurve Set.univ φ u₁ u₂ a₁ - d)) :
    (∀ θ ∈ Set.Ioi (0 : ℝ), ∀ a₁ aHat₂ : ℝ,
      adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
        adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁
          (consistencyCurve Set.univ φ u₁ u₂ a₁)) ↔
      ∀ a₁ a₂ : ℝ, π a₁ a₂ = extremePenalty Set.univ φ u₁ u₂ a₁ a₂ := by
  have hφ_mono : StrictMono φ := fun x y hxy ↦
    strictMonoOn_of_deriv_pos convex_univ h.diff_phi.continuousOn
      (fun z _ ↦ h.deriv_mem_U (Set.mem_univ z)) (Set.mem_univ x) (Set.mem_univ y) hxy
  constructor
  · intro hmax a₁ a₂
    set c₁ := consistencyCurve Set.univ φ u₁ u₂ a₁
    have hbound := (secondStageMax_iff_asymmetric_bound φ u₁ u₂ π hπ
      (Set.mem_univ a₁) (Set.mem_univ c₁)).1 (fun θ hθ aHat₂ _ ↦ hmax θ hθ a₁ aHat₂)
    rcases lt_trichotomy a₂ c₁ with hlt | rfl | hgt
    · rw [extremePenalty_of_ne Set.univ φ u₁ u₂ hlt.ne]
      exact (hbound a₂ (Set.mem_univ a₂)).1 (hφ_mono hlt)
    · rw [extremePenalty_self]
      exact (hπ.2 a₁ (Set.mem_univ a₁) c₁ (Set.mem_univ c₁)).2 rfl
    · rw [extremePenalty_of_ne Set.univ φ u₁ u₂ hgt.ne']
      set d := a₂ - c₁
      have ha₂_eq : a₂ = c₁ + d := by ring
      have hsub_lt : c₁ - d < c₁ := by linarith [sub_pos.2 hgt]
      rw [ha₂_eq, hsym a₁ d]
      exact (hbound (c₁ - d) (Set.mem_univ (c₁ - d))).1 (hφ_mono hsub_lt)
  · intro hpi θ _ a₁ aHat₂
    have hc : (⟨u₁, u₂, π⟩ : AdjustedContract) =
        ⟨u₁, u₂, extremePenalty Set.univ φ u₁ u₂⟩ := by
      ext x y <;> [rfl; rfl; exact hpi x y]
    rw [hc]
    exact secondStageMax_of_extremePenalty Set.univ φ u₁ u₂ θ a₁ aHat₂

/-- First-stage best-response quantified form of `secondStageMax_iff_extreme_of_symmetric`. -/
theorem secondStageMax_bestResponse_iff_extreme_of_symmetric {φ : ℝ → ℝ}
    (h : IsContractSetting Set.univ (Set.Ioi 0) (Set.Ioi 0) φ)
    {u₁ : ℝ} (hu₁ : u₁ ∈ Set.Ioi (0 : ℝ)) (u₂ : ℝ → ℝ) (π : ℝ → ℝ → EReal)
    (hπ : PenalizesInconsistency Set.univ φ u₁ u₂ π)
    (hsym : ∀ a₁ d : ℝ,
      π a₁ (consistencyCurve Set.univ φ u₁ u₂ a₁ + d) =
        π a₁ (consistencyCurve Set.univ φ u₁ u₂ a₁ - d)) :
    (∀ θHat ∈ Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat₂ : ℝ,
      let a₁ := bestResponse Set.univ φ θHat u₁
      adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
        adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁
          (consistencyCurve Set.univ φ u₁ u₂ a₁)) ↔
      ∀ a₁ a₂ : ℝ, π a₁ a₂ = extremePenalty Set.univ φ u₁ u₂ a₁ a₂ := by
  rw [← secondStageMax_iff_extreme_of_symmetric h u₁ u₂ π hπ hsym]
  constructor
  · intro hmax θ hθ a₁ aHat₂
    have hθ_mem : u₁ / deriv φ a₁ ∈ Set.Ioi (0 : ℝ) :=
      div_pos hu₁ (h.deriv_mem_U (Set.mem_univ a₁))
    have hbr : bestResponse Set.univ φ (u₁ / deriv φ a₁) u₁ = a₁ := by
      rw [bestResponse_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hu₁.ne',
        h.derivInv_deriv (Set.mem_univ a₁)]
    simpa [hbr] using hmax (u₁ / deriv φ a₁) hθ_mem θ hθ aHat₂
  · intro hmax θHat _ θ hθ aHat₂
    exact hmax θ hθ (bestResponse Set.univ φ θHat u₁) aHat₂

/-- Counterexample showing that inconsistency penalization plus second-stage utility maximization
across all `θ > 0` does not force `π = extremePenalty` without symmetry: on `A = U = Θ = (0, ∞)`
with `φ(a) = a ^ 2 / 2`, `u₁ = 1`, `u₂(a) = 1`, the asymmetric penalty
`π(a₁, a₂) = if a₂ = a₁ then 0 else if a₁ < a₂ then a₂ - a₁ else ⊤` penalizes inconsistency
and induces second-stage utility maximization at `a₁ = bestResponse A φ θHat u₁` for all `θ > 0`,
yet `π 1 2 = 1 ≠ ⊤`. -/
theorem counterexample_prop4_asymmetric :
    let A : Set ℝ := Set.Ioi 0
    let φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
    let u₁ : ℝ := 1
    let u₂ : ℝ → ℝ := fun _ ↦ 1
    let π : ℝ → ℝ → EReal := fun a₁ a₂ ↦
      if a₂ = a₁ then 0 else if a₁ < a₂ then ((a₂ - a₁ : ℝ) : EReal) else ⊤
    PenalizesInconsistency A φ u₁ u₂ π ∧
      (∀ θHat ∈ Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioi (0 : ℝ), ∀ aHat₂ ∈ A,
        let a₁ := bestResponse A φ θHat u₁
        adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ aHat₂ ≤
          adjustedCumulUtility φ ⟨u₁, u₂, π⟩ θ a₁ (consistencyCurve A φ u₁ u₂ a₁)) ∧
      π 1 2 ≠ ⊤ := by
  dsimp only
  set A : Set ℝ := Set.Ioi 0
  set φ : ℝ → ℝ := fun a ↦ a ^ 2 / 2
  set u₁ : ℝ := 1
  set u₂ : ℝ → ℝ := fun _ ↦ 1
  set π : ℝ → ℝ → EReal := fun a₁ a₂ ↦
    if a₂ = a₁ then 0 else if a₁ < a₂ then ((a₂ - a₁ : ℝ) : EReal) else ⊤
  have hπ_def : ∀ a₁ a₂, π a₁ a₂ =
      if a₂ = a₁ then 0 else if a₁ < a₂ then ((a₂ - a₁ : ℝ) : EReal) else ⊤ := fun _ _ ↦ rfl
  have hφ_def : ∀ a, φ a = a ^ 2 / 2 := fun _ ↦ rfl
  have hsetting := isContractSetting_halfSq_pos
  have hdφ : ∀ a : ℝ, deriv φ a = a := fun a ↦
    (by simpa [φ] using (hasDerivAt_pow 2 a).div_const 2 : HasDerivAt φ a a).deriv
  have hdInv : ∀ u ∈ Set.Ioi (0 : ℝ), derivInv A φ u = u := fun u hu ↦ by
    simpa [hdφ u] using hsetting.derivInv_deriv hu
  have hc_eq : ∀ a ∈ A, consistencyCurve A φ u₁ u₂ a = a := fun a ha ↦ by
    rw [consistencyCurve_def, hdφ a]; simp only [u₂, u₁, div_one, one_mul]; exact hdInv a ha
  have hπ_pen : PenalizesInconsistency A φ u₁ u₂ π := by
    refine ⟨fun a₁ _ a₂ _ ↦ ?_, fun a₁ ha₁ a₂ _ ↦ ?_⟩
    · rw [hπ_def]
      split_ifs with h1 h2
      · exact le_rfl
      · exact EReal.coe_nonneg.2 (sub_nonneg.2 h2.le)
      · exact le_top
    · rw [hc_eq a₁ ha₁, hπ_def]
      split_ifs with h1 h2
      · simp [h1]
      · exact iff_of_false (EReal.coe_pos.2 (sub_pos.2 h2)).ne' h1
      · simp [h1]
  refine ⟨hπ_pen, ?_, ?_⟩
  · intro θHat hθHat θ hθ aHat₂ haHat₂
    set a₁ := bestResponse A φ θHat u₁
    have ha₁ : a₁ ∈ A := hsetting.bestResponse_mem_A hθHat (zero_lt_one : u₁ ∈ Set.Ioi 0)
    have hc₁ : consistencyCurve A φ u₁ u₂ a₁ ∈ A := by rw [hc_eq a₁ ha₁]; exact ha₁
    refine (secondStageMax_iff_asymmetric_bound φ u₁ u₂ π hπ_pen ha₁ hc₁).2 (fun x hx ↦ ?_)
      θ hθ aHat₂ haHat₂
    rw [hc_eq a₁ ha₁]
    have ha₁_pos : 0 < a₁ := ha₁
    have hx_pos : 0 < x := hx
    constructor
    · intro hφlt
      rw [hφ_def, hφ_def] at hφlt
      have hxlt : x < a₁ := by nlinarith
      rw [hπ_def]; split_ifs <;> [linarith; linarith; rfl]
    · intro hφle
      rw [hφ_def, hφ_def] at hφle
      have hle : a₁ ≤ x := by nlinarith
      rw [hπ_def]; simp only [u₂, one_mul]
      split_ifs with h1 h2
      · subst h1; simp
      · rfl
      · exact absurd (lt_of_le_of_ne hle (Ne.symm h1)) h2
  · have hπ12 :
        (if (2 : ℝ) = u₁ then 0 else if u₁ < 2 then ((2 - u₁ : ℝ) : EReal) else ⊤) =
          ((1 : ℝ) : EReal) := by
      rw [show u₁ = 1 from rfl]; split_ifs <;> [linarith; norm_num; linarith]
    exact hπ12 ▸ EReal.coe_ne_top 1

end Papers.arxiv_2406_12648
