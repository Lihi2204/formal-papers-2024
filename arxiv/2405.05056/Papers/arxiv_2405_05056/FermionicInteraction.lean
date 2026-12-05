module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumExistence
import PaperLib.MeasureTheory.Integral.LogarithmicEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Fermionic Fuzzy Dirac Interaction and Equilibrium Instantiation

This module formalizes the verification that the quartic fermionic `(0, 1)`-fuzzy Dirac ensemble
interaction satisfies the multi-trace equilibrium assumptions in Section 3.1 of Khalkhali,
Pagliaroli, and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions*
(`arXiv:2405.05056`), together with the massless `m = 0` reduction, proved entirely under standard
Lean axioms.

## Main declarations

* `fermionicPolPart`, `fermionicLogPart`, `fermionicInteraction_eq_add`: polynomial and
  logarithmic splitting of the fermionic interaction.
* `quartic_add_linear_ge_rpow`, `exists_fermionicInteraction_minorant`,
  `exists_large_x_fermionicInteraction_ge_half_ax_sq`, `tendsto_quad_sub_log_cocompact`:
  coercivity minorant and logarithmic growth bounds.
* `fermionicCandidateSet`, `probShift`, `multiTraceEnergy_fermionicInteraction_probShift`,
  `minimizer_mem_fermionicCandidateSet`: translation identity and mean-zero minimizer reduction.
* `integral_fermionicLogPart_diff_eq`, `integral_fermionicPolPart_diff_eq`,
  `convexOn_integral_prod_fermionicInteraction`: Fourier and polynomial mutual-pairing identities
  and convexity along convex combinations of mean-zero probability measures.
* `fermionicInteractionAssumptions`, `fermionicInteractionSourceLitAssumptions`,
  `fermionicMasslessPolPartAssumptions`, `fermionicInteractionAssumptions_witness`: equilibrium
  existence, uniqueness, compact support, and mean-zero instantiations.

## Source correspondence

* Remark after Assumption `ass:interaction_requirements` (`main.tex`,
  lines 450–452), Proposition `prop:our_model_satisfies_assumptions` (`main.tex`, lines 523–573),
  and massless `β + β₂` remark (`main.tex`, lines 372–375 and 1246–1248).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Polynomial and Logarithmic Parts and Coercivity Minorant -/

section Coercivity

/-- Polynomial part `2 * g4 * (m^2 + (x_0 - x_1)^2)^2 + 2 * g2 * (m^2 + (x_0 - x_1)^2) +
a * x_0 * x_1` of the fermionic `(0, 1)`-fuzzy interaction. -/
def fermionicPolPart (g4 g2 m a : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) + a * x 0 * x 1

/-- Unapplied definitional equation for `fermionicPolPart`. -/
theorem fermionicPolPart_def :
    fermionicPolPart = fun (g4 g2 m a : ℝ) (x : Fin 2 → ℝ) ↦
      2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) +
        a * x 0 * x 1 := by rfl

@[simp]
theorem fermionicPolPart_apply (g4 g2 m a : ℝ) (x : Fin 2 → ℝ) :
    fermionicPolPart g4 g2 m a x =
      2 * g4 * (m ^ 2 + (x 0 - x 1) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (x 0 - x 1) ^ 2) +
        a * x 0 * x 1 := by rfl

/-- Logarithmic part `-(β2 / 4) * log (m^2 + (x_0 - x_1)^2)` of the fermionic interaction. -/
def fermionicLogPart (β2 m : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -(β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2)

/-- Unapplied definitional equation for `fermionicLogPart`. -/
theorem fermionicLogPart_def :
    fermionicLogPart = fun (β2 m : ℝ) (x : Fin 2 → ℝ) ↦
      -(β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) := by rfl

@[simp]
theorem fermionicLogPart_apply (β2 m : ℝ) (x : Fin 2 → ℝ) :
    fermionicLogPart β2 m x = -(β2 / 4) * Real.log (m ^ 2 + (x 0 - x 1) ^ 2) := by rfl

/-- Additive decomposition `U = U_pol + U_log` of `fermionicInteraction`. -/
theorem fermionicInteraction_eq_add (g4 g2 β2 m a : ℝ) (x : Fin 2 → ℝ) :
    fermionicInteraction g4 g2 β2 m a x =
      fermionicPolPart g4 g2 m a x + fermionicLogPart β2 m x := by
  simp only [fermionicInteraction_apply, fermionicPolPart_apply, fermionicLogPart_apply]; ring

/-- Identification of `fermionicInteractionSourceLit` with `fermionicInteraction` at `a / 2`. -/
theorem fermionicInteractionSourceLit_eq_fermionicInteraction (g4 g2 β2 m a : ℝ) :
    fermionicInteractionSourceLit g4 g2 β2 m a =
      fermionicInteraction g4 g2 β2 m (a / 2) := by
  ext x; simp only [fermionicInteractionSourceLit_apply, fermionicInteraction_apply]

theorem fermionicPolPart_eq_fermionicInteraction_zero (g4 g2 m a : ℝ) :
    fermionicPolPart g4 g2 m a = fermionicInteraction g4 g2 0 m a := by
  ext x; simp [fermionicPolPart_apply, fermionicInteraction_apply]

theorem continuous_fermionicPolPart (g4 g2 m a : ℝ) :
    Continuous (fermionicPolPart g4 g2 m a) := by
  simp only [fermionicPolPart_def]; fun_prop

private theorem continuous_fermionicInteraction_of_or (g4 g2 β2 m a : ℝ) (hm : m ≠ 0 ∨ β2 = 0) :
    Continuous (fermionicInteraction g4 g2 β2 m a) := by
  rcases hm with hm | rfl
  · exact continuous_fermionicInteraction g4 g2 β2 hm a
  · rw [← fermionicPolPart_eq_fermionicInteraction_zero]
    exact continuous_fermionicPolPart g4 g2 m a

/-- Exact `|x| ^ (4 / 3)` Young/calculus lower bound on `g4 * r ^ 4 + a * x * r`. -/
theorem quartic_add_linear_ge_rpow {g4 a : ℝ} (hg4 : 0 < g4) (ha : 0 ≤ a) (x r : ℝ) :
    -(3 / 4) * (a ^ 4 / (4 * g4)) ^ ((1 : ℝ) / 3) * |x| ^ ((4 : ℝ) / 3) ≤
      g4 * r ^ 4 + a * x * r := by
  let u : ℝ := a / (4 * g4) * |x|
  have hu : 0 ≤ u := by positivity
  let c : ℝ := u ^ ((1 : ℝ) / 3)
  have hc3 : c ^ (3 : ℕ) = u := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have hax : 4 * g4 * c ^ 3 = a * |x| := by rw [hc3]; dsimp [u]; field_simp [hg4.ne']
  have hLR : (3 / 4) * (a ^ 4 / (4 * g4)) ^ ((1 : ℝ) / 3) * |x| ^ ((4 : ℝ) / 3) =
      3 * g4 * c ^ 4 := by
    have hc : 0 ≤ c := Real.rpow_nonneg hu _
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
    have hp1 : ((a ^ 4 / (4 * g4)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = a ^ 4 / (4 * g4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hp2 : (|x| ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) = |x| ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num [Real.rpow_ofNat]
    rw [mul_pow, mul_pow, hp1, hp2, show (3 * g4 * c ^ 4) ^ 3 = 27 * g4 ^ 3 * (c ^ 3) ^ 4 by ring,
      hc3]
    dsimp [u]; field_simp [hg4.ne']; ring
  have hpoly : 0 ≤ |r| ^ 4 - 4 * c ^ 3 * |r| + 3 * c ^ 4 := by
    nlinarith [sq_nonneg (|r| ^ 2 - c ^ 2), sq_nonneg (|r| - c), sq_nonneg c]
  have hlin : -(a * |x| * |r|) ≤ a * x * r := by
    have := neg_abs_le (a * x * r); rwa [abs_mul, abs_mul, abs_of_nonneg ha] at this
  have hmul := mul_nonneg hg4.le hpoly
  rw [show |r| ^ 4 = r ^ 4 by rw [show |r| ^ 4 = (|r| ^ 2) ^ 2 by ring, sq_abs]; ring] at hmul
  have haxr : 4 * g4 * c ^ 3 * |r| = a * |x| * |r| := by rw [hax]
  linarith

private theorem log_sq_add_lower_linear_of_or {m β2 : ℝ} (hm : m ≠ 0 ∨ β2 = 0) (r : ℝ) :
    -(|β2| / 4) * (|Real.log (m ^ 2)| + m ^ 2 + r ^ 2) ≤
      -(β2 / 4) * Real.log (m ^ 2 + r ^ 2) := by
  rcases hm with hm | rfl
  · have hpos : 0 < m ^ 2 + r ^ 2 := by linarith [sq_pos_of_ne_zero hm, sq_nonneg r]
    have hlo := Real.log_le_log (sq_pos_of_ne_zero hm)
      (by linarith [sq_nonneg r] : m ^ 2 ≤ m ^ 2 + r ^ 2)
    have hhi : Real.log (m ^ 2 + r ^ 2) ≤ m ^ 2 + r ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    by_cases hβ : 0 ≤ β2
    · rw [abs_of_nonneg hβ]; nlinarith [abs_nonneg (Real.log (m ^ 2))]
    · rw [abs_of_neg (not_le.mp hβ)]; nlinarith [neg_le_abs (Real.log (m ^ 2))]
  · simp

private theorem exists_three_quarters_minorant_of_or {g4 : ℝ} (hg4 : 0 < g4)
    (g2 β2 m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : ℝ, ∀ x : Fin 2 → ℝ,
      (3 * a / 4) * (x 0) ^ 2 + K ≤ fermionicInteraction g4 g2 β2 m a x := by
  let B : ℝ := |4 * g4 * m ^ 2 + 2 * g2| + |β2| / 4
  let D : ℝ := (|β2| / 4) * (|Real.log (m ^ 2)| + m ^ 2)
  refine ⟨2 * g4 * m ^ 4 + 2 * g2 * m ^ 2 - D - B ^ 2 / (4 * g4) - a ^ 2 / (4 * g4), fun x ↦ ?_⟩
  let r : ℝ := x 1 - x 0
  rw [fermionicInteraction_apply, show (x 0 - x 1) ^ 2 = r ^ 2 by dsimp [r]; ring,
    show a * x 0 * x 1 = a * (x 0) ^ 2 + a * x 0 * r by dsimp [r]; ring]
  have h1 : -B * r ^ 2 - D ≤
      (4 * g4 * m ^ 2 + 2 * g2) * r ^ 2 - (β2 / 4) * Real.log (m ^ 2 + r ^ 2) := by
    dsimp [B, D]
    nlinarith [log_sq_add_lower_linear_of_or hm r, neg_le_abs (4 * g4 * m ^ 2 + 2 * g2),
      sq_nonneg r]
  have h2 : -(B ^ 2 / (4 * g4)) ≤ g4 * r ^ 4 - B * r ^ 2 := by
    have hexp : g4 * (r ^ 2 - B / (2 * g4)) ^ 2 = g4 * r ^ 4 - B * r ^ 2 + B ^ 2 / (4 * g4) := by
      field_simp [hg4.ne']; ring
    linarith [mul_nonneg hg4.le (sq_nonneg (r ^ 2 - B / (2 * g4)))]
  have h3 : -(a / 4) * (x 0) ^ 2 - a ^ 2 / (4 * g4) ≤ g4 * r ^ 4 + a * x 0 * r := by
    have hexp : g4 * (r ^ 2 - a / (2 * g4)) ^ 2 + (a / 4) * (2 * r + x 0) ^ 2 =
        g4 * r ^ 4 + a * x 0 * r + (a / 4) * (x 0) ^ 2 + a ^ 2 / (4 * g4) := by
      field_simp [hg4.ne']; ring
    linarith [mul_nonneg hg4.le (sq_nonneg (r ^ 2 - a / (2 * g4))),
      mul_nonneg (by positivity : 0 ≤ a / 4) (sq_nonneg (2 * r + x 0))]
  nlinarith

private theorem exists_fermionicInteraction_minorant_of_or {g4 : ℝ} (hg4 : 0 < g4)
    (g2 β2 m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, ∀ x : Fin 2 → ℝ,
      (a / 2) * (x 0) ^ 2 + C ≤ fermionicInteraction g4 g2 β2 m a x := by
  obtain ⟨K, hK⟩ := exists_three_quarters_minorant_of_or hg4 g2 β2 m hm ha
  exact ⟨K, fun x ↦ by nlinarith [hK x, sq_nonneg (x 0)]⟩

/-- Global quadratic minorant `(a / 2) * (x 0) ^ 2 + C ≤ fermionicInteraction g4 g2 β2 m a x`. -/
theorem exists_fermionicInteraction_minorant {g4 : ℝ} (hg4 : 0 < g4) (g2 β2 : ℝ)
    {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ x : Fin 2 → ℝ,
      (a / 2) * (x 0) ^ 2 + C ≤ fermionicInteraction g4 g2 β2 m a x :=
  exists_fermionicInteraction_minorant_of_or hg4 g2 β2 m (Or.inl hm) ha.le

/-- Global quadratic minorant `(a / 2) * (x 0) ^ 2 + C ≤ fermionicPolPart g4 g2 m a x`. -/
theorem exists_fermionicPolPart_minorant {g4 : ℝ} (hg4 : 0 < g4) (g2 m : ℝ) {a : ℝ}
    (ha : 0 ≤ a) :
    ∃ C : ℝ, ∀ x : Fin 2 → ℝ, (a / 2) * (x 0) ^ 2 + C ≤ fermionicPolPart g4 g2 m a x := by
  rw [fermionicPolPart_eq_fermionicInteraction_zero]
  exact exists_fermionicInteraction_minorant_of_or hg4 g2 0 m (Or.inr rfl) ha

/-- For `|x 0|` sufficiently large, `fermionicInteraction g4 g2 β2 m a x ≥ (a / 2) * (x 0) ^ 2`. -/
theorem exists_large_x_fermionicInteraction_ge_half_ax_sq {g4 : ℝ} (hg4 : 0 < g4) (g2 β2 : ℝ)
    {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Fin 2 → ℝ, R ≤ |x 0| →
      (a / 2) * (x 0) ^ 2 ≤ fermionicInteraction g4 g2 β2 m a x := by
  obtain ⟨K, hK⟩ := exists_three_quarters_minorant_of_or hg4 g2 β2 m (Or.inl hm) ha.le
  let R : ℝ := Real.sqrt (max 1 (4 * |K| / a))
  refine ⟨R, Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun x hx ↦ ?_⟩
  have hR_sq : 4 * |K| / a ≤ (x 0) ^ 2 :=
    (le_max_right _ _).trans ((Real.sq_sqrt (by positivity)).symm.trans_le
      ((pow_le_pow_left₀ (by positivity) hx 2).trans_eq (sq_abs _)))
  linarith [(div_le_iff₀ ha).mp hR_sq, hK x, neg_le_abs K]

private theorem quad_sub_log_lower_bound {c : ℝ} (hc : 0 < c) (C K : ℝ) :
    ∃ D : ℝ, ∀ x : ℝ, (c / 2) * x ^ 2 + D ≤ c * x ^ 2 + C - K * Real.log (1 + x ^ 2) := by
  let K' : ℝ := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let α : ℝ := c / (2 * K')
  have hα : 0 < α := by positivity
  refine ⟨C - c / 2 + K' * (1 + Real.log α), fun x ↦ ?_⟩
  have hu : 0 < 1 + x ^ 2 := by positivity
  have hlog_le : Real.log (1 + x ^ 2) ≤ α * (1 + x ^ 2) - 1 - Real.log α := by
    linarith [Real.log_le_sub_one_of_pos (mul_pos hα hu), Real.log_mul hα.ne' hu.ne']
  have hKK' : K * Real.log (1 + x ^ 2) ≤ K' * Real.log (1 + x ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.log_nonneg (by linarith [sq_nonneg x]))
  have hK'α : K' * α = c / 2 := by dsimp [α]; field_simp [hK'.ne']
  nlinarith [mul_le_mul_of_nonneg_left hlog_le hK'.le]

/-- Growth of `(a / 2) * x ^ 2 + C - (max β 2 / 2) * Real.log (1 + x ^ 2)` along `cocompact ℝ`. -/
theorem tendsto_quad_sub_log_cocompact {a : ℝ} (ha : 0 < a) (β C : ℝ) :
    Tendsto (fun x : ℝ ↦ (a / 2) * x ^ 2 + C - (max β 2 / 2) * Real.log (1 + x ^ 2))
      (cocompact ℝ) atTop := by
  obtain ⟨D, hD⟩ := quad_sub_log_lower_bound (half_pos ha) C (max β 2 / 2)
  refine Filter.tendsto_atTop_mono hD ?_
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atBot.mpr
      ⟨-max 1 (4 * |B - D| / a + 1), fun x hx ↦ ?_⟩,
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr
      ⟨max 1 (4 * |B - D| / a + 1), fun x hx ↦ ?_⟩⟩
  · have hx1 : 1 ≤ -x := by linarith [le_max_left 1 (4 * |B - D| / a + 1)]
    have hge : 4 * |B - D| / a ≤ -x := by linarith [le_max_right 1 (4 * |B - D| / a + 1)]
    linarith [(div_le_iff₀ ha).mp (by nlinarith : 4 * |B - D| / a ≤ x ^ 2), le_abs_self (B - D)]
  · have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hge : 4 * |B - D| / a ≤ x := by linarith [le_max_right 1 (4 * |B - D| / a + 1)]
    linarith [(div_le_iff₀ ha).mp (by nlinarith : 4 * |B - D| / a ≤ x ^ 2), le_abs_self (B - D)]

end Coercivity

/-! ## Candidate Set, Translation Identity, and Mean-Zero Minimizer Reduction -/

section Translation

/-- The candidate set `P_can` of probability measures on `ℝ` with integrable first moment and mean
zero. -/
def fermionicCandidateSet : Set (ProbabilityMeasure ℝ) :=
  {μ | Integrable id (μ : Measure ℝ) ∧ ∫ x, x ∂(μ : Measure ℝ) = 0}

/-- Unapplied definitional equation for `fermionicCandidateSet`. -/
theorem fermionicCandidateSet_def :
    fermionicCandidateSet =
      {μ : ProbabilityMeasure ℝ |
        Integrable id (μ : Measure ℝ) ∧ ∫ x, x ∂(μ : Measure ℝ) = 0} := by rfl

@[simp]
theorem mem_fermionicCandidateSet_iff {μ : ProbabilityMeasure ℝ} :
    μ ∈ fermionicCandidateSet ↔
      Integrable id (μ : Measure ℝ) ∧ ∫ x, x ∂(μ : Measure ℝ) = 0 := by rfl

/-- Shift `μ.map (· - t)` of a probability measure `μ` on `ℝ` by `-t`. -/
def probShift (t : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ).map (fun x : ℝ ↦ x - t),
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const t).aemeasurable).mpr
      inferInstance⟩

/-- Unapplied definitional equation for `probShift`. -/
theorem probShift_def :
    probShift = fun (t : ℝ) (μ : ProbabilityMeasure ℝ) ↦
      (⟨(μ : Measure ℝ).map (fun x : ℝ ↦ x - t),
        (Measure.isProbabilityMeasure_map_iff (measurable_sub_const t).aemeasurable).mpr
          inferInstance⟩ : ProbabilityMeasure ℝ) := by rfl

@[simp]
theorem probShift_toMeasure (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    (probShift t μ : Measure ℝ) = (μ : Measure ℝ).map (fun x : ℝ ↦ x - t) := by rfl

@[simp]
theorem probShift_zero (μ : ProbabilityMeasure ℝ) : probShift 0 μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective; simp

theorem integral_id_probShift {t : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : Integrable id (μ : Measure ℝ)) :
    Integrable id (probShift t μ : Measure ℝ) ∧
      ∫ x, x ∂(probShift t μ : Measure ℝ) = (∫ x, x ∂(μ : Measure ℝ)) - t := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subRight t
  have hμ' : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) := hμ
  refine ⟨(integrable_map_measure aestronglyMeasurable_id
    (measurable_sub_const t).aemeasurable).mpr (hμ'.sub (integrable_const t)), ?_⟩
  rw [probShift_toMeasure, show (fun x : ℝ ↦ x - t) = ⇑e from rfl,
    integral_map_equiv e (fun x : ℝ ↦ x)]
  change ∫ x : ℝ, (x - t) ∂(μ : Measure ℝ) = (∫ x : ℝ, x ∂(μ : Measure ℝ)) - t
  rw [integral_sub hμ' (integrable_const t), integral_const, probReal_univ, one_smul]

private theorem measurePreserving_finTwoToProd (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun x : Fin 2 → ℝ ↦ (x 0, x 1))
      (Measure.pi fun _ : Fin 2 ↦ ρ) (ρ.prod ρ) :=
  TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ ρ) (by decide : (0 : Fin 2) ≠ 1)

private theorem pi_probShift_eq_map (t : ℝ) (μ : ProbabilityMeasure ℝ) :
    Measure.pi (fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) =
      (Measure.pi fun _ : Fin 2 ↦ (μ : Measure ℝ)).map (fun x i ↦ x i - t) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs),
    show (fun x : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ x i - t) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i : Fin 2 ↦ (fun r : ℝ ↦ r - t) ⁻¹' s i by ext x; simp,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [probShift_toMeasure, Measure.map_apply (measurable_sub_const t) (hs i)]

private theorem permAvg_two_two_symm {g : (Fin 2 → ℝ) → ℝ}
    (hg : ∀ x y : ℝ, g ![y, x] = g ![x, y]) (x : Fin 2 → ℝ) :
    permAvg 2 2 g x = g x := by
  rw [permAvg_two_apply,
    show Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, Nat.mul_one, Nat.cast_ofNat]
  rw [hg (x 0) (x 1), show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]; ring

/-- Vandermonde pair repulsion is invariant under translation `probShift t μ`. -/
theorem integral_uVdm_probShift (β t : ℝ) (μ : ProbabilityMeasure ℝ) :
    ∫ p : ℝ × ℝ, uVdm β ![p.1, p.2]
        ∂((probShift t μ : Measure ℝ).prod (probShift t μ : Measure ℝ)) =
      ∫ p : ℝ × ℝ, uVdm β ![p.1, p.2] ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) := by
  let sh2 : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ x - t) (fun x : ℝ ↦ x - t)
  have hsh : Measurable sh2 := by fun_prop
  have hm : Measurable (fun p : ℝ × ℝ ↦ uVdm β ![p.1, p.2]) := (measurable_uVdm β).comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd])
  rw [probShift_toMeasure, Measure.map_prod_map _ _ (measurable_sub_const t)
    (measurable_sub_const t),
    integral_map hsh.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp [sh2]; simp only [uVdm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 2; ring

/-- Bochner translation identity for `fermionicInteraction` on `μ × μ`. -/
theorem integral_fermionicInteraction_probShift (g4 g2 β2 m a t : ℝ)
    {μ : ProbabilityMeasure ℝ} (hμ_id : Integrable id (μ : Measure ℝ))
    (hU : Integrable (fun p : ℝ × ℝ ↦ fermionicInteraction g4 g2 β2 m a ![p.1, p.2])
      ((μ : Measure ℝ).prod (μ : Measure ℝ))) :
    ∫ p : ℝ × ℝ, fermionicInteraction g4 g2 β2 m a ![p.1, p.2]
        ∂((probShift t μ : Measure ℝ).prod (probShift t μ : Measure ℝ)) =
      (∫ p : ℝ × ℝ, fermionicInteraction g4 g2 β2 m a ![p.1, p.2]
        ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) -
        2 * a * t * (∫ x, x ∂(μ : Measure ℝ)) + a * t ^ 2 := by
  let sh2 : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ x - t) (fun x : ℝ ↦ x - t)
  have hsh : Measurable sh2 := by fun_prop
  have hm : Measurable (fun p : ℝ × ℝ ↦ fermionicInteraction g4 g2 β2 m a ![p.1, p.2]) :=
    (measurable_fermionicInteraction g4 g2 β2 m a).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact measurable_fst; exact measurable_snd])
  rw [probShift_toMeasure, Measure.map_prod_map _ _ (measurable_sub_const t)
    (measurable_sub_const t),
    integral_map hsh.aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  have hpt : (fun p : ℝ × ℝ ↦ fermionicInteraction g4 g2 β2 m a ![(sh2 p).1, (sh2 p).2]) =
      fun p : ℝ × ℝ ↦ fermionicInteraction g4 g2 β2 m a ![p.1, p.2] +
        ((-a * t) * p.1 + (-a * t) * p.2 + a * t ^ 2) := by
    ext p; dsimp [sh2]
    simp only [fermionicInteraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_sub_sub_cancel_right]
    ring
  rw [hpt]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (-a * t) * p.1) ((μ : Measure ℝ).prod (μ : Measure ℝ)) :=
    (hμ_id.const_mul (-a * t)).comp_fst _
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (-a * t) * p.2) ((μ : Measure ℝ).prod (μ : Measure ℝ)) :=
    (hμ_id.const_mul (-a * t)).comp_snd _
  have h12 : Integrable (fun p : ℝ × ℝ ↦ (-a * t) * p.1 + (-a * t) * p.2)
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) := h1.add h2
  have hlin : Integrable (fun p : ℝ × ℝ ↦ (-a * t) * p.1 + (-a * t) * p.2 + a * t ^ 2)
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) := h12.add (integrable_const _)
  rw [integral_add hU hlin, integral_add h12 (integrable_const _), integral_add h1 h2,
    integral_const, probReal_univ, one_smul]
  have hi1 : ∫ p : ℝ × ℝ, (-a * t) * p.1 ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) =
      (-a * t) * ∫ x, x ∂(μ : Measure ℝ) := by
    rw [integral_const_mul]; congr 1
    simpa [integral_const, probReal_univ] using
      integral_prod_mul (μ := (μ : Measure ℝ)) (ν := (μ : Measure ℝ))
        (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ))
  have hi2 : ∫ p : ℝ × ℝ, (-a * t) * p.2 ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) =
      (-a * t) * ∫ x, x ∂(μ : Measure ℝ) := by
    rw [integral_const_mul]; congr 1
    simpa [integral_const, probReal_univ] using
      integral_prod_mul (μ := (μ : Measure ℝ)) (ν := (μ : Measure ℝ))
        (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y)
  rw [hi1, hi2]; ring

private theorem energyIntegrand_lower_of_quad_minorant {β a C : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    {U : (Fin 2 → ℝ) → ℝ} (hUu : ∀ (i : Fin 2) (x : Fin 2 → ℝ), (a / 2) * (x i) ^ 2 + C ≤ U x) :
    ∃ D : ℝ, (∀ x : Fin 2 → ℝ, (D : EReal) ≤ energyIntegrand β 2 U x) ∧
      ∀ x : Fin 2 → ℝ, ENNReal.ofReal ((a / 8) * (x 0) ^ 2) ≤
        (energyIntegrand β 2 U x - (D : EReal)).toENNReal := by
  let u₀ : ℝ → ℝ := fun s ↦ (a / 2) * s ^ 2 + C
  obtain ⟨D, hD⟩ := quad_sub_log_lower_bound (half_pos ha) C (β / 2)
  have hb_u : ∀ s : ℝ, D ≤ u₀ s - (β / 2) * Real.log (1 + s ^ 2) := fun s ↦ by
    dsimp [u₀]; linarith [hD s, (by positivity : 0 ≤ (a / 2 / 2) * s ^ 2)]
  refine ⟨D, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ diagonalPairSet 2
    · rw [energyIntegrand_of_mem_diagonal (by norm_num) U hx]; exact le_top
    · rw [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff]
      have hge := sub_permAvg_uVdm_ge hβ (by norm_num : 2 ≤ 2) (u := u₀) hUu hx
      simp only [Fin.sum_univ_two] at hge; linarith [hb_u (x 0), hb_u (x 1)]
  · by_cases hx : x ∈ diagonalPairSet 2
    · rw [energyIntegrand_of_mem_diagonal (by norm_num) U hx]; simp
    · rw [energyIntegrand_of_not_mem_diagonal U hx, ← EReal.coe_sub,
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      have hge := sub_permAvg_uVdm_ge hβ (by norm_num : 2 ≤ 2) (u := u₀) hUu hx
      simp only [Fin.sum_univ_two, u₀] at hge
      have hb1 := hb_u (x 1); dsimp [u₀] at hb1
      exact ENNReal.ofReal_le_ofReal (by linarith [hD (x 0)])

/-- Any probability measure with finite `multiTraceEnergy β 2 U` under a quadratic coercivity
minorant `(a / 2) * s ^ 2 + C ≤ U x` (`0 < a`, `0 ≤ β`) has finite second and first moments. -/
theorem integrable_sq_and_id_of_multiTraceEnergy_lt_top {β a C : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    {U : (Fin 2 → ℝ) → ℝ} (hU_meas : Measurable U)
    (hUu : ∀ (i : Fin 2) (x : Fin 2 → ℝ), (a / 2) * (x i) ^ 2 + C ≤ U x)
    {μ : ProbabilityMeasure ℝ} (hfin : multiTraceEnergy β 2 U μ < ⊤) :
    Integrable (fun s : ℝ ↦ s ^ 2) (μ : Measure ℝ) ∧ Integrable id (μ : Measure ℝ) := by
  obtain ⟨D, hb_E, hpt⟩ := energyIntegrand_lower_of_quad_minorant hβ ha hUu
  have hI_lt : ∫⁻ x, (energyIntegrand β 2 U x - (D : EReal)).toENNReal
      ∂(Measure.pi fun _ : Fin 2 ↦ (μ : Measure ℝ)) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have heq := multiTraceEnergy_eq_lintegral_sub hU_meas μ hb_E
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot D)] at heq
    exact hfin.ne heq
  have hlin_sq : ∫⁻ s : ℝ, ENNReal.ofReal ((a / 8) * s ^ 2) ∂(μ : Measure ℝ) < ⊤ :=
    (((measurePreserving_eval (fun _ : Fin 2 ↦ (μ : Measure ℝ)) 0).lintegral_comp
      (f := fun s : ℝ ↦ ENNReal.ofReal ((a / 8) * s ^ 2)) (by fun_prop)).symm.trans_le
      (lintegral_mono hpt)).trans_lt hI_lt
  have hsq_int : Integrable (fun s : ℝ ↦ s ^ 2) (μ : Measure ℝ) := by
    have hmul_int : Integrable (fun s : ℝ ↦ (a / 8) * s ^ 2) (μ : Measure ℝ) :=
      ⟨(by fun_prop : Continuous fun s : ℝ ↦ (a / 8) * s ^ 2).aestronglyMeasurable, by
        rw [HasFiniteIntegral, show (fun s : ℝ ↦ ‖(a / 8) * s ^ 2‖ₑ) =
          fun s : ℝ ↦ ENNReal.ofReal ((a / 8) * s ^ 2) from
          funext fun s ↦ Real.eNorm_of_nonneg (by positivity)]
        exact hlin_sq⟩
    exact (hmul_int.const_mul (8 / a)).congr
      (Eventually.of_forall fun s ↦ by dsimp; field_simp [ha.ne'])
  refine ⟨hsq_int, ((integrable_const (1 : ℝ)).add hsq_int).mono' aestronglyMeasurable_id
    (Eventually.of_forall fun s ↦ ?_)⟩
  simp only [id_eq, Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_abs s, sq_nonneg (|s| - 1)]

private theorem fermionic_coord_minorant_of_or {g4 : ℝ} (hg4 : 0 < g4) (g2 β2 m : ℝ)
    (hm : m ≠ 0 ∨ β2 = 0) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, ∀ (i : Fin 2) (x : Fin 2 → ℝ),
      (a / 2) * (x i) ^ 2 + C ≤ fermionicInteraction g4 g2 β2 m a x := by
  obtain ⟨C, hC⟩ := exists_fermionicInteraction_minorant_of_or hg4 g2 β2 m hm ha
  refine ⟨C, fun i x ↦ ?_⟩
  have hc := hC (x ∘ Equiv.swap 0 i)
  rwa [show (x ∘ Equiv.swap 0 i) 0 = x i by simp,
    fermionicInteraction_perm_invariant g4 g2 β2 m a (Equiv.swap 0 i) x] at hc

private theorem multiTraceEnergy_fermionicInteraction_probShift_of_or {β g4 : ℝ} (hβ : 0 ≤ β)
    (hg4 : 0 < g4) (g2 β2 m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) {a : ℝ} (ha : 0 < a)
    {μ : ProbabilityMeasure ℝ}
    (hfin : multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ < ⊤) (t : ℝ) :
    multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) (probShift t μ) =
      multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ +
        ((-2 * a * t * (∫ s, s ∂(μ : Measure ℝ)) + a * t ^ 2 : ℝ) : EReal) := by
  let U := fermionicInteraction g4 g2 β2 m a
  have hU_meas : Measurable U := measurable_fermionicInteraction g4 g2 β2 m a
  obtain ⟨C, hUu⟩ := fermionic_coord_minorant_of_or hg4 g2 β2 m hm ha.le
  have hid : Integrable id (μ : Measure ℝ) :=
    (integrable_sq_and_id_of_multiTraceEnergy_lt_top hβ ha hU_meas hUu hfin).2
  obtain ⟨D, hb_E, _⟩ := energyIntegrand_lower_of_quad_minorant hβ ha hUu
  let μ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ (μ : Measure ℝ)
  have hdiag : μ2 (diagonalPairSet 2) = 0 := by
    by_contra hne
    exact hfin.ne (multiTraceEnergy_eq_top_of_pos_measure_diagonal (by norm_num) hU_meas μ hb_E
      hne)
  have hI_lt : ∫⁻ x, (energyIntegrand β 2 U x - (D : EReal)).toENNReal ∂μ2 < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have heq := multiTraceEnergy_eq_lintegral_sub hU_meas μ hb_E
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot D)] at heq
    exact hfin.ne heq
  let W : (Fin 2 → ℝ) → ℝ := fun x ↦ U x - permAvg 2 2 (uVdm β) x
  have hW_meas : Measurable W := hU_meas.sub (measurable_permAvg (measurable_uVdm β))
  have hae_off : ∀ᵐ x ∂μ2, x ∉ diagonalPairSet 2 := by
    rw [ae_iff, show {x : Fin 2 → ℝ | ¬x ∉ diagonalPairSet 2} = diagonalPairSet 2 by
      ext x; exact Classical.not_not]
    exact hdiag
  have hW_int : Integrable W μ2 := by
    have hWD : Integrable (fun x ↦ W x - D) μ2 :=
      ⟨(hW_meas.sub_const D).stronglyMeasurable.aestronglyMeasurable, by
        have hcongr : (fun x ↦ ‖W x - D‖ₑ) =ᵐ[μ2]
            fun x ↦ (energyIntegrand β 2 U x - (D : EReal)).toENNReal := by
          filter_upwards [hae_off] with x hx
          have hle : D ≤ W x := by
            have := hb_E x
            rwa [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff] at this
          rw [Real.eNorm_of_nonneg (sub_nonneg.mpr hle),
            energyIntegrand_of_not_mem_diagonal U hx, ← EReal.coe_sub,
            EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        rw [HasFiniteIntegral, lintegral_congr_ae hcongr]; exact hI_lt⟩
    exact (hWD.add (integrable_const D)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ x i - t
  have hT_meas : Measurable T := by fun_prop
  have hmap : Measure.pi (fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) = μ2.map T :=
    pi_probShift_eq_map t μ
  have hdiag_shift :
      Measure.pi (fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) (diagonalPairSet 2) = 0 := by
    rw [hmap, Measure.map_apply hT_meas (measurableSet_diagonalPairSet 2),
      show T ⁻¹' diagonalPairSet 2 = diagonalPairSet 2 by
        ext x; simp only [Set.mem_preimage, mem_diagonalPairSet_iff, T]
        exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, by linarith⟩,
          fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, by rw [h]⟩⟩]
    exact hdiag
  have hWT_eq : ∀ x : Fin 2 → ℝ,
      W (T x) = W x + ((-a * t) * x 0 + (-a * t) * x 1 + a * t ^ 2) := fun x ↦ by
    have hvdm : permAvg 2 2 (uVdm β) (T x) = permAvg 2 2 (uVdm β) x := by
      rw [permAvg_two_two_symm (uVdm_symm β), permAvg_two_two_symm (uVdm_symm β)]
      simp [uVdm_apply, T]
    have hU_tr := fermionicInteraction_translate g4 g2 β2 m a x (-t)
    rw [show (fun i : Fin 2 ↦ x i + -t) = T x by ext i; simp [T, sub_eq_add_neg]] at hU_tr
    dsimp [W, U]; rw [hvdm, hU_tr]; ring
  have hc : ∀ j : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ (-a * t) * x j) μ2 := fun j ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ (μ : Measure ℝ)) j).integrable_comp_of_integrable
      (hid.const_mul (-a * t))
  have hc01 : Integrable (fun x : Fin 2 → ℝ ↦ (-a * t) * x 0 + (-a * t) * x 1) μ2 :=
    (hc 0).add (hc 1)
  have hlin_int : Integrable (fun x : Fin 2 → ℝ ↦ (-a * t) * x 0 + (-a * t) * x 1 + a * t ^ 2)
      μ2 := hc01.add (integrable_const _)
  have hW_shift_int : Integrable W (Measure.pi fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) := by
    rw [hmap]
    exact (integrable_map_measure hW_meas.stronglyMeasurable.aestronglyMeasurable
      hT_meas.aemeasurable).mpr
      ((hW_int.add hlin_int).congr (Eventually.of_forall fun x ↦ (hWT_eq x).symm))
  rw [multiTraceEnergy_eq_integral_sub (probShift t μ) (Or.inr hdiag_shift) hW_shift_int,
    multiTraceEnergy_eq_integral_sub μ (Or.inr hdiag) hW_int, ← EReal.coe_add]
  congr 1
  change ∫ x, W x ∂(Measure.pi fun _ : Fin 2 ↦ (probShift t μ : Measure ℝ)) =
    (∫ x, W x ∂μ2) + (-2 * a * t * (∫ s, s ∂(μ : Measure ℝ)) + a * t ^ 2)
  rw [hmap, integral_map hT_meas.aemeasurable hW_meas.stronglyMeasurable.aestronglyMeasurable]
  simp_rw [hWT_eq]
  rw [integral_add hW_int hlin_int, integral_add hc01 (integrable_const _),
    integral_add (hc 0) (hc 1), integral_const, probReal_univ, one_smul]
  have hi_eval : ∀ j : Fin 2, ∫ x : Fin 2 → ℝ, (-a * t) * x j ∂μ2 =
      (-a * t) * ∫ s, s ∂(μ : Measure ℝ) := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ (μ : Measure ℝ)) j
    change ∫ x : Fin 2 → ℝ, ((fun s : ℝ ↦ (-a * t) * s) (Function.eval j x)) ∂μ2 = _
    rw [← integral_map hmp.measurable.aemeasurable
        (by fun_prop : Continuous fun s : ℝ ↦ (-a * t) * s).aestronglyMeasurable,
      hmp.map_eq, integral_const_mul]
  rw [hi_eval 0, hi_eval 1]; ring

/-- Exact translation energy identity for `multiTraceEnergy` of `fermionicInteraction`. -/
theorem multiTraceEnergy_fermionicInteraction_probShift {β g4 : ℝ} (hβ : 0 ≤ β) (hg4 : 0 < g4)
    (g2 β2 : ℝ) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) {μ : ProbabilityMeasure ℝ}
    (hfin : multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ < ⊤) (t : ℝ) :
    multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) (probShift t μ) =
      multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ +
        ((-2 * a * t * (∫ s, s ∂(μ : Measure ℝ)) + a * t ^ 2 : ℝ) : EReal) :=
  multiTraceEnergy_fermionicInteraction_probShift_of_or hβ hg4 g2 β2 m (Or.inl hm) ha hfin t

private theorem minimizer_mem_fermionicCandidateSet_of_or {β g4 : ℝ} (hβ : 0 ≤ β)
    (hg4 : 0 < g4) (g2 β2 m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) {a : ℝ} (ha : 0 < a)
    {μ : ProbabilityMeasure ℝ}
    (hmin : ∀ ν : ProbabilityMeasure ℝ,
      multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ ≤
        multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) ν) :
    μ ∈ fermionicCandidateSet := by
  let U := fermionicInteraction g4 g2 β2 m a
  obtain ⟨μ₀, hμ₀⟩ := exists_multiTraceEnergy_lt_top β (by norm_num : 2 ≤ 2)
    (continuous_fermionicInteraction_of_or g4 g2 β2 m a hm)
  have hfin : multiTraceEnergy β 2 U μ < ⊤ := (hmin μ₀).trans_lt hμ₀
  obtain ⟨C, hUu⟩ := fermionic_coord_minorant_of_or hg4 g2 β2 m hm ha.le
  have hid : Integrable id (μ : Measure ℝ) :=
    (integrable_sq_and_id_of_multiTraceEnergy_lt_top hβ ha
      (measurable_fermionicInteraction g4 g2 β2 m a) hUu hfin).2
  refine mem_fermionicCandidateSet_iff.mpr ⟨hid, ?_⟩
  let t : ℝ := ∫ s, s ∂(μ : Measure ℝ)
  have htr := multiTraceEnergy_fermionicInteraction_probShift_of_or hβ hg4 g2 β2 m hm ha hfin t
  obtain ⟨D, hb_E, _⟩ := energyIntegrand_lower_of_quad_minorant hβ ha hUu
  have hbot := multiTraceEnergy_ne_bot (measurable_fermionicInteraction g4 g2 β2 m a) μ hb_E
  have hE : multiTraceEnergy β 2 U μ = ((multiTraceEnergy β 2 U μ).toReal : EReal) :=
    (EReal.coe_toReal hfin.ne hbot).symm
  have hle := hmin (probShift t μ)
  rw [htr, hE, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg t))

/-- Every minimizer of `multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a)` lies in
`fermionicCandidateSet`. -/
theorem minimizer_mem_fermionicCandidateSet {β g4 : ℝ} (hβ : 0 ≤ β) (hg4 : 0 < g4)
    (g2 β2 : ℝ) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) {μ : ProbabilityMeasure ℝ}
    (hmin : ∀ ν : ProbabilityMeasure ℝ,
      multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ ≤
        multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) ν) :
    μ ∈ fermionicCandidateSet :=
  minimizer_mem_fermionicCandidateSet_of_or hβ hg4 g2 β2 m (Or.inl hm) ha hmin

end Translation

/-! ## Fourier and Polynomial Pairings and Convexity on Mean-Zero Measures -/

section PairingsAndConvexity

/-- Exact Fourier representation of the mutual pairing of `fermionicLogPart β2 m` (`m ≠ 0`). -/
theorem integral_fermionicLogPart_diff_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    (β2 : ℝ) {m : ℝ} (hm : m ≠ 0) :
    (∫ p : ℝ × ℝ, fermionicLogPart β2 m ![p.1, p.2] ∂(ν.prod ν)) +
      (∫ p : ℝ × ℝ, fermionicLogPart β2 m ![p.1, p.2] ∂(μ.prod μ)) -
      2 * (∫ p : ℝ × ℝ, fermionicLogPart β2 m ![p.1, p.2] ∂(μ.prod ν)) =
    (β2 / 2) * ∫ k in Set.Ioi (0 : ℝ),
      (Real.exp (-|m| * k) / k) * ‖charFun ν k - charFun μ k‖ ^ 2 := by
  have hpt : ∀ p : ℝ × ℝ,
      fermionicLogPart β2 m ![p.1, p.2] = (β2 / 4) * (-Real.log (m ^ 2 + (p.1 - p.2) ^ 2)) :=
    fun p ↦ by simp only [fermionicLogPart_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp_rw [hpt, integral_const_mul]
  linear_combination (β2 / 4) * (MeasureTheory.integral_neg_log_sq_add_pos_diff_eq hμ hν hm)

/-- Nonnegativity of the mutual pairing of `fermionicLogPart β2 m` when `0 ≤ β2` and `m ≠ 0`. -/
theorem integral_fermionicLogPart_diff_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) μ)
    (hν : Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ν)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) :
    0 ≤ (∫ p : ℝ × ℝ, fermionicLogPart β2 m ![p.1, p.2] ∂(ν.prod ν)) +
      (∫ p : ℝ × ℝ, fermionicLogPart β2 m ![p.1, p.2] ∂(μ.prod μ)) -
      2 * (∫ p : ℝ × ℝ, fermionicLogPart β2 m ![p.1, p.2] ∂(μ.prod ν)) := by
  rw [integral_fermionicLogPart_diff_eq hμ hν β2 hm]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun k hk ↦ by
    have hk0 : 0 < k := hk; positivity)

private theorem integrable_pow_le_four {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) ρ) {n : ℕ} (hn : n ≤ 4) :
    Integrable (fun x : ℝ ↦ x ^ n) ρ := by
  refine ((integrable_const (1 : ℝ)).add h4).mono'
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_total |x| 1 with hx1 | hx1
  · linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := n), sq_nonneg (x ^ 2)]
  · linarith [pow_le_pow_right₀ hx1 hn,
      show |x| ^ 4 = x ^ 4 by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring]

private theorem integrable_log_of_pow_four {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h4 : Integrable (fun x : ℝ ↦ x ^ 4) ρ) :
    Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ := by
  refine (integrable_pow_le_four h4 (by omega : 2 ≤ 4)).mono'
    (Continuous.log (by fun_prop) fun x ↦ by positivity).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg x]))]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]

private theorem integrable_and_integral_fermionicPolPart_prod {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h₁ : Integrable (fun x : ℝ ↦ x ^ 4) ρ₁)
    (h₂ : Integrable (fun x : ℝ ↦ x ^ 4) ρ₂) (g4 g2 m a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ fermionicPolPart g4 g2 m a ![p.1, p.2]) (ρ₁.prod ρ₂) ∧
      ∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2] ∂(ρ₁.prod ρ₂) =
        (2 * g4 * m ^ 4 + 2 * g2 * m ^ 2) +
          2 * g4 * ((∫ x, x ^ 4 ∂ρ₁) + (∫ y, y ^ 4 ∂ρ₂)) +
          (4 * g4 * m ^ 2 + 2 * g2) * ((∫ x, x ^ 2 ∂ρ₁) + (∫ y, y ^ 2 ∂ρ₂)) +
          12 * g4 * (∫ x, x ^ 2 ∂ρ₁) * (∫ y, y ^ 2 ∂ρ₂) -
          8 * g4 * ((∫ x, x ^ 3 ∂ρ₁) * (∫ y, y ∂ρ₂) + (∫ x, x ∂ρ₁) * (∫ y, y ^ 3 ∂ρ₂)) +
          (-8 * g4 * m ^ 2 - 4 * g2 + a) * (∫ x, x ∂ρ₁) * (∫ y, y ∂ρ₂) := by
  let coeff : Fin 5 × Fin 5 → ℝ
    | (0, 0) => 2 * g4 * m ^ 4 + 2 * g2 * m ^ 2
    | (4, 0) | (0, 4) => 2 * g4
    | (2, 0) | (0, 2) => 4 * g4 * m ^ 2 + 2 * g2
    | (2, 2) => 12 * g4
    | (3, 1) | (1, 3) => -8 * g4
    | (1, 1) => -8 * g4 * m ^ 2 - 4 * g2 + a
    | _ => 0
  let term : Fin 5 × Fin 5 → ℝ × ℝ → ℝ := fun ij p ↦
    (coeff ij * p.1 ^ (ij.1 : ℕ)) * p.2 ^ (ij.2 : ℕ)
  have hexp : (fun p : ℝ × ℝ ↦ fermionicPolPart g4 g2 m a ![p.1, p.2]) =
      fun p : ℝ × ℝ ↦ ∑ ij : Fin 5 × Fin 5, term ij p := by
    ext p
    simp only [Fintype.sum_prod_type, Fin.sum_univ_five, fermionicPolPart_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, term, coeff, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
    ring
  have hterm_int : ∀ ij : Fin 5 × Fin 5, Integrable (term ij) (ρ₁.prod ρ₂) := fun ij ↦
    ((integrable_pow_le_four h₁ (by omega : (ij.1 : ℕ) ≤ 4)).const_mul (coeff ij)).mul_prod
      (integrable_pow_le_four h₂ (by omega : (ij.2 : ℕ) ≤ 4))
  rw [hexp]
  refine ⟨integrable_finsetSum _ fun ij _ ↦ hterm_int ij, ?_⟩
  rw [integral_finsetSum _ fun ij _ ↦ hterm_int ij]
  have hterm_eval : ∀ ij : Fin 5 × Fin 5, ∫ p : ℝ × ℝ, term ij p ∂(ρ₁.prod ρ₂) =
      coeff ij * (∫ x, x ^ (ij.1 : ℕ) ∂ρ₁) * (∫ y, y ^ (ij.2 : ℕ) ∂ρ₂) := fun ij ↦ by
    dsimp only [term]
    rw [integral_prod_mul (fun x : ℝ ↦ coeff ij * x ^ (ij.1 : ℕ))
      (fun y : ℝ ↦ y ^ (ij.2 : ℕ)), integral_const_mul]
  simp_rw [hterm_eval]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, coeff, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, pow_zero, pow_one, integral_const, probReal_univ, one_smul]
  ring

/-- Exact polynomial mutual-pairing identity for `fermionicPolPart` under finite fourth moments. -/
theorem integral_fermionicPolPart_diff_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x ^ 4) μ)
    (hν : Integrable (fun x : ℝ ↦ x ^ 4) ν) (g4 g2 m a : ℝ) :
    (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2] ∂(ν.prod ν)) +
      (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2] ∂(μ.prod μ)) -
      2 * (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2] ∂(μ.prod ν)) =
    12 * g4 * ((∫ x : ℝ, x ^ 2 ∂ν) - (∫ x : ℝ, x ^ 2 ∂μ)) ^ 2 -
      16 * g4 * ((∫ x : ℝ, x ^ 3 ∂ν) - (∫ x : ℝ, x ^ 3 ∂μ)) *
        ((∫ x : ℝ, x ∂ν) - (∫ x : ℝ, x ∂μ)) +
      (-4 * g2 - 8 * m ^ 2 * g4 + a) * ((∫ x : ℝ, x ∂ν) - (∫ x : ℝ, x ∂μ)) ^ 2 := by
  rw [(integrable_and_integral_fermionicPolPart_prod hν hν g4 g2 m a).2,
    (integrable_and_integral_fermionicPolPart_prod hμ hμ g4 g2 m a).2,
    (integrable_and_integral_fermionicPolPart_prod hμ hν g4 g2 m a).2]
  ring

/-- Polynomial mutual-pairing identity for the literal `(a / 2) * x_0 * x_1` variant. -/
theorem integral_fermionicPolPart_sourceLit_diff_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x ^ 4) μ)
    (hν : Integrable (fun x : ℝ ↦ x ^ 4) ν) (g4 g2 m a : ℝ) :
    (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m (a / 2) ![p.1, p.2] ∂(ν.prod ν)) +
      (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m (a / 2) ![p.1, p.2] ∂(μ.prod μ)) -
      2 * (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m (a / 2) ![p.1, p.2] ∂(μ.prod ν)) =
    12 * g4 * ((∫ x : ℝ, x ^ 2 ∂ν) - (∫ x : ℝ, x ^ 2 ∂μ)) ^ 2 -
      16 * g4 * ((∫ x : ℝ, x ^ 3 ∂ν) - (∫ x : ℝ, x ^ 3 ∂μ)) *
        ((∫ x : ℝ, x ∂ν) - (∫ x : ℝ, x ∂μ)) +
      (-4 * g2 - 8 * m ^ 2 * g4 + a / 2) * ((∫ x : ℝ, x ∂ν) - (∫ x : ℝ, x ∂μ)) ^ 2 :=
  integral_fermionicPolPart_diff_eq hμ hν g4 g2 m (a / 2)

private theorem convexOn_of_symm_pair_diff_nonneg {K : (Fin 2 → ℝ) → ℝ}
    (hK_symm : ∀ x y : ℝ, K ![y, x] = K ![x, y]) {μ ν : ProbabilityMeasure ℝ}
    (hmm : Integrable (fun p : ℝ × ℝ ↦ K ![p.1, p.2]) ((μ : Measure ℝ).prod (μ : Measure ℝ)))
    (hnn : Integrable (fun p : ℝ × ℝ ↦ K ![p.1, p.2]) ((ν : Measure ℝ).prod (ν : Measure ℝ)))
    (hmn : Integrable (fun p : ℝ × ℝ ↦ K ![p.1, p.2]) ((μ : Measure ℝ).prod (ν : Measure ℝ)))
    (hdiff : 0 ≤ (∫ p : ℝ × ℝ, K ![p.1, p.2] ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) +
      (∫ p : ℝ × ℝ, K ![p.1, p.2] ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) -
      2 * (∫ p : ℝ × ℝ, K ![p.1, p.2] ∂((μ : Measure ℝ).prod (ν : Measure ℝ)))) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ ∫ x : Fin 2 → ℝ, K x
        ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ))) := by
  let Kp : ℝ × ℝ → ℝ := fun p ↦ K ![p.1, p.2]
  have hnm : Integrable Kp ((ν : Measure ℝ).prod (μ : Measure ℝ)) :=
    hmn.swap.congr (Eventually.of_forall fun p ↦ hK_symm p.1 p.2)
  have h_nm_eq : ∫ p, Kp p ∂((ν : Measure ℝ).prod (μ : Measure ℝ)) =
      ∫ p, Kp p ∂((μ : Measure ℝ).prod (ν : Measure ℝ)) := by
    have hasm : AEStronglyMeasurable Kp (((μ : Measure ℝ).prod (ν : Measure ℝ)).map Prod.swap) := by
      rw [Measure.prod_swap]; exact hnm.aestronglyMeasurable
    rw [← Measure.prod_swap, integral_map measurable_swap.aemeasurable hasm]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ hK_symm p.1 p.2)
  let Imm : ℝ := ∫ p, Kp p ∂((μ : Measure ℝ).prod (μ : Measure ℝ))
  let Inn : ℝ := ∫ p, Kp p ∂((ν : Measure ℝ).prod (ν : Measure ℝ))
  let Imn : ℝ := ∫ p, Kp p ∂((μ : Measure ℝ).prod (ν : Measure ℝ))
  have hquad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ x : Fin 2 → ℝ, K x ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ)) =
        (Inn + Imm - 2 * Imn) * t ^ 2 + 2 * (Imn - Imm) * t + Imm := fun t ht ↦ by
    have hmp := measurePreserving_finTwoToProd (probMix μ ν t : Measure ℝ)
    have hprod_eq : (probMix μ ν t : Measure ℝ).prod (probMix μ ν t : Measure ℝ) =
        (ENNReal.ofReal (1 - t) * ENNReal.ofReal (1 - t)) •
            ((μ : Measure ℝ).prod (μ : Measure ℝ)) +
          (ENNReal.ofReal (1 - t) * ENNReal.ofReal t) • ((μ : Measure ℝ).prod (ν : Measure ℝ)) +
          ((ENNReal.ofReal t * ENNReal.ofReal (1 - t)) • ((ν : Measure ℝ).prod (μ : Measure ℝ)) +
            (ENNReal.ofReal t * ENNReal.ofReal t) • ((ν : Measure ℝ).prod (ν : Measure ℝ))) := by
      rw [probMix_toMeasure_of_mem μ ν ht]
      simp_rw [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
        Measure.prod_smul_right, smul_smul]
    have htop : ∀ u v : ℝ, ENNReal.ofReal u * ENNReal.ofReal v ≠ ⊤ := fun _ _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have s_mm := hmm.smul_measure (htop (1 - t) (1 - t))
    have s_mn := hmn.smul_measure (htop (1 - t) t)
    have s_nm := hnm.smul_measure (htop t (1 - t))
    have s_nn := hnn.smul_measure (htop t t)
    have hasm : AEStronglyMeasurable Kp
        ((Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ)).map
          (fun x : Fin 2 → ℝ ↦ (x 0, x 1))) := by
      rw [hmp.map_eq, hprod_eq]
      exact ((s_mm.add_measure s_mn).add_measure (s_nm.add_measure s_nn)).aestronglyMeasurable
    calc ∫ x : Fin 2 → ℝ, K x ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ))
        = ∫ x : Fin 2 → ℝ, Kp (x 0, x 1)
            ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ)) := by
          rw [show K = fun x : Fin 2 → ℝ ↦ Kp (x 0, x 1) by
            ext x; dsimp [Kp]; congr 1; ext i; fin_cases i <;> rfl]
      _ = ∫ p, Kp p ∂((probMix μ ν t : Measure ℝ).prod (probMix μ ν t : Measure ℝ)) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hasm]
      _ = (Inn + Imm - 2 * Imn) * t ^ 2 + 2 * (Imn - Imm) * t + Imm := by
          rw [hprod_eq, integral_add_measure (s_mm.add_measure s_mn) (s_nm.add_measure s_nn),
            integral_add_measure s_mm s_mn, integral_add_measure s_nm s_nn,
            integral_smul_measure, integral_smul_measure, integral_smul_measure,
            integral_smul_measure]
          simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
            ENNReal.toReal_ofReal ht.1, h_nm_eq, smul_eq_mul]
          dsimp [Imm, Inn, Imn]; ring
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  have hcomb : w₁ • t₁ + w₂ • t₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) ht₁ ht₂ hw₁ hw₂ hw
  simp only [smul_eq_mul] at hcomb ⊢
  rw [hquad t₁ ht₁, hquad t₂ ht₂, hquad (w₁ * t₁ + w₂ * t₂) hcomb]
  have hid : w₁ * ((Inn + Imm - 2 * Imn) * t₁ ^ 2 + 2 * (Imn - Imm) * t₁ + Imm) +
      w₂ * ((Inn + Imm - 2 * Imn) * t₂ ^ 2 + 2 * (Imn - Imm) * t₂ + Imm) -
      ((Inn + Imm - 2 * Imn) * (w₁ * t₁ + w₂ * t₂) ^ 2 +
        2 * (Imn - Imm) * (w₁ * t₁ + w₂ * t₂) + Imm) =
      (Inn + Imm - 2 * Imn) * w₁ * w₂ * (t₁ - t₂) ^ 2 := by
    rw [show w₂ = 1 - w₁ by linarith]; ring
  linarith [mul_nonneg (mul_nonneg (mul_nonneg hdiff hw₁) hw₂) (sq_nonneg (t₁ - t₂))]

private theorem convexOn_integral_fermionicInteraction_of_or {g4 : ℝ} (hg4 : 0 ≤ g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) (m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) (a : ℝ)
    {μ ν : ProbabilityMeasure ℝ} (hμ_can : μ ∈ fermionicCandidateSet)
    (hν_can : ν ∈ fermionicCandidateSet)
    (hμ4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ))
    (hν4 : Integrable (fun x : ℝ ↦ x ^ 4) (ν : Measure ℝ)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ ∫ x : Fin 2 → ℝ, fermionicInteraction g4 g2 β2 m a x
        ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ))) := by
  have hp_mm := (integrable_and_integral_fermionicPolPart_prod hμ4 hμ4 g4 g2 m a).1
  have hp_nn := (integrable_and_integral_fermionicPolPart_prod hν4 hν4 g4 g2 m a).1
  have hp_mn := (integrable_and_integral_fermionicPolPart_prod hμ4 hν4 g4 g2 m a).1
  have hpol_diff : 0 ≤ (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2]
        ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) +
      (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2]
        ∂((μ : Measure ℝ).prod (μ : Measure ℝ))) -
      2 * (∫ p : ℝ × ℝ, fermionicPolPart g4 g2 m a ![p.1, p.2]
        ∂((μ : Measure ℝ).prod (ν : Measure ℝ))) := by
    rw [integral_fermionicPolPart_diff_eq hμ4 hν4 g4 g2 m a,
      (mem_fermionicCandidateSet_iff.mp hμ_can).2, (mem_fermionicCandidateSet_iff.mp hν_can).2]
    simp only [sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]; positivity
  rcases hm with hm | rfl
  · have hμ_log := integrable_log_of_pow_four hμ4
    have hν_log := integrable_log_of_pow_four hν4
    have hl_int : ∀ (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
        Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₁ →
        Integrable (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ₂ →
        Integrable (fun p : ℝ × ℝ ↦ fermionicLogPart β2 m ![p.1, p.2]) (ρ₁.prod ρ₂) :=
      fun _ _ _ _ h1 h2 ↦
        ((MeasureTheory.integrable_log_sq_add_pos_prod h1 h2 hm).const_mul (-(β2 / 4))).congr
          (Eventually.of_forall fun p ↦ by simp [fermionicLogPart_apply])
    have hl_mm := hl_int _ _ hμ_log hμ_log
    have hl_nn := hl_int _ _ hν_log hν_log
    have hl_mn := hl_int _ _ hμ_log hν_log
    have hadd : (fun p : ℝ × ℝ ↦ fermionicInteraction g4 g2 β2 m a ![p.1, p.2]) =
        fun p : ℝ × ℝ ↦ fermionicPolPart g4 g2 m a ![p.1, p.2] +
          fermionicLogPart β2 m ![p.1, p.2] :=
      funext fun p ↦ fermionicInteraction_eq_add g4 g2 β2 m a ![p.1, p.2]
    refine convexOn_of_symm_pair_diff_nonneg
      (fun x y ↦ by
        simpa using fermionicInteraction_perm_invariant g4 g2 β2 m a (Equiv.swap 0 1) ![x, y])
      (hadd ▸ hp_mm.add hl_mm) (hadd ▸ hp_nn.add hl_nn) (hadd ▸ hp_mn.add hl_mn) ?_
    simp_rw [hadd]
    rw [integral_add hp_nn hl_nn, integral_add hp_mm hl_mm, integral_add hp_mn hl_mn]
    linarith [integral_fermionicLogPart_diff_nonneg hμ_log hν_log hβ2 hm]
  · rw [← fermionicPolPart_eq_fermionicInteraction_zero]
    exact convexOn_of_symm_pair_diff_nonneg
      (fun x y ↦ by
        simp only [fermionicPolPart_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      hp_mm hp_nn hp_mn hpol_diff

/-- Convexity of `t ↦ ∫ fermionicInteraction d((probMix μ ν t)^{⊗ 2})` on `[0, 1]` for mean-zero
probability measures `μ, ν ∈ fermionicCandidateSet` with finite fourth moments. -/
theorem convexOn_integral_fermionicInteraction {g4 : ℝ} (hg4 : 0 ≤ g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) (a : ℝ)
    {μ ν : ProbabilityMeasure ℝ} (hμ_can : μ ∈ fermionicCandidateSet)
    (hν_can : ν ∈ fermionicCandidateSet)
    (hμ4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ))
    (hν4 : Integrable (fun x : ℝ ↦ x ^ 4) (ν : Measure ℝ)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ ∫ x : Fin 2 → ℝ, fermionicInteraction g4 g2 β2 m a x
        ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ))) :=
  convexOn_integral_fermionicInteraction_of_or hg4 g2 hβ2 m (Or.inl hm) a hμ_can hν_can hμ4 hν4

/-- Product-measure (`μ × ν`) spelling of `convexOn_integral_fermionicInteraction`. -/
theorem convexOn_integral_prod_fermionicInteraction {g4 : ℝ} (hg4 : 0 ≤ g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) (a : ℝ)
    {μ ν : ProbabilityMeasure ℝ} (hμ_can : μ ∈ fermionicCandidateSet)
    (hν_can : ν ∈ fermionicCandidateSet)
    (hμ4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ))
    (hν4 : Integrable (fun x : ℝ ↦ x ^ 4) (ν : Measure ℝ)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t ↦ ∫ p : ℝ × ℝ, fermionicInteraction g4 g2 β2 m a ![p.1, p.2]
        ∂((probMix μ ν t : Measure ℝ).prod (probMix μ ν t : Measure ℝ))) := by
  refine (convexOn_integral_fermionicInteraction hg4 g2 hβ2 hm a hμ_can hν_can hμ4 hν4).congr
    fun t _ ↦ ?_
  have hmp := measurePreserving_finTwoToProd (probMix μ ν t : Measure ℝ)
  let Kp : ℝ × ℝ → ℝ := fun p ↦ fermionicInteraction g4 g2 β2 m a ![p.1, p.2]
  have hKp_meas : Measurable Kp := (measurable_fermionicInteraction g4 g2 β2 m a).comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd])
  change ∫ x : Fin 2 → ℝ, fermionicInteraction g4 g2 β2 m a x
      ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν t : Measure ℝ)) =
    ∫ p : ℝ × ℝ, Kp p ∂((probMix μ ν t : Measure ℝ).prod (probMix μ ν t : Measure ℝ))
  rw [show fermionicInteraction g4 g2 β2 m a = fun x : Fin 2 → ℝ ↦ Kp (x 0, x 1) by
      ext x; dsimp [Kp]; congr 1; ext i; fin_cases i <;> rfl,
    ← integral_map hmp.measurable.aemeasurable hKp_meas.stronglyMeasurable.aestronglyMeasurable,
    hmp.map_eq]

private theorem integrable_pow_four_of_integrable_fermionicInteraction_of_or {g4 : ℝ}
    (hg4 : 0 < g4) (g2 β2 m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) (a : ℝ)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hU : Integrable (fermionicInteraction g4 g2 β2 m a) (Measure.pi fun _ : Fin 2 ↦ ρ)) :
    Integrable (fun x : ℝ ↦ x ^ 4) ρ := by
  have hmp := measurePreserving_finTwoToProd ρ
  let Kp : ℝ × ℝ → ℝ := fun p ↦ fermionicInteraction g4 g2 β2 m a ![p.1, p.2]
  have hKp_meas : Measurable Kp := (measurable_fermionicInteraction g4 g2 β2 m a).comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact measurable_fst; exact measurable_snd])
  have hcomp : (Kp ∘ fun x : Fin 2 → ℝ ↦ (x 0, x 1)) = fermionicInteraction g4 g2 β2 m a := by
    ext x; dsimp [Kp]; congr 1; ext i; fin_cases i <;> rfl
  have hKp_int : Integrable Kp (ρ.prod ρ) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hKp_meas.stronglyMeasurable.aestronglyMeasurable
      hmp.measurable.aemeasurable).mpr (hcomp.symm ▸ hU)
  obtain ⟨y₀, hy₀⟩ := hKp_int.prod_left_ae.exists
  let B : ℝ := |4 * g4 * m ^ 2 + 2 * g2| + |β2| / 4 + |a * y₀|
  let D : ℝ := (|β2| / 4) * (|Real.log (m ^ 2)| + m ^ 2) + |a * y₀| + |a * y₀ ^ 2| +
    |2 * g4 * m ^ 4 + 2 * g2 * m ^ 2| + B ^ 2 / (4 * g4)
  refine ((hy₀.norm.const_mul (8 / g4)).add (integrable_const ((8 / g4) * D + 8 * y₀ ^ 4))).mono'
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  let r : ℝ := x - y₀
  have hr_ge : g4 * r ^ 4 - D ≤ Kp (x, y₀) := by
    have hay : -|a * y₀| * (r ^ 2 + 1) - |a * y₀ ^ 2| ≤ a * x * y₀ := by
      rw [show a * x * y₀ = a * y₀ * r + a * y₀ ^ 2 by dsimp [r]; ring]
      have h1 : -(|a * y₀| * |r|) ≤ a * y₀ * r := by simpa [abs_mul] using neg_abs_le (a * y₀ * r)
      nlinarith [sq_abs r, sq_nonneg (|r| - 1), abs_nonneg (a * y₀), neg_le_abs (a * y₀ ^ 2)]
    have hB : -B * r ^ 2 ≤
        (4 * g4 * m ^ 2 + 2 * g2) * r ^ 2 - (|β2| / 4) * r ^ 2 - |a * y₀| * r ^ 2 := by
      dsimp [B]; nlinarith [neg_le_abs (4 * g4 * m ^ 2 + 2 * g2), sq_nonneg r]
    have hsq : -(B ^ 2 / (4 * g4)) ≤ g4 * r ^ 4 - B * r ^ 2 := by
      have hexp : g4 * (r ^ 2 - B / (2 * g4)) ^ 2 = g4 * r ^ 4 - B * r ^ 2 + B ^ 2 / (4 * g4) := by
        field_simp [hg4.ne']; ring
      linarith [mul_nonneg hg4.le (sq_nonneg (r ^ 2 - B / (2 * g4)))]
    have hKp : Kp (x, y₀) = 2 * g4 * m ^ 4 + 2 * g2 * m ^ 2 +
        (4 * g4 * m ^ 2 + 2 * g2) * r ^ 2 + 2 * g4 * r ^ 4 -
        (β2 / 4) * Real.log (m ^ 2 + r ^ 2) + a * x * y₀ := by
      dsimp [Kp, r]
      simp only [fermionicInteraction_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hKp]; dsimp [D]
    nlinarith [log_sq_add_lower_linear_of_or hm r, neg_le_abs (2 * g4 * m ^ 4 + 2 * g2 * m ^ 2)]
  have hx4 : x ^ 4 ≤ 8 * r ^ 4 + 8 * y₀ ^ 4 := by
    rw [show x = r + y₀ by dsimp [r]; ring]
    nlinarith [sq_nonneg (r - y₀), sq_nonneg (r ^ 2 - y₀ ^ 2),
      sq_nonneg ((r + y₀) ^ 2 - 2 * (r ^ 2 + y₀ ^ 2))]
  have hnorm : Kp (x, y₀) ≤ ‖Kp (x, y₀)‖ := le_abs_self _
  have hdiv := (le_div_iff₀ hg4).mpr (by linarith : (8 * r ^ 4) * g4 ≤ 8 * ‖Kp (x, y₀)‖ + 8 * D)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x ^ 4)]
  linarith [show (8 * ‖Kp (x, y₀)‖ + 8 * D) / g4 = (8 / g4) * ‖Kp (x, y₀)‖ + (8 / g4) * D by ring]

end PairingsAndConvexity

/-! ## Equilibrium Instantiation, Massless Reduction, and Non-Vacuity Witness -/

section Instantiation

private def castInteractionAssumptions {β : ℝ} {k : ℕ} {U₁ U₂ : (Fin k → ℝ) → ℝ} (hU : U₁ = U₂)
    (A : MultiTraceInteractionAssumptions β k U₁) : MultiTraceInteractionAssumptions β k U₂ :=
  hU ▸ A

private theorem castInteractionAssumptions_u {β : ℝ} {k : ℕ} {U₁ U₂ : (Fin k → ℝ) → ℝ}
    (hU : U₁ = U₂) (A : MultiTraceInteractionAssumptions β k U₁) :
    (castInteractionAssumptions hU A).u = A.u := by
  subst hU; rfl

private def fermionicInteractionAssumptionsOfOr {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) (m : ℝ) (hm : m ≠ 0 ∨ β2 = 0) {a : ℝ} (ha : 0 < a) :
    MultiTraceInteractionAssumptions β 2 (fermionicInteraction g4 g2 β2 m a) :=
  { β_pos := hβ
    k_ge_two := by norm_num
    continuous_U := continuous_fermionicInteraction_of_or g4 g2 β2 m a hm
    perm_invariant := fermionicInteraction_perm_invariant g4 g2 β2 m a
    u := fun x ↦ (a / 2) * x ^ 2 +
      (exists_fermionicInteraction_minorant_of_or hg4 g2 β2 m hm ha.le).choose
    continuous_u := by fun_prop
    U_ge_u := fun i x ↦ by
      have h0 : (x ∘ Equiv.swap ⟨0, by norm_num⟩ i) ⟨0, by norm_num⟩ = x i := by simp
      have hperm :=
        fermionicInteraction_perm_invariant g4 g2 β2 m a (Equiv.swap ⟨0, by norm_num⟩ i) x
      rw [← hperm]
      simpa [h0] using
        (exists_fermionicInteraction_minorant_of_or hg4 g2 β2 m hm ha.le).choose_spec
          (x ∘ Equiv.swap ⟨0, by norm_num⟩ i)
    tendsto_u_sub_log := tendsto_quad_sub_log_cocompact ha β
      (exists_fermionicInteraction_minorant_of_or hg4 g2 β2 m hm ha.le).choose
    candidateSet := fermionicCandidateSet
    minimizer_mem_candidateSet :=
      fun _ hmin ↦ minimizer_mem_fermionicCandidateSet_of_or hβ.le hg4 g2 β2 m hm ha hmin
    convex_integral_U := fun μ hμ_can ν hν_can _ _ hU_mix ↦ by
      have h0 := hU_mix 0 ⟨le_rfl, zero_le_one⟩; rw [probMix_zero] at h0
      have h1 := hU_mix 1 ⟨zero_le_one, le_rfl⟩; rw [probMix_one] at h1
      exact convexOn_integral_fermionicInteraction_of_or hg4.le g2 hβ2 m hm a hμ_can hν_can
        (integrable_pow_four_of_integrable_fermionicInteraction_of_or hg4 g2 β2 m hm a h0)
        (integrable_pow_four_of_integrable_fermionicInteraction_of_or hg4 g2 β2 m hm a h1) }

/-- Instantiation of `MultiTraceInteractionAssumptions` for `fermionicInteraction g4 g2 β2 m a`. -/
def fermionicInteractionAssumptions {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    MultiTraceInteractionAssumptions β 2 (fermionicInteraction g4 g2 β2 m a) :=
  fermionicInteractionAssumptionsOfOr hβ hg4 g2 hβ2 m (Or.inl hm) ha

/-- Existence, uniqueness, compact support, finite energy, and mean-zero property of the
equilibrium measure for `fermionicInteraction g4 g2 β2 m a`. -/
theorem fermionic_equilibrium_measure_exists_unique {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∃! μ_E : ProbabilityMeasure ℝ,
      ∀ ν : ProbabilityMeasure ℝ,
        multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ_E ≤
          multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) ν) ∧
    ∀ μ_E : ProbabilityMeasure ℝ,
      (∀ ν : ProbabilityMeasure ℝ,
        multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ_E ≤
          multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) ν) →
        IsCompact (μ_E : Measure ℝ).support ∧
          multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 m a) μ_E < ⊤ ∧
          μ_E ∈ fermionicCandidateSet := by
  rcases equilibrium_measure_exists_unique (fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha)
    with ⟨hex, hprops⟩
  exact ⟨hex, fun μ_E hmin ↦ ⟨(hprops μ_E hmin).1, (hprops μ_E hmin).2,
    minimizer_mem_fermionicCandidateSet hβ.le hg4 g2 β2 hm ha hmin⟩⟩

/-- Instantiation of `MultiTraceInteractionAssumptions` for `fermionicInteractionSourceLit`. -/
def fermionicInteractionSourceLitAssumptions {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    MultiTraceInteractionAssumptions β 2 (fermionicInteractionSourceLit g4 g2 β2 m a) :=
  castInteractionAssumptions
    (fermionicInteractionSourceLit_eq_fermionicInteraction g4 g2 β2 m a).symm
    (fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm (half_pos ha))

/-- Instantiation of `MultiTraceInteractionAssumptions` for `fermionicPolPart g4 g2 m a`. -/
def fermionicPolPartAssumptions {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 m : ℝ)
    {a : ℝ} (ha : 0 < a) :
    MultiTraceInteractionAssumptions β 2 (fermionicPolPart g4 g2 m a) :=
  castInteractionAssumptions
    (fermionicPolPart_eq_fermionicInteraction_zero g4 g2 m a).symm
    (fermionicInteractionAssumptionsOfOr hβ hg4 g2 le_rfl m (Or.inr rfl) ha)

/-- At `m = 0`, absorbing `-(β2 / 4) * log ((x_0 - x_1)^2)` into `uVdm (β + β2)` identifies the
energy integrand with that of `fermionicPolPart g4 g2 0 a` at Dyson parameter `β + β2`. -/
theorem energyIntegrand_fermionicInteraction_zero_mass (β g4 g2 β2 a : ℝ) :
    energyIntegrand β 2 (fermionicInteraction g4 g2 β2 0 a) =
      energyIntegrand (β + β2) 2 (fermionicPolPart g4 g2 0 a) := by
  ext x
  by_cases hx : x ∈ diagonalPairSet 2
  · rw [energyIntegrand_of_mem_diagonal (by norm_num) _ hx,
      energyIntegrand_of_mem_diagonal (by norm_num) _ hx]
  · rw [energyIntegrand_of_not_mem_diagonal _ hx, energyIntegrand_of_not_mem_diagonal _ hx,
      permAvg_two_two_symm (uVdm_symm β), permAvg_two_two_symm (uVdm_symm (β + β2))]
    congr 1
    simp only [fermionicInteraction_apply, fermionicPolPart_apply, uVdm_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring

/-- At `m = 0`, `multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 0 a)` equals
`multiTraceEnergy (β + β2) 2 (fermionicPolPart g4 g2 0 a)`. -/
theorem multiTraceEnergy_fermionicInteraction_zero_mass (β g4 g2 β2 a : ℝ)
    (μ : ProbabilityMeasure ℝ) :
    multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 0 a) μ =
      multiTraceEnergy (β + β2) 2 (fermionicPolPart g4 g2 0 a) μ := by
  simp only [multiTraceEnergy_apply, energyIntegrand_fermionicInteraction_zero_mass]

/-- Massless `m = 0` equilibrium assumptions at effective Dyson exponent `β + β2 > 0`. -/
def fermionicMasslessPolPartAssumptions {β β2 g4 : ℝ} (hβ : 0 < β + β2) (hg4 : 0 < g4)
    (g2 : ℝ) {a : ℝ} (ha : 0 < a) :
    MultiTraceInteractionAssumptions (β + β2) 2 (fermionicPolPart g4 g2 0 a) :=
  fermionicPolPartAssumptions hβ hg4 g2 0 ha

/-- Existence and uniqueness of the equilibrium measure for the massless `m = 0` fermionic
interaction whenever `0 < β + β2`, `0 < g4`, and `0 < a`. -/
theorem fermionic_massless_equilibrium_measure_exists_unique {β β2 g4 : ℝ} (hβ : 0 < β + β2)
    (hg4 : 0 < g4) (g2 : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃! μ_E : ProbabilityMeasure ℝ,
      ∀ ν : ProbabilityMeasure ℝ,
        multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 0 a) μ_E ≤
          multiTraceEnergy β 2 (fermionicInteraction g4 g2 β2 0 a) ν := by
  simp_rw [multiTraceEnergy_fermionicInteraction_zero_mass]
  exact (equilibrium_measure_exists_unique
    (fermionicMasslessPolPartAssumptions hβ hg4 g2 ha)).1

/-- Concrete non-vacuity witness at `β = 2`, `g4 = 1`, `g2 = -1`, `β2 = 2`, `m = 1`, `a = 1`. -/
theorem fermionicInteractionAssumptions_witness :
    let hA := fermionicInteractionAssumptions (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1) (-1) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 1)
    let μ_E := equilibriumMeasure hA
    IsCompact (μ_E : Measure ℝ).support ∧
      multiTraceEnergy 2 2 (fermionicInteraction 1 (-1) 2 1 1) μ_E < ⊤ ∧
      μ_E ∈ fermionicCandidateSet ∧
      ∀ ν : ProbabilityMeasure ℝ,
        multiTraceEnergy 2 2 (fermionicInteraction 1 (-1) 2 1 1) μ_E ≤
          multiTraceEnergy 2 2 (fermionicInteraction 1 (-1) 2 1 1) ν := by
  intro hA μ_E
  exact ⟨isCompact_support_equilibriumMeasure hA,
    multiTraceEnergy_equilibriumMeasure_lt_top hA,
    minimizer_mem_fermionicCandidateSet (by norm_num) (by norm_num) (-1) 2 (by norm_num)
      (by norm_num) (equilibriumMeasure_spec hA),
    equilibriumMeasure_spec hA⟩

/-- Explicit quadratic formula `(a / 2) * x ^ 2 + C` for the coercivity minorant `.u` bundled
in `fermionicInteractionAssumptions`. -/
theorem fermionicInteractionAssumptions_u_eq {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ x : ℝ,
      (fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha).u x = (a / 2) * x ^ 2 + C :=
  ⟨_, fun _ ↦ rfl⟩

/-- Explicit quadratic formula `(a / 4) * x ^ 2 + C` for the coercivity minorant `.u` bundled
in `fermionicInteractionSourceLitAssumptions`. -/
theorem fermionicInteractionSourceLitAssumptions_u_eq {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4)
    (g2 : ℝ) {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ x : ℝ,
      (fermionicInteractionSourceLitAssumptions hβ hg4 g2 hβ2 hm ha).u x =
        (a / 4) * x ^ 2 + C := by
  refine ⟨(exists_fermionicInteraction_minorant_of_or hg4 g2 β2 m (Or.inl hm)
    (half_pos ha).le).choose, fun x ↦ ?_⟩
  rw [fermionicInteractionSourceLitAssumptions, castInteractionAssumptions_u]
  change ((a / 2) / 2) * x ^ 2 + _ = (a / 4) * x ^ 2 + _
  ring

/-- Explicit quadratic formula `(a / 2) * x ^ 2 + C` for the coercivity minorant `.u` bundled
in `fermionicPolPartAssumptions`. -/
theorem fermionicPolPartAssumptions_u_eq {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 m : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ x : ℝ,
      (fermionicPolPartAssumptions hβ hg4 g2 m ha).u x = (a / 2) * x ^ 2 + C := by
  refine ⟨(exists_fermionicInteraction_minorant_of_or hg4 g2 0 m (Or.inr rfl) ha.le).choose,
    fun x ↦ ?_⟩
  rw [fermionicPolPartAssumptions, castInteractionAssumptions_u]
  rfl

/-- Explicit quadratic formula `(a / 2) * x ^ 2 + C` for the coercivity minorant `.u` bundled
in `fermionicMasslessPolPartAssumptions`. -/
theorem fermionicMasslessPolPartAssumptions_u_eq {β β2 g4 : ℝ} (hβ : 0 < β + β2) (hg4 : 0 < g4)
    (g2 : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ x : ℝ,
      (fermionicMasslessPolPartAssumptions hβ hg4 g2 ha).u x = (a / 2) * x ^ 2 + C :=
  fermionicPolPartAssumptions_u_eq hβ hg4 g2 0 ha

/-- If `h.u` admits a quadratic lower bound `c * t ^ 2 + C ≤ h.u t` with `0 < c`, then
`t ↦ |t| ^ p * Real.exp (-h.u t)` is Lebesgue integrable on `ℝ` for every `p : ℕ`. -/
theorem integrable_abs_pow_mul_exp_neg_u_of_quad {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {c C : ℝ} (hc : 0 < c)
    (hu : ∀ t : ℝ, c * t ^ 2 + C ≤ h.u t) (p : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ p * Real.exp (-h.u t)) volume := by
  let K : ℝ := Real.exp (-C) * (1 + (2 / c) ^ p * (p.factorial : ℝ))
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul K).mono'
    (((continuous_abs.pow p).mul (Real.continuous_exp.comp h.continuous_u.neg)
      ).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) p) (Real.exp_pos _).le)]
  have hpow_le : |t| ^ p ≤ (1 + (2 / c) ^ p * (p.factorial : ℝ)) * Real.exp ((c / 2) * t ^ 2) := by
    have h1 : |t| ^ p ≤ 1 + (t ^ 2) ^ p := by
      rcases le_total |t| 1 with ht | ht
      · linarith [pow_le_one₀ (abs_nonneg t) ht (n := p), pow_nonneg (sq_nonneg t) p]
      · have htp : |t| ^ p ≤ |t| ^ (2 * p) := pow_le_pow_right₀ ht (by omega)
        rw [pow_mul, sq_abs] at htp
        linarith
    have h2 : ((c / 2) * t ^ 2) ^ p / (p.factorial : ℝ) ≤ Real.exp ((c / 2) * t ^ 2) :=
      Real.pow_div_factorial_le_exp ((c / 2) * t ^ 2) (by positivity) p
    have hfac : (t ^ 2) ^ p ≤ (2 / c) ^ p * (p.factorial : ℝ) * Real.exp ((c / 2) * t ^ 2) := by
      have hp_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
      have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / c) p)
      have hlhs : (2 / c) ^ p * (((c / 2) * t ^ 2) ^ p / (p.factorial : ℝ)) =
          (t ^ 2) ^ p / (p.factorial : ℝ) := by
        rw [mul_div_assoc', ← mul_pow, show (2 / c) * ((c / 2) * t ^ 2) = t ^ 2 by
          field_simp [hc.ne']]
      rw [hlhs, div_le_iff₀ hp_pos] at hmul
      linarith [show (2 / c) ^ p * Real.exp ((c / 2) * t ^ 2) * (p.factorial : ℝ) =
        (2 / c) ^ p * (p.factorial : ℝ) * Real.exp ((c / 2) * t ^ 2) by ring]
    have hge1 : 1 ≤ Real.exp ((c / 2) * t ^ 2) := Real.one_le_exp (by positivity)
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / c) p]
  have hexp_u : Real.exp (-h.u t) ≤ Real.exp (-C) * Real.exp (-(c * t ^ 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hu t])
  calc |t| ^ p * Real.exp (-h.u t)
      ≤ ((1 + (2 / c) ^ p * (p.factorial : ℝ)) * Real.exp ((c / 2) * t ^ 2)) *
          (Real.exp (-C) * Real.exp (-(c * t ^ 2))) :=
        mul_le_mul hpow_le hexp_u (Real.exp_pos _).le (by positivity)
    _ = K * Real.exp (-(c / 2) * t ^ 2) := by
        dsimp [K]
        calc ((1 + (2 / c) ^ p * (p.factorial : ℝ)) * Real.exp ((c / 2) * t ^ 2)) *
              (Real.exp (-C) * Real.exp (-(c * t ^ 2)))
            = Real.exp (-C) * (1 + (2 / c) ^ p * (p.factorial : ℝ)) *
                (Real.exp ((c / 2) * t ^ 2) * Real.exp (-(c * t ^ 2))) := by ring
          _ = Real.exp (-C) * (1 + (2 / c) ^ p * (p.factorial : ℝ)) *
                Real.exp (-(c / 2) * t ^ 2) := by
              rw [← Real.exp_add, show (c / 2) * t ^ 2 + -(c * t ^ 2) = -(c / 2) * t ^ 2 by ring]

private theorem integrable_prod_pi_aux :
    ∀ (N : ℕ) {f : Fin N → ℝ → ℝ}, (∀ i, Integrable (f i) volume) →
      Integrable (fun x : Fin N → ℝ ↦ ∏ i : Fin N, f i (x i)) volume
  | 0, _, _ => by
      have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
        change IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)); infer_instance
      simp
  | N + 1, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      refine ((measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ (volume : Measure ℝ)) 0
        ).integrable_comp_of_integrable
          ((hf 0).mul_prod (integrable_prod_pi_aux N fun j ↦ hf j.succ))
        ).congr (Eventually.of_forall fun x ↦ ?_)
      conv_rhs =>
        rw [← e.symm_apply_apply x, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      simp [e, Fin.prod_univ_succ, Fin.tail]

/-- Under a quadratic lower bound `c * t ^ 2 + C ≤ h.u t` (`0 < c`), `(∑ j, (z j)^2)^p *
exp (-∑ j, h.u (z j))` is Lebesgue integrable on `ℝ^r` for all `r, p : ℕ`. -/
theorem integrable_pow_mul_exp_neg_u_of_quad {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {c C : ℝ} (hc : 0 < c)
    (hu : ∀ t : ℝ, c * t ^ 2 + C ≤ h.u t) (r p : ℕ) :
    Integrable
      (fun z : Fin r → ℝ ↦ (∑ j : Fin r, (z j) ^ 2) ^ p * Real.exp (-∑ j : Fin r, h.u (z j)))
      volume := by
  classical
  have h0_int : Integrable (fun t : ℝ ↦ Real.exp (-h.u t)) volume := by
    simpa using integrable_abs_pow_mul_exp_neg_u_of_quad h hc hu 0
  have h2p_int : Integrable (fun t : ℝ ↦ |t| ^ (2 * p) * Real.exp (-h.u t)) volume :=
    integrable_abs_pow_mul_exp_neg_u_of_quad h hc hu (2 * p)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      change IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)); infer_instance
    simp
  · have hi_int : ∀ j : Fin r, Integrable
        (fun z : Fin r → ℝ ↦ |z j| ^ (2 * p) * ∏ i : Fin r, Real.exp (-h.u (z i))) volume :=
      fun j ↦ by
        let fi : Fin r → ℝ → ℝ := fun i t ↦
          if i = j then |t| ^ (2 * p) * Real.exp (-h.u t) else Real.exp (-h.u t)
        refine (integrable_prod_pi_aux r (f := fi) fun i ↦ ?_).congr
          (Eventually.of_forall fun z ↦ ?_)
        · dsimp [fi]; split_ifs; exacts [h2p_int, h0_int]
        · dsimp [fi]
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          have herase : ∏ i ∈ Finset.univ.erase j,
              (if i = j then |z i| ^ (2 * p) * Real.exp (-h.u (z i)) else Real.exp (-h.u (z i))) =
              ∏ i ∈ Finset.univ.erase j, Real.exp (-h.u (z i)) :=
            Finset.prod_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h1 ↦
              absurd h1 (Finset.ne_of_mem_erase hi)
          rw [herase, mul_comm (|z j| ^ (2 * p)), ← mul_assoc,
            Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm]
    refine ((integrable_finsetSum Finset.univ fun j _ ↦ hi_int j).const_mul
        ((r : ℝ) ^ p)).mono'
      (Continuous.aestronglyMeasurable <| by have hu := h.continuous_u; fun_prop)
      (Eventually.of_forall fun z ↦ ?_)
    have hnn_sum : 0 ≤ ∑ j : Fin r, (z j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (z j)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hnn_sum p) (Real.exp_pos _).le)]
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
      (fun j ↦ (z j) ^ 2) Finset.univ_nonempty
    have hsum_le : ∑ j : Fin r, (z j) ^ 2 ≤ (r : ℝ) * (z j₀) ^ 2 := by
      calc ∑ j : Fin r, (z j) ^ 2
          ≤ ∑ _ : Fin r, (z j₀) ^ 2 := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
        _ = (r : ℝ) * (z j₀) ^ 2 := by simp [nsmul_eq_mul]
    have hpow_le : (∑ j : Fin r, (z j) ^ 2) ^ p ≤
        (r : ℝ) ^ p * ∑ j : Fin r, |z j| ^ (2 * p) := by
      have h1 : (∑ j : Fin r, (z j) ^ 2) ^ p ≤ ((r : ℝ) * (z j₀) ^ 2) ^ p :=
        pow_le_pow_left₀ hnn_sum hsum_le p
      have h2 : ((z j₀) ^ 2) ^ p = |z j₀| ^ (2 * p) := by
        rw [← sq_abs (z j₀), ← pow_mul, mul_comm]
      have h3 : |z j₀| ^ (2 * p) ≤ ∑ j : Fin r, |z j| ^ (2 * p) :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (z j)) (2 * p))
          (Finset.mem_univ j₀)
      rw [mul_pow, h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg (Nat.cast_nonneg r) p))
    have hexp_eq : Real.exp (-∑ j : Fin r, h.u (z j)) = ∏ j : Fin r, Real.exp (-h.u (z j)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    calc (∑ j : Fin r, (z j) ^ 2) ^ p * Real.exp (-∑ j : Fin r, h.u (z j))
        ≤ ((r : ℝ) ^ p * ∑ j : Fin r, |z j| ^ (2 * p)) *
            ∏ i : Fin r, Real.exp (-h.u (z i)) := by
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_right hpow_le
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      _ = (r : ℝ) ^ p * ∑ j : Fin r, |z j| ^ (2 * p) * ∏ i : Fin r, Real.exp (-h.u (z i)) := by
          rw [mul_assoc, Finset.sum_mul]

/-- Specialization of `integrable_pow_mul_exp_neg_u_of_quad` to `fermionicInteractionAssumptions`:
`(∑ j, (z j)^2)^p * exp (-∑ j, h.u (z j))` is Lebesgue integrable on `ℝ^r` for all `r, p : ℕ`. -/
theorem integrable_pow_mul_exp_neg_u_fermionic {β g4 : ℝ} (hβ : 0 < β) (hg4 : 0 < g4) (g2 : ℝ)
    {β2 : ℝ} (hβ2 : 0 ≤ β2) {m : ℝ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) (r p : ℕ) :
    let h := fermionicInteractionAssumptions hβ hg4 g2 hβ2 hm ha
    Integrable
      (fun z : Fin r → ℝ ↦ (∑ j : Fin r, (z j) ^ 2) ^ p * Real.exp (-∑ j : Fin r, h.u (z j)))
      volume := by
  intro h
  obtain ⟨C, hC⟩ := fermionicInteractionAssumptions_u_eq hβ hg4 g2 hβ2 hm ha
  exact integrable_pow_mul_exp_neg_u_of_quad h (half_pos ha) (fun t ↦ (hC t).ge) r p

end Instantiation

end Papers.arxiv_2405_05056

