module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Penn, Lee M. Gunderson, Gecia
   Bravo-Hermsdorff, Ricardo Silva, David S. Watson, "BudgetIV: Optimal Partial Identification
   of Causal Effects with Mostly Invalid Instruments", arXiv:2411.06913 (v1),
   https://arxiv.org/abs/2411.06913. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
public import Papers.arxiv_2411_06913.BudgetConstraints
public import Papers.arxiv_2411_06913.ProblemSetup
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Inference under NOME and Intended-Domain SEM Witnesses

Formalization of finite-sample and asymptotic statistical inference under the No Measurement Error
(NOME) assumption and concrete intended-domain structural equation models from
`arXiv:2411.06913v1`:

- **Bonferroni box confidence sets and slack budget sets**: defines `confBox`, `slackCuboid`,
  `slackBudgetSet`, and `confSolutionSet`; proves convexity of each slack cuboid
  (`convex_slackCuboid`), star-convexity of `slackBudgetSet` (`zero_mem_starKernel_slackBudgetSet`,
  `isStarConvex_slackBudgetSet`), and exact equivalence between existential propagation of
  `confBox` through `budgetSet` and direct evaluation on `slackBudgetSet`
  (`exists_confBox_mem_budgetSet_iff`).
- **Bonferroni coverage and asymptotic `1 - α` guarantee**: proves the finite-sample Bonferroni
  lower bound (`bonferroni_coverage_le_confSolutionSet`), the asymptotic `1 - α` coverage
  theorem under NOME (`tendsto_asymptotic_coverage_nome`), the Studentized Gaussian CLT
  coverage corollary (`tendsto_asymptotic_coverage_nome_of_studentized_clt`), and an active
  non-vacuity witness built from i.i.d. Rademacher sample means (`exists_nome_coverage_witness`).
- **Intended-domain SEM instantiations**: constructs the linear 2-IV model (`linearTwoIVModel`,
  `linearTwoIVBudgetSpec`), verifying positive-definite instrument covariance, exact moments,
  violation of unconfoundedness with strong association, constant-diameter disconnected identified
  intervals (`linearTwoIV_budget_eq_union_Icc`), and linear growth of the `L₁` relaxation
  (`linearTwoIV_l1Relaxation_unbounded`); and constructs the nonlinear quadratic 6-IV model
  (`nonlinearPhi`, `nonlinearSixIVModel`), verifying binary instruments, `[0, 1]`-bounded
  logistic exposure, exact valid/invalid sensitivity coordinates, `L₀` budget membership, and
  the quadratic average treatment effect formula.

## Source correspondence

- `IndividualSections/4Inference.tex` &
  `IndividualSections/8Appendix.tex` (`app:Proof of coverage`):
  `confBox`, `slackCuboid`, `slackBudgetSet`, `confSolutionSet`,
  `exists_confBox_mem_budgetSet_iff`, `bonferroni_coverage_le_confSolutionSet`,
  `tendsto_asymptotic_coverage_nome`, `tendsto_asymptotic_coverage_nome_of_studentized_clt`,
  `exists_nome_coverage_witness`.
- `IndividualSections/5Experiments.tex` &
  `IndividualSections/8Appendix.tex` (`app:Experiments`):
  `linearTwoIVBudgetSpec`, `linearTwoIVModel`, `linearTwoIV_covMatrix_posDef`,
  `linearTwoIV_moments`, `linearTwoIV_strongAssoc_and_not_satisfiesA2`,
  `linearTwoIV_budget_eq_union_Icc`, `linearTwoIV_l1Relaxation_unbounded`, `nonlinearPhi`,
  `nonlinearSixIVModel`, `nonlinearSixIV_instrument_binary`, `nonlinearSixIV_exposure_mem_Icc`,
  `nonlinearSixIV_valid_instruments`, `nonlinearSixIV_invalid_instruments`,
  `nonlinearSixIV_mem_l0BudgetSet`, `nonlinearSixIV_ate_formula`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal

namespace Papers.arxiv_2411_06913

/-! ### Bonferroni Box Confidence Sets and Slack Budget Sets -/

section BonferroniAndSlack

/-- Bonferroni box confidence set `B_y(β̂, δβ)` of vectors `β` within `δβ i` of `βHat i` in
every coordinate `i : Fin dZ`. -/
def confBox {dZ : ℕ} (βHat δβ : EuclideanSpace ℝ (Fin dZ)) : Set (EuclideanSpace ℝ (Fin dZ)) :=
  {β | ∀ i : Fin dZ, |βHat i - β i| ≤ δβ i}

/-- Definitional unfolding of `confBox`. -/
theorem confBox_def {dZ : ℕ} (βHat δβ : EuclideanSpace ℝ (Fin dZ)) :
    confBox βHat δβ = {β | ∀ i : Fin dZ, |βHat i - β i| ≤ δβ i} := rfl

/-- Membership characterization of `confBox`. -/
@[simp, grind =]
theorem mem_confBox_iff {dZ : ℕ} (βHat δβ β : EuclideanSpace ℝ (Fin dZ)) :
    β ∈ confBox βHat δβ ↔ ∀ i : Fin dZ, |βHat i - β i| ≤ δβ i := Iff.rfl

/-- Slack-enlarged axis-aligned cuboid `Γ̂_U(δβ)` adding coordinatewise half-width slack `δβ i`
to each face of `cuboid spec U`. -/
def slackCuboid {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (δβ : EuclideanSpace ℝ (Fin dZ)) : Set (EuclideanSpace ℝ (Fin dZ)) :=
  {γ | ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l + δβ i}

/-- Definitional unfolding of `slackCuboid`. -/
theorem slackCuboid_def {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (δβ : EuclideanSpace ℝ (Fin dZ)) :
    slackCuboid spec U δβ =
      {γ | ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l + δβ i} := rfl

/-- Membership characterization of `slackCuboid`. -/
@[simp, grind =]
theorem mem_slackCuboid_iff {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (δβ γ : EuclideanSpace ℝ (Fin dZ)) :
    γ ∈ slackCuboid spec U δβ ↔
      ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l + δβ i := Iff.rfl

/-- Every slack cuboid `slackCuboid spec U δβ` is convex. -/
theorem convex_slackCuboid {dZ K : ℕ} (spec : BudgetSpec dZ K) (U : Fin dZ → Fin (K + 1))
    (δβ : EuclideanSpace ℝ (Fin dZ)) : Convex ℝ (slackCuboid spec U δβ) := by
  intro γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab
  rw [mem_slackCuboid_iff] at hγ₁ hγ₂ ⊢
  intro i l hil
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have ht1 : a * |γ₁ i| ≤ a * (spec.τ l + δβ i) := mul_le_mul_of_nonneg_left (hγ₁ i l hil) ha
  have ht2 : b * |γ₂ i| ≤ b * (spec.τ l + δβ i) := mul_le_mul_of_nonneg_left (hγ₂ i l hil) hb
  calc
    |a * γ₁ i + b * γ₂ i|
      ≤ |a * γ₁ i| + |b * γ₂ i| := abs_add_le _ _
    _ = a * |γ₁ i| + b * |γ₂ i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (spec.τ l + δβ i) + b * (spec.τ l + δβ i) := add_le_add ht1 ht2
    _ = spec.τ l + δβ i := by rw [← add_mul, hab, one_mul]

/-- Slack-enlarged budget set `Γ̂(δβ)` formed as the finite union of `slackCuboid spec U δβ` over
all maximally relaxed assignments `U ∈ SigmaBMax spec`. -/
def slackBudgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K) (δβ : EuclideanSpace ℝ (Fin dZ)) :
    Set (EuclideanSpace ℝ (Fin dZ)) :=
  ⋃ U ∈ SigmaBMax spec, slackCuboid spec U δβ

/-- Definitional unfolding of `slackBudgetSet`. -/
theorem slackBudgetSet_def {dZ K : ℕ} (spec : BudgetSpec dZ K) (δβ : EuclideanSpace ℝ (Fin dZ)) :
    slackBudgetSet spec δβ = ⋃ U ∈ SigmaBMax spec, slackCuboid spec U δβ := rfl

/-- Membership characterization of `slackBudgetSet`. -/
@[simp, grind =]
theorem mem_slackBudgetSet_iff {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (δβ γ : EuclideanSpace ℝ (Fin dZ)) :
    γ ∈ slackBudgetSet spec δβ ↔
      ∃ U ∈ SigmaBMax spec,
        ∀ i : Fin dZ, ∀ l : Fin K, (U i).val ≤ l.val → |γ i| ≤ spec.τ l + δβ i := by
  simp [slackBudgetSet]

/-- The origin belongs to `slackBudgetSet spec δβ` whenever all half-widths `δβ i` are
nonnegative. -/
theorem zero_mem_slackBudgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (δβ : EuclideanSpace ℝ (Fin dZ)) (hδ : ∀ i : Fin dZ, 0 ≤ δβ i) :
    (0 : EuclideanSpace ℝ (Fin dZ)) ∈ slackBudgetSet spec δβ := by
  have h0_bud : (0 : EuclideanSpace ℝ (Fin dZ)) ∈ budgetSet spec :=
    (mem_budgetSet_iff spec 0).mpr fun l ↦ by simp [spec.τ_nonneg l, spec.b_le l]
  rw [budgetSet_eq_iUnion_SigmaBMax, Set.mem_iUnion₂] at h0_bud
  obtain ⟨U, hU, h0U⟩ := h0_bud
  rw [mem_slackBudgetSet_iff]
  exact ⟨U, hU, fun i l hil ↦ ((mem_cuboid_iff spec U 0).mp h0U i l hil).trans
    (le_add_of_nonneg_right (hδ i))⟩

/-- The origin belongs to the star kernel of `slackBudgetSet spec δβ`. -/
theorem zero_mem_starKernel_slackBudgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (δβ : EuclideanSpace ℝ (Fin dZ)) :
    (0 : EuclideanSpace ℝ (Fin dZ)) ∈ Convex.starKernel (slackBudgetSet spec δβ) := by
  rw [zero_mem_starKernel_iff]
  intro γ hγ t ht
  rw [mem_slackBudgetSet_iff] at hγ ⊢
  obtain ⟨U, hU, hγU⟩ := hγ
  refine ⟨U, hU, fun i l hil ↦ ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
  calc
    t * |γ i| ≤ 1 * |γ i| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    _ = |γ i| := one_mul _
    _ ≤ spec.τ l + δβ i := hγU i l hil

/-- Every slack budget set `slackBudgetSet spec δβ` is star-convex. -/
theorem isStarConvex_slackBudgetSet {dZ K : ℕ} (spec : BudgetSpec dZ K)
    (δβ : EuclideanSpace ℝ (Fin dZ)) :
    Convex.IsStarConvex (slackBudgetSet spec δβ) :=
  isStarConvex_of_zero_mem_starKernel (zero_mem_starKernel_slackBudgetSet spec δβ)

/-- NOME confidence solution set `T̂` obtained by evaluating `solutionMap` at `slackBudgetSet`,
first-stage covariance `βΦ`, and reduced-form estimate `βHat`. -/
noncomputable def confSolutionSet {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βHat δβ : EuclideanSpace ℝ (Fin dZ)) :
    Set (EuclideanSpace ℝ (Fin dΦ)) :=
  solutionMap (slackBudgetSet spec δβ) βΦ βHat

/-- Definitional unfolding of `confSolutionSet`. -/
theorem confSolutionSet_def {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βHat δβ : EuclideanSpace ℝ (Fin dZ)) :
    confSolutionSet spec βΦ βHat δβ = solutionMap (slackBudgetSet spec δβ) βΦ βHat := rfl

/-- Membership characterization of `confSolutionSet`. -/
@[simp, grind =]
theorem mem_confSolutionSet_iff {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βHat δβ : EuclideanSpace ℝ (Fin dZ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) :
    θ ∈ confSolutionSet spec βΦ βHat δβ ↔
      affineResidual βΦ βHat θ ∈ slackBudgetSet spec δβ := Iff.rfl

private lemma abs_clamp_le {a δ : ℝ} (hδ : 0 ≤ δ) :
    |max (-δ) (min δ a)| ≤ δ :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clamp_le {a δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (ha : |a| ≤ T + δ) :
    |a - max (-δ) (min δ a)| ≤ T := by
  rcases le_total a (-δ) with hlo | hge
  · rw [min_eq_right (by linarith), max_eq_left hlo, sub_neg_eq_add, abs_of_nonpos (by linarith)]
    linarith [(abs_le.mp ha).1]
  · rcases le_total a δ with hhi | hgt
    · rw [min_eq_right hhi, max_eq_right hge, sub_self, abs_zero]
      exact hT
    · rw [min_eq_left hgt, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith [(abs_le.mp ha).2]

/-- Exact equivalence between existential propagation of a Bonferroni box `confBox βHat δβ`
through `budgetSet spec` and membership in `confSolutionSet spec βΦ βHat δβ`. -/
theorem exists_confBox_mem_budgetSet_iff {dZ dΦ K : ℕ} (spec : BudgetSpec dZ K)
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βHat δβ : EuclideanSpace ℝ (Fin dZ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) (hδ : ∀ i : Fin dZ, 0 ≤ δβ i) :
    (∃ β ∈ confBox βHat δβ, affineResidual βΦ β θ ∈ budgetSet spec) ↔
      θ ∈ confSolutionSet spec βΦ βHat δβ := by
  constructor
  · rintro ⟨β, hβ_box, hβ_bud⟩
    rw [mem_confBox_iff] at hβ_box
    rw [budgetSet_eq_iUnion_SigmaBMax, Set.mem_iUnion₂] at hβ_bud
    obtain ⟨U, hU, hβ_cub⟩ := hβ_bud
    rw [mem_cuboid_iff] at hβ_cub
    rw [mem_confSolutionSet_iff, mem_slackBudgetSet_iff]
    refine ⟨U, hU, fun i l hil ↦ ?_⟩
    rw [affineResidual_apply]
    have hres := hβ_cub i l hil
    rw [affineResidual_apply] at hres
    calc
      |βHat i - ∑ j : Fin dΦ, θ j * βΦ j i|
        = |(βHat i - β i) + (β i - ∑ j : Fin dΦ, θ j * βΦ j i)| := by ring_nf
      _ ≤ |βHat i - β i| + |β i - ∑ j : Fin dΦ, θ j * βΦ j i| := abs_add_le _ _
      _ ≤ δβ i + spec.τ l := add_le_add (hβ_box i) hres
      _ = spec.τ l + δβ i := add_comm _ _
  · intro hθ
    rw [mem_confSolutionSet_iff, mem_slackBudgetSet_iff] at hθ
    obtain ⟨U, hU, hθU⟩ := hθ
    let β : EuclideanSpace ℝ (Fin dZ) := WithLp.toLp 2 fun i : Fin dZ ↦
      βHat i - max (-δβ i) (min (δβ i) (affineResidual βΦ βHat θ i))
    refine ⟨β, (mem_confBox_iff βHat δβ β).mpr fun i ↦ ?_, ?_⟩
    · dsimp only [β]
      rw [sub_sub_cancel]
      exact abs_clamp_le (hδ i)
    · rw [budgetSet_eq_iUnion_SigmaBMax, Set.mem_iUnion₂]
      refine ⟨U, hU, (mem_cuboid_iff spec U _).mpr fun i l hil ↦ ?_⟩
      rw [affineResidual_apply]
      have hsub : β i - ∑ j : Fin dΦ, θ j * βΦ j i =
          affineResidual βΦ βHat θ i -
            max (-δβ i) (min (δβ i) (affineResidual βΦ βHat θ i)) := by
        dsimp only [β]
        rw [affineResidual_apply]
        ring
      rw [hsub]
      exact abs_sub_clamp_le (hδ i) (spec.τ_nonneg l) (hθU i l hil)

end BonferroniAndSlack

/-! ### Finite-Sample Bonferroni Coverage, Asymptotic Coverage, and Witness -/

section CoverageAndAsymptotics

private lemma tendsto_finset_sum' {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ} {a : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Finite-sample Bonferroni coverage bound under NOME**: when `m.γg ∈ budgetSet spec`, the
probability that `m.θStar` lies in `confSolutionSet` is at least `1` minus the sum of the
coordinatewise non-coverage probabilities `{ω | δβ ω i < |βHat ω i - βy i|}`. -/
theorem bonferroni_coverage_le_confSolutionSet
    {dZ dX dΦ K : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (spec : BudgetSpec dZ K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : StructuralEqModel dZ dX dΦ Φ) (hΦ : Measurable Φ) (hm : m.γg ∈ budgetSet spec)
    (βHat δβ : Ω → EuclideanSpace ℝ (Fin dZ))
    (hβHat : Measurable βHat) (hδβ : Measurable δβ)
    (hδ_nonneg : ∀ ω i, 0 ≤ δβ ω i) :
    1 - ∑ i : Fin dZ, P.real {ω | δβ ω i < |βHat ω i - βyOfLaw (obsLaw m) i|} ≤
      P.real {ω | m.θStar ∈
        confSolutionSet spec (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βHat ω) (δβ ω)} := by
  set βy : EuclideanSpace ℝ (Fin dZ) := βyOfLaw (obsLaw m)
  set βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ := βΦOfLaw (dZ := dZ) Φ (obsLaw m)
  have hm_res : affineResidual βΦ βy m.θStar ∈ budgetSet spec := by
    rwa [← γg_eq_affineResidual hΦ m]
  let E : Fin dZ → Set Ω := fun i ↦ {ω | δβ ω i < |βHat ω i - βy i|}
  have hE_meas : ∀ i : Fin dZ, MeasurableSet (E i) := fun i ↦
    measurableSet_lt ((EuclideanSpace.proj i).continuous.measurable.comp hδβ)
      (continuous_abs.measurable.comp
        (((EuclideanSpace.proj i).continuous.measurable.comp hβHat).sub measurable_const))
  have hsub : (⋃ i : Fin dZ, E i)ᶜ ⊆
      {ω | m.θStar ∈ confSolutionSet spec βΦ (βHat ω) (δβ ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, E] at hω
    exact (exists_confBox_mem_budgetSet_iff spec βΦ (βHat ω) (δβ ω) m.θStar
      (hδ_nonneg ω)).mp ⟨βy, (mem_confBox_iff (βHat ω) (δβ ω) βy).mpr hω, hm_res⟩
  have hunion_eq : (⋃ i : Fin dZ, E i) = ⋃ i ∈ (Finset.univ : Finset (Fin dZ)), E i := by simp
  have hunion_le : P.real (⋃ i : Fin dZ, E i) ≤ ∑ i : Fin dZ, P.real (E i) := by
    rw [hunion_eq]
    have h1 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P (E i))
      (measure_biUnion_finset_le Finset.univ E)
    rwa [ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (E i)] at h1
  have hcompl : P.real (⋃ i : Fin dZ, E i)ᶜ = 1 - P.real (⋃ i : Fin dZ, E i) :=
    probReal_compl_eq_one_sub (MeasurableSet.iUnion hE_meas)
  have hmono : P.real (⋃ i : Fin dZ, E i)ᶜ ≤
      P.real {ω | m.θStar ∈ confSolutionSet spec βΦ (βHat ω) (δβ ω)} :=
    measureReal_mono hsub
  linarith

/-- **Asymptotic `1 - α` coverage under NOME**: if each coordinatewise Bonferroni interval
miscovers with asymptotic probability `α / dZ`, then the NOME confidence solution set covers
`m.θStar` with asymptotic probability at least `1 - α`. -/
theorem tendsto_asymptotic_coverage_nome
    {dZ dX dΦ K : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (spec : BudgetSpec dZ K) {α : ℝ} (hdZ : 0 < dZ)
    (m : StructuralEqModel dZ dX dΦ Φ) (hΦ : Measurable Φ) (hm : m.γg ∈ budgetSet spec)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (βHat δβ : ∀ n, Ω n → EuclideanSpace ℝ (Fin dZ))
    (hβHat : ∀ n, Measurable (βHat n)) (hδβ : ∀ n, Measurable (δβ n))
    (hδ_nonneg : ∀ n ω i, 0 ≤ δβ n ω i)
    (htend : ∀ i : Fin dZ,
      Filter.Tendsto
        (fun n ↦ (P n).real {ω | δβ n ω i < |βHat n ω i - βyOfLaw (obsLaw m) i|})
        Filter.atTop (nhds (α / dZ))) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      1 - α - ε < (P n).real {ω | m.θStar ∈
        confSolutionSet spec (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βHat n ω) (δβ n ω)} := by
  have hdZ_ne : (dZ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdZ.ne'
  have hsum_eq : (∑ _ : Fin dZ, α / (dZ : ℝ)) = α := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ α hdZ_ne]
  have hsum_tend : Filter.Tendsto
      (fun n ↦ 1 - ∑ i : Fin dZ,
        (P n).real {ω | δβ n ω i < |βHat n ω i - βyOfLaw (obsLaw m) i|})
      Filter.atTop (nhds (1 - α)) := by
    have hsum := tendsto_finset_sum' (s := Finset.univ)
      fun i (_ : i ∈ Finset.univ) ↦ htend i
    rw [hsum_eq] at hsum
    exact tendsto_const_nhds.sub hsum
  intro ε hε
  filter_upwards [hsum_tend.eventually (lt_mem_nhds (by linarith : 1 - α - ε < 1 - α))] with n hn
  exact hn.trans_le (bonferroni_coverage_le_confSolutionSet spec (P n) m hΦ hm
    (βHat n) (δβ n) (hβHat n) (hδβ n) (hδ_nonneg n))

/-- **Studentized Gaussian CLT coverage corollary**: when each Studentized coordinate
`(βHat n ω i - βy i) / seHat n ω i` converges in distribution to `N(0, 1)`, Bonferroni half-widths
`(gaussianReal 0 1).quantile (1 - (α / dZ) / 2) * seHat n ω i` yield asymptotic `1 - α`
coverage under NOME. -/
theorem tendsto_asymptotic_coverage_nome_of_studentized_clt
    {dZ dX dΦ K : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (spec : BudgetSpec dZ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdZ : 0 < dZ)
    (m : StructuralEqModel dZ dX dΦ Φ) (hΦ : Measurable Φ) (hm : m.γg ∈ budgetSet spec)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (βHat seHat : ∀ n, Ω n → EuclideanSpace ℝ (Fin dZ))
    (hβHat : ∀ n, Measurable (βHat n)) (hseHat : ∀ n, Measurable (seHat n))
    (hse_pos : ∀ n ω i, 0 < seHat n ω i)
    (hclt : ∀ i : Fin dZ,
      TendstoInDistribution
        (fun n ω ↦ (βHat n ω i - βyOfLaw (obsLaw m) i) / seHat n ω i)
        Filter.atTop (id : ℝ → ℝ) P (ProbabilityTheory.gaussianReal 0 1)) :
    let δβ : ∀ n, Ω n → EuclideanSpace ℝ (Fin dZ) := fun n ω ↦
      WithLp.toLp 2 fun i ↦
        (ProbabilityTheory.gaussianReal 0 1).quantile (1 - (α / dZ) / 2) * seHat n ω i
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      1 - α - ε < (P n).real {ω | m.θStar ∈
        confSolutionSet spec (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βHat n ω) (δβ n ω)} := by
  intro δβ
  set α' : ℝ := α / dZ
  set q : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α' / 2)
  have hα'_pos : 0 < α' := div_pos hα0 (Nat.cast_pos.mpr hdZ)
  have hα'_lt : α' < 1 := (div_le_self hα0.le (by exact_mod_cast hdZ)).trans_lt hα1
  have : (ProbabilityTheory.gaussianReal 0 1).IsNegInvariant :=
    ⟨by simpa only [Measure.neg_def, neg_zero] using
      ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hq_pos : 0 < q := by
    rw [Measure.lt_quantile_iff (ProbabilityTheory.gaussianReal 0 1)
      (by linarith) (by linarith),
      ProbabilityTheory.cdf_zero_of_isNegInvariant (ProbabilityTheory.gaussianReal 0 1)]
    linarith
  have hδ_meas : ∀ n, Measurable (δβ n) := fun n ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin dZ ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable.comp (hseHat n)))
  have hδ_nonneg : ∀ n ω i, 0 ≤ δβ n ω i := fun n ω i ↦
    mul_nonneg hq_pos.le (hse_pos n ω i).le
  have htend : ∀ i : Fin dZ,
      Filter.Tendsto
        (fun n ↦ (P n).real {ω | δβ n ω i < |βHat n ω i - βyOfLaw (obsLaw m) i|})
        Filter.atTop (nhds α') := by
    intro i
    have hq_lim := ProbabilityTheory.tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution
      (hclt i) ProbabilityTheory.HasLaw.id ⟨hα'_pos, hα'_lt⟩
    refine hq_lim.congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, δβ]
    rw [abs_div, abs_of_pos (hse_pos n ω i), lt_div_iff₀ (hse_pos n ω i)]
  exact tendsto_asymptotic_coverage_nome spec hdZ m hΦ hm Ω P βHat δβ
    hβHat hδ_meas hδ_nonneg htend

/-! ### Rademacher Product Moment Helpers -/

section RademacherHelpers

private lemma memLp_id_rademacherMeasure :
    MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    Measure.map_id] with x hx
  rcases hx with rfl | rfl <;> norm_num

/-- Coordinate projection `ω ↦ ω k` is in `L²` under the product Rademacher measure. -/
lemma memLp_coord_pi_rademacher {d : ℕ} (k : Fin d) :
    MemLp (fun ω : Fin d → ℝ ↦ ω k) 2
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) := by
  have hmp := measurePreserving_eval
    (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) k
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply k).aemeasurable).mp (hmp.map_eq.symm ▸ memLp_id_rademacherMeasure)

private lemma covariance_coord_pi_rademacher {d : ℕ} (k l : Fin d) :
    cov[fun ω : Fin d → ℝ ↦ ω k, fun ω : Fin d → ℝ ↦ ω l;
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure] =
    if k = l then 1 else 0 := by
  let ρ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ ρ
  by_cases hkl : k = l
  · subst hkl
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ ρ) k
    have hcov_map : cov[id, id; ρ] = cov[fun ω : Fin d → ℝ ↦ ω k, fun ω ↦ ω k; μ] := by
      rw [← hmp.map_eq]
      exact covariance_map_fun aestronglyMeasurable_id aestronglyMeasurable_id
        (measurable_pi_apply k).aemeasurable
    rw [← hcov_map, covariance_eq_sub memLp_id_rademacherMeasure memLp_id_rademacherMeasure]
    simp only [Pi.mul_apply, id_eq, TauCeti.Probability.integral_id_rademacherMeasure,
      sub_zero, mul_zero, ↓reduceIte]
    rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  · rw [ite_eq_right hkl]
    have hindep : iIndepFun (fun i (ω : Fin d → ℝ) ↦ ω i) μ :=
      iIndepFun_pi (μ := fun _ : Fin d ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
    exact (hindep.indepFun hkl).covariance_eq_zero
      (memLp_coord_pi_rademacher k) (memLp_coord_pi_rademacher l)

private lemma memLp_linear_pi_rademacher {d : ℕ} (a : Fin d → ℝ) :
    MemLp (fun ω : Fin d → ℝ ↦ ∑ k : Fin d, a k * ω k) 2
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) :=
  (memLp_finsetSum' Finset.univ fun k _ ↦
    (memLp_coord_pi_rademacher k).const_mul (a k)).ae_eq
    (.of_forall fun ω ↦ by simp)

private lemma covariance_pi_rademacher_linear {d : ℕ} (a b : Fin d → ℝ) :
    cov[fun ω : Fin d → ℝ ↦ ∑ k : Fin d, a k * ω k,
      fun ω : Fin d → ℝ ↦ ∑ k : Fin d, b k * ω k;
      Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure] =
    ∑ k : Fin d, a k * b k := by
  let μ : Measure (Fin d → ℝ) :=
    Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure
  have ha : ∀ k : Fin d, MemLp (fun ω : Fin d → ℝ ↦ a k * ω k) 2 μ :=
    fun k ↦ (memLp_coord_pi_rademacher k).const_mul (a k)
  have hb : ∀ l : Fin d, MemLp (fun ω : Fin d → ℝ ↦ b l * ω l) 2 μ :=
    fun l ↦ (memLp_coord_pi_rademacher l).const_mul (b l)
  rw [covariance_fun_sum_left ha (memLp_linear_pi_rademacher b)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_fun_sum_right hb (ha k)]
  have hterm : ∀ l : Fin d,
      cov[fun ω : Fin d → ℝ ↦ a k * ω k, fun ω : Fin d → ℝ ↦ b l * ω l; μ] =
      if k = l then a k * b k else 0 := fun l ↦ by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_coord_pi_rademacher k l]
    split_ifs with h
    · subst h; ring
    · ring
  simp [hterm]

private lemma ae_rademacher_coords {d : ℕ} :
    ∀ᵐ ω : Fin d → ℝ ∂(Measure.pi fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure),
      ∀ k : Fin d, ω k = 1 ∨ ω k = -1 := by
  rw [ae_all_iff]
  intro k
  have hmp := measurePreserving_eval
    (fun _ : Fin d ↦ TauCeti.Probability.rademacherMeasure) k
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmp.map_eq

private lemma rank_eq_one_of_entry_ne_zero {dZ : ℕ} (A : Matrix (Fin 1) (Fin dZ) ℝ)
    (i₀ : Fin dZ) (hi₀ : A 0 i₀ ≠ 0) : A.rank = 1 := by
  refine le_antisymm (by simpa using A.rank_le_card_height) ?_
  by_contra hlt
  have h0 : A.rank = 0 := by omega
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
  let e : Fin dZ → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hmem : A *ᵥ e ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) :=
    hbot ▸ LinearMap.mem_range_self A.mulVecLin e
  rw [Submodule.mem_bot] at hmem
  have hval := congrFun hmem 0
  simp only [Matrix.mulVec, dotProduct, e, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hval
  exact hi₀ hval

end RademacherHelpers

/-! ### Active Non-Vacuity Witness for Asymptotic NOME Coverage -/

section CoverageWitness

private noncomputable def nomeWitnessModel : StructuralEqModel 2 1 1 id where
  Ω := Fin 2 → ℝ
  P := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  EZ := Fin 2 → ℝ
  EX := Unit
  EY := Unit
  εZ := id
  εX := fun _ ↦ ()
  εY := fun _ ↦ ()
  fZ := fun e ↦ WithLp.toLp 2 e
  fX := fun z _ ↦ WithLp.toLp 2 ![z 0 + z 1]
  gY := fun z _ ↦ z 1
  θStar := WithLp.toLp 2 ![1]
  measurable_εZ := measurable_id
  measurable_εX := measurable_const
  measurable_εY := measurable_const
  measurable_fZ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  measurable_fX := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
        continuous_fst.measurable).add
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
          continuous_fst.measurable)))
  measurable_gY :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp continuous_fst.measurable
  memLp_Z := fun i ↦ memLp_coord_pi_rademacher i
  memLp_ΦX := fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact (memLp_coord_pi_rademacher 0).add (memLp_coord_pi_rademacher 1)
  memLp_gY := memLp_coord_pi_rademacher 1

private lemma nomeWitnessModel_βΦ (j : Fin 1) (i : Fin 2) :
    βΦOfLaw (dZ := 2) id (obsLaw nomeWitnessModel) j i = 1 := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [βΦOfLaw_obsLaw measurable_id, Matrix.of_apply]
  have h1 : (fun ω : Fin 2 → ℝ ↦ nomeWitnessModel.X ω 0) =
      fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (1 : ℝ) * ω k := by
    ext ω
    change ω 0 + ω 1 = ∑ k : Fin 2, (1 : ℝ) * ω k
    simp [Fin.sum_univ_two]
  have h2 : (fun ω : Fin 2 → ℝ ↦ nomeWitnessModel.Z ω i) =
      fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (if k = i then (1 : ℝ) else 0) * ω k := by
    ext ω
    change ω i = ∑ k : Fin 2, (if k = i then (1 : ℝ) else 0) * ω k
    simp
  change cov[fun ω : Fin 2 → ℝ ↦ nomeWitnessModel.X ω 0,
    fun ω : Fin 2 → ℝ ↦ nomeWitnessModel.Z ω i; nomeWitnessModel.P] = 1
  rw [h1, h2]
  change cov[fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (1 : ℝ) * ω k,
    fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (if k = i then (1 : ℝ) else 0) * ω k;
    Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure] = 1
  rw [covariance_pi_rademacher_linear]
  simp

private lemma nomeWitnessModel_γg (i : Fin 2) :
    nomeWitnessModel.γg i = if i = 0 then 0 else 1 := by
  rw [StructuralEqModel.γg_apply]
  have h1 : (fun ω : Fin 2 → ℝ ↦
      nomeWitnessModel.gY (nomeWitnessModel.Z ω) (nomeWitnessModel.εY ω)) =
      fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (if k = 1 then (1 : ℝ) else 0) * ω k := by
    ext ω
    change ω 1 = ∑ k : Fin 2, (if k = 1 then (1 : ℝ) else 0) * ω k
    simp
  have h2 : (fun ω : Fin 2 → ℝ ↦ nomeWitnessModel.Z ω i) =
      fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (if k = i then (1 : ℝ) else 0) * ω k := by
    ext ω
    change ω i = ∑ k : Fin 2, (if k = i then (1 : ℝ) else 0) * ω k
    simp
  change cov[fun ω : Fin 2 → ℝ ↦
      nomeWitnessModel.gY (nomeWitnessModel.Z ω) (nomeWitnessModel.εY ω),
    fun ω : Fin 2 → ℝ ↦ nomeWitnessModel.Z ω i; nomeWitnessModel.P] = if i = 0 then 0 else 1
  rw [h1, h2]
  change cov[fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (if k = 1 then (1 : ℝ) else 0) * ω k,
    fun ω : Fin 2 → ℝ ↦ ∑ k : Fin 2, (if k = i then (1 : ℝ) else 0) * ω k;
    Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure] = if i = 0 then 0 else 1
  rw [covariance_pi_rademacher_linear]
  fin_cases i <;> simp

private lemma nomeWitnessModel_βy (i : Fin 2) :
    βyOfLaw (obsLaw nomeWitnessModel) i = if i = 0 then 1 else 2 := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
    (βyOfLaw_eq_add_γg measurable_id nomeWitnessModel)
  rw [PiLp.add_apply] at h
  simp only [Fin.sum_univ_one] at h
  have hθ : nomeWitnessModel.θStar 0 = 1 := rfl
  rw [h, hθ, nomeWitnessModel_βΦ 0 i, nomeWitnessModel_γg i]
  fin_cases i <;> norm_num

private lemma rademacherProd_moments :
    let μ : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
    let ξ : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    Integrable (fun x ↦ (ξ x) ^ 4) μ ∧
      (∫ x, ξ x ∂μ = 0) ∧ (∫ x, (ξ x) ^ 2 ∂μ = 1) ∧ (∫ x, (ξ x) ^ 4 ∂μ = 1) := by
  intro μ ξ
  have hindep : iIndepFun (fun i (x : Fin 2 → ℝ) ↦ x i) μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have h01 : IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) μ :=
    hindep.indepFun (by decide)
  have hint_pow : ∀ (k : Fin 2) (m : ℕ), Integrable (fun x : Fin 2 → ℝ ↦ (x k) ^ m) μ := by
    intro k m
    have hmp := measurePreserving_eval
      (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) k
    exact (integrable_map_measure ((measurable_id.pow_const m).aestronglyMeasurable)
      (measurable_pi_apply k).aemeasurable).mp
      (hmp.map_eq.symm ▸ TauCeti.Probability.integrable_pow_rademacherMeasure m)
  have hval_pow : ∀ (k : Fin 2) (m : ℕ),
      ∫ x : Fin 2 → ℝ, (x k) ^ m ∂μ = if Even m then 1 else 0 := by
    intro k m
    have hmp := measurePreserving_eval
      (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) k
    have h1 : (∫ x : Fin 2 → ℝ, (x k) ^ m ∂μ) =
        ∫ y : ℝ, y ^ m ∂TauCeti.Probability.rademacherMeasure := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
    exact h1.trans (TauCeti.Probability.integral_pow_rademacherMeasure m)
  have hpow4_eq : (fun x : Fin 2 → ℝ ↦ (ξ x) ^ 4) =
      (fun x : Fin 2 → ℝ ↦ (x 0) ^ 4) * (fun x : Fin 2 → ℝ ↦ (x 1) ^ 4) := by
    ext x; dsimp only [ξ, Pi.mul_apply]; ring
  have hpow2_eq : (fun x : Fin 2 → ℝ ↦ (ξ x) ^ 2) =
      (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2) * (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2) := by
    ext x; dsimp only [ξ, Pi.mul_apply]; ring
  have h01_4 : IndepFun (fun x : Fin 2 → ℝ ↦ (x 0) ^ 4) (fun x : Fin 2 → ℝ ↦ (x 1) ^ 4) μ :=
    h01.comp (measurable_id.pow_const 4) (measurable_id.pow_const 4)
  have h01_2 : IndepFun (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2) (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2) μ :=
    h01.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow4_eq]
    exact h01_4.integrable_mul (hint_pow 0 4) (hint_pow 1 4)
  · change ∫ x : Fin 2 → ℝ, ((fun x : Fin 2 → ℝ ↦ x 0) * (fun x : Fin 2 → ℝ ↦ x 1)) x ∂μ = 0
    rw [h01.integral_mul_eq_mul_integral (measurable_pi_apply 0).aestronglyMeasurable
      (measurable_pi_apply 1).aestronglyMeasurable]
    have h0 := hval_pow 0 1
    have h1 := hval_pow 1 1
    simp only [pow_one, Nat.not_even_one, ↓reduceIte] at h0 h1
    rw [h0, h1, mul_zero]
  · rw [hpow2_eq]
    have h2 : Even 2 := by decide
    rw [h01_2.integral_mul_eq_mul_integral (hint_pow 0 2).aestronglyMeasurable
      (hint_pow 1 2).aestronglyMeasurable, hval_pow 0 2, hval_pow 1 2]
    simp [h2]
  · rw [hpow4_eq]
    have h4 : Even 4 := by decide
    rw [h01_4.integral_mul_eq_mul_integral (hint_pow 0 4).aestronglyMeasurable
      (hint_pow 1 4).aestronglyMeasurable, hval_pow 0 4, hval_pow 1 4]
    simp [h4]

/-- **Active non-vacuity witness for asymptotic NOME coverage**: constructs a genuine 2-IV model
with one valid instrument and one invalid instrument (`¬ StrongExog`), together with i.i.d.
Rademacher sample-mean cross-covariance estimators and Studentized Gaussian half-widths achieving
asymptotic `1 - 1 / 2` coverage. -/
theorem exists_nome_coverage_witness :
    let spec : BudgetSpec 2 1 := l0BudgetSpec 2 1 (by norm_num) (by norm_num)
    let α : ℝ := 1 / 2
    ∃ (m : StructuralEqModel 2 1 1 id)
      (P : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → Fin 2 → ℝ))
      (βHat seHat : ∀ n : ℕ, (Fin (n + 1) → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      m.γg ∈ budgetSet spec ∧
      ¬ StrongExog m ∧
      StrongAssoc m ∧
      (∀ n, Measurable (βHat n)) ∧
      (∀ n, Measurable (seHat n)) ∧
      (∀ n ω i, 0 < seHat n ω i) ∧
      (∀ i : Fin 2, TendstoInDistribution
        (fun n ω ↦ (βHat n ω i - βyOfLaw (obsLaw m) i) / seHat n ω i)
        Filter.atTop (id : ℝ → ℝ) (fun n ↦ (P n : Measure (Fin (n + 1) → Fin 2 → ℝ)))
        (ProbabilityTheory.gaussianReal 0 1)) ∧
      (let δβ : ∀ n : ℕ, (Fin (n + 1) → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
        WithLp.toLp 2 fun i ↦
          (ProbabilityTheory.gaussianReal 0 1).quantile (1 - (α / 2) / 2) * seHat n ω i
       ∀ ε > 0, ∀ᶠ n in Filter.atTop,
         1 - α - ε < (P n : Measure (Fin (n + 1) → Fin 2 → ℝ)).real
           {ω | m.θStar ∈ confSolutionSet spec (βΦOfLaw (dZ := 2) id (obsLaw m))
             (βHat n ω) (δβ n ω)}) := by
  intro spec α
  let μ : Measure (Fin 2 → ℝ) :=
    Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let P : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → Fin 2 → ℝ) :=
    fun n ↦ ⟨Measure.pi fun _ : Fin (n + 1) ↦ μ, inferInstance⟩
  let βHat : ∀ n : ℕ, (Fin (n + 1) → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 fun i : Fin 2 ↦
      (1 / ((n : ℝ) + 1)) *
        ∑ k : Fin (n + 1), nomeWitnessModel.Y (ω k) * nomeWitnessModel.Z (ω k) i
  let seHat : ∀ n : ℕ, (Fin (n + 1) → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n _ ↦
    WithLp.toLp 2 ![2 / √((n : ℝ) + 1), 1 / √((n : ℝ) + 1)]
  have hm_bud : nomeWitnessModel.γg ∈ budgetSet spec := by
    rw [mem_budgetSet_l0BudgetSpec_iff]
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
    rw [nomeWitnessModel_γg 0]
    norm_num
  have hm_not_exog : ¬ StrongExog nomeWitnessModel := by
    rw [strongExog_iff]
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    rw [nomeWitnessModel_γg] at h1
    norm_num at h1
  have hm_assoc : StrongAssoc nomeWitnessModel := by
    rw [strongAssoc_iff]
    refine ⟨rank_eq_one_of_entry_ne_zero _ 0 (by rw [nomeWitnessModel_βΦ]; exact one_ne_zero),
      fun i hcol ↦ ?_⟩
    have h0 := congrFun hcol 0
    rw [nomeWitnessModel_βΦ] at h0
    exact one_ne_zero h0
  have hβHat_meas : ∀ n, Measurable (βHat n) := fun n ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_const.mul
        (Finset.measurable_sum Finset.univ fun k _ ↦
          ((nomeWitnessModel.measurable_Y measurable_id).comp (measurable_pi_apply k)).mul
            (((EuclideanSpace.proj i).continuous.measurable.comp
              nomeWitnessModel.measurable_Z).comp (measurable_pi_apply k))))
  have hseHat_meas : ∀ n, Measurable (seHat n) := fun _ ↦ measurable_const
  have hse_pos : ∀ n ω i, 0 < seHat n ω i := fun n _ i ↦ by
    have hpos : (0 : ℝ) < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    fin_cases i
    · change 0 < (2 : ℝ) / √((n : ℝ) + 1)
      positivity
    · change 0 < (1 : ℝ) / √((n : ℝ) + 1)
      positivity
  let a : ∀ n : ℕ, (Fin (n + 1) → Fin 2 → ℝ) → Fin (n + 1) → ℝ :=
    fun n _ _ ↦ (√((n : ℝ) + 1))⁻¹
  let ε : ∀ n : ℕ, (Fin (n + 1) → Fin 2 → ℝ) → Fin (n + 1) → ℝ :=
    fun _ ω k ↦ ω k 0 * ω k 1
  have ha_meas : ∀ n, AEMeasurable (a n) (P n : Measure _) := fun _ ↦ aemeasurable_const
  have hε_meas : ∀ n k, AEMeasurable (fun ω ↦ ε n ω k) (P n : Measure _) := fun _ k ↦
    (by fun_prop : Measurable fun ω : Fin (_ + 1) → Fin 2 → ℝ ↦ ω k 0 * ω k 1).aemeasurable
  have hε_indep : ∀ n, iIndepFun (fun k ω ↦ ε n ω k) (P n : Measure _) := fun n ↦
    iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ μ)
      (X := fun _ (x : Fin 2 → ℝ) ↦ x 0 * x 1) fun _ ↦ by fun_prop
  have haε_indep : ∀ n, IndepFun (a n) (ε n) (P n : Measure _) :=
    fun n ↦ indepFun_const_left (fun _ : Fin (n + 1) ↦ (√((n : ℝ) + 1))⁻¹) (ε n)
  obtain ⟨hξ_int4, hξ_mean, hξ_var, hξ_fourth⟩ := rademacherProd_moments
  have hmp : ∀ n k, MeasurePreserving (fun ω : Fin (n + 1) → Fin 2 → ℝ ↦ ω k)
      (P n : Measure _) μ :=
    fun n k ↦ measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) k
  have hε_int4 : ∀ n k, Integrable (fun ω ↦ (ε n ω k) ^ 4) (P n : Measure _) := fun n k ↦ by
    have hmeas : AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦ (x 0 * x 1) ^ 4)
        ((P n : Measure _).map (fun ω : Fin (n + 1) → Fin 2 → ℝ ↦ ω k)) :=
      by fun_prop
    have h1 : Integrable (fun x : Fin 2 → ℝ ↦ (x 0 * x 1) ^ 4)
        ((P n : Measure _).map (fun ω : Fin (n + 1) → Fin 2 → ℝ ↦ ω k)) := by
      rw [(hmp n k).map_eq]
      exact hξ_int4
    exact (integrable_map_measure hmeas (measurable_pi_apply k).aemeasurable).mp h1
  have hε_mom : ∀ (p : ℕ) (n : ℕ) (k : Fin (n + 1)),
      ∫ ω, (ε n ω k) ^ p ∂(P n : Measure _) = ∫ x : Fin 2 → ℝ, (x 0 * x 1) ^ p ∂μ :=
    fun p n k ↦ by
      rw [← (hmp n k).map_eq, integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
  have hε_mean : ∀ n k, ∫ ω, ε n ω k ∂(P n : Measure _) = 0 := fun n k ↦
    (by simpa using hε_mom 1 n k :
      ∫ ω, ε n ω k ∂(P n : Measure _) = ∫ x : Fin 2 → ℝ, x 0 * x 1 ∂μ).trans hξ_mean
  have hε_var : ∀ n k, ∫ ω, (ε n ω k) ^ 2 ∂(P n : Measure _) = 1 :=
    fun n k ↦ (hε_mom 2 n k).trans hξ_var
  have hε_fourth : ∀ n k, ∫ ω, (ε n ω k) ^ 4 ∂(P n : Measure _) ≤ 1 :=
    fun n k ↦ ((hε_mom 4 n k).trans hξ_fourth).le
  have hvar_prob : ∀ δ > 0, Filter.Tendsto (fun n ↦ (P n : Measure _)
      {ω | δ < |1 * (∑ k : Fin (n + 1), (a n ω k) ^ 2) - 1|}) Filter.atTop (nhds 0) :=
    fun δ hδ ↦ tendsto_const_nhds.congr fun n ↦ by
      have hsum : ∑ _ : Fin (n + 1), ((√((n : ℝ) + 1))⁻¹) ^ 2 = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
          Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
        field_simp
      rw [show {ω : Fin (n + 1) → Fin 2 → ℝ |
          δ < |1 * (∑ k : Fin (n + 1), (a n ω k) ^ 2) - 1|} = ∅ by
        ext _; simp only [a, hsum, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        norm_num; exact hδ.le, measure_empty]
  have hfourth_prob : ∀ δ > 0, Filter.Tendsto (fun n ↦ (P n : Measure _)
      {ω | δ < ∑ k : Fin (n + 1), (a n ω k) ^ 4}) Filter.atTop (nhds 0) :=
    fun δ hδ ↦ tendsto_const_nhds.congr' <|
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hsum : ∑ _ : Fin (n + 1), ((√((n : ℝ) + 1))⁻¹) ^ 4 = 1 / ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le,
            Nat.cast_add, Nat.cast_one]
          field_simp [hpos.ne']
        change 0 = (P n : Measure _) {ω | δ < ∑ k : Fin (n + 1), (a n ω k) ^ 4}
        rw [show {ω : Fin (n + 1) → Fin 2 → ℝ | δ < ∑ k : Fin (n + 1), (a n ω k) ^ 4} = ∅ by
          ext _; simp only [a, hsum, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact hn.le, measure_empty]
  have hW_clt : TendstoInDistribution
      (fun n ω ↦ ∑ k : Fin (n + 1), a n ω k * ε n ω k)
      Filter.atTop (id : ℝ → ℝ) (fun n ↦ (P n : Measure _))
      (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.tendstoInDistribution_weightedSum_gaussianReal zero_lt_one zero_lt_one
      ha_meas hε_meas hε_indep haε_indep hε_int4 hε_mean hε_var hε_fourth
      hvar_prob hfourth_prob ProbabilityTheory.HasLaw.id
  have hclt : ∀ i : Fin 2, TendstoInDistribution
      (fun n ω ↦ (βHat n ω i - βyOfLaw (obsLaw nomeWitnessModel) i) / seHat n ω i)
      Filter.atTop (id : ℝ → ℝ) (fun n ↦ (P n : Measure _))
      (ProbabilityTheory.gaussianReal 0 1) := by
    intro i
    have hae_eq : ∀ n,
        (fun ω ↦ (βHat n ω i - βyOfLaw (obsLaw nomeWitnessModel) i) / seHat n ω i) =ᵐ[
          (P n : Measure _)]
        (fun ω ↦ ∑ k : Fin (n + 1), a n ω k * ε n ω k) := by
      intro n
      let Pn : Measure (Fin (n + 1) → Fin 2 → ℝ) := P n
      have hae_all : ∀ᵐ ω ∂Pn, ∀ k : Fin (n + 1),
          (ω k 0 = 1 ∨ ω k 0 = -1) ∧ (ω k 1 = 1 ∨ ω k 1 = -1) := by
        rw [ae_all_iff]
        intro k
        have hk : ∀ᵐ ω ∂Pn, ∀ j : Fin 2, ω k j = 1 ∨ ω k j = -1 :=
          ae_of_ae_map (measurable_pi_apply k).aemeasurable
            (by rw [(hmp n k).map_eq]; exact ae_rademacher_coords)
        exact hk.mono fun _ h ↦ ⟨h 0, h 1⟩
      filter_upwards [hae_all] with ω hω
      have hsq : ∀ (k : Fin (n + 1)) (j : Fin 2), ω k j * ω k j = 1 := fun k j ↦ by
        fin_cases j
        · rcases (hω k).1 with h | h <;> simp [h]
        · rcases (hω k).2 with h | h <;> simp [h]
      have hrt_ne : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hY_eq : ∀ k : Fin (n + 1),
          nomeWitnessModel.Y (ω k) = ω k 0 + 2 * ω k 1 := fun k ↦ by
        rw [StructuralEqModel.Y_apply (Φ := id) nomeWitnessModel (ω k),
          PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial]
        change (ω k 0 + ω k 1) * 1 + ω k 1 = ω k 0 + 2 * ω k 1
        ring
      fin_cases i
      · have hterm : ∀ k : Fin (n + 1),
            nomeWitnessModel.Y (ω k) * nomeWitnessModel.Z (ω k) 0 =
              1 + 2 * (ω k 0 * ω k 1) := fun k ↦ by
          rw [hY_eq k]
          change (ω k 0 + 2 * ω k 1) * ω k 0 = 1 + 2 * (ω k 0 * ω k 1)
          linear_combination hsq k 0
        change (1 / ((n : ℝ) + 1) * ∑ k : Fin (n + 1),
            nomeWitnessModel.Y (ω k) * nomeWitnessModel.Z (ω k) 0 -
            βyOfLaw (obsLaw nomeWitnessModel) 0) / (2 / √((n : ℝ) + 1)) =
          ∑ k : Fin (n + 1), (√((n : ℝ) + 1))⁻¹ * (ω k 0 * ω k 1)
        rw [nomeWitnessModel_βy 0]
        simp only [↓reduceIte, hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        field_simp [hrt_ne]; rw [Real.sq_sqrt (by positivity)]
        simp only [Nat.cast_add, Nat.cast_one]; ring
      · have hterm : ∀ k : Fin (n + 1),
            nomeWitnessModel.Y (ω k) * nomeWitnessModel.Z (ω k) 1 =
              2 + ω k 0 * ω k 1 := fun k ↦ by
          rw [hY_eq k]
          change (ω k 0 + 2 * ω k 1) * ω k 1 = 2 + ω k 0 * ω k 1
          linear_combination 2 * hsq k 1
        change (1 / ((n : ℝ) + 1) * ∑ k : Fin (n + 1),
            nomeWitnessModel.Y (ω k) * nomeWitnessModel.Z (ω k) 1 -
            βyOfLaw (obsLaw nomeWitnessModel) 1) / (1 / √((n : ℝ) + 1)) =
          ∑ k : Fin (n + 1), (√((n : ℝ) + 1))⁻¹ * (ω k 0 * ω k 1)
        rw [nomeWitnessModel_βy 1]
        simp only [Fin.reduceEq, ↓reduceIte, hterm, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hrt_ne]; rw [Real.sq_sqrt (by positivity)]
        simp only [Nat.cast_add, Nat.cast_one]; ring
    refine ⟨fun n ↦ (((EuclideanSpace.proj i).continuous.measurable.comp
      (hβHat_meas n)).sub measurable_const).div
        ((EuclideanSpace.proj i).continuous.measurable.comp
          (hseHat_meas n)) |>.aemeasurable,
      ProbabilityTheory.HasLaw.id.aemeasurable, ?_⟩
    have hmap_eq : (fun n ↦ (⟨(P n : Measure _).map
        (fun ω ↦ (βHat n ω i - βyOfLaw (obsLaw nomeWitnessModel) i) / seHat n ω i),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ ⟨(P n : Measure _).map (fun ω ↦ ∑ k : Fin (n + 1), a n ω k * ε n ω k),
          inferInstance⟩ := by
      ext1 n
      exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr (hae_eq n))
    rw [hmap_eq]
    exact hW_clt.tendsto
  refine ⟨nomeWitnessModel, P, βHat, seHat, hm_bud, hm_not_exog, hm_assoc,
    hβHat_meas, hseHat_meas, hse_pos, hclt, ?_⟩
  exact tendsto_asymptotic_coverage_nome_of_studentized_clt spec (α := α)
    (by norm_num) (by norm_num) (by norm_num) nomeWitnessModel measurable_id hm_bud
    (fun n ↦ Fin (n + 1) → Fin 2 → ℝ) (fun n ↦ (P n : Measure _))
    βHat seHat hβHat_meas hseHat_meas hse_pos hclt

end CoverageWitness

end CoverageAndAsymptotics

/-! ### Linear 2-IV Model -/

section LinearTwoIV

/-- Two-tier budget specification `Γ((0.6, τ), (1, 2))` for the linear 2-IV model with `0.6 < τ`. -/
def linearTwoIVBudgetSpec (τ : ℝ) (hτ : 0.6 < τ) : BudgetSpec 2 2 where
  τ := ![0.6, τ]
  b := ![1, 2]
  τ_nonneg := fun l ↦ by fin_cases l <;> simp <;> linarith
  τ_strictMono := fun l₁ l₂ h ↦ by
    fin_cases l₁ <;> fin_cases l₂ <;> simp at h ⊢
    linarith
  b_pos := fun l ↦ by fin_cases l <;> simp
  b_strictMono := fun l₁ l₂ h ↦ by fin_cases l₁ <;> fin_cases l₂ <;> simp at h ⊢
  b_le := fun l ↦ by fin_cases l <;> simp
  k_le := le_rfl

/-- Evaluation of the threshold vector of `linearTwoIVBudgetSpec`. -/
@[simp]
theorem linearTwoIVBudgetSpec_τ (τ : ℝ) (hτ : 0.6 < τ) (l : Fin 2) :
    (linearTwoIVBudgetSpec τ hτ).τ l = ![0.6, τ] l := rfl

/-- Evaluation of the budget vector of `linearTwoIVBudgetSpec`. -/
@[simp]
theorem linearTwoIVBudgetSpec_b (τ : ℝ) (hτ : 0.6 < τ) (l : Fin 2) :
    (linearTwoIVBudgetSpec τ hτ).b l = ![1, 2] l := rfl

/-- Linear 2-IV structural equation model on `Fin 4 → ℝ` with i.i.d. Rademacher coordinates,
instruments `Z ω = (ω 0, ω 1)`, scalar exposure `X ω = 2 * ω 0 - 4 * ω 1 + ω 2`, correlated
unconfoundedness violation `ε_y ω = -2 * ω 0 - 0.4 * ω 1 + ω 3`, `g_y(z, ε_y) = ε_y`, and
`θ* = 1`. -/
noncomputable def linearTwoIVModel : StructuralEqModel 2 1 1 id where
  Ω := Fin 4 → ℝ
  P := Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure
  EZ := Fin 4 → ℝ
  EX := ℝ
  EY := ℝ
  εZ := id
  εX := fun ω ↦ ω 2
  εY := fun ω ↦ -2 * ω 0 - 0.4 * ω 1 + ω 3
  fZ := fun e ↦ WithLp.toLp 2 ![e 0, e 1]
  fX := fun z ex ↦ WithLp.toLp 2 ![2 * z 0 - 4 * z 1 + ex]
  gY := fun _ ey ↦ ey
  θStar := WithLp.toLp 2 ![1]
  measurable_εZ := measurable_id
  measurable_εX := measurable_pi_apply 2
  measurable_εY :=
    ((measurable_const.mul (measurable_pi_apply 0)).sub
      (measurable_const.mul (measurable_pi_apply 1))).add (measurable_pi_apply 3)
  measurable_fZ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  measurable_fX := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact (((measurable_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
        continuous_fst.measurable)).sub
        (measurable_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp
          continuous_fst.measurable))).add continuous_snd.measurable))
  measurable_gY := continuous_snd.measurable
  memLp_Z := fun i ↦ by
    fin_cases i
    · exact memLp_coord_pi_rademacher 0
    · exact memLp_coord_pi_rademacher 1
  memLp_ΦX := fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact (((memLp_coord_pi_rademacher 0).const_mul 2).sub
      ((memLp_coord_pi_rademacher 1).const_mul 4)).add (memLp_coord_pi_rademacher 2)
  memLp_gY :=
    (((memLp_coord_pi_rademacher 0).const_mul (-2)).sub
      ((memLp_coord_pi_rademacher 1).const_mul 0.4)).add (memLp_coord_pi_rademacher 3)

private def embed24 (idx : Fin 2) : Fin 4 := ⟨idx.val, by omega⟩

private lemma linearTwoIVModel_Z_eq (idx : Fin 2) :
    (fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.Z ω idx) =
      fun ω : Fin 4 → ℝ ↦ ∑ k : Fin 4, (if k = embed24 idx then (1 : ℝ) else 0) * ω k := by
  ext ω
  fin_cases idx
  · change ω 0 = ∑ k : Fin 4, (if k = (0 : Fin 4) then (1 : ℝ) else 0) * ω k
    simp
  · change ω 1 = ∑ k : Fin 4, (if k = (1 : Fin 4) then (1 : ℝ) else 0) * ω k
    simp

/-- The instrument covariance matrix of `linearTwoIVModel` is the `2 × 2` identity matrix, hence
positive definite. -/
theorem linearTwoIV_covMatrix_posDef :
    TauCeti.covMatrix (linearTwoIVModel.P.map linearTwoIVModel.Z) = 1 ∧
      (TauCeti.covMatrix (linearTwoIVModel.P.map linearTwoIVModel.Z)).PosDef := by
  have heq : TauCeti.covMatrix (linearTwoIVModel.P.map linearTwoIVModel.Z) = 1 := by
    ext i j
    rw [TauCeti.covMatrix_apply]
    change cov[EuclideanSpace.proj i, EuclideanSpace.proj j;
      linearTwoIVModel.P.map linearTwoIVModel.Z] = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [covariance_map_fun (EuclideanSpace.proj i).continuous.measurable.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.measurable.aestronglyMeasurable
      linearTwoIVModel.measurable_Z.aemeasurable]
    change cov[fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.Z ω i,
      fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.Z ω j; linearTwoIVModel.P] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [linearTwoIVModel_Z_eq i, linearTwoIVModel_Z_eq j]
    change cov[fun ω : Fin 4 → ℝ ↦ ∑ k : Fin 4, (if k = embed24 i then (1 : ℝ) else 0) * ω k,
      fun ω : Fin 4 → ℝ ↦ ∑ k : Fin 4, (if k = embed24 j then (1 : ℝ) else 0) * ω k;
      Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [covariance_pi_rademacher_linear]
    fin_cases i <;> fin_cases j <;> simp [embed24, Fin.sum_univ_four]
  refine ⟨heq, ?_⟩
  rw [heq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  simp only [Matrix.one_mulVec, dotProduct, star_trivial, Fin.sum_univ_two]
  have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h
    exact hx (funext fun i ↦ by fin_cases i <;> tauto)
  rcases h01 with h0 | h1
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)

/-- Exact population moments and structural parameters of `linearTwoIVModel`: `θ* = 1`,
`β_Φ = (2, -4)`, `γ_g = (-2, -0.4)`, and `β_y = (0, -4.4)`. -/
theorem linearTwoIV_moments :
    linearTwoIVModel.θStar 0 = 1 ∧
      βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 0 = 2 ∧
      βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 1 = -4 ∧
      linearTwoIVModel.γg 0 = -2 ∧
      linearTwoIVModel.γg 1 = -0.4 ∧
      βyOfLaw (obsLaw linearTwoIVModel) 0 = 0 ∧
      βyOfLaw (obsLaw linearTwoIVModel) 1 = -4.4 := by
  have hθ : linearTwoIVModel.θStar 0 = 1 := rfl
  have hcov_lin : ∀ (f : (Fin 4 → ℝ) → ℝ) (a : Fin 4 → ℝ) (i : Fin 2),
      (∀ ω : Fin 4 → ℝ, f ω = ∑ k : Fin 4, a k * ω k) →
      cov[f, fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.Z ω i; linearTwoIVModel.P] =
        a (embed24 i) := by
    intro f a i hf
    rw [funext hf, linearTwoIVModel_Z_eq i]
    change cov[fun ω : Fin 4 → ℝ ↦ ∑ k : Fin 4, a k * ω k,
      fun ω : Fin 4 → ℝ ↦ ∑ k : Fin 4, (if k = embed24 i then (1 : ℝ) else 0) * ω k;
      Measure.pi fun _ : Fin 4 ↦ TauCeti.Probability.rademacherMeasure] = a (embed24 i)
    rw [covariance_pi_rademacher_linear]
    simp
  have hX_lin : ∀ ω : Fin 4 → ℝ,
      linearTwoIVModel.X ω 0 = ∑ k : Fin 4, ![2, -4, 1, 0] k * ω k := fun ω ↦ by
    change 2 * ω 0 - 4 * ω 1 + ω 2 = ∑ k : Fin 4, ![2, -4, 1, 0] k * ω k
    simp [Fin.sum_univ_four]; ring
  have hg_lin : ∀ ω : Fin 4 → ℝ,
      linearTwoIVModel.gY (linearTwoIVModel.Z ω) (linearTwoIVModel.εY ω) =
        ∑ k : Fin 4, ![-2, -0.4, 0, 1] k * ω k := fun ω ↦ by
    change -2 * ω 0 - 0.4 * ω 1 + ω 3 = ∑ k : Fin 4, ![-2, -0.4, 0, 1] k * ω k
    simp [Fin.sum_univ_four]; ring
  have hβΦ : ∀ i : Fin 2, βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 i =
      ![2, -4, 1, 0] (embed24 i) := fun i ↦ by
    rw [βΦOfLaw_obsLaw measurable_id, Matrix.of_apply]
    change cov[fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.X ω 0,
      fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.Z ω i; linearTwoIVModel.P] =
      ![2, -4, 1, 0] (embed24 i)
    exact hcov_lin _ ![2, -4, 1, 0] i hX_lin
  have hγ : ∀ i : Fin 2, linearTwoIVModel.γg i = ![-2, -0.4, 0, 1] (embed24 i) := fun i ↦ by
    rw [StructuralEqModel.γg_apply]
    change cov[fun ω : Fin 4 → ℝ ↦
        linearTwoIVModel.gY (linearTwoIVModel.Z ω) (linearTwoIVModel.εY ω),
      fun ω : Fin 4 → ℝ ↦ linearTwoIVModel.Z ω i; linearTwoIVModel.P] =
      ![-2, -0.4, 0, 1] (embed24 i)
    exact hcov_lin _ ![-2, -0.4, 0, 1] i hg_lin
  have hβΦ0 : βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 0 = 2 := hβΦ 0
  have hβΦ1 : βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 1 = -4 := hβΦ 1
  have hγ0 : linearTwoIVModel.γg 0 = -2 := hγ 0
  have hγ1 : linearTwoIVModel.γg 1 = -0.4 := hγ 1
  have hβy_decomp := βyOfLaw_eq_add_γg measurable_id linearTwoIVModel
  have hβy0 : βyOfLaw (obsLaw linearTwoIVModel) 0 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hβy_decomp
    rw [PiLp.add_apply] at h
    simp only [Fin.sum_univ_one] at h
    change (βyOfLaw (obsLaw linearTwoIVModel)).ofLp 0 =
      linearTwoIVModel.θStar.ofLp 0 * βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 0 +
        linearTwoIVModel.γg.ofLp 0 at h
    rw [hθ, hβΦ0, hγ0] at h
    linarith
  have hβy1 : βyOfLaw (obsLaw linearTwoIVModel) 1 = -4.4 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hβy_decomp
    rw [PiLp.add_apply] at h
    simp only [Fin.sum_univ_one] at h
    change (βyOfLaw (obsLaw linearTwoIVModel)).ofLp 1 =
      linearTwoIVModel.θStar.ofLp 0 * βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 1 +
        linearTwoIVModel.γg.ofLp 1 at h
    rw [hθ, hβΦ1, hγ1] at h
    linarith
  exact ⟨hθ, hβΦ0, hβΦ1, hγ0, hγ1, hβy0, hβy1⟩

/-- `linearTwoIVModel` satisfies strong instrument association (`StrongAssoc`) while violating
classical unconfoundedness (`¬ SatisfiesA2`). -/
theorem linearTwoIV_strongAssoc_and_not_satisfiesA2 :
    StrongAssoc linearTwoIVModel ∧ ¬ SatisfiesA2 linearTwoIVModel := by
  obtain ⟨_, hβΦ0, hβΦ1, hγ0, _, _, _⟩ := linearTwoIV_moments
  refine ⟨?_, ?_⟩
  · rw [strongAssoc_iff]
    refine ⟨rank_eq_one_of_entry_ne_zero _ 0 (by rw [hβΦ0]; norm_num), fun i hcol ↦ ?_⟩
    have h0 := congrFun hcol 0
    fin_cases i
    · change βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 0 = 0 at h0
      rw [hβΦ0] at h0; norm_num at h0
    · change βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel) 0 1 = 0 at h0
      rw [hβΦ1] at h0; norm_num at h0
  · rw [satisfiesA2_iff]
    intro hindep
    have hg_meas : Measurable (linearTwoIVModel.gY 0) :=
      linearTwoIVModel.measurable_gY.comp (measurable_const.prodMk measurable_id)
    have hind0 : IndepFun (fun ω ↦ linearTwoIVModel.Z ω 0)
        (fun ω ↦ linearTwoIVModel.gY 0 (linearTwoIVModel.εY ω)) linearTwoIVModel.P :=
      hindep.comp (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable hg_meas
    have hg_eq : (fun ω ↦ linearTwoIVModel.gY 0 (linearTwoIVModel.εY ω)) =
        fun ω ↦ linearTwoIVModel.gY (linearTwoIVModel.Z ω) (linearTwoIVModel.εY ω) := rfl
    have hcov0 : cov[fun ω ↦ linearTwoIVModel.Z ω 0,
        fun ω ↦ linearTwoIVModel.gY (linearTwoIVModel.Z ω) (linearTwoIVModel.εY ω);
        linearTwoIVModel.P] = 0 := by
      rw [← hg_eq]
      exact hind0.covariance_eq_zero (linearTwoIVModel.memLp_Z 0) linearTwoIVModel.memLp_gY
    rw [covariance_comm] at hcov0
    have hγ_eq : linearTwoIVModel.γg 0 =
        cov[fun ω ↦ linearTwoIVModel.gY (linearTwoIVModel.Z ω) (linearTwoIVModel.εY ω),
          fun ω ↦ linearTwoIVModel.Z ω 0; linearTwoIVModel.P] := by
      rw [StructuralEqModel.γg_apply]
    linarith

/-- For every `τ ≥ 5.6`, `linearTwoIVModel.γg` lies in `budgetSet (linearTwoIVBudgetSpec τ hτ)`,
and the identified solution set equals `{θ | θ 0 ∈ [-0.3, 0.3] ∪ [0.95, 1.25]}` with constant
diameter independent of `τ` and containing `θ* = 1`. -/
theorem linearTwoIV_budget_eq_union_Icc (τ : ℝ) (hτ : 5.6 ≤ τ) :
    let spec := linearTwoIVBudgetSpec τ (by linarith)
    linearTwoIVModel.γg ∈ budgetSet spec ∧
      solutionMap (budgetSet spec)
        (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
        (βyOfLaw (obsLaw linearTwoIVModel)) =
      {θ : EuclideanSpace ℝ (Fin 1) |
        θ 0 ∈ Set.Icc (-0.3 : ℝ) 0.3 ∪ Set.Icc 0.95 1.25} := by
  intro spec
  obtain ⟨_, hβΦ0, hβΦ1, hγ0, hγ1, hβy0, hβy1⟩ := linearTwoIV_moments
  refine ⟨?_, ?_⟩
  · rw [mem_budgetSet_iff]
    intro l
    fin_cases l
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by
        simp only [spec, linearTwoIVBudgetSpec_τ]
        change |linearTwoIVModel.γg.ofLp 1| ≤ 0.6
        rw [hγ1]; norm_num⟩⟩
    · have huniv : (Finset.univ.filter fun i : Fin 2 ↦
          |linearTwoIVModel.γg i| ≤ spec.τ 1) = Finset.univ := by
        ext i
        rw [Finset.mem_filter]
        refine ⟨fun h ↦ h.1, fun _ ↦ ⟨Finset.mem_univ i, ?_⟩⟩
        fin_cases i
        · change |linearTwoIVModel.γg.ofLp 0| ≤ τ
          rw [hγ0]; norm_num; linarith
        · change |linearTwoIVModel.γg.ofLp 1| ≤ τ
          rw [hγ1]; norm_num; linarith
      change spec.b 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦
        |linearTwoIVModel.γg i| ≤ spec.τ 1).card
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      simp [spec]
  · ext θ
    rw [mem_solutionMap_iff, mem_budgetSet_iff]
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
    have hr0 : affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
        (βyOfLaw (obsLaw linearTwoIVModel)) θ 0 = -2 * θ 0 := by
      rw [affineResidual_apply, Fin.sum_univ_one, hβy0, hβΦ0]; ring
    have hr1 : affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
        (βyOfLaw (obsLaw linearTwoIVModel)) θ 1 = 4 * θ 0 - 4.4 := by
      rw [affineResidual_apply, Fin.sum_univ_one, hβy1, hβΦ1]; ring
    constructor
    · intro hbud
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by simp [spec]) (hbud 0))
      rw [Finset.mem_filter] at hi
      have hi' := hi.2
      simp only [spec, linearTwoIVBudgetSpec_τ, Matrix.cons_val_zero] at hi'
      fin_cases i
      · change |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
          (βyOfLaw (obsLaw linearTwoIVModel)) θ 0| ≤ 0.6 at hi'
        rw [hr0] at hi'; left; rcases abs_le.mp hi' with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · change |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
          (βyOfLaw (obsLaw linearTwoIVModel)) θ 1| ≤ 0.6 at hi'
        rw [hr1] at hi'; right; rcases abs_le.mp hi' with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · intro hmem l
      have hbounds : -0.3 ≤ θ 0 ∧ θ 0 ≤ 1.25 := by
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      fin_cases l
      · simp only [spec, linearTwoIVBudgetSpec_b, linearTwoIVBudgetSpec_τ]
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩⟩
          change |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
            (βyOfLaw (obsLaw linearTwoIVModel)) θ 0| ≤ 0.6
          rw [hr0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ?_⟩⟩
          change |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
            (βyOfLaw (obsLaw linearTwoIVModel)) θ 1| ≤ 0.6
          rw [hr1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have huniv : (Finset.univ.filter fun i : Fin 2 ↦
            |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
              (βyOfLaw (obsLaw linearTwoIVModel)) θ i| ≤ spec.τ 1) = Finset.univ := by
          ext i; rw [Finset.mem_filter]; refine ⟨fun h ↦ h.1, fun _ ↦ ⟨Finset.mem_univ i, ?_⟩⟩
          fin_cases i
          · change |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
              (βyOfLaw (obsLaw linearTwoIVModel)) θ 0| ≤ τ
            rw [hr0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
              (βyOfLaw (obsLaw linearTwoIVModel)) θ 1| ≤ τ
            rw [hr1]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        change spec.b 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦
          |affineResidual (βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel))
            (βyOfLaw (obsLaw linearTwoIVModel)) θ i| ≤ spec.τ 1).card
        rw [huniv, Finset.card_univ, Fintype.card_fin]; simp [spec]

/-- Linear diameter growth of the `L₁` convex relaxation: for every `τ ≥ 5.6`, the point
`θ = (-τ + 3.8) / 6` satisfies the `L₁`-norm constraint `‖β_y - θ · β_Φ‖₁ ≤ τ + 0.6`. -/
theorem linearTwoIV_l1Relaxation_unbounded (τ : ℝ) (hτ : 5.6 ≤ τ) :
    let βΦ := βΦOfLaw (dZ := 2) id (obsLaw linearTwoIVModel)
    let βy := βyOfLaw (obsLaw linearTwoIVModel)
    let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (-τ + 3.8) / 6
    |βy 0 - θ 0 * βΦ 0 0| + |βy 1 - θ 0 * βΦ 0 1| ≤ τ + 0.6 := by
  intro βΦ βy θ
  obtain ⟨_, hβΦ0, hβΦ1, _, _, hβy0, hβy1⟩ := linearTwoIV_moments
  dsimp only [βΦ, βy, θ]
  rw [hβy0, hβΦ0, hβy1, hβΦ1]
  have hpos : 0 ≤ 0 - (-τ + 3.8) / 6 * 2 := by linarith
  have hneg : -4.4 - (-τ + 3.8) / 6 * (-4) ≤ 0 := by linarith
  rw [abs_of_nonneg hpos, abs_of_nonpos hneg]
  linarith

end LinearTwoIV

/-! ### Nonlinear Quadratic 6-IV Model -/

section NonlinearSixIV

/-- Quadratic structural feature map `Φ(x) = s_Φ ((x - 1/4)² - 1/16)` for the nonlinear 6-IV
model. -/
noncomputable def nonlinearPhi (sΦ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ sΦ * ((x 0 - 1 / 4) ^ 2 - 1 / 16)

/-- Definitional unfolding of `nonlinearPhi`. -/
theorem nonlinearPhi_def (sΦ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    nonlinearPhi sΦ x = WithLp.toLp 2 fun _ : Fin 1 ↦ sΦ * ((x 0 - 1 / 4) ^ 2 - 1 / 16) := rfl

/-- Coordinate evaluation of `nonlinearPhi`. -/
@[simp, grind =]
theorem nonlinearPhi_apply (sΦ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (j : Fin 1) :
    nonlinearPhi sΦ x j = sΦ * ((x 0 - 1 / 4) ^ 2 - 1 / 16) := rfl

/-- Measurability of `nonlinearPhi sΦ`. -/
theorem measurable_nonlinearPhi (sΦ : ℝ) : Measurable (nonlinearPhi sΦ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ ?_)
  exact measurable_const.mul
    ((((((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.sub
      measurable_const).pow_const 2)).sub measurable_const))

/-- Nonlinear quadratic 6-IV structural equation model on `Fin 7 → ℝ` with i.i.d. Rademacher
coordinates, binary candidate instruments `Z_i ∈ {0, 1}`, logistic-bounded exposure
`X ∈ [0, 1]`, valid instruments `Z_0, Z_1, Z_2`, invalid instruments `Z_3, Z_4, Z_5`, and
`θ* = 1`. -/
noncomputable def nonlinearSixIVModel (sΦ lam₂ lam₃ : ℝ) :
    StructuralEqModel 6 1 1 (nonlinearPhi sΦ) where
  Ω := Fin 7 → ℝ
  P := Measure.pi fun _ : Fin 7 ↦ TauCeti.Probability.rademacherMeasure
  EZ := Fin 7 → ℝ
  EX := ℝ
  EY := ℝ
  εZ := id
  εX := fun ω ↦ ω 6
  εY := fun ω ↦ ω 3 + ω 4 + ω 5 + ω 6
  fZ := fun e ↦ WithLp.toLp 2 fun i : Fin 6 ↦ if 0 < e i.castSucc then (1 : ℝ) else 0
  fX := fun z ex ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ (1 + Real.exp (-(ex - ∑ i : Fin 6, z i)))⁻¹
  gY := fun z ey ↦ lam₃ * (z 3 + z 4 + z 5) + lam₂ * ey
  θStar := WithLp.toLp 2 ![1]
  measurable_εZ := measurable_id
  measurable_εX := measurable_pi_apply 6
  measurable_εY :=
    (((measurable_pi_apply 3).add (measurable_pi_apply 4)).add
      (measurable_pi_apply 5)).add (measurable_pi_apply 6)
  measurable_fZ := (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i.castSucc))
        measurable_const measurable_const)
  measurable_fX := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦
      (measurable_const.add (Real.measurable_exp.comp
        ((continuous_snd.measurable.sub
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (EuclideanSpace.proj i).continuous.measurable.comp
              continuous_fst.measurable)).neg))).inv)
  measurable_gY :=
    (measurable_const.mul
      ((((EuclideanSpace.proj (3 : Fin 6)).continuous.measurable.comp
        continuous_fst.measurable).add
        ((EuclideanSpace.proj (4 : Fin 6)).continuous.measurable.comp
          continuous_fst.measurable)).add
        ((EuclideanSpace.proj (5 : Fin 6)).continuous.measurable.comp
          continuous_fst.measurable))).add
      (measurable_const.mul continuous_snd.measurable)
  memLp_Z := fun i ↦ by
    refine MemLp.of_bound
      ((EuclideanSpace.proj i).continuous.measurable.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun k ↦
            Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply k.castSucc))
              measurable_const measurable_const))).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    split_ifs <;> norm_num
  memLp_ΦX := fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hmeas_X : Measurable (fun ω : Fin 7 → ℝ ↦
        (1 + Real.exp (-(ω 6 - ∑ i : Fin 6,
          if 0 < ω i.castSucc then (1 : ℝ) else 0)))⁻¹) :=
      (measurable_const.add (Real.measurable_exp.comp
        (((measurable_pi_apply 6).sub (Finset.measurable_sum Finset.univ fun i _ ↦
          Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i.castSucc))
            measurable_const measurable_const)).neg))).inv
    refine MemLp.of_bound
      ((measurable_const.mul (((hmeas_X.sub measurable_const).pow_const 2).sub
        measurable_const)).aestronglyMeasurable) |sΦ| (.of_forall fun ω ↦ ?_)
    let x : ℝ := (1 + Real.exp (-(ω 6 - ∑ i : Fin 6,
      if 0 < ω i.castSucc then (1 : ℝ) else 0)))⁻¹
    have hx0 : 0 ≤ x := inv_nonneg.mpr (by positivity)
    have hx1 : x ≤ 1 := inv_le_one_of_one_le₀
      (by linarith [Real.exp_pos (-(ω 6 - ∑ i : Fin 6, if 0 < ω i.castSucc then (1 : ℝ) else 0))])
    have hquad : |(x - 1 / 4) ^ 2 - 1 / 16| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x - 1 / 4)]
    change |sΦ * ((x - 1 / 4) ^ 2 - 1 / 16)| ≤ |sΦ|
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hquad (abs_nonneg sΦ)).trans_eq (mul_one |sΦ|)
  memLp_gY := by
    have hZ_memLp : ∀ i : Fin 6, MemLp (fun ω : Fin 7 → ℝ ↦
        if 0 < ω i.castSucc then (1 : ℝ) else 0) 2
        (Measure.pi fun _ : Fin 7 ↦ TauCeti.Probability.rademacherMeasure) := fun i ↦ by
      refine MemLp.of_bound (Measurable.ite
        (measurableSet_lt measurable_const (measurable_pi_apply i.castSucc))
        measurable_const measurable_const).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num
    have h1 : MemLp (fun ω : Fin 7 → ℝ ↦
        lam₃ * ((if 0 < ω (3 : Fin 6).castSucc then (1 : ℝ) else 0) +
          (if 0 < ω (4 : Fin 6).castSucc then (1 : ℝ) else 0) +
          (if 0 < ω (5 : Fin 6).castSucc then (1 : ℝ) else 0))) 2
        (Measure.pi fun _ : Fin 7 ↦ TauCeti.Probability.rademacherMeasure) :=
      (((hZ_memLp 3).add (hZ_memLp 4)).add (hZ_memLp 5)).const_mul lam₃
    have h2 : MemLp (fun ω : Fin 7 → ℝ ↦
        lam₂ * (ω 3 + ω 4 + ω 5 + ω 6)) 2
        (Measure.pi fun _ : Fin 7 ↦ TauCeti.Probability.rademacherMeasure) :=
      ((((memLp_coord_pi_rademacher 3).add (memLp_coord_pi_rademacher 4)).add
        (memLp_coord_pi_rademacher 5)).add (memLp_coord_pi_rademacher 6)).const_mul lam₂
    exact h1.add h2

/-- Every candidate instrument coordinate in `nonlinearSixIVModel` takes values in `{0, 1}`. -/
theorem nonlinearSixIV_instrument_binary (sΦ lam₂ lam₃ : ℝ) (ω : Fin 7 → ℝ) (i : Fin 6) :
    (nonlinearSixIVModel sΦ lam₂ lam₃).Z ω i = 0 ∨
      (nonlinearSixIVModel sΦ lam₂ lam₃).Z ω i = 1 := by
  change (if 0 < ω i.castSucc then (1 : ℝ) else 0) = 0 ∨
    (if 0 < ω i.castSucc then (1 : ℝ) else 0) = 1
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The scalar exposure in `nonlinearSixIVModel` lies in `[0, 1]` everywhere. -/
theorem nonlinearSixIV_exposure_mem_Icc (sΦ lam₂ lam₃ : ℝ) (ω : Fin 7 → ℝ) :
    (nonlinearSixIVModel sΦ lam₂ lam₃).X ω 0 ∈ Set.Icc (0 : ℝ) 1 := by
  let u : ℝ := -(ω 6 - ∑ i : Fin 6, if 0 < ω i.castSucc then (1 : ℝ) else 0)
  change (1 + Real.exp u)⁻¹ ∈ Set.Icc (0 : ℝ) 1
  exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])⟩

private lemma nonlinearSixIV_γg_formula (sΦ lam₂ lam₃ : ℝ) (i : Fin 6) :
    (nonlinearSixIVModel sΦ lam₂ lam₃).γg i =
      if i.val < 3 then 0 else lam₃ / 4 + lam₂ / 2 := by
  let m := nonlinearSixIVModel sΦ lam₂ lam₃
  let μ : Measure (Fin 7 → ℝ) :=
    Measure.pi fun _ : Fin 7 ↦ TauCeti.Probability.rademacherMeasure
  rw [StructuralEqModel.γg_apply]
  have hae_Z : ∀ j : Fin 6,
      (fun ω : Fin 7 → ℝ ↦ m.Z ω j) =ᵐ[μ] fun ω ↦ (ω j.castSucc + 1) / 2 := by
    intro j
    filter_upwards [ae_rademacher_coords (d := 7)] with ω hω
    change (if 0 < ω j.castSucc then (1 : ℝ) else 0) = (ω j.castSucc + 1) / 2
    rcases hω j.castSucc with h | h <;> simp [h]
  have hae_g : (fun ω : Fin 7 → ℝ ↦ m.gY (m.Z ω) (m.εY ω)) =ᵐ[μ]
      fun ω ↦ lam₃ * ((ω 3 + 1) / 2 + (ω 4 + 1) / 2 + (ω 5 + 1) / 2) +
        lam₂ * (ω 3 + ω 4 + ω 5 + ω 6) := by
    filter_upwards [ae_rademacher_coords (d := 7)] with ω hω
    have hZ : ∀ j : Fin 6, m.Z ω j = (ω j.castSucc + 1) / 2 := fun j ↦ by
      change (if 0 < ω j.castSucc then (1 : ℝ) else 0) = (ω j.castSucc + 1) / 2
      rcases hω j.castSucc with h | h <;> simp [h]
    change lam₃ * (m.Z ω 3 + m.Z ω 4 + m.Z ω 5) + lam₂ * (ω 3 + ω 4 + ω 5 + ω 6) = _
    rw [hZ 3, hZ 4, hZ 5]
    rfl
  change cov[fun ω : Fin 7 → ℝ ↦ m.gY (m.Z ω) (m.εY ω),
    fun ω : Fin 7 → ℝ ↦ m.Z ω i; μ] = if i.val < 3 then 0 else lam₃ / 4 + lam₂ / 2
  rw [TauCeti.covariance_congr_ae hae_g (hae_Z i)]
  let a : Fin 7 → ℝ := ![0, 0, 0, lam₃ / 2 + lam₂, lam₃ / 2 + lam₂, lam₃ / 2 + lam₂, lam₂]
  let b : Fin 7 → ℝ := fun k ↦ if k = i.castSucc then 1 / 2 else 0
  have hg_lin : (fun ω : Fin 7 → ℝ ↦
      lam₃ * ((ω 3 + 1) / 2 + (ω 4 + 1) / 2 + (ω 5 + 1) / 2) +
        lam₂ * (ω 3 + ω 4 + ω 5 + ω 6)) =
      fun ω : Fin 7 → ℝ ↦ (∑ k : Fin 7, a k * ω k) + 3 * lam₃ / 2 := by
    ext ω
    simp [a, Fin.sum_univ_seven]
    ring
  have hZ_lin : (fun ω : Fin 7 → ℝ ↦ (ω i.castSucc + 1) / 2) =
      fun ω : Fin 7 → ℝ ↦ (∑ k : Fin 7, b k * ω k) + 1 / 2 := by
    ext ω
    simp [b]
    ring
  have ha_int : Integrable (fun ω : Fin 7 → ℝ ↦ ∑ k : Fin 7, a k * ω k) μ :=
    (memLp_linear_pi_rademacher a).integrable one_le_two
  have hb_int : Integrable (fun ω : Fin 7 → ℝ ↦ ∑ k : Fin 7, b k * ω k) μ :=
    (memLp_linear_pi_rademacher b).integrable one_le_two
  rw [hg_lin, hZ_lin, covariance_add_const_left (hX := ha_int),
    covariance_add_const_right (hY := hb_int)]
  change cov[fun ω : Fin 7 → ℝ ↦ ∑ k : Fin 7, a k * ω k,
    fun ω : Fin 7 → ℝ ↦ ∑ k : Fin 7, b k * ω k; μ] = _
  rw [covariance_pi_rademacher_linear a b]
  fin_cases i <;> simp [a, b] <;> ring

/-- Candidate instruments `0, 1, 2` in `nonlinearSixIVModel` are valid (`γ_g i = 0`). -/
theorem nonlinearSixIV_valid_instruments (sΦ lam₂ lam₃ : ℝ) (i : Fin 6) (hi : i.val < 3) :
    (nonlinearSixIVModel sΦ lam₂ lam₃).γg i = 0 := by
  rw [nonlinearSixIV_γg_formula sΦ lam₂ lam₃ i, ite_eq_left hi]

/-- Candidate instruments `3, 4, 5` in `nonlinearSixIVModel` violate exclusion and unconfoundedness
with sensitivity coordinate `γ_g i = lam₃ / 4 + lam₂ / 2`. -/
theorem nonlinearSixIV_invalid_instruments (sΦ lam₂ lam₃ : ℝ) (i : Fin 6) (hi : 3 ≤ i.val) :
    (nonlinearSixIVModel sΦ lam₂ lam₃).γg i = lam₃ / 4 + lam₂ / 2 := by
  rw [nonlinearSixIV_γg_formula sΦ lam₂ lam₃ i, ite_eq_right (not_lt.mpr hi)]

/-- Candidate instruments `3, 4, 5` in `nonlinearSixIVModel` have strictly nonzero sensitivity
coordinates whenever `lam₂ > 0` and `lam₃ > 0`. -/
theorem nonlinearSixIV_invalid_instruments_ne_zero (sΦ : ℝ) {lam₂ lam₃ : ℝ}
    (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) (i : Fin 6) (hi : 3 ≤ i.val) :
    (nonlinearSixIVModel sΦ lam₂ lam₃).γg i ≠ 0 := by
  rw [nonlinearSixIV_invalid_instruments sΦ lam₂ lam₃ i hi]
  positivity

/-- The sensitivity vector `γ_g` of `nonlinearSixIVModel` satisfies the `L₀` budget constraint with
`3` valid instruments, and `θ*` belongs to the corresponding `solutionMap`. -/
theorem nonlinearSixIV_mem_l0BudgetSet (sΦ lam₂ lam₃ : ℝ) :
    let spec := l0BudgetSpec 6 3 (by norm_num) (by norm_num)
    let m := nonlinearSixIVModel sΦ lam₂ lam₃
    m.γg ∈ budgetSet spec ∧
      m.θStar ∈ solutionMap (budgetSet spec)
        (βΦOfLaw (dZ := 6) (nonlinearPhi sΦ) (obsLaw m)) (βyOfLaw (obsLaw m)) := by
  intro spec m
  have hγ : m.γg ∈ budgetSet spec := by
    rw [mem_budgetSet_l0BudgetSpec_iff]
    have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆
        Finset.univ.filter fun i : Fin 6 ↦ m.γg i = 0 := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, nonlinearSixIV_valid_instruments sΦ lam₂ lam₃ i ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · decide
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · decide
        · rw [Finset.mem_singleton] at hi; subst hi; decide
    exact (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 6)).card).trans (Finset.card_le_card hsub)
  refine ⟨hγ, ?_⟩
  have hsound := solutionMap_isSound (measurable_nonlinearPhi sΦ)
    (Set.univ : Set (StructuralEqModel 6 1 1 (nonlinearPhi sΦ))) m (Set.mem_univ m)
    (budgetSet spec) hγ
  simpa using hsound

/-- Closed-form quadratic average treatment effect `ATE(x; 0) = s_Φ x (x - 1/2)` for
`nonlinearSixIVModel`. -/
theorem nonlinearSixIV_ate_formula (sΦ lam₂ lam₃ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ate (nonlinearPhi sΦ) (nonlinearSixIVModel sΦ lam₂ lam₃).θStar x 0 =
      sΦ * (x 0 * (x 0 - 1 / 2)) := by
  rw [ate_def, PiLp.inner_apply, Fin.sum_univ_one]
  have hθ : (nonlinearSixIVModel sΦ lam₂ lam₃).θStar 0 = 1 := rfl
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, nonlinearPhi_apply,
    PiLp.zero_apply, hθ]
  ring

end NonlinearSixIV

end Papers.arxiv_2411_06913
