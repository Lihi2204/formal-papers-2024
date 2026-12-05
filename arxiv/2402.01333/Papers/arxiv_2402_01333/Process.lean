module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v1),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.UniformizedPath
public import Papers.arxiv_2402_01333.Disorder

/-!
# Microscopic Quenched Moran Process, Macroscopic Generator, and Projections

This module formalizes the quenched two-type Moran continuous-time Markov chain with random
resampling rates, its empirical vector and sub-probability measure representations, its
macroscopic generator, and the mass and drift-aligned projections of *The Moran model with random
resampling rates* (`arXiv:2402.01333v1`) under standard Lean axioms:

1. Microscopic configurations `MoranConfig N := Fin N → Bool`, single-site flips `flipAt`, rates
   `flipRate`, Markov generator matrix `moranGenerator`, and canonical càdlàg uniformized path
   `moranPath` under both arbitrary initial laws (`moranLaw`) and deterministic starts
   (`moranLawDirac`).
2. Empirical coordinate vectors `configCoord` (`configCoordLp`), empirical sub-probability
   measures `configMeasure` (identified with `subprobFromWeights` on `configCoord`), and càdlàg
   processes `moranCoordProcess` and `moranMeasureProcess`.
3. Macroscopic jump operators `shiftCoord`, transition rates `rateDown` and `rateUp`, macroscopic
   generator `macroGenerator`, and exact intertwining `moranGenerator_mulVec_comp_configCoord`.
4. Macroscopic total mass `totalMass` (`totalMassProcess`), drift-aligned scalar
   `driftAlignedScalar` (`driftAlignedProcess`), coordinate deviation `coordDev`, and projections
   `massProj` (`massProjLp`) and `driftProj` (`driftProjLp`), with idempotence and alignment.

## Main declarations

* `Papers.arxiv_2402_01333.MoranConfig`, `Papers.arxiv_2402_01333.flipAt`,
  `Papers.arxiv_2402_01333.typeOneCount`, `Papers.arxiv_2402_01333.flipRate`,
  `Papers.arxiv_2402_01333.moranGenerator`,
  `Papers.arxiv_2402_01333.isMarkovGenerator_moranGenerator`,
  `Papers.arxiv_2402_01333.moranPath`, `Papers.arxiv_2402_01333.moranLaw`,
  `Papers.arxiv_2402_01333.moranLawDirac`: microscopic quenched Moran CTMC and path laws.
* `Papers.arxiv_2402_01333.configCoord`, `Papers.arxiv_2402_01333.configCoordLp`,
  `Papers.arxiv_2402_01333.configMeasure`,
  `Papers.arxiv_2402_01333.configMeasure_eq_subprobFromWeights_configCoord`,
  `Papers.arxiv_2402_01333.moranCoordProcess`,
  `Papers.arxiv_2402_01333.moranMeasureProcess`: empirical coordinates and measure process.
* `Papers.arxiv_2402_01333.shiftCoord`, `Papers.arxiv_2402_01333.rateDown`,
  `Papers.arxiv_2402_01333.rateUp`, `Papers.arxiv_2402_01333.macroGenerator`,
  `Papers.arxiv_2402_01333.moranGenerator_mulVec_comp_configCoord`: macroscopic generator.
* `Papers.arxiv_2402_01333.totalMass`, `Papers.arxiv_2402_01333.totalMassProcess`,
  `Papers.arxiv_2402_01333.driftAlignedScalar`, `Papers.arxiv_2402_01333.driftAlignedProcess`,
  `Papers.arxiv_2402_01333.coordDev`, `Papers.arxiv_2402_01333.massProj`,
  `Papers.arxiv_2402_01333.driftProj`, `Papers.arxiv_2402_01333.massProj_idem`,
  `Papers.arxiv_2402_01333.driftProj_idem`, `Papers.arxiv_2402_01333.driftProj_massProj`,
  `Papers.arxiv_2402_01333.massProj_driftProj`: macroscopic scalars, deviations, projections.

## Source correspondence

`main.tex`, Sections 1.3, 2.1, 3.1, 3.3, and 3.5:
* Section 1.3 (`Y^N(t)`): `configMeasure`, `moranMeasureProcess`,
  `configMeasure_eq_subprobFromWeights_configCoord`.
* `\label{eq:operT}`, `\label{eq:genL}`: `shiftCoord`, `rateDown`, `rateUp`,
  `macroGenerator`, `moranGenerator_mulVec_comp_configCoord`.
* Section 3.1 (`S^N(t)`, `Š^N(t)`): `totalMass`, `totalMassProcess`, `driftAlignedScalar`,
  `driftAlignedProcess`, `driftAlignedScalar_le_one`.
* `\label{proj}`, `\label{estterm2}`: `massProj`, `massProjLp`, `driftProj`,
  `driftProjLp`, `massProj_idem`, `driftProj_idem`, `driftProj_massProj`, `massProj_driftProj`,
  `massProj_sub_driftProj_eq_driftProj_sub`.
* `\label{del}`: `coordDev`, `sum_coordDev_activeSupport`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Microscopic quenched Moran CTMC on `Fin N → Bool` -/

section MicroscopicMoran

/-- Microscopic configuration space of the two-type Moran model of size `N`: `true` denotes
type `1` and `false` denotes type `0`. -/
abbrev MoranConfig (N : ℕ) : Type := Fin N → Bool

/-- Flip the type of individual `i` in configuration `σ`. -/
def flipAt {N : ℕ} (σ : MoranConfig N) (i : Fin N) : MoranConfig N :=
  Function.update σ i (!σ i)

/-- Definitional expansion of `flipAt`. -/
theorem flipAt_def {N : ℕ} (σ : MoranConfig N) (i : Fin N) :
    flipAt σ i = Function.update σ i (!σ i) := by rfl

/-- Evaluation of `flipAt σ i` at site `j`. -/
@[simp, grind =]
theorem flipAt_apply {N : ℕ} (σ : MoranConfig N) (i j : Fin N) :
    flipAt σ i j = if j = i then !σ i else σ j := by
  rw [flipAt_def]; by_cases h : j = i <;> simp [h]

/-- Flipping twice at the same site `i` restores `σ`. -/
@[simp]
theorem flipAt_flipAt {N : ℕ} (σ : MoranConfig N) (i : Fin N) :
    flipAt (flipAt σ i) i = σ := by ext j; by_cases h : j = i <;> simp [h]

/-- Flipping at site `i` produces a strictly different configuration. -/
theorem flipAt_ne_self {N : ℕ} (σ : MoranConfig N) (i : Fin N) : flipAt σ i ≠ σ := by
  intro h; have hi := congrFun h i; simp at hi

/-- Flipping at two distinct sites yields distinct configurations. -/
theorem flipAt_injective {N : ℕ} (σ : MoranConfig N) : Function.Injective (flipAt σ) := by
  intro i j hij; by_contra hne; have hi := congrFun hij i; simp [hne] at hi

/-- Total number of type-`1` (`true`) individuals in configuration `σ`. -/
def typeOneCount {N : ℕ} (σ : MoranConfig N) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ σ i = true).card

/-- Definitional expansion of `typeOneCount`. -/
theorem typeOneCount_def {N : ℕ} (σ : MoranConfig N) :
    typeOneCount σ = (Finset.univ.filter fun i : Fin N ↦ σ i = true).card := by rfl

/-- `typeOneCount σ` is at most `N`. -/
theorem typeOneCount_le {N : ℕ} (σ : MoranConfig N) : typeOneCount σ ≤ N := by
  rw [typeOneCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Total number of type-`0` (`false`) individuals plus `typeOneCount σ` equals `N`. -/
theorem card_typeZero_add_typeOneCount {N : ℕ} (σ : MoranConfig N) :
    (Finset.univ.filter fun i : Fin N ↦ σ i = false).card + typeOneCount σ = N := by
  rw [typeOneCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ σ i = false)
      (Finset.univ.filter fun i : Fin N ↦ σ i = true) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i : Fin N ↦ σ i = false) ∪
      (Finset.univ.filter fun i : Fin N ↦ σ i = true) = Finset.univ := by ext i; simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- Single-site flip rate `R_i * #{j | σ j = !σ i}` in time-scaled (`N t`) Moran dynamics. -/
def flipRate (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (i : Fin N) : ℝ :=
  R i.val * ((Finset.univ.filter fun j : Fin N ↦ σ j = !σ i).card : ℝ)

/-- Definitional expansion of `flipRate`. -/
theorem flipRate_def (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (i : Fin N) :
    flipRate N R σ i =
      R i.val * ((Finset.univ.filter fun j : Fin N ↦ σ j = !σ i).card : ℝ) := by rfl

/-- Nonnegativity of `flipRate` when `0 ≤ R i`. -/
theorem flipRate_nonneg {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, 0 ≤ R i)
    (σ : MoranConfig N) (i : Fin N) : 0 ≤ flipRate N R σ i := by
  rw [flipRate_def]; exact mul_nonneg (hR i.val i.isLt) (Nat.cast_nonneg _)

/-- Microscopic Markov generator matrix of the quenched two-type Moran CTMC on `Fin N → Bool`. -/
def moranGenerator (N : ℕ) (R : ℕ → ℝ) : Matrix (MoranConfig N) (MoranConfig N) ℝ :=
  Matrix.of fun σ τ ↦
    if τ = σ then -(∑ i : Fin N, flipRate N R σ i)
    else if h : ∃ i : Fin N, τ = flipAt σ i then flipRate N R σ h.choose else 0

/-- Definitional expansion of `moranGenerator`. -/
theorem moranGenerator_def (N : ℕ) (R : ℕ → ℝ) (σ τ : MoranConfig N) :
    moranGenerator N R σ τ =
      if τ = σ then -(∑ i : Fin N, flipRate N R σ i)
      else if h : ∃ i : Fin N, τ = flipAt σ i then flipRate N R σ h.choose else 0 := by rfl

/-- Diagonal entry of `moranGenerator N R`. -/
@[simp, grind =]
theorem moranGenerator_diag (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    moranGenerator N R σ σ = -(∑ i : Fin N, flipRate N R σ i) := by
  rw [moranGenerator_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Single-flip off-diagonal entry of `moranGenerator N R`. -/
@[simp, grind =]
theorem moranGenerator_flipAt (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (i : Fin N) :
    moranGenerator N R σ (flipAt σ i) = flipRate N R σ i := by
  rw [moranGenerator_def, ite_eq_right_iff.mpr fun h ↦ absurd h (flipAt_ne_self σ i)]
  have hex : ∃ j : Fin N, flipAt σ i = flipAt σ j := ⟨i, rfl⟩
  rw [dite_eq_left hex]; congr 1; exact (flipAt_injective σ hex.choose_spec).symm

/-- Off-diagonal entry of `moranGenerator N R` when `τ` is neither `σ` nor a single flip of `σ`. -/
theorem moranGenerator_eq_zero_of_ne (N : ℕ) (R : ℕ → ℝ) {σ τ : MoranConfig N}
    (hne : τ ≠ σ) (hno : ∀ i : Fin N, τ ≠ flipAt σ i) : moranGenerator N R σ τ = 0 := by
  rw [moranGenerator_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    dite_eq_right fun ⟨i, hi⟩ ↦ hno i hi]

/-- Action of `moranGenerator N R` on any observable `g : MoranConfig N → ℝ`. -/
theorem moranGenerator_mulVec (N : ℕ) (R : ℕ → ℝ) (g : MoranConfig N → ℝ) (σ : MoranConfig N) :
    (moranGenerator N R *ᵥ g) σ =
      ∑ i : Fin N, flipRate N R σ i * (g (flipAt σ i) - g σ) := by
  classical
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
    moranGenerator_diag]
  have hsub : Finset.univ.image (flipAt σ) ⊆ Finset.univ.erase σ := fun τ hτ ↦ by
    rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨flipAt_ne_self σ i, Finset.mem_univ _⟩
  have hoff : ∑ τ ∈ Finset.univ.erase σ, moranGenerator N R σ τ * g τ =
      ∑ τ ∈ Finset.univ.image (flipAt σ), moranGenerator N R σ τ * g τ := by
    refine (Finset.sum_subset hsub fun τ hτ hnot ↦ ?_).symm
    rw [moranGenerator_eq_zero_of_ne N R (Finset.mem_erase.mp hτ).1
      (fun i hi ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)), zero_mul]
  rw [hoff, Finset.sum_image fun i _ j _ hij ↦ flipAt_injective σ hij]
  simp_rw [moranGenerator_flipAt, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- When `∀ i < N, 0 ≤ R i`, `moranGenerator N R` is a Markov generator. -/
theorem isMarkovGenerator_moranGenerator {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, 0 ≤ R i) :
    (moranGenerator N R).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun σ τ hne ↦ ?_, fun σ ↦ ?_⟩
  · rw [moranGenerator_def, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    split_ifs with h
    · exact flipRate_nonneg hR σ h.choose
    · exact le_rfl
  · have hmul := moranGenerator_mulVec N R (fun _ ↦ (1 : ℝ)) σ
    simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, Finset.sum_const_zero]
      at hmul
    exact hmul

/-- Canonical càdlàg sample path of the microscopic quenched Moran CTMC of size `N`. -/
def moranPath (N : ℕ) (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : MoranConfig N :=
  uniformizedCTMC t ω

/-- Definitional expansion of `moranPath`. -/
theorem moranPath_def (N : ℕ) (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranPath N t ω = uniformizedCTMC t ω := by rfl

/-- At time `t = 0`, `moranPath N 0 ω = ω.2 0` for every `ω`. -/
@[simp, grind =]
theorem moranPath_zero (N : ℕ) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranPath N 0 ω = ω.2 0 := by rw [moranPath_def]; exact uniformizedCTMC_zero ω

/-- Joint measurability of `(t, ω) ↦ moranPath N t ω`. -/
theorem measurable_moranPath (N : ℕ) :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦ moranPath N p.1 p.2) := by
  simpa only [moranPath_def] using measurable_uniformizedCTMC

/-- Fixed-time measurability of `ω ↦ moranPath N t ω`. -/
@[fun_prop]
theorem measurable_moranPath_eval (N : ℕ) (t : ℝ≥0) : Measurable (moranPath N t) :=
  (measurable_moranPath N).comp (measurable_const.prodMk measurable_id)

/-- Every observable composed with `moranPath N · ω` is càdlàg. -/
theorem isCadlag_comp_moranPath {E : Type*} [TopologicalSpace E] (N : ℕ)
    (φ : MoranConfig N → E) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ φ (moranPath N t ω)) := by
  simpa only [moranPath_def] using isCadlag_comp_uniformizedCTMC φ ω

/-- Canonical path law of the microscopic quenched Moran CTMC started from initial law `μ₀` on
`MoranConfig N` (zero when some resampling rate on `Fin N` is negative). -/
def moranLaw (N : ℕ) (R : ℕ → ℝ) (μ₀ : Measure (MoranConfig N)) :
    Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) := by
  classical
  exact if hR : ∀ i < N, 0 ≤ R i then
    uniformizedCTMCLaw (moranGenerator N R) (isMarkovGenerator_moranGenerator hR) μ₀
  else 0

/-- Definitional expansion of `moranLaw`. -/
theorem moranLaw_def (N : ℕ) (R : ℕ → ℝ) (μ₀ : Measure (MoranConfig N)) :
    moranLaw N R μ₀ =
      (by classical
        exact if hR : ∀ i < N, 0 ≤ R i then
          uniformizedCTMCLaw (moranGenerator N R) (isMarkovGenerator_moranGenerator hR) μ₀
        else 0) := by rfl

/-- When `∀ i < N, 0 ≤ R i`, `moranLaw N R μ₀` equals `uniformizedCTMCLaw` for `moranGenerator`. -/
theorem moranLaw_of_nonneg {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, 0 ≤ R i)
    (μ₀ : Measure (MoranConfig N)) :
    moranLaw N R μ₀ =
      uniformizedCTMCLaw (moranGenerator N R) (isMarkovGenerator_moranGenerator hR) μ₀ := by
  classical
  rw [moranLaw_def, dite_eq_left hR]

/-- For nonnegative rates and a probability initial law `μ₀`, `moranLaw N R μ₀` is a probability
measure. -/
theorem isProbabilityMeasure_moranLaw {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, 0 ≤ R i)
    (μ₀ : Measure (MoranConfig N)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (moranLaw N R μ₀) := by rw [moranLaw_of_nonneg hR]; infer_instance

/-- Canonical path law of the microscopic quenched Moran CTMC started at `σ₀ : MoranConfig N`. -/
def moranLawDirac (N : ℕ) (R : ℕ → ℝ) (σ₀ : MoranConfig N) :
    Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) := moranLaw N R (Measure.dirac σ₀)

/-- Definitional expansion of `moranLawDirac`. -/
theorem moranLawDirac_def (N : ℕ) (R : ℕ → ℝ) (σ₀ : MoranConfig N) :
    moranLawDirac N R σ₀ = moranLaw N R (Measure.dirac σ₀) := by rfl

/-- When `∀ i < N, 0 ≤ R i`, `moranLawDirac N R σ₀` equals `uniformizedCTMCLawDirac`. -/
theorem moranLawDirac_of_nonneg {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, 0 ≤ R i)
    (σ₀ : MoranConfig N) :
    moranLawDirac N R σ₀ =
      uniformizedCTMCLawDirac (moranGenerator N R) (isMarkovGenerator_moranGenerator hR) σ₀ := by
  rw [moranLawDirac_def, moranLaw_of_nonneg hR, uniformizedCTMCLawDirac_def]

/-- For nonnegative rates, `moranLawDirac N R σ₀` is a probability measure. -/
theorem isProbabilityMeasure_moranLawDirac {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, 0 ≤ R i)
    (σ₀ : MoranConfig N) : IsProbabilityMeasure (moranLawDirac N R σ₀) := by
  rw [moranLawDirac_def]; exact isProbabilityMeasure_moranLaw hR (Measure.dirac σ₀)

end MicroscopicMoran

/-! ### 2. Empirical coordinates, `ℓ²` embedding, and sub-probability measure process -/

section EmpiricalCoordinates

/-- Empirical fraction `Y^N_k(σ) = N⁻¹ #{i ∈ Fin N | σ i = true ∧ R i = r k}` of type-`1`
individuals carrying resampling rate `r k`. -/
def configCoord (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (k : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k).card : ℝ) / (N : ℝ)

/-- Definitional expansion of `configCoord`. -/
theorem configCoord_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (k : ℕ) :
    configCoord r N R σ k =
      (by classical
        exact ((Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k).card : ℝ) /
          (N : ℝ)) := by rfl

/-- `configCoord r N R σ k` is nonnegative. -/
theorem configCoord_nonneg (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (k : ℕ) :
    0 ≤ configCoord r N R σ k := by
  classical
  rw [configCoord_def]; positivity

/-- `configCoord r N R σ k` is bounded above by `empWeight r N R k`. -/
theorem configCoord_le_empWeight (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (k : ℕ) :
    configCoord r N R σ k ≤ empWeight r N R k := by
  classical
  rw [configCoord_def, empWeight_def, empCount_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hcard : (Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k).card ≤
      ((Finset.range N).filter fun i ↦ R i = r k).card :=
    Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        at hi ⊢
      exact ⟨i.isLt, hi.2⟩) (fun _ _ _ _ hij ↦ Fin.ext hij)
  exact_mod_cast hcard

/-- Outside `activeSupport r N R`, `configCoord r N R σ k = 0` when `r` is injective. -/
theorem configCoord_eq_zero_of_not_mem_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (σ : MoranConfig N) {k : ℕ} (hk : k ∉ activeSupport r N R) :
    configCoord r N R σ k = 0 :=
  le_antisymm ((configCoord_le_empWeight r N R σ k).trans
    (empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk).le) (configCoord_nonneg r N R σ k)

/-- For injective `r`, `configCoord r N R σ` is finitely supported and hence summable. -/
theorem summable_configCoord {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) : Summable (configCoord r N R σ) :=
  summable_of_ne_finset_zero (s := activeSupport r N R) fun _ hk ↦
    configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hk

/-- Sum of `configCoord r N R σ k` over `activeSupport r N R` equals `typeOneCount σ / N`. -/
theorem sum_configCoord_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (σ : MoranConfig N) :
    ∑ k ∈ activeSupport r N R, configCoord r N R σ k = (typeOneCount σ : ℝ) / (N : ℝ) := by
  classical
  simp_rw [configCoord_def, ← Finset.sum_div, ← Nat.cast_sum]; congr 1
  rw [← Finset.card_biUnion]
  · congr 1; rw [typeOneCount_def]; congr 1; ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, _, hσ, _⟩ ↦ hσ, fun hσ ↦ ?_⟩
    obtain ⟨k, hk⟩ := hR i.val i.isLt
    exact ⟨k, mem_activeSupport_of_eq hr_inj i.isLt hk.symm, hσ, hk.symm⟩
  · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hr_inj (hi₁.2.symm.trans hi₂.2))

/-- Total mass of `configCoord r N R σ` over `activeSupport r N R` is at most `1`. -/
theorem sum_configCoord_activeSupport_le_one {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (σ : MoranConfig N) :
    ∑ k ∈ activeSupport r N R, configCoord r N R σ k ≤ 1 := by
  rw [sum_configCoord_activeSupport hr_inj hR σ]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast typeOneCount_le σ

/-- `configCoord r N R σ` is finitely supported, hence belongs to `ℓ²(ℕ)`. -/
theorem memℓp_configCoord {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) : Memℓp (configCoord r N R σ) 2 := by
  have h0 : Memℓp (configCoord r N R σ) 0 := by
    rw [memℓp_zero_iff]
    refine (activeSupport r N R).finite_toSet.subset fun k hk ↦ ?_
    by_contra hnot; exact hk (configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hnot)
  exact h0.of_exponent_ge (by norm_num)

/-- Empirical coordinate vector `configCoord r N R σ` as an element of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def configCoordLp {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨configCoord r N R σ, memℓp_configCoord hr_inj N R σ⟩

/-- Definitional expansion of `configCoordLp`. -/
theorem configCoordLp_def {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    (configCoordLp hr_inj N R σ : ℕ → ℝ) = configCoord r N R σ := by rfl

/-- Coordinate evaluation of `configCoordLp`. -/
@[simp, grind =]
theorem configCoordLp_apply {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (k : ℕ) :
    configCoordLp hr_inj N R σ k = configCoord r N R σ k := by rfl

/-- When `∀ i < N, R i ∈ Set.range r`, `‖configCoordLp hr_inj N R σ‖ ≤ 1`. -/
theorem norm_configCoordLp_le_one {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (σ : MoranConfig N) :
    ‖configCoordLp hr_inj N R σ‖ ≤ 1 := by
  rw [lp2_norm_eq_sqrt, Real.sqrt_le_one, tsum_eq_sum fun k hk ↦ by
    rw [configCoordLp_apply, configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hk,
      zero_pow two_ne_zero]]
  simp_rw [configCoordLp_apply]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_configCoord_activeSupport_le_one hr_inj hR σ)
  have h1 := (configCoord_le_empWeight r N R σ k).trans (empWeight_le_one r N R k)
  nlinarith [configCoord_nonneg r N R σ k]

private lemma isFiniteMeasure_configMeasure_raw (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    IsFiniteMeasure ((N : ℝ≥0∞)⁻¹ •
      ∑ i : Fin N, if σ i = true then Measure.dirac (R i.val) else 0) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  have hle : (∑ i : Fin N, (if σ i = true then Measure.dirac (R i.val) else 0) univ) ≤
      ∑ _i : Fin N, (1 : ℝ≥0∞) :=
    Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hle zero_le).trans_eq ?_) ENNReal.one_lt_top
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)]

/-- Empirical sub-probability measure `Y^N(σ) = N⁻¹ ∑_{i ∈ Fin N} 1_{σ_i = 1} δ_{R_i}` of the
resampling rates of type-`1` individuals, as a `FiniteMeasure ℝ`. -/
def configMeasure (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) : FiniteMeasure ℝ :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, if σ i = true then Measure.dirac (R i.val) else 0,
    isFiniteMeasure_configMeasure_raw N R σ⟩

/-- Definitional expansion of `configMeasure` on `Measure ℝ`. -/
theorem configMeasure_def (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    (configMeasure N R σ : Measure ℝ) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, if σ i = true then Measure.dirac (R i.val) else 0 := by rfl

/-- Coercion of `configMeasure N R σ` to `Measure ℝ`. -/
@[simp, grind =]
theorem toMeasure_configMeasure (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    (configMeasure N R σ : Measure ℝ) =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, if σ i = true then Measure.dirac (R i.val) else 0 := by rfl

/-- Total mass of `configMeasure N R σ` is at most `1`. -/
theorem configMeasure_univ_le_one (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) :
    (configMeasure N R σ : Measure ℝ) univ ≤ 1 := by
  simp only [toMeasure_configMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · calc (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N, (if σ i = true then Measure.dirac (R i.val) else 0) univ)
        ≤ (N : ℝ≥0∞)⁻¹ * (∑ _i : Fin N, (1 : ℝ≥0∞)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp) zero_le
      _ = 1 := by
        simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)]

/-- Identification of `configMeasure N R σ` with `subprobFromWeights` applied to
`configCoord r N R σ` whenever `r` is injective and `∀ i < N, R i ∈ Set.range r`. -/
theorem configMeasure_eq_subprobFromWeights_configCoord {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (σ : MoranConfig N) :
    configMeasure N R σ =
      subprobFromWeights r (configCoord r N R σ) (configCoord_nonneg r N R σ)
        (summable_configCoord hr_inj N R σ) := by
  classical
  apply FiniteMeasure.toMeasure_injective; ext s hs
  rw [toMeasure_configMeasure, subprobFromWeights_apply _ _ _ _ hs, tsum_eq_sum fun k hk ↦ by
    rw [configCoord_eq_zero_of_not_mem_activeSupport hr_inj σ hk, ENNReal.ofReal_zero, zero_mul]]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpart : (Finset.univ : Finset (Fin N)) =
        (activeSupport r N R).biUnion fun k ↦
          Finset.univ.filter fun i : Fin N ↦ R i.val = r k := by
      ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      obtain ⟨k, hk⟩ := hR i.val i.isLt
      exact ⟨k, mem_activeSupport_of_eq hr_inj i.isLt hk.symm, hk.symm⟩
    have hdisj : Set.PairwiseDisjoint (activeSupport r N R : Set ℕ)
        (fun k ↦ Finset.univ.filter fun i : Fin N ↦ R i.val = r k) := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hr_inj (hi₁.symm.trans hi₂))
    rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [configCoord_def, ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm _ (N : ℝ≥0∞)⁻¹, mul_assoc]; congr 1
    have hsub : (Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k) ⊆
        Finset.univ.filter fun i : Fin N ↦ R i.val = r k :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R i.val = r k),
          (if σ i = true then Measure.dirac (R i.val) else 0) s =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ σ i = true ∧ R i.val = r k),
          s.indicator 1 (r k) := by
      rw [← Finset.sum_subset hsub fun i hi hnot ↦ by
        have hσf : σ i ≠ true := fun hσt ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσt, (Finset.mem_filter.mp hi).2⟩)
        simp [hσf]]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨_, hσt, hRi⟩ := Finset.mem_filter.mp hi
      simp [hσt, hRi, Measure.dirac_apply' _ hs]
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]

/-- The vector-valued empirical coordinate process `t ↦ configCoord r N R (moranPath N t ω)`. -/
def moranCoordProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : ℕ → ℝ := configCoord r N R (moranPath N t ω)

/-- Definitional expansion of `moranCoordProcess`. -/
theorem moranCoordProcess_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranCoordProcess r N R t ω = configCoord r N R (moranPath N t ω) := by rfl

/-- Coordinate evaluation of `moranCoordProcess`. -/
@[simp, grind =]
theorem moranCoordProcess_apply (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) (k : ℕ) :
    moranCoordProcess r N R t ω k = configCoord r N R (moranPath N t ω) k := by rfl

/-- At `t = 0`, `moranCoordProcess r N R 0 ω = configCoord r N R (ω.2 0)`. -/
@[simp, grind =]
theorem moranCoordProcess_zero (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranCoordProcess r N R 0 ω = configCoord r N R (ω.2 0) := by
  rw [moranCoordProcess_def, moranPath_zero]

/-- The measure-valued empirical process `t ↦ configMeasure N R (moranPath N t ω)`. -/
def moranMeasureProcess (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : FiniteMeasure ℝ := configMeasure N R (moranPath N t ω)

/-- Definitional expansion of `moranMeasureProcess`. -/
theorem moranMeasureProcess_def (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranMeasureProcess N R t ω = configMeasure N R (moranPath N t ω) := by rfl

/-- At `t = 0`, `moranMeasureProcess N R 0 ω = configMeasure N R (ω.2 0)`. -/
@[simp, grind =]
theorem moranMeasureProcess_zero (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    moranMeasureProcess N R 0 ω = configMeasure N R (ω.2 0) := by
  rw [moranMeasureProcess_def, moranPath_zero]

/-- Every sample path of `moranMeasureProcess` is càdlàg in `FiniteMeasure ℝ`. -/
theorem isCadlag_moranMeasureProcess (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ moranMeasureProcess N R t ω) := by
  simpa only [moranMeasureProcess_def] using isCadlag_comp_moranPath N (configMeasure N R) ω

/-- Every sample path of `moranCoordProcess` is càdlàg in `ℕ → ℝ`. -/
theorem isCadlag_moranCoordProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ moranCoordProcess r N R t ω) := by
  simpa only [moranCoordProcess_def] using isCadlag_comp_moranPath N (configCoord r N R) ω

/-- Joint measurability of `(t, ω) ↦ moranCoordProcess r N R t ω`. -/
theorem measurable_moranCoordProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦
      moranCoordProcess r N R p.1 p.2) := by
  simp_rw [moranCoordProcess_def]
  exact (Measurable.of_discrete (f := configCoord r N R)).comp (measurable_moranPath N)

/-- Fixed-time measurability of `ω ↦ moranCoordProcess r N R t ω`. -/
theorem measurable_moranCoordProcess_eval (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0) :
    Measurable (moranCoordProcess r N R t) :=
  (Measurable.of_discrete (f := configCoord r N R)).comp (measurable_moranPath_eval N t)

/-- Joint measurability of `(t, ω) ↦ moranMeasureProcess N R t ω`. -/
theorem measurable_moranMeasureProcess (N : ℕ) (R : ℕ → ℝ) :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦
      moranMeasureProcess N R p.1 p.2) := by
  simp_rw [moranMeasureProcess_def]
  exact (Measurable.of_discrete (f := configMeasure N R)).comp (measurable_moranPath N)

/-- Fixed-time measurability of `ω ↦ moranMeasureProcess N R t ω`. -/
theorem measurable_moranMeasureProcess_eval (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0) :
    Measurable (moranMeasureProcess N R t) :=
  (Measurable.of_discrete (f := configMeasure N R)).comp (measurable_moranPath_eval N t)

end EmpiricalCoordinates

/-! ### 3. Macroscopic jump operators, generator, and micro-to-macro bridge -/

section MacroscopicGenerator

/-- Coordinate jump operator `T^{k, Δ} y = y + (Δ / N) e_k`. -/
def shiftCoord (N : ℕ) (k : ℕ) (Δ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  Function.update y k (y k + Δ / (N : ℝ))

/-- Definitional expansion of `shiftCoord`. -/
theorem shiftCoord_def (N : ℕ) (k : ℕ) (Δ : ℝ) (y : ℕ → ℝ) :
    shiftCoord N k Δ y = Function.update y k (y k + Δ / (N : ℝ)) := by rfl

/-- Evaluation of `shiftCoord N k Δ y` at coordinate `l`. -/
@[simp, grind =]
theorem shiftCoord_apply (N : ℕ) (k : ℕ) (Δ : ℝ) (y : ℕ → ℝ) (l : ℕ) :
    shiftCoord N k Δ y l = if l = k then y k + Δ / (N : ℝ) else y l := by
  rw [shiftCoord_def]; by_cases h : l = k <;> simp [h]

/-- Macroscopic downward transition rate `R^{k, -1}(y) = r_k y_k (1 - ∑_{l ∈ N_R} y_l)`. -/
def rateDown (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) : ℝ :=
  r k * y k * (1 - ∑ l ∈ activeSupport r N R, y l)

/-- Definitional expansion of `rateDown`. -/
theorem rateDown_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) :
    rateDown r N R k y = r k * y k * (1 - ∑ l ∈ activeSupport r N R, y l) := by rfl

/-- Macroscopic upward transition rate `R^{k, +1}(y) = r_k (n^N_k - y_k) (∑_{l ∈ N_R} y_l)`. -/
def rateUp (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) : ℝ :=
  r k * (empWeight r N R k - y k) * (∑ l ∈ activeSupport r N R, y l)

/-- Definitional expansion of `rateUp`. -/
theorem rateUp_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (k : ℕ) (y : ℕ → ℝ) :
    rateUp r N R k y = r k * (empWeight r N R k - y k) * (∑ l ∈ activeSupport r N R, y l) := by
  rfl

/-- Macroscopic infinitesimal generator `L^N` of the empirical vector process. -/
def macroGenerator (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (f : (ℕ → ℝ) → ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ k ∈ activeSupport r N R,
    (rateUp r N R k y * (f (shiftCoord N k 1 y) - f y) +
      rateDown r N R k y * (f (shiftCoord N k (-1) y) - f y)) * (N : ℝ) ^ 2

/-- Definitional expansion of `macroGenerator`. -/
theorem macroGenerator_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (f : (ℕ → ℝ) → ℝ) (y : ℕ → ℝ) :
    macroGenerator r N R f y =
      ∑ k ∈ activeSupport r N R,
        (rateUp r N R k y * (f (shiftCoord N k 1 y) - f y) +
          rateDown r N R k y * (f (shiftCoord N k (-1) y) - f y)) * (N : ℝ) ^ 2 := by rfl

private lemma configCoord_flipAt_ne {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (σ : MoranConfig N) {i : Fin N} {k l : ℕ}
    (hRi : R i.val = r k) (hlk : l ≠ k) :
    configCoord r N R (flipAt σ i) l = configCoord r N R σ l := by
  classical
  have hset : (Finset.univ.filter fun j : Fin N ↦ flipAt σ i j = true ∧ R j.val = r l) =
      Finset.univ.filter fun j : Fin N ↦ σ j = true ∧ R j.val = r l := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipAt_apply]
    by_cases hji : j = i
    · subst hji; simp [show R j.val ≠ r l by rw [hRi]; exact fun h ↦ hlk (hr_inj h).symm]
    · simp [hji]
  rw [configCoord_def, configCoord_def, hset]

private lemma configCoord_flipAt_of_true {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (σ : MoranConfig N) {i : Fin N} {k : ℕ}
    (hσi : σ i = true) (hRi : R i.val = r k) :
    configCoord r N R (flipAt σ i) = shiftCoord N k (-1) (configCoord r N R σ) := by
  classical
  funext l; rw [shiftCoord_apply]
  by_cases hlk : l = k
  · subst hlk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, configCoord_def, configCoord_def]
    have hset : (Finset.univ.filter fun j : Fin N ↦ flipAt σ i j = true ∧ R j.val = r l) =
        (Finset.univ.filter fun j : Fin N ↦ σ j = true ∧ R j.val = r l).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipAt_apply]
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    have hmem : i ∈ Finset.univ.filter fun j : Fin N ↦ σ j = true ∧ R j.val = r l := by
      simp [hσi, hRi]
    rw [hset, Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.one_le_card.mpr ⟨i, hmem⟩),
      Nat.cast_one]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlk]; exact configCoord_flipAt_ne hr_inj σ hRi hlk

private lemma configCoord_flipAt_of_false {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} {R : ℕ → ℝ} (σ : MoranConfig N) {i : Fin N} {k : ℕ}
    (hσi : σ i = false) (hRi : R i.val = r k) :
    configCoord r N R (flipAt σ i) = shiftCoord N k 1 (configCoord r N R σ) := by
  classical
  funext l; rw [shiftCoord_apply]
  by_cases hlk : l = k
  · subst hlk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, configCoord_def, configCoord_def]
    have hset : (Finset.univ.filter fun j : Fin N ↦ flipAt σ i j = true ∧ R j.val = r l) =
        insert i (Finset.univ.filter fun j : Fin N ↦ σ j = true ∧ R j.val = r l) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        flipAt_apply]
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
    have hnot : i ∉ Finset.univ.filter fun j : Fin N ↦ σ j = true ∧ R j.val = r l := by simp [hσi]
    rw [hset, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlk]; exact configCoord_flipAt_ne hr_inj σ hRi hlk

private lemma card_false_and_rate_eq {N : ℕ} (R : ℕ → ℝ) (σ : MoranConfig N) (r : ℕ → ℝ) (k : ℕ) :
    ((Finset.univ.filter fun i : Fin N ↦ σ i = false ∧ R i.val = r k).card : ℝ) =
      (N : ℝ) * (empWeight r N R k - configCoord r N R σ k) := by
  classical
  by_cases hN : N = 0
  · subst hN; simp [configCoord_def]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [empWeight_def, configCoord_def, ← sub_div, mul_div_cancel₀ _ hN0]
    have hcard_total : (Finset.univ.filter fun i : Fin N ↦ R i.val = r k).card =
        empCount r N R k := by
      rw [empCount_def]
      refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ hij ↦ Fin.ext hij)
        fun m hm ↦ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩, rfl⟩
    have hsplit : (Finset.univ.filter fun i : Fin N ↦ σ i = false ∧ R i.val = r k).card +
        (Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k).card =
          (Finset.univ.filter fun i : Fin N ↦ R i.val = r k).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Bool.false_ne_true (h1.1.symm.trans h2.1))]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases σ i <;> simp
    rw [← hcard_total, ← hsplit, Nat.cast_add]; ring

/-- Exact micro-to-macro generator intertwining: for `N ≥ 1`, injective `r`, and `R` taking values
in `Set.range r` on `[N]`, `moranGenerator` on `f ∘ configCoord` equals `macroGenerator`. -/
theorem moranGenerator_mulVec_comp_configCoord {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r)
    (f : (ℕ → ℝ) → ℝ) (σ : MoranConfig N) :
    (moranGenerator N R *ᵥ fun τ ↦ f (configCoord r N R τ)) σ =
      macroGenerator r N R f (configCoord r N R σ) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [moranGenerator_mulVec, macroGenerator_def]
  set y : ℕ → ℝ := configCoord r N R σ
  have hsum_y : ∑ l ∈ activeSupport r N R, y l = (typeOneCount σ : ℝ) / (N : ℝ) :=
    sum_configCoord_activeSupport hr_inj hR σ
  have hcard_false : ((Finset.univ.filter fun j : Fin N ↦ σ j = false).card : ℝ) =
      (N : ℝ) * (1 - ∑ l ∈ activeSupport r N R, y l) := by
    have haddR : ((Finset.univ.filter fun j : Fin N ↦ σ j = false).card : ℝ) +
        (typeOneCount σ : ℝ) = (N : ℝ) := by exact_mod_cast card_typeZero_add_typeOneCount σ
    rw [hsum_y]; field_simp; linarith
  have hcard_true : ((Finset.univ.filter fun j : Fin N ↦ σ j = true).card : ℝ) =
      (N : ℝ) * (∑ l ∈ activeSupport r N R, y l) := by
    rw [hsum_y, typeOneCount_def, mul_div_cancel₀ _ hN0]
  have hpart : (Finset.univ : Finset (Fin N)) =
      (activeSupport r N R).biUnion fun k ↦ Finset.univ.filter fun i : Fin N ↦ R i.val = r k := by
    ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    obtain ⟨k, hk⟩ := hR i.val i.isLt
    exact ⟨k, mem_activeSupport_of_eq hr_inj i.isLt hk.symm, hk.symm⟩
  have hdisj : Set.PairwiseDisjoint (activeSupport r N R : Set ℕ)
      (fun k ↦ Finset.univ.filter fun i : Fin N ↦ R i.val = r k) := by
    intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hr_inj (hi₁.symm.trans hi₂))
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit_k : (Finset.univ.filter fun i : Fin N ↦ R i.val = r k) =
      (Finset.univ.filter fun i : Fin N ↦ σ i = false ∧ R i.val = r k) ∪
        (Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases σ i <;> simp
  rw [hsplit_k, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Bool.false_ne_true (h1.1.symm.trans h2.1))]
  have hup_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ σ i = false ∧ R i.val = r k),
        flipRate N R σ i * (f (configCoord r N R (flipAt σ i)) - f y) =
      rateUp r N R k y * (f (shiftCoord N k 1 y) - f y) * (N : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [flipRate_def, hi.2, hi.1, Bool.not_false, hcard_true,
        configCoord_flipAt_of_false hr_inj σ hi.1 hi.2],
      Finset.sum_const, nsmul_eq_mul, card_false_and_rate_eq R σ r k, rateUp_def]; ring
  have hdown_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ σ i = true ∧ R i.val = r k),
        flipRate N R σ i * (f (configCoord r N R (flipAt σ i)) - f y) =
      rateDown r N R k y * (f (shiftCoord N k (-1) y) - f y) * (N : ℝ) ^ 2 := by
    have hcard_yk : ((Finset.univ.filter fun i : Fin N ↦ σ i = true ∧ R i.val = r k).card : ℝ) =
        (N : ℝ) * y k := by simp only [y, configCoord_def]; exact (mul_div_cancel₀ _ hN0).symm
    rw [Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [flipRate_def, hi.2, hi.1, Bool.not_true, hcard_false,
        configCoord_flipAt_of_true hr_inj σ hi.1 hi.2],
      Finset.sum_const, nsmul_eq_mul, hcard_yk, rateDown_def]; ring
  rw [hup_sum, hdown_sum]; ring

end MacroscopicGenerator

/-! ### 4. Macroscopic total mass, drift-aligned scalar, deviations, and projections -/

section MacroscopicProjections

/-- Total mass `s(y) = ∑_{k ∈ N_R} y_k` over the active rate support. -/
def totalMass (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℝ := ∑ k ∈ activeSupport r N R, y k

/-- Definitional expansion of `totalMass`. -/
theorem totalMass_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    totalMass r N R y = ∑ k ∈ activeSupport r N R, y k := by rfl

/-- Nonnegativity of `totalMass` when active coordinates are nonnegative. -/
theorem totalMass_nonneg {r : ℕ → ℝ} {N : ℕ} {R : ℕ → ℝ} {y : ℕ → ℝ}
    (hy : ∀ k ∈ activeSupport r N R, 0 ≤ y k) : 0 ≤ totalMass r N R y := by
  rw [totalMass_def]; exact Finset.sum_nonneg hy

/-- `totalMass` of `empWeight` equals `1`. -/
theorem totalMass_empWeight {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    totalMass r N R (empWeight r N R) = 1 := by
  rw [totalMass_def]; exact sum_empWeight_activeSupport hr_inj hN hR

/-- Upper bound `totalMass r N R y ≤ 1` when `y k ≤ empWeight r N R k` on `activeSupport`. -/
theorem totalMass_le_one {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : ∀ k ∈ activeSupport r N R, y k ≤ empWeight r N R k) : totalMass r N R y ≤ 1 := by
  rw [totalMass_def]
  exact (Finset.sum_le_sum hy).trans_eq (sum_empWeight_activeSupport hr_inj hN hR)

/-- Linearity of `totalMass` under scalar multiplication. -/
theorem totalMass_smul (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (c : ℝ) (y : ℕ → ℝ) :
    totalMass r N R (c • y) = c * totalMass r N R y := by simp [totalMass_def, Finset.mul_sum]

/-- Linearity of `totalMass` under subtraction. -/
theorem totalMass_sub (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y₁ y₂ : ℕ → ℝ) :
    totalMass r N R (y₁ - y₂) = totalMass r N R y₁ - totalMass r N R y₂ := by
  simp [totalMass_def, Finset.sum_sub_distrib]

/-- Change in `totalMass` under an active coordinate jump `shiftCoord N k Δ y`. -/
theorem totalMass_shiftCoord {r : ℕ → ℝ} {N k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ activeSupport r N R) (Δ : ℝ) (y : ℕ → ℝ) :
    totalMass r N R (shiftCoord N k Δ y) = totalMass r N R y + Δ / (N : ℝ) := by
  classical
  rw [totalMass_def, totalMass_def, ← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk,
    shiftCoord_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [Finset.sum_congr rfl fun l hl ↦ by
    rw [shiftCoord_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1]]; ring

/-- Macroscopic total-mass process `S^N(t) = ∑_{k ∈ N_R} Y^N_k(t)`. -/
def totalMassProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : ℝ := totalMass r N R (moranCoordProcess r N R t ω)

/-- Definitional expansion of `totalMassProcess`. -/
theorem totalMassProcess_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    totalMassProcess r N R t ω = totalMass r N R (moranCoordProcess r N R t ω) := by rfl

/-- Initial value of `totalMassProcess` at `t = 0`. -/
@[simp, grind =]
theorem totalMassProcess_zero (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    totalMassProcess r N R 0 ω = totalMass r N R (configCoord r N R (ω.2 0)) := by
  rw [totalMassProcess_def, moranCoordProcess_zero]

/-- Every sample path of `totalMassProcess` is càdlàg. -/
theorem isCadlag_totalMassProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ totalMassProcess r N R t ω) := by
  simpa only [totalMassProcess_def, moranCoordProcess_def] using
    isCadlag_comp_moranPath N (fun σ ↦ totalMass r N R (configCoord r N R σ)) ω

/-- Joint measurability of `(t, ω) ↦ totalMassProcess r N R t ω`. -/
theorem measurable_totalMassProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦
      totalMassProcess r N R p.1 p.2) := by
  simp_rw [totalMassProcess_def, moranCoordProcess_def]
  exact (Measurable.of_discrete (f := fun σ ↦ totalMass r N R (configCoord r N R σ))).comp
    (measurable_moranPath N)

/-- Fixed-time measurability of `ω ↦ totalMassProcess r N R t ω`. -/
theorem measurable_totalMassProcess_eval (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0) :
    Measurable (totalMassProcess r N R t) :=
  (Measurable.of_discrete (f := fun σ ↦ totalMass r N R (configCoord r N R σ))).comp
    (measurable_moranPath_eval N t)

/-- Drift-aligned macroscopic scalar `š^N(y) = D^N ∑_{k ∈ N_R} y_k / r_k`. -/
def driftAlignedScalar (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  empDiffusionConst r N R * ∑ k ∈ activeSupport r N R, y k / r k

/-- Definitional expansion of `driftAlignedScalar`. -/
theorem driftAlignedScalar_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    driftAlignedScalar r N R y =
      empDiffusionConst r N R * ∑ k ∈ activeSupport r N R, y k / r k := by rfl

/-- Nonnegativity of `driftAlignedScalar` when rates and active coordinates are nonnegative. -/
theorem driftAlignedScalar_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {N : ℕ} {R : ℕ → ℝ}
    {y : ℕ → ℝ} (hy : ∀ k ∈ activeSupport r N R, 0 ≤ y k) :
    0 ≤ driftAlignedScalar r N R y := by
  rw [driftAlignedScalar_def]
  exact mul_nonneg (empDiffusionConst_nonneg hr N R)
    (Finset.sum_nonneg fun k hk ↦ div_nonneg (hy k hk) (hr k))

/-- `driftAlignedScalar` of `empWeight` equals `1` when `N ≥ 1`, `r > 0` is injective, and
`∀ i < N, R i ∈ Set.range r`. -/
theorem driftAlignedScalar_empWeight {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) :
    driftAlignedScalar r N R (empWeight r N R) = 1 := by
  rw [driftAlignedScalar_def]
  have hsum : ∑ k ∈ activeSupport r N R, empWeight r N R k / r k = empInvDiffusionConst r N R := by
    simp only [empInvDiffusionConst_def, div_eq_mul_inv]
  rw [hsum, empDiffusionConst_def]
  exact inv_mul_cancel₀ (empInvDiffusionConst_pos hr_pos hr_inj hN hR).ne'

/-- Upper bound `driftAlignedScalar r N R y ≤ 1` when `y k ≤ empWeight r N R k` on
`activeSupport` and `N ≥ 1`. -/
theorem driftAlignedScalar_le_one {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy : ∀ k ∈ activeSupport r N R, y k ≤ empWeight r N R k) :
    driftAlignedScalar r N R y ≤ 1 := by
  calc driftAlignedScalar r N R y
      ≤ driftAlignedScalar r N R (empWeight r N R) := by
        rw [driftAlignedScalar_def, driftAlignedScalar_def]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right (hy k hk) (hr_pos k).le)
          (empDiffusionConst_pos hr_pos hr_inj hN hR).le
    _ = 1 := driftAlignedScalar_empWeight hr_pos hr_inj hN hR

/-- `driftAlignedScalar r N R y ∈ [0, 1]` on `0 ≤ y k ≤ empWeight r N R k` for `N ≥ 1`. -/
theorem driftAlignedScalar_mem_Icc {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy0 : ∀ k ∈ activeSupport r N R, 0 ≤ y k)
    (hy1 : ∀ k ∈ activeSupport r N R, y k ≤ empWeight r N R k) :
    driftAlignedScalar r N R y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨driftAlignedScalar_nonneg (fun k ↦ (hr_pos k).le) hy0,
    driftAlignedScalar_le_one hr_pos hr_inj hN hR hy1⟩

/-- Linearity of `driftAlignedScalar` under scalar multiplication. -/
theorem driftAlignedScalar_smul (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (c : ℝ) (y : ℕ → ℝ) :
    driftAlignedScalar r N R (c • y) = c * driftAlignedScalar r N R y := by
  simp only [driftAlignedScalar_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]
  ring

/-- Linearity of `driftAlignedScalar` under subtraction. -/
theorem driftAlignedScalar_sub (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y₁ y₂ : ℕ → ℝ) :
    driftAlignedScalar r N R (y₁ - y₂) =
      driftAlignedScalar r N R y₁ - driftAlignedScalar r N R y₂ := by
  simp only [driftAlignedScalar_def, Pi.sub_apply, sub_div, Finset.sum_sub_distrib, mul_sub]

/-- Change in `driftAlignedScalar` under an active coordinate jump `shiftCoord N k Δ y`. -/
theorem driftAlignedScalar_shiftCoord {r : ℕ → ℝ} {N k : ℕ} {R : ℕ → ℝ}
    (hk : k ∈ activeSupport r N R) (Δ : ℝ) (y : ℕ → ℝ) :
    driftAlignedScalar r N R (shiftCoord N k Δ y) =
      driftAlignedScalar r N R y + empDiffusionConst r N R * Δ / ((N : ℝ) * r k) := by
  classical
  rw [driftAlignedScalar_def, driftAlignedScalar_def, ← Finset.add_sum_erase _ _ hk,
    ← Finset.add_sum_erase _ _ hk, shiftCoord_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [Finset.sum_congr rfl fun l hl ↦ by
    rw [shiftCoord_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hl).1],
    add_div, div_div]; ring

/-- Drift-aligned scalar process `Š^N(t) = D^N ∑_{k ∈ N_R} Y^N_k(t) / r_k`. -/
def driftAlignedProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) : ℝ :=
  driftAlignedScalar r N R (moranCoordProcess r N R t ω)

/-- Definitional expansion of `driftAlignedProcess`. -/
theorem driftAlignedProcess_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    driftAlignedProcess r N R t ω =
      driftAlignedScalar r N R (moranCoordProcess r N R t ω) := by rfl

/-- Initial value of `driftAlignedProcess` at `t = 0`. -/
@[simp, grind =]
theorem driftAlignedProcess_zero (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    driftAlignedProcess r N R 0 ω = driftAlignedScalar r N R (configCoord r N R (ω.2 0)) := by
  rw [driftAlignedProcess_def, moranCoordProcess_zero]

/-- For `N ≥ 1`, positive injective `r`, and `∀ i < N, R i ∈ Set.range r`,
`driftAlignedProcess r N R t ω ∈ [0, 1]` for every `t` and `ω`. -/
theorem driftAlignedProcess_mem_Icc {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (t : ℝ≥0) (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    driftAlignedProcess r N R t ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [driftAlignedProcess_def, moranCoordProcess_def]
  exact driftAlignedScalar_mem_Icc hr_pos hr_inj hN hR
    (fun k _ ↦ configCoord_nonneg r N R _ k) (fun k _ ↦ configCoord_le_empWeight r N R _ k)

/-- Every sample path of `driftAlignedProcess` is càdlàg. -/
theorem isCadlag_driftAlignedProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
    IsCadlag (fun t : ℝ≥0 ↦ driftAlignedProcess r N R t ω) := by
  simpa only [driftAlignedProcess_def, moranCoordProcess_def] using
    isCadlag_comp_moranPath N (fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ)) ω

/-- Joint measurability of `(t, ω) ↦ driftAlignedProcess r N R t ω`. -/
theorem measurable_driftAlignedProcess (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) :
    Measurable (fun p : ℝ≥0 × ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)) ↦
      driftAlignedProcess r N R p.1 p.2) := by
  simp_rw [driftAlignedProcess_def, moranCoordProcess_def]
  exact (Measurable.of_discrete (f := fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ))).comp
    (measurable_moranPath N)

/-- Fixed-time measurability of `ω ↦ driftAlignedProcess r N R t ω`. -/
theorem measurable_driftAlignedProcess_eval (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (t : ℝ≥0) :
    Measurable (driftAlignedProcess r N R t) :=
  (Measurable.of_discrete (f := fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ))).comp
    (measurable_moranPath_eval N t)

/-- Coordinate deviation `Δ^N_k(y) = y_k - n^N_k ∑_{l ∈ N_R} y_l` from the mass projection. -/
def coordDev (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  y k - empWeight r N R k * totalMass r N R y

/-- Definitional expansion of `coordDev`. -/
theorem coordDev_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    coordDev r N R y k = y k - empWeight r N R k * totalMass r N R y := by rfl

/-- The coordinate deviations `coordDev r N R y k` sum to `0` over `activeSupport r N R`. -/
theorem sum_coordDev_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    ∑ k ∈ activeSupport r N R, coordDev r N R y k = 0 := by
  simp_rw [coordDev_def, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_empWeight_activeSupport hr_inj hN hR, one_mul, totalMass_def, sub_self]

/-- Mass projection `P y = s(y) n^N` onto the ray spanned by `empWeight r N R`. -/
def massProj (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  totalMass r N R y • empWeight r N R

/-- Definitional expansion of `massProj`. -/
theorem massProj_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    massProj r N R y = totalMass r N R y • empWeight r N R := by rfl

/-- Coordinate evaluation of `massProj`. -/
@[simp, grind =]
theorem massProj_apply (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    massProj r N R y k = totalMass r N R y * empWeight r N R k := by rfl

/-- Coordinatewise identity `y k - massProj r N R y k = coordDev r N R y k`. -/
theorem sub_massProj_apply (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    y k - massProj r N R y k = coordDev r N R y k := by rw [massProj_apply, coordDev_def, mul_comm]

/-- Mass projection `P y` as an element of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def massProjLp {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 := totalMass r N R y • empWeightLp hr_inj N R

/-- Definitional expansion of `massProjLp`. -/
theorem massProjLp_def {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ)
    (y : ℕ → ℝ) : massProjLp hr_inj N R y = totalMass r N R y • empWeightLp hr_inj N R := by rfl

/-- Coordinate evaluation of `massProjLp`. -/
@[simp, grind =]
theorem massProjLp_apply {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ)
    (y : ℕ → ℝ) (k : ℕ) : massProjLp hr_inj N R y k = massProj r N R y k := by
  rw [massProjLp_def]; simp

/-- Drift-aligned projection `P̌ y = š^N(y) n^N` onto the ray spanned by `empWeight r N R`. -/
def driftProj (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  driftAlignedScalar r N R y • empWeight r N R

/-- Definitional expansion of `driftProj`. -/
theorem driftProj_def (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    driftProj r N R y = driftAlignedScalar r N R y • empWeight r N R := by rfl

/-- Coordinate evaluation of `driftProj`. -/
@[simp, grind =]
theorem driftProj_apply (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) :
    driftProj r N R y k = driftAlignedScalar r N R y * empWeight r N R k := by rfl

/-- Drift-aligned projection `P̌ y` as an element of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def driftProjLp {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) (y : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 := driftAlignedScalar r N R y • empWeightLp hr_inj N R

/-- Definitional expansion of `driftProjLp`. -/
theorem driftProjLp_def {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ)
    (y : ℕ → ℝ) :
    driftProjLp hr_inj N R y = driftAlignedScalar r N R y • empWeightLp hr_inj N R := by rfl

/-- Coordinate evaluation of `driftProjLp`. -/
@[simp, grind =]
theorem driftProjLp_apply {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ)
    (y : ℕ → ℝ) (k : ℕ) : driftProjLp hr_inj N R y k = driftProj r N R y k := by
  rw [driftProjLp_def]; simp

/-- Linearity of `driftProj` under subtraction. -/
theorem driftProj_sub (r : ℕ → ℝ) (N : ℕ) (R : ℕ → ℝ) (y₁ y₂ : ℕ → ℝ) :
    driftProj r N R (y₁ - y₂) = driftProj r N R y₁ - driftProj r N R y₂ := by
  rw [driftProj_def, driftProj_def, driftProj_def, driftAlignedScalar_sub, sub_smul]

/-- Idempotence of the mass projection: `P (P y) = P y`. -/
theorem massProj_idem {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    massProj r N R (massProj r N R y) = massProj r N R y := by
  simp only [massProj_def, totalMass_smul, totalMass_empWeight hr_inj hN hR, mul_one]

/-- Idempotence of the drift-aligned projection: `P̌ (P̌ y) = P̌ y`. -/
theorem driftProj_idem {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    driftProj r N R (driftProj r N R y) = driftProj r N R y := by
  simp only [driftProj_def, driftAlignedScalar_smul,
    driftAlignedScalar_empWeight hr_pos hr_inj hN hR, mul_one]

/-- Alignment `P̌ (P y) = P y`: applying `driftProj` after `massProj` leaves `massProj` fixed. -/
theorem driftProj_massProj {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    driftProj r N R (massProj r N R y) = massProj r N R y := by
  rw [massProj_def, driftProj_def, driftAlignedScalar_smul,
    driftAlignedScalar_empWeight hr_pos hr_inj hN hR, mul_one]

/-- Alignment `P (P̌ y) = P̌ y`: applying `massProj` after `driftProj` leaves `driftProj` fixed. -/
theorem massProj_driftProj {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    massProj r N R (driftProj r N R y) = driftProj r N R y := by
  rw [driftProj_def, massProj_def, totalMass_smul, totalMass_empWeight hr_inj hN hR, mul_one]

/-- Key projection mismatch factorization `P y - P̌ y = P̌ (P y - y)`. -/
theorem massProj_sub_driftProj_eq_driftProj_sub {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_inj : Function.Injective r) {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ}
    (hR : ∀ i < N, R i ∈ Set.range r) (y : ℕ → ℝ) :
    massProj r N R y - driftProj r N R y = driftProj r N R (massProj r N R y - y) := by
  rw [driftProj_sub, driftProj_massProj hr_pos hr_inj hN hR]

/-- `massProj` maps the state box `0 ≤ y k ≤ empWeight r N R k` into itself. -/
theorem massProj_mem_box {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy0 : ∀ k, 0 ≤ y k) (hy1 : ∀ k, y k ≤ empWeight r N R k) (k : ℕ) :
    0 ≤ massProj r N R y k ∧ massProj r N R y k ≤ empWeight r N R k := by
  rw [massProj_apply]
  exact ⟨mul_nonneg (totalMass_nonneg fun j _ ↦ hy0 j) (empWeight_nonneg r N R k),
    mul_le_of_le_one_left (empWeight_nonneg r N R k)
      (totalMass_le_one hr_inj hN hR fun j _ ↦ hy1 j)⟩

/-- `driftProj` maps the state box `0 ≤ y k ≤ empWeight r N R k` into itself. -/
theorem driftProj_mem_box {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) {y : ℕ → ℝ}
    (hy0 : ∀ k, 0 ≤ y k) (hy1 : ∀ k, y k ≤ empWeight r N R k) (k : ℕ) :
    0 ≤ driftProj r N R y k ∧ driftProj r N R y k ≤ empWeight r N R k := by
  rw [driftProj_apply]
  have hs := driftAlignedScalar_mem_Icc hr_pos hr_inj hN hR (fun j _ ↦ hy0 j) (fun j _ ↦ hy1 j)
  exact ⟨mul_nonneg hs.1 (empWeight_nonneg r N R k),
    mul_le_of_le_one_left (empWeight_nonneg r N R k) hs.2⟩

end MacroscopicProjections

end Papers.arxiv_2402_01333
