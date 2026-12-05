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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BudgetIV: Structural Equation Model, Sensitivity Identity, and Optimality

Formalization of the structural equation model (SEM), average treatment effect, sensitivity
parameter $\bm{\gamma}_{\bm{g}}$, classical IV point identification and 2SLS closed form,
partial-identification optimality (soundness, $P$-completeness, completeness, and minimality), and
restricted-class sharpness (bounded outcomes and logistic sections) from
`arXiv:2411.06913v1`.

## Main declarations

- **SEM & observables**: `ObsSpace`, `StructuralEqModel`, `ate`, `obsLaw`, `βΦOfLaw`, `βyOfLaw`,
  `obsStat`, `StructuralEqModel.γg`, `affineResidual`, `solutionMap`.
- **Classical IV & 2SLS**: `SatisfiesA1`, `SatisfiesA2`, `SatisfiesA3`, `γg_eq_zero_of_A2_of_A3`,
  `γg_eq_affineResidual`, `StrongAssoc`, `StrongExog`, `RelaxedAssoc`, `RelaxedExog`,
  `identifiability_of_strongAssoc_of_strongExog`, `twoSLSEstimator`,
  `posDef_mul_inv_mul_transpose`, `twoSLSEstimator_eq_thetaStar`.
- **Optimality**: `IsSound`, `IsComplete`, `IsConstraintComplete`, `IsPComplete`,
  `AtLeastAsInformative`, `IsMinimal`, `solutionMap_isSound`, `solutionMap_isPComplete`,
  `solutionMap_isComplete`, `solutionMap_isPMinimal_of_relaxedAssoc`, `optimal_solutionMap`,
  `exists_trivial_unit_not_informative`, `exists_not_minimal_without_relaxedAssoc`.
- **Restricted classes**: `RestrictedSEMClass`, `restrictedSEMClass_isSound`,
  `restrictedSEMClass_isPComplete_of_surjective_sections`,
  `not_isPComplete_of_missing_section_value`, `not_isComplete_of_missing_section_value`,
  `not_isPComplete_of_bounded_outcome`, `logisticSection`, `logisticSection_mem_Ioo`,
  `logistic_outcome_bounds`, `exists_complete_bounded_outcome_of_zero_phi`.

## Source correspondence

- `IndividualSections/2Problem_setup.tex`: problem setup, IV assumptions, sensitivity, optimality.
- `IndividualSections/8Appendix.tex`: 2SLS, optimality, restricted classes, logistic bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal

namespace Papers.arxiv_2411_06913

/-! ### Section 2: Structural Equation Model and Observable Law -/

/-- Observable product space $\mathbb{R}^{d_X} \times \mathbb{R} \times \mathbb{R}^{d_Z}$
carrying treatments $\bm{X}$, scalar outcome $Y$, and candidate instruments $\bm{Z}$. -/
abbrev ObsSpace (dZ dX : ℕ) := EuclideanSpace ℝ (Fin dX) × ℝ × EuclideanSpace ℝ (Fin dZ)

/-- Additive-separable instrumental-variable structural equation model with latent noise spaces
`EZ`, `EX`, `EY`, structural maps `fZ`, `fX`, `gY`, causal parameter `θStar`, and finite second
moments on the observable components. -/
structure StructuralEqModel (dZ dX dΦ : ℕ)
    (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)) : Type 1 where
  /-- Underlying probability space. -/
  Ω : Type
  [instMeasΩ : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  [instProbP : IsProbabilityMeasure P]
  /-- Latent instrument noise space. -/
  EZ : Type
  /-- Latent treatment noise space. -/
  EX : Type
  /-- Latent outcome noise space. -/
  EY : Type
  [instMeasEZ : MeasurableSpace EZ]
  [instMeasEX : MeasurableSpace EX]
  [instMeasEY : MeasurableSpace EY]
  /-- Latent instrument noise variable. -/
  εZ : Ω → EZ
  /-- Latent treatment noise variable. -/
  εX : Ω → EX
  /-- Latent outcome noise variable. -/
  εY : Ω → EY
  /-- Structural instrument mechanism $\bm{Z} = f_{\bm{z}}(\bm{\epsilon}_{\bm{z}})$. -/
  fZ : EZ → EuclideanSpace ℝ (Fin dZ)
  /-- Structural treatment mechanism $\bm{X} = f_{\bm{x}}(\bm{Z}, \bm{\epsilon}_{\bm{x}})$. -/
  fX : EuclideanSpace ℝ (Fin dZ) → EX → EuclideanSpace ℝ (Fin dX)
  /-- Structural outcome residual $g_y(\bm{Z}, \epsilon_y)$. -/
  gY : EuclideanSpace ℝ (Fin dZ) → EY → ℝ
  /-- Ground-truth causal effect parameter $\bm{\theta}^* \in \mathbb{R}^{d_\Phi}$. -/
  θStar : EuclideanSpace ℝ (Fin dΦ)
  measurable_εZ : Measurable εZ
  measurable_εX : Measurable εX
  measurable_εY : Measurable εY
  measurable_fZ : Measurable fZ
  measurable_fX : Measurable (Function.uncurry fX)
  measurable_gY : Measurable (Function.uncurry gY)
  memLp_Z : ∀ i : Fin dZ, MemLp (fun ω ↦ fZ (εZ ω) i) 2 P
  memLp_ΦX : ∀ j : Fin dΦ, MemLp (fun ω ↦ Φ (fX (fZ (εZ ω)) (εX ω)) j) 2 P
  memLp_gY : MemLp (fun ω ↦ gY (fZ (εZ ω)) (εY ω)) 2 P

section SEMPrimitives

variable {dZ dX dΦ : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}

/-- Scoped `MeasurableSpace` instance on `m.Ω`. -/
scoped instance instMeasurableSpaceStructuralEqModelΩ (m : StructuralEqModel dZ dX dΦ Φ) :
    MeasurableSpace m.Ω := m.instMeasΩ
/-- Scoped `IsProbabilityMeasure` instance on `m.P`. -/
scoped instance instIsProbabilityMeasureStructuralEqModelP (m : StructuralEqModel dZ dX dΦ Φ) :
    IsProbabilityMeasure m.P := m.instProbP
/-- Scoped `MeasurableSpace` instance on `m.EZ`. -/
scoped instance instMeasurableSpaceStructuralEqModelEZ (m : StructuralEqModel dZ dX dΦ Φ) :
    MeasurableSpace m.EZ := m.instMeasEZ
/-- Scoped `MeasurableSpace` instance on `m.EX`. -/
scoped instance instMeasurableSpaceStructuralEqModelEX (m : StructuralEqModel dZ dX dΦ Φ) :
    MeasurableSpace m.EX := m.instMeasEX
/-- Scoped `MeasurableSpace` instance on `m.EY`. -/
scoped instance instMeasurableSpaceStructuralEqModelEY (m : StructuralEqModel dZ dX dΦ Φ) :
    MeasurableSpace m.EY := m.instMeasEY

/-- Candidate instrument vector $\bm{Z} = f_{\bm{z}}(\bm{\epsilon}_{\bm{z}})$. -/
def StructuralEqModel.Z (m : StructuralEqModel dZ dX dΦ Φ) (ω : m.Ω) :
    EuclideanSpace ℝ (Fin dZ) := m.fZ (m.εZ ω)
lemma StructuralEqModel.Z_def (m : StructuralEqModel dZ dX dΦ Φ) :
    m.Z = fun ω ↦ m.fZ (m.εZ ω) := rfl
@[simp, grind =] lemma StructuralEqModel.Z_apply (m : StructuralEqModel dZ dX dΦ Φ) (ω : m.Ω) :
    m.Z ω = m.fZ (m.εZ ω) := rfl
lemma StructuralEqModel.measurable_Z (m : StructuralEqModel dZ dX dΦ Φ) : Measurable m.Z :=
  m.measurable_fZ.comp m.measurable_εZ

/-- Treatment vector $\bm{X} = f_{\bm{x}}(\bm{Z}, \bm{\epsilon}_{\bm{x}})$. -/
def StructuralEqModel.X (m : StructuralEqModel dZ dX dΦ Φ) (ω : m.Ω) :
    EuclideanSpace ℝ (Fin dX) := m.fX (m.Z ω) (m.εX ω)
lemma StructuralEqModel.X_def (m : StructuralEqModel dZ dX dΦ Φ) :
    m.X = fun ω ↦ m.fX (m.Z ω) (m.εX ω) := rfl
@[simp, grind =] lemma StructuralEqModel.X_apply (m : StructuralEqModel dZ dX dΦ Φ) (ω : m.Ω) :
    m.X ω = m.fX (m.Z ω) (m.εX ω) := rfl
lemma StructuralEqModel.measurable_X (m : StructuralEqModel dZ dX dΦ Φ) : Measurable m.X :=
  m.measurable_fX.comp (m.measurable_Z.prodMk m.measurable_εX)

/-- Structural outcome $Y = \bm{\theta}^* \cdot \bm{\Phi}(\bm{X}) + g_y(\bm{Z}, \epsilon_y)$. -/
noncomputable def StructuralEqModel.Y (m : StructuralEqModel dZ dX dΦ Φ) (ω : m.Ω) : ℝ :=
  inner ℝ m.θStar (Φ (m.X ω)) + m.gY (m.Z ω) (m.εY ω)
lemma StructuralEqModel.Y_def (m : StructuralEqModel dZ dX dΦ Φ) :
    m.Y = fun ω ↦ inner ℝ m.θStar (Φ (m.X ω)) + m.gY (m.Z ω) (m.εY ω) := rfl
@[simp, grind =] lemma StructuralEqModel.Y_apply (m : StructuralEqModel dZ dX dΦ Φ) (ω : m.Ω) :
    m.Y ω = inner ℝ m.θStar (Φ (m.X ω)) + m.gY (m.Z ω) (m.εY ω) := rfl
lemma StructuralEqModel.measurable_Y (m : StructuralEqModel dZ dX dΦ Φ) (hΦ : Measurable Φ) :
    Measurable m.Y :=
  ((continuous_const.inner continuous_id).measurable.comp (hΦ.comp m.measurable_X)).add
    (m.measurable_gY.comp (m.measurable_Z.prodMk m.measurable_εY))

private lemma inner_eq_sum_mul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v = ∑ j : Fin n, u j * v j := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma memLp_linear_comb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) {f : Fin n → Ω → ℝ} (hf : ∀ j, MemLp (f j) 2 μ) :
    MemLp (fun ω ↦ ∑ j : Fin n, c j * f j ω) 2 μ :=
  (memLp_finsetSum' Finset.univ fun j _ ↦ (hf j).const_mul (c j)).ae_eq
    (Filter.Eventually.of_forall fun ω ↦ by simp)

lemma StructuralEqModel.memLp_Y (m : StructuralEqModel dZ dX dΦ Φ) : MemLp m.Y 2 m.P := by
  have heq : m.Y = (fun ω ↦ ∑ j : Fin dΦ, m.θStar j * Φ (m.X ω) j) +
      (fun ω ↦ m.gY (m.Z ω) (m.εY ω)) := by
    ext ω; simp [StructuralEqModel.Y_apply, inner_eq_sum_mul]
  rw [heq]
  exact (memLp_linear_comb m.P m.θStar
    (m.memLp_ΦX : ∀ j, MemLp (fun ω ↦ Φ (m.X ω) j) 2 m.P)).add m.memLp_gY

lemma StructuralEqModel.aemeasurable_Y (m : StructuralEqModel dZ dX dΦ Φ) :
    AEMeasurable m.Y m.P := m.memLp_Y.aestronglyMeasurable.aemeasurable

/-- Average treatment effect $\mathrm{ATE}(\bm{x}; \bm{x}_0) =
\bm{\theta} \cdot (\bm{\Phi}(\bm{x}) - \bm{\Phi}(\bm{x}_0))$. -/
noncomputable def ate (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) (x x₀ : EuclideanSpace ℝ (Fin dX)) : ℝ :=
  inner ℝ θ (Φ x - Φ x₀)
lemma ate_def (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) (x x₀ : EuclideanSpace ℝ (Fin dX)) :
    ate Φ θ x x₀ = inner ℝ θ (Φ x - Φ x₀) := rfl
lemma ate_eq_sub (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) (x x₀ : EuclideanSpace ℝ (Fin dX)) :
    ate Φ θ x x₀ = inner ℝ θ (Φ x) - inner ℝ θ (Φ x₀) := inner_sub_right θ (Φ x) (Φ x₀)

/-- Observable joint distribution $P_m(\bm{X}, Y, \bm{Z})$ induced by an SEM. -/
noncomputable def obsLaw (m : StructuralEqModel dZ dX dΦ Φ) : Measure (ObsSpace dZ dX) :=
  m.P.map (fun ω ↦ (m.X ω, m.Y ω, m.Z ω))
lemma obsLaw_def (m : StructuralEqModel dZ dX dΦ Φ) :
    obsLaw m = m.P.map (fun ω ↦ (m.X ω, m.Y ω, m.Z ω)) := rfl

private lemma aemeasurable_obsTuple (m : StructuralEqModel dZ dX dΦ Φ) :
    AEMeasurable (fun ω ↦ (m.X ω, m.Y ω, m.Z ω)) m.P :=
  m.measurable_X.aemeasurable.prodMk (m.aemeasurable_Y.prodMk m.measurable_Z.aemeasurable)

instance instIsProbabilityMeasureObsLaw (m : StructuralEqModel dZ dX dΦ Φ) :
    IsProbabilityMeasure (obsLaw m) := by
  refine ⟨?_⟩
  rw [obsLaw_def, Measure.map_apply_of_aemeasurable (aemeasurable_obsTuple m) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- First-stage cross-covariance matrix
$\bm{\beta}_{\bm{\Phi}} = \mathrm{Cov}(\bm{\Phi}(\bm{X}), \bm{Z})$. -/
noncomputable def βΦOfLaw (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) : Matrix (Fin dΦ) (Fin dZ) ℝ :=
  Matrix.of fun j i ↦ cov[fun p ↦ Φ p.1 j, fun p ↦ p.2.2 i; μ]
lemma βΦOfLaw_def (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) :
    βΦOfLaw Φ μ = Matrix.of fun j i ↦ cov[fun p ↦ Φ p.1 j, fun p ↦ p.2.2 i; μ] := rfl
@[simp, grind =] lemma βΦOfLaw_apply (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) (j : Fin dΦ) (i : Fin dZ) :
    βΦOfLaw Φ μ j i = cov[fun p ↦ Φ p.1 j, fun p ↦ p.2.2 i; μ] := rfl

lemma βΦOfLaw_obsLaw (hΦ : Measurable Φ) (m : StructuralEqModel dZ dX dΦ Φ) :
    βΦOfLaw (dZ := dZ) Φ (obsLaw m) =
      Matrix.of fun j i ↦ cov[fun ω ↦ Φ (m.X ω) j, fun ω ↦ m.Z ω i; m.P] := by
  ext j i; rw [βΦOfLaw_apply, Matrix.of_apply, obsLaw_def]
  exact covariance_map_fun ((EuclideanSpace.proj j).continuous.measurable.comp
    (hΦ.comp continuous_fst.measurable)).aestronglyMeasurable
    ((EuclideanSpace.proj i).continuous.measurable.comp
      continuous_snd.snd.measurable).aestronglyMeasurable (aemeasurable_obsTuple m)

/-- Reduced-form outcome cross-covariance vector $\bm{\beta}_{\bm{y}} = \mathrm{Cov}(Y, \bm{Z})$. -/
noncomputable def βyOfLaw (μ : Measure (ObsSpace dZ dX)) : EuclideanSpace ℝ (Fin dZ) :=
  WithLp.toLp 2 fun i ↦ cov[fun p ↦ p.2.1, fun p ↦ p.2.2 i; μ]
lemma βyOfLaw_def (μ : Measure (ObsSpace dZ dX)) :
    βyOfLaw μ = WithLp.toLp 2 fun i ↦ cov[fun p ↦ p.2.1, fun p ↦ p.2.2 i; μ] := rfl
@[simp, grind =] lemma βyOfLaw_apply (μ : Measure (ObsSpace dZ dX)) (i : Fin dZ) :
    βyOfLaw μ i = cov[fun p ↦ p.2.1, fun p ↦ p.2.2 i; μ] := rfl

lemma βyOfLaw_obsLaw (m : StructuralEqModel dZ dX dΦ Φ) :
    βyOfLaw (obsLaw m) = WithLp.toLp 2 fun i ↦ cov[m.Y, fun ω ↦ m.Z ω i; m.P] := by
  ext i; rw [βyOfLaw_apply, WithLp.ofLp_toLp, obsLaw_def]
  exact covariance_map_fun continuous_snd.fst.measurable.aestronglyMeasurable
    ((EuclideanSpace.proj i).continuous.measurable.comp
      continuous_snd.snd.measurable).aestronglyMeasurable (aemeasurable_obsTuple m)

/-- Observable summary statistic pair $(\bm{\beta}_{\bm{\Phi}}, \bm{\beta}_{\bm{y}})$. -/
noncomputable def obsStat (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) : Matrix (Fin dΦ) (Fin dZ) ℝ × EuclideanSpace ℝ (Fin dZ) :=
  (βΦOfLaw Φ μ, βyOfLaw μ)
lemma obsStat_def (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) : obsStat Φ μ = (βΦOfLaw Φ μ, βyOfLaw μ) := rfl
@[simp, grind =] lemma obsStat_fst (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) : (obsStat Φ μ).1 = βΦOfLaw Φ μ := rfl
@[simp, grind =] lemma obsStat_snd (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (μ : Measure (ObsSpace dZ dX)) : (obsStat Φ μ).2 = βyOfLaw μ := rfl

/-- Latent sensitivity vector
$\bm{\gamma}_{\bm{g}} = \mathrm{Cov}(g_y(\bm{Z}, \epsilon_y), \bm{Z})$. -/
noncomputable def StructuralEqModel.γg (m : StructuralEqModel dZ dX dΦ Φ) :
    EuclideanSpace ℝ (Fin dZ) :=
  WithLp.toLp 2 fun i ↦ cov[fun ω ↦ m.gY (m.Z ω) (m.εY ω), fun ω ↦ m.Z ω i; m.P]
lemma StructuralEqModel.γg_def (m : StructuralEqModel dZ dX dΦ Φ) :
    m.γg = WithLp.toLp 2 fun i ↦
      cov[fun ω ↦ m.gY (m.Z ω) (m.εY ω), fun ω ↦ m.Z ω i; m.P] := rfl
@[simp, grind =] lemma StructuralEqModel.γg_apply (m : StructuralEqModel dZ dX dΦ Φ)
    (i : Fin dZ) : m.γg i = cov[fun ω ↦ m.gY (m.Z ω) (m.εY ω), fun ω ↦ m.Z ω i; m.P] := rfl

/-- Affine residual map
$h(\bm{\theta}) = \bm{\beta}_{\bm{y}} - \bm{\theta} \cdot \bm{\beta}_{\bm{\Phi}}$. -/
noncomputable def affineResidual {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ : EuclideanSpace ℝ (Fin dΦ)) :
    EuclideanSpace ℝ (Fin dZ) :=
  WithLp.toLp 2 fun i : Fin dZ ↦ βy i - ∑ j : Fin dΦ, θ j * βΦ j i
lemma affineResidual_def {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ : EuclideanSpace ℝ (Fin dΦ)) :
    affineResidual βΦ βy θ =
      WithLp.toLp 2 fun i : Fin dZ ↦ βy i - ∑ j : Fin dΦ, θ j * βΦ j i := rfl
@[simp, grind =] lemma affineResidual_apply {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ : EuclideanSpace ℝ (Fin dΦ)) (i : Fin dZ) :
    affineResidual βΦ βy θ i = βy i - ∑ j : Fin dΦ, θ j * βΦ j i := rfl

/-- Solution set $\mathcal{T}(\bm{\Gamma}, \bm{\beta}_{\bm{\Phi}}, \bm{\beta}_{\bm{y}}) =
\{\bm{\theta} \in \mathbb{R}^{d_\Phi} \mid \bm{\beta}_{\bm{y}} - \bm{\theta} \cdot
\bm{\beta}_{\bm{\Phi}} \in \bm{\Gamma}\}$. -/
def solutionMap {dZ dΦ : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin dZ)))
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    Set (EuclideanSpace ℝ (Fin dΦ)) := {θ | affineResidual βΦ βy θ ∈ Γ}
lemma solutionMap_def {dZ dΦ : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin dZ)))
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    solutionMap Γ βΦ βy = {θ | affineResidual βΦ βy θ ∈ Γ} := rfl
@[simp, grind =] lemma mem_solutionMap_iff {dZ dΦ : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin dZ))}
    {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} {βy : EuclideanSpace ℝ (Fin dZ)}
    {θ : EuclideanSpace ℝ (Fin dΦ)} :
    θ ∈ solutionMap Γ βΦ βy ↔ affineResidual βΦ βy θ ∈ Γ := Iff.rfl

end SEMPrimitives

/-! ### Section 2.1: Classical IV Assumptions, Sensitivity Identity, and 2SLS -/

section ClassicalIV

variable {dZ dX dΦ : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}

/-- Classical IV association: $\bm{Z}$ and $\bm{X}$ are not independent. -/
def SatisfiesA1 (m : StructuralEqModel dZ dX dΦ Φ) : Prop := ¬ IndepFun m.Z m.X m.P
lemma satisfiesA1_def (m : StructuralEqModel dZ dX dΦ Φ) :
    SatisfiesA1 m = ¬ IndepFun m.Z m.X m.P := rfl
@[simp, grind =] lemma satisfiesA1_iff (m : StructuralEqModel dZ dX dΦ Φ) :
    SatisfiesA1 m ↔ ¬ IndepFun m.Z m.X m.P := Iff.rfl

/-- Classical IV unconfoundedness: $\bm{Z}$ and $\epsilon_y$ are independent. -/
def SatisfiesA2 (m : StructuralEqModel dZ dX dΦ Φ) : Prop := IndepFun m.Z m.εY m.P
lemma satisfiesA2_def (m : StructuralEqModel dZ dX dΦ Φ) :
    SatisfiesA2 m = IndepFun m.Z m.εY m.P := rfl
@[simp, grind =] lemma satisfiesA2_iff (m : StructuralEqModel dZ dX dΦ Φ) :
    SatisfiesA2 m ↔ IndepFun m.Z m.εY m.P := Iff.rfl

/-- Classical IV exclusion: $g_y(\bm{z}, \epsilon_y)$ does not depend on $\bm{z}$. -/
def SatisfiesA3 (m : StructuralEqModel dZ dX dΦ Φ) : Prop := ∃ g₀ : m.EY → ℝ, ∀ z, m.gY z = g₀
lemma satisfiesA3_def (m : StructuralEqModel dZ dX dΦ Φ) :
    SatisfiesA3 m = ∃ g₀ : m.EY → ℝ, ∀ z, m.gY z = g₀ := rfl
@[simp, grind =] lemma satisfiesA3_iff (m : StructuralEqModel dZ dX dΦ Φ) :
    SatisfiesA3 m ↔ ∃ g₀ : m.EY → ℝ, ∀ z, m.gY z = g₀ := Iff.rfl

/-- Under unconfoundedness and exclusion, $\bm{\gamma}_{\bm{g}}$ vanishes. -/
theorem γg_eq_zero_of_A2_of_A3 (m : StructuralEqModel dZ dX dΦ Φ)
    (hA2 : SatisfiesA2 m) (hA3 : SatisfiesA3 m) : m.γg = 0 := by
  obtain ⟨g₀, hg₀⟩ := hA3
  have hg₀_meas : Measurable g₀ :=
    (hg₀ 0).symm ▸ m.measurable_gY.comp (measurable_const.prodMk measurable_id)
  ext i
  rw [StructuralEqModel.γg_apply, PiLp.zero_apply,
    (funext fun ω ↦ congrFun (hg₀ (m.Z ω)) (m.εY ω) :
      (fun ω ↦ m.gY (m.Z ω) (m.εY ω)) = fun ω ↦ g₀ (m.εY ω))]
  have hmem : MemLp (fun ω ↦ g₀ (m.εY ω)) 2 m.P := by
    have h := m.memLp_gY; simp_rw [hg₀] at h; exact h
  exact (hA2.comp (EuclideanSpace.proj i).continuous.measurable hg₀_meas).symm.covariance_eq_zero
    hmem (m.memLp_Z i)

/-- Reduced-form cross-covariance decomposition
$\bm{\beta}_{\bm{y}} = \bm{\theta}^* \cdot \bm{\beta}_{\bm{\Phi}} + \bm{\gamma}_{\bm{g}}$. -/
theorem βyOfLaw_eq_add_γg (hΦ : Measurable Φ) (m : StructuralEqModel dZ dX dΦ Φ) :
    βyOfLaw (obsLaw m) =
      (WithLp.toLp 2 fun i : Fin dZ ↦
        ∑ j : Fin dΦ, m.θStar j * βΦOfLaw (dZ := dZ) Φ (obsLaw m) j i) + m.γg := by
  ext i
  rw [βyOfLaw_obsLaw, βΦOfLaw_obsLaw hΦ, WithLp.ofLp_toLp, PiLp.add_apply,
    WithLp.ofLp_toLp, StructuralEqModel.γg_apply]
  have hYeq : m.Y = (fun ω ↦ ∑ j : Fin dΦ, m.θStar j * Φ (m.X ω) j) +
      (fun ω ↦ m.gY (m.Z ω) (m.εY ω)) := by
    ext ω; simp [StructuralEqModel.Y_apply, inner_eq_sum_mul]
  have hΦX : ∀ j : Fin dΦ, MemLp (fun ω ↦ Φ (m.X ω) j) 2 m.P := m.memLp_ΦX
  have hfj : ∀ j : Fin dΦ, MemLp (fun ω ↦ m.θStar j * Φ (m.X ω) j) 2 m.P :=
    fun j ↦ (hΦX j).const_mul (m.θStar j)
  have hg : MemLp (fun ω ↦ m.gY (m.Z ω) (m.εY ω)) 2 m.P := m.memLp_gY
  have hZ : MemLp (fun ω ↦ m.Z ω i) 2 m.P := m.memLp_Z i
  rw [hYeq, covariance_add_left (memLp_linear_comb m.P m.θStar hΦX) hg hZ]
  congr 1; rw [covariance_fun_sum_left hfj hZ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, covariance_const_mul_left]

/-- Sensitivity identity $\bm{\gamma}_{\bm{g}} =
\bm{\beta}_{\bm{y}} - \bm{\theta}^* \cdot \bm{\beta}_{\bm{\Phi}}$. -/
theorem γg_eq_affineResidual (hΦ : Measurable Φ) (m : StructuralEqModel dZ dX dΦ Φ) :
    m.γg = affineResidual (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m)) m.θStar := by
  ext i
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin dZ) ↦ v i) (βyOfLaw_eq_add_γg hΦ m)
  rw [PiLp.add_apply, WithLp.ofLp_toLp] at h; rw [affineResidual_apply]; linarith

/-- Strong instrument association: full rank $\mathrm{rank}(\bm{\beta}_{\bm{\Phi}}) = d_\Phi$ and
nonvanishing column for every candidate instrument. -/
def StrongAssoc (m : StructuralEqModel dZ dX dΦ Φ) : Prop :=
  (βΦOfLaw (dZ := dZ) Φ (obsLaw m)).rank = dΦ ∧
    ∀ i : Fin dZ, (fun j : Fin dΦ ↦ βΦOfLaw (dZ := dZ) Φ (obsLaw m) j i) ≠ 0
lemma strongAssoc_def (m : StructuralEqModel dZ dX dΦ Φ) :
    StrongAssoc m = ((βΦOfLaw (dZ := dZ) Φ (obsLaw m)).rank = dΦ ∧
      ∀ i : Fin dZ, (fun j : Fin dΦ ↦ βΦOfLaw (dZ := dZ) Φ (obsLaw m) j i) ≠ 0) := rfl
@[simp, grind =] lemma strongAssoc_iff (m : StructuralEqModel dZ dX dΦ Φ) :
    StrongAssoc m ↔ (βΦOfLaw (dZ := dZ) Φ (obsLaw m)).rank = dΦ ∧
      ∀ i : Fin dZ, (fun j : Fin dΦ ↦ βΦOfLaw (dZ := dZ) Φ (obsLaw m) j i) ≠ 0 := Iff.rfl

/-- Strong exogeneity: $\bm{\gamma}_{\bm{g}} = \bm{0}$. -/
def StrongExog (m : StructuralEqModel dZ dX dΦ Φ) : Prop := m.γg = 0
lemma strongExog_def (m : StructuralEqModel dZ dX dΦ Φ) : StrongExog m = (m.γg = 0) := rfl
@[simp, grind =] lemma strongExog_iff (m : StructuralEqModel dZ dX dΦ Φ) :
    StrongExog m ↔ m.γg = 0 := Iff.rfl

/-- Relaxed association: $\bm{\beta}_{\bm{\Phi}} \neq \bm{0}$. -/
def RelaxedAssoc (m : StructuralEqModel dZ dX dΦ Φ) : Prop :=
  βΦOfLaw (dZ := dZ) Φ (obsLaw m) ≠ 0
lemma relaxedAssoc_def (m : StructuralEqModel dZ dX dΦ Φ) :
    RelaxedAssoc m = (βΦOfLaw (dZ := dZ) Φ (obsLaw m) ≠ 0) := rfl
@[simp, grind =] lemma relaxedAssoc_iff (m : StructuralEqModel dZ dX dΦ Φ) :
    RelaxedAssoc m ↔ βΦOfLaw (dZ := dZ) Φ (obsLaw m) ≠ 0 := Iff.rfl

/-- Relaxed exogeneity relative to a feasible sensitivity region $\bm{\Gamma}$:
$\bm{\gamma}_{\bm{g}} \in \bm{\Gamma}$. -/
def RelaxedExog (Γ : Set (EuclideanSpace ℝ (Fin dZ))) (m : StructuralEqModel dZ dX dΦ Φ) : Prop :=
  m.γg ∈ Γ
lemma relaxedExog_def (Γ : Set (EuclideanSpace ℝ (Fin dZ))) (m : StructuralEqModel dZ dX dΦ Φ) :
    RelaxedExog Γ m = (m.γg ∈ Γ) := rfl
@[simp, grind =] lemma relaxedExog_iff (Γ : Set (EuclideanSpace ℝ (Fin dZ)))
    (m : StructuralEqModel dZ dX dΦ Φ) : RelaxedExog Γ m ↔ m.γg ∈ Γ := Iff.rfl

private lemma injective_transpose_mulVec_of_rank_eq {dZ dΦ : ℕ}
    {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} (hrank : βΦ.rank = dΦ) :
    Function.Injective βΦᵀ.mulVec := by
  have htr : βΦᵀ.rank = dΦ := by rw [Matrix.rank_transpose, hrank]
  have hker := βΦᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, htr, Module.finrank_pi, Fintype.card_fin] at hker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel hker))

private lemma affineResidual_eq_zero_iff_transpose_mulVec {dZ dΦ : ℕ}
    (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ))
    (θ : EuclideanSpace ℝ (Fin dΦ)) :
    affineResidual βΦ βy θ = 0 ↔ βΦᵀ *ᵥ θ.ofLp = βy.ofLp := by
  rw [PiLp.ext_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [PiLp.zero_apply, affineResidual_apply, Matrix.mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply, mul_comm (βΦ _ i) (θ _)]
  rw [sub_eq_zero, eq_comm]

/-- Point identification under strong association and strong exogeneity:
$\bm{\theta}^*$ is the unique solution to
$\bm{\beta}_{\bm{y}} - \bm{\theta} \cdot \bm{\beta}_{\bm{\Phi}} = \bm{0}$. -/
theorem identifiability_of_strongAssoc_of_strongExog (hΦ : Measurable Φ)
    (m : StructuralEqModel dZ dX dΦ Φ) (hAssoc : StrongAssoc m) (hExog : StrongExog m) :
    (∃! θ : EuclideanSpace ℝ (Fin dΦ),
      affineResidual (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m)) θ = 0) ∧
    ∀ θ, affineResidual (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m)) θ = 0 ↔
      θ = m.θStar := by
  set βΦ := βΦOfLaw (dZ := dZ) Φ (obsLaw m); set βy := βyOfLaw (obsLaw m)
  have hθStar : affineResidual βΦ βy m.θStar = 0 := (γg_eq_affineResidual hΦ m).symm ▸ hExog
  have hiff : ∀ θ, affineResidual βΦ βy θ = 0 ↔ θ = m.θStar := fun θ ↦ by
    rw [affineResidual_eq_zero_iff_transpose_mulVec,
      ← (affineResidual_eq_zero_iff_transpose_mulVec βΦ βy m.θStar).mp hθStar]
    exact (injective_transpose_mulVec_of_rank_eq hAssoc.1).eq_iff.trans
      ⟨fun h ↦ congrArg (WithLp.toLp 2) h, congrArg WithLp.ofLp⟩
  exact ⟨⟨m.θStar, hθStar, fun θ h ↦ (hiff θ).mp h⟩, hiff⟩

/-- Closed-form two-stage least squares (2SLS) estimator
$(\bm{\beta}_{\bm{\Phi}} \Sigma_{\bm{ZZ}}^{-1} \bm{\beta}_{\bm{\Phi}}^{\top})^{-1}
\bm{\beta}_{\bm{\Phi}} \Sigma_{\bm{ZZ}}^{-1} \bm{\beta}_{\bm{y}}$. -/
noncomputable def twoSLSEstimator (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (SigmaZZ : Matrix (Fin dZ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    EuclideanSpace ℝ (Fin dΦ) :=
  WithLp.toLp 2 ((βΦ * SigmaZZ⁻¹ * βΦᵀ)⁻¹ *ᵥ ((βΦ * SigmaZZ⁻¹) *ᵥ βy.ofLp))
lemma twoSLSEstimator_def (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (SigmaZZ : Matrix (Fin dZ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) :
    twoSLSEstimator βΦ SigmaZZ βy =
      WithLp.toLp 2 ((βΦ * SigmaZZ⁻¹ * βΦᵀ)⁻¹ *ᵥ ((βΦ * SigmaZZ⁻¹) *ᵥ βy.ofLp)) := rfl
@[simp, grind =] lemma twoSLSEstimator_apply (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (SigmaZZ : Matrix (Fin dZ) (Fin dZ) ℝ) (βy : EuclideanSpace ℝ (Fin dZ)) (j : Fin dΦ) :
    twoSLSEstimator βΦ SigmaZZ βy j =
      ((βΦ * SigmaZZ⁻¹ * βΦᵀ)⁻¹ *ᵥ ((βΦ * SigmaZZ⁻¹) *ᵥ βy.ofLp)) j := rfl

/-- When $\Sigma_{\bm{ZZ}}$ is positive definite and $\bm{\beta}_{\bm{\Phi}}$ has full row rank
$d_\Phi$, the 2SLS Gram matrix
$\bm{\beta}_{\bm{\Phi}} \Sigma_{\bm{ZZ}}^{-1} \bm{\beta}_{\bm{\Phi}}^{\top}$
is positive definite. -/
theorem posDef_mul_inv_mul_transpose {SigmaZZ : Matrix (Fin dZ) (Fin dZ) ℝ}
    (hSigma : SigmaZZ.PosDef) {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ} (hrank : βΦ.rank = dΦ) :
    (βΦ * SigmaZZ⁻¹ * βΦᵀ).PosDef :=
  by simpa [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_transpose] using
    hSigma.inv.mul_mul_conjTranspose_same
      (by simpa only [← Matrix.mulVec_transpose] using injective_transpose_mulVec_of_rank_eq hrank)

/-- Exact recovery of $\bm{\theta}^*$ by the 2SLS estimator under positive definite instrument
covariance, full rank $\mathrm{rank}(\bm{\beta}_{\bm{\Phi}}) = d_\Phi$, and strong exogeneity. -/
theorem twoSLSEstimator_eq_thetaStar (hΦ : Measurable Φ) (m : StructuralEqModel dZ dX dΦ Φ)
    {SigmaZZ : Matrix (Fin dZ) (Fin dZ) ℝ} (hSigma : SigmaZZ.PosDef)
    (hrank : (βΦOfLaw (dZ := dZ) Φ (obsLaw m)).rank = dΦ) (hExog : StrongExog m) :
    twoSLSEstimator (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) SigmaZZ (βyOfLaw (obsLaw m)) =
      m.θStar := by
  set βΦ := βΦOfLaw (dZ := dZ) Φ (obsLaw m); set βy := βyOfLaw (obsLaw m)
  have hβy : βy.ofLp = βΦᵀ *ᵥ m.θStar.ofLp :=
    ((affineResidual_eq_zero_iff_transpose_mulVec βΦ βy m.θStar).mp
      ((γg_eq_affineResidual hΦ m).symm ▸ hExog)).symm
  obtain ⟨u, hu⟩ := (posDef_mul_inv_mul_transpose hSigma hrank).isUnit
  ext j; simp [twoSLSEstimator_apply, hβy, Matrix.mulVec_mulVec, ← hu]

end ClassicalIV

/-! ### Section 2.2: Optimality Framework and Theorem 2 -/

section Optimality

variable {dZ dX dΦ : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}

/-- Soundness of a solution map `T` over a model class `M` with observable statistic `s`. -/
def IsSound {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) : Prop :=
  ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ → m.θStar ∈ T Γ (s (obsLaw m))
lemma isSound_def {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) : IsSound M s T =
    ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ → m.θStar ∈ T Γ (s (obsLaw m)) := rfl
@[simp, grind =] lemma isSound_iff {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsSound M s T ↔ ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)),
      m.γg ∈ Γ → m.θStar ∈ T Γ (s (obsLaw m)) := Iff.rfl

/-- Literal completeness (without requiring `m_q.γg ∈ Γ` or full observable-law equality). -/
def IsComplete {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) : Prop :=
  ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)),
    m.γg ∈ Γ → ∀ θ ∈ T Γ (s (obsLaw m)), ∃ m_q ∈ M, m_q.θStar = θ ∧ s (obsLaw m_q) = s (obsLaw m)
lemma isComplete_def {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsComplete M s T = ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
      ∀ θ ∈ T Γ (s (obsLaw m)), ∃ m_q ∈ M, m_q.θStar = θ ∧ s (obsLaw m_q) = s (obsLaw m) := rfl
@[simp, grind =] lemma isComplete_iff {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsComplete M s T ↔ ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
      ∀ θ ∈ T Γ (s (obsLaw m)), ∃ m_q ∈ M, m_q.θStar = θ ∧ s (obsLaw m_q) = s (obsLaw m) := Iff.rfl

/-- Constraint-aware summary completeness: every `θ ∈ T Γ (s (obsLaw m))` is realized by some
`m_q ∈ M` satisfying both `m_q.γg ∈ Γ` and `s (obsLaw m_q) = s (obsLaw m)`. -/
def IsConstraintComplete {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) : Prop :=
  ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
    ∀ θ ∈ T Γ (s (obsLaw m)), ∃ m_q ∈ M, m_q.γg ∈ Γ ∧ m_q.θStar = θ ∧ s (obsLaw m_q) = s (obsLaw m)
lemma isConstraintComplete_def {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsConstraintComplete M s T = ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
      ∀ θ ∈ T Γ (s (obsLaw m)),
        ∃ m_q ∈ M, m_q.γg ∈ Γ ∧ m_q.θStar = θ ∧ s (obsLaw m_q) = s (obsLaw m) := rfl
@[simp, grind =] lemma isConstraintComplete_iff {Ωs : Type*}
    (M : Set (StructuralEqModel dZ dX dΦ Φ)) (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsConstraintComplete M s T ↔ ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
      ∀ θ ∈ T Γ (s (obsLaw m)),
        ∃ m_q ∈ M, m_q.γg ∈ Γ ∧ m_q.θStar = θ ∧ s (obsLaw m_q) = s (obsLaw m) := Iff.rfl

/-- Distribution-level sharpness ($P$-completeness): every `θ ∈ T Γ (s (obsLaw m))` is realized
by a model `m_q ∈ M` with `m_q.γg ∈ Γ`, `m_q.θStar = θ`, and `obsLaw m_q = obsLaw m`. -/
def IsPComplete {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) : Prop :=
  ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
    ∀ θ ∈ T Γ (s (obsLaw m)), ∃ m_q ∈ M, m_q.γg ∈ Γ ∧ m_q.θStar = θ ∧ obsLaw m_q = obsLaw m
lemma isPComplete_def {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsPComplete M s T = ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
      ∀ θ ∈ T Γ (s (obsLaw m)),
        ∃ m_q ∈ M, m_q.γg ∈ Γ ∧ m_q.θStar = θ ∧ obsLaw m_q = obsLaw m := rfl
@[simp, grind =] lemma isPComplete_iff {Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsPComplete M s T ↔ ∀ m ∈ M, ∀ Γ : Set (EuclideanSpace ℝ (Fin dZ)), m.γg ∈ Γ →
      ∀ θ ∈ T Γ (s (obsLaw m)),
        ∃ m_q ∈ M, m_q.γg ∈ Γ ∧ m_q.θStar = θ ∧ obsLaw m_q = obsLaw m := Iff.rfl

/-- Information ordering `s' ≼ s`: `s` is a deterministic function of `s'` on `M`. -/
def AtLeastAsInformative {Ωs' Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s' : Measure (ObsSpace dZ dX) → Ωs') (s : Measure (ObsSpace dZ dX) → Ωs) : Prop :=
  ∃ f : Ωs' → Ωs, ∀ m ∈ M, s (obsLaw m) = f (s' (obsLaw m))
lemma atLeastAsInformative_def {Ωs' Ωs : Type*} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s' : Measure (ObsSpace dZ dX) → Ωs') (s : Measure (ObsSpace dZ dX) → Ωs) :
    AtLeastAsInformative M s' s = ∃ f : Ωs' → Ωs, ∀ m ∈ M, s (obsLaw m) = f (s' (obsLaw m)) := rfl
@[simp, grind =] lemma atLeastAsInformative_iff {Ωs' Ωs : Type*}
    (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s' : Measure (ObsSpace dZ dX) → Ωs') (s : Measure (ObsSpace dZ dX) → Ωs) :
    AtLeastAsInformative M s' s ↔
      ∃ f : Ωs' → Ωs, ∀ m ∈ M, s (obsLaw m) = f (s' (obsLaw m)) := Iff.rfl

/-- Minimality of a sharp (sound and $P$-complete) solution map `(s, T)`: every sharp solution
map `(s', T')` over `M` uses a statistic `s'` at least as informative as `s`. -/
def IsMinimal.{u, v} {Ωs : Type u} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) : Prop :=
  IsSound M s T ∧ IsPComplete M s T ∧
    ∀ {Ωs' : Type v} (s' : Measure (ObsSpace dZ dX) → Ωs')
      (T' : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs' → Set (EuclideanSpace ℝ (Fin dΦ))),
      IsSound M s' T' → IsPComplete M s' T' → AtLeastAsInformative M s' s
lemma isMinimal_def.{u, v} {Ωs : Type u} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsMinimal.{u, v} M s T = (IsSound M s T ∧ IsPComplete M s T ∧
      ∀ {Ωs' : Type v} (s' : Measure (ObsSpace dZ dX) → Ωs')
        (T' : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs' → Set (EuclideanSpace ℝ (Fin dΦ))),
        IsSound M s' T' → IsPComplete M s' T' → AtLeastAsInformative M s' s) := rfl
@[simp, grind =] lemma isMinimal_iff.{u, v} {Ωs : Type u} (M : Set (StructuralEqModel dZ dX dΦ Φ))
    (s : Measure (ObsSpace dZ dX) → Ωs)
    (T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))) :
    IsMinimal.{u, v} M s T ↔ (IsSound M s T ∧ IsPComplete M s T ∧
      ∀ {Ωs' : Type v} (s' : Measure (ObsSpace dZ dX) → Ωs')
        (T' : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs' → Set (EuclideanSpace ℝ (Fin dΦ))),
        IsSound M s' T' → IsPComplete M s' T' → AtLeastAsInformative M s' s) := Iff.rfl

private lemma isConstraintComplete_of_isPComplete {Ωs : Type*}
    {M : Set (StructuralEqModel dZ dX dΦ Φ)} {s : Measure (ObsSpace dZ dX) → Ωs}
    {T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))}
    (h : IsPComplete M s T) : IsConstraintComplete M s T := fun m hm Γ hγ θ hθ ↦
  let ⟨m_q, hm_q, hγ_q, hθ_q, hlaw⟩ := h m hm Γ hγ θ hθ
  ⟨m_q, hm_q, hγ_q, hθ_q, congrArg s hlaw⟩

private lemma isComplete_of_isConstraintComplete {Ωs : Type*}
    {M : Set (StructuralEqModel dZ dX dΦ Φ)} {s : Measure (ObsSpace dZ dX) → Ωs}
    {T : Set (EuclideanSpace ℝ (Fin dZ)) → Ωs → Set (EuclideanSpace ℝ (Fin dΦ))}
    (h : IsConstraintComplete M s T) : IsComplete M s T := fun m hm Γ hγ θ hθ ↦
  let ⟨m_q, hm_q, _, hθ_q, hs⟩ := h m hm Γ hγ θ hθ
  ⟨m_q, hm_q, hθ_q, hs⟩

/-- Soundness of `solutionMap` over any model class `M`. -/
theorem solutionMap_isSound (hΦ : Measurable Φ) (M : Set (StructuralEqModel dZ dX dΦ Φ)) :
    IsSound M (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  intro m _ Γ hγ
  rw [mem_solutionMap_iff, obsStat_fst, obsStat_snd, ← γg_eq_affineResidual hΦ m]; exact hγ

@[reducible] private noncomputable def obsCanonicalModel (hΦ : Measurable Φ)
    (m : StructuralEqModel dZ dX dΦ Φ) (θ : EuclideanSpace ℝ (Fin dΦ)) :
    StructuralEqModel dZ dX dΦ Φ where
  Ω := ObsSpace dZ dX
  P := obsLaw m
  EZ := ObsSpace dZ dX; EX := ObsSpace dZ dX; EY := ObsSpace dZ dX
  εZ := id; εX := id; εY := id
  fZ := fun p ↦ p.2.2; fX := fun _ p ↦ p.1
  gY := fun _ p ↦ p.2.1 - inner ℝ θ (Φ p.1); θStar := θ
  measurable_εZ := measurable_id; measurable_εX := measurable_id; measurable_εY := measurable_id
  measurable_fZ := continuous_snd.snd.measurable; measurable_fX := continuous_snd.fst.measurable
  measurable_gY := continuous_snd.snd.fst.measurable.sub
    ((continuous_const.inner continuous_id).measurable.comp (hΦ.comp continuous_snd.fst.measurable))
  memLp_Z := fun i ↦ (memLp_map_measure_iff ((EuclideanSpace.proj i).continuous.measurable.comp
    continuous_snd.snd.measurable).aestronglyMeasurable (aemeasurable_obsTuple m)).mpr (m.memLp_Z i)
  memLp_ΦX := fun j ↦ (memLp_map_measure_iff ((EuclideanSpace.proj j).continuous.measurable.comp
    (hΦ.comp continuous_fst.measurable)).aestronglyMeasurable (aemeasurable_obsTuple m)).mpr
    (m.memLp_ΦX j)
  memLp_gY := by
    have hY : MemLp (fun p : ObsSpace dZ dX ↦ p.2.1) 2 (obsLaw m) :=
      (memLp_map_measure_iff continuous_snd.fst.measurable.aestronglyMeasurable
        (aemeasurable_obsTuple m)).mpr m.memLp_Y
    have hΦX : ∀ j : Fin dΦ, MemLp (fun p : ObsSpace dZ dX ↦ Φ p.1 j) 2 (obsLaw m) := fun j ↦
      (memLp_map_measure_iff ((EuclideanSpace.proj j).continuous.measurable.comp
        (hΦ.comp continuous_fst.measurable)).aestronglyMeasurable
        (aemeasurable_obsTuple m)).mpr (m.memLp_ΦX j)
    have heq : (fun p : ObsSpace dZ dX ↦ p.2.1 - inner ℝ θ (Φ p.1)) =
        (fun p : ObsSpace dZ dX ↦ p.2.1) -
          (fun p : ObsSpace dZ dX ↦ ∑ j : Fin dΦ, θ j * Φ p.1 j) := by
      ext p; simp [inner_eq_sum_mul]
    change MemLp (fun p : ObsSpace dZ dX ↦ p.2.1 - inner ℝ θ (Φ p.1)) 2 (obsLaw m)
    rw [heq]; exact hY.sub (memLp_linear_comb (obsLaw m) θ hΦX)

private lemma obsLaw_obsCanonicalModel (hΦ : Measurable Φ)
    (m : StructuralEqModel dZ dX dΦ Φ) (θ : EuclideanSpace ℝ (Fin dΦ)) :
    obsLaw (obsCanonicalModel hΦ m θ) = obsLaw m := by
  have htuple : (fun ω : (obsCanonicalModel hΦ m θ).Ω ↦
      ((obsCanonicalModel hΦ m θ).X ω, (obsCanonicalModel hΦ m θ).Y ω,
        (obsCanonicalModel hΦ m θ).Z ω)) = id := by
    ext p <;> simp [obsCanonicalModel]
  rw [obsLaw_def, htuple, Measure.map_id]

/-- $P$-completeness of `solutionMap` over the full class of structural equation models. -/
theorem solutionMap_isPComplete (hΦ : Measurable Φ) :
    IsPComplete (Set.univ : Set (StructuralEqModel dZ dX dΦ Φ))
      (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  intro m _ Γ _ θ hθ
  refine ⟨obsCanonicalModel hΦ m θ, Set.mem_univ _, ?_, rfl, obsLaw_obsCanonicalModel hΦ m θ⟩
  rw [γg_eq_affineResidual hΦ, obsLaw_obsCanonicalModel hΦ m θ]; exact hθ

/-- $P$-completeness of `solutionMap` over models satisfying relaxed association. -/
theorem solutionMap_isPComplete_of_relaxedAssoc (hΦ : Measurable Φ) :
    IsPComplete {m : StructuralEqModel dZ dX dΦ Φ | RelaxedAssoc m}
      (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  intro m hm Γ _ θ hθ
  have hlaw := obsLaw_obsCanonicalModel hΦ m θ
  refine ⟨obsCanonicalModel hΦ m θ, ?_, ?_, rfl, hlaw⟩
  · simpa [RelaxedAssoc, hlaw] using hm
  · rw [γg_eq_affineResidual hΦ, hlaw]; exact hθ

/-- Completeness (and constraint-completeness) of `solutionMap` over all structural equation
models. -/
theorem solutionMap_isComplete (hΦ : Measurable Φ) :
    IsComplete (Set.univ : Set (StructuralEqModel dZ dX dΦ Φ))
      (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) :=
  isComplete_of_isConstraintComplete (isConstraintComplete_of_isPComplete
    (solutionMap_isPComplete hΦ))

private lemma exists_factor_of_eq_imp_eq {α β γ : Type*} [Nonempty γ]
    {P : α → Prop} (s' : α → β) (s : α → γ)
    (h : ∀ x y, P x → P y → s' x = s' y → s x = s y) :
    ∃ f : β → γ, ∀ x, P x → s x = f (s' x) := by
  classical
  refine ⟨fun b ↦ if hb : ∃ x, P x ∧ s' x = b then s hb.choose else Classical.arbitrary γ, ?_⟩
  intro x hx; have hex : ∃ y, P y ∧ s' y = s' x := ⟨x, hx, rfl⟩
  dsimp only; split_ifs
  exact h x _ hx ‹∃ y, P y ∧ s' y = s' x›.choose_spec.1 ‹∃ y, P y ∧ s' y = s' x›.choose_spec.2.symm

private lemma affineResidual_add_smul_single {dZ dΦ : ℕ} (βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ)
    (βy : EuclideanSpace ℝ (Fin dZ)) (θ₀ : EuclideanSpace ℝ (Fin dΦ))
    (j₀ : Fin dΦ) (t : ℝ) (i : Fin dZ) :
    affineResidual βΦ βy (θ₀ + t • EuclideanSpace.single j₀ 1) i =
      affineResidual βΦ βy θ₀ i - t * βΦ j₀ i := by
  rw [affineResidual_apply, affineResidual_apply]
  have hsum : (∑ j : Fin dΦ, (θ₀ j + t * (EuclideanSpace.single j₀ (1 : ℝ)) j) * βΦ j i) =
      (∑ j : Fin dΦ, θ₀ j * βΦ j i) + t * βΦ j₀ i := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc]; congr 1
    rw [Finset.sum_eq_single j₀] <;> simp +contextual
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hsum]; ring

private lemma affineResidual_ne_of_ne_div {dZ dΦ : ℕ} {βΦ : Matrix (Fin dΦ) (Fin dZ) ℝ}
    {βy γ : EuclideanSpace ℝ (Fin dZ)} {θ₀ : EuclideanSpace ℝ (Fin dΦ)}
    {j₀ : Fin dΦ} {i₀ : Fin dZ} (hβ : βΦ j₀ i₀ ≠ 0) {t : ℝ}
    (ht : t ≠ (affineResidual βΦ βy θ₀ i₀ - γ i₀) / βΦ j₀ i₀) :
    affineResidual βΦ βy (θ₀ + t • EuclideanSpace.single j₀ 1) ≠ γ := by
  intro heq; have hi := congrArg (fun x : EuclideanSpace ℝ (Fin dZ) ↦ x i₀) heq
  rw [affineResidual_add_smul_single] at hi
  exact ht (mul_right_cancel₀ hβ (by rw [div_mul_cancel₀ _ hβ]; linarith))

private lemma eq_of_affineResidual_trichotomy {dZ dΦ : ℕ}
    {βΦ₁ βΦ₂ : Matrix (Fin dΦ) (Fin dZ) ℝ} {βy₁ βy₂ γ₁ γ₂ : EuclideanSpace ℝ (Fin dZ)}
    (hβ₂ : βΦ₂ ≠ 0)
    (htri : ∀ θ : EuclideanSpace ℝ (Fin dΦ),
      affineResidual βΦ₂ βy₂ θ = affineResidual βΦ₁ βy₁ θ ∨
        affineResidual βΦ₂ βy₂ θ = γ₁ ∨ affineResidual βΦ₂ βy₂ θ = γ₂) :
    (βΦ₁, βy₁) = (βΦ₂, βy₂) := by
  obtain ⟨j₀, i₀, hβ₂_ne⟩ : ∃ j₀ : Fin dΦ, ∃ i₀ : Fin dZ, βΦ₂ j₀ i₀ ≠ 0 := by
    by_contra! hzero; exact hβ₂ (Matrix.ext fun j i ↦ hzero j i)
  have heq_res : ∀ θ₀ : EuclideanSpace ℝ (Fin dΦ),
      affineResidual βΦ₂ βy₂ θ₀ = affineResidual βΦ₁ βy₁ θ₀ := by
    intro θ₀
    set t₁ := (affineResidual βΦ₂ βy₂ θ₀ i₀ - γ₁ i₀) / βΦ₂ j₀ i₀
    set t₂ := (affineResidual βΦ₂ βy₂ θ₀ i₀ - γ₂ i₀) / βΦ₂ j₀ i₀
    set u := max |t₁| |t₂| + 1; set v := max |t₁| |t₂| + 2
    have hstep : ∀ w : ℝ, w ≠ t₁ → w ≠ t₂ →
        affineResidual βΦ₂ βy₂ (θ₀ + w • EuclideanSpace.single j₀ 1) =
          affineResidual βΦ₁ βy₁ (θ₀ + w • EuclideanSpace.single j₀ 1) := by
      intro w hw₁ hw₂
      rcases htri (θ₀ + w • EuclideanSpace.single j₀ 1) with h | h | h
      · exact h
      · exact (affineResidual_ne_of_ne_div hβ₂_ne hw₁ h).elim
      · exact (affineResidual_ne_of_ne_div hβ₂_ne hw₂ h).elim
    have hu := hstep u (by linarith [le_trans (le_abs_self t₁) (le_max_left |t₁| |t₂|)])
      (by linarith [le_trans (le_abs_self t₂) (le_max_right |t₁| |t₂|)])
    have hv := hstep v (by linarith [le_trans (le_abs_self t₁) (le_max_left |t₁| |t₂|)])
      (by linarith [le_trans (le_abs_self t₂) (le_max_right |t₁| |t₂|)])
    ext i
    have hui := congrArg (fun x : EuclideanSpace ℝ (Fin dZ) ↦ x i) hu
    have hvi := congrArg (fun x : EuclideanSpace ℝ (Fin dZ) ↦ x i) hv
    rw [affineResidual_add_smul_single, affineResidual_add_smul_single] at hui hvi
    have hβeq : βΦ₁ j₀ i = βΦ₂ j₀ i := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (v - u) * (βΦ₁ j₀ i - βΦ₂ j₀ i) = 0)).resolve_left
        (by simp only [u, v]; linarith))
    rw [hβeq] at hui; linarith
  have hβy : βy₁ = βy₂ := by
    ext i; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin dZ) ↦ x i) (heq_res 0)
    simp only [affineResidual_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero,
      sub_zero] at h0; exact h0.symm
  have hβΦ : βΦ₁ = βΦ₂ := by
    ext j i
    have hj := congrArg (fun x : EuclideanSpace ℝ (Fin dZ) ↦ x i)
      (heq_res (EuclideanSpace.single j 1))
    have hsingle : ∀ (B : Matrix (Fin dΦ) (Fin dZ) ℝ),
        (∑ k : Fin dΦ, (EuclideanSpace.single j (1 : ℝ)) k * B k i) = B j i := fun B ↦ by
      rw [Finset.sum_eq_single j] <;> simp +contextual
    rw [affineResidual_apply, affineResidual_apply, hsingle βΦ₂, hsingle βΦ₁, hβy] at hj; linarith
  exact Prod.ext hβΦ hβy

/-- Minimality of `(obsStat Φ, solutionMap)` over models satisfying relaxed association against all
sound and $P$-complete solution maps. -/
theorem solutionMap_isPMinimal_of_relaxedAssoc.{v} (hΦ : Measurable Φ) :
    IsMinimal.{0, v} {m : StructuralEqModel dZ dX dΦ Φ | RelaxedAssoc m}
      (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  refine ⟨solutionMap_isSound hΦ _, solutionMap_isPComplete_of_relaxedAssoc hΦ, ?_⟩
  intro Ωs' s' T' hSound' hPComp'
  let M : Set (StructuralEqModel dZ dX dΦ Φ) := {m | RelaxedAssoc m}
  obtain ⟨f, hf⟩ := exists_factor_of_eq_imp_eq s' (obsStat (dZ := dZ) Φ)
    (P := fun μ ↦ ∃ m ∈ M, obsLaw m = μ) (by
      rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩ hs'
      refine eq_of_affineResidual_trichotomy (γ₁ := m₁.γg) (γ₂ := m₂.γg) hm₂ ?_
      intro θ
      set Γθ : Set (EuclideanSpace ℝ (Fin dZ)) :=
        {m₁.γg, m₂.γg, affineResidual (βΦOfLaw (dZ := dZ) Φ (obsLaw m₁)) (βyOfLaw (obsLaw m₁)) θ}
      let m₁θ := obsCanonicalModel hΦ m₁ θ
      have hm₁θ_mem : m₁θ ∈ M := by
        simpa [M, RelaxedAssoc, m₁θ, obsLaw_obsCanonicalModel hΦ m₁ θ] using hm₁
      have hm₁θ_γ : m₁θ.γg ∈ Γθ := by
        dsimp only [m₁θ]; rw [γg_eq_affineResidual hΦ, obsLaw_obsCanonicalModel hΦ m₁ θ]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      have hθ_in : θ ∈ T' Γθ (s' (obsLaw m₂)) := by
        have h := hSound' m₁θ hm₁θ_mem Γθ hm₁θ_γ
        dsimp only [m₁θ] at h; rw [obsLaw_obsCanonicalModel hΦ m₁ θ, hs'] at h; exact h
      obtain ⟨m₂θ, _, hm₂θ_γ, hm₂θ_θ, hm₂θ_law⟩ :=
        hPComp' m₂ hm₂ Γθ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) θ hθ_in
      have hres₂ : m₂θ.γg =
          affineResidual (βΦOfLaw (dZ := dZ) Φ (obsLaw m₂)) (βyOfLaw (obsLaw m₂)) θ := by
        rw [γg_eq_affineResidual hΦ m₂θ, hm₂θ_law, hm₂θ_θ]
      rw [← hres₂]
      rcases hm₂θ_γ with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h)
  exact ⟨f, fun m hm ↦ hf (obsLaw m) ⟨m, hm, rfl⟩⟩

/-- Combined optimality of `solutionMap`: soundness, $P$-completeness, completeness, and
$P$-minimality over models satisfying relaxed association. -/
theorem optimal_solutionMap.{v} (hΦ : Measurable Φ) :
    let M : Set (StructuralEqModel dZ dX dΦ Φ) := {m | RelaxedAssoc m}
    let T : Set (EuclideanSpace ℝ (Fin dZ)) → Matrix (Fin dΦ) (Fin dZ) ℝ ×
        EuclideanSpace ℝ (Fin dZ) → Set (EuclideanSpace ℝ (Fin dΦ)) :=
      fun Γ st ↦ solutionMap Γ st.1 st.2
    IsSound M (obsStat (dZ := dZ) Φ) T ∧ IsPComplete M (obsStat (dZ := dZ) Φ) T ∧
      IsComplete M (obsStat (dZ := dZ) Φ) T ∧ IsMinimal.{0, v} M (obsStat (dZ := dZ) Φ) T :=
  ⟨solutionMap_isSound hΦ _, solutionMap_isPComplete_of_relaxedAssoc hΦ,
    isComplete_of_isConstraintComplete (isConstraintComplete_of_isPComplete
      (solutionMap_isPComplete_of_relaxedAssoc hΦ)),
    solutionMap_isPMinimal_of_relaxedAssoc hΦ⟩

private noncomputable def boolHalfMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
private instance instIsProbabilityMeasureBoolHalf : IsProbabilityMeasure boolHalfMeasure := by
  refine ⟨?_⟩
  rw [boolHalfMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two
private lemma integral_boolHalfMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂boolHalfMeasure = (1 / 2) * f true + (1 / 2) * f false := by
  rw [boolHalfMeasure, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp
  all_goals exact (Integrable.of_finite).smul_measure (by norm_num)
private lemma covariance_boolHalfMeasure (f g : Bool → ℝ) :
    cov[f, g; boolHalfMeasure] = (1 / 4) * (f true - f false) * (g true - g false) := by
  rw [covariance_eq_sub (MemLp.of_discrete) (MemLp.of_discrete)]
  simp only [Pi.mul_apply, integral_boolHalfMeasure]; ring
private lemma measurable_ite_eq {α β : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β]
    [DecidableEq α] (a : α) (b₁ b₂ : β) :
    Measurable (fun x : α ↦ if x = a then b₁ else b₂) :=
  Measurable.ite (measurableSet_singleton a) measurable_const measurable_const

@[reducible] private noncomputable def twoPointSEM
    (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ))
    (zT zF : EuclideanSpace ℝ (Fin dZ)) (xT xF : EuclideanSpace ℝ (Fin dX))
    (gT gF : ℝ) (θ : EuclideanSpace ℝ (Fin dΦ)) :
    StructuralEqModel dZ dX dΦ Φ where
  Ω := Bool; P := boolHalfMeasure; EZ := Bool; EX := Bool; EY := Bool
  εZ := id; εX := id; εY := id
  fZ := fun b ↦ if b then zT else zF
  fX := fun z _ ↦ if z = zT then xT else xF
  gY := fun z _ ↦ if z = zT then gT else gF
  θStar := θ
  measurable_εZ := measurable_id; measurable_εX := measurable_id; measurable_εY := measurable_id
  measurable_fZ := Measurable.of_discrete
  measurable_fX := by
    classical
    exact (measurable_ite_eq zT xT xF).comp
      (continuous_fst.measurable : Measurable fun p : EuclideanSpace ℝ (Fin dZ) × Bool ↦ p.1)
  measurable_gY := by
    classical
    exact (measurable_ite_eq zT gT gF).comp
      (continuous_fst.measurable : Measurable fun p : EuclideanSpace ℝ (Fin dZ) × Bool ↦ p.1)
  memLp_Z := fun _ ↦ MemLp.of_discrete; memLp_ΦX := fun _ ↦ MemLp.of_discrete
  memLp_gY := MemLp.of_discrete

private lemma twoPointSEM_βΦ (hΦ : Measurable Φ)
    (zT zF : EuclideanSpace ℝ (Fin dZ)) (hz : zT ≠ zF)
    (xT xF : EuclideanSpace ℝ (Fin dX)) (gT gF : ℝ) (θ : EuclideanSpace ℝ (Fin dΦ))
    (j : Fin dΦ) (i : Fin dZ) :
    βΦOfLaw (dZ := dZ) Φ (obsLaw (twoPointSEM Φ zT zF xT xF gT gF θ)) j i =
      (1 / 4) * (Φ xT j - Φ xF j) * (zT i - zF i) := by
  rw [βΦOfLaw_obsLaw hΦ, Matrix.of_apply]
  change cov[fun ω : Bool ↦ Φ (if (if ω then zT else zF) = zT then xT else xF) j,
    fun ω : Bool ↦ (if ω then zT else zF) i; boolHalfMeasure] = _
  rw [covariance_boolHalfMeasure]; simp [hz.symm]

private lemma twoPointSEM_βy
    (zT zF : EuclideanSpace ℝ (Fin dZ)) (hz : zT ≠ zF)
    (xT xF : EuclideanSpace ℝ (Fin dX)) (gT gF : ℝ) (θ : EuclideanSpace ℝ (Fin dΦ))
    (i : Fin dZ) :
    βyOfLaw (obsLaw (twoPointSEM Φ zT zF xT xF gT gF θ)) i =
      (1 / 4) * ((inner ℝ θ (Φ xT) + gT) - (inner ℝ θ (Φ xF) + gF)) * (zT i - zF i) := by
  rw [βyOfLaw_obsLaw, WithLp.ofLp_toLp]
  change cov[fun ω : Bool ↦
      inner ℝ θ (Φ (if (if ω then zT else zF) = zT then xT else xF)) +
        (if (if ω then zT else zF) = zT then gT else gF),
    fun ω : Bool ↦ (if ω then zT else zF) i; boolHalfMeasure] = _
  rw [covariance_boolHalfMeasure]; simp [hz.symm]

private lemma twoPointAxis_ne {n : ℕ} (i₀ : Fin n) :
    (EuclideanSpace.single i₀ (1 : ℝ)) ≠ EuclideanSpace.single i₀ (-1) := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h; simp at h0; linarith
private lemma twoPointAxis_sub {n : ℕ} (i₀ : Fin n) :
    (EuclideanSpace.single i₀ (1 : ℝ)) i₀ - (EuclideanSpace.single i₀ (-1 : ℝ)) i₀ = 2 := by
  simp; ring

/-- Sharpness witness for literal completeness: the constant `Unit`-valued statistic
`s' := fun _ ↦ ()` admits a sound and constraint-complete (hence literally complete) solution map
that is not at least as informative as `obsStat Φ`. -/
theorem exists_trivial_unit_not_informative (hΦ : Measurable Φ)
    (hdZ : 0 < dZ) (_hdΦ : 0 < dΦ) (hΦ_nc : ∃ x₁ x₂, Φ x₁ ≠ Φ x₂) :
    let M : Set (StructuralEqModel dZ dX dΦ Φ) := {m | RelaxedAssoc m}
    let s' : Measure (ObsSpace dZ dX) → Unit := fun _ ↦ ()
    ∃ T' : Set (EuclideanSpace ℝ (Fin dZ)) → Unit → Set (EuclideanSpace ℝ (Fin dΦ)),
      IsSound M s' T' ∧ IsConstraintComplete M s' T' ∧ IsComplete M s' T' ∧
        ¬ AtLeastAsInformative M s' (obsStat (dZ := dZ) Φ) := by
  intro M s'
  refine ⟨fun Γ _ ↦ {θ | ∃ m ∈ M, m.γg ∈ Γ ∧ m.θStar = θ},
    fun m hm Γ hγ ↦ ⟨m, hm, hγ, rfl⟩,
    fun m _ Γ _ θ ⟨m_q, hm_q, hγ_q, hθ_q⟩ ↦ ⟨m_q, hm_q, hγ_q, hθ_q, rfl⟩,
    isComplete_of_isConstraintComplete fun m _ Γ _ θ ⟨m_q, hm_q, hγ_q, hθ_q⟩ ↦
      ⟨m_q, hm_q, hγ_q, hθ_q, rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨x₁, x₂, hx⟩ := hΦ_nc
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin dΦ, Φ x₁ j₀ ≠ Φ x₂ j₀ := by by_contra! h; exact hx (PiLp.ext h)
  let i₀ : Fin dZ := ⟨0, hdZ⟩
  let zT : EuclideanSpace ℝ (Fin dZ) := EuclideanSpace.single i₀ 1
  let zF : EuclideanSpace ℝ (Fin dZ) := EuclideanSpace.single i₀ (-1)
  have hz : zT ≠ zF := twoPointAxis_ne i₀
  let m₁ := twoPointSEM Φ zT zF x₁ x₂ 0 0 0
  let m₂ := twoPointSEM Φ zT zF x₁ x₂ 0 0 (EuclideanSpace.single j₀ 1)
  have hβΦ_ne : (1 / 4 : ℝ) * (Φ x₁ j₀ - Φ x₂ j₀) * (zT i₀ - zF i₀) ≠ 0 := by
    rw [twoPointAxis_sub i₀]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hj₀)) (by norm_num)
  have hm₁ : m₁ ∈ M := fun h0 ↦ hβΦ_ne (by
    have h := congrArg (fun A : Matrix (Fin dΦ) (Fin dZ) ℝ ↦ A j₀ i₀) h0
    rwa [twoPointSEM_βΦ hΦ zT zF hz, Matrix.zero_apply] at h)
  have hm₂ : m₂ ∈ M := fun h0 ↦ hβΦ_ne (by
    have h := congrArg (fun A : Matrix (Fin dΦ) (Fin dZ) ℝ ↦ A j₀ i₀) h0
    rwa [twoPointSEM_βΦ hΦ zT zF hz, Matrix.zero_apply] at h)
  have hβy_eq := congrArg (fun p ↦ p.2 i₀) (by rw [hf m₁ hm₁, hf m₂ hm₂] :
    obsStat (dZ := dZ) Φ (obsLaw m₁) = obsStat (dZ := dZ) Φ (obsLaw m₂))
  rw [obsStat_snd, obsStat_snd, twoPointSEM_βy zT zF hz, twoPointSEM_βy zT zF hz] at hβy_eq
  simp only [inner_zero_left, add_zero, sub_zero, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, mul_zero, zero_mul] at hβy_eq
  exact hβΦ_ne hβy_eq.symm

/-- Sharpness witness for minimality without relaxed association: over all models `Set.univ`,
discarding `βy` when `βΦ = 0` gives a strictly less informative statistic supporting a sound and
$P$-complete solution map, witnessed by explicit models with `βΦ = 0` and `βy m₁ ≠ βy m₂`. -/
theorem exists_not_minimal_without_relaxedAssoc (hΦ : Measurable Φ) (hdZ : 0 < dZ) :
    let M : Set (StructuralEqModel dZ dX dΦ Φ) := Set.univ
    let s' : Measure (ObsSpace dZ dX) →
        Matrix (Fin dΦ) (Fin dZ) ℝ × EuclideanSpace ℝ (Fin dZ) :=
      fun μ ↦ (βΦOfLaw (dZ := dZ) Φ μ, if βΦOfLaw (dZ := dZ) Φ μ = 0 then 0 else βyOfLaw μ)
    ∃ T' : Set (EuclideanSpace ℝ (Fin dZ)) →
        Matrix (Fin dΦ) (Fin dZ) ℝ × EuclideanSpace ℝ (Fin dZ) →
        Set (EuclideanSpace ℝ (Fin dΦ)),
      IsSound M s' T' ∧ IsPComplete M s' T' ∧
        ¬ AtLeastAsInformative M s' (obsStat (dZ := dZ) Φ) ∧
        ∃ m₁ m₂ : StructuralEqModel dZ dX dΦ Φ,
          βΦOfLaw (dZ := dZ) Φ (obsLaw m₁) = 0 ∧
          βΦOfLaw (dZ := dZ) Φ (obsLaw m₂) = 0 ∧
          βyOfLaw (obsLaw m₁) ≠ βyOfLaw (obsLaw m₂) := by
  intro M s'
  let T' : Set (EuclideanSpace ℝ (Fin dZ)) →
      Matrix (Fin dΦ) (Fin dZ) ℝ × EuclideanSpace ℝ (Fin dZ) →
      Set (EuclideanSpace ℝ (Fin dΦ)) :=
    fun Γ st ↦ if st.1 = 0 then Set.univ else solutionMap Γ st.1 st.2
  let i₀ : Fin dZ := ⟨0, hdZ⟩
  let zT : EuclideanSpace ℝ (Fin dZ) := EuclideanSpace.single i₀ 1
  let zF : EuclideanSpace ℝ (Fin dZ) := EuclideanSpace.single i₀ (-1)
  have hz : zT ≠ zF := twoPointAxis_ne i₀
  let m₁ := twoPointSEM Φ zT zF 0 0 0 0 0; let m₂ := twoPointSEM Φ zT zF 0 0 1 0 0
  have hβΦ_zero : ∀ g : ℝ,
      βΦOfLaw (dZ := dZ) Φ (obsLaw (twoPointSEM Φ zT zF 0 0 g 0 0)) = 0 := fun g ↦ by
    ext j i; rw [twoPointSEM_βΦ hΦ zT zF hz, Matrix.zero_apply]; ring
  have hβΦ₁ : βΦOfLaw (dZ := dZ) Φ (obsLaw m₁) = 0 := hβΦ_zero 0
  have hβΦ₂ : βΦOfLaw (dZ := dZ) Φ (obsLaw m₂) = 0 := hβΦ_zero 1
  have hβy_ne : βyOfLaw (obsLaw m₁) ≠ βyOfLaw (obsLaw m₂) := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin dZ) ↦ v i₀) h
    rw [twoPointSEM_βy zT zF hz, twoPointSEM_βy zT zF hz] at h0
    simp only [inner_zero_left, zero_add, sub_self, mul_zero, zero_mul, sub_zero] at h0
    rw [twoPointAxis_sub i₀] at h0; linarith
  refine ⟨T', ?_, ?_, ?_, ⟨m₁, m₂, hβΦ₁, hβΦ₂, hβy_ne⟩⟩
  · intro m _ Γ hγ
    by_cases h0 : βΦOfLaw (dZ := dZ) Φ (obsLaw m) = 0
    · simp [T', s', h0]
    · simp only [T', s', h0, ↓reduceIte]; exact solutionMap_isSound hΦ M m (Set.mem_univ m) Γ hγ
  · intro m _ Γ hγ θ hθ
    by_cases h0 : βΦOfLaw (dZ := dZ) Φ (obsLaw m) = 0
    · have hmem : θ ∈ solutionMap Γ (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m)) := by
        rw [mem_solutionMap_iff]
        have hres : affineResidual (βΦOfLaw (dZ := dZ) Φ (obsLaw m)) (βyOfLaw (obsLaw m)) θ =
            m.γg := by rw [γg_eq_affineResidual hΦ m]; ext i; simp [affineResidual_apply, h0]
        rwa [hres]
      exact solutionMap_isPComplete hΦ m (Set.mem_univ m) Γ hγ θ hmem
    · simp only [T', s', h0, ↓reduceIte] at hθ
      exact solutionMap_isPComplete hΦ m (Set.mem_univ m) Γ hγ θ hθ
  · rintro ⟨f, hf⟩
    have hs'_eq : s' (obsLaw m₁) = s' (obsLaw m₂) := by simp [s', hβΦ₁, hβΦ₂]
    exact hβy_ne (congrArg Prod.snd (by
      rw [hf m₁ (Set.mem_univ _), hf m₂ (Set.mem_univ _), hs'_eq] :
        obsStat (dZ := dZ) Φ (obsLaw m₁) = obsStat (dZ := dZ) Φ (obsLaw m₂)))

end Optimality

/-! ### Appendix B.1 & B.1.1: Restricted SEM Classes, Bounded Outcomes, and Logistic Sections -/

section RestrictedClasses

variable {dZ dX dΦ : ℕ} {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}

/-- Restricted structural equation model class fixing latent noise spaces `EZ`, `EX`, `EY`,
observable domains `ΩZ`, `ΩX`, `ΩY`, and structural function classes `FZ`, `FX`, `GY`. -/
structure RestrictedSEMClass (dZ dX dΦ : ℕ)
    (Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)) : Type 1 where
  /-- Fixed latent instrument noise space. -/
  EZ : Type
  /-- Fixed latent treatment noise space. -/
  EX : Type
  /-- Fixed latent outcome noise space. -/
  EY : Type
  [instMeasEZ : MeasurableSpace EZ]
  [instMeasEX : MeasurableSpace EX]
  [instMeasEY : MeasurableSpace EY]
  /-- Restricted instrument support $\Omega_{\bm{Z}}$. -/
  ΩZ : Set (EuclideanSpace ℝ (Fin dZ))
  /-- Restricted treatment support $\Omega_{\bm{X}}$. -/
  ΩX : Set (EuclideanSpace ℝ (Fin dX))
  /-- Restricted outcome support $\Omega_Y$. -/
  ΩY : Set ℝ
  /-- Allowed instrument mechanisms $\mathcal{F}_{\bm{z}}$. -/
  FZ : Set (EZ → EuclideanSpace ℝ (Fin dZ))
  /-- Allowed treatment mechanisms $\mathcal{F}_{\bm{x}}$. -/
  FX : Set (EuclideanSpace ℝ (Fin dZ) → EX → EuclideanSpace ℝ (Fin dX))
  /-- Allowed outcome residual mechanisms $\mathcal{G}_y$. -/
  GY : Set (EuclideanSpace ℝ (Fin dZ) → EY → ℝ)

/-- Scoped `MeasurableSpace` instance on `C.EZ`. -/
scoped instance instMeasurableSpaceRestrictedSEMClassEZ (C : RestrictedSEMClass dZ dX dΦ Φ) :
    MeasurableSpace C.EZ := C.instMeasEZ
/-- Scoped `MeasurableSpace` instance on `C.EX`. -/
scoped instance instMeasurableSpaceRestrictedSEMClassEX (C : RestrictedSEMClass dZ dX dΦ Φ) :
    MeasurableSpace C.EX := C.instMeasEX
/-- Scoped `MeasurableSpace` instance on `C.EY`. -/
scoped instance instMeasurableSpaceRestrictedSEMClassEY (C : RestrictedSEMClass dZ dX dΦ Φ) :
    MeasurableSpace C.EY := C.instMeasEY

/-- Set of structural equation models belonging to a restricted class `C`. -/
def RestrictedSEMClass.models (C : RestrictedSEMClass dZ dX dΦ Φ) :
    Set (StructuralEqModel dZ dX dΦ Φ) :=
  {m | m.EZ = C.EZ ∧ m.EX = C.EX ∧ m.EY = C.EY ∧
    HEq m.instMeasEZ C.instMeasEZ ∧ HEq m.instMeasEX C.instMeasEX ∧
    HEq m.instMeasEY C.instMeasEY ∧ (∃ fZ ∈ C.FZ, HEq m.fZ fZ ∧ ∀ e, fZ e ∈ C.ΩZ) ∧
    (∃ fX ∈ C.FX, HEq m.fX fX ∧ ∀ z ∈ C.ΩZ, ∀ e, fX z e ∈ C.ΩX) ∧
    (∃ gY ∈ C.GY, HEq m.gY gY ∧
      ∀ x ∈ C.ΩX, ∀ z ∈ C.ΩZ, ∀ e, inner ℝ m.θStar (Φ x) + gY z e ∈ C.ΩY)}
lemma RestrictedSEMClass.models_def (C : RestrictedSEMClass dZ dX dΦ Φ) :
    C.models = {m | m.EZ = C.EZ ∧ m.EX = C.EX ∧ m.EY = C.EY ∧
      HEq m.instMeasEZ C.instMeasEZ ∧ HEq m.instMeasEX C.instMeasEX ∧
      HEq m.instMeasEY C.instMeasEY ∧ (∃ fZ ∈ C.FZ, HEq m.fZ fZ ∧ ∀ e, fZ e ∈ C.ΩZ) ∧
      (∃ fX ∈ C.FX, HEq m.fX fX ∧ ∀ z ∈ C.ΩZ, ∀ e, fX z e ∈ C.ΩX) ∧
      (∃ gY ∈ C.GY, HEq m.gY gY ∧
        ∀ x ∈ C.ΩX, ∀ z ∈ C.ΩZ, ∀ e, inner ℝ m.θStar (Φ x) + gY z e ∈ C.ΩY)} := rfl
@[simp, grind =] lemma RestrictedSEMClass.mem_models_iff (C : RestrictedSEMClass dZ dX dΦ Φ)
    (m : StructuralEqModel dZ dX dΦ Φ) :
    m ∈ C.models ↔ m.EZ = C.EZ ∧ m.EX = C.EX ∧ m.EY = C.EY ∧
      HEq m.instMeasEZ C.instMeasEZ ∧ HEq m.instMeasEX C.instMeasEX ∧
      HEq m.instMeasEY C.instMeasEY ∧ (∃ fZ ∈ C.FZ, HEq m.fZ fZ ∧ ∀ e, fZ e ∈ C.ΩZ) ∧
      (∃ fX ∈ C.FX, HEq m.fX fX ∧ ∀ z ∈ C.ΩZ, ∀ e, fX z e ∈ C.ΩX) ∧
      (∃ gY ∈ C.GY, HEq m.gY gY ∧
        ∀ x ∈ C.ΩX, ∀ z ∈ C.ΩZ, ∀ e, inner ℝ m.θStar (Φ x) + gY z e ∈ C.ΩY) := Iff.rfl

private lemma heq_app₁ {α₁ α₂ : Type} {γ : Type*} {f₁ : α₁ → γ} {f₂ : α₂ → γ}
    (hα : α₁ = α₂) (hf : HEq f₁ f₂) (a : α₁) : f₁ a = f₂ (cast hα a) := by
  subst hα; cases eq_of_heq hf; rfl
private lemma heq_app₂ {α : Type*} {β₁ β₂ : Type} {γ : Type*}
    {f₁ : α → β₁ → γ} {f₂ : α → β₂ → γ} (hβ : β₁ = β₂) (hf : HEq f₁ f₂) (a : α) (b : β₁) :
    f₁ a b = f₂ a (cast hβ b) := by subst hβ; cases eq_of_heq hf; rfl
private lemma measurable_cast {α₁ α₂ : Type} [m₁ : MeasurableSpace α₁]
    [m₂ : MeasurableSpace α₂] (hα : α₁ = α₂) (hm : HEq m₁ m₂) : Measurable (cast hα) := by
  subst hα; cases eq_of_heq hm; exact measurable_id
private lemma heq_measurable₁ {α₁ α₂ : Type} {γ : Type*} [m₁ : MeasurableSpace α₁]
    [m₂ : MeasurableSpace α₂] [MeasurableSpace γ] (hα : α₁ = α₂) (hm : HEq m₁ m₂)
    {f₁ : α₁ → γ} {f₂ : α₂ → γ} (hf : HEq f₁ f₂) (hf₁ : Measurable f₁) : Measurable f₂ := by
  subst hα; cases eq_of_heq hm; cases eq_of_heq hf; exact hf₁
private lemma heq_measurable₂ {α : Type*} {β₁ β₂ : Type} {γ : Type*} [MeasurableSpace α]
    [m₁ : MeasurableSpace β₁] [m₂ : MeasurableSpace β₂] [MeasurableSpace γ]
    (hβ : β₁ = β₂) (hm : HEq m₁ m₂) {f₁ : α → β₁ → γ} {f₂ : α → β₂ → γ}
    (hf : HEq f₁ f₂) (hf₁ : Measurable (Function.uncurry f₁)) :
    Measurable (Function.uncurry f₂) := by
  subst hβ; cases eq_of_heq hm; cases eq_of_heq hf; exact hf₁

private lemma mem_ΩZ_of_models {C : RestrictedSEMClass dZ dX dΦ Φ}
    {m : StructuralEqModel dZ dX dΦ Φ} (hm : m ∈ C.models) (ω : m.Ω) : m.Z ω ∈ C.ΩZ := by
  obtain ⟨hZ, _, _, _, _, _, ⟨fZ, _, hheqZ, hΩZ⟩, _, _⟩ := hm
  rw [StructuralEqModel.Z_apply, heq_app₁ hZ hheqZ]; exact hΩZ _

private lemma mem_ΩX_of_models {C : RestrictedSEMClass dZ dX dΦ Φ}
    {m : StructuralEqModel dZ dX dΦ Φ} (hm : m ∈ C.models) (ω : m.Ω) : m.X ω ∈ C.ΩX := by
  have hZ := mem_ΩZ_of_models hm ω
  obtain ⟨_, hX, _, _, _, _, _, ⟨fX, _, hheqX, hΩX⟩, _⟩ := hm
  rw [StructuralEqModel.X_apply, heq_app₂ hX hheqX]; exact hΩX _ hZ _

/-- Soundness of `solutionMap` over any restricted SEM class `C`. -/
theorem restrictedSEMClass_isSound (hΦ : Measurable Φ) (C : RestrictedSEMClass dZ dX dΦ Φ) :
    IsSound C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) :=
  solutionMap_isSound hΦ C.models

@[reducible] private noncomputable def transportRestrictedSEM
    (C : RestrictedSEMClass dZ dX dΦ Φ) (m : StructuralEqModel dZ dX dΦ Φ)
    (hZ : m.EZ = C.EZ) (hX : m.EX = C.EX)
    (hmZ : HEq m.instMeasEZ C.instMeasEZ) (hmX : HEq m.instMeasEX C.instMeasEX)
    (fZ : C.EZ → EuclideanSpace ℝ (Fin dZ)) (hheqZ : HEq m.fZ fZ)
    (fX : EuclideanSpace ℝ (Fin dZ) → C.EX → EuclideanSpace ℝ (Fin dX)) (hheqX : HEq m.fX fX)
    (gY : EuclideanSpace ℝ (Fin dZ) → C.EY → ℝ) (hgY_meas : Measurable (Function.uncurry gY))
    (εY' : m.Ω → C.EY) (hεY' : Measurable εY') (θ : EuclideanSpace ℝ (Fin dΦ))
    (hmemLp : MemLp (fun ω ↦ gY (m.Z ω) (εY' ω)) 2 m.P) :
    StructuralEqModel dZ dX dΦ Φ :=
  have hZ_eq : ∀ ω, fZ (cast hZ (m.εZ ω)) = m.Z ω := fun ω ↦ (heq_app₁ hZ hheqZ (m.εZ ω)).symm
  have hX_eq : ∀ ω, fX (fZ (cast hZ (m.εZ ω))) (cast hX (m.εX ω)) = m.X ω := fun ω ↦ by
    rw [hZ_eq ω]; exact (heq_app₂ hX hheqX (m.Z ω) (m.εX ω)).symm
  { Ω := m.Ω, P := m.P, EZ := C.EZ, EX := C.EX, EY := C.EY,
    εZ := fun ω ↦ cast hZ (m.εZ ω), εX := fun ω ↦ cast hX (m.εX ω), εY := εY',
    fZ := fZ, fX := fX, gY := gY, θStar := θ,
    measurable_εZ := (measurable_cast hZ hmZ).comp m.measurable_εZ,
    measurable_εX := (measurable_cast hX hmX).comp m.measurable_εX,
    measurable_εY := hεY', measurable_fZ := heq_measurable₁ hZ hmZ hheqZ m.measurable_fZ,
    measurable_fX := heq_measurable₂ hX hmX hheqX m.measurable_fX, measurable_gY := hgY_meas,
    memLp_Z := fun i ↦ by simp_rw [hZ_eq]; exact m.memLp_Z i,
    memLp_ΦX := fun j ↦ by simp_rw [hX_eq]; exact m.memLp_ΦX j,
    memLp_gY := by simp_rw [hZ_eq]; exact hmemLp }

private lemma transportRestrictedSEM_spec
    (C : RestrictedSEMClass dZ dX dΦ Φ) (m : StructuralEqModel dZ dX dΦ Φ)
    (hZ : m.EZ = C.EZ) (hX : m.EX = C.EX)
    (hmZ : HEq m.instMeasEZ C.instMeasEZ) (hmX : HEq m.instMeasEX C.instMeasEX)
    (fZ : C.EZ → EuclideanSpace ℝ (Fin dZ)) (hfZ : fZ ∈ C.FZ) (hheqZ : HEq m.fZ fZ)
    (hΩZ : ∀ e, fZ e ∈ C.ΩZ) (fX : EuclideanSpace ℝ (Fin dZ) → C.EX → EuclideanSpace ℝ (Fin dX))
    (hfX : fX ∈ C.FX) (hheqX : HEq m.fX fX) (hΩX : ∀ z ∈ C.ΩZ, ∀ e, fX z e ∈ C.ΩX)
    (gY : EuclideanSpace ℝ (Fin dZ) → C.EY → ℝ) (hgY : gY ∈ C.GY)
    (hgY_meas : Measurable (Function.uncurry gY)) (εY' : m.Ω → C.EY) (hεY' : Measurable εY')
    (θ : EuclideanSpace ℝ (Fin dΦ)) (hmemLp : MemLp (fun ω ↦ gY (m.Z ω) (εY' ω)) 2 m.P)
    (hΩY : ∀ x ∈ C.ΩX, ∀ z ∈ C.ΩZ, ∀ e, inner ℝ θ (Φ x) + gY z e ∈ C.ΩY)
    (hYeq : ∀ ω, inner ℝ θ (Φ (m.X ω)) + gY (m.Z ω) (εY' ω) = m.Y ω) :
    let m_q := transportRestrictedSEM C m hZ hX hmZ hmX fZ hheqZ fX hheqX gY hgY_meas
      εY' hεY' θ hmemLp
    m_q ∈ C.models ∧ m_q.θStar = θ ∧ obsLaw m_q = obsLaw m := by
  intro m_q
  have hZ_eq : ∀ ω, m_q.Z ω = m.Z ω := fun ω ↦ (heq_app₁ hZ hheqZ (m.εZ ω)).symm
  have hX_eq : ∀ ω, m_q.X ω = m.X ω := fun ω ↦ by
    change fX (m_q.Z ω) (cast hX (m.εX ω)) = m.X ω
    rw [hZ_eq ω]; exact (heq_app₂ hX hheqX (m.Z ω) (m.εX ω)).symm
  have hY_eq : ∀ ω, m_q.Y ω = m.Y ω := fun ω ↦ by
    rw [StructuralEqModel.Y_apply, hX_eq ω, hZ_eq ω]; exact hYeq ω
  refine ⟨⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    ⟨fZ, hfZ, HEq.rfl, hΩZ⟩, ⟨fX, hfX, HEq.rfl, hΩX⟩, ⟨gY, hgY, HEq.rfl, hΩY⟩⟩, rfl, ?_⟩
  rw [obsLaw_def, obsLaw_def,
    (funext fun ω ↦ Prod.ext (hX_eq ω) (Prod.ext (hY_eq ω) (hZ_eq ω)) :
      (fun ω : m.Ω ↦ (m_q.X ω, m_q.Y ω, m_q.Z ω)) = fun ω : m.Ω ↦ (m.X ω, m.Y ω, m.Z ω))]

/-- Sufficiency of surjective sections for $P$-completeness: when `C.ΩY = Set.univ` and `C.GY`
contains a measurable function `gY` whose sections on `C.ΩZ` admit a measurable right-inverse
onto `ℝ`, `solutionMap` is $P$-complete on `C.models`. -/
theorem restrictedSEMClass_isPComplete_of_surjective_sections (hΦ : Measurable Φ)
    (C : RestrictedSEMClass dZ dX dΦ Φ) (hΩY : C.ΩY = Set.univ)
    (hSurj : ∃ gY ∈ C.GY, Measurable (Function.uncurry gY) ∧
      ∃ inv : EuclideanSpace ℝ (Fin dZ) → ℝ → C.EY,
        Measurable (Function.uncurry inv) ∧ ∀ z ∈ C.ΩZ, ∀ r : ℝ, gY z (inv z r) = r) :
    IsPComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  obtain ⟨gY, hgY, hgY_meas, inv, hinv_meas, hinv_sec⟩ := hSurj
  intro m hm Γ _ θ hθ
  have hZ_mem : ∀ ω, m.Z ω ∈ C.ΩZ := mem_ΩZ_of_models hm
  obtain ⟨hZ, hX, _, hmZ, hmX, _, ⟨fZ, hfZ, hheqZ, hΩZ⟩, ⟨fX, hfX, hheqX, hΩX⟩, _⟩ := hm
  let εY' : m.Ω → C.EY := fun ω ↦ inv (m.Z ω) (m.Y ω - inner ℝ θ (Φ (m.X ω)))
  have hεY' : Measurable εY' := hinv_meas.comp (m.measurable_Z.prodMk
    ((m.measurable_Y hΦ).sub ((continuous_const.inner continuous_id).measurable.comp
      (hΦ.comp m.measurable_X))))
  have hgY_eq : ∀ ω, gY (m.Z ω) (εY' ω) = m.Y ω - inner ℝ θ (Φ (m.X ω)) := fun ω ↦
    hinv_sec (m.Z ω) (hZ_mem ω) _
  have hmemLp : MemLp (fun ω ↦ gY (m.Z ω) (εY' ω)) 2 m.P := by
    simp_rw [hgY_eq]
    have hΦX : ∀ j : Fin dΦ, MemLp (fun ω ↦ Φ (m.X ω) j) 2 m.P := m.memLp_ΦX
    have heq : (fun ω ↦ m.Y ω - inner ℝ θ (Φ (m.X ω))) =
        m.Y - (fun ω ↦ ∑ j : Fin dΦ, θ j * Φ (m.X ω) j) := by ext ω; simp [inner_eq_sum_mul]
    rw [heq]; exact m.memLp_Y.sub (memLp_linear_comb m.P θ hΦX)
  obtain ⟨hm_q, hθ_q, hlaw⟩ := transportRestrictedSEM_spec C m hZ hX hmZ hmX fZ hfZ hheqZ hΩZ
    fX hfX hheqX hΩX gY hgY hgY_meas εY' hεY' θ hmemLp
    (fun x _ z _ e ↦ hΩY ▸ Set.mem_univ _) (fun ω ↦ by rw [hgY_eq ω]; ring)
  refine ⟨_, hm_q, ?_, hθ_q, hlaw⟩
  rw [γg_eq_affineResidual hΦ, hlaw, hθ_q]; exact hθ

private lemma exists_atom_witness {dZ dX dΦ : ℕ}
    {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ)}
    (m : StructuralEqModel dZ dX dΦ Φ) (x₀ : EuclideanSpace ℝ (Fin dX)) (y₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin dZ)) (hatom : obsLaw m {(x₀, y₀, z₀)} ≠ 0) :
    ∃ ω₀ : m.Ω, m.X ω₀ = x₀ ∧ m.Y ω₀ = y₀ ∧ m.Z ω₀ = z₀ := by
  have hmeas_pre : m.P {ω | (m.X ω, m.Y ω, m.Z ω) = (x₀, y₀, z₀)} ≠ 0 := by
    have hmap : obsLaw m {(x₀, y₀, z₀)} =
        m.P {ω | (m.X ω, m.Y ω, m.Z ω) = (x₀, y₀, z₀)} := by
      rw [obsLaw_def, Measure.map_apply_of_aemeasurable (aemeasurable_obsTuple m)
        (measurableSet_singleton _)]; rfl
    rwa [← hmap]
  obtain ⟨ω₀, hω₀⟩ : {ω : m.Ω | (m.X ω, m.Y ω, m.Z ω) = (x₀, y₀, z₀)}.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hmeas_pre
    exact hmeas_pre rfl
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hω₀; exact ⟨ω₀, hω₀⟩

private lemma not_isPComplete_of_model_gY_miss
    (C : RestrictedSEMClass dZ dX dΦ Φ) {mStar : StructuralEqModel dZ dX dΦ Φ}
    (hmStar : mStar ∈ C.models) (x₀ : EuclideanSpace ℝ (Fin dX)) (y₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin dZ)) (hatom : obsLaw mStar {(x₀, y₀, z₀)} ≠ 0)
    (hΦx₀ : Φ x₀ ≠ 0) (r₀ : ℝ)
    (hmiss : ∀ m_q ∈ C.models, ∀ ω : m_q.Ω, m_q.Z ω = z₀ → m_q.gY z₀ (m_q.εY ω) ≠ r₀) :
    ¬ IsPComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  intro hPComp
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin dΦ, Φ x₀ j₀ ≠ 0 := by by_contra! h; exact hΦx₀ (PiLp.ext h)
  let θDag : EuclideanSpace ℝ (Fin dΦ) := ((y₀ - r₀) / Φ x₀ j₀) • EuclideanSpace.single j₀ 1
  have hinner : inner ℝ θDag (Φ x₀) = y₀ - r₀ := by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp only [conj_trivial, one_mul]
    exact div_mul_cancel₀ (y₀ - r₀) hj₀
  obtain ⟨m_q, hm_q, _, hθ_q, hlaw⟩ :=
    hPComp mStar hmStar Set.univ (Set.mem_univ _) θDag (Set.mem_univ _)
  obtain ⟨ω₀, hX₀, hY₀, hZ₀⟩ := exists_atom_witness m_q x₀ y₀ z₀ (by rwa [hlaw])
  have hgY_val : m_q.gY z₀ (m_q.εY ω₀) = r₀ := by
    have hY := m_q.Y_apply ω₀; rw [hX₀, hY₀, hZ₀, hθ_q, hinner] at hY; linarith
  exact hmiss m_q hm_q ω₀ hZ₀ hgY_val

/-- Necessity of surjective sections for $P$-completeness: if `mStar ∈ C.models` has an atom
`(x₀, y₀, z₀)` with `Φ x₀ ≠ 0` and every `gY ∈ C.GY` omits `r₀` from its section at `z₀`, then
`solutionMap` is not $P$-complete on `C.models`. -/
theorem not_isPComplete_of_missing_section_value (_hΦ : Measurable Φ)
    (C : RestrictedSEMClass dZ dX dΦ Φ) {mStar : StructuralEqModel dZ dX dΦ Φ}
    (hmStar : mStar ∈ C.models) (x₀ : EuclideanSpace ℝ (Fin dX)) (y₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin dZ)) (hatom : obsLaw mStar {(x₀, y₀, z₀)} ≠ 0)
    (hΦx₀ : Φ x₀ ≠ 0) (r₀ : ℝ) (hmiss : ∀ gY ∈ C.GY, ∀ ε : C.EY, gY z₀ ε ≠ r₀) :
    ¬ IsPComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  refine not_isPComplete_of_model_gY_miss C hmStar x₀ y₀ z₀ hatom hΦx₀ r₀ fun m_q hm_q ω₀ _ ↦ ?_
  obtain ⟨_, _, hY, _, _, _, _, _, ⟨gY, hgY, hheqY, _⟩⟩ := hm_q
  rw [heq_app₂ hY hheqY]; exact hmiss gY hgY (cast hY (m_q.εY ω₀))

private lemma abs_integral_le_const_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh_meas : Measurable h) {C : ℝ}
    (hh : ∀ ω, |h ω| ≤ C) : |μ[h]| ≤ C :=
  (abs_integral_le_integral_abs).trans ((integral_mono_ae
    (Integrable.of_bound hh_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh ω)).abs
    (integrable_const C) (Filter.Eventually.of_forall hh)).trans_eq (by simp))

private lemma abs_covariance_le_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    {K R : ℝ} (_hK : 0 ≤ K) (_hR : 0 ≤ R) (hf : ∀ ω, |f ω| ≤ K) (hg : ∀ ω, |g ω| ≤ R) :
    |cov[f, g; μ]| ≤ 4 * K * R := by
  have hEf := abs_integral_le_const_of_bound μ hf_meas hf
  have hEg := abs_integral_le_const_of_bound μ hg_meas hg
  rw [covariance]
  refine abs_integral_le_const_of_bound μ
    ((hf_meas.sub measurable_const).mul (hg_meas.sub measurable_const)) fun ω ↦ ?_
  dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
  have h1 : |f ω - μ[f]| ≤ 2 * K := (abs_sub (f ω) (μ[f])).trans (by linarith [hf ω, hEf])
  have h2 : |g ω - μ[g]| ≤ 2 * R := (abs_sub (g ω) (μ[g])).trans (by linarith [hg ω, hEg])
  calc |f ω - μ[f]| * |g ω - μ[g]| ≤ (2 * K) * (2 * R) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 4 * K * R := by ring

private lemma not_isComplete_of_model_gY_bound (hΦ : Measurable Φ)
    (C : RestrictedSEMClass dZ dX dΦ Φ) {mStar : StructuralEqModel dZ dX dΦ Φ}
    (hmStar : mStar ∈ C.models) (hAssoc : RelaxedAssoc mStar)
    (hBoundedZ : Bornology.IsBounded C.ΩZ)
    (hBoundedG : ∃ K : ℝ, ∀ m_q ∈ C.models, ∀ ω : m_q.Ω, |m_q.gY (m_q.Z ω) (m_q.εY ω)| ≤ K) :
    ¬ IsComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  intro hComp
  obtain ⟨K₀, hK₀⟩ := hBoundedG
  set K := max K₀ 0; have hK : 0 ≤ K := le_max_right K₀ 0
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin dZ))).mp hBoundedZ
  set R := max R₀ 0; have hR : 0 ≤ R := le_max_right R₀ 0
  set βΦ := βΦOfLaw (dZ := dZ) Φ (obsLaw mStar); set βy := βyOfLaw (obsLaw mStar)
  have hne : ∃ j₀ : Fin dΦ, ∃ i₀ : Fin dZ, βΦ j₀ i₀ ≠ 0 := by
    by_contra! h; exact hAssoc (Matrix.ext fun j i ↦ h j i)
  obtain ⟨j₀, i₀, hij₀⟩ := hne
  let θDag : EuclideanSpace ℝ (Fin dΦ) :=
    ((|βy i₀| + 4 * K * R + 1) / βΦ j₀ i₀) • EuclideanSpace.single j₀ 1
  obtain ⟨m_q, hm_q, hθ_q, hstat_q⟩ :=
    hComp mStar hmStar Set.univ (Set.mem_univ _) θDag (Set.mem_univ _)
  have hβΦ_q : βΦOfLaw (dZ := dZ) Φ (obsLaw m_q) = βΦ := by
    simpa [obsStat_fst] using congrArg Prod.fst hstat_q
  have hβy_q : βyOfLaw (obsLaw m_q) = βy := by
    simpa [obsStat_snd] using congrArg Prod.snd hstat_q
  have hγ_eq : m_q.γg i₀ = βy i₀ - ((|βy i₀| + 4 * K * R + 1) / βΦ j₀ i₀) * βΦ j₀ i₀ := by
    rw [γg_eq_affineResidual hΦ m_q, affineResidual_apply, hβΦ_q, hβy_q, hθ_q]; congr 1
    rw [Finset.sum_eq_single j₀] <;> simp +contextual [θDag]
  rw [div_mul_cancel₀ _ hij₀] at hγ_eq
  have hγ_lower : 4 * K * R + 1 ≤ |m_q.γg i₀| := by
    rw [hγ_eq]
    have habs := abs_sub_abs_le_abs_sub (|βy i₀| + 4 * K * R + 1) (βy i₀)
    rw [abs_of_nonneg (by positivity), abs_sub_comm] at habs; linarith
  have hγ_upper : |m_q.γg i₀| ≤ 4 * K * R := by
    rw [StructuralEqModel.γg_apply]
    refine abs_covariance_le_of_bound m_q.P
      (m_q.measurable_gY.comp (m_q.measurable_Z.prodMk m_q.measurable_εY))
      ((EuclideanSpace.proj i₀).continuous.measurable.comp m_q.measurable_Z) hK hR
      (fun ω ↦ (hK₀ m_q hm_q ω).trans (le_max_left K₀ 0)) fun ω ↦ ?_
    have hball : dist (m_q.Z ω) 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ (mem_ΩZ_of_models hm_q ω))
    rw [dist_zero_right] at hball
    exact (PiLp.norm_apply_le (m_q.Z ω) i₀).trans (hball.trans (le_max_left R₀ 0))
  linarith

/-- Necessity of unbounded sections for summary-statistic completeness (`IsComplete`): when `C.ΩZ`
is bounded, all sections in `C.GY` are uniformly bounded on `C.ΩZ` (hence omit values outside
`[-K, K]`), and `mStar ∈ C.models` satisfies `RelaxedAssoc`, `solutionMap` is not `IsComplete`
on `C.models`. -/
theorem not_isComplete_of_missing_section_value (hΦ : Measurable Φ)
    (C : RestrictedSEMClass dZ dX dΦ Φ) {mStar : StructuralEqModel dZ dX dΦ Φ}
    (hmStar : mStar ∈ C.models) (hAssoc : RelaxedAssoc mStar)
    (hBoundedZ : Bornology.IsBounded C.ΩZ)
    (hBoundedG : ∃ K : ℝ, ∀ gY ∈ C.GY, ∀ z ∈ C.ΩZ, ∀ ε : C.EY, |gY z ε| ≤ K) :
    ¬ IsComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  obtain ⟨K, hK⟩ := hBoundedG
  refine not_isComplete_of_model_gY_bound hΦ C hmStar hAssoc hBoundedZ ⟨K, ?_⟩
  intro m_q hm_q ω; have hZ := mem_ΩZ_of_models hm_q ω
  obtain ⟨_, _, hY, _, _, _, _, _, ⟨gY, hgY, hheqY, _⟩⟩ := hm_q
  rw [heq_app₂ hY hheqY]; exact hK gY hgY (m_q.Z ω) hZ (cast hY (m_q.εY ω))

private lemma model_gY_bound_of_bounded_outcome
    (C : RestrictedSEMClass dZ dX dΦ Φ) (hBoundedY : Bornology.IsBounded C.ΩY)
    (hGY : C.GY.Subsingleton ∨ ∃ x₁ ∈ C.ΩX, Φ x₁ = 0)
    {mStar : StructuralEqModel dZ dX dΦ Φ} (hmStar : mStar ∈ C.models)
    (x₀ : EuclideanSpace ℝ (Fin dX)) (hx₀ : x₀ ∈ C.ΩX) :
    ∃ K : ℝ, ∀ m_q ∈ C.models, ∀ ω : m_q.Ω, |m_q.gY (m_q.Z ω) (m_q.εY ω)| ≤ K := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hBoundedY
  have hY_abs : ∀ y ∈ C.ΩY, |y| ≤ M₀ := fun y hy ↦ by
    have h := Metric.mem_closedBall.mp (hM₀ hy); rwa [Real.dist_eq, sub_zero] at h
  rcases hGY with hSub | ⟨x₁, hx₁, hΦx₁⟩
  · obtain ⟨_, _, _, _, _, _, _, _, ⟨gY₀, hgY₀, _, hΩY₀⟩⟩ := hmStar
    refine ⟨M₀ + |inner ℝ mStar.θStar (Φ x₀)|, fun m_q hm_q ω ↦ ?_⟩
    have hZ := mem_ΩZ_of_models hm_q ω
    obtain ⟨_, _, hY, _, _, _, _, _, ⟨gY, hgY, hheqY, _⟩⟩ := hm_q
    rw [heq_app₂ hY hheqY, hSub hgY hgY₀]
    have habs := hY_abs _ (hΩY₀ x₀ hx₀ (m_q.Z ω) hZ (cast hY (m_q.εY ω)))
    have htri := abs_sub (inner ℝ mStar.θStar (Φ x₀) + gY₀ (m_q.Z ω) (cast hY (m_q.εY ω)))
      (inner ℝ mStar.θStar (Φ x₀))
    simp only [add_sub_cancel_left] at htri; linarith
  · refine ⟨M₀, fun m_q hm_q ω ↦ ?_⟩
    have hZ := mem_ΩZ_of_models hm_q ω
    obtain ⟨_, _, hY, _, _, _, _, _, ⟨gY, _, hheqY, hΩY⟩⟩ := hm_q
    rw [heq_app₂ hY hheqY]
    have hmem := hΩY x₁ hx₁ (m_q.Z ω) hZ (cast hY (m_q.εY ω))
    rw [hΦx₁, inner_zero_right, zero_add] at hmem; exact hY_abs _ hmem

/-- Incompleteness under bounded outcomes: when `C.ΩY` and `C.ΩZ` are bounded, `C.GY` is a
singleton (or `0` lies in `Φ '' C.ΩX`), and `mStar ∈ C.models` satisfies `RelaxedAssoc` and has
an atom `(x₀, y₀, z₀)` with `Φ x₀ ≠ 0`, `solutionMap` is neither $P$-complete nor complete on
`C.models`. -/
theorem not_isPComplete_of_bounded_outcome (hΦ : Measurable Φ) (C : RestrictedSEMClass dZ dX dΦ Φ)
    (hBoundedY : Bornology.IsBounded C.ΩY) (hBoundedZ : Bornology.IsBounded C.ΩZ)
    (hGY : C.GY.Subsingleton ∨ ∃ x₁ ∈ C.ΩX, Φ x₁ = 0)
    {mStar : StructuralEqModel dZ dX dΦ Φ} (hmStar : mStar ∈ C.models) (hAssoc : RelaxedAssoc mStar)
    (x₀ : EuclideanSpace ℝ (Fin dX)) (y₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin dZ))
    (hatom : obsLaw mStar {(x₀, y₀, z₀)} ≠ 0) (hΦx₀ : Φ x₀ ≠ 0) :
    ¬ IsPComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) ∧
      ¬ IsComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  obtain ⟨ω₀, hX₀, _, _⟩ := exists_atom_witness mStar x₀ y₀ z₀ hatom
  obtain ⟨K, hK⟩ := model_gY_bound_of_bounded_outcome C hBoundedY hGY hmStar x₀
    (hX₀ ▸ mem_ΩX_of_models hmStar ω₀)
  refine ⟨?_, not_isComplete_of_model_gY_bound hΦ C hmStar hAssoc hBoundedZ ⟨K, hK⟩⟩
  refine not_isPComplete_of_model_gY_miss C hmStar x₀ y₀ z₀ hatom hΦx₀ (K + 1)
    fun m_q hm_q ω hZ heq ↦ ?_
  have hle := hK m_q hm_q ω; rw [hZ, heq] at hle; linarith [le_abs_self (K + 1)]

/-- Incompleteness under binary outcomes `C.ΩY = {0, 1}`. -/
theorem not_isPComplete_of_binary_outcome (hΦ : Measurable Φ) (C : RestrictedSEMClass dZ dX dΦ Φ)
    (hbin : C.ΩY = {0, 1}) (hBoundedZ : Bornology.IsBounded C.ΩZ)
    (hGY : C.GY.Subsingleton ∨ ∃ x₁ ∈ C.ΩX, Φ x₁ = 0)
    {mStar : StructuralEqModel dZ dX dΦ Φ} (hmStar : mStar ∈ C.models) (hAssoc : RelaxedAssoc mStar)
    (x₀ : EuclideanSpace ℝ (Fin dX)) (y₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin dZ))
    (hatom : obsLaw mStar {(x₀, y₀, z₀)} ≠ 0) (hΦx₀ : Φ x₀ ≠ 0) :
    ¬ IsPComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) ∧
      ¬ IsComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) :=
  not_isPComplete_of_bounded_outcome hΦ C
    (hbin ▸ ((Set.finite_singleton (1 : ℝ)).insert 0).isBounded)
    hBoundedZ hGY hmStar hAssoc x₀ y₀ z₀ hatom hΦx₀

/-- Logistic section function $g_y(\bm{z}, \epsilon_y) = \frac{a}{1 + e^{-\epsilon_y}}$. -/
noncomputable def logisticSection {dZ : ℕ} (a : ℝ) (_ : EuclideanSpace ℝ (Fin dZ)) (ε : ℝ) : ℝ :=
  a / (1 + Real.exp (-ε))
lemma logisticSection_def {dZ : ℕ} (a : ℝ) (z : EuclideanSpace ℝ (Fin dZ)) (ε : ℝ) :
    logisticSection a z ε = a / (1 + Real.exp (-ε)) := rfl
@[simp, grind =] lemma logisticSection_apply {dZ : ℕ} (a : ℝ) (z : EuclideanSpace ℝ (Fin dZ))
    (ε : ℝ) : logisticSection a z ε = a / (1 + Real.exp (-ε)) := rfl

/-- For `a > 0`, every logistic section value lies strictly in the open interval `(0, a)`. -/
theorem logisticSection_mem_Ioo {dZ : ℕ} {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ (Fin dZ))
    (ε : ℝ) : logisticSection a z ε ∈ Set.Ioo 0 a :=
  ⟨div_pos ha (by positivity), div_lt_self ha (by linarith [Real.exp_pos (-ε)])⟩

/-- Logistic outcome interval bounds: for `a > 0` and `Φ x 0 > 0`, if
`y = inner ℝ θ (Φ x) + logisticSection a z ε`, then `(y - a) / Φ x 0 < θ 0 < y / Φ x 0`. -/
theorem logistic_outcome_bounds {dZ dX : ℕ}
    {Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin 1)} {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin dX)} (hΦx : 0 < Φ x 0) (θ : EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin dZ)) (ε y : ℝ)
    (hy : y = inner ℝ θ (Φ x) + logisticSection a z ε) :
    (y - a) / Φ x 0 < θ 0 ∧ θ 0 < y / Φ x 0 := by
  obtain ⟨h0, ha'⟩ := logisticSection_mem_Ioo ha z ε
  rw [(by simp [inner_eq_sum_mul] : inner ℝ θ (Φ x) = θ 0 * Φ x 0)] at hy
  exact ⟨(div_lt_iff₀ hΦx).mpr (by linarith), (lt_div_iff₀ hΦx).mpr (by linarith)⟩

/-- Scalar version of the logistic outcome interval bounds. -/
theorem logistic_outcome_bounds_real {dZ : ℕ} {a φ : ℝ} (ha : 0 < a) (hφ : 0 < φ)
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin dZ)) (ε y : ℝ)
    (hy : y = θ * φ + logisticSection a z ε) : (y - a) / φ < θ ∧ θ < y / φ := by
  obtain ⟨h0, ha'⟩ := logisticSection_mem_Ioo ha z ε
  exact ⟨(div_lt_iff₀ hφ).mpr (by linarith), (lt_div_iff₀ hφ).mpr (by linarith)⟩

/-- Sharpness witness for zero features: when `Φ = 0`, `solutionMap` remains both $P$-complete
and complete on a restricted class `C` with binary outcome domain `C.ΩY = {0, 1}` and
non-surjective sections `C.GY = {fun _ b ↦ if b then 1 else 0}`. -/
theorem exists_complete_bounded_outcome_of_zero_phi (dZ dX dΦ : ℕ) :
    let Φ : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dΦ) := fun _ ↦ 0
    ∃ C : RestrictedSEMClass dZ dX dΦ Φ,
      Bornology.IsBounded C.ΩY ∧ Bornology.IsBounded C.ΩZ ∧ C.models.Nonempty ∧
        (∀ gY ∈ C.GY, ∀ z ∈ C.ΩZ, ¬ Function.Surjective (gY z)) ∧
        IsPComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) ∧
        IsComplete C.models (obsStat (dZ := dZ) Φ) (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
  intro Φ
  let gY₀ : EuclideanSpace ℝ (Fin dZ) → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  let C : RestrictedSEMClass dZ dX dΦ Φ :=
    { EZ := Unit, EX := Unit, EY := Bool, ΩZ := {0}, ΩX := {0}, ΩY := {0, 1},
      FZ := {fun _ ↦ 0}, FX := {fun _ _ ↦ 0}, GY := {gY₀} }
  have hPComp : IsPComplete C.models (obsStat (dZ := dZ) Φ)
      (fun Γ st ↦ solutionMap Γ st.1 st.2) := by
    intro m hm Γ _ θ hθ
    obtain ⟨hZ, hX, hY, hmZ, hmX, hmY, ⟨fZ, hfZ, hheqZ, hΩZ⟩,
      ⟨fX, hfX, hheqX, hΩX⟩, ⟨gY, hgY, hheqY, hΩY⟩⟩ := hm
    have hgeq : (fun ω ↦ gY (m.Z ω) (cast hY (m.εY ω))) = fun ω ↦ m.gY (m.Z ω) (m.εY ω) :=
      funext fun ω ↦ (heq_app₂ hY hheqY (m.Z ω) (m.εY ω)).symm
    obtain ⟨hm_q, hθ_q, hlaw⟩ := transportRestrictedSEM_spec C m hZ hX hmZ hmX fZ hfZ hheqZ hΩZ
      fX hfX hheqX hΩX gY hgY (heq_measurable₂ hY hmY hheqY m.measurable_gY)
      (fun ω ↦ cast hY (m.εY ω)) ((measurable_cast hY hmY).comp m.measurable_εY) θ
      (by rw [hgeq]; exact m.memLp_gY) (fun x hx z hz e ↦ by simpa [Φ] using hΩY x hx z hz e)
      (fun ω ↦ by rw [StructuralEqModel.Y_apply, congrFun hgeq ω]; simp [Φ])
    refine ⟨_, hm_q, ?_, hθ_q, hlaw⟩
    rw [γg_eq_affineResidual measurable_const, hlaw, hθ_q]; exact hθ
  refine ⟨C, ((Set.finite_singleton (1 : ℝ)).insert 0).isBounded,
    (Set.finite_singleton (0 : EuclideanSpace ℝ (Fin dZ))).isBounded, ?_, ?_, hPComp,
    isComplete_of_isConstraintComplete (isConstraintComplete_of_isPComplete hPComp)⟩
  · let m₀ : StructuralEqModel dZ dX dΦ Φ :=
      { Ω := Bool, P := boolHalfMeasure, EZ := Unit, EX := Unit, EY := Bool,
        εZ := fun _ ↦ (), εX := fun _ ↦ (), εY := id, fZ := fun _ ↦ 0, fX := fun _ _ ↦ 0,
        gY := gY₀, θStar := 0, measurable_εZ := measurable_const, measurable_εX := measurable_const,
        measurable_εY := measurable_id, measurable_fZ := measurable_const,
        measurable_fX := measurable_const, memLp_gY := MemLp.of_discrete,
        measurable_gY := (Measurable.of_discrete (α := Bool)).comp continuous_snd.measurable,
        memLp_Z := fun _ ↦ MemLp.of_discrete, memLp_ΦX := fun _ ↦ MemLp.of_discrete }
    exact ⟨m₀, ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl,
      ⟨_, rfl, HEq.rfl, fun _ ↦ Set.mem_singleton 0⟩,
      ⟨_, rfl, HEq.rfl, fun _ _ _ ↦ Set.mem_singleton 0⟩,
      ⟨gY₀, rfl, HEq.rfl, fun x _ z _ b ↦ by cases b <;> simp [C, Φ, gY₀]⟩⟩⟩
  · intro gY hgY z _ hsurj; rw [Set.mem_singleton_iff] at hgY; subst hgY
    obtain ⟨b, hb⟩ := hsurj 2; cases b <;> simp [gY₀] at hb

end RestrictedClasses

end Papers.arxiv_2411_06913
