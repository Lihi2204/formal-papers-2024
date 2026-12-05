module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Schmüdgen, "On the Moment
   Functionals with Signed Representing Measures", arXiv:2405.08899,
   https://arxiv.org/abs/2405.08899. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Nonarchimedean.LinearOrbit
public import PaperLib.Probability.Moments.MultivariateHaviland
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Topology.Algebra.PointTopology.Separation

import Mathlib.RingTheory.FiniteType

/-!
# Definitions, Growth Subspaces, and Bridges for Signed Representing Measures

This module sets up the standing definitions and foundational bridges from Sections 2 and 3 of
Konrad Schmüdgen, *"On Moment Functionals with Signed Representing Measures"* (`arXiv:2405.08899`):

- **Character spaces and real algebraic varieties**: evaluation at a finite generating tuple
  `a : Fin d → A` embeds `A →ₐ[ℝ] ℝ` as a closed algebraic set in `Fin d → ℝ`
  (`Papers.«arxiv-2405.08899».isClosedEmbedding_charCoords`).
- **Signed representing measures and general moment functionals**:
  `Papers.«arxiv-2405.08899».IsSignedRepresentingMeasure` and
  `Papers.«arxiv-2405.08899».IsGeneralMomentFunctional`, together with support equivalences linking
  `Measure.support ⊆ K` and `IsCharRepresentingRadonMeasure` on closed `K`.
- **Growth subspaces and point separation**: `Papers.«arxiv-2405.08899».radialWeight`,
  `Papers.«arxiv-2405.08899».growthSubspace` ($\mathcal{N}_n(K)$),
  `Papers.«arxiv-2405.08899».SeparatesPoints`, and the seminorm `growthSeminorm` used in the
  necessity proof of Theorem 1.
- **Polynomial algebra specialization (Section 3)**: `polyGrowthSubspace`,
  `IsPolyGeneralMomentFunctional`, `StarCondition` $(*)$, and equivalence bridges between
  `MvPolynomial (Fin d) ℝ` and `Fin d → ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2405.08899`, Sections 2–3):
  - `\eqref{Ahatvariety}`: `charCoords`, `isClosedEmbedding_charCoords`,
    `range_charCoords_eq_zeroLocus`.
  - Section 2 Definition (general moment functional): `IsSignedRepresentingMeasure`,
    `IsGeneralMomentFunctional`.
  - Section 2 $\mathcal{N}_n(K)$ and point separation: `radialWeight`, `growthSubspace`,
    `SeparatesPoints`.
  - Section 3 $\mathcal{N}_n(K)$ and condition `(*)`: `polyGrowthSubspace`,
    `IsPolySignedRepresentingMeasure`, `IsPolyGeneralMomentFunctional`, `StarCondition`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Pointwise TauCeti.PointTopology

namespace Papers.arxiv_2405_08899

section CharacterSpace

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Any algebra with a finite generating tuple `a : Fin d → A` is of finite type over `ℝ`. -/
theorem finiteType_of_adjoin_range_eq_top {d : ℕ} {a : Fin d → A}
    (ha : Algebra.adjoin ℝ (Set.range a) = ⊤) : Algebra.FiniteType ℝ A := by
  classical
  exact ⟨⟨Finset.univ.image a, by simpa using ha⟩⟩

/-- Coordinate map `χ ↦ (χ (a 0), ..., χ (a (d - 1)))` identifying characters of `A` with
points of `Fin d → ℝ`. -/
def charCoords {d : ℕ} (a : Fin d → A) (χ : A →ₐ[ℝ] ℝ) : Fin d → ℝ :=
  fun i ↦ χ (a i)

@[simp, grind =]
theorem charCoords_apply {d : ℕ} (a : Fin d → A) (χ : A →ₐ[ℝ] ℝ) (i : Fin d) :
    charCoords a χ i = χ (a i) := by
  rfl

/-- Evaluation on algebra generators embeds `A →ₐ[ℝ] ℝ` as a closed subspace of `Fin d → ℝ`. -/
theorem isClosedEmbedding_charCoords {d : ℕ} {a : Fin d → A}
    (ha : Algebra.adjoin ℝ (Set.range a) = ⊤) :
    IsClosedEmbedding (charCoords a) :=
  TauCeti.PointTopology.isClosedEmbedding_eval_generators ha

/-- Real algebraic variety description $\hat{\mathsf{A}} = \mathcal{Z}(\mathcal{J})$. -/
theorem range_charCoords_eq_zeroLocus {d : ℕ} {a : Fin d → A}
    (ha : Algebra.adjoin ℝ (Set.range a) = ⊤) :
    Set.range (charCoords a) =
      {v : Fin d → ℝ | ∀ p ∈ RingHom.ker (MvPolynomial.aeval (R := ℝ) a :
        MvPolynomial (Fin d) ℝ →ₐ[ℝ] A), MvPolynomial.eval v p = 0} :=
  TauCeti.PointTopology.range_eval_generators ha

end CharacterSpace

section SignedMeasures

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Two regular, inner-regular, finite Borel measures `μ₁, μ₂` on `A →ₐ[ℝ] ℝ` form a
$K$-supported signed representing measure `μ₁ - μ₂` for `L : A →ₗ[ℝ] ℝ` if `μ₁.support ⊆ K`,
`μ₂.support ⊆ K`, every `f : A` is integrable against both `μ₁` and `μ₂`, and
`L f = ∫ α, α f ∂μ₁ - ∫ α, α f ∂μ₂`. -/
def IsSignedRepresentingMeasure (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) : Prop :=
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
    μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
    ∀ f : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α f) μ₁ ∧
      Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α f) μ₂ ∧
      L f = (∫ α : A →ₐ[ℝ] ℝ, α f ∂μ₁) - ∫ α : A →ₐ[ℝ] ℝ, α f ∂μ₂

/-- Definitional unfolding of `IsSignedRepresentingMeasure`. -/
lemma isSignedRepresentingMeasure_def (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) :
    IsSignedRepresentingMeasure L K μ₁ μ₂ =
      (let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
      μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
        μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
        ∀ f : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α f) μ₁ ∧
          Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α f) μ₂ ∧
          L f = (∫ α : A →ₐ[ℝ] ℝ, α f ∂μ₁) - ∫ α : A →ₐ[ℝ] ℝ, α f ∂μ₂) := by
  rfl

@[simp, grind =]
theorem isSignedRepresentingMeasure_iff (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ))
    (μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))) :
    IsSignedRepresentingMeasure L K μ₁ μ₂ ↔
      let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
      μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
        μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
        ∀ f : A, Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α f) μ₁ ∧
          Integrable (fun α : A →ₐ[ℝ] ℝ ↦ α f) μ₂ ∧
          L f = (∫ α : A →ₐ[ℝ] ℝ, α f ∂μ₁) - ∫ α : A →ₐ[ℝ] ℝ, α f ∂μ₂ :=
  Iff.rfl

/-- A linear functional `L : A →ₗ[ℝ] ℝ` is a *general moment functional* with signed
representing measure supported by `K` if there exist `μ₁, μ₂` satisfying
`IsSignedRepresentingMeasure L K μ₁ μ₂`. -/
def IsGeneralMomentFunctional (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ)) : Prop :=
  ∃ μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ)), IsSignedRepresentingMeasure L K μ₁ μ₂

/-- Definitional unfolding of `IsGeneralMomentFunctional`. -/
lemma isGeneralMomentFunctional_def (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ)) :
    IsGeneralMomentFunctional L K =
      ∃ μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ)),
        IsSignedRepresentingMeasure L K μ₁ μ₂ := by
  rfl

@[simp, grind =]
theorem isGeneralMomentFunctional_iff (L : A →ₗ[ℝ] ℝ) (K : Set (A →ₐ[ℝ] ℝ)) :
    IsGeneralMomentFunctional L K ↔
      ∃ μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ)),
        IsSignedRepresentingMeasure L K μ₁ μ₂ :=
  Iff.rfl

/-- Monotonicity of `IsGeneralMomentFunctional` in the support set `K`. -/
theorem IsGeneralMomentFunctional.mono {L : A →ₗ[ℝ] ℝ} {K₁ K₂ : Set (A →ₐ[ℝ] ℝ)}
    (hL : IsGeneralMomentFunctional L K₁) (hsub : K₁ ⊆ K₂) :
    IsGeneralMomentFunctional L K₂ := by
  rcases hL with ⟨μ₁, μ₂, h1⟩
  rw [isSignedRepresentingMeasure_iff] at h1
  rcases h1 with ⟨r1, i1, f1, s1, r2, i2, f2, s2, hrep⟩
  exact ⟨μ₁, μ₂, r1, i1, f1, s1.trans hsub, r2, i2, f2, s2.trans hsub, hrep⟩

/-- For a regular Borel measure `μ` on a topological space `X` and closed `K`, `μ.support ⊆ K`
is equivalent to `μ Kᶜ = 0`. -/
theorem support_subset_iff_measure_compl_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {K : Set X} (hK : IsClosed K) (μ : Measure X) [μ.Regular] :
    μ.support ⊆ K ↔ μ Kᶜ = 0 := by
  refine ⟨fun hsupp ↦ ?_, fun hKc ↦ Measure.support_subset_of_isClosed hK (mem_ae_iff.mpr hKc)⟩
  have hsub : Kᶜ ⊆ μ.supportᶜ := Set.compl_subset_compl.mpr hsupp
  exact measure_mono_null hsub Measure.measure_compl_support_of_regular

/-- Bridge from two `K`-representing Radon measures (in the sense of `MultivariateHaviland`) for
`L₁, L₂` with `L = L₁ - L₂` to `IsGeneralMomentFunctional L K`. -/
theorem isGeneralMomentFunctional_of_sub_isCharRepresentingRadonMeasure
    {L L₁ L₂ : A →ₗ[ℝ] ℝ} (hL : L = L₁ - L₂) {K : Set (A →ₐ[ℝ] ℝ)} (hK : IsClosed K)
    {μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))}
    (hμ₁ : ProbabilityTheory.IsCharRepresentingRadonMeasure L₁ K μ₁)
    (hμ₂ : ProbabilityTheory.IsCharRepresentingRadonMeasure L₂ K μ₂) :
    IsGeneralMomentFunctional L K := by
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  rcases hμ₁ with ⟨r1, i1, f1, k1, rep1⟩
  rcases hμ₂ with ⟨r2, i2, f2, k2, rep2⟩
  have : μ₁.Regular := r1
  have : μ₂.Regular := r2
  refine ⟨μ₁, μ₂, r1, i1, f1, (support_subset_iff_measure_compl_eq_zero hK μ₁).mpr k1,
    r2, i2, f2, (support_subset_iff_measure_compl_eq_zero hK μ₂).mpr k2, fun f ↦ ?_⟩
  refine ⟨(rep1 f).1, (rep2 f).1, ?_⟩
  rw [hL, LinearMap.sub_apply, (rep1 f).2, (rep2 f).2]

/-- If `L` is a general moment functional supported on closed `K` and `f : A` vanishes identically
on `K`, then `L f = 0`. -/
theorem IsGeneralMomentFunctional.apply_eq_zero_of_eq_zero_on {L : A →ₗ[ℝ] ℝ}
    {K : Set (A →ₐ[ℝ] ℝ)} (hK : IsClosed K) (hL : IsGeneralMomentFunctional L K) {f : A}
    (hf : ∀ χ ∈ K, χ f = 0) : L f = 0 := by
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  rcases hL with ⟨μ₁, μ₂, h1⟩
  rw [isSignedRepresentingMeasure_iff] at h1
  rcases h1 with ⟨r1, _, _, s1, r2, _, _, s2, hrep⟩
  have : μ₁.Regular := r1
  have : μ₂.Regular := r2
  have hk1 : μ₁ Kᶜ = 0 := (support_subset_iff_measure_compl_eq_zero hK μ₁).mp s1
  have hk2 : μ₂ Kᶜ = 0 := (support_subset_iff_measure_compl_eq_zero hK μ₂).mp s2
  have hae1 : ∀ᵐ χ ∂μ₁, χ f = 0 :=
    ae_iff.mpr (measure_mono_null (t := Kᶜ) (fun χ hχ hχK ↦ hχ (hf χ hχK)) hk1)
  have hae2 : ∀ᵐ χ ∂μ₂, χ f = 0 :=
    ae_iff.mpr (measure_mono_null (t := Kᶜ) (fun χ hχ hχK ↦ hχ (hf χ hχK)) hk2)
  rw [(hrep f).2.2, integral_eq_zero_of_ae hae1, integral_eq_zero_of_ae hae2, sub_zero]

end SignedMeasures

/-- A subset `K` of characters *separates the points of `A`* if every `x : A` vanishing on `K`
is zero. -/
def SeparatesPoints (A : Type*) [CommRing A] [Algebra ℝ A] (K : Set (A →ₐ[ℝ] ℝ)) : Prop :=
  ∀ x : A, (∀ χ ∈ K, χ x = 0) → x = 0

lemma separatesPoints_def (A : Type*) [CommRing A] [Algebra ℝ A] (K : Set (A →ₐ[ℝ] ℝ)) :
    SeparatesPoints A K = ∀ x : A, (∀ χ ∈ K, χ x = 0) → x = 0 := by
  rfl

@[simp, grind =]
theorem separatesPoints_iff (A : Type*) [CommRing A] [Algebra ℝ A] (K : Set (A →ₐ[ℝ] ℝ)) :
    SeparatesPoints A K ↔ ∀ x : A, (∀ χ ∈ K, χ x = 0) → x = 0 :=
  Iff.rfl

section GrowthAndSeparation

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The radial weight element $1 + \sum_{j=1}^d a_j^2 \in \mathsf{A}$ associated to generators
`a : Fin d → A`. -/
def radialWeight {d : ℕ} (a : Fin d → A) : A :=
  1 + ∑ i : Fin d, a i ^ 2

@[simp, grind =]
theorem eval_radialWeight {d : ℕ} (a : Fin d → A) (χ : A →ₐ[ℝ] ℝ) :
    χ (radialWeight a) = 1 + ∑ i : Fin d, (χ (a i)) ^ 2 := by
  simp [radialWeight]

/-- Pointwise lower bound `1 ≤ χ (radialWeight a)`. -/
theorem one_le_eval_radialWeight {d : ℕ} (a : Fin d → A) (χ : A →ₐ[ℝ] ℝ) :
    1 ≤ χ (radialWeight a) := by
  rw [eval_radialWeight]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (χ (a i))]

/-- The growth subspace
$\mathcal{N}_n(K) = \{x \in \mathsf{A} : \exists C > 0,\, \forall \chi \in K,\,
|\chi(x)| \le C (1 + \sum_{j=1}^d \chi(a_j)^2)^n\}$. -/
def growthSubspace {d : ℕ} (a : Fin d → A) (K : Set (A →ₐ[ℝ] ℝ)) (n : ℕ) : Submodule ℝ A where
  carrier := {x : A | ∃ C : ℝ, 0 < C ∧ ∀ χ ∈ K, |χ x| ≤ C * (χ (radialWeight a)) ^ n}
  zero_mem' := ⟨1, zero_lt_one, fun χ _ ↦ by
    simp only [map_zero, abs_zero, one_mul]
    exact pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a χ)) n⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨Cx, hCx, hbx⟩
    rcases hy with ⟨Cy, hCy, hby⟩
    refine ⟨Cx + Cy, add_pos hCx hCy, fun χ hχ ↦ ?_⟩
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hbx χ hχ) (hby χ hχ))
  smul_mem' c {x} hx := by
    rcases hx with ⟨C, hC, hb⟩
    refine ⟨max (|c| * C) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun χ hχ ↦ ?_⟩
    rw [map_smul, smul_eq_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hb χ hχ) (abs_nonneg c)
    rw [← mul_assoc] at h1
    have hpow : 0 ≤ (χ (radialWeight a)) ^ n :=
      pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a χ)) n
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)

lemma growthSubspace_def {d : ℕ} (a : Fin d → A) (K : Set (A →ₐ[ℝ] ℝ)) (n : ℕ) :
    (growthSubspace a K n : Set A) =
      {x : A | ∃ C : ℝ, 0 < C ∧ ∀ χ ∈ K, |χ x| ≤ C * (χ (radialWeight a)) ^ n} := by
  rfl

@[simp, grind =]
theorem mem_growthSubspace_iff {d : ℕ} {a : Fin d → A} {K : Set (A →ₐ[ℝ] ℝ)} {n : ℕ} {x : A} :
    x ∈ growthSubspace a K n ↔
      ∃ C : ℝ, 0 < C ∧ ∀ χ ∈ K, |χ x| ≤ C * (χ (radialWeight a)) ^ n := by
  rfl

theorem mem_growthSubspace_iff_nonneg {d : ℕ} {a : Fin d → A} {K : Set (A →ₐ[ℝ] ℝ)} {n : ℕ}
    {x : A} :
    x ∈ growthSubspace a K n ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ χ ∈ K, |χ x| ≤ C * (χ (radialWeight a)) ^ n := by
  refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC.le, hb⟩, fun ⟨C, _, hb⟩ ↦
    ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun χ hχ ↦ (hb χ hχ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a χ)) n))⟩⟩

/-- Growth seminorm `q(x) = inf {λ > 0 : ∀ χ ∈ K, |χ x| ≤ λ (χ w)^n}` on `growthSubspace a K n`. -/
noncomputable def growthSeminorm {d : ℕ} (a : Fin d → A) (K : Set (A →ₐ[ℝ] ℝ)) (n : ℕ) :
    Seminorm ℝ (growthSubspace a K n) where
  toFun x := sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n}
  map_zero' := by
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ hC ↦ hC.1.le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : ε ∈ {C : ℝ | 0 < C ∧
        ∀ χ ∈ K, |χ (0 : A)| ≤ C * (χ (radialWeight a)) ^ n} :=
      ⟨hε, fun χ _ ↦ by
        simp only [map_zero, abs_zero]
        exact mul_nonneg hε.le (pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a χ)) n)⟩
    have hbdd : BddBelow {C : ℝ | 0 < C ∧
        ∀ χ ∈ K, |χ (0 : A)| ≤ C * (χ (radialWeight a)) ^ n} :=
      ⟨0, fun _ hC ↦ hC.1.le⟩
    exact (csInf_le hbdd hmem).trans (by linarith)
  add_le' x y := by
    have hbdd : ∀ z : growthSubspace a K n,
        BddBelow {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ z.1| ≤ C * (χ (radialWeight a)) ^ n} :=
      fun _ ↦ ⟨0, fun _ hC ↦ hC.1.le⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hx_ne : {C : ℝ | 0 < C ∧
        ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n}.Nonempty :=
      (mem_growthSubspace_iff).mp x.2
    have hy_ne : {C : ℝ | 0 < C ∧
        ∀ χ ∈ K, |χ y.1| ≤ C * (χ (radialWeight a)) ^ n}.Nonempty :=
      (mem_growthSubspace_iff).mp y.2
    obtain ⟨Cx, ⟨hCx_pos, hCx_bd⟩, hCx_lt⟩ := exists_lt_of_csInf_lt hx_ne
      (lt_add_of_pos_right
        (sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n}) (half_pos hε))
    obtain ⟨Cy, ⟨hCy_pos, hCy_bd⟩, hCy_lt⟩ := exists_lt_of_csInf_lt hy_ne
      (lt_add_of_pos_right
        (sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ y.1| ≤ C * (χ (radialWeight a)) ^ n}) (half_pos hε))
    have hmem : Cx + Cy ∈ {C : ℝ | 0 < C ∧
        ∀ χ ∈ K, |χ (x + y : growthSubspace a K n).1| ≤ C * (χ (radialWeight a)) ^ n} :=
      ⟨add_pos hCx_pos hCy_pos, fun χ hχ ↦ by
        simp only [Submodule.coe_add, map_add, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (hCx_bd χ hχ) (hCy_bd χ hχ))⟩
    have hcs := csInf_le (hbdd (x + y)) hmem
    change sInf {C : ℝ | 0 < C ∧
        ∀ χ ∈ K, |χ (x + y : growthSubspace a K n).1| ≤ C * (χ (radialWeight a)) ^ n} ≤
      sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n} +
        sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ y.1| ≤ C * (χ (radialWeight a)) ^ n} + ε
    linarith
  neg' x := by
    congr 1
    ext C
    simp
  smul' c x := by
    by_cases hc : c = 0
    · subst hc
      have hzero : (0 : ℝ) • x = 0 := zero_smul ℝ x
      rw [hzero, norm_zero, zero_mul]
      refine le_antisymm ?_ (Real.sInf_nonneg fun _ hC ↦ hC.1.le)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hmem : ε ∈ {C : ℝ | 0 < C ∧
          ∀ χ ∈ K, |χ (0 : A)| ≤ C * (χ (radialWeight a)) ^ n} :=
        ⟨hε, fun χ _ ↦ by
          simp only [map_zero, abs_zero]
          exact mul_nonneg hε.le (pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a χ)) n)⟩
      have hbdd0 : BddBelow {C : ℝ | 0 < C ∧
          ∀ χ ∈ K, |χ (0 : A)| ≤ C * (χ (radialWeight a)) ^ n} := ⟨0, fun _ hC ↦ hC.1.le⟩
      exact (csInf_le hbdd0 hmem).trans (by linarith)
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      have hS : {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ (c • x).1| ≤ C * (χ (radialWeight a)) ^ n} =
          |c| • {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n} := by
        ext C
        rw [Set.mem_smul_set]
        constructor
        · rintro ⟨hC, hb⟩
          refine ⟨C / |c|, ⟨div_pos hC hc_pos, fun χ hχ ↦ ?_⟩, ?_⟩
          · have h1 := hb χ hχ
            rw [Submodule.coe_smul, map_smul, smul_eq_mul, abs_mul] at h1
            rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
            linarith
          · rw [smul_eq_mul, mul_div_cancel₀ _ hc_pos.ne']
        · rintro ⟨D, ⟨hD, hb⟩, rfl⟩
          refine ⟨mul_pos hc_pos hD, fun χ hχ ↦ ?_⟩
          rw [Submodule.coe_smul, map_smul, smul_eq_mul, abs_mul, smul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hb χ hχ) hc_pos.le
      change sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ (c • x).1| ≤ C * (χ (radialWeight a)) ^ n} =
        ‖c‖ * sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n}
      rw [hS, Real.sInf_smul_of_nonneg hc_pos.le, Real.norm_eq_abs, smul_eq_mul]

lemma growthSeminorm_apply {d : ℕ} (a : Fin d → A) (K : Set (A →ₐ[ℝ] ℝ)) (n : ℕ)
    (x : growthSubspace a K n) :
    growthSeminorm a K n x =
      sInf {C : ℝ | 0 < C ∧ ∀ χ ∈ K, |χ x.1| ≤ C * (χ (radialWeight a)) ^ n} := by
  rfl

/-- Pointwise bound `|χ x| ≤ growthSeminorm a K n x * (χ (radialWeight a))^n` for all `χ ∈ K`. -/
theorem abs_eval_le_growthSeminorm_mul {d : ℕ} (a : Fin d → A) {K : Set (A →ₐ[ℝ] ℝ)} (n : ℕ)
    (x : growthSubspace a K n) {χ : A →ₐ[ℝ] ℝ} (hχ : χ ∈ K) :
    |χ x.1| ≤ growthSeminorm a K n x * (χ (radialWeight a)) ^ n := by
  have hw_pos : 0 < (χ (radialWeight a)) ^ n :=
    pow_pos (lt_of_lt_of_le zero_lt_one (one_le_eval_radialWeight a χ)) n
  rw [← div_le_iff₀ hw_pos, growthSeminorm_apply]
  refine le_csInf ((mem_growthSubspace_iff).mp x.2) fun C ⟨_, hC⟩ ↦ ?_
  exact (div_le_iff₀ hw_pos).mpr (hC χ hχ)

/-- When `K` separates points of `A`, `growthSeminorm` is a genuine norm. -/
theorem growthSeminorm_eq_zero_iff {d : ℕ} {a : Fin d → A} {K : Set (A →ₐ[ℝ] ℝ)}
    (hsep : SeparatesPoints A K) (n : ℕ) (x : growthSubspace a K n) :
    growthSeminorm a K n x = 0 ↔ x = 0 := by
  refine ⟨fun hq ↦ Subtype.ext (hsep x.1 fun χ hχ ↦ ?_), fun hx ↦ by subst hx; simp⟩
  have hb := abs_eval_le_growthSeminorm_mul a n x hχ
  rw [hq, zero_mul] at hb
  exact abs_nonpos_iff.mp hb

/-- Bound `|L x| ≤ growthSeminorm a K n x * (L₁ w^n + L₂ w^n)` for any general moment
functional `L` with representing signed measure `μ₁ - μ₂` supported on closed `K`. -/
theorem abs_apply_le_growthSeminorm_mul_of_signed {d : ℕ} (a : Fin d → A)
    {K : Set (A →ₐ[ℝ] ℝ)} (hK : IsClosed K) (n : ℕ) {L : A →ₗ[ℝ] ℝ}
    {μ₁ μ₂ : @Measure (A →ₐ[ℝ] ℝ) (borel (A →ₐ[ℝ] ℝ))}
    (hrep : IsSignedRepresentingMeasure L K μ₁ μ₂) (x : growthSubspace a K n) :
    let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
    |L x.1| ≤ growthSeminorm a K n x *
      ((∫ χ : A →ₐ[ℝ] ℝ, χ (radialWeight a ^ n) ∂μ₁) +
        ∫ χ : A →ₐ[ℝ] ℝ, χ (radialWeight a ^ n) ∂μ₂) := by
  let : MeasurableSpace (A →ₐ[ℝ] ℝ) := borel (A →ₐ[ℝ] ℝ)
  rw [isSignedRepresentingMeasure_iff] at hrep
  rcases hrep with ⟨r1, _, _, s1, r2, _, _, s2, hint⟩
  have : μ₁.Regular := r1
  have : μ₂.Regular := r2
  have hk1 : μ₁ Kᶜ = 0 := (support_subset_iff_measure_compl_eq_zero hK μ₁).mp s1
  have hk2 : μ₂ Kᶜ = 0 := (support_subset_iff_measure_compl_eq_zero hK μ₂).mp s2
  have hbnd (μ : Measure (A →ₐ[ℝ] ℝ)) (hk : μ Kᶜ = 0)
      (hx_int : Integrable (fun χ : A →ₐ[ℝ] ℝ ↦ χ x.1) μ)
      (hw_int : Integrable (fun χ : A →ₐ[ℝ] ℝ ↦ χ (radialWeight a ^ n)) μ) :
      |∫ χ : A →ₐ[ℝ] ℝ, χ x.1 ∂μ| ≤
        growthSeminorm a K n x * ∫ χ : A →ₐ[ℝ] ℝ, χ (radialWeight a ^ n) ∂μ := by
    have hae : ∀ᵐ χ ∂μ, ‖χ x.1‖ ≤ ‖growthSeminorm a K n x * χ (radialWeight a ^ n)‖ := by
      filter_upwards [ae_iff.mpr hk] with χ hχ
      rw [map_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (apply_nonneg (growthSeminorm a K n) x),
        abs_of_nonneg (pow_nonneg (zero_le_one.trans (one_le_eval_radialWeight a χ)) n)]
      exact abs_eval_le_growthSeminorm_mul a n x hχ
    have hmono := integral_mono_ae hx_int.abs (hw_int.const_mul (growthSeminorm a K n x))
      (ae_iff.mpr (measure_mono_null (t := Kᶜ) (fun χ hnot hχK ↦ by
        apply hnot
        simpa [map_pow] using abs_eval_le_growthSeminorm_mul a n x hχK) hk))
    rw [integral_const_mul] at hmono
    exact abs_integral_le_integral_abs.trans hmono
  have h1 := hbnd μ₁ hk1 (hint x.1).1 (hint (radialWeight a ^ n)).1
  have h2 := hbnd μ₂ hk2 (hint x.1).2.1 (hint (radialWeight a ^ n)).2.1
  rw [(hint x.1).2.2, mul_add]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end GrowthAndSeparation

section PolynomialSpecialization

/-- Polynomial growth subspace
$\mathcal{N}_n(K) \subseteq \mathbb{R}[x_1,\dots,x_d]$ for `K : Set (Fin d → ℝ)`. -/
noncomputable def polyGrowthSubspace (d : ℕ) (K : Set (Fin d → ℝ)) (n : ℕ) :
    Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  growthSubspace (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℝ)
    ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)) ⁻¹' K) n

@[simp, grind =]
theorem mem_polyGrowthSubspace_iff {d : ℕ} {K : Set (Fin d → ℝ)} {n : ℕ}
    {p : MvPolynomial (Fin d) ℝ} :
    p ∈ polyGrowthSubspace d K n ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ x ∈ K, |MvPolynomial.eval x p| ≤ C * (1 + ∑ i : Fin d, x i ^ 2) ^ n := by
  let e := TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)
  simp only [polyGrowthSubspace, mem_growthSubspace_iff, mem_preimage, eval_radialWeight]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h χ hχ ↦ ?_⟩
  · have h1 := h (e.symm x) (by rw [e.apply_symm_apply]; exact hx)
    rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at h1
    change |MvPolynomial.eval x p| ≤ C * (1 + ∑ i : Fin d, x i ^ 2) ^ n
    simpa [MvPolynomial.aeval_X] using h1
  · have h1 := h (e χ) hχ
    have hev : MvPolynomial.eval (e χ) p = χ p := by
      have hsym := congrArg (fun (f : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) ↦ f p) (e.symm_apply_apply χ)
      rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at hsym
      exact hsym
    have hevX : ∀ i : Fin d, e χ i = χ (MvPolynomial.X i) := fun i ↦
      TauCeti.PointTopology.mvPolynomialHomeomorph_apply χ i
    simpa [hev, hevX] using h1

/-- Two regular, inner-regular, finite Borel measures `μ₁, μ₂` on `Fin d → ℝ` form a signed
representing measure supported on `K` for `L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ`. -/
def IsPolySignedRepresentingMeasure {d : ℕ} (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (K : Set (Fin d → ℝ)) (μ₁ μ₂ : Measure (Fin d → ℝ)) : Prop :=
  μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
    μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
    ∀ p : MvPolynomial (Fin d) ℝ,
      Integrable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) μ₁ ∧
      Integrable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) μ₂ ∧
      L p = (∫ x : Fin d → ℝ, MvPolynomial.eval x p ∂μ₁) -
        ∫ x : Fin d → ℝ, MvPolynomial.eval x p ∂μ₂

@[simp, grind =]
theorem isPolySignedRepresentingMeasure_iff {d : ℕ} (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (K : Set (Fin d → ℝ)) (μ₁ μ₂ : Measure (Fin d → ℝ)) :
    IsPolySignedRepresentingMeasure L K μ₁ μ₂ ↔
      μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
        μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
        ∀ p : MvPolynomial (Fin d) ℝ,
          Integrable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) μ₁ ∧
          Integrable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) μ₂ ∧
          L p = (∫ x : Fin d → ℝ, MvPolynomial.eval x p ∂μ₁) -
            ∫ x : Fin d → ℝ, MvPolynomial.eval x p ∂μ₂ :=
  Iff.rfl

/-- A linear functional `L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ` is a general moment functional
supported on `K : Set (Fin d → ℝ)` if there exist `μ₁, μ₂` satisfying
`IsPolySignedRepresentingMeasure L K μ₁ μ₂`. -/
def IsPolyGeneralMomentFunctional {d : ℕ} (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (K : Set (Fin d → ℝ)) : Prop :=
  ∃ μ₁ μ₂ : Measure (Fin d → ℝ), IsPolySignedRepresentingMeasure L K μ₁ μ₂

@[simp, grind =]
theorem isPolyGeneralMomentFunctional_iff {d : ℕ} (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (K : Set (Fin d → ℝ)) :
    IsPolyGeneralMomentFunctional L K ↔
      ∃ μ₁ μ₂ : Measure (Fin d → ℝ), IsPolySignedRepresentingMeasure L K μ₁ μ₂ :=
  Iff.rfl

/-- Monotonicity of `IsPolyGeneralMomentFunctional` in the support set `K`. -/
theorem IsPolyGeneralMomentFunctional.mono {d : ℕ} {L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    {K₁ K₂ : Set (Fin d → ℝ)} (hL : IsPolyGeneralMomentFunctional L K₁) (hsub : K₁ ⊆ K₂) :
    IsPolyGeneralMomentFunctional L K₂ := by
  rcases hL with ⟨μ₁, μ₂, r1, i1, f1, s1, r2, i2, f2, s2, hrep⟩
  exact ⟨μ₁, μ₂, r1, i1, f1, s1.trans hsub, r2, i2, f2, s2.trans hsub, hrep⟩

/-- Bridge between `Dynamics.IsZariskiDenseSet K` and `SeparatesPoints` on the preimage of `K`
under `TauCeti.PointTopology.mvPolynomialHomeomorph`. -/
theorem isZariskiDenseSet_iff_separatesPoints {d : ℕ} (K : Set (Fin d → ℝ)) :
    Dynamics.IsZariskiDenseSet K ↔
      SeparatesPoints (MvPolynomial (Fin d) ℝ)
        ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)) ⁻¹' K) := by
  let e := TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)
  rw [Dynamics.isZariskiDenseSet_iff, separatesPoints_iff]
  refine forall_congr' fun p ↦ ?_
  constructor
  · intro hp hχ
    refine hp fun x hx ↦ ?_
    have h1 := hχ (e.symm x) (by rw [mem_preimage, e.apply_symm_apply]; exact hx)
    rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at h1
    exact h1
  · intro hp hx
    refine hp fun χ hχ ↦ ?_
    have h1 := hx (e χ) hχ
    have hev : MvPolynomial.eval (e χ) p = χ p := by
      have hsym := congrArg (fun (f : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) ↦ f p) (e.symm_apply_apply χ)
      rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at hsym
      exact hsym
    rwa [← hev]

private lemma support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) :
    (μ.map e).support = e '' μ.support := by
  ext y
  rw [Measure.support_eq_forall_isOpen, Set.mem_image]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Measure.support_eq_forall_isOpen]
    intro u hxu hu
    have heu : IsOpen (e '' u) := e.isOpenMap u hu
    have hyu : y ∈ e '' u := ⟨e.symm y, hxu, e.apply_symm_apply y⟩
    have hpos := hy (e '' u) hyu heu
    rwa [Measure.map_apply e.continuous.measurable heu.measurableSet,
      e.preimage_image] at hpos
  · rintro ⟨x, hx, rfl⟩ v hxv hv
    rw [Measure.support_eq_forall_isOpen] at hx
    rw [Measure.map_apply e.continuous.measurable hv.measurableSet]
    exact hx (e ⁻¹' v) hxv (hv.preimage e.continuous)

/-- Equivalence between polynomial general moment functionals supported on `K : Set (Fin d → ℝ)`
and character-space general moment functionals on `(mvPolynomialHomeomorph ℝ ℝ (Fin d)) ⁻¹' K`. -/
theorem isPolyGeneralMomentFunctional_iff_isGeneralMomentFunctional {d : ℕ}
    (L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (K : Set (Fin d → ℝ)) :
    IsPolyGeneralMomentFunctional L K ↔
      IsGeneralMomentFunctional L
        ((TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)) ⁻¹' K) := by
  let e := TauCeti.PointTopology.mvPolynomialHomeomorph ℝ ℝ (Fin d)
  let : MeasurableSpace (MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) :=
    borel (MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ)
  have : BorelSpace (MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) := ⟨rfl⟩
  have hme_e : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  have hme_symm : MeasurableEmbedding e.symm := e.symm.toMeasurableEquiv.measurableEmbedding
  have hev_eval : ∀ (χ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) (p : MvPolynomial (Fin d) ℝ),
      MvPolynomial.eval (e χ) p = χ p := fun χ p ↦ by
    have hsym := congrArg (fun (f : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ) ↦ f p) (e.symm_apply_apply χ)
    rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply] at hsym
    exact hsym
  have hev_symm : ∀ (x : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ),
      (e.symm x) p = MvPolynomial.eval x p := fun x p ↦ by
    rw [TauCeti.PointTopology.mvPolynomialHomeomorph_symm_apply]
    rfl
  constructor
  · rintro ⟨μ₁, μ₂, r1, i1, f1, s1, r2, i2, f2, s2, hrep⟩
    have : μ₁.Regular := r1
    have : μ₂.Regular := r2
    have hf_map1 : IsFiniteMeasure (μ₁.map e.symm) := Measure.isFiniteMeasure_map μ₁ e.symm
    have hf_map2 : IsFiniteMeasure (μ₂.map e.symm) := Measure.isFiniteMeasure_map μ₂ e.symm
    have hs_map1 : (μ₁.map e.symm).support ⊆ e ⁻¹' K := by
      rw [support_map_homeomorph e.symm μ₁]
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, e.apply_symm_apply]
      exact s1 hx
    have hs_map2 : (μ₂.map e.symm).support ⊆ e ⁻¹' K := by
      rw [support_map_homeomorph e.symm μ₂]
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, e.apply_symm_apply]
      exact s2 hx
    refine ⟨μ₁.map e.symm, μ₂.map e.symm, Measure.Regular.map e.symm,
      Measure.InnerRegular.map_of_continuous e.symm.continuous, hf_map1, hs_map1,
      Measure.Regular.map e.symm, Measure.InnerRegular.map_of_continuous e.symm.continuous,
      hf_map2, hs_map2, fun p ↦ ?_⟩
    have hcomp : (fun χ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ ↦ χ p) ∘ e.symm =
        fun x : Fin d → ℝ ↦ MvPolynomial.eval x p := funext fun x ↦ hev_symm x p
    have hint1 : Integrable (fun χ ↦ χ p) (μ₁.map e.symm) := by
      rw [hme_symm.integrable_map_iff, hcomp]; exact (hrep p).1
    have hint2 : Integrable (fun χ ↦ χ p) (μ₂.map e.symm) := by
      rw [hme_symm.integrable_map_iff, hcomp]; exact (hrep p).2.1
    refine ⟨hint1, hint2, ?_⟩
    rw [integral_map e.symm.continuous.aemeasurable
      (TauCeti.PointTopology.continuous_eval p).aestronglyMeasurable,
      integral_map e.symm.continuous.aemeasurable
      (TauCeti.PointTopology.continuous_eval p).aestronglyMeasurable]
    simp only [hev_symm]
    exact (hrep p).2.2
  · rintro ⟨μ₁, μ₂, h1⟩
    rw [isSignedRepresentingMeasure_iff] at h1
    rcases h1 with ⟨r1, i1, f1, s1, r2, i2, f2, s2, hrep⟩
    have : μ₁.Regular := r1
    have : μ₂.Regular := r2
    have hf_map1 : IsFiniteMeasure (μ₁.map e) := Measure.isFiniteMeasure_map μ₁ e
    have hf_map2 : IsFiniteMeasure (μ₂.map e) := Measure.isFiniteMeasure_map μ₂ e
    have hs_map1 : (μ₁.map e).support ⊆ K := by
      rw [support_map_homeomorph e μ₁]
      rintro _ ⟨χ, hχ, rfl⟩
      exact s1 hχ
    have hs_map2 : (μ₂.map e).support ⊆ K := by
      rw [support_map_homeomorph e μ₂]
      rintro _ ⟨χ, hχ, rfl⟩
      exact s2 hχ
    refine ⟨μ₁.map e, μ₂.map e, Measure.Regular.map e,
      Measure.InnerRegular.map_of_continuous e.continuous, hf_map1, hs_map1,
      Measure.Regular.map e, Measure.InnerRegular.map_of_continuous e.continuous,
      hf_map2, hs_map2, fun p ↦ ?_⟩
    have hcomp : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) ∘ e = fun χ ↦ χ p :=
      funext fun χ ↦ hev_eval χ p
    have hint1 : Integrable (fun x ↦ MvPolynomial.eval x p) (μ₁.map e) := by
      rw [hme_e.integrable_map_iff, hcomp]; exact (hrep p).1
    have hint2 : Integrable (fun x ↦ MvPolynomial.eval x p) (μ₂.map e) := by
      rw [hme_e.integrable_map_iff, hcomp]; exact (hrep p).2.1
    refine ⟨hint1, hint2, ?_⟩
    rw [integral_map e.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable,
      integral_map e.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable]
    simp only [hev_eval]
    exact (hrep p).2.2

/-- Insert scalar `t` at coordinate `j : Fin d` of `y : Fin (d - 1) → ℝ`. -/
def insertCoord {d : ℕ} (j : Fin d) (t : ℝ) (y : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ Fin.insertNth (α := fun _ : Fin ((d - 1) + 1) ↦ ℝ)
    (j.cast (Nat.sub_add_cancel j.pos).symm) t y
    (i.cast (Nat.sub_add_cancel j.pos).symm)

@[simp]
theorem insertCoord_self {d : ℕ} (j : Fin d) (t : ℝ) (y : Fin (d - 1) → ℝ) :
    insertCoord j t y j = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin ((d - 1) + 1) ↦ ℝ)
    (j.cast (Nat.sub_add_cancel j.pos).symm) t y

@[simp]
theorem insertCoord_succAbove {d : ℕ} (j : Fin d) (t : ℝ) (y : Fin (d - 1) → ℝ)
    (k : Fin (d - 1)) :
    insertCoord j t y
      (((j.cast (Nat.sub_add_cancel j.pos).symm).succAbove k).cast
        (Nat.sub_add_cancel j.pos)) = y k :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin ((d - 1) + 1) ↦ ℝ)
    (j.cast (Nat.sub_add_cancel j.pos).symm) t y k

/-- Sufficient condition `(*)` from Section 3 for `K : Set (Fin d → ℝ)` (`d ≥ 2`): for each
coordinate `j : Fin d`, there exists a Zariski dense subset `M_j ⊆ ℝ^{d-1}` such that above
every `y ∈ M_j` there is a sequence `(x_n)` in the `j`-th fiber of `K` with `|x_n| → ∞`. -/
def StarCondition {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∀ j : Fin d, ∃ M : Set (Fin (d - 1) → ℝ), Dynamics.IsZariskiDenseSet M ∧
    ∀ y ∈ M, ∃ x : ℕ → ℝ, Tendsto (fun n ↦ |x n|) atTop atTop ∧
      ∀ n : ℕ, insertCoord j (x n) y ∈ K

lemma starCondition_def {d : ℕ} (K : Set (Fin d → ℝ)) :
    StarCondition K =
      ∀ j : Fin d, ∃ M : Set (Fin (d - 1) → ℝ), Dynamics.IsZariskiDenseSet M ∧
        ∀ y ∈ M, ∃ x : ℕ → ℝ, Tendsto (fun n ↦ |x n|) atTop atTop ∧
          ∀ n : ℕ, insertCoord j (x n) y ∈ K := by
  rfl

@[simp, grind =]
theorem starCondition_iff {d : ℕ} {K : Set (Fin d → ℝ)} :
    StarCondition K ↔
      ∀ j : Fin d, ∃ M : Set (Fin (d - 1) → ℝ), Dynamics.IsZariskiDenseSet M ∧
        ∀ y ∈ M, ∃ x : ℕ → ℝ, Tendsto (fun n ↦ |x n|) atTop atTop ∧
          ∀ n : ℕ, insertCoord j (x n) y ∈ K :=
  Iff.rfl

end PolynomialSpecialization

end Papers.arxiv_2405_08899
