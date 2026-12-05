module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.MarginalLikelihood

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Standing Assumptions, Remarks, and Non-Vacuity Benchmarks for tIPLA

Standing assumptions (A1, A2, A3-i, A3-ii, A4), uniform-in-`N` per-particle initial moment
conditions, growth and dissipativity deductions (Remarks 1 and 2), and `dθ = 1, dx = 1` positive
and negative benchmark checks for Tim Johnston, Nikolaos Makras, and Sotirios Sabanis,
*Taming the Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.HasPolyLipGrad`,
  `Papers.arxiv_2403_19587.HasStrongConvexGrad`,
  `Papers.arxiv_2403_19587.hasStrongConvexGrad_iff_strongConvexOn`,
  `Papers.arxiv_2403_19587.HasCoordDissipativity`,
  `Papers.arxiv_2403_19587.HasCoupledCoordDissipativity`,
  `Papers.arxiv_2403_19587.HasCoordDissipativity.to_hasCoupledCoordDissipativity`.
* `Papers.arxiv_2403_19587.tIplaExponent`, `Papers.arxiv_2403_19587.tIplaInitOrder`,
  `Papers.arxiv_2403_19587.HasFiniteInitialMoment`,
  `Papers.arxiv_2403_19587.HasUniformParticleInitialMoment`,
  `Papers.arxiv_2403_19587.HasFiniteInitialMoment.integrable_rpow_two_mul`,
  `Papers.arxiv_2403_19587.HasFiniteInitialMoment.memLp_two`.
* `Papers.arxiv_2403_19587.tIplaGrowthConst`,
  `Papers.arxiv_2403_19587.norm_gradient_le_of_hasPolyLipGrad`,
  `Papers.arxiv_2403_19587.tIplaDissipConst`,
  `Papers.arxiv_2403_19587.inner_gradient_ge_of_hasStrongConvexGrad`.
* `Papers.arxiv_2403_19587.tIplaWitnessPot`,
  `Papers.arxiv_2403_19587.tIplaCoupledWitnessPot`,
  `Papers.arxiv_2403_19587.tIplaWitnessPot_positive`,
  `Papers.arxiv_2403_19587.tIplaCoupledWitnessPot_separates_coupled_from_coord`,
  `Papers.arxiv_2403_19587.tIpla_negative_benchmarks`,
  `Papers.arxiv_2403_19587.tIpla_initial_moment_benchmarks`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 3 (lines 205–220): A1 (`HasPolyLipGrad`), A2 (`HasStrongConvexGrad`,
    `hasStrongConvexGrad_iff_strongConvexOn`), A3-i (`HasCoordDissipativity`), A3-ii
    (`HasCoupledCoordDissipativity`), A4 (`tIplaInitOrder`, `HasFiniteInitialMoment`), Remark 1
    (`tIplaGrowthConst`, `norm_gradient_le_of_hasPolyLipGrad`), Remark 2 (`tIplaDissipConst`,
    `inner_gradient_ge_of_hasStrongConvexGrad`).

## Formalization Notes

* Appendix A (`Lemmas 5–6`, lines 1222–1279): A4 alone bounds only the rescaled vector
  `z₀^N`, which cannot bound `|V₀^{i,N}|^2` uniformly in `N` (formalized in `CoordMoments`);
  `HasUniformParticleInitialMoment` makes the uniform per-particle initial moment bound explicit.
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace

namespace Papers.arxiv_2403_19587

/-! ### Part 1: Standing assumptions and Remarks 1–2 -/

section AssumptionsAndRemarks

variable {dθ dx d N : ℕ}

/-- Polynomial local Lipschitz gradient condition for a `C¹` potential `U` with constants
`L > 0` and growth order `ℓ > 0`. -/
def HasPolyLipGrad (L ℓ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ 0 < L ∧ 0 < ℓ ∧ ∀ v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
    ‖gradient U v - gradient U v'‖ ≤ L * (1 + ‖v‖ ^ ℓ + ‖v'‖ ^ ℓ) * ‖v - v'‖

/-- Definitional characterization of `HasPolyLipGrad`. -/
theorem hasPolyLipGrad_def (L ℓ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    HasPolyLipGrad L ℓ U ↔ ContDiff ℝ 1 U ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
        ‖gradient U v - gradient U v'‖ ≤ L * (1 + ‖v‖ ^ ℓ + ‖v'‖ ^ ℓ) * ‖v - v'‖ := Iff.rfl

/-- Simplification equivalence for `HasPolyLipGrad`. -/
@[simp, grind =] theorem hasPolyLipGrad_iff (L ℓ : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    HasPolyLipGrad L ℓ U ↔ ContDiff ℝ 1 U ∧ 0 < L ∧ 0 < ℓ ∧
      ∀ v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
        ‖gradient U v - gradient U v'‖ ≤ L * (1 + ‖v‖ ^ ℓ + ‖v'‖ ^ ℓ) * ‖v - v'‖ := Iff.rfl

/-- Strong convexity gradient monotonicity condition for a `C¹` potential `U` with `μ > 0`. -/
def HasStrongConvexGrad (μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) : Prop :=
  ContDiff ℝ 1 U ∧ 0 < μ ∧ ∀ v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
    μ * ‖v - v'‖ ^ 2 ≤ ⟪v - v', gradient U v - gradient U v'⟫_ℝ

/-- Definitional characterization of `HasStrongConvexGrad`. -/
theorem hasStrongConvexGrad_def (μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    HasStrongConvexGrad μ U ↔ ContDiff ℝ 1 U ∧ 0 < μ ∧
      ∀ v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
        μ * ‖v - v'‖ ^ 2 ≤ ⟪v - v', gradient U v - gradient U v'⟫_ℝ := Iff.rfl

/-- Simplification equivalence for `HasStrongConvexGrad`. -/
@[simp, grind =] theorem hasStrongConvexGrad_iff (μ : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    HasStrongConvexGrad μ U ↔ ContDiff ℝ 1 U ∧ 0 < μ ∧
      ∀ v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
        μ * ‖v - v'‖ ^ 2 ≤ ⟪v - v', gradient U v - gradient U v'⟫_ℝ := Iff.rfl

/-- A potential satisfying `HasStrongConvexGrad μ U` is `μ`-strongly convex on `Set.univ`. -/
theorem HasStrongConvexGrad.strongConvexOn {μ : ℝ}
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasStrongConvexGrad μ U) :
    StrongConvexOn Set.univ μ U := by
  rcases hU with ⟨hUc, _, hmono⟩
  refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun v _ ↦ (hUc.differentiable one_ne_zero v).hasGradientAt)).mpr ?_
  intro v' _ v _; rw [real_inner_comm]; exact hmono v v'

/-- Equivalence between `HasStrongConvexGrad μ U` and `StrongConvexOn Set.univ μ U` for `C¹`
potentials with `0 < μ`. -/
theorem hasStrongConvexGrad_iff_strongConvexOn {μ : ℝ}
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hUc : ContDiff ℝ 1 U) (hμ : 0 < μ) :
    HasStrongConvexGrad μ U ↔ StrongConvexOn Set.univ μ U := by
  refine ⟨HasStrongConvexGrad.strongConvexOn, fun hsc ↦ ⟨hUc, hμ, fun v v' ↦ ?_⟩⟩
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hUc.differentiable one_ne_zero z).hasGradientAt)).mp
      hsc v' (mem_univ _) v (mem_univ _)
  rwa [real_inner_comm] at hmono

/-- Coordinate-wise dissipativity condition on `gradient U` with parameter `μ > 0`. -/
def HasCoordDissipativity (μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) : Prop :=
  0 < μ ∧ ∀ (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) (i : Fin dθ ⊕ Fin dx),
    (μ / 2) * (v i) ^ 2 - (1 / (2 * μ)) * (gradient U 0 i) ^ 2 ≤ gradient U v i * v i

/-- Definitional characterization of `HasCoordDissipativity`. -/
theorem hasCoordDissipativity_def (μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    HasCoordDissipativity μ U ↔ 0 < μ ∧ ∀ (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx))
      (i : Fin dθ ⊕ Fin dx), (μ / 2) * (v i) ^ 2 - (1 / (2 * μ)) * (gradient U 0 i) ^ 2 ≤
        gradient U v i * v i := Iff.rfl

/-- Simplification equivalence for `HasCoordDissipativity`. -/
@[simp, grind =] theorem hasCoordDissipativity_iff (μ : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    HasCoordDissipativity μ U ↔ 0 < μ ∧ ∀ (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx))
      (i : Fin dθ ⊕ Fin dx), (μ / 2) * (v i) ^ 2 - (1 / (2 * μ)) * (gradient U 0 i) ^ 2 ≤
        gradient U v i * v i := Iff.rfl

/-- Coupled coordinate-wise dissipativity condition in the equal-dimension case `d^x = d^θ = d`
with parameters `0 < μ`, `0 ≤ ρ`, and `4 * ρ < μ`. -/
def HasCoupledCoordDissipativity (μ ρ : ℝ) (U : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) : Prop :=
  0 < μ ∧ 0 ≤ ρ ∧ 4 * ρ < μ ∧ ∀ (θ x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    (μ / 2) * (θ i) ^ 2 - ρ * (x i) ^ 2 -
        (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2 ≤
      tIplaPairTheta (gradient U (tIplaPair θ x)) i * θ i ∧
    (μ / 2) * (x i) ^ 2 - ρ * (θ i) ^ 2 -
        (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2 ≤
      tIplaPairX (gradient U (tIplaPair θ x)) i * x i

/-- Definitional characterization of `HasCoupledCoordDissipativity`. -/
theorem hasCoupledCoordDissipativity_def (μ ρ : ℝ)
    (U : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) :
    HasCoupledCoordDissipativity μ ρ U ↔ 0 < μ ∧ 0 ≤ ρ ∧ 4 * ρ < μ ∧
      ∀ (θ x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        (μ / 2) * (θ i) ^ 2 - ρ * (x i) ^ 2 -
            (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2 ≤
          tIplaPairTheta (gradient U (tIplaPair θ x)) i * θ i ∧
        (μ / 2) * (x i) ^ 2 - ρ * (θ i) ^ 2 -
            (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2 ≤
          tIplaPairX (gradient U (tIplaPair θ x)) i * x i := Iff.rfl

/-- Simplification equivalence for `HasCoupledCoordDissipativity`. -/
@[simp, grind =] theorem hasCoupledCoordDissipativity_iff (μ ρ : ℝ)
    (U : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ) :
    HasCoupledCoordDissipativity μ ρ U ↔ 0 < μ ∧ 0 ≤ ρ ∧ 4 * ρ < μ ∧
      ∀ (θ x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        (μ / 2) * (θ i) ^ 2 - ρ * (x i) ^ 2 -
            (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2 ≤
          tIplaPairTheta (gradient U (tIplaPair θ x)) i * θ i ∧
        (μ / 2) * (x i) ^ 2 - ρ * (θ i) ^ 2 -
            (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2 ≤
          tIplaPairX (gradient U (tIplaPair θ x)) i * x i := Iff.rfl

/-- Coordinate-wise dissipativity on `Fin d ⊕ Fin d` implies coupled coordinate-wise
dissipativity with coupling constant `ρ = 0`. -/
theorem HasCoordDissipativity.to_hasCoupledCoordDissipativity {μ : ℝ}
    {U : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ} (hU : HasCoordDissipativity μ U) :
    HasCoupledCoordDissipativity μ 0 U := by
  rcases hU with ⟨hμ, hcoord⟩
  refine ⟨hμ, le_rfl, by linarith, fun θ x i ↦ ?_⟩
  simpa using And.intro (hcoord (tIplaPair θ x) (Sum.inl i)) (hcoord (tIplaPair θ x) (Sum.inr i))

/-- Time-scaling exponent `p = 2 * ℓ + 1` determined by polynomial growth order `ℓ`. -/
def tIplaExponent (ℓ : ℝ) : ℝ := 2 * ℓ + 1

/-- Definitional formula for `tIplaExponent`. -/
theorem tIplaExponent_def (ℓ : ℝ) : tIplaExponent ℓ = 2 * ℓ + 1 := rfl

/-- Initial moment order `p₀ = 2 * (ℓ + 1)` determined by polynomial growth order `ℓ`. -/
def tIplaInitOrder (ℓ : ℝ) : ℝ := 2 * (ℓ + 1)

/-- Definitional formula for `tIplaInitOrder`. -/
theorem tIplaInitOrder_def (ℓ : ℝ) : tIplaInitOrder ℓ = 2 * (ℓ + 1) := rfl

/-- Finite initial `(4 * (ℓ + 1))`-th moment condition on a rescaled initial state `z₀`. -/
def HasFiniteInitialMoment {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℝ) (P : Measure Ω)
    (z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) : Prop :=
  AEStronglyMeasurable z₀ P ∧ Integrable (fun ω ↦ ‖z₀ ω‖ ^ (4 * (ℓ + 1))) P

/-- Definitional characterization of `HasFiniteInitialMoment`. -/
theorem hasFiniteInitialMoment_def {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℝ) (P : Measure Ω)
    (z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    HasFiniteInitialMoment ℓ P z₀ ↔
      AEStronglyMeasurable z₀ P ∧ Integrable (fun ω ↦ ‖z₀ ω‖ ^ (4 * (ℓ + 1))) P := Iff.rfl

/-- Simplification equivalence for `HasFiniteInitialMoment`. -/
@[simp, grind =] theorem hasFiniteInitialMoment_iff {Ω : Type*} [MeasurableSpace Ω] (ℓ : ℝ)
    (P : Measure Ω) (z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    HasFiniteInitialMoment ℓ P z₀ ↔
      AEStronglyMeasurable z₀ P ∧ Integrable (fun ω ↦ ‖z₀ ω‖ ^ (4 * (ℓ + 1))) P := Iff.rfl

/-- Uniform-in-`N` per-particle initial `(4 * (ℓ + 1))`-th moment bound `M₀` on the unrescaled
initial state pairs `tIplaStatePair (tIplaUnrescale N (z₀ ω)) i`. -/
def HasUniformParticleInitialMoment {Ω : Type*} [MeasurableSpace Ω] (ℓ M₀ : ℝ) (P : Measure Ω)
    (z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) : Prop :=
  AEStronglyMeasurable z₀ P ∧ 0 ≤ M₀ ∧ ∀ i : Fin N,
    Integrable (fun ω ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1))) P ∧
    ∫ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) ∂P ≤ M₀

/-- Definitional characterization of `HasUniformParticleInitialMoment`. -/
theorem hasUniformParticleInitialMoment_def {Ω : Type*} [MeasurableSpace Ω] (ℓ M₀ : ℝ)
    (P : Measure Ω) (z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    HasUniformParticleInitialMoment ℓ M₀ P z₀ ↔
      AEStronglyMeasurable z₀ P ∧ 0 ≤ M₀ ∧ ∀ i : Fin N,
        Integrable (fun ω ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1))) P ∧
        ∫ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) ∂P ≤ M₀ := Iff.rfl

/-- Simplification equivalence for `HasUniformParticleInitialMoment`. -/
@[simp, grind =] theorem hasUniformParticleInitialMoment_iff {Ω : Type*} [MeasurableSpace Ω]
    (ℓ M₀ : ℝ) (P : Measure Ω) (z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))) :
    HasUniformParticleInitialMoment ℓ M₀ P z₀ ↔
      AEStronglyMeasurable z₀ P ∧ 0 ≤ M₀ ∧ ∀ i : Fin N,
        Integrable (fun ω ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1))) P ∧
        ∫ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) ∂P ≤ M₀ := Iff.rfl

private lemma rpow_mean_le_mean_rpow {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((N : ℝ)⁻¹ * ∑ i : Fin N, a i) ^ q ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, a i ^ q := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ : Fin N ↦ (N : ℝ)⁻¹) a
    (fun _ _ ↦ by positivity)
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN0])
    (fun i _ ↦ ha i) hq
  simpa only [← Finset.mul_sum] using h

private lemma sum_rpow_le_rpow_sum {N : ℕ} (hN : 0 < N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin N, a i) ^ q ≤ ∑ i : Fin N, a i ^ q := by
  let S : ℝ := ∑ i : Fin N, a i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ ha i
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hai0 (i : Fin N) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha j).mp hS0.symm i (Finset.mem_univ i)
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · simp only [Real.rpow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact Nat.one_le_cast.mpr hN
    · simp only [hai0, Real.zero_rpow hq_pos.ne', Finset.sum_const_zero, le_refl]
  · have hterm (i : Fin N) : a i / S ≤ (a i / S) ^ q := by
      have h0 : 0 ≤ a i / S := div_nonneg (ha i) hS_pos.le
      have h1 : a i / S ≤ 1 := (div_le_one hS_pos).mpr
        (Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i))
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' h0 h1 hq0 hq1
    have hsum1 : (1 : ℝ) ≤ ∑ i : Fin N, a i ^ q / S ^ q := by
      calc (1 : ℝ) = ∑ i : Fin N, a i / S := by
            rw [← Finset.sum_div, div_self hS_pos.ne']
        _ ≤ ∑ i : Fin N, (a i / S) ^ q := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ∑ i : Fin N, a i ^ q / S ^ q := Finset.sum_congr rfl fun i _ ↦
            Real.div_rpow (ha i) hS_pos.le q
    rw [← Finset.sum_div] at hsum1
    exact (one_le_div (Real.rpow_pos_of_pos hS_pos q)).mp hsum1

/-- `HasUniformParticleInitialMoment ℓ M₀ P z₀` implies `HasFiniteInitialMoment ℓ P z₀` when
`0 < N` and `-1 ≤ ℓ`. -/
theorem HasUniformParticleInitialMoment.hasFiniteInitialMoment {Ω : Type*} [MeasurableSpace Ω]
    {ℓ M₀ : ℝ} {P : Measure Ω} (hN : 0 < N) (hℓ : -1 ≤ ℓ)
    {z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) :
    HasFiniteInitialMoment ℓ P z₀ := by
  rcases hz₀ with ⟨hm, _, hpart⟩
  refine ⟨hm, ?_⟩
  have hsum : Integrable (fun ω ↦ ∑ i : Fin N,
      ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1))) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hpart i).1
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖z₀ ω‖ ^ (4 * (ℓ + 1))) P :=
    (hm.norm.aemeasurable.pow_const (4 * (ℓ + 1))).aestronglyMeasurable
  refine hsum.mono' hmeas (.of_forall fun ω ↦ ?_)
  have hz_eq : ‖z₀ ω‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2 := by
    have h0 := norm_sq_tIplaRescale_eq_mean_pair hN (tIplaUnrescale N (z₀ ω))
    rwa [tIplaRescale_tIplaUnrescale hN] at h0
  have hrpow : ‖z₀ ω‖ ^ (4 * (ℓ + 1)) = (‖z₀ ω‖ ^ 2) ^ (2 * (ℓ + 1)) := by
    rw [← Real.rpow_natCast ‖z₀ ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  have hpair_eq (i : Fin N) :
      (‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2) ^ (2 * (ℓ + 1)) =
        ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hrpow, hz_eq]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hinv_le : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  rcases le_or_gt 1 (2 * (ℓ + 1)) with hge1 | hlt1
  · have hmean := rpow_mean_le_mean_rpow hN hge1
      (fun i ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2) (fun _ ↦ sq_nonneg _)
    simp_rw [hpair_eq] at hmean
    exact hmean.trans (mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hinv_le)
  · have hsub : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2 ≤
        ∑ i : Fin N, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hinv_le
    have hp1 := Real.rpow_le_rpow (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hsub (by linarith : 0 ≤ 2 * (ℓ + 1))
    have hp2 := sum_rpow_le_rpow_sum hN (by linarith : 0 ≤ 2 * (ℓ + 1)) hlt1.le
      (fun i ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2) (fun _ ↦ sq_nonneg _)
    simp_rw [hpair_eq] at hp2
    exact hp1.trans hp2

/-- Under `HasUniformParticleInitialMoment ℓ M₀ P z₀` with `0 < N` and `-1 / 2 ≤ ℓ`, the
rescaled initial `(4 * (ℓ + 1))`-th moment satisfies the `N`-independent bound
`∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P ≤ M₀`. -/
theorem HasUniformParticleInitialMoment.integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {ℓ M₀ : ℝ} {P : Measure Ω} (hN : 0 < N) (hℓ : -1 / 2 ≤ ℓ)
    {z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))}
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) :
    ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P ≤ M₀ := by
  have hfin := hz₀.hasFiniteInitialMoment hN (by linarith)
  rcases hz₀ with ⟨_, _, hpart⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpt (ω : Ω) : ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) := by
    have hz_eq : ‖z₀ ω‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2 := by
      have h0 := norm_sq_tIplaRescale_eq_mean_pair hN (tIplaUnrescale N (z₀ ω))
      rwa [tIplaRescale_tIplaUnrescale hN] at h0
    have hrpow : ‖z₀ ω‖ ^ (4 * (ℓ + 1)) = (‖z₀ ω‖ ^ 2) ^ (2 * (ℓ + 1)) := by
      rw [← Real.rpow_natCast ‖z₀ ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have hpair_eq (i : Fin N) :
        (‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2) ^ (2 * (ℓ + 1)) =
          ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    rw [hrpow, hz_eq]
    have hmean := rpow_mean_le_mean_rpow hN (by linarith : 1 ≤ 2 * (ℓ + 1))
      (fun i ↦ ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ 2) (fun _ ↦ sq_nonneg _)
    simpa only [hpair_eq] using hmean
  have hint_rhs : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1))) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hpart i).1).const_mul _
  refine (integral_mono hfin.2 hint_rhs hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hpart i).1]
  have hsum_le : ∑ i : Fin N, ∫ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) ∂P ≤
      (N : ℝ) * M₀ := by
    calc _ ≤ ∑ _i : Fin N, M₀ := Finset.sum_le_sum fun i _ ↦ (hpart i).2
      _ = (N : ℝ) * M₀ := by simp
  calc (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * (ℓ + 1)) ∂P
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * M₀) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = M₀ := by rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- On a probability space, `HasFiniteInitialMoment ℓ P z₀` implies integrability of
`‖z₀‖ ^ (2 * q)` for every exponent `q` with `1 ≤ q ≤ 2 * (ℓ + 1)`. -/
theorem HasFiniteInitialMoment.integrable_rpow_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {ℓ q : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))}
    (hz₀ : HasFiniteInitialMoment ℓ P z₀) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * (ℓ + 1)) :
    Integrable (fun ω ↦ ‖z₀ ω‖ ^ (2 * q)) P := by
  rcases hz₀ with ⟨hm, hint⟩
  have hdom := (integrable_const (1 : ℝ)).add hint
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖z₀ ω‖ ^ (2 * q)) P :=
    (hm.norm.aemeasurable.pow_const (2 * q)).aestronglyMeasurable
  refine hdom.mono' hmeas (.of_forall fun ω ↦ ?_)
  have hr_nn : 0 ≤ 2 * q := by linarith
  have hs_le : 2 * q ≤ 4 * (ℓ + 1) := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rcases le_or_gt ‖z₀ ω‖ 1 with h1 | h1
  · exact (Real.rpow_le_one (norm_nonneg _) h1 hr_nn).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le h1.le hs_le).trans (le_add_of_nonneg_left zero_le_one)

/-- On a probability space, `HasFiniteInitialMoment ℓ P z₀` with `0 ≤ ℓ` yields `MemLp z₀ 2 P`. -/
theorem HasFiniteInitialMoment.memLp_two {Ω : Type*} [MeasurableSpace Ω] {ℓ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z₀ : Ω → EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))}
    (hz₀ : HasFiniteInitialMoment ℓ P z₀) (hℓ : 0 ≤ ℓ) : MemLp z₀ 2 P := by
  have hint2 := hz₀.integrable_rpow_two_mul (q := 1) le_rfl (by linarith)
  rw [memLp_two_iff_integrable_sq_norm hz₀.1]; simpa using hint2

/-- Growth constant `K = 2 * L + ‖gradient U 0‖` for polynomial local Lipschitz gradients. -/
def tIplaGrowthConst (L : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) : ℝ :=
  2 * L + ‖gradient U 0‖

/-- Definitional formula for `tIplaGrowthConst`. -/
theorem tIplaGrowthConst_def (L : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    tIplaGrowthConst L U = 2 * L + ‖gradient U 0‖ := rfl

/-- Polynomial growth bound on `‖gradient U v‖` deduced from `HasPolyLipGrad L ℓ U`. -/
theorem norm_gradient_le_of_hasPolyLipGrad {L ℓ : ℝ}
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasPolyLipGrad L ℓ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖gradient U v‖ ≤ tIplaGrowthConst L U * (1 + ‖v‖ ^ (ℓ + 1)) := by
  rcases hU with ⟨_, hL, hℓ, hlip⟩
  have h0 := hlip v 0
  rw [sub_zero, norm_zero, Real.zero_rpow hℓ.ne', add_zero] at h0
  have hmul : ‖v‖ ^ ℓ * ‖v‖ = ‖v‖ ^ (ℓ + 1) := by
    by_cases hv : ‖v‖ = 0
    · simp [hv, hℓ.ne', (by linarith : ℓ + 1 ≠ 0)]
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      calc ‖v‖ ^ ℓ * ‖v‖ = ‖v‖ ^ ℓ * ‖v‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖v‖ ^ (ℓ + 1) := (Real.rpow_add hvpos ℓ 1).symm
  have htri : ‖gradient U v‖ ≤ L * (‖v‖ + ‖v‖ ^ (ℓ + 1)) + ‖gradient U 0‖ := by
    have hmul' : L * (1 + ‖v‖ ^ ℓ) * ‖v‖ = L * (‖v‖ + ‖v‖ ^ (ℓ + 1)) := by
      rw [mul_assoc, add_mul, one_mul, hmul]
    linarith [norm_sub_norm_le (gradient U v) (gradient U 0), h0]
  have hv_le : ‖v‖ ≤ 1 + ‖v‖ ^ (ℓ + 1) := by
    rcases le_or_gt ‖v‖ 1 with hv1 | hv1
    · exact hv1.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg v) _))
    · have hr := Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith : (1 : ℝ) ≤ ℓ + 1)
      rw [Real.rpow_one] at hr; exact hr.trans (le_add_of_nonneg_left zero_le_one)
  have hpow_nn : 0 ≤ ‖v‖ ^ (ℓ + 1) := Real.rpow_nonneg (norm_nonneg v) _
  have hK1 : L * (‖v‖ + ‖v‖ ^ (ℓ + 1)) ≤ 2 * L * (1 + ‖v‖ ^ (ℓ + 1)) := by nlinarith [hL.le]
  have hK2 : ‖gradient U 0‖ ≤ ‖gradient U 0‖ * (1 + ‖v‖ ^ (ℓ + 1)) := by
    nlinarith [norm_nonneg (gradient U 0)]
  rw [tIplaGrowthConst_def, add_mul]; linarith

/-- Dissipativity constant `b = ‖gradient U 0‖ ^ 2 / (2 * μ)` associated with strong convexity. -/
def tIplaDissipConst (μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) : ℝ :=
  ‖gradient U 0‖ ^ 2 / (2 * μ)

/-- Definitional formula for `tIplaDissipConst`. -/
theorem tIplaDissipConst_def (μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    tIplaDissipConst μ U = ‖gradient U 0‖ ^ 2 / (2 * μ) := rfl

/-- Dissipativity inequality `(μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, gradient U v⟫_ℝ`
deduced from `HasStrongConvexGrad μ U`. -/
theorem inner_gradient_ge_of_hasStrongConvexGrad {μ : ℝ}
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasStrongConvexGrad μ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    (μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, gradient U v⟫_ℝ := by
  rcases hU with ⟨_, hμ, hmono⟩
  have h0 := hmono v 0; rw [sub_zero, inner_sub_right] at h0
  have hcs : -⟪v, gradient U 0⟫_ℝ ≤ ‖v‖ * ‖gradient U 0‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm v (gradient U 0))
  have hyoung : ‖v‖ * ‖gradient U 0‖ ≤ (μ / 2) * ‖v‖ ^ 2 + ‖gradient U 0‖ ^ 2 / (2 * μ) := by
    have hsq : 0 ≤ (μ / 2) * (‖v‖ - ‖gradient U 0‖ / μ) ^ 2 := by positivity
    rw [show (μ / 2) * (‖v‖ - ‖gradient U 0‖ / μ) ^ 2 =
        (μ / 2) * ‖v‖ ^ 2 - ‖v‖ * ‖gradient U 0‖ + ‖gradient U 0‖ ^ 2 / (2 * μ) by
      field_simp [hμ.ne']; ring] at hsq
    linarith
  rw [tIplaDissipConst_def]; linarith

end AssumptionsAndRemarks

/-! ### Part 2: Positive and negative non-vacuity benchmarks on `dθ = 1, dx = 1` -/

section NonVacuityBenchmarks

/-- Separable superlinear potential `(θ, x) ↦ (1/2)θ^2 + (1/4)θ^4 - θ + (1/2)x^2 + (1/4)x^4`
on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
def tIplaWitnessPot (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * v (Sum.inl 0) ^ 2 + (1 / 4 : ℝ) * v (Sum.inl 0) ^ 4 - v (Sum.inl 0) +
    (1 / 2 : ℝ) * v (Sum.inr 0) ^ 2 + (1 / 4 : ℝ) * v (Sum.inr 0) ^ 4

/-- Coupled superlinear potential `(θ, x) ↦ θ^2 + x^2 + (1/2)θx + (1/4)θ^4 + (1/4)x^4` on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
def tIplaCoupledWitnessPot (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 + (1 / 2 : ℝ) * v (Sum.inl 0) * v (Sum.inr 0) +
    (1 / 4 : ℝ) * v (Sum.inl 0) ^ 4 + (1 / 4 : ℝ) * v (Sum.inr 0) ^ 4

private lemma contDiff_coord_fin1 (p : Fin 1 ⊕ Fin 1) :
    ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v p) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) p).contDiff

private lemma hasFDerivAt_coord_pow (p : Fin 1 ⊕ Fin 1) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w p ^ n)
      (((n : ℝ) * z p ^ (n - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) p)) z := by
  convert (hasDerivAt_pow n (z p)).comp_hasFDerivAt z
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) p).hasFDerivAt (x := z)) using 1
  rfl

private lemma hasGradientAt_of_coords_fin1 {U : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ}
    (g₁ g₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ)
    (hfd : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), HasFDerivAt U
      (g₁ v • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)) +
       g₂ v • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inr 0))) v)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    gradient U v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ g₁ v)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ g₂ v) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hfd v).congr_fderiv ?_
  ext w; simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tIplaPair_apply_inl,
    tIplaPair_apply_inr, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    Real.inner_apply]

private lemma fin1_poly_props (U : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ) (a₁ a₂ a₄ b₂ b₄ c : ℝ)
    (hU : ∀ w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      U w = a₂ * w (Sum.inl 0) ^ 2 + a₄ * w (Sum.inl 0) ^ 4 + a₁ * w (Sum.inl 0) +
        b₂ * w (Sum.inr 0) ^ 2 + b₄ * w (Sum.inr 0) ^ 4 +
        c * (w (Sum.inl 0) * w (Sum.inr 0))) :
    ContDiff ℝ 1 U ∧ ∀ v, gradient U v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦
          2 * a₂ * v (Sum.inl 0) + 4 * a₄ * v (Sum.inl 0) ^ 3 + a₁ + c * v (Sum.inr 0))
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          2 * b₂ * v (Sum.inr 0) + 4 * b₄ * v (Sum.inr 0) ^ 3 + c * v (Sum.inl 0)) := by
  have hL1 := contDiff_coord_fin1 (Sum.inl 0); have hR1 := contDiff_coord_fin1 (Sum.inr 0)
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [show U = fun w ↦ a₂ * w (Sum.inl 0) ^ 2 + a₄ * w (Sum.inl 0) ^ 4 + a₁ * w (Sum.inl 0) +
        b₂ * w (Sum.inr 0) ^ 2 + b₄ * w (Sum.inr 0) ^ 4 + c * (w (Sum.inl 0) * w (Sum.inr 0))
      from funext hU]
    exact ((((((contDiff_const.mul (hL1.pow 2)).add (contDiff_const.mul (hL1.pow 4))).add
      (contDiff_const.mul hL1)).add (contDiff_const.mul (hR1.pow 2))).add
      (contDiff_const.mul (hR1.pow 4))).add (contDiff_const.mul (hL1.mul hR1)))
  · refine hasGradientAt_of_coords_fin1
      (fun z ↦ 2 * a₂ * z (Sum.inl 0) + 4 * a₄ * z (Sum.inl 0) ^ 3 + a₁ + c * z (Sum.inr 0))
      (fun z ↦ 2 * b₂ * z (Sum.inr 0) + 4 * b₄ * z (Sum.inr 0) ^ 3 + c * z (Sum.inl 0))
      (fun z ↦ ?_) v
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)).hasFDerivAt (x := z)
    have hR := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inr 0)).hasFDerivAt (x := z)
    have hsum := ((((((hasFDerivAt_coord_pow (Sum.inl 0) 2 z).const_mul a₂).add
      ((hasFDerivAt_coord_pow (Sum.inl 0) 4 z).const_mul a₄)).add (hL.const_mul a₁)).add
      ((hasFDerivAt_coord_pow (Sum.inr 0) 2 z).const_mul b₂)).add
      ((hasFDerivAt_coord_pow (Sum.inr 0) 4 z).const_mul b₄)).add ((hL.mul hR).const_mul c)
    refine (hsum.congr_of_eventuallyEq (.of_forall hU)).congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; norm_num; ring

private lemma hasPolyLipGrad_fin1_cubic {U : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ}
    (c d : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcU : ContDiff ℝ 1 U)
    (hg : ∀ v, gradient U v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ c * v (Sum.inl 0) + v (Sum.inl 0) ^ 3 + d)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ c * v (Sum.inr 0) + v (Sum.inr 0) ^ 3)) :
    HasPolyLipGrad (3 / 2) 2 U := by
  refine ⟨hcU, by norm_num, by norm_num, fun v v' ↦ (sq_le_sq₀ (norm_nonneg _)
    (by positivity)).mp ?_⟩
  rw [mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.sub_apply, hg, tIplaPair_apply_inl, tIplaPair_apply_inr]
  have hnv : ‖v‖ ^ (2 : ℝ) = v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 := by
    norm_cast; simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  have hnv' : ‖v'‖ ^ (2 : ℝ) = v' (Sum.inl 0) ^ 2 + v' (Sum.inr 0) ^ 2 := by
    norm_cast; simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rw [hnv, hnv']
  have hcub (a b nA nB : ℝ) (ha : a ^ 2 ≤ nA) (hb : b ^ 2 ≤ nB) :
      ((c * a + a ^ 3) - (c * b + b ^ 3)) ^ 2 ≤
        ((3 / 2 : ℝ) * (1 + nA + nB)) ^ 2 * (a - b) ^ 2 := by
    have hlin : 0 ≤ c + a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    have hupp : c + a ^ 2 + a * b + b ^ 2 ≤ (3 / 2 : ℝ) * (1 + nA + nB) := by
      have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
      linarith [sq_nonneg a, sq_nonneg b]
    rw [show (c * a + a ^ 3) - (c * b + b ^ 3) = (a - b) * (c + a ^ 2 + a * b + b ^ 2) by ring,
      mul_pow, mul_comm ((a - b) ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlin hupp 2) (sq_nonneg _)
  rw [show ((c * v (Sum.inl 0) + v (Sum.inl 0) ^ 3 + d) -
      (c * v' (Sum.inl 0) + v' (Sum.inl 0) ^ 3 + d)) ^ 2 =
      ((c * v (Sum.inl 0) + v (Sum.inl 0) ^ 3) -
        (c * v' (Sum.inl 0) + v' (Sum.inl 0) ^ 3)) ^ 2 by ring]
  linarith [hcub (v (Sum.inl 0)) (v' (Sum.inl 0)) (v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2)
    (v' (Sum.inl 0) ^ 2 + v' (Sum.inr 0) ^ 2) (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _)),
    hcub (v (Sum.inr 0)) (v' (Sum.inr 0)) (v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2)
    (v' (Sum.inl 0) ^ 2 + v' (Sum.inr 0) ^ 2) (le_add_of_nonneg_left (sq_nonneg _))
    (le_add_of_nonneg_left (sq_nonneg _))]

/-- Positive benchmark witness on `dθ = 1, dx = 1`: `tIplaWitnessPot` satisfies polynomial
Lipschitz gradient (`L = 3/2, ℓ = 2`), strong convexity (`μ = 1`), coordinate dissipativity
(`μ = 1`), coupled coordinate dissipativity (`μ = 1, ρ = 0`), and has nonzero `jointMinimizer`
and nonzero `marginalMaximizer`. -/
theorem tIplaWitnessPot_positive :
    HasPolyLipGrad (3 / 2) 2 tIplaWitnessPot ∧ HasStrongConvexGrad 1 tIplaWitnessPot ∧
      HasCoordDissipativity 1 tIplaWitnessPot ∧
      HasCoupledCoordDissipativity 1 0 tIplaWitnessPot ∧
      jointMinimizer tIplaWitnessPot ≠ 0 ∧ marginalMaximizer tIplaWitnessPot ≠ 0 := by
  obtain ⟨hc1, hgrad0⟩ := fin1_poly_props tIplaWitnessPot (-1) (1 / 2) (1 / 4) (1 / 2) (1 / 4) 0
    fun w ↦ by simp [tIplaWitnessPot]; ring
  have hgrad (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : gradient tIplaWitnessPot v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 * v (Sum.inl 0) + v (Sum.inl 0) ^ 3 + (-1))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 1 * v (Sum.inr 0) + v (Sum.inr 0) ^ 3) := by
    convert hgrad0 v using 3 <;> ext _ <;> ring
  have hA1 := hasPolyLipGrad_fin1_cubic 1 (-1) zero_le_one le_rfl hc1 hgrad
  have hA2 : HasStrongConvexGrad 1 tIplaWitnessPot := by
    refine ⟨hc1, one_pos, fun v v' ↦ ?_⟩
    rw [one_mul, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, hgrad, tIplaPair_apply_inl, tIplaPair_apply_inr, Real.inner_apply]
    nlinarith [sq_nonneg (v (Sum.inl 0) + v' (Sum.inl 0) / 2), sq_nonneg (v' (Sum.inl 0)),
      sq_nonneg (v (Sum.inr 0) + v' (Sum.inr 0) / 2), sq_nonneg (v' (Sum.inr 0)),
      sq_nonneg (v (Sum.inl 0) - v' (Sum.inl 0)), sq_nonneg (v (Sum.inr 0) - v' (Sum.inr 0))]
  have hA3i : HasCoordDissipativity 1 tIplaWitnessPot := by
    refine ⟨one_pos, fun v i ↦ ?_⟩
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    rcases i with k | j
    · fin_cases k
      simp only [hgrad, tIplaPair_apply_inl, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, zero_add, mul_zero, one_mul, h0]
      nlinarith [sq_nonneg (v (Sum.inl 0) - 1), sq_nonneg (v (Sum.inl 0) ^ 2)]
    · fin_cases j
      simp only [hgrad, tIplaPair_apply_inr, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, mul_zero, one_mul, h0]
      nlinarith [sq_nonneg (v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0) ^ 2)]
  have hsc := hA2.strongConvexOn
  have hjmin : jointMinimizer tIplaWitnessPot ≠ 0 := by
    intro h0
    let v1 := tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (0 : EuclideanSpace ℝ (Fin 1))
    have hmin := isMinOn_jointMinimizer hsc one_pos (mem_univ v1); rw [h0] at hmin
    have hval0 : tIplaWitnessPot 0 = 0 := by simp [tIplaWitnessPot]
    have hval1 : tIplaWitnessPot v1 = -23 / 64 := by simp [tIplaWitnessPot, v1]; norm_num
    change tIplaWitnessPot 0 ≤ tIplaWitnessPot v1 at hmin; linarith
  have hmmax : marginalMaximizer tIplaWitnessPot ≠ 0 := by
    intro h0
    let θ1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    have hmax := isMaxOn_marginalMaximizer hsc one_pos (mem_univ θ1); rw [h0] at hmax
    have hIpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1),
        Real.exp (-((1 / 2 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 0 ^ 4)) := by
      simpa [tIplaWitnessPot, marginalLikelihood_def] using marginalLikelihood_pos hsc one_pos 0
    have hml (θ : EuclideanSpace ℝ (Fin 1)) : marginalLikelihood tIplaWitnessPot θ =
        Real.exp (-((1 / 2 : ℝ) * θ 0 ^ 2 + (1 / 4 : ℝ) * θ 0 ^ 4 - θ 0)) *
          ∫ x : EuclideanSpace ℝ (Fin 1),
            Real.exp (-((1 / 2 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 0 ^ 4)) := by
      rw [marginalLikelihood_def, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; simp [tIplaWitnessPot]; ring)
    change marginalLikelihood tIplaWitnessPot θ1 ≤ marginalLikelihood tIplaWitnessPot 0 at hmax
    rw [hml θ1, hml 0] at hmax
    have hexp_le := le_of_mul_le_mul_right hmax hIpos
    have hexp_lt : Real.exp (-((1 / 2 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 +
        (1 / 4 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 4 - (0 : EuclideanSpace ℝ (Fin 1)) 0)) <
        Real.exp (-((1 / 2 : ℝ) * θ1 0 ^ 2 + (1 / 4 : ℝ) * θ1 0 ^ 4 - θ1 0)) :=
      Real.exp_lt_exp.mpr (by simp [θ1]; norm_num)
    linarith
  exact ⟨hA1, hA2, hA3i, hA3i.to_hasCoupledCoordDissipativity, hjmin, hmmax⟩

/-- Separation benchmark on `dθ = 1, dx = 1`: `tIplaCoupledWitnessPot` satisfies
`HasStrongConvexGrad (3/2)` and `HasCoupledCoordDissipativity (3/2) (1/8)`, yet fails
`HasCoordDissipativity μ` for every `μ : ℝ`. -/
theorem tIplaCoupledWitnessPot_separates_coupled_from_coord :
    HasStrongConvexGrad (3 / 2) tIplaCoupledWitnessPot ∧
      HasCoupledCoordDissipativity (3 / 2) (1 / 8) tIplaCoupledWitnessPot ∧
      ∀ μ : ℝ, ¬ HasCoordDissipativity μ tIplaCoupledWitnessPot := by
  obtain ⟨hc1, hgrad0⟩ := fin1_poly_props tIplaCoupledWitnessPot 0 1 (1 / 4) 1 (1 / 4) (1 / 2)
    fun w ↦ by simp [tIplaCoupledWitnessPot]; ring
  have hgrad (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : gradient tIplaCoupledWitnessPot v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦
          2 * v (Sum.inl 0) + (1 / 2 : ℝ) * v (Sum.inr 0) + v (Sum.inl 0) ^ 3)
        (WithLp.toLp 2 fun _ : Fin 1 ↦
          2 * v (Sum.inr 0) + (1 / 2 : ℝ) * v (Sum.inl 0) + v (Sum.inr 0) ^ 3) := by
    convert hgrad0 v using 3 <;> ext _ <;> ring
  refine ⟨⟨hc1, by norm_num, fun v v' ↦ ?_⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, hgrad, tIplaPair_apply_inl, tIplaPair_apply_inr, Real.inner_apply]
    nlinarith [sq_nonneg ((v (Sum.inl 0) - v' (Sum.inl 0)) + (v (Sum.inr 0) - v' (Sum.inr 0))),
      sq_nonneg (v (Sum.inl 0) + v' (Sum.inl 0) / 2), sq_nonneg (v' (Sum.inl 0)),
      sq_nonneg (v (Sum.inr 0) + v' (Sum.inr 0) / 2), sq_nonneg (v' (Sum.inr 0)),
      sq_nonneg (v (Sum.inl 0) - v' (Sum.inl 0)), sq_nonneg (v (Sum.inr 0) - v' (Sum.inr 0))]
  · intro θ x i; fin_cases i
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    simp only [hgrad, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair, tIplaPair_apply_inl,
      tIplaPair_apply_inr, PiLp.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, h0]
    exact ⟨by nlinarith [sq_nonneg (θ 0 + x 0 / 2), sq_nonneg (θ 0 ^ 2)],
      by nlinarith [sq_nonneg (x 0 + θ 0 / 2), sq_nonneg (x 0 ^ 2)]⟩
  · intro μ ⟨_, hcoord⟩
    have htest := hcoord (tIplaPair (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
      (WithLp.toLp 2 fun _ ↦ (-10 : ℝ))) (Sum.inl 0)
    simp only [hgrad, tIplaPair_apply_inl, tIplaPair_apply_inr, PiLp.zero_apply, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero] at htest
    linarith

/-- Negative benchmark checks on `dθ = 1, dx = 1`:
1. `(θ, x) ↦ (1/4)(θ^4 + x^4)` satisfies `HasPolyLipGrad (3/2) 2` yet fails
   `HasStrongConvexGrad μ` for all `μ : ℝ`.
2. `(θ, x) ↦ exp θ + θ^2 + x^2` satisfies `HasStrongConvexGrad 2` yet fails
   `HasPolyLipGrad L ℓ` for all `L, ℓ : ℝ`. -/
theorem tIpla_negative_benchmarks :
    (HasPolyLipGrad (3 / 2) 2 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        (1 / 4 : ℝ) * (v (Sum.inl 0) ^ 4 + v (Sum.inr 0) ^ 4)) ∧
      ∀ μ : ℝ, ¬ HasStrongConvexGrad μ (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        (1 / 4 : ℝ) * (v (Sum.inl 0) ^ 4 + v (Sum.inr 0) ^ 4))) ∧
    (HasStrongConvexGrad 2 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        Real.exp (v (Sum.inl 0)) + v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) ∧
      ∀ L ℓ : ℝ, ¬ HasPolyLipGrad L ℓ (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        Real.exp (v (Sum.inl 0)) + v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2)) := by
  let Q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ :=
    fun v ↦ (1 / 4 : ℝ) * (v (Sum.inl 0) ^ 4 + v (Sum.inr 0) ^ 4)
  obtain ⟨hQc, hQg0⟩ := fin1_poly_props Q 0 0 (1 / 4) 0 (1 / 4) 0 fun w ↦ by simp [Q]; ring
  have hQg (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : gradient Q v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ 0 * v (Sum.inl 0) + v (Sum.inl 0) ^ 3 + 0)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 0 * v (Sum.inr 0) + v (Sum.inr 0) ^ 3) := by
    convert hQg0 v using 3 <;> ext _ <;> ring
  have hQ_A1 := hasPolyLipGrad_fin1_cubic 0 0 le_rfl zero_le_one hQc hQg
  have hQ_noA2 : ∀ μ : ℝ, ¬ HasStrongConvexGrad μ Q := by
    intro μ ⟨_, hμ, hmono⟩
    let t : ℝ := min 1 (Real.sqrt (μ / 2))
    have ht0 : 0 < t := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    have ht_sq : t ^ 2 ≤ μ / 2 :=
      (pow_le_pow_left₀ ht0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    have htest := hmono (tIplaPair (WithLp.toLp 2 fun _ ↦ t) 0) 0
    simp only [sub_zero, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, tIplaPair_apply_inl, tIplaPair_apply_inr,
      PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      PiLp.inner_apply, hQg, ← tIplaPair_sub, PiLp.sub_apply, Real.inner_apply] at htest
    nlinarith [sq_pos_of_pos ht0]
  let E : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ :=
    fun v ↦ Real.exp (v (Sum.inl 0)) + v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2
  have hEc : ContDiff ℝ 1 E := (((contDiff_coord_fin1 (Sum.inl 0)).exp).add
    ((contDiff_coord_fin1 (Sum.inl 0)).pow 2)).add ((contDiff_coord_fin1 (Sum.inr 0)).pow 2)
  have hEg (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : gradient E v =
      tIplaPair (WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (v (Sum.inl 0)) + 2 * v (Sum.inl 0))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * v (Sum.inr 0)) := by
    refine hasGradientAt_of_coords_fin1 (fun z ↦ Real.exp (z (Sum.inl 0)) + 2 * z (Sum.inl 0))
      (fun z ↦ 2 * z (Sum.inr 0)) (fun z ↦ ?_) v
    have hexp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ Real.exp (w (Sum.inl 0)))
        (Real.exp (z (Sum.inl 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0))) z := by
      convert (Real.hasDerivAt_exp (z (Sum.inl 0))).comp_hasFDerivAt z
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)).hasFDerivAt (x := z))
        using 1
      ext w; simp
    refine ((hexp1.add (hasFDerivAt_coord_pow (Sum.inl 0) 2 z)).add
      (hasFDerivAt_coord_pow (Sum.inr 0) 2 z)).congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; norm_num; ring
  have hE_A2 : HasStrongConvexGrad 2 E := by
    refine ⟨hEc, by norm_num, fun v v' ↦ ?_⟩
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, hEg, tIplaPair_apply_inl, tIplaPair_apply_inr, Real.inner_apply]
    have hexp_mono : 0 ≤ (v (Sum.inl 0) - v' (Sum.inl 0)) *
        (Real.exp (v (Sum.inl 0)) - Real.exp (v' (Sum.inl 0))) := by
      rcases le_total (v' (Sum.inl 0)) (v (Sum.inl 0)) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))
    linarith [hexp_mono]
  have hE_noA1 : ∀ L ℓ : ℝ, ¬ HasPolyLipGrad L ℓ E := by
    intro L ℓ hpoly
    let K := tIplaGrowthConst L E
    let m : ℕ := Nat.ceil (ℓ + 1) + 1
    have htend : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (-t) + K * (t ^ m * Real.exp (-t)))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul K)
    obtain ⟨t, ht_lt, ht1⟩ := ((htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (Filter.eventually_ge_atTop (1 : ℝ))).exists
    let vt : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := tIplaPair (WithLp.toLp 2 fun _ ↦ t) 0
    have hrem := norm_gradient_le_of_hasPolyLipGrad hpoly vt
    have hnorm : ‖vt‖ = t := (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp
      (by simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, vt])
    have hcoord : Real.exp t + 2 * t ≤ ‖gradient E vt‖ := by
      simpa [hEg, vt, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.exp t + 2 * t)]
        using PiLp.norm_apply_le (gradient E vt) (Sum.inl (0 : Fin 1))
    have hr : t ^ (ℓ + 1) ≤ t ^ (m : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by
        have := Nat.le_ceil (ℓ + 1); push_cast [m]; linarith)
    have hK_nn : 0 ≤ K := by
      dsimp [K, tIplaGrowthConst]; linarith [hpoly.2.1, norm_nonneg (gradient E 0)]
    have hb : Real.exp t ≤ K * (1 + t ^ m) := by
      rw [hnorm] at hrem
      linarith [hcoord.trans hrem, mul_le_mul_of_nonneg_left (add_le_add_left hr 1) hK_nn]
    have h1 := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-t)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith
  exact ⟨⟨hQ_A1, hQ_noA2⟩, ⟨hE_A2, hE_noA1⟩⟩

/-- Positive and negative non-vacuity benchmark checks for `HasFiniteInitialMoment` on
`dθ = 1, dx = 1, N = 1`. -/
theorem tIpla_initial_moment_benchmarks :
    (HasFiniteInitialMoment (dθ := 1) (dx := 1) (N := 1) 2
      (Measure.dirac (tIplaState (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
        (fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)))) id ∧
      MemLp (id : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 × Fin 1)) → _) 2
        (Measure.dirac (tIplaState (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
          (fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ))))) ∧
    ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P)
      (z₀ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 × Fin 1))),
      ¬ HasFiniteInitialMoment 1 P z₀ := by
  let x₀ := tIplaState (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
    (fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
  have hfin0 : HasFiniteInitialMoment 2 (Measure.dirac x₀) id :=
    ⟨aestronglyMeasurable_id, integrable_dirac (by simp)⟩
  refine ⟨⟨hfin0, hfin0.memLp_two (by norm_num)⟩, ?_⟩
  let w : ℕ → ENNReal := fun n ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))
  let P : Measure ℕ := Measure.sum fun n : ℕ ↦ w n • Measure.dirac n
  have hw_sum : ∑' n : ℕ, w n = 1 := by
    have htsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
    have hs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      summable_geometric_two.comp_injective Nat.succ_injective
    dsimp only [w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs, htsum, ENNReal.ofReal_one]
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]; simp [hw_sum]⟩
  let e₀ : EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 × Fin 1)) :=
    tIplaState (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) 0
  have he₀ : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    simp [e₀, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type])
  let z₀ : ℕ → EuclideanSpace ℝ (Fin 1 ⊕ (Fin 1 × Fin 1)) :=
    fun n ↦ (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) • e₀
  refine ⟨P, hP, z₀, fun hfin ↦ ?_⟩
  have hnorm (n : ℕ) : ‖z₀ n‖ ^ (4 * ((1 : ℝ) + 1)) = (2 : ℝ) ^ (8 * ((n : ℝ) + 1)) := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hint : Integrable (fun n : ℕ ↦ (2 : ℝ) ^ (8 * ((n : ℝ) + 1))) P := by
    simpa only [hnorm] using hfin.2
  have hfin_int : ∫⁻ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (8 * ((n : ℝ) + 1))) ∂P < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  rw [lintegral_sum_measure] at hfin_int
  have hterm (n : ℕ) : 1 ≤ w n * ENNReal.ofReal ((2 : ℝ) ^ (8 * ((n : ℝ) + 1))) := by
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [show (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (8 * ((n : ℝ) + 1)) =
        (2 : ℝ) ^ (7 * ((n : ℝ) + 1)) by
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hle : ∑' n : ℕ, (1 : ENNReal) ≤ ∑' n : ℕ,
      ∫⁻ a, ENNReal.ofReal ((2 : ℝ) ^ (8 * ((a : ℝ) + 1))) ∂(w n • Measure.dirac n) :=
    tsum_le_tsum fun n ↦ by simpa [lintegral_smul_measure, lintegral_dirac] using hterm n
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hle
  exact lt_irrefl ⊤ (lt_of_le_of_lt hle hfin_int)

end NonVacuityBenchmarks

end Papers.arxiv_2403_19587

end
end
