module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Parametric Elliptic Model Problem and Weak Formulations

This module formalizes Section 2 of Bespalov, Praetorius, Round, and Savinov (arXiv:2406.05028):
the Dirichlet Sobolev space `X = H^1_0(D)` equipped with the gradient norm `‖·‖_X = ‖∇·‖_{L^2(D)}`,
the compact parameter cube `Γ = [-1, 1]^M` with product probability measure `π = ∏_m π_m`, the
parametric elliptic diffusion problem with uniformly bounded positive random field `a`, its
samplewise weak formulation on `X`, `L^p(Γ; X)` solution regularity for all `1 ≤ p ≤ ∞` via
Hilbert-space Neumann series and Pettis measurability, the combined spatial-parametric weak
formulation on `V = L^2_π(Γ; X)` with exact energy-norm equivalence, and the mean-value goal
functional `Q_Γ`.

## Main declarations

* `Papers.arxiv_2406_05028.DirichletH10`: `H^1_0(D)` on a bounded open set `D ⊆ ℝ^2` with
  Dirichlet inner product `⟪u, v⟫ = ∫_D ⟪∇u, ∇v⟫` and norm `‖u‖ = ‖∇u‖_{L^2(D)}`.
* `Papers.arxiv_2406_05028.dirichletH10EquivW1p0`, `Papers.arxiv_2406_05028.gradientₗᵢ`,
  `Papers.arxiv_2406_05028.valueL`: continuous linear equivalence with `TauCeti.W1p0`, isometric
  weak gradient map, and continuous value embedding.
* `Papers.arxiv_2406_05028.ParamDomain`, `Papers.arxiv_2406_05028.paramMeasure`,
  `Papers.arxiv_2406_05028.CombinedSpace`: parameter domain `[-1, 1]^M`, product probability
  measure `π`, and Bochner space `L^2_π(Γ; X)`.
* `Papers.arxiv_2406_05028.ParamEllipticProblem`: bounded domain `D ⊆ ℝ^2`, factor measures
  `π_m`, uniformly elliptic measurable coefficient field `a`, and deterministic forcing `F ∈ X^*`.
* `Papers.arxiv_2406_05028.ParamEllipticProblem.samplewiseBilin`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.samplewiseSolution`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.samplewiseSolutionLp`: samplewise weak
  formulation, Lax–Milgram well-posedness, and `L^p_π(Γ; X)` regularity (`1 ≤ p ≤ ∞`).
* `Papers.arxiv_2406_05028.ParamEllipticProblem.combinedBilin`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.energyNorm`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.energyNorm_equiv`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.combinedRHS`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.combinedSolution`,
  `Papers.arxiv_2406_05028.ParamEllipticProblem.combinedSolution_eq_samplewiseSolutionLp`:
  combined spatial-parametric weak formulation, energy-norm equivalence, Lax–Milgram solution, and
  identification with the `L^2` samplewise solution.
* `Papers.arxiv_2406_05028.goalFunctional`,
  `Papers.arxiv_2406_05028.linearGoalFunctional`: mean-value goal functional
  `v ↦ ∫_Γ Q(v(·, y)) dπ` and its bounded linear form for `Q ∈ X^*`.

## Source correspondence

* `goascfem_revised.tex`, Section 2:
  * Domain and parameter measure: `DirichletH10`, `ParamDomain`,
    `paramMeasure`.
  * Ellipticity bounds (`\eqref{eq:amin:amax}`): `ParamEllipticProblem`.
  * Samplewise weak formulation (`\eqref{eq:weak:sampled}`, `\eqref{eq:sampled:bilinear:form}`):
    `ParamEllipticProblem.IsSampleAdmissible`, `ParamEllipticProblem.ae_isSampleAdmissible`,
    `ParamEllipticProblem.samplewiseBilin`, `ParamEllipticProblem.samplewiseSolution`,
    `ParamEllipticProblem.samplewiseBilin_samplewiseSolution_eq`.
  * Bochner `L^p` regularity (citing Babu{\v s}ka--Nobile--Tempone Lemma 1.1):
    `ParamEllipticProblem.samplewiseSolutionLp`, `ParamEllipticProblem.samplewiseSolutionLp_ae_eq`.
  * Combined spatial-parametric weak formulation (`\eqref{eq:weak:primal}`) and energy norm
    equivalence (`\eqref{eq:norm:equiv}`): `CombinedSpace`,
    `ParamEllipticProblem.combinedBilin`, `ParamEllipticProblem.combinedBilin_apply_eq_integral`,
    `ParamEllipticProblem.energyNorm`, `ParamEllipticProblem.energyNorm_equiv`,
    `ParamEllipticProblem.combinedRHS`, `ParamEllipticProblem.combinedSolution`,
    `ParamEllipticProblem.combinedSolution_eq_samplewiseSolutionLp`.
  * Goal functional (`\eqref{eq:goal}`): `goalFunctional`, `linearGoalFunctional`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Dirichlet Space `H^1_0(D)` with Gradient Norm -/

section DirichletH10

/-- The Dirichlet Sobolev space `H^1_0(D)` on an open domain `D ⊆ ℝ^2`, wrapped so that it carries
the pure gradient norm `‖u‖ = ‖∇u‖_{L^2(D)}` and Dirichlet inner product
`⟪u, v⟫ = ∫_D ⟪∇u, ∇v⟫ dx`. -/
@[ext]
structure DirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2))) where
  /-- Underlying element of the TauCeti Sobolev space `W^{1,2}_0(D)`. -/
  toW1p0 : TauCeti.W1p0 volume D 2

/-- Additive commutative group structure on `DirichletH10 D`. -/
instance instAddCommGroupDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2))) :
    AddCommGroup (DirichletH10 D) where
  zero := ⟨0⟩
  add u v := ⟨u.toW1p0 + v.toW1p0⟩
  neg u := ⟨-u.toW1p0⟩
  sub u v := ⟨u.toW1p0 - v.toW1p0⟩
  nsmul n u := ⟨n • u.toW1p0⟩
  zsmul z u := ⟨z • u.toW1p0⟩
  add_assoc u v w := DirichletH10.ext (add_assoc u.toW1p0 v.toW1p0 w.toW1p0)
  zero_add u := DirichletH10.ext (zero_add u.toW1p0)
  add_zero u := DirichletH10.ext (add_zero u.toW1p0)
  nsmul_zero u := DirichletH10.ext (zero_nsmul u.toW1p0)
  nsmul_succ n u := DirichletH10.ext (succ_nsmul u.toW1p0 n)
  sub_eq_add_neg u v := DirichletH10.ext (sub_eq_add_neg u.toW1p0 v.toW1p0)
  zsmul_zero' u := DirichletH10.ext (zero_zsmul u.toW1p0)
  zsmul_succ' n u := DirichletH10.ext (SubNegMonoid.zsmul_succ' n u.toW1p0)
  zsmul_neg' n u := DirichletH10.ext (SubNegMonoid.zsmul_neg' n u.toW1p0)
  neg_add_cancel u := DirichletH10.ext (neg_add_cancel u.toW1p0)
  add_comm u v := DirichletH10.ext (add_comm u.toW1p0 v.toW1p0)

/-- Real vector space structure on `DirichletH10 D`. -/
instance instModuleDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2))) :
    Module ℝ (DirichletH10 D) where
  smul c u := ⟨c • u.toW1p0⟩
  one_smul u := DirichletH10.ext (one_smul ℝ u.toW1p0)
  mul_smul a b u := DirichletH10.ext (mul_smul a b u.toW1p0)
  smul_zero a := DirichletH10.ext (smul_zero a)
  smul_add a u v := DirichletH10.ext (smul_add a u.toW1p0 v.toW1p0)
  add_smul a b u := DirichletH10.ext (add_smul a b u.toW1p0)
  zero_smul u := DirichletH10.ext (zero_smul ℝ u.toW1p0)

/-- Unfolding of `(0 : DirichletH10 D).toW1p0`. -/
@[simp]
theorem toW1p0_zero (D : Opens (EuclideanSpace ℝ (Fin 2))) :
    ((0 : DirichletH10 D).toW1p0) = 0 := by rfl

/-- Unfolding of `(u + v).toW1p0`. -/
@[simp]
theorem toW1p0_add {D : Opens (EuclideanSpace ℝ (Fin 2))} (u v : DirichletH10 D) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := by rfl

/-- Unfolding of `(-u).toW1p0`. -/
@[simp]
theorem toW1p0_neg {D : Opens (EuclideanSpace ℝ (Fin 2))} (u : DirichletH10 D) :
    (-u).toW1p0 = -u.toW1p0 := by rfl

/-- Unfolding of `(u - v).toW1p0`. -/
@[simp]
theorem toW1p0_sub {D : Opens (EuclideanSpace ℝ (Fin 2))} (u v : DirichletH10 D) :
    (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := by rfl

/-- Unfolding of `(c • u).toW1p0`. -/
@[simp]
theorem toW1p0_smul {D : Opens (EuclideanSpace ℝ (Fin 2))} (c : ℝ) (u : DirichletH10 D) :
    (c • u).toW1p0 = c • u.toW1p0 := by rfl

/-- On any nonempty open domain `D ⊆ ℝ^2`, `DirichletH10 D` is nontrivial. -/
theorem dirichletH10_nontrivial {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    Nontrivial (DirichletH10 D) := by
  have hnt : Nontrivial (TauCeti.W1p0 volume D 2) :=
    TauCeti.W1p0.nontrivial_of_nonempty (mu := volume) (Omega := D) hD_ne
  obtain ⟨w₁, w₂, hne⟩ := hnt
  exact ⟨⟨⟨w₁⟩, ⟨w₂⟩, fun h ↦ hne (congrArg DirichletH10.toW1p0 h)⟩⟩

private lemma exists_subset_ball_and_poincare_bound {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ R : ℝ, (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R ∧
      ∀ u : DirichletH10 D,
        ‖TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume D 2)‖ ≤
          2 * R * ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖ := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_ball 0).mp hD
  exact ⟨R, hR, fun u ↦ TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR u.toW1p0.2⟩

/-- Core Dirichlet inner product structure on `DirichletH10 D`. -/
@[expose, instance_reducible]
def dirichletH10Core (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [hD : Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    InnerProductSpace.Core ℝ (DirichletH10 D) where
  inner u v := TauCeti.W1p0.dirichletForm volume D u.toW1p0 v.toW1p0
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, TauCeti.W1p0.dirichletForm_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, TauCeti.W1p0.dirichletForm_apply_self]
    exact sq_nonneg _
  add_left u v w := by
    simp only [toW1p0_add, map_add, add_apply]
  smul_left u v c := by
    simp only [toW1p0_smul, map_smul, smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
  definite u hu := by
    have hgrad0 : ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖ ^ 2 = 0 := by
      simpa only [TauCeti.W1p0.dirichletForm_apply_self] using hu
    have hgrad_norm : ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖ = 0 :=
      sq_eq_zero_iff.mp hgrad0
    obtain ⟨R, _, hpoinc⟩ := exists_subset_ball_and_poincare_bound hD.out
    have hval_le : ‖TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume D 2)‖ ≤ 0 := by
      simpa only [hgrad_norm, mul_zero] using hpoinc u
    have hval_norm : ‖TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume D 2)‖ = 0 :=
      le_antisymm hval_le (norm_nonneg _)
    have hsq : ‖(u.toW1p0 : TauCeti.W1p volume D 2)‖ ^ 2 = 0 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval_norm, hgrad_norm]
      ring
    have hw_zero : (u.toW1p0 : TauCeti.W1p volume D 2) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact DirichletH10.ext (Subtype.ext hw_zero)

/-- Normed additive commutative group structure on `DirichletH10 D` induced by the gradient
norm `‖u‖ = ‖∇u‖_{L^2(D)}`. -/
instance instNormedAddCommGroupDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    NormedAddCommGroup (DirichletH10 D) :=
  (dirichletH10Core D).toNormedAddCommGroup

/-- Inner product space structure on `DirichletH10 D` induced by the Dirichlet form. -/
instance instInnerProductSpaceDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    InnerProductSpace ℝ (DirichletH10 D) :=
  InnerProductSpace.ofCore (dirichletH10Core D).toCore

/-- The inner product on `DirichletH10 D` equals `TauCeti.W1p0.dirichletForm volume D`. -/
theorem dirichletH10_inner_eq {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u v : DirichletH10 D) :
    ⟪u, v⟫_ℝ = TauCeti.W1p0.dirichletForm volume D u.toW1p0 v.toW1p0 := by rfl

/-- The norm on `DirichletH10 D` equals the `L^2(D)` norm of the weak gradient. -/
@[simp]
theorem dirichletH10_norm_eq {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u : DirichletH10 D) :
    ‖u‖ = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖ := by
  change Real.sqrt (TauCeti.W1p0.dirichletForm volume D u.toW1p0 u.toW1p0) = _
  rw [TauCeti.W1p0.dirichletForm_apply_self, Real.sqrt_sq (norm_nonneg _)]

/-- Linear isometric embedding sending `u : DirichletH10 D` to its weak gradient
`∇u ∈ L^2(D; ℝ^2)`. -/
def gradientₗᵢ (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    DirichletH10 D →ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))) where
  toFun u := TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)
  map_add' u v := by
    simp only [toW1p0_add, Submodule.coe_add, TauCeti.W1p.gradient_add]
  map_smul' c u := by
    simp only [toW1p0_smul, SetLike.val_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
      RingHom.id_apply]
  norm_map' u := (dirichletH10_norm_eq u).symm

/-- Evaluation of `gradientₗᵢ` on `u : DirichletH10 D`. -/
@[simp]
theorem gradientₗᵢ_apply {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u : DirichletH10 D) :
    gradientₗᵢ D u = TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2) := by rfl

/-- Integral representation of the inner product on `DirichletH10 D`. -/
theorem dirichletH10_inner_eq_integral {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u v : DirichletH10 D) :
    ⟪u, v⟫_ℝ = ∫ x in D, ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume := by
  rw [dirichletH10_inner_eq, TauCeti.W1p0.dirichletForm_apply, gradientₗᵢ_apply, gradientₗᵢ_apply]

/-- Continuous linear equivalence between `DirichletH10 D` and `TauCeti.W1p0 volume D 2`. -/
def dirichletH10EquivW1p0 (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [hD : Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    DirichletH10 D ≃L[ℝ] TauCeti.W1p0 volume D 2 := by
  have hR := exists_subset_ball_and_poincare_bound hD.out
  let R : ℝ := hR.choose
  have hpoinc := hR.choose_spec.2
  let fwdLin : DirichletH10 D →ₗ[ℝ] TauCeti.W1p0 volume D 2 :=
    { toFun := DirichletH10.toW1p0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfwd : ∀ u : DirichletH10 D, ‖fwdLin u‖ ≤ Real.sqrt (1 + (2 * R) ^ 2) * ‖u‖ := by
    intro u
    have heu : ‖fwdLin u‖ = ‖(u.toW1p0 : TauCeti.W1p volume D 2)‖ := Submodule.norm_coe u.toW1p0
    have hsq : ‖(u.toW1p0 : TauCeti.W1p volume D 2)‖ ^ 2 ≤
        (Real.sqrt (1 + (2 * R) ^ 2) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), dirichletH10_norm_eq u,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      have hpoinc_u := hpoinc u
      have hp : ‖TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume D 2)‖ ^ 2 ≤
          (2 * R * ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖) ^ 2 :=
        sq_le_sq'
          (by linarith [norm_nonneg (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume D 2))])
          hpoinc_u
      linarith [show (2 * R * ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖) ^ 2 =
          (2 * R) ^ 2 * ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume D 2)‖ ^ 2 by ring]
    rw [heu]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  let bwdLin : TauCeti.W1p0 volume D 2 →ₗ[ℝ] DirichletH10 D :=
    { toFun := DirichletH10.mk
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbwd : ∀ w : TauCeti.W1p0 volume D 2, ‖bwdLin w‖ ≤ 1 * ‖w‖ := by
    intro w
    rw [one_mul]
    have hnorm_w : ‖bwdLin w‖ = ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume D 2)‖ :=
      dirichletH10_norm_eq (bwdLin w)
    rw [hnorm_w, ← Submodule.norm_coe w]
    exact TauCeti.W1p.norm_gradient_le (w : TauCeti.W1p volume D 2)
  exact ContinuousLinearEquiv.equivOfInverse
    (fwdLin.mkContinuous (Real.sqrt (1 + (2 * R) ^ 2)) hfwd)
    (bwdLin.mkContinuous 1 hbwd)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Forward evaluation of `dirichletH10EquivW1p0`. -/
@[simp]
theorem dirichletH10EquivW1p0_apply {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u : DirichletH10 D) :
    dirichletH10EquivW1p0 D u = u.toW1p0 := by rfl

/-- Inverse evaluation of `dirichletH10EquivW1p0`. -/
@[simp]
theorem dirichletH10EquivW1p0_symm_apply {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    (w : TauCeti.W1p0 volume D 2) :
    (dirichletH10EquivW1p0 D).symm w = ⟨w⟩ := by rfl

/-- Continuous linear value map `DirichletH10 D →L[ℝ] L^2(D)`. -/
def valueL (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    DirichletH10 D →L[ℝ] Lp ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.W1p0.valueL.comp (dirichletH10EquivW1p0 D).toContinuousLinearMap

/-- Evaluation of `valueL` on `u : DirichletH10 D`. -/
@[simp]
theorem valueL_apply {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u : DirichletH10 D) :
    valueL D u = TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume D 2) := by
  simp [valueL]

/-- Completeness of the Hilbert space `DirichletH10 D`. -/
instance instCompleteSpaceDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    CompleteSpace (DirichletH10 D) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := dirichletH10EquivW1p0 D
  have hcu : CauchySeq (fun n ↦ e (u n)) :=
    e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨e.symm w, ?_⟩
  have hlim : Tendsto (fun n ↦ e.symm (e (u n))) atTop (𝓝 (e.symm w)) :=
    (e.symm.continuous.tendsto w).comp hw
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hlim

/-- Second-countability of `DirichletH10 D` transferred from `TauCeti.W1p0 volume D 2`. -/
instance instSecondCountableTopologyDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    SecondCountableTopology (DirichletH10 D) := by
  have hsc : SecondCountableTopology (TauCeti.W1p0 volume D 2) :=
    TauCeti.W1p0.secondCountableTopology (by norm_num)
  exact (dirichletH10EquivW1p0 D).toHomeomorph.isInducing.secondCountableTopology

/-- Separability of `DirichletH10 D`. -/
instance instSeparableSpaceDirichletH10 (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] :
    SeparableSpace (DirichletH10 D) :=
  inferInstance

end DirichletH10

/-! ### Parameter Domain, Product Measure, and Combined Bochner Space -/

section ParameterAndCombined

/-- The compact parameter hypercube `Γ = [-1, 1]^M` (`M : ℕ`). -/
abbrev ParamDomain (M : ℕ) := Fin M → Set.Icc (-1 : ℝ) 1

/-- The product probability measure `π = ∏_{m=1}^M π_m` on `ParamDomain M`. -/
def paramMeasure {M : ℕ} (π_m : Fin M → Measure (Set.Icc (-1 : ℝ) 1)) :
    Measure (ParamDomain M) :=
  Measure.pi π_m

/-- Definitional unfolding of `paramMeasure`. -/
theorem paramMeasure_def {M : ℕ} (π_m : Fin M → Measure (Set.Icc (-1 : ℝ) 1)) :
    paramMeasure π_m = Measure.pi π_m := by rfl

/-- `paramMeasure π_m` is a probability measure whenever each factor measure `π_m m` is. -/
instance instIsProbabilityMeasureParamMeasure {M : ℕ}
    (π_m : Fin M → Measure (Set.Icc (-1 : ℝ) 1)) [∀ m, IsProbabilityMeasure (π_m m)] :
    IsProbabilityMeasure (paramMeasure π_m) := by
  rw [paramMeasure_def]
  infer_instance

/-- The combined spatial-parametric Bochner space `V = L^2_π(Γ; H^1_0(D))`. -/
abbrev CombinedSpace (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {M : ℕ} (π : Measure (ParamDomain M)) :=
  MeasureTheory.Lp (DirichletH10 D) 2 π

end ParameterAndCombined

/-! ### Parametric Elliptic Problem and Samplewise Formulation -/

/-- Specification of the parametric elliptic boundary-value problem on a bounded open spatial
domain `D ⊆ ℝ^2` and `M`-dimensional parameter domain `Γ = [-1, 1]^M`. -/
structure ParamEllipticProblem (D : Opens (EuclideanSpace ℝ (Fin 2)))
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (M : ℕ) where
  /-- One-dimensional Borel probability measures on `[-1, 1]` forming `π = ∏_m π_m`. -/
  π_m : Fin M → Measure (Set.Icc (-1 : ℝ) 1)
  /-- Each marginal measure `π_m m` is a probability measure on `[-1, 1]`. -/
  instProb : ∀ m, IsProbabilityMeasure (π_m m)
  /-- Parametric diffusion coefficient field `a(x, y)`. -/
  a : EuclideanSpace ℝ (Fin 2) → ParamDomain M → ℝ
  /-- Joint almost-everywhere strong measurability of `a` on `(D, volume) × (Γ, π)`. -/
  a_measurable : MeasureTheory.AEStronglyMeasurable (Function.uncurry a)
    ((volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))).prod (paramMeasure π_m))
  /-- Uniform lower ellipticity constant `a_min`. -/
  aMin : ℝ
  /-- Uniform upper boundedness constant `a_max`. -/
  aMax : ℝ
  /-- Positivity of `a_min`. -/
  aMin_pos : 0 < aMin
  /-- Ordering `a_min ≤ a_max`. -/
  aMin_le_aMax : aMin ≤ aMax
  /-- Essential uniform bounds `a(x, y) ∈ [a_min, a_max]` for `π`-a.e. `y` and `dx`-a.e. `x ∈ D`. -/
  a_bounds_ae : ∀ᵐ y ∂paramMeasure π_m,
    ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), a x y ∈ Set.Icc aMin aMax
  /-- Deterministic continuous linear forcing functional `F ∈ H^{-1}(D)`. -/
  F : StrongDual ℝ (DirichletH10 D)

namespace ParamEllipticProblem

section Helpers

/-- Every marginal measure `P.π_m m` of a `ParamEllipticProblem` is a probability measure. -/
instance instIsProbabilityMeasureMargin {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}
    (P : ParamEllipticProblem D M) (m : Fin M) : IsProbabilityMeasure (P.π_m m) :=
  P.instProb m

/-- Cauchy–Schwarz inequality for any symmetric positive semidefinite continuous bilinear form. -/
private lemma abs_bilin_le_sqrt_mul_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hSymm : ∀ x y : E, B x y = B y x)
    (hNonneg : ∀ x : E, 0 ≤ B x x) (x y : E) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hdisc : discrim (B x x) (2 * B x y) (B y y) ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have hexp : B (t • x + y) (t • x + y) =
        B x x * t * t + 2 * B x y * t + B y y := by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hSymm y x]
      ring
    linarith [hNonneg (t • x + y)]
  rw [discrim] at hdisc
  have hsq : |B x y| ^ 2 ≤ (Real.sqrt (B x x) * Real.sqrt (B y y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (hNonneg x), Real.sq_sqrt (hNonneg y)]
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma le_opNorm₂_of_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {C : ℝ} (hC : ‖B‖ ≤ C) (x : E) (y : F) :
    ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  (B.le_opNorm₂ x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg x)) (norm_nonneg y))

private lemma integral_norm_sq_eq_lp_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Lp E 2 μ) :
    ∫ a, ‖v a‖ ^ 2 ∂μ = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ (real_inner_self_eq_norm_sq _).symm)

private lemma norm_toLp_norm_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ‖(Lp.memLp f).norm.toLp _‖ = ‖f‖ := by
  have hsq : ‖(Lp.memLp f).norm.toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← integral_norm_sq_eq_lp_norm_sq _, ← integral_norm_sq_eq_lp_norm_sq f]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with a ha
    rw [ha, Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((Lp.memLp f).norm.toLp _), norm_nonneg f]

private lemma integral_norm_mul_norm_le {α E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (u : Lp E₁ 2 μ) (v : Lp E₂ 2 μ) :
    ∫ a, ‖u a‖ * ‖v a‖ ∂μ ≤ ‖u‖ * ‖v‖ := by
  let nu : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp _
  let nv : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp _
  have hinner : ⟪nu, nv⟫_ℝ = ∫ a, ‖u a‖ * ‖v a‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp] with a hau hav
    rw [hau, hav, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcs : ⟪nu, nv⟫_ℝ ≤ ‖nu‖ * ‖nv‖ := real_inner_le_norm nu nv
  rw [hinner, norm_toLp_norm_eq u, norm_toLp_norm_eq v] at hcs
  exact hcs

private lemma integral_norm_gradient_mul_le {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] (u v : DirichletH10 D) :
    ∫ x in D, ‖gradientₗᵢ D u x‖ * ‖gradientₗᵢ D v x‖ ∂volume ≤ ‖u‖ * ‖v‖ := by
  simpa only [(gradientₗᵢ D).norm_map] using
    integral_norm_mul_norm_le (gradientₗᵢ D u) (gradientₗᵢ D v)

private lemma integrable_coeff_mul_inner_gradient {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax)
    (u v : DirichletH10 D) :
    Integrable (fun x ↦ c x * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ)
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (L2.integrable_inner (gradientₗᵢ D u) (gradientₗᵢ D v)).bdd_mul hc_meas hc_bound

private def bilinOfBoundedCoeffLinear {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax) :
    DirichletH10 D →ₗ[ℝ] DirichletH10 D →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ x in D, c x * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume
      map_add' := fun v₁ v₂ ↦ by
        have h1 := integrable_coeff_mul_inner_gradient hc_meas hc_bound u v₁
        have h2 := integrable_coeff_mul_inner_gradient hc_meas hc_bound u v₂
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        have hadd : gradientₗᵢ D (v₁ + v₂) = gradientₗᵢ D v₁ + gradientₗᵢ D v₂ :=
          map_add (gradientₗᵢ D) v₁ v₂
        filter_upwards [hadd ▸ Lp.coeFn_add (gradientₗᵢ D v₁) (gradientₗᵢ D v₂)] with x hx
        rw [hx, Pi.add_apply, inner_add_right, mul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsmul : gradientₗᵢ D (r • v) = r • gradientₗᵢ D v :=
          map_smul (gradientₗᵢ D) r v
        filter_upwards [hsmul ▸ Lp.coeFn_smul r (gradientₗᵢ D v)] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_right]
        ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have h1 := integrable_coeff_mul_inner_gradient hc_meas hc_bound u₁ v
    have h2 := integrable_coeff_mul_inner_gradient hc_meas hc_bound u₂ v
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    have hadd : gradientₗᵢ D (u₁ + u₂) = gradientₗᵢ D u₁ + gradientₗᵢ D u₂ :=
      map_add (gradientₗᵢ D) u₁ u₂
    filter_upwards [hadd ▸ Lp.coeFn_add (gradientₗᵢ D u₁) (gradientₗᵢ D u₂)] with x hx
    rw [hx, Pi.add_apply, inner_add_left, mul_add]
  map_smul' r u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    have hsmul : gradientₗᵢ D (r • u) = r • gradientₗᵢ D u :=
      map_smul (gradientₗᵢ D) r u
    filter_upwards [hsmul ▸ Lp.coeFn_smul r (gradientₗᵢ D u)] with x hx
    rw [hx, Pi.smul_apply, real_inner_smul_left]
    ring

private lemma bilinOfBoundedCoeffLinear_bound {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax)
    (u v : DirichletH10 D) :
    ‖bilinOfBoundedCoeffLinear hc_meas hc_bound u v‖ ≤ cMax * ‖u‖ * ‖v‖ := by
  change |∫ x in D, c x * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume| ≤ cMax * ‖u‖ * ‖v‖
  calc
    |∫ x in D, c x * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume|
      ≤ ∫ x in D, |c x * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in D, cMax * (‖gradientₗᵢ D u x‖ * ‖gradientₗᵢ D v x‖) ∂volume := by
        refine integral_mono_ae ?_ ?_ ?_
        · exact (integrable_coeff_mul_inner_gradient hc_meas hc_bound u v).abs
        · exact (((Lp.memLp (gradientₗᵢ D u)).norm.integrable_mul
            (Lp.memLp (gradientₗᵢ D v)).norm).const_mul cMax)
        · filter_upwards [hc_bound] with x hx
          rw [abs_mul, ← Real.norm_eq_abs (c x)]
          exact mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hcMax
    _ = cMax * ∫ x in D, ‖gradientₗᵢ D u x‖ * ‖gradientₗᵢ D v x‖ ∂volume :=
        integral_const_mul _ _
    _ ≤ cMax * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_gradient_mul_le u v) hcMax
    _ = cMax * ‖u‖ * ‖v‖ := by ring

private def bilinOfBoundedCoeff {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax) :
    DirichletH10 D →L[ℝ] DirichletH10 D →L[ℝ] ℝ :=
  (bilinOfBoundedCoeffLinear hc_meas hc_bound).mkContinuous₂ cMax
    (bilinOfBoundedCoeffLinear_bound hcMax hc_meas hc_bound)

private lemma norm_bilinOfBoundedCoeff_le {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax) :
    ‖bilinOfBoundedCoeff hcMax hc_meas hc_bound‖ ≤ cMax :=
  LinearMap.mkContinuous₂_norm_le _ hcMax
    (bilinOfBoundedCoeffLinear_bound hcMax hc_meas hc_bound)

private lemma bilinOfBoundedCoeff_apply {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax)
    (u v : DirichletH10 D) :
    bilinOfBoundedCoeff hcMax hc_meas hc_bound u v =
      ∫ x in D, c x * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume := by
  simp [bilinOfBoundedCoeff, bilinOfBoundedCoeffLinear]

private lemma bilinOfBoundedCoeff_symm {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax)
    (u v : DirichletH10 D) :
    bilinOfBoundedCoeff hcMax hc_meas hc_bound u v =
      bilinOfBoundedCoeff hcMax hc_meas hc_bound v u := by
  simp only [bilinOfBoundedCoeff_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

private lemma mul_norm_sq_le_bilinOfBoundedCoeff_self {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} {cMin cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hc_meas : AEStronglyMeasurable c (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))))
    (hc_lower : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), cMin ≤ c x)
    (hc_bound : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖c x‖ ≤ cMax)
    (u : DirichletH10 D) :
    cMin * ‖u‖ ^ 2 ≤ bilinOfBoundedCoeff hcMax hc_meas hc_bound u u := by
  rw [bilinOfBoundedCoeff_apply]
  have hnorm_sq : ‖u‖ ^ 2 = ∫ x in D, ‖gradientₗᵢ D u x‖ ^ 2 ∂volume := by
    rw [← (gradientₗᵢ D).norm_map u, integral_norm_sq_eq_lp_norm_sq]
  rw [hnorm_sq, ← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · exact ((Lp.memLp (gradientₗᵢ D u)).norm.integrable_sq.const_mul cMin)
  · exact integrable_coeff_mul_inner_gradient hc_meas hc_bound u u
  · filter_upwards [hc_lower] with x hx
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end Helpers

section Samplewise

variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}
  (P : ParamEllipticProblem D M)

/-- A parameter point `y ∈ Γ` is sample-admissible when the spatial slice `x ↦ a(x, y)` is
almost everywhere strongly measurable on `D` and bounded between `a_min` and `a_max` almost
everywhere on `D`. -/
def IsSampleAdmissible (y : ParamDomain M) : Prop :=
  AEStronglyMeasurable (fun x ↦ P.a x y) (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), P.a x y ∈ Set.Icc P.aMin P.aMax

/-- Almost every parameter `y ∈ Γ` with respect to `π` is sample-admissible. -/
theorem ae_isSampleAdmissible :
    ∀ᵐ y ∂paramMeasure P.π_m, P.IsSampleAdmissible y :=
  P.a_measurable.prodMk_right.and P.a_bounds_ae

private lemma aMax_pos : 0 < P.aMax :=
  P.aMin_pos.trans_le P.aMin_le_aMax

private lemma ae_norm_le_aMax {y : ParamDomain M} (hy : P.IsSampleAdmissible y) :
    ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), ‖P.a x y‖ ≤ P.aMax := by
  filter_upwards [hy.2] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (P.aMin_pos.le.trans hx.1)]
  exact hx.2

/-- The samplewise continuous bilinear form `B_y : X × X → ℝ` associated with a sample-admissible
parameter `y ∈ Γ`. -/
def samplewiseBilin (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    DirichletH10 D →L[ℝ] DirichletH10 D →L[ℝ] ℝ :=
  bilinOfBoundedCoeff P.aMax_pos.le hy.1 (P.ae_norm_le_aMax hy)

/-- Integral formula for `samplewiseBilin P y hy u v`. -/
@[simp]
theorem samplewiseBilin_apply (y : ParamDomain M) (hy : P.IsSampleAdmissible y)
    (u v : DirichletH10 D) :
    P.samplewiseBilin y hy u v =
      ∫ x in D, P.a x y * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume := by
  simp [samplewiseBilin, bilinOfBoundedCoeff_apply]

/-- Symmetry of the samplewise bilinear form `samplewiseBilin P y hy`. -/
theorem samplewiseBilin_symm (y : ParamDomain M) (hy : P.IsSampleAdmissible y)
    (u v : DirichletH10 D) :
    P.samplewiseBilin y hy u v = P.samplewiseBilin y hy v u :=
  bilinOfBoundedCoeff_symm P.aMax_pos.le hy.1 (P.ae_norm_le_aMax hy) u v

/-- Operator-norm upper bound `‖samplewiseBilin P y hy‖ ≤ P.aMax`. -/
theorem norm_samplewiseBilin_le (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    ‖P.samplewiseBilin y hy‖ ≤ P.aMax :=
  norm_bilinOfBoundedCoeff_le P.aMax_pos.le hy.1 (P.ae_norm_le_aMax hy)

/-- Pointwise coercivity lower bound `P.aMin * ‖u‖^2 ≤ samplewiseBilin P y hy u u`. -/
theorem mul_norm_sq_le_samplewiseBilin_self (y : ParamDomain M) (hy : P.IsSampleAdmissible y)
    (u : DirichletH10 D) :
    P.aMin * ‖u‖ ^ 2 ≤ P.samplewiseBilin y hy u u :=
  mul_norm_sq_le_bilinOfBoundedCoeff_self P.aMax_pos.le hy.1
    (hy.2.mono fun _ hx ↦ hx.1) (P.ae_norm_le_aMax hy) u

/-- Coercivity of `samplewiseBilin P y hy` on `DirichletH10 D` with constant `P.aMin`. -/
theorem isCoercive_samplewiseBilin (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    IsCoercive (P.samplewiseBilin y hy) := by
  refine ⟨P.aMin, P.aMin_pos, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact P.mul_norm_sq_le_samplewiseBilin_self y hy u

/-- The unique Lax–Milgram samplewise weak solution `u_y ∈ H^1_0(D)` at parameter `y ∈ Γ`. -/
def samplewiseSolution (y : ParamDomain M) (hy : P.IsSampleAdmissible y) : DirichletH10 D :=
  (P.isCoercive_samplewiseBilin y hy).solutionOfFunctional P.F

/-- Variational identity characterizing the samplewise weak solution `samplewiseSolution P y hy`.
-/
theorem samplewiseBilin_samplewiseSolution_eq (y : ParamDomain M) (hy : P.IsSampleAdmissible y)
    (v : DirichletH10 D) :
    P.samplewiseBilin y hy (P.samplewiseSolution y hy) v = P.F v :=
  (P.isCoercive_samplewiseBilin y hy).apply_solutionOfFunctional_eq P.F v

/-- Uniqueness of the samplewise weak solution. -/
theorem eq_samplewiseSolution (y : ParamDomain M) (hy : P.IsSampleAdmissible y)
    {u : DirichletH10 D} (hu : ∀ v : DirichletH10 D, P.samplewiseBilin y hy u v = P.F v) :
    u = P.samplewiseSolution y hy :=
  (P.isCoercive_samplewiseBilin y hy).eq_solutionOfFunctional hu

/-- Existence and uniqueness of the samplewise weak solution at `y ∈ Γ`. -/
theorem existsUnique_samplewiseSolution (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    ∃! u : DirichletH10 D, ∀ v : DirichletH10 D, P.samplewiseBilin y hy u v = P.F v :=
  (P.isCoercive_samplewiseBilin y hy).existsUnique_forall_eq P.F

/-- Uniform a priori stability bound `‖samplewiseSolution P y hy‖ ≤ ‖P.F‖ / P.aMin`. -/
theorem norm_samplewiseSolution_le (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    ‖P.samplewiseSolution y hy‖ ≤ ‖P.F‖ / P.aMin :=
  (P.isCoercive_samplewiseBilin y hy).norm_solutionOfFunctional_le P.aMin_pos
    (P.mul_norm_sq_le_samplewiseBilin_self y hy) P.F

end Samplewise

/-! ### `L^p` Regularity of Samplewise Solutions via Neumann Series and Pettis -/

section LpRegularity

variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}
  (P : ParamEllipticProblem D M)

private def clampedCoeff : EuclideanSpace ℝ (Fin 2) × ParamDomain M → ℝ :=
  fun z ↦ min P.aMax (max P.aMin (P.a_measurable.mk (Function.uncurry P.a) z))

private lemma stronglyMeasurable_clampedCoeff :
    StronglyMeasurable P.clampedCoeff :=
  ((continuous_const.min (continuous_const.max continuous_id)).comp_stronglyMeasurable
    P.a_measurable.stronglyMeasurable_mk)

private lemma clampedCoeff_mem_Icc (z : EuclideanSpace ℝ (Fin 2) × ParamDomain M) :
    P.clampedCoeff z ∈ Set.Icc P.aMin P.aMax :=
  ⟨le_min P.aMin_le_aMax (le_max_left _ _), min_le_left _ _⟩

private lemma clampedCoeff_norm_le (z : EuclideanSpace ℝ (Fin 2) × ParamDomain M) :
    ‖P.clampedCoeff z‖ ≤ P.aMax := by
  have hz := P.clampedCoeff_mem_Icc z
  rw [Real.norm_eq_abs, abs_of_nonneg (P.aMin_pos.le.trans hz.1)]
  exact hz.2

private lemma ae_clampedCoeff_eq :
    ∀ᵐ y ∂paramMeasure P.π_m,
      ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))),
        P.clampedCoeff (x, y) = P.a x y := by
  have hmk : Function.uncurry P.a =ᵐ[(volume.restrict (D : Set _)).prod (paramMeasure P.π_m)]
      P.a_measurable.mk (Function.uncurry P.a) :=
    P.a_measurable.ae_eq_mk
  have hswap : ∀ᵐ y ∂paramMeasure P.π_m, ∀ᵐ x ∂volume.restrict (D : Set _),
      P.a x y = P.a_measurable.mk (Function.uncurry P.a) (x, y) := by
    have h1 := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hmk)
    filter_upwards [h1] with y hy
    filter_upwards [hy] with x hx
    exact hx
  filter_upwards [hswap, P.a_bounds_ae] with y hy_eq hy_bd
  filter_upwards [hy_eq, hy_bd] with x hx_eq hx_bd
  simp only [clampedCoeff, ← hx_eq, max_eq_right hx_bd.1, min_eq_right hx_bd.2]

private def clampedBilin (y : ParamDomain M) :
    DirichletH10 D →L[ℝ] DirichletH10 D →L[ℝ] ℝ :=
  bilinOfBoundedCoeff P.aMax_pos.le
    (P.stronglyMeasurable_clampedCoeff.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ P.clampedCoeff_norm_le (x, y))

private lemma norm_clampedBilin_le (y : ParamDomain M) : ‖P.clampedBilin y‖ ≤ P.aMax :=
  norm_bilinOfBoundedCoeff_le P.aMax_pos.le
    (P.stronglyMeasurable_clampedCoeff.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ P.clampedCoeff_norm_le (x, y))

private lemma clampedBilin_apply (y : ParamDomain M) (u v : DirichletH10 D) :
    P.clampedBilin y u v =
      ∫ x in D, P.clampedCoeff (x, y) * ⟪gradientₗᵢ D u x, gradientₗᵢ D v x⟫_ℝ ∂volume := by
  simp [clampedBilin, bilinOfBoundedCoeff_apply]

private lemma clampedBilin_symm (y : ParamDomain M) (u v : DirichletH10 D) :
    P.clampedBilin y u v = P.clampedBilin y v u :=
  bilinOfBoundedCoeff_symm P.aMax_pos.le
    (P.stronglyMeasurable_clampedCoeff.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ P.clampedCoeff_norm_le (x, y)) u v

private lemma mul_norm_sq_le_clampedBilin_self (y : ParamDomain M) (u : DirichletH10 D) :
    P.aMin * ‖u‖ ^ 2 ≤ P.clampedBilin y u u :=
  mul_norm_sq_le_bilinOfBoundedCoeff_self P.aMax_pos.le
    (P.stronglyMeasurable_clampedCoeff.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (P.clampedCoeff_mem_Icc (x, y)).1)
    (Eventually.of_forall fun x ↦ P.clampedCoeff_norm_le (x, y)) u

private lemma clampedBilin_self_le_mul_norm_sq (y : ParamDomain M) (u : DirichletH10 D) :
    P.clampedBilin y u u ≤ P.aMax * ‖u‖ ^ 2 := by
  have habs : |P.clampedBilin y u u| ≤ P.aMax * ‖u‖ * ‖u‖ := by
    simpa only [Real.norm_eq_abs] using
      le_opNorm₂_of_le (P.clampedBilin y) (P.norm_clampedBilin_le y) u u
  linarith [le_abs_self (P.clampedBilin y u u), show P.aMax * ‖u‖ * ‖u‖ = P.aMax * ‖u‖ ^ 2 by ring]

private def clampedOp (y : ParamDomain M) : DirichletH10 D →L[ℝ] DirichletH10 D :=
  let toVec := (InnerProductSpace.toDual ℝ (DirichletH10 D)).symm.toContinuousLinearEquiv
  toVec.toContinuousLinearMap.comp (P.clampedBilin y)

private lemma inner_clampedOp (y : ParamDomain M) (u v : DirichletH10 D) :
    ⟪P.clampedOp y u, v⟫_ℝ = P.clampedBilin y u v := by
  simp only [clampedOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_symm_apply]

private def neumannStepOp (y : ParamDomain M) : DirichletH10 D →L[ℝ] DirichletH10 D :=
  ContinuousLinearMap.id ℝ (DirichletH10 D) - P.aMax⁻¹ • P.clampedOp y

private lemma inner_neumannStepOp (y : ParamDomain M) (u v : DirichletH10 D) :
    ⟪P.neumannStepOp y u, v⟫_ℝ = ⟪u, v⟫_ℝ - P.aMax⁻¹ * P.clampedBilin y u v := by
  simp only [neumannStepOp, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, P.inner_clampedOp]

private lemma norm_neumannStepOp_le (y : ParamDomain M) :
    ‖P.neumannStepOp y‖ ≤ 1 - P.aMin / P.aMax := by
  have hc : 0 ≤ 1 - P.aMin / P.aMax := sub_nonneg.mpr ((div_le_one P.aMax_pos).mpr P.aMin_le_aMax)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ ?_
  let B : DirichletH10 D →L[ℝ] DirichletH10 D →L[ℝ] ℝ :=
    (innerSL ℝ (E := DirichletH10 D)).comp (P.neumannStepOp y)
  have hB_symm : ∀ x z, B x z = B z x := fun x z ↦ by
    change ⟪P.neumannStepOp y x, z⟫_ℝ = ⟪P.neumannStepOp y z, x⟫_ℝ
    rw [P.inner_neumannStepOp, P.inner_neumannStepOp, real_inner_comm, P.clampedBilin_symm]
  have hB_nonneg : ∀ w, 0 ≤ B w w := fun w ↦ by
    change 0 ≤ ⟪P.neumannStepOp y w, w⟫_ℝ
    rw [P.inner_neumannStepOp, real_inner_self_eq_norm_sq]
    linarith [(inv_mul_le_iff₀ P.aMax_pos).mpr (P.clampedBilin_self_le_mul_norm_sq y w)]
  have hB_upper : ∀ w, B w w ≤ (1 - P.aMin / P.aMax) * ‖w‖ ^ 2 := fun w ↦ by
    change ⟪P.neumannStepOp y w, w⟫_ℝ ≤ _
    rw [P.inner_neumannStepOp, real_inner_self_eq_norm_sq]
    have hge : P.aMin / P.aMax * ‖w‖ ^ 2 ≤ P.aMax⁻¹ * P.clampedBilin y w w := by
      have h2 := mul_le_mul_of_nonneg_left (P.mul_norm_sq_le_clampedBilin_self y w)
        (inv_nonneg.mpr P.aMax_pos.le)
      simpa only [← mul_assoc, div_eq_inv_mul, mul_comm P.aMax⁻¹ P.aMin] using h2
    linarith [show (1 - P.aMin / P.aMax) * ‖w‖ ^ 2 = ‖w‖ ^ 2 - P.aMin / P.aMax * ‖w‖ ^ 2 by ring]
  have hsq : ∀ w, Real.sqrt (B w w) ≤ Real.sqrt (1 - P.aMin / P.aMax) * ‖w‖ := fun w ↦ by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt (hB_upper w)
  have hbound : ‖P.neumannStepOp y u‖ ^ 2 ≤
      (1 - P.aMin / P.aMax) * ‖u‖ * ‖P.neumannStepOp y u‖ := by
    calc ‖P.neumannStepOp y u‖ ^ 2
        = ⟪P.neumannStepOp y u, P.neumannStepOp y u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ ≤ |B u (P.neumannStepOp y u)| := le_abs_self _
      _ ≤ Real.sqrt (B u u) * Real.sqrt (B (P.neumannStepOp y u) (P.neumannStepOp y u)) :=
          abs_bilin_le_sqrt_mul_sqrt B hB_symm hB_nonneg u (P.neumannStepOp y u)
      _ ≤ (Real.sqrt (1 - P.aMin / P.aMax) * ‖u‖) *
            (Real.sqrt (1 - P.aMin / P.aMax) * ‖P.neumannStepOp y u‖) :=
          mul_le_mul (hsq u) (hsq _) (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = (Real.sqrt (1 - P.aMin / P.aMax)) ^ 2 * ‖u‖ * ‖P.neumannStepOp y u‖ := by ring
      _ = (1 - P.aMin / P.aMax) * ‖u‖ * ‖P.neumannStepOp y u‖ := by rw [Real.sq_sqrt hc]
  rcases eq_or_lt_of_le (norm_nonneg (P.neumannStepOp y u)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hc (norm_nonneg u)
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hbound) hpos

private lemma neumannStepOp_ratio_lt_one : 1 - P.aMin / P.aMax < 1 :=
  sub_lt_self _ (div_pos P.aMin_pos P.aMax_pos)

private lemma neumannStepOp_ratio_nonneg : 0 ≤ 1 - P.aMin / P.aMax :=
  sub_nonneg.mpr ((div_le_one P.aMax_pos).mpr P.aMin_le_aMax)

private lemma stronglyMeasurable_clampedBilin_fixed (w v : DirichletH10 D) :
    StronglyMeasurable (fun y ↦ P.clampedBilin y w v) := by
  let g_ae : AEStronglyMeasurable (fun x ↦ ⟪gradientₗᵢ D w x, gradientₗᵢ D v x⟫_ℝ)
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)
  let g_mk : EuclideanSpace ℝ (Fin 2) → ℝ := g_ae.mk _
  have hint_sm : StronglyMeasurable
      (fun y ↦ ∫ x in D, P.clampedCoeff (x, y) * g_mk x ∂volume) :=
    (P.stronglyMeasurable_clampedCoeff.mul
      (g_ae.stronglyMeasurable_mk.comp_measurable measurable_fst)).integral_prod_left'
  have heq : (fun y ↦ ∫ x in D, P.clampedCoeff (x, y) * g_mk x ∂volume) =
      fun y ↦ P.clampedBilin y w v := by
    funext y
    rw [clampedBilin_apply]
    refine integral_congr_ae ?_
    filter_upwards [g_ae.ae_eq_mk] with x hx
    rw [hx]
  rwa [heq] at hint_sm

private lemma aestronglyMeasurable_clampedOp_comp {h : ParamDomain M → DirichletH10 D}
    (hh : AEStronglyMeasurable h (paramMeasure P.π_m)) :
    AEStronglyMeasurable (fun y ↦ P.clampedOp y (h y)) (paramMeasure P.π_m) := by
  rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]
  intro v
  have hinner : (fun y ↦ ⟪v, P.clampedOp y (h y)⟫_ℝ) = fun y ↦ P.clampedBilin y (h y) v := by
    funext y; rw [real_inner_comm, P.inner_clampedOp]
  rw [hinner]
  exact MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt hh
    (fun w ↦ (P.stronglyMeasurable_clampedBilin_fixed w v).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ((P.clampedBilin y).flip v).continuous.continuousAt)

private lemma aestronglyMeasurable_neumannStepOp_pow (w : DirichletH10 D) (n : ℕ) :
    AEStronglyMeasurable (fun y ↦ ((P.neumannStepOp y) ^ n) w) (paramMeasure P.π_m) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, aestronglyMeasurable_const]
  | succ n ih =>
    have hpow : (fun y ↦ ((P.neumannStepOp y) ^ (n + 1)) w) =
        fun y ↦ ((P.neumannStepOp y) ^ n) w -
          P.aMax⁻¹ • P.clampedOp y (((P.neumannStepOp y) ^ n) w) := by
      funext y
      simp only [pow_succ', mul_apply_eq_comp, neumannStepOp, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply]
    rw [hpow]
    exact ih.sub ((P.aestronglyMeasurable_clampedOp_comp ih).const_smul P.aMax⁻¹)

private def forcingVec : DirichletH10 D :=
  (InnerProductSpace.toDual ℝ (DirichletH10 D)).symm P.F

private def neumannSeries (y : ParamDomain M) : DirichletH10 D :=
  ∑' n : ℕ, ((P.neumannStepOp y) ^ n) (P.aMax⁻¹ • P.forcingVec)

private lemma norm_neumannStepOp_pow_le (y : ParamDomain M) (n : ℕ) (w : DirichletH10 D) :
    ‖((P.neumannStepOp y) ^ n) w‖ ≤ (1 - P.aMin / P.aMax) ^ n * ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖((P.neumannStepOp y) ^ (n + 1)) w‖
        = ‖P.neumannStepOp y (((P.neumannStepOp y) ^ n) w)‖ := by rw [pow_succ', mul_apply_eq_comp]
      _ ≤ ‖P.neumannStepOp y‖ * ‖((P.neumannStepOp y) ^ n) w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - P.aMin / P.aMax) * ((1 - P.aMin / P.aMax) ^ n * ‖w‖) :=
          mul_le_mul (P.norm_neumannStepOp_le y) ih (norm_nonneg _) P.neumannStepOp_ratio_nonneg
      _ = (1 - P.aMin / P.aMax) ^ (n + 1) * ‖w‖ := by rw [pow_succ', mul_assoc]

private lemma summable_neumannSeries (y : ParamDomain M) :
    Summable (fun n : ℕ ↦ ((P.neumannStepOp y) ^ n) (P.aMax⁻¹ • P.forcingVec)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one P.neumannStepOp_ratio_nonneg
    P.neumannStepOp_ratio_lt_one).mul_right _) fun n ↦ P.norm_neumannStepOp_pow_le y n _

private lemma clampedBilin_neumannSeries_eq (y : ParamDomain M) (v : DirichletH10 D) :
    P.clampedBilin y (P.neumannSeries y) v = P.F v := by
  let g₀ : DirichletH10 D := P.aMax⁻¹ • P.forcingVec
  have hs : Summable (fun n : ℕ ↦ ((P.neumannStepOp y) ^ n) g₀) := P.summable_neumannSeries y
  have hshift : (∑' n : ℕ, P.neumannStepOp y (((P.neumannStepOp y) ^ n) g₀)) =
      ∑' n : ℕ, ((P.neumannStepOp y) ^ (n + 1)) g₀ :=
    tsum_congr fun n ↦ by
      change (P.neumannStepOp y * (P.neumannStepOp y) ^ n) g₀ = ((P.neumannStepOp y) ^ (n + 1)) g₀
      rw [← pow_succ']
  have hsplit : (∑' n : ℕ, ((P.neumannStepOp y) ^ n) g₀) =
      g₀ + ∑' n : ℕ, ((P.neumannStepOp y) ^ (n + 1)) g₀ := by
    rw [hs.tsum_eq_zero_add]; simp only [pow_zero, one_apply_eq_self]
  have hid_sub : P.neumannSeries y - P.neumannStepOp y (P.neumannSeries y) = g₀ := by
    change (∑' n : ℕ, ((P.neumannStepOp y) ^ n) g₀) -
      P.neumannStepOp y (∑' n : ℕ, ((P.neumannStepOp y) ^ n) g₀) = g₀
    rw [(P.neumannStepOp y).map_tsum hs, hshift, hsplit]
    abel
  have hclamped : P.aMax⁻¹ • P.clampedOp y (P.neumannSeries y) = g₀ := by
    have heq : P.neumannSeries y - P.neumannStepOp y (P.neumannSeries y) =
        P.aMax⁻¹ • P.clampedOp y (P.neumannSeries y) := by
      simp only [neumannStepOp, sub_apply, ContinuousLinearMap.id_apply, smul_apply, sub_sub_cancel]
    rwa [← heq]
  have hop : P.clampedOp y (P.neumannSeries y) = P.forcingVec := by
    have hsm := congrArg (P.aMax • ·) hclamped
    dsimp only [g₀] at hsm
    rw [smul_smul, mul_inv_cancel₀ P.aMax_pos.ne', one_smul, smul_smul,
      mul_inv_cancel₀ P.aMax_pos.ne', one_smul] at hsm
    exact hsm
  calc P.clampedBilin y (P.neumannSeries y) v
      = ⟪P.clampedOp y (P.neumannSeries y), v⟫_ℝ := (P.inner_clampedOp y (P.neumannSeries y) v).symm
    _ = ⟪P.forcingVec, v⟫_ℝ := by rw [hop]
    _ = P.F v := InnerProductSpace.toDual_symm_apply

private lemma norm_neumannSeries_le (y : ParamDomain M) :
    ‖P.neumannSeries y‖ ≤ ‖P.F‖ / P.aMin := by
  set u := P.neumannSeries y
  rcases eq_or_lt_of_le (norm_nonneg u) with hu | hu
  · rw [← hu]; exact div_nonneg (norm_nonneg _) P.aMin_pos.le
  · have h3 : P.F u ≤ ‖P.F‖ * ‖u‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using P.F.le_opNorm u)
    have h4 : P.aMin * ‖u‖ * ‖u‖ ≤ ‖P.F‖ * ‖u‖ := by
      have h1 := P.mul_norm_sq_le_clampedBilin_self y u
      rw [P.clampedBilin_neumannSeries_eq y u] at h1
      linarith [show P.aMin * ‖u‖ * ‖u‖ = P.aMin * ‖u‖ ^ 2 by ring]
    rw [le_div_iff₀ P.aMin_pos, mul_comm]
    exact le_of_mul_le_mul_right h4 hu

private lemma aestronglyMeasurable_neumannSeries :
    AEStronglyMeasurable P.neumannSeries (paramMeasure P.π_m) := by
  let S : ℕ → ParamDomain M → DirichletH10 D :=
    fun N y ↦ ∑ n ∈ Finset.range N, ((P.neumannStepOp y) ^ n) (P.aMax⁻¹ • P.forcingVec)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := S) (fun N ↦ ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      P.aestronglyMeasurable_neumannStepOp_pow (P.aMax⁻¹ • P.forcingVec) n
  · refine Eventually.of_forall fun y ↦ ?_
    exact (P.summable_neumannSeries y).hasSum.tendsto_sum_nat

private lemma memLp_neumannSeries_top :
    MemLp P.neumannSeries ∞ (paramMeasure P.π_m) :=
  memLp_top_of_bound P.aestronglyMeasurable_neumannSeries (‖P.F‖ / P.aMin)
    (Eventually.of_forall P.norm_neumannSeries_le)

private lemma memLp_neumannSeries (p : ℝ≥0∞) :
    MemLp P.neumannSeries p (paramMeasure P.π_m) :=
  P.memLp_neumannSeries_top.mono_exponent le_top

/-- The parametric solution map `y ↦ u_y` viewed as an element of `L^p_π(Γ; H^1_0(D))` for any
exponent `p ∈ [0, ∞]` (in particular `1 ≤ p ≤ ∞`). -/
def samplewiseSolutionLp (p : ℝ≥0∞) :
    MeasureTheory.Lp (DirichletH10 D) p (paramMeasure P.π_m) :=
  (P.memLp_neumannSeries p).toLp P.neumannSeries

/-- Almost everywhere on `Γ` with respect to `π`, `samplewiseSolutionLp P p` coincides with the
samplewise Lax–Milgram solution `samplewiseSolution P y hy`. -/
theorem samplewiseSolutionLp_ae_eq (p : ℝ≥0∞) :
    ∀ᵐ y ∂paramMeasure P.π_m, ∀ (hy : P.IsSampleAdmissible y),
      P.samplewiseSolutionLp p y = P.samplewiseSolution y hy := by
  filter_upwards [(P.memLp_neumannSeries p).coeFn_toLp, P.ae_clampedCoeff_eq]
    with y hy_lp hy_coeff hy
  change ((P.memLp_neumannSeries p).toLp P.neumannSeries) y = P.samplewiseSolution y hy
  rw [hy_lp]
  refine P.eq_samplewiseSolution y hy fun v ↦ ?_
  have hbilin : P.samplewiseBilin y hy (P.neumannSeries y) v =
      P.clampedBilin y (P.neumannSeries y) v := by
    rw [samplewiseBilin_apply, clampedBilin_apply]
    refine integral_congr_ae ?_
    filter_upwards [hy_coeff] with x hx
    rw [hx]
  rw [hbilin, P.clampedBilin_neumannSeries_eq]

/-- Uniform `L^p` stability bound `‖samplewiseSolutionLp P p‖ ≤ ‖P.F‖ / P.aMin` for any
exponent `p ∈ [0, ∞]`. -/
theorem norm_samplewiseSolutionLp_le (p : ℝ≥0∞) :
    ‖P.samplewiseSolutionLp p‖ ≤ ‖P.F‖ / P.aMin := by
  have hprob := instIsProbabilityMeasureParamMeasure P.π_m
  have hbd : ∀ᵐ y ∂paramMeasure P.π_m, ‖P.samplewiseSolutionLp p y‖ ≤ ‖P.F‖ / P.aMin := by
    filter_upwards [(P.memLp_neumannSeries p).coeFn_toLp] with y hy
    change ‖((P.memLp_neumannSeries p).toLp P.neumannSeries) y‖ ≤ _
    rw [hy]
    exact P.norm_neumannSeries_le y
  have hle := MeasureTheory.Lp.norm_le_of_ae_bound (div_nonneg (norm_nonneg _) P.aMin_pos.le) hbd
  have hmu : measureUnivNNReal (paramMeasure P.π_m) = 1 :=
    ENNReal.coe_injective (by simp [coe_measureUnivNNReal])
  simpa only [hmu, NNReal.coe_one, Real.one_rpow, one_mul] using hle

end LpRegularity

/-! ### Combined Spatial-Parametric Formulation and Energy Norm -/

section CombinedFormulation

variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}
  (P : ParamEllipticProblem D M)

private lemma integrable_clampedBilin_apply
    (u v : CombinedSpace D (paramMeasure P.π_m)) :
    Integrable (fun y ↦ P.clampedBilin y (u y) (v y)) (paramMeasure P.π_m) := by
  have haesm_op : AEStronglyMeasurable (fun y ↦ P.clampedOp y (u y)) (paramMeasure P.π_m) :=
    P.aestronglyMeasurable_clampedOp_comp (Lp.aestronglyMeasurable u)
  have haesm : AEStronglyMeasurable (fun y ↦ P.clampedBilin y (u y) (v y))
      (paramMeasure P.π_m) := by
    have heq : (fun y ↦ P.clampedBilin y (u y) (v y)) =
        fun y ↦ ⟪P.clampedOp y (u y), v y⟫_ℝ := by
      funext y
      exact (P.inner_clampedOp y (u y) (v y)).symm
    rw [heq]
    exact haesm_op.inner (Lp.aestronglyMeasurable v)
  have hbound : Integrable (fun y ↦ P.aMax * ‖u y‖ * ‖v y‖) (paramMeasure P.π_m) := by
    have hmul := (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
    simpa only [Pi.mul_apply, mul_assoc] using hmul.const_mul P.aMax
  refine hbound.mono' haesm (Eventually.of_forall fun y ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    le_opNorm₂_of_le (P.clampedBilin y) (P.norm_clampedBilin_le y) (u y) (v y)

private def combinedBilinLinear :
    CombinedSpace D (paramMeasure P.π_m) →ₗ[ℝ]
      CombinedSpace D (paramMeasure P.π_m) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∫ y, P.clampedBilin y (u y) (v y) ∂paramMeasure P.π_m
      map_add' := fun v₁ v₂ ↦ by
        have h1 := P.integrable_clampedBilin_apply u v₁
        have h2 := P.integrable_clampedBilin_apply u v₂
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add v₁ v₂] with y hy
        rw [hy, Pi.add_apply, map_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r v] with y hy
        rw [hy, Pi.smul_apply, map_smul, smul_eq_mul] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have h1 := P.integrable_clampedBilin_apply u₁ v
    have h2 := P.integrable_clampedBilin_apply u₂ v
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
    rw [hy, Pi.add_apply, map_add, add_apply]
  map_smul' r u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r u] with y hy
    rw [hy, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]

private lemma combinedBilinLinear_bound (u v : CombinedSpace D (paramMeasure P.π_m)) :
    ‖P.combinedBilinLinear u v‖ ≤ P.aMax * ‖u‖ * ‖v‖ := by
  change |∫ y, P.clampedBilin y (u y) (v y) ∂paramMeasure P.π_m| ≤ P.aMax * ‖u‖ * ‖v‖
  calc
    |∫ y, P.clampedBilin y (u y) (v y) ∂paramMeasure P.π_m|
      ≤ ∫ y, |P.clampedBilin y (u y) (v y)| ∂paramMeasure P.π_m :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, P.aMax * (‖u y‖ * ‖v y‖) ∂paramMeasure P.π_m := by
        refine integral_mono_ae (P.integrable_clampedBilin_apply u v).abs ?_ ?_
        · exact (((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).const_mul P.aMax)
        · refine Eventually.of_forall fun y ↦ ?_
          have habs := le_opNorm₂_of_le (P.clampedBilin y) (P.norm_clampedBilin_le y) (u y) (v y)
          rw [Real.norm_eq_abs] at habs
          linarith [show P.aMax * ‖u y‖ * ‖v y‖ = P.aMax * (‖u y‖ * ‖v y‖) by ring]
    _ = P.aMax * ∫ y, ‖u y‖ * ‖v y‖ ∂paramMeasure P.π_m := integral_const_mul _ _
    _ ≤ P.aMax * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le u v) P.aMax_pos.le
    _ = P.aMax * ‖u‖ * ‖v‖ := by ring

/-- The combined spatial-parametric continuous bilinear form `ℬ : V × V → ℝ` on
`V = L^2_π(Γ; H^1_0(D))`. -/
def combinedBilin :
    CombinedSpace D (paramMeasure P.π_m) →L[ℝ]
      CombinedSpace D (paramMeasure P.π_m) →L[ℝ] ℝ :=
  P.combinedBilinLinear.mkContinuous₂ P.aMax P.combinedBilinLinear_bound

private lemma combinedBilin_apply_eq_clamped
    (u v : CombinedSpace D (paramMeasure P.π_m)) :
    P.combinedBilin u v = ∫ y, P.clampedBilin y (u y) (v y) ∂paramMeasure P.π_m := by
  simp [combinedBilin, combinedBilinLinear]

/-- Exact iterated integral representation of `combinedBilin P u v` over `Γ` and `D`. -/
theorem combinedBilin_apply_eq_integral (u v : CombinedSpace D (paramMeasure P.π_m)) :
    P.combinedBilin u v =
      ∫ y, (∫ x in D, P.a x y * ⟪gradientₗᵢ D (u y) x, gradientₗᵢ D (v y) x⟫_ℝ ∂volume)
        ∂paramMeasure P.π_m := by
  rw [combinedBilin_apply_eq_clamped]
  refine integral_congr_ae ?_
  filter_upwards [P.ae_clampedCoeff_eq] with y hy
  rw [clampedBilin_apply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  rw [hx]

/-- Symmetry of the combined spatial-parametric bilinear form `combinedBilin P`. -/
theorem combinedBilin_symm (u v : CombinedSpace D (paramMeasure P.π_m)) :
    P.combinedBilin u v = P.combinedBilin v u := by
  simp only [combinedBilin_apply_eq_clamped]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ P.clampedBilin_symm y (u y) (v y))

/-- Operator-norm upper bound `‖combinedBilin P‖ ≤ P.aMax`. -/
theorem norm_combinedBilin_le : ‖P.combinedBilin‖ ≤ P.aMax :=
  LinearMap.mkContinuous₂_norm_le _ P.aMax_pos.le P.combinedBilinLinear_bound

/-- Diagonal coercivity lower bound `P.aMin * ‖v‖^2 ≤ combinedBilin P v v`. -/
theorem mul_norm_sq_le_combinedBilin_self (v : CombinedSpace D (paramMeasure P.π_m)) :
    P.aMin * ‖v‖ ^ 2 ≤ P.combinedBilin v v := by
  rw [combinedBilin_apply_eq_clamped, ← integral_norm_sq_eq_lp_norm_sq v, ← integral_const_mul]
  refine integral_mono_ae ?_ (P.integrable_clampedBilin_apply v v) ?_
  · exact ((Lp.memLp v).norm.integrable_sq.const_mul P.aMin)
  · exact Eventually.of_forall fun y ↦ P.mul_norm_sq_le_clampedBilin_self y (v y)

/-- Coercivity of the combined bilinear form `combinedBilin P` with constant `P.aMin`. -/
theorem isCoercive_combinedBilin : IsCoercive P.combinedBilin := by
  refine ⟨P.aMin, P.aMin_pos, fun v ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact P.mul_norm_sq_le_combinedBilin_self v

/-- The energy norm `|||v||| = (ℬ(v, v))^{1/2}` on `V = L^2_π(Γ; H^1_0(D))`. -/
def energyNorm (v : CombinedSpace D (paramMeasure P.π_m)) : ℝ :=
  Real.sqrt (P.combinedBilin v v)

/-- Definitional unfolding of `energyNorm`. -/
theorem energyNorm_def (v : CombinedSpace D (paramMeasure P.π_m)) :
    P.energyNorm v = Real.sqrt (P.combinedBilin v v) := by rfl

/-- Squared identity `(energyNorm P v)^2 = combinedBilin P v v`. -/
theorem energyNorm_sq (v : CombinedSpace D (paramMeasure P.π_m)) :
    P.energyNorm v ^ 2 = P.combinedBilin v v :=
  Real.sq_sqrt (P.isCoercive_combinedBilin.apply_self_nonneg v)

/-- Lower norm-equivalence bound `√a_min ‖v‖ ≤ |||v|||`. -/
theorem sqrt_aMin_mul_norm_le_energyNorm (v : CombinedSpace D (paramMeasure P.π_m)) :
    Real.sqrt P.aMin * ‖v‖ ≤ P.energyNorm v := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul P.aMin_pos.le]
  exact Real.sqrt_le_sqrt (P.mul_norm_sq_le_combinedBilin_self v)

/-- Upper norm-equivalence bound `|||v||| ≤ √a_max ‖v‖`. -/
theorem energyNorm_le_sqrt_aMax_mul_norm (v : CombinedSpace D (paramMeasure P.π_m)) :
    P.energyNorm v ≤ Real.sqrt P.aMax * ‖v‖ := by
  rw [energyNorm_def, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul P.aMax_pos.le]
  refine Real.sqrt_le_sqrt ?_
  have habs := le_opNorm₂_of_le P.combinedBilin P.norm_combinedBilin_le v v
  rw [Real.norm_eq_abs] at habs
  linarith [le_abs_self (P.combinedBilin v v), show P.aMax * ‖v‖ * ‖v‖ = P.aMax * ‖v‖ ^ 2 by ring]

/-- Two-sided equivalence between the energy norm `|||·|||` and the Bochner `L^2` norm `‖·‖`. -/
theorem energyNorm_equiv (v : CombinedSpace D (paramMeasure P.π_m)) :
    Real.sqrt P.aMin * ‖v‖ ≤ P.energyNorm v ∧ P.energyNorm v ≤ Real.sqrt P.aMax * ‖v‖ :=
  ⟨P.sqrt_aMin_mul_norm_le_energyNorm v, P.energyNorm_le_sqrt_aMax_mul_norm v⟩

/-- Cauchy–Schwarz inequality for `combinedBilin P` in terms of `energyNorm P`. -/
theorem abs_combinedBilin_le_energyNorm_mul (u v : CombinedSpace D (paramMeasure P.π_m)) :
    |P.combinedBilin u v| ≤ P.energyNorm u * P.energyNorm v :=
  abs_bilin_le_sqrt_mul_sqrt P.combinedBilin P.combinedBilin_symm
    P.isCoercive_combinedBilin.apply_self_nonneg u v

end CombinedFormulation

end ParamEllipticProblem

/-! ### Mean-Value Goal Functional and Combined Forcing/Solution -/

section GoalAndSolution

variable {D : Opens (EuclideanSpace ℝ (Fin 2))}
  [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))] {M : ℕ}

/-- The mean-value goal functional `Q_Γ(v) = ∫_Γ Q(v(·, y)) dπ(y)` on `L^2_π(Γ; H^1_0(D))`. -/
def goalFunctional (π : Measure (ParamDomain M)) (Q : DirichletH10 D → ℝ)
    (v : CombinedSpace D π) : ℝ :=
  ∫ y, Q (v y) ∂π

/-- Definitional unfolding of `goalFunctional`. -/
theorem goalFunctional_def (π : Measure (ParamDomain M)) (Q : DirichletH10 D → ℝ)
    (v : CombinedSpace D π) :
    goalFunctional π Q v = ∫ y, Q (v y) ∂π := by rfl

private lemma integrable_strongDual_apply (π : Measure (ParamDomain M))
    [IsProbabilityMeasure π] (Q : StrongDual ℝ (DirichletH10 D)) (v : CombinedSpace D π) :
    Integrable (fun y ↦ Q (v y)) π := by
  have haesm : AEStronglyMeasurable (fun y ↦ Q (v y)) π :=
    Q.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  have hv1 : Integrable (fun y ↦ ‖v y‖) π :=
    ((Lp.memLp v).integrable one_le_two).norm
  refine (hv1.const_mul ‖Q‖).mono' haesm (Eventually.of_forall fun y ↦ ?_)
  exact Q.le_opNorm (v y)

private lemma integral_norm_le_lpNorm (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    (v : CombinedSpace D π) :
    ∫ y, ‖v y‖ ∂π ≤ ‖v‖ := by
  let ones : Lp ℝ 2 π := Lp.const 2 π (1 : ℝ)
  have hones_sq : ‖ones‖ ^ 2 = 1 := by
    rw [← ParamEllipticProblem.integral_norm_sq_eq_lp_norm_sq ones]
    have hint : ∫ y, ‖ones y‖ ^ 2 ∂π = ∫ _y : ParamDomain M, (1 : ℝ) ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 π (1 : ℝ)] with y hy
      rw [hy]
      simp
    rw [hint, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      mul_one]
  have hones : ‖ones‖ = 1 := by nlinarith [norm_nonneg ones]
  have hle := ParamEllipticProblem.integral_norm_mul_norm_le ones v
  rw [hones, one_mul] at hle
  refine (le_of_eq ?_).trans hle
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 π (1 : ℝ)] with y hy
  rw [hy]
  simp

private def linearGoalFunctionalLinear (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    (Q : StrongDual ℝ (DirichletH10 D)) : CombinedSpace D π →ₗ[ℝ] ℝ where
  toFun v := ∫ y, Q (v y) ∂π
  map_add' v₁ v₂ := by
    have h1 := integrable_strongDual_apply π Q v₁
    have h2 := integrable_strongDual_apply π Q v₂
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add v₁ v₂] with y hy
    rw [hy, Pi.add_apply, map_add]
  map_smul' r v := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r v] with y hy
    rw [hy, Pi.smul_apply, map_smul, smul_eq_mul]

private lemma linearGoalFunctionalLinear_bound (π : Measure (ParamDomain M))
    [IsProbabilityMeasure π] (Q : StrongDual ℝ (DirichletH10 D)) (v : CombinedSpace D π) :
    ‖linearGoalFunctionalLinear π Q v‖ ≤ ‖Q‖ * ‖v‖ := by
  change |∫ y, Q (v y) ∂π| ≤ ‖Q‖ * ‖v‖
  calc
    |∫ y, Q (v y) ∂π| ≤ ∫ y, |Q (v y)| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ y, ‖Q‖ * ‖v y‖ ∂π := by
        refine integral_mono_ae (integrable_strongDual_apply π Q v).abs
          ((((Lp.memLp v).integrable one_le_two).norm).const_mul ‖Q‖) ?_
        exact Eventually.of_forall fun y ↦ by
          simpa only [Real.norm_eq_abs] using Q.le_opNorm (v y)
    _ = ‖Q‖ * ∫ y, ‖v y‖ ∂π := integral_const_mul _ _
    _ ≤ ‖Q‖ * ‖v‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lpNorm π v) (norm_nonneg _)

/-- Continuous linear lift of a bounded linear quantity of interest `Q ∈ H^{-1}(D)` to the
mean-value functional `v ↦ ∫_Γ Q(v(·, y)) dπ(y)` on `L^2_π(Γ; H^1_0(D))`. -/
def linearGoalFunctional (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    (Q : StrongDual ℝ (DirichletH10 D)) : StrongDual ℝ (CombinedSpace D π) :=
  (linearGoalFunctionalLinear π Q).mkContinuous ‖Q‖ (linearGoalFunctionalLinear_bound π Q)

/-- Definitional unfolding of `linearGoalFunctional` as `goalFunctional`. -/
theorem linearGoalFunctional_def (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    (Q : StrongDual ℝ (DirichletH10 D)) (v : CombinedSpace D π) :
    linearGoalFunctional π Q v = goalFunctional π Q v := by
  simp [linearGoalFunctional, linearGoalFunctionalLinear, goalFunctional]

/-- Evaluation formula for `linearGoalFunctional π Q v`. -/
@[simp]
theorem linearGoalFunctional_apply (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    (Q : StrongDual ℝ (DirichletH10 D)) (v : CombinedSpace D π) :
    linearGoalFunctional π Q v = goalFunctional π Q v :=
  linearGoalFunctional_def π Q v

/-- Operator-norm bound `‖linearGoalFunctional π Q‖ ≤ ‖Q‖`. -/
theorem norm_linearGoalFunctional_le (π : Measure (ParamDomain M)) [IsProbabilityMeasure π]
    (Q : StrongDual ℝ (DirichletH10 D)) :
    ‖linearGoalFunctional π Q‖ ≤ ‖Q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Q) (linearGoalFunctionalLinear_bound π Q)

namespace ParamEllipticProblem

variable (P : ParamEllipticProblem D M)

/-- The combined right-hand-side forcing functional `ℱ(v) = ∫_Γ F(v(·, y)) dπ(y)` on
`V = L^2_π(Γ; H^1_0(D))`. -/
def combinedRHS : StrongDual ℝ (CombinedSpace D (paramMeasure P.π_m)) :=
  linearGoalFunctional (paramMeasure P.π_m) P.F

/-- Evaluation formula for `combinedRHS P v`. -/
@[simp]
theorem combinedRHS_apply (v : CombinedSpace D (paramMeasure P.π_m)) :
    P.combinedRHS v = ∫ y, P.F (v y) ∂paramMeasure P.π_m := by rfl

/-- Operator-norm bound `‖combinedRHS P‖ ≤ ‖P.F‖`. -/
theorem norm_combinedRHS_le : ‖P.combinedRHS‖ ≤ ‖P.F‖ :=
  norm_linearGoalFunctional_le (paramMeasure P.π_m) P.F

/-- The unique Lax–Milgram weak solution `u ∈ V = L^2_π(Γ; H^1_0(D))` to the combined
spatial-parametric problem. -/
def combinedSolution : CombinedSpace D (paramMeasure P.π_m) :=
  P.isCoercive_combinedBilin.solutionOfFunctional P.combinedRHS

/-- Variational identity characterizing `combinedSolution P`. -/
@[simp]
theorem combinedBilin_combinedSolution_eq (v : CombinedSpace D (paramMeasure P.π_m)) :
    P.combinedBilin P.combinedSolution v = P.combinedRHS v :=
  P.isCoercive_combinedBilin.apply_solutionOfFunctional_eq P.combinedRHS v

/-- Uniqueness of the combined spatial-parametric weak solution. -/
theorem eq_combinedSolution {u : CombinedSpace D (paramMeasure P.π_m)}
    (hu : ∀ v : CombinedSpace D (paramMeasure P.π_m), P.combinedBilin u v = P.combinedRHS v) :
    u = P.combinedSolution :=
  P.isCoercive_combinedBilin.eq_solutionOfFunctional hu

/-- Existence and uniqueness of the combined spatial-parametric weak solution. -/
theorem existsUnique_combinedSolution :
    ∃! u : CombinedSpace D (paramMeasure P.π_m),
      ∀ v : CombinedSpace D (paramMeasure P.π_m), P.combinedBilin u v = P.combinedRHS v :=
  P.isCoercive_combinedBilin.existsUnique_forall_eq P.combinedRHS

/-- A priori stability bound `‖combinedSolution P‖ ≤ ‖P.F‖ / P.aMin`. -/
theorem norm_combinedSolution_le : ‖P.combinedSolution‖ ≤ ‖P.F‖ / P.aMin := by
  have h1 := P.isCoercive_combinedBilin.norm_solutionOfFunctional_le P.aMin_pos
    P.mul_norm_sq_le_combinedBilin_self P.combinedRHS
  have h2 : ‖P.combinedRHS‖ / P.aMin ≤ ‖P.F‖ / P.aMin :=
    div_le_div_of_nonneg_right P.norm_combinedRHS_le P.aMin_pos.le
  exact h1.trans h2

/-- The combined spatial-parametric weak solution equals the `L^2` samplewise solution
`samplewiseSolutionLp P 2`. -/
theorem combinedSolution_eq_samplewiseSolutionLp :
    P.combinedSolution = P.samplewiseSolutionLp 2 := by
  symm
  refine P.eq_combinedSolution fun v ↦ ?_
  rw [combinedBilin_apply_eq_clamped, combinedRHS_apply]
  refine integral_congr_ae ?_
  filter_upwards [P.ae_isSampleAdmissible, P.samplewiseSolutionLp_ae_eq 2,
    P.ae_clampedCoeff_eq] with y hy hsol hcoeff
  have hbilin : P.clampedBilin y (P.samplewiseSolutionLp 2 y) (v y) =
      P.samplewiseBilin y hy (P.samplewiseSolution y hy) (v y) := by
    rw [hsol hy, clampedBilin_apply, samplewiseBilin_apply]
    refine integral_congr_ae ?_
    filter_upwards [hcoeff] with x hx
    rw [hx]
  rw [hbilin, P.samplewiseBilin_samplewiseSolution_eq]

end ParamEllipticProblem

end GoalAndSolution

/-- Non-vacuity witness: on any nonempty bounded open domain `D ⊆ ℝ^2` with `M = 1` parameter and
nonconstant affine diffusion coefficient `a(x, y) = 2 + y_0 ∈ [1, 3]`, there exists a
`ParamEllipticProblem D 1` whose combined weak solution is nonzero. -/
theorem exists_nontrivial_paramEllipticProblem {D : Opens (EuclideanSpace ℝ (Fin 2))}
    [Fact (Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin 2))))]
    (hD_ne : (D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ∃ P : ParamEllipticProblem D 1, P.combinedSolution ≠ 0 := by
  obtain ⟨w₁, w₂, hne⟩ := dirichletH10_nontrivial hD_ne
  let u₀ : DirichletH10 D := w₁ - w₂
  have hu₀ : u₀ ≠ 0 := sub_ne_zero.mpr hne
  let y₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let π_m : Fin 1 → Measure (Set.Icc (-1 : ℝ) 1) := fun _ ↦ Measure.dirac y₀
  have hprob : ∀ m, IsProbabilityMeasure (π_m m) := fun _ ↦ Measure.dirac.isProbabilityMeasure
  let a : EuclideanSpace ℝ (Fin 2) → ParamDomain 1 → ℝ := fun _ y ↦ 2 + (y 0 : ℝ)
  have ha_meas : AEStronglyMeasurable (Function.uncurry a)
      ((volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2)))).prod (paramMeasure π_m)) :=
    (by fun_prop : Continuous (Function.uncurry a)).aestronglyMeasurable
  have ha_bd : ∀ᵐ y ∂paramMeasure π_m,
      ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin 2))), a x y ∈ Set.Icc (1 : ℝ) 3 :=
    Eventually.of_forall fun y ↦ Eventually.of_forall fun _ ↦
      ⟨by linarith [(y 0).2.1], by linarith [(y 0).2.2]⟩
  let P : ParamEllipticProblem D 1 :=
    { π_m := π_m, instProb := hprob, a := a, a_measurable := ha_meas,
      aMin := 1, aMax := 3, aMin_pos := zero_lt_one, aMin_le_aMax := by norm_num,
      a_bounds_ae := ha_bd, F := InnerProductSpace.toDual ℝ (DirichletH10 D) u₀ }
  refine ⟨P, fun hzero ↦ ?_⟩
  let v₀ : CombinedSpace D (paramMeasure P.π_m) := Lp.const 2 (paramMeasure P.π_m) u₀
  have hRHS : P.combinedRHS v₀ = ‖u₀‖ ^ 2 := by
    rw [P.combinedRHS_apply]
    have heq : ∫ y, P.F (v₀ y) ∂paramMeasure P.π_m =
        ∫ _y : ParamDomain 1, P.F u₀ ∂paramMeasure P.π_m :=
      integral_congr_ae ((Lp.coeFn_const 2 (paramMeasure P.π_m) u₀).mono fun _ hy ↦ by
        dsimp only; rw [hy, Function.const_apply])
    rw [heq, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul]
    change (InnerProductSpace.toDual ℝ (DirichletH10 D) u₀) u₀ = ‖u₀‖ ^ 2
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hB0 : P.combinedBilin P.combinedSolution v₀ = 0 := by rw [hzero, map_zero, zero_apply]
  rw [P.combinedBilin_combinedSolution_eq, hRHS] at hB0
  exact hu₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp hB0))

end Papers.arxiv_2406_05028
