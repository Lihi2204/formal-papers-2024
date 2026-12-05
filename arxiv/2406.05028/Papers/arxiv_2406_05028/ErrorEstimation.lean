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

public import Papers.arxiv_2406_05028.TwoLevelIndicator

import all Papers.arxiv_2406_05028.SpatialDiscrete

/-!
# A Posteriori Error Estimation for SC-FEM (Section 3.3)

This module formalizes Section 3.3 of Bespalov, Praetorius, Round, and Savinov
(`arXiv:2406.05028`, `goascfem_revised.tex`, lines 688–799) under standard Lean axioms, in
sample-dependent functional form (`rhs : ∀ y, P.IsSampleAdmissible y → H^{-1}(D)`), fixed
functional form (`ℓ ∈ H^{-1}(D)`), and primal specialization (`P.F`):

* The enriched SC-FEM approximation `ŵ_•^{SC}` built from spatial enhancement on
  `uniformRefine T_b` and parametric enhancement on `Λ ∪ reducedMargin Λ`.
* Spatial and parametric a posteriori error estimates `μ_•` (`\eqref{eq:spatial:estimate}`) and
  `τ_•` (`\eqref{eq:param:estimate}`), together with `‖ŵ_•^{SC} - w_•^{SC}‖ ≤ μ_• + τ_•`.
* The saturation predicate `SatisfiesSaturation` (`\eqref{eq:saturation}`) — formalized as an
  explicit `Prop` hypothesis since proving it for SC-FEM remains an open problem (Remark 1) — and
  the reliability bound `\eqref{eq:error:estimate}`.
* Parametric error indicators `τ̃_{•ν}` (`\eqref{eq:param:indicator}`), cumulative spatial and
  parametric indicators `μ̄_•`, `τ̄_•`, and both inequalities in `\eqref{eq:err:indicators}` with
  explicit shape-regularity constant `twoLevelMeshConst T_b / P.aMin`.

## Main declarations

* `lagrangeBasisLp`, `SatisfiesSaturation`, `norm_sub_le_of_satisfiesSaturation`.
* `ParamEllipticProblem.scSolutionContOfFn`, `ParamEllipticProblem.scSolutionOfFn`,
  `ParamEllipticProblem.scSolutionContOf`, `ParamEllipticProblem.scSolutionOf`,
  `ParamEllipticProblem.enhancedSCSolutionContOfFn`, `ParamEllipticProblem.enhancedSCSolutionOfFn`,
  `ParamEllipticProblem.enhancedSCSolutionCont`, `ParamEllipticProblem.enhancedSCSolution`.
* `ParamEllipticProblem.spatialEstimateOfFn`, `ParamEllipticProblem.spatialEstimate`,
  `ParamEllipticProblem.paramEstimateOfFn`, `ParamEllipticProblem.paramEstimate`,
  `ParamEllipticProblem.norm_sub_scSolutionOfFn_le`, `ParamEllipticProblem.norm_sub_scSolution_le`.
* `ParamEllipticProblem.paramIndicatorOfFn`, `ParamEllipticProblem.paramIndicator`,
  `ParamEllipticProblem.cumulSpatialIndicatorOfFn`, `ParamEllipticProblem.cumulSpatialIndicator`,
  `ParamEllipticProblem.cumulParamIndicatorOfFn`, `ParamEllipticProblem.cumulParamIndicator`,
  `ParamEllipticProblem.spatialEstimate_le_cumulSpatialIndicator`,
  `ParamEllipticProblem.paramEstimate_le_cumulParamIndicator`.

## Source correspondence

* `goascfem_revised.tex`, §3.3 (`\label{sec:error:estimation}`, lines 688–799), §4.1
  (`\eqref{eq:dual:estimates}`, `\eqref{eq:param:indicator:dual}`, `\eqref{eq:error:estimate:dual}`,
  `\eqref{eq:err:indicators:dual}`), and §5.3 (`\eqref{eq:error:estimate:dual:nl}`):
  `\eqref{eq:saturation}`, `\eqref{eq:error:estimate}`, `\eqref{eq:spatial:estimate}`,
  `\eqref{eq:param:estimate}`, Remark 1, `\eqref{eq:param:indicator}`,
  and `\eqref{eq:err:indicators}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. `L^2` Helpers for Continuous Interpolants and Saturation Predicate -/

section LpAndSaturationHelpers

private lemma integral_norm_sq_eq_lp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 μ) :
    ∫ y, ‖f y‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)

private def contToLp {M : ℕ} {E : Type*} [NormedAddCommGroup E] (π : Measure (ParamDomain M))
    [IsFiniteMeasure π] (f : C(ParamDomain M, E)) : Lp E 2 π :=
  (continuousMap_memLp (π := π) f 2).toLp f

private lemma contToLp_add {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (f g : C(ParamDomain M, E)) :
    contToLp π (f + g) = contToLp π f + contToLp π g := by
  refine Lp.ext ?_
  filter_upwards [(continuousMap_memLp (f + g) 2).coeFn_toLp,
    (continuousMap_memLp f 2).coeFn_toLp, (continuousMap_memLp g 2).coeFn_toLp,
    Lp.coeFn_add (contToLp π f) (contToLp π g)] with y hfg hf hg hadd
  dsimp only [contToLp] at hadd ⊢; rw [hfg, hadd]
  exact (ContinuousMap.add_apply f g y).trans (congrArg₂ (· + ·) hf.symm hg.symm)

private lemma contToLp_sub {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (f g : C(ParamDomain M, E)) :
    contToLp π (f - g) = contToLp π f - contToLp π g := by
  refine Lp.ext ?_
  filter_upwards [(continuousMap_memLp (f - g) 2).coeFn_toLp,
    (continuousMap_memLp f 2).coeFn_toLp, (continuousMap_memLp g 2).coeFn_toLp,
    Lp.coeFn_sub (contToLp π f) (contToLp π g)] with y hfg hf hg hsub
  dsimp only [contToLp] at hsub ⊢; rw [hfg, hsub]
  exact (ContinuousMap.sub_apply f g y).trans (congrArg₂ (· - ·) hf.symm hg.symm)

private lemma contToLp_sum {ι : Type*} {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    (π : Measure (ParamDomain M)) [IsFiniteMeasure π] (s : Finset ι)
    (f : ι → C(ParamDomain M, E)) :
    contToLp π (∑ i ∈ s, f i) = ∑ i ∈ s, contToLp π (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; refine Lp.ext ?_
    filter_upwards [(continuousMap_memLp (0 : C(ParamDomain M, E)) 2).coeFn_toLp,
      Lp.coeFn_zero E 2 π] with y h1 h2
    exact h1.trans h2.symm
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, contToLp_add, ih]

private lemma norm_smul_contToLp {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (π : Measure (ParamDomain M)) [IsFiniteMeasure π]
    (φ : C(ParamDomain M, ℝ)) (v : E) :
    ‖contToLp π ⟨fun y ↦ φ y • v, by fun_prop⟩‖ = ‖v‖ * ‖contToLp π φ‖ := by
  let ψ : C(ParamDomain M, E) := ⟨fun y ↦ φ y • v, by fun_prop⟩
  set fψ : Lp E 2 π := contToLp π ψ
  set fφ : Lp ℝ 2 π := contToLp π φ
  have hsq : ‖fψ‖ ^ 2 = (‖v‖ * ‖fφ‖) ^ 2 := by
    rw [← integral_norm_sq_eq_lp_sq fψ, mul_pow, mul_comm (‖v‖ ^ 2), ← integral_norm_sq_eq_lp_sq fφ,
      ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [(continuousMap_memLp (π := π) ψ 2).coeFn_toLp,
      (continuousMap_memLp (π := π) φ 2).coeFn_toLp] with y hψ hφ
    dsimp only [fψ, fφ, contToLp]; rw [hψ, hφ]; simp [ψ, norm_smul, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg fψ) (mul_nonneg (norm_nonneg v) (norm_nonneg fφ))).mp hsq

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith [add_le_add (le_refl (∑ x ∈ t a, f x)) ih]

/-- `L^2_\pi(\Gamma)` representative of the multivariate Lagrange basis function
`L_{\Lambda, \bar{y}}`. -/
def lagrangeBasisLp {M : ℕ} (π : Measure (ParamDomain M)) [IsFiniteMeasure π]
    (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    Lp ℝ 2 π :=
  (lagrangeBasisCont_memLp (π := π) p κ Λ ybar 2).toLp (lagrangeBasisCont p κ Λ ybar)

theorem lagrangeBasisLp_def {M : ℕ} (π : Measure (ParamDomain M)) [IsFiniteMeasure π]
    (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    lagrangeBasisLp π p κ Λ ybar =
      (lagrangeBasisCont_memLp (π := π) p κ Λ ybar 2).toLp (lagrangeBasisCont p κ Λ ybar) := by
  rfl

theorem lagrangeBasisLp_ae_eq {M : ℕ} (π : Measure (ParamDomain M)) [IsFiniteMeasure π]
    (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    (lagrangeBasisLp π p κ Λ ybar : ParamDomain M → ℝ) =ᵐ[π] lagrangeBasisCont p κ Λ ybar :=
  MemLp.coeFn_toLp (lagrangeBasisCont_memLp (π := π) p κ Λ ybar 2)

theorem lagrangeBasisLp_eq_continuousMap_toLp {M : ℕ} (π : Measure (ParamDomain M))
    [IsFiniteMeasure π] (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (ybar : ParamDomain M) :
    lagrangeBasisLp π p κ Λ ybar = ContinuousMap.toLp 2 π ℝ (lagrangeBasisCont p κ Λ ybar) :=
  Lp.ext ((lagrangeBasisLp_ae_eq π p κ Λ ybar).trans
    (ContinuousMap.coeFn_toLp π (lagrangeBasisCont p κ Λ ybar)).symm)

private lemma lagrangeBasisLp_eq_contToLp {M : ℕ} (π : Measure (ParamDomain M)) [IsFiniteMeasure π]
    (p : Fin M → ℕ → ℝ) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (ybar : ParamDomain M) :
    lagrangeBasisLp π p κ Λ ybar = contToLp π (lagrangeBasisCont p κ Λ ybar) :=
  Lp.ext ((lagrangeBasisLp_ae_eq π p κ Λ ybar).trans
    (continuousMap_memLp (lagrangeBasisCont p κ Λ ybar) 2).coeFn_toLp.symm)

/-- **Saturation assumption**: the enriched SC-FEM approximation `w_hat` reduces the error relative
to `w_sc` by a factor `qSat ∈ [0, 1)`, i.e., `‖w - w_hat‖ ≤ qSat * ‖w - w_sc‖`. Proving this
property for SC-FEM remains an open problem (`goascfem_revised.tex`, Remark 1). -/
def SatisfiesSaturation {E : Type*} [NormedAddCommGroup E] (w w_sc w_hat : E) (qSat : ℝ) :
    Prop :=
  0 ≤ qSat ∧ qSat < 1 ∧ ‖w - w_hat‖ ≤ qSat * ‖w - w_sc‖

@[simp]
theorem satisfiesSaturation_iff {E : Type*} [NormedAddCommGroup E] (w w_sc w_hat : E)
    (qSat : ℝ) :
    SatisfiesSaturation w w_sc w_hat qSat ↔
      0 ≤ qSat ∧ qSat < 1 ∧ ‖w - w_hat‖ ≤ qSat * ‖w - w_sc‖ := by rfl

/-- Error bound implied by the saturation assumption:
`‖w - w_sc‖ ≤ (1 - qSat)⁻¹ * ‖w_hat - w_sc‖`. -/
theorem norm_sub_le_of_satisfiesSaturation {E : Type*} [NormedAddCommGroup E]
    {w w_sc w_hat : E} {qSat : ℝ} (hsat : SatisfiesSaturation w w_sc w_hat qSat) :
    ‖w - w_sc‖ ≤ (1 - qSat)⁻¹ * ‖w_hat - w_sc‖ := by
  have htri : ‖w - w_sc‖ ≤ ‖w - w_hat‖ + ‖w_hat - w_sc‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hmul : (1 - qSat) * ‖w - w_sc‖ ≤ ‖w_hat - w_sc‖ := by linarith [hsat.2.2]
  exact (le_inv_mul_iff₀ (sub_pos.mpr hsat.2.1)).mpr hmul

end LpAndSaturationHelpers

/-! ### 2. Sparse-Grid Covering Identities for Reduced Margin -/

section SparseGridCovering

/-- For every `ν ∈ reducedMargin Λ`, `Y_{Λ ∪ {ν}} \ Y_Λ ⊆ Y_{Λ ∪ R(Λ)} \ Y_Λ`. -/
theorem sparseGridOnCube_insert_sdiff_subset {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    {ν : Fin M → ℕ} (hν : ν ∈ reducedMargin Λ) :
    sparseGridOnCube p hp_mem κ (Λ ∪ {ν}) \ sparseGridOnCube p hp_mem κ Λ ⊆
      sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) \ sparseGridOnCube p hp_mem κ Λ :=
  Finset.sdiff_subset_sdiff (sparseGridOnCube_mono p hp_mem κ
    (Finset.union_subset Finset.subset_union_left
      ((Finset.singleton_subset_iff.mpr hν).trans Finset.subset_union_right))) Subset.rfl

/-- Exact covering `Y_{Λ ∪ R(Λ)} \ Y_Λ = ⋃_{ν ∈ R(Λ)} (Y_{Λ ∪ {ν}} \ Y_Λ)`. -/
theorem sparseGridOnCube_union_reducedMargin_sdiff_eq_biUnion {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) \ sparseGridOnCube p hp_mem κ Λ =
      (reducedMargin Λ).biUnion fun ν ↦
        sparseGridOnCube p hp_mem κ (Λ ∪ {ν}) \ sparseGridOnCube p hp_mem κ Λ := by
  ext ybar'; simp only [Finset.mem_sdiff, Finset.mem_biUnion]; constructor
  · rintro ⟨hy_hat, hy_not⟩; obtain ⟨ν, hν, hcoord⟩ := mem_sparseGridOnCube_iff.mp hy_hat
    rcases Finset.mem_union.mp hν with hνΛ | hνR
    · exact (hy_not (mem_sparseGridOnCube_iff.mpr ⟨ν, hνΛ, hcoord⟩)).elim
    · exact ⟨ν, hνR, mem_sparseGridOnCube_iff.mpr ⟨ν,
        Finset.mem_union_right Λ (Finset.mem_singleton_self ν), hcoord⟩, hy_not⟩
  · rintro ⟨ν, hνR, hy_ins, hy_not⟩
    exact Finset.mem_sdiff.mp ((sparseGridOnCube_insert_sdiff_subset p hp_mem κ Λ hνR)
      (Finset.mem_sdiff.mpr ⟨hy_ins, hy_not⟩))

end SparseGridCovering

/-! ### 3. Functional-Driven and Primal SC-FEM Error Estimates -/

namespace ParamEllipticProblem

section FunctionalSolutionsAndEstimates

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D)
  (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

/-- Restriction of sample admissibility from `Y_{Λ ∪ R(Λ)}` to `Y_Λ`. -/
theorem restrictAdm
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar :=
  fun y hy ↦ hadm_hat y (sparseGridOnCube_mono p hp_mem κ Finset.subset_union_left hy)

/-- Continuous functional-driven SC-FEM approximation `w_\bullet^{SC} \in C(\Gamma, H^1_0(D))` for
sample-dependent functionals `rhs`. -/
def scSolutionContOfFn (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    C(ParamDomain M, DirichletH10 D) :=
  scInterpCont p hp_mem κ Λ fun y ↦
    if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.samplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D) else 0
theorem scSolutionContOfFn_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs = scInterpCont p hp_mem κ Λ fun y ↦
      if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
        (P.samplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D) else 0 :=
  by rfl

/-- `L^2_\pi(\Gamma; H^1_0(D))` representative of `scSolutionContOfFn`. -/
def scSolutionOfFn (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    CombinedSpace D (paramMeasure P.π_m) :=
  scInterpLp (paramMeasure P.π_m) 2 p hp_mem κ Λ fun y ↦
    if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.samplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D) else 0
theorem scSolutionOfFn_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionOfFn T_b p hp_mem κ Λ hadm rhs =
      scInterpLp (paramMeasure P.π_m) 2 p hp_mem κ Λ fun y ↦
        if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
          (P.samplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D)
        else 0 := by rfl
private lemma scSolutionOfFn_eq_contToLp
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionOfFn T_b p hp_mem κ Λ hadm rhs =
      contToLp (paramMeasure P.π_m) (P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs) := by
  rw [scSolutionOfFn_def, scInterpLp_def, scSolutionContOfFn_def]; rfl
theorem scSolutionOfFn_ae_eq
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    (P.scSolutionOfFn T_b p hp_mem κ Λ hadm rhs : ParamDomain M → DirichletH10 D) =ᵐ[
        paramMeasure P.π_m] P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs :=
  scInterpLp_ae_eq (paramMeasure P.π_m) 2 p hp_mem κ Λ _
theorem scSolutionContOfFn_eval_node (hp_inj : ∀ m, Function.Injective (p m))
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    {ybar : ParamDomain M} (hybar : ybar ∈ sparseGridOnCube p hp_mem κ Λ) :
    P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs ybar =
      (P.samplewiseGalerkinOf T_b ybar (hadm ybar hybar)
        (rhs ybar (hadm ybar hybar)) : DirichletH10 D) := by
  rw [scSolutionContOfFn_def, scInterpCont_eval_node hp_mem hp_inj κ Λ _ hybar]; simp [hybar]
theorem scSolutionContOfFn_mem_scFESpace
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs ∈ scFESpace p hp_mem κ Λ (feSpace T_b) := by
  refine scInterpCont_mem_scFESpace p hp_mem κ Λ fun ybar hybar ↦ ?_
  simp only [hybar, ↓reduceDIte]
  exact (P.samplewiseGalerkinOf T_b ybar (hadm ybar hybar) (rhs ybar (hadm ybar hybar))).2

/-- Continuous and `L^2_\pi` functional-driven SC-FEM approximations for a fixed `\ell`. -/
def scSolutionContOf (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) : C(ParamDomain M, DirichletH10 D) :=
  P.scSolutionContOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem scSolutionContOf_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionContOf T_b p hp_mem κ Λ hadm ℓ =
      P.scSolutionContOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ := by rfl
/-- `L^2_\pi(\Gamma; H^1_0(D))` SC-FEM approximation `w_\bullet^{SC}` for fixed `\ell`. -/
def scSolutionOf (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) : CombinedSpace D (paramMeasure P.π_m) :=
  P.scSolutionOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem scSolutionOf_def (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionOf T_b p hp_mem κ Λ hadm ℓ =
      P.scSolutionOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ := by rfl
theorem scSolutionOf_ae_eq
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    (P.scSolutionOf T_b p hp_mem κ Λ hadm ℓ : ParamDomain M → DirichletH10 D) =ᵐ[
        paramMeasure P.π_m] P.scSolutionContOf T_b p hp_mem κ Λ hadm ℓ :=
  P.scSolutionOfFn_ae_eq T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem scSolutionContOf_eval_node (hp_inj : ∀ m, Function.Injective (p m))
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) {ybar : ParamDomain M}
    (hybar : ybar ∈ sparseGridOnCube p hp_mem κ Λ) :
    P.scSolutionContOf T_b p hp_mem κ Λ hadm ℓ ybar =
      (P.samplewiseGalerkinOf T_b ybar (hadm ybar hybar) ℓ : DirichletH10 D) :=
  P.scSolutionContOfFn_eval_node T_b p hp_mem κ Λ hp_inj hadm (fun _ _ ↦ ℓ) hybar
theorem scSolutionContOf_mem_scFESpace
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.scSolutionContOf T_b p hp_mem κ Λ hadm ℓ ∈ scFESpace p hp_mem κ Λ (feSpace T_b) :=
  P.scSolutionContOfFn_mem_scFESpace T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ

theorem scSolutionCont_eq_scSolutionContOf
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.scSolutionCont T_b p hp_mem κ Λ hadm = P.scSolutionContOf T_b p hp_mem κ Λ hadm P.F := by
  have hsc : P.scSolutionCont T_b p hp_mem κ Λ hadm = scInterpCont p hp_mem κ Λ fun y ↦
      if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
        (P.samplewiseGalerkin T_b y (hadm y hy) : DirichletH10 D) else 0 := by rfl
  refine ContinuousMap.ext fun y ↦ ?_
  rw [hsc, scSolutionContOf_def, scSolutionContOfFn_def, scInterpCont_apply, scInterpCont_apply]
  refine Finset.sum_congr rfl fun ybar hybar ↦ ?_
  simp only [hybar, ↓reduceDIte, P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
theorem scSolution_eq_scSolutionOf
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.scSolution T_b p hp_mem κ Λ hadm = P.scSolutionOf T_b p hp_mem κ Λ hadm P.F := by
  have hsc : P.scSolution T_b p hp_mem κ Λ hadm =
      scInterpLp (paramMeasure P.π_m) 2 p hp_mem κ Λ fun y ↦
        if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
          (P.samplewiseGalerkin T_b y (hadm y hy) : DirichletH10 D) else 0 := by rfl
  have hcont : P.scSolutionCont T_b p hp_mem κ Λ hadm = scInterpCont p hp_mem κ Λ fun y ↦
      if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
        (P.samplewiseGalerkin T_b y (hadm y hy) : DirichletH10 D) else 0 := by rfl
  refine Lp.ext ?_
  have h1 := scInterpLp_ae_eq (paramMeasure P.π_m) 2 p hp_mem κ Λ
    (fun y ↦ if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.samplewiseGalerkin T_b y (hadm y hy) : DirichletH10 D) else 0)
  rw [← hsc] at h1
  rw [← hcont, P.scSolutionCont_eq_scSolutionContOf T_b p hp_mem κ Λ hadm] at h1
  exact h1.trans (P.scSolutionOf_ae_eq T_b p hp_mem κ Λ hadm P.F).symm

/-- Continuous enriched SC-FEM approximation `\widehat{w}_\bullet^{SC}` combining uniform spatial
refinement `uniformRefine T_b` on `Y_\bullet` and reduced-margin enrichment `Λ ∪ R(Λ)` on `T_b`.
-/
def enhancedSCSolutionContOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    C(ParamDomain M, DirichletH10 D) :=
  let hadm := P.restrictAdm p hp_mem κ Λ hadm_hat
  P.scSolutionContOfFn (uniformRefine T_b) p hp_mem κ Λ hadm rhs +
    P.scSolutionContOfFn T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs -
    P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs
theorem enhancedSCSolutionContOfFn_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      P.scSolutionContOfFn (uniformRefine T_b) p hp_mem κ Λ
          (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs +
        P.scSolutionContOfFn T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs -
        P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs := by rfl

/-- `L^2_\pi(\Gamma; H^1_0(D))` representative of `enhancedSCSolutionContOfFn`. -/
def enhancedSCSolutionOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    CombinedSpace D (paramMeasure P.π_m) :=
  (continuousMap_memLp (P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat rhs) 2).toLp _
theorem enhancedSCSolutionOfFn_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      (continuousMap_memLp (P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat rhs) 2).toLp
        _ := by rfl
theorem enhancedSCSolutionOfFn_ae_eq
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    (P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs : ParamDomain M → DirichletH10 D) =ᵐ[
        paramMeasure P.π_m] P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat rhs :=
  MemLp.coeFn_toLp _
theorem enhancedSCSolutionOfFn_eq
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      P.scSolutionOfFn (uniformRefine T_b) p hp_mem κ Λ
          (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs +
        P.scSolutionOfFn T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs -
        P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs := by
  rw [enhancedSCSolutionOfFn_def]
  change contToLp (paramMeasure P.π_m)
      (P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat rhs) = _
  rw [enhancedSCSolutionContOfFn_def, contToLp_sub, contToLp_add,
    P.scSolutionOfFn_eq_contToLp (uniformRefine T_b) p hp_mem κ Λ _,
    P.scSolutionOfFn_eq_contToLp T_b p hp_mem κ (Λ ∪ reducedMargin Λ) _,
    P.scSolutionOfFn_eq_contToLp T_b p hp_mem κ Λ _]
theorem enhancedSCSolutionContOfFn_eval_node (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    {ybar : ParamDomain M} (hybar : ybar ∈ sparseGridOnCube p hp_mem κ Λ) :
    P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat rhs ybar =
      (P.enhancedSamplewiseGalerkinOf T_b ybar (P.restrictAdm p hp_mem κ Λ hadm_hat ybar hybar)
        (rhs ybar (P.restrictAdm p hp_mem κ Λ hadm_hat ybar hybar)) : DirichletH10 D) := by
  have hy_hat := sparseGridOnCube_mono p hp_mem κ (Finset.subset_union_left (s₂ := reducedMargin Λ))
    hybar
  rw [enhancedSCSolutionContOfFn_def, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    P.scSolutionContOfFn_eval_node (uniformRefine T_b) p hp_mem κ Λ hp_inj _ rhs hybar,
    P.scSolutionContOfFn_eval_node T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hp_inj _ rhs hy_hat,
    P.scSolutionContOfFn_eval_node T_b p hp_mem κ Λ hp_inj _ rhs hybar,
    enhancedSamplewiseGalerkinOf_def, add_sub_cancel_right]

/-- Continuous enriched SC-FEM approximation `\widehat{w}_\bullet^{SC}` for fixed `\ell`. -/
def enhancedSCSolutionContOf
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    C(ParamDomain M, DirichletH10 D) :=
  P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
theorem enhancedSCSolutionContOf_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSCSolutionContOf T_b p hp_mem κ Λ hadm_hat ℓ =
      P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ := by rfl
/-- `L^2_\pi` enriched SC-FEM approximation `\widehat{w}_\bullet^{SC}` for fixed `\ell`. -/
def enhancedSCSolutionOf
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    CombinedSpace D (paramMeasure P.π_m) :=
  P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
theorem enhancedSCSolutionOf_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat ℓ =
      P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ := by rfl
theorem enhancedSCSolutionOf_eq
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat ℓ =
      P.scSolutionOf (uniformRefine T_b) p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ +
        P.scSolutionOf T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat ℓ -
        P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ :=
  P.enhancedSCSolutionOfFn_eq T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ

/-- Continuous primal enriched SC-FEM approximation `\widehat{u}_\bullet^{SC}`. -/
def enhancedSCSolutionCont
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) : C(ParamDomain M, DirichletH10 D) :=
  P.enhancedSCSolutionContOf T_b p hp_mem κ Λ hadm_hat P.F
theorem enhancedSCSolutionCont_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.enhancedSCSolutionCont T_b p hp_mem κ Λ hadm_hat =
      P.enhancedSCSolutionContOf T_b p hp_mem κ Λ hadm_hat P.F := by rfl
/-- `L^2_\pi` primal enriched SC-FEM approximation `\widehat{u}_\bullet^{SC}`. -/
def enhancedSCSolution
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) : CombinedSpace D (paramMeasure P.π_m) :=
  P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat P.F
theorem enhancedSCSolution_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat =
      P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat P.F := by rfl
theorem enhancedSCSolution_eq
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat =
      P.scSolution (uniformRefine T_b) p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
        P.scSolution T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat -
        P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) := by
  rw [enhancedSCSolution_def, enhancedSCSolutionOf_eq,
    P.scSolution_eq_scSolutionOf (uniformRefine T_b) p hp_mem κ Λ _,
    P.scSolution_eq_scSolutionOf T_b p hp_mem κ (Λ ∪ reducedMargin Λ) _,
    P.scSolution_eq_scSolutionOf T_b p hp_mem κ Λ _]

/-- Spatial residual interpolant `\sum_{\bar{y} \in Y_\bullet} (\widehat{w}_{\bullet\bar{y}} -
w_{\bullet\bar{y}}) L_{\bullet\bar{y}}`. -/
def spatialResidualContOfFn
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    C(ParamDomain M, DirichletH10 D) :=
  scInterpCont p hp_mem κ Λ fun y ↦
    if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.enhancedSamplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D) -
        (P.samplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D)
    else 0
theorem spatialResidualContOfFn_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs = scInterpCont p hp_mem κ Λ fun y ↦
      if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
        (P.enhancedSamplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D) -
          (P.samplewiseGalerkinOf T_b y (hadm y hy) (rhs y (hadm y hy)) : DirichletH10 D)
      else 0 := by rfl
theorem spatialResidualContOfFn_eq_sub
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs =
      P.scSolutionContOfFn (uniformRefine T_b) p hp_mem κ Λ hadm rhs -
        P.scSolutionContOfFn T_b p hp_mem κ Λ hadm rhs := by
  refine ContinuousMap.ext fun y ↦ ?_
  rw [spatialResidualContOfFn_def, scSolutionContOfFn_def, scSolutionContOfFn_def,
    ContinuousMap.sub_apply, scInterpCont_apply, scInterpCont_apply, scInterpCont_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ybar hybar ↦ ?_
  simp only [hybar, ↓reduceDIte, enhancedSamplewiseGalerkinOf_def, smul_sub]

/-- Spatial error estimate `\mu_\bullet[w]` (`\eqref{eq:spatial:estimate}`) for sample-dependent
functionals `rhs`, fixed `\ell`, and primal `P.F`. -/
def spatialEstimateOfFn (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) : ℝ :=
  ‖(continuousMap_memLp (π := paramMeasure P.π_m)
      (P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs) 2).toLp _‖
theorem spatialEstimateOfFn_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs =
      ‖(continuousMap_memLp (π := paramMeasure P.π_m)
          (P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs) 2).toLp _‖ := by rfl
theorem spatialEstimateOfFn_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs := norm_nonneg _
theorem spatialEstimateOfFn_eq_norm_sub
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs =
      ‖P.scSolutionOfFn (uniformRefine T_b) p hp_mem κ Λ hadm rhs -
        P.scSolutionOfFn T_b p hp_mem κ Λ hadm rhs‖ := by
  rw [spatialEstimateOfFn_def]
  change ‖contToLp (paramMeasure P.π_m) (P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs)‖ = _
  rw [P.spatialResidualContOfFn_eq_sub, contToLp_sub,
    P.scSolutionOfFn_eq_contToLp (uniformRefine T_b) p hp_mem κ Λ hadm rhs,
    P.scSolutionOfFn_eq_contToLp T_b p hp_mem κ Λ hadm rhs]

/-- Spatial error estimate `\mu_\bullet[w]` for fixed functional `\ell`. -/
def spatialEstimateOf (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) : ℝ :=
  P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem spatialEstimateOf_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.spatialEstimateOf T_b p hp_mem κ Λ hadm ℓ =
      P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ := by rfl
theorem spatialEstimateOf_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.spatialEstimateOf T_b p hp_mem κ Λ hadm ℓ :=
  P.spatialEstimateOfFn_nonneg T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem spatialEstimateOf_eq_norm_sub
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.spatialEstimateOf T_b p hp_mem κ Λ hadm ℓ =
      ‖P.scSolutionOf (uniformRefine T_b) p hp_mem κ Λ hadm ℓ -
        P.scSolutionOf T_b p hp_mem κ Λ hadm ℓ‖ :=
  P.spatialEstimateOfFn_eq_norm_sub T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ

/-- Primal spatial error estimate `\mu_\bullet[u]`. -/
def spatialEstimate (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    ℝ :=
  P.spatialEstimateOf T_b p hp_mem κ Λ hadm P.F
theorem spatialEstimate_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.spatialEstimate T_b p hp_mem κ Λ hadm = P.spatialEstimateOf T_b p hp_mem κ Λ hadm P.F := by
  rfl
theorem spatialEstimate_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    0 ≤ P.spatialEstimate T_b p hp_mem κ Λ hadm :=
  P.spatialEstimateOf_nonneg T_b p hp_mem κ Λ hadm P.F
theorem spatialEstimate_eq_norm_sub
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.spatialEstimate T_b p hp_mem κ Λ hadm =
      ‖P.scSolution (uniformRefine T_b) p hp_mem κ Λ hadm -
        P.scSolution T_b p hp_mem κ Λ hadm‖ := by
  rw [spatialEstimate_def, P.spatialEstimateOf_eq_norm_sub,
    P.scSolution_eq_scSolutionOf (uniformRefine T_b) p hp_mem κ Λ hadm,
    P.scSolution_eq_scSolutionOf T_b p hp_mem κ Λ hadm]

/-- Parametric residual interpolant `\sum_{\bar{y}' \in \widehat{Y}_\bullet \setminus Y_\bullet}
(w_{\bullet\bar{y}'} - w_\bullet^{SC}(\cdot, \bar{y}')) \widehat{L}_{\bullet\bar{y}'}`. -/
def paramResidualContOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    C(ParamDomain M, DirichletH10 D) :=
  ⟨fun y ↦ ∑ ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) \
        sparseGridOnCube p hp_mem κ Λ,
      lagrangeBasisCont p κ (Λ ∪ reducedMargin Λ) ybar' y •
        ((if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
          (P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
            (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) else 0) -
          P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)
            rhs ybar'), by fun_prop⟩
theorem paramResidualContOfFn_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      ⟨fun y ↦ ∑ ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) \
            sparseGridOnCube p hp_mem κ Λ,
          lagrangeBasisCont p κ (Λ ∪ reducedMargin Λ) ybar' y •
            ((if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
              (P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
                (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) else 0) -
              P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)
                rhs ybar'), by fun_prop⟩ := by rfl
theorem paramResidualContOfFn_eq_sub (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      P.scSolutionContOfFn T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs -
        P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs := by
  let vals : ParamDomain M → DirichletH10 D := fun y ↦
    if hy : y ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
      (P.samplewiseGalerkinOf T_b y (hadm_hat y hy) (rhs y (hadm_hat y hy)) : DirichletH10 D)
    else 0
  have hcoarse : P.scSolutionContOfFn T_b p hp_mem κ Λ
      (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs = scInterpCont p hp_mem κ Λ vals := by
    refine ContinuousMap.ext fun z ↦ ?_
    rw [scSolutionContOfFn_def, scInterpCont_apply, scInterpCont_apply]
    refine Finset.sum_congr rfl fun ybar hybar ↦ ?_
    have hy_hat := sparseGridOnCube_mono p hp_mem κ
      (Finset.subset_union_left (s₂ := reducedMargin Λ)) hybar
    simp [vals, hybar, hy_hat]
  refine ContinuousMap.ext fun y ↦ ?_
  rw [paramResidualContOfFn_def, ContinuousMap.coe_mk, ContinuousMap.sub_apply, hcoarse,
    scSolutionContOfFn_def]
  exact (scInterpCont_sub_of_subset hp_mem hp_inj κ Finset.subset_union_left vals y).symm

/-- Parametric error estimate `\tau_\bullet[w]` (`\eqref{eq:param:estimate}`) for sample-dependent
functionals `rhs`, fixed `\ell`, and primal `P.F`. -/
def paramEstimateOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) : ℝ :=
  ‖(continuousMap_memLp (π := paramMeasure P.π_m)
      (P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs) 2).toLp _‖
theorem paramEstimateOfFn_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      ‖(continuousMap_memLp (π := paramMeasure P.π_m)
          (P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs) 2).toLp _‖ := by rfl
theorem paramEstimateOfFn_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs := norm_nonneg _
theorem paramEstimateOfFn_eq_norm_sub (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      ‖P.scSolutionOfFn T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs -
        P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs‖ := by
  rw [paramEstimateOfFn_def]
  change ‖contToLp (paramMeasure P.π_m)
      (P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs)‖ = _
  rw [P.paramResidualContOfFn_eq_sub T_b p hp_mem κ Λ hp_inj hadm_hat rhs, contToLp_sub,
    P.scSolutionOfFn_eq_contToLp T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs,
    P.scSolutionOfFn_eq_contToLp T_b p hp_mem κ Λ _ rhs]

/-- Parametric error estimate `\tau_\bullet[w]` for fixed functional `\ell`. -/
def paramEstimateOf
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) : ℝ :=
  P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
theorem paramEstimateOf_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat ℓ =
      P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ := by rfl
theorem paramEstimateOf_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat ℓ :=
  P.paramEstimateOfFn_nonneg T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
theorem paramEstimateOf_eq_norm_sub (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat ℓ =
      ‖P.scSolutionOf T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat ℓ -
        P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ‖ :=
  P.paramEstimateOfFn_eq_norm_sub T_b p hp_mem κ Λ hp_inj hadm_hat fun _ _ ↦ ℓ

/-- Primal parametric error estimate `\tau_\bullet[u]`. -/
def paramEstimate
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) : ℝ :=
  P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat P.F
theorem paramEstimate_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.paramEstimate T_b p hp_mem κ Λ hadm_hat =
      P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat P.F := by rfl
theorem paramEstimate_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    0 ≤ P.paramEstimate T_b p hp_mem κ Λ hadm_hat :=
  P.paramEstimateOf_nonneg T_b p hp_mem κ Λ hadm_hat P.F
theorem paramEstimate_eq_norm_sub (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.paramEstimate T_b p hp_mem κ Λ hadm_hat =
      ‖P.scSolution T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat -
        P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)‖ := by
  rw [paramEstimate_def, P.paramEstimateOf_eq_norm_sub T_b p hp_mem κ Λ hp_inj hadm_hat P.F,
    P.scSolution_eq_scSolutionOf T_b p hp_mem κ (Λ ∪ reducedMargin Λ) _,
    P.scSolution_eq_scSolutionOf T_b p hp_mem κ Λ _]

/-- Triangle splitting `‖ŵ_•^{SC} - w_•^{SC}‖ ≤ μ_•[w] + τ_•[w]` and saturation reliability
`\eqref{eq:error:estimate}` in sample-dependent functional, fixed functional, and primal forms. -/
theorem norm_enhancedSCSolutionOfFn_sub_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    ‖P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs -
        P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs‖ ≤
      P.spatialEstimateOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs +
        P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs := by
  have hsplit :
      P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs -
          P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs =
        (P.scSolutionOfFn (uniformRefine T_b) p hp_mem κ Λ
            (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs -
          P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs) +
        (P.scSolutionOfFn T_b p hp_mem κ (Λ ∪ reducedMargin Λ) hadm_hat rhs -
          P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs) := by
    rw [P.enhancedSCSolutionOfFn_eq]; abel
  rw [hsplit, P.spatialEstimateOfFn_eq_norm_sub T_b p hp_mem κ Λ _ rhs,
    P.paramEstimateOfFn_eq_norm_sub T_b p hp_mem κ Λ hp_inj hadm_hat rhs]
  exact norm_add_le _ _
theorem norm_enhancedSCSolutionOf_sub_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    ‖P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat ℓ -
        P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ‖ ≤
      P.spatialEstimateOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ +
        P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat ℓ :=
  P.norm_enhancedSCSolutionOfFn_sub_le T_b p hp_mem κ Λ hp_inj hadm_hat fun _ _ ↦ ℓ
theorem norm_enhancedSCSolution_sub_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    ‖P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat -
        P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)‖ ≤
      P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
        P.paramEstimate T_b p hp_mem κ Λ hadm_hat := by
  rw [enhancedSCSolution_def, P.scSolution_eq_scSolutionOf T_b p hp_mem κ Λ _,
    spatialEstimate_def, paramEstimate_def]
  exact P.norm_enhancedSCSolutionOf_sub_le T_b p hp_mem κ Λ hp_inj hadm_hat P.F

theorem norm_sub_scSolutionOfFn_le_enhanced
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    {w : CombinedSpace D (paramMeasure P.π_m)} {qSat : ℝ}
    (hsat : SatisfiesSaturation w
      (P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs)
      (P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs) qSat) :
    ‖w - P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs‖ ≤
      (1 - qSat)⁻¹ * ‖P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs -
        P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs‖ :=
  norm_sub_le_of_satisfiesSaturation hsat
theorem norm_sub_scSolutionOfFn_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    {w : CombinedSpace D (paramMeasure P.π_m)} {qSat : ℝ}
    (hsat : SatisfiesSaturation w
      (P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs)
      (P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat rhs) qSat) :
    ‖w - P.scSolutionOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs‖ ≤
      (1 - qSat)⁻¹ *
        (P.spatialEstimateOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs +
          P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs) :=
  (P.norm_sub_scSolutionOfFn_le_enhanced T_b p hp_mem κ Λ hadm_hat rhs hsat).trans
    (mul_le_mul_of_nonneg_left
      (P.norm_enhancedSCSolutionOfFn_sub_le T_b p hp_mem κ Λ hp_inj hadm_hat rhs)
      (inv_nonneg.mpr (sub_pos.mpr hsat.2.1).le))
theorem norm_sub_scSolutionOf_le_enhanced
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) {w : CombinedSpace D (paramMeasure P.π_m)} {qSat : ℝ}
    (hsat : SatisfiesSaturation w
      (P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ)
      (P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat ℓ) qSat) :
    ‖w - P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ‖ ≤
      (1 - qSat)⁻¹ * ‖P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat ℓ -
        P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ‖ :=
  norm_sub_le_of_satisfiesSaturation hsat
theorem norm_sub_scSolutionOf_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) {w : CombinedSpace D (paramMeasure P.π_m)} {qSat : ℝ}
    (hsat : SatisfiesSaturation w
      (P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ)
      (P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat ℓ) qSat) :
    ‖w - P.scSolutionOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ‖ ≤
      (1 - qSat)⁻¹ *
        (P.spatialEstimateOf T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) ℓ +
          P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat ℓ) :=
  P.norm_sub_scSolutionOfFn_le T_b p hp_mem κ Λ hp_inj hadm_hat (fun _ _ ↦ ℓ) hsat
theorem norm_sub_scSolution_le_enhanced
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) {w : CombinedSpace D (paramMeasure P.π_m)} {qSat : ℝ}
    (hsat : SatisfiesSaturation w
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) qSat) :
    ‖w - P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)‖ ≤
      (1 - qSat)⁻¹ * ‖P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat -
        P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)‖ :=
  norm_sub_le_of_satisfiesSaturation hsat
theorem norm_sub_scSolution_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) {w : CombinedSpace D (paramMeasure P.π_m)} {qSat : ℝ}
    (hsat : SatisfiesSaturation w
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) qSat) :
    ‖w - P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)‖ ≤
      (1 - qSat)⁻¹ *
        (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat) := by
  rw [P.scSolution_eq_scSolutionOf T_b p hp_mem κ Λ _] at hsat ⊢
  exact P.norm_sub_scSolutionOf_le T_b p hp_mem κ Λ hp_inj hadm_hat P.F hsat

end FunctionalSolutionsAndEstimates

/-! ### 4. Parametric Error Indicators and Cumulative Indicator Bounds (`\eqref{eq:err:indicators}`)
-/

section ParametricAndCumulativeIndicators

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D)
  (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

/-- Local parametric error indicator `\widetilde{\tau}_{\bullet\nu}` (`\eqref{eq:param:indicator}`)
for sample-dependent functionals `rhs`, fixed `\ell`, and primal `P.F`. -/
def paramIndicatorOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    (ν : Fin M → ℕ) : ℝ :=
  ∑ ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ {ν}) \ sparseGridOnCube p hp_mem κ Λ,
    if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
      ‖(P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
            (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) -
          P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)
            rhs ybar'‖ *
        ‖lagrangeBasisLp (paramMeasure P.π_m) p κ (Λ ∪ reducedMargin Λ) ybar'‖ else 0
theorem paramIndicatorOfFn_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    (ν : Fin M → ℕ) :
    P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs ν =
      ∑ ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ {ν}) \ sparseGridOnCube p hp_mem κ Λ,
        if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
          ‖(P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
                (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) -
              P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)
                rhs ybar'‖ *
            ‖lagrangeBasisLp (paramMeasure P.π_m) p κ (Λ ∪ reducedMargin Λ) ybar'‖ else 0 := by rfl
theorem paramIndicatorOfFn_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D))
    (ν : Fin M → ℕ) : 0 ≤ P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs ν :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Local parametric error indicator `\widetilde{\tau}_{\bullet\nu}[w]` for fixed `\ell`. -/
def paramIndicatorOf
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) (ν : Fin M → ℕ) : ℝ :=
  P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (fun _ _ ↦ ℓ) ν
theorem paramIndicatorOf_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) (ν : Fin M → ℕ) :
    P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat ℓ ν =
      P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (fun _ _ ↦ ℓ) ν := by rfl
theorem paramIndicatorOf_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) (ν : Fin M → ℕ) :
    0 ≤ P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat ℓ ν :=
  P.paramIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm_hat (fun _ _ ↦ ℓ) ν
/-- Primal local parametric error indicator `\widetilde{\tau}_{\bullet\nu}`. -/
def paramIndicator
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ν : Fin M → ℕ) : ℝ :=
  P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat P.F ν
theorem paramIndicator_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ν : Fin M → ℕ) :
    P.paramIndicator T_b p hp_mem κ Λ hadm_hat ν =
      P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat P.F ν := by rfl
theorem paramIndicator_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ν : Fin M → ℕ) :
    0 ≤ P.paramIndicator T_b p hp_mem κ Λ hadm_hat ν :=
  P.paramIndicatorOf_nonneg T_b p hp_mem κ Λ hadm_hat P.F ν
/-- Cumulative spatial error indicator `\bar{\mu}_\bullet` (`\eqref{eq:err:indicators}`) for
sample-dependent functionals `rhs`. -/
def cumulSpatialIndicatorOfFn
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) : ℝ :=
  ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
    if hy : ybar ∈ sparseGridOnCube p hp_mem κ Λ then
      P.spatialIndicatorOf T_b ybar (hadm ybar hy) (rhs ybar (hadm ybar hy))
          (P.samplewiseGalerkinOf T_b ybar (hadm ybar hy) (rhs ybar (hadm ybar hy))) *
        ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar‖ else 0
theorem cumulSpatialIndicatorOfFn_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs =
      ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ,
        if hy : ybar ∈ sparseGridOnCube p hp_mem κ Λ then
          P.spatialIndicatorOf T_b ybar (hadm ybar hy) (rhs ybar (hadm ybar hy))
              (P.samplewiseGalerkinOf T_b ybar (hadm ybar hy) (rhs ybar (hadm ybar hy))) *
            ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar‖ else 0 := by rfl
theorem cumulSpatialIndicatorOfFn_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs :=
  Finset.sum_nonneg fun _ hy ↦ by
    simp only [hy, ↓reduceDIte]
    exact mul_nonneg (P.spatialIndicatorOf_nonneg T_b _ (hadm _ hy) _ _) (norm_nonneg _)
/-- Cumulative spatial error indicator `\bar{\mu}_\bullet[w]` for fixed `\ell`. -/
def cumulSpatialIndicatorOf
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) : ℝ :=
  P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem cumulSpatialIndicatorOf_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm ℓ =
      P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ := by rfl
theorem cumulSpatialIndicatorOf_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm ℓ :=
  P.cumulSpatialIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
/-- Primal cumulative spatial error indicator `\bar{\mu}_\bullet[u]`. -/
def cumulSpatialIndicator
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) : ℝ :=
  P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm P.F
theorem cumulSpatialIndicator_def
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm =
      P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm P.F := by rfl
theorem cumulSpatialIndicator_nonneg
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    0 ≤ P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm :=
  P.cumulSpatialIndicatorOf_nonneg T_b p hp_mem κ Λ hadm P.F
theorem cumulSpatialIndicator_eq_sum
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm =
      ∑ ybar ∈ (sparseGridOnCube p hp_mem κ Λ).attach,
        P.spatialIndicator T_b ybar.1 (hadm ybar.1 ybar.2) *
          ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar.1‖ := by
  rw [cumulSpatialIndicator_def, cumulSpatialIndicatorOf_def, cumulSpatialIndicatorOfFn_def,
    ← Finset.sum_attach (sparseGridOnCube p hp_mem κ Λ)]
  refine Finset.sum_congr rfl fun ybar _ ↦ ?_
  simp only [ybar.2, ↓reduceDIte, spatialIndicator_def,
    P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
/-- Cumulative parametric error indicator `\bar{\tau}_\bullet` (`\eqref{eq:err:indicators}`) for
sample-dependent functionals `rhs`. -/
def cumulParamIndicatorOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) : ℝ :=
  ∑ ν ∈ reducedMargin Λ, P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs ν
theorem cumulParamIndicatorOfFn_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      ∑ ν ∈ reducedMargin Λ, P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs ν := by rfl
theorem cumulParamIndicatorOfFn_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs :=
  Finset.sum_nonneg fun ν _ ↦ P.paramIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm_hat rhs ν
/-- Cumulative parametric error indicator `\bar{\tau}_\bullet[w]` for fixed `\ell`. -/
def cumulParamIndicatorOf
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) : ℝ :=
  P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
theorem cumulParamIndicatorOf_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat ℓ =
      P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ := by rfl
theorem cumulParamIndicatorOf_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    0 ≤ P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat ℓ :=
  P.cumulParamIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
/-- Primal cumulative parametric error indicator `\bar{\tau}_\bullet[u]`. -/
def cumulParamIndicator
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) : ℝ :=
  P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat P.F
theorem cumulParamIndicator_def
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat =
      P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat P.F := by rfl
theorem cumulParamIndicator_nonneg
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    0 ≤ P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat :=
  P.cumulParamIndicatorOf_nonneg T_b p hp_mem κ Λ hadm_hat P.F

/-- First inequality of `\eqref{eq:err:indicators}`:
`\mu_\bullet[w] \le (\mathrm{twoLevelMeshConst}(T_b) / a_{\min})\,\bar{\mu}_\bullet[w]`. -/
theorem spatialEstimateOfFn_le_cumulSpatialIndicatorOfFn
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs ≤
      (twoLevelMeshConst T_b / P.aMin) * P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm rhs := by
  let term : ParamDomain M → C(ParamDomain M, DirichletH10 D) := fun ybar ↦
    ⟨fun y ↦ lagrangeBasisCont p κ Λ ybar y •
      (if hy : ybar ∈ sparseGridOnCube p hp_mem κ Λ then
        (P.enhancedSamplewiseGalerkinOf T_b ybar (hadm ybar hy)
            (rhs ybar (hadm ybar hy)) : DirichletH10 D) -
          (P.samplewiseGalerkinOf T_b ybar (hadm ybar hy)
            (rhs ybar (hadm ybar hy)) : DirichletH10 D) else 0), by fun_prop⟩
  have hsum_cont : P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs =
      ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ, term ybar := by
    refine ContinuousMap.ext fun y ↦ ?_
    simp [spatialResidualContOfFn_def, scInterpCont_apply, term]
  have hnorm_sum : P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm rhs ≤
      ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ, ‖contToLp (paramMeasure P.π_m) (term ybar)‖ := by
    rw [spatialEstimateOfFn_def]
    change ‖contToLp (paramMeasure P.π_m) (P.spatialResidualContOfFn T_b p hp_mem κ Λ hadm rhs)‖ ≤ _
    rw [hsum_cont, contToLp_sum]; exact norm_sum_le _ _
  refine hnorm_sum.trans ?_; rw [cumulSpatialIndicatorOfFn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun ybar hybar ↦ ?_
  have hterm_norm : ‖contToLp (paramMeasure P.π_m) (term ybar)‖ =
      ‖(P.enhancedSamplewiseGalerkinOf T_b ybar (hadm ybar hybar)
            (rhs ybar (hadm ybar hybar)) : DirichletH10 D) -
          (P.samplewiseGalerkinOf T_b ybar (hadm ybar hybar)
            (rhs ybar (hadm ybar hybar)) : DirichletH10 D)‖ *
        ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar‖ := by
    have h1 := norm_smul_contToLp (paramMeasure P.π_m) (lagrangeBasisCont p κ Λ ybar)
      (if hy : ybar ∈ sparseGridOnCube p hp_mem κ Λ then
        (P.enhancedSamplewiseGalerkinOf T_b ybar (hadm ybar hy)
            (rhs ybar (hadm ybar hy)) : DirichletH10 D) -
          (P.samplewiseGalerkinOf T_b ybar (hadm ybar hy)
            (rhs ybar (hadm ybar hy)) : DirichletH10 D) else 0)
    simp only [hybar, ↓reduceDIte] at h1
    simpa only [term, lagrangeBasisLp_eq_contToLp, hybar, ↓reduceDIte] using h1
  rw [hterm_norm]; simp only [hybar, ↓reduceDIte]
  have htwo := P.norm_enhanced_sub_samplewiseGalerkinOf_le T_b ybar (hadm ybar hybar)
    (rhs ybar (hadm ybar hybar))
  rw [← twoLevelMeshConst_def T_b] at htwo
  calc _ ≤ ((twoLevelMeshConst T_b / P.aMin) * P.spatialIndicatorOf T_b ybar (hadm ybar hybar)
          (rhs ybar (hadm ybar hybar))
          (P.samplewiseGalerkinOf T_b ybar (hadm ybar hybar) (rhs ybar (hadm ybar hybar)))) *
          ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar‖ :=
        mul_le_mul_of_nonneg_right htwo (norm_nonneg _)
    _ = _ := by ring
theorem spatialEstimateOf_le_cumulSpatialIndicatorOf
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.spatialEstimateOf T_b p hp_mem κ Λ hadm ℓ ≤
      (twoLevelMeshConst T_b / P.aMin) * P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm ℓ :=
  P.spatialEstimateOfFn_le_cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm fun _ _ ↦ ℓ
theorem spatialEstimate_le_cumulSpatialIndicator
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.spatialEstimate T_b p hp_mem κ Λ hadm ≤
      (twoLevelMeshConst T_b / P.aMin) * P.cumulSpatialIndicator T_b p hp_mem κ Λ hadm :=
  P.spatialEstimateOf_le_cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm P.F

/-- Second inequality of `\eqref{eq:err:indicators}`: `\tau_\bullet[w] \le \bar{\tau}_\bullet[w]`.
-/
theorem paramEstimateOfFn_le_cumulParamIndicatorOfFn
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar)
    (rhs : ∀ y : ParamDomain M, P.IsSampleAdmissible y → StrongDual ℝ (DirichletH10 D)) :
    P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs ≤
      P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat rhs := by
  let S_diff := sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) \ sparseGridOnCube p hp_mem κ Λ
  let g : ParamDomain M → ℝ := fun ybar' ↦
    if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
      ‖(P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
            (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) -
          P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)
            rhs ybar'‖ *
        ‖lagrangeBasisLp (paramMeasure P.π_m) p κ (Λ ∪ reducedMargin Λ) ybar'‖ else 0
  let term : ParamDomain M → C(ParamDomain M, DirichletH10 D) := fun ybar' ↦
    ⟨fun y ↦ lagrangeBasisCont p κ (Λ ∪ reducedMargin Λ) ybar' y •
      ((if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
        (P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
            (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) else 0) -
        P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat)
          rhs ybar'), by fun_prop⟩
  have hsum_cont : P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs =
      ∑ ybar' ∈ S_diff, term ybar' := by
    refine ContinuousMap.ext fun y ↦ ?_
    simp [paramResidualContOfFn_def, S_diff, term]
  have hnorm_sum :
      P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat rhs ≤ ∑ ybar' ∈ S_diff, g ybar' := by
    rw [paramEstimateOfFn_def]
    change ‖contToLp (paramMeasure P.π_m)
        (P.paramResidualContOfFn T_b p hp_mem κ Λ hadm_hat rhs)‖ ≤ _
    rw [hsum_cont, contToLp_sum (paramMeasure P.π_m) S_diff term]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ybar' hybar' ↦ le_of_eq ?_)
    have hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) :=
      (Finset.mem_sdiff.mp hybar').1
    have h1 := norm_smul_contToLp (paramMeasure P.π_m)
      (lagrangeBasisCont p κ (Λ ∪ reducedMargin Λ) ybar')
      ((if hy' : ybar' ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ) then
        (P.samplewiseGalerkinOf T_b ybar' (hadm_hat ybar' hy')
            (rhs ybar' (hadm_hat ybar' hy')) : DirichletH10 D) else 0) -
        P.scSolutionContOfFn T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) rhs ybar')
    simp only [hy', ↓reduceDIte] at h1
    simpa only [term, g, hy', ↓reduceDIte, lagrangeBasisLp_eq_contToLp] using h1
  refine hnorm_sum.trans ?_
  rw [show S_diff = (reducedMargin Λ).biUnion fun ν ↦
      sparseGridOnCube p hp_mem κ (Λ ∪ {ν}) \ sparseGridOnCube p hp_mem κ Λ from
      sparseGridOnCube_union_reducedMargin_sdiff_eq_biUnion p hp_mem κ Λ,
    cumulParamIndicatorOfFn_def]
  exact sum_biUnion_le_of_nonneg (reducedMargin Λ)
    (fun ν ↦ sparseGridOnCube p hp_mem κ (Λ ∪ {ν}) \ sparseGridOnCube p hp_mem κ Λ)
    fun _ ↦ by dsimp only [g]; split_ifs <;> positivity
theorem paramEstimateOf_le_cumulParamIndicatorOf
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) (ℓ : StrongDual ℝ (DirichletH10 D)) :
    P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat ℓ ≤
      P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat ℓ :=
  P.paramEstimateOfFn_le_cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat fun _ _ ↦ ℓ
theorem paramEstimate_le_cumulParamIndicator
    (hadm_hat : ∀ ybar ∈ sparseGridOnCube p hp_mem κ (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar) :
    P.paramEstimate T_b p hp_mem κ Λ hadm_hat ≤
      P.cumulParamIndicator T_b p hp_mem κ Λ hadm_hat :=
  P.paramEstimateOf_le_cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat P.F

end ParametricAndCumulativeIndicators

end ParamEllipticProblem

/-! ### 5. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness on `(0, 1)^2` (`M = 2`): there exist a nonconstant affine
`ParamEllipticProblem`, conforming mesh `T_b`, nonzero target `w`, and `qSat = 1 / 2` jointly
satisfying admissibility, injectivity, `SatisfiesSaturation`, strict positivity of the error, and
both `\eqref{eq:error:estimate}` and `\eqref{eq:err:indicators}`. -/
theorem exists_nontrivial_saturation_and_errorEstimate :
    ∃ (_ : Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)))
      (P : ParamEllipticProblem unitSquareOpens 2)
      (T_b : SimplicialMesh2D unitSquareOpens)
      (hadm_hat : ∀ ybar ∈ sparseGridOnCube (fun _ ↦ ccDoubleSeq)
          (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount ({unitMultiIndex 2} ∪
            reducedMargin {unitMultiIndex 2}), P.IsSampleAdmissible ybar)
      (w : CombinedSpace unitSquareOpens (paramMeasure P.π_m)),
      let Λ := ({unitMultiIndex 2} : Finset (Fin 2 → ℕ))
      let hadm := P.restrictAdm (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
        ccNodeCount Λ hadm_hat
      let w_sc := P.scSolution T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
        ccNodeCount Λ hadm
      let w_hat := P.enhancedSCSolution T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
        ccNodeCount Λ hadm_hat
      0 < ‖w - w_sc‖ ∧
        SatisfiesSaturation w w_sc w_hat (1 / 2) ∧
        ‖w - w_sc‖ ≤ 2 * (P.spatialEstimate T_b (fun _ ↦ ccDoubleSeq)
            (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm +
          P.paramEstimate T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
            ccNodeCount Λ hadm_hat) ∧
        P.spatialEstimate T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
            ccNodeCount Λ hadm ≤
          (twoLevelMeshConst T_b / P.aMin) * P.cumulSpatialIndicator T_b (fun _ ↦ ccDoubleSeq)
            (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm ∧
        P.paramEstimate T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
            ccNodeCount Λ hadm_hat ≤
          P.cumulParamIndicator T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
            ccNodeCount Λ hadm_hat := by
  classical
  have hbd_fact : Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)) := ⟨by
    rw [isBounded_iff_subset_ball (0 : Euc2)]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [unitSquareOpens_coe] at hx
    change x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1 at hx
    rw [mem_ball_zero_iff]; refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]⟩
  let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  let i1 : Fin 2 := ⟨1, by norm_num⟩
  let ξ₀ : Euc2 := (FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two i1 i1).points 0
  have hξ₀_V : ξ₀ ∈ T_b.vertices :=
    T_b.mem_vertices_iff.mpr ⟨_, (uniformSquareInitialMesh_mesh 2 Nat.zero_lt_two).symm ▸
      FiniteElement.TaylorHood.lowerTri_mem_uniformTriMesh (N := 2) Nat.zero_lt_two i1 i1,
      mem_triVertices_iff.mpr ⟨0, rfl⟩⟩
  have hξ₀_0 : ξ₀.ofLp 0 = 1 / 2 := by
    change (FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two i1 i1).points 0 0 = 1 / 2
    rw [FiniteElement.TaylorHood.lowerTri_points_zero, FiniteElement.TaylorHood.gridPoint_zero]
    norm_num
  have hξ₀_1 : ξ₀.ofLp 1 = 1 / 2 := by
    change (FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two i1 i1).points 0 1 = 1 / 2
    rw [FiniteElement.TaylorHood.lowerTri_points_zero, FiniteElement.TaylorHood.gridPoint_one]
    norm_num
  have hξ₀_D : ξ₀ ∈ (unitSquareOpens : Set Euc2) := by
    rw [unitSquareOpens_coe, FiniteElement.TaylorHood.mem_unitSquareOpen_iff]
    rw [show ξ₀ 0 = ξ₀.ofLp 0 from rfl, show ξ₀ 1 = ξ₀.ofLp 1 from rfl, hξ₀_0, hξ₀_1]
    norm_num
  have hξ₀_int : ξ₀ ∈ T_b.interiorVertices := (SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr
    ⟨hξ₀_V, fun hfr ↦ hfr.2 (unitSquareOpens.isOpen.interior_eq.symm ▸ hξ₀_D)⟩
  let φ₀ : DirichletH10 unitSquareOpens := hatBasis T_b ⟨ξ₀, hξ₀_int⟩
  have hφ₀_mem : φ₀ ∈ feSpace T_b := Submodule.subset_span ⟨⟨ξ₀, hξ₀_int⟩, rfl⟩
  have hφ₀_pos : 0 < ‖φ₀‖ := norm_hatBasis_pos T_b ⟨ξ₀, hξ₀_int⟩
  let p0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let p1 : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let p2 : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let π0 : Measure (Set.Icc (-1 : ℝ) 1) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac p0 +
      (2 : ℝ≥0∞)⁻¹ • ((2 : ℝ≥0∞)⁻¹ • Measure.dirac p1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac p2)
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hπ0 : IsProbabilityMeasure π0 := ⟨by
    simp only [π0, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, hhalf]⟩
  let π_m : Fin 2 → Measure (Set.Icc (-1 : ℝ) 1) := fun _ ↦ π0
  let a : Euc2 → ParamDomain 2 → ℝ := fun _ y ↦ 2 + (1 / 2 : ℝ) * (y 0 : ℝ)
  let P : ParamEllipticProblem unitSquareOpens 2 :=
    { π_m := π_m, instProb := fun _ ↦ hπ0, a := a,
      a_measurable := (by fun_prop : Continuous (Function.uncurry a)).aestronglyMeasurable,
      aMin := 1, aMax := 3, aMin_pos := zero_lt_one, aMin_le_aMax := by norm_num,
      a_bounds_ae := Eventually.of_forall fun y ↦ Eventually.of_forall fun _ ↦ by
        dsimp only [a]; exact ⟨by linarith [(y 0).2.1], by linarith [(y 0).2.2]⟩,
      F := InnerProductSpace.toDual ℝ (DirichletH10 unitSquareOpens) φ₀ }
  let Λ : Finset (Fin 2 → ℕ) := {unitMultiIndex 2}
  have hν_le : ∀ ν ∈ Λ ∪ reducedMargin Λ, ∀ m, ν m ≤ 2 := fun ν hν m ↦ by
    rcases Finset.mem_union.mp hν with hνΛ | hνR
    · rw [Finset.mem_singleton.mp hνΛ, unitMultiIndex_apply]; omega
    · obtain ⟨m₀, _, hm₀⟩ := ((mem_margin_iff (fun μ hμ k ↦ by
          rw [Finset.mem_singleton.mp hμ, unitMultiIndex_apply])).mp
        (reducedMargin_subset_margin Λ hνR)).2.2
      rw [Finset.mem_singleton] at hm₀
      have heq := congr_fun hm₀ m; rw [unitMultiIndex_apply] at heq
      by_cases h : m = m₀ <;> [subst h; skip] <;> simp_all
  have hπ_pt_pos : ∀ y : ParamDomain 2, (∀ m, y m = p0 ∨ y m = p1 ∨ y m = p2) →
      0 < paramMeasure P.π_m {y} := fun y hcoord_mem ↦ by
    have hi2 : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
    have hq_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := ENNReal.mul_pos hi2.ne' hi2.ne'
    have hπ_pos : ∀ m, 0 < π0 {y m} := fun m ↦ by
      have hdirac : ∀ p : Set.Icc (-1 : ℝ) 1, Measure.dirac p {p} = 1 := fun p ↦ by
        rw [Measure.dirac_apply' _ (MeasurableSet.singleton _), Set.indicator_of_mem rfl,
          Pi.one_apply]
      rcases hcoord_mem m with h | h | h <;> rw [h] <;>
        simp only [π0, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul]
      · exact lt_of_lt_of_le (by rw [hdirac, mul_one]; exact hi2) le_self_add
      · calc (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := hq_pos
          _ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * Measure.dirac p1 {p1}) := by rw [hdirac, mul_one]
          _ ≤ _ := le_add_self.trans' (mul_le_mul_of_nonneg_left le_self_add zero_le)
      · calc (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := hq_pos
          _ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * Measure.dirac p2 {p2}) := by rw [hdirac, mul_one]
          _ ≤ _ := le_add_self.trans' (mul_le_mul_of_nonneg_left le_add_self zero_le)
    rw [paramMeasure_def, Measure.pi_singleton]
    exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ (hπ_pos m).ne') |> pos_iff_ne_zero.mpr
  have hadm_hat : ∀ ybar ∈ sparseGridOnCube (fun _ ↦ ccDoubleSeq)
      (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount (Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar := fun y hy ↦ by
    obtain ⟨ν, hν, hcoord⟩ := mem_sparseGridOnCube_iff.mp hy
    have hcoord_mem : ∀ m, y m = p0 ∨ y m = p1 ∨ y m = p2 := fun m ↦ by
      obtain ⟨j, hj, hjeq⟩ := hcoord m
      have hcc_le : ccNodeCount (ν m) ≤ 3 := by
        have hle := ((isNodeCountFun_iff ccNodeCount).mp isNodeCountFun_ccNodeCount).1.monotone
          (hν_le ν hν m)
        rwa [ccNodeCount_of_two_le le_rfl] at hle
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact Or.inl (Subtype.ext (hjeq.symm.trans ccDoubleSeq_zero))
      · exact Or.inr (Or.inl (Subtype.ext (hjeq.symm.trans ccDoubleSeq_one)))
      · exact Or.inr (Or.inr (Subtype.ext (hjeq.symm.trans ccDoubleSeq_two)))
    by_contra hnot
    exact (hπ_pt_pos y hcoord_mem).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hnot)
      (ae_iff.mp P.ae_isSampleAdmissible))
  let hadm := P.restrictAdm (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
    ccNodeCount Λ hadm_hat
  let w_sc := P.scSolution T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
    ccNodeCount Λ hadm
  let w_hat := P.enhancedSCSolution T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
    ccNodeCount Λ hadm_hat
  have hw_ne : w_hat ≠ w_sc := by
    intro hw_eq
    let y0 : ParamDomain 2 := fun _ ↦ p0
    let y1 : ParamDomain 2 := fun m ↦ if m = 0 then p1 else p0
    have hy0_mem : y0 ∈ sparseGridOnCube (fun _ ↦ ccDoubleSeq)
        (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ :=
      mem_sparseGridOnCube_iff.mpr ⟨unitMultiIndex 2, Finset.mem_singleton_self _, fun m ↦
        ⟨0, by simp [unitMultiIndex_apply, ccNodeCount_one], ccDoubleSeq_zero⟩⟩
    have hy0_sub : sparseGridOnCube (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
        ccNodeCount Λ = {y0} := by
      have hcard := card_sparseGridOnCube_singleton_one (M := 2) (fun _ ↦ ccDoubleSeq_mem_Icc)
        (fun _ ↦ injective_ccDoubleSeq) ccNodeCount_one
      exact (Finset.card_eq_one.mp hcard).elim fun z hz ↦ by
        have hzy0 := Finset.mem_singleton.mp (hz ▸ hy0_mem); rwa [← hzy0] at hz
    have hν1_mem : ![2, 1] ∈ reducedMargin Λ := by
      rw [mem_reducedMargin_iff_of_one_le fun μ hμ k ↦ by
          rw [Finset.mem_singleton.mp hμ, unitMultiIndex_apply]]
      refine ⟨fun m ↦ by fin_cases m <;> decide,
        fun h ↦ by have := congr_fun (Finset.mem_singleton.mp h) 0; simp at this,
        ⟨0, by decide, Finset.mem_singleton.mpr (by ext i; fin_cases i <;> simp)⟩,
        fun m hm ↦ by
          fin_cases m
          · exact Finset.mem_singleton.mpr (by ext i; fin_cases i <;> simp)
          · simp at hm⟩
    have hy1_mem : y1 ∈ sparseGridOnCube (fun _ ↦ ccDoubleSeq)
        (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount (Λ ∪ reducedMargin Λ) :=
      mem_sparseGridOnCube_iff.mpr ⟨![2, 1], Finset.mem_union_right _ hν1_mem, fun m ↦ by
        fin_cases m
        · exact ⟨1, by simp [ccNodeCount_of_two_le le_rfl], by simp [y1, p1, ccDoubleSeq_one]⟩
        · exact ⟨0, by simp [ccNodeCount_one], by simp [y1, p0, ccDoubleSeq_zero]⟩⟩
    have hae_eval : ∀ {y : ParamDomain 2}, (∀ m, y m = p0 ∨ y m = p1 ∨ y m = p2) →
        P.enhancedSCSolutionCont T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
          ccNodeCount Λ hadm_hat y =
        P.scSolutionCont T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
          ccNodeCount Λ hadm y := fun {y} hcoord ↦ by
      have hae1 := P.enhancedSCSolutionOfFn_ae_eq T_b (fun _ ↦ ccDoubleSeq)
        (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm_hat (fun _ _ ↦ P.F)
      have hae2 := (P.scSolution_eq_scSolutionOf T_b (fun _ ↦ ccDoubleSeq)
        (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm) ▸
        (P.scSolutionOf_ae_eq T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
          ccNodeCount Λ hadm P.F)
      have hcont : ∀ᵐ z ∂paramMeasure P.π_m,
          P.enhancedSCSolutionCont T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
            ccNodeCount Λ hadm_hat z =
          P.scSolutionCont T_b (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
            ccNodeCount Λ hadm z := by
        filter_upwards [hae1, hae2] with z hz1 hz2
        have hbot : (w_hat : ParamDomain 2 → DirichletH10 unitSquareOpens) z =
            (w_sc : ParamDomain 2 → DirichletH10 unitSquareOpens) z := by rw [hw_eq]
        change (P.enhancedSCSolutionOfFn T_b (fun _ ↦ ccDoubleSeq)
            (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm_hat (fun _ _ ↦ P.F) z) = _ at hbot
        rw [P.enhancedSCSolutionCont_def, P.enhancedSCSolutionContOf_def, ← hz1, hbot, hz2]
        exact congrArg (fun f : C(ParamDomain 2, DirichletH10 unitSquareOpens) ↦ f z)
          (P.scSolutionCont_eq_scSolutionContOf T_b (fun _ ↦ ccDoubleSeq)
            (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm).symm
      by_contra hne
      exact (hπ_pt_pos y hcoord).ne'
        (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hcont))
    have h0_cont := hae_eval (y := y0) fun _ ↦ Or.inl rfl
    have h1_cont := hae_eval (y := y1) fun m ↦ by
      fin_cases m <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
    have hL_y0 : lagrangeBasisCont (fun _ : Fin 2 ↦ ccDoubleSeq) ccNodeCount Λ y0 = 1 := by
      have h0box : (0 : Fin 2 → ℕ) ∈ boxExpansion ccNodeCount Λ := by
        rw [boxExpansion_singleton_one ccNodeCount_one]; exact Finset.mem_singleton_self _
      have hsum := sum_lagrangeBasisCont_eq_one (fun _ ↦ ccDoubleSeq_mem_Icc)
        (fun _ ↦ injective_ccDoubleSeq) h0box
      rwa [hy0_sub, Finset.sum_singleton] at hsum
    have hsc_const : ∀ T' hadm' y,
        P.scSolutionCont T' (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
          ccNodeCount Λ hadm' y =
        (P.samplewiseGalerkin T' y0 (hadm' y0 hy0_mem) : DirichletH10 unitSquareOpens) :=
      fun T' hadm' y ↦ by
        change scInterpCont _ (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ _ y = _
        rw [scInterpCont_apply, Finset.sum_eq_single_of_mem y0 hy0_mem (fun z hz hne ↦ by
          have : z ∈ ({y0} : Finset _) := hy0_sub ▸ hz
          exact absurd (Finset.mem_singleton.mp this) hne)]
        simp [hy0_mem, hL_y0]
    have hhat0 : P.enhancedSCSolutionCont T_b (fun _ ↦ ccDoubleSeq)
        (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm_hat y0 =
        (P.enhancedSamplewiseGalerkin T_b y0 (hadm y0 hy0_mem) : DirichletH10 unitSquareOpens) := by
      rw [P.enhancedSCSolutionCont_def, P.enhancedSCSolutionContOf_def,
        P.enhancedSCSolutionContOfFn_eval_node T_b (fun _ ↦ ccDoubleSeq)
          (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ (fun _ ↦ injective_ccDoubleSeq)
          hadm_hat (fun _ _ ↦ P.F) hy0_mem,
        ← P.enhancedSamplewiseGalerkin_eq_of]
    have hfine_eq : (P.enhancedSamplewiseGalerkin T_b y0 (hadm y0 hy0_mem) :
        DirichletH10 unitSquareOpens) = P.samplewiseGalerkin T_b y0 (hadm y0 hy0_mem) := by
      rw [← hhat0, h0_cont, hsc_const]
    have hhat1 : P.enhancedSCSolutionCont T_b (fun _ ↦ ccDoubleSeq)
        (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ hadm_hat y1 =
        (P.enhancedSamplewiseGalerkin T_b y0 (hadm y0 hy0_mem) : DirichletH10 unitSquareOpens) +
          P.samplewiseGalerkin T_b y1 (hadm_hat y1 hy1_mem) -
          P.samplewiseGalerkin T_b y0 (hadm y0 hy0_mem) := by
      rw [P.enhancedSCSolutionCont_def, P.enhancedSCSolutionContOf_def,
        P.enhancedSCSolutionContOfFn_def, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ← P.scSolutionContOf_def, ← P.scSolutionContOf_def, ← P.scSolutionContOf_def,
        ← P.scSolutionCont_eq_scSolutionContOf, ← P.scSolutionCont_eq_scSolutionContOf,
        ← P.scSolutionCont_eq_scSolutionContOf,
        hsc_const (uniformRefine T_b) hadm y1, hsc_const T_b hadm y1,
        P.scSolutionCont_eval_node T_b (fun _ ↦ ccDoubleSeq_mem_Icc)
          (fun _ ↦ injective_ccDoubleSeq) ccNodeCount (Λ ∪ reducedMargin Λ) hadm_hat hy1_mem]
      rfl
    have hu_eq : (P.samplewiseGalerkin T_b y1 (hadm_hat y1 hy1_mem) :
        DirichletH10 unitSquareOpens) = P.samplewiseGalerkin T_b y0 (hadm y0 hy0_mem) := by
      have h1 := hhat1.symm.trans (h1_cont.trans (hsc_const T_b hadm y1))
      rw [hfine_eq, add_sub_cancel_left] at h1
      exact h1
    have hbilin_c : ∀ (y : ParamDomain 2) (hy : P.IsSampleAdmissible y) (c : ℝ)
        (_ : ∀ x, a x y = c) (u v : DirichletH10 unitSquareOpens),
        P.samplewiseBilin y hy u v = c * ⟪u, v⟫_ℝ := fun y hy c hc u v ↦ by
      rw [P.samplewiseBilin_apply, dirichletH10_inner_eq_integral, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      change a x y * _ = _
      rw [hc x]
    have hb0 := hbilin_c y0 (hadm y0 hy0_mem) 2 (fun _ ↦ by simp [a, y0, p0])
      (P.samplewiseGalerkin T_b y0 (hadm y0 hy0_mem)) φ₀
    have hb1 := hbilin_c y1 (hadm_hat y1 hy1_mem) (3 / 2) (fun _ ↦ by
      simp [a, y1, p1]; norm_num) (P.samplewiseGalerkin T_b y1 (hadm_hat y1 hy1_mem)) φ₀
    rw [P.samplewiseBilin_samplewiseGalerkin_eq T_b y0 (hadm y0 hy0_mem) hφ₀_mem] at hb0
    rw [P.samplewiseBilin_samplewiseGalerkin_eq T_b y1 (hadm_hat y1 hy1_mem) hφ₀_mem, hu_eq] at hb1
    have hF0 : P.F φ₀ = 0 := by linarith
    have hFpos : P.F φ₀ = ‖φ₀‖ ^ 2 := by
      change (InnerProductSpace.toDual ℝ (DirichletH10 unitSquareOpens) φ₀) φ₀ = ‖φ₀‖ ^ 2
      rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
    nlinarith [sq_pos_of_pos hφ₀_pos]
  let w : CombinedSpace unitSquareOpens (paramMeasure P.π_m) := w_hat + (w_hat - w_sc)
  have hsat : SatisfiesSaturation w w_sc w_hat (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    have h1 : w - w_hat = w_hat - w_sc := by simp only [w]; abel
    have h2 : w - w_sc = (2 : ℝ) • (w_hat - w_sc) := by simp only [w, two_smul]; abel
    have hn2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [h1, h2, norm_smul, hn2]; linarith [norm_nonneg (w_hat - w_sc)]
  have hw_pos : 0 < ‖w - w_sc‖ := by
    have h2 : w - w_sc = (2 : ℝ) • (w_hat - w_sc) := by simp only [w, two_smul]; abel
    have hn2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [h2, norm_smul, hn2]
    exact mul_pos zero_lt_two (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
  have herr := P.norm_sub_scSolution_le T_b (fun _ ↦ ccDoubleSeq)
    (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount Λ (fun _ ↦ injective_ccDoubleSeq) hadm_hat hsat
  norm_num at herr
  exact ⟨hbd_fact, P, T_b, hadm_hat, w, hw_pos, hsat, herr,
    P.spatialEstimate_le_cumulSpatialIndicator T_b _ _ ccNodeCount Λ hadm,
    P.paramEstimate_le_cumulParamIndicator T_b _ _ ccNodeCount Λ hadm_hat⟩

end NonVacuityWitness

end Papers.arxiv_2406_05028

end
