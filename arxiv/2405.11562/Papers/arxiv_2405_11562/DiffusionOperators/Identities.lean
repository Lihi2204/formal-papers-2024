module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.DiffusionOperators.Operators

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Weitzenböck, Symmetric Laplacian, and Flat-Manifold Equivalence

This module proves the differential-geometric operator identities from Section 2.2 ("Navier-Stokes
equations") of Jukka Tuomela, *On the restriction of various Laplace operators on submanifolds*
(`arXiv:2405.11562`):

* **Symmetric Laplacian identity**: `L u = Δ_B u + grad(div u) + Ri(u)`
  (`symmetricLaplacian_eq_bochnerLaplacian_add_mgradient_div_add_ricciOp`), and `A_1 u = L u` on
  divergence-free fields (`unifiedDiffusion_one_eq_symmetricLaplacian_of_divergence_eq_zero`).
* **Weitzenböck identity for vector fields**: `Δ_H u = Δ_B u - Ri(u)`
  (`hodgeLaplacianVec_eq_bochnerLaplacian_sub_ricciOp`), and `A_{-1} u = Δ_H u`
  (`unifiedDiffusion_neg_one_eq_hodgeLaplacianVec`).
* **Ricci-flat and flat manifolds**: `Δ_H = Δ_B` and `L = Δ_B` on divergence-free fields.

## Source correspondence

- `laplace.tex`, Section 2.2 (`\subsection{Navier-Stokes
  equations}`, `\label{ns}`): identities relating `Δ_B`, `Δ_H`, `L`, and `A_β`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2405_11562

section Aux

private def mkBilinCLM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V → ℝ)
    (hadd₁ : ∀ v₁ v₂ w, f (v₁ + v₂) w = f v₁ w + f v₂ w)
    (hsmul₁ : ∀ c v w, f (c • v) w = c * f v w)
    (hadd₂ : ∀ v w₁ w₂, f v (w₁ + w₂) = f v w₁ + f v w₂)
    (hsmul₂ : ∀ c v w, f v (c • w) = c * f v w) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ f v w, map_add' := hadd₂ v,
          map_smul' := fun c w ↦ by simpa [smul_eq_mul] using hsmul₂ c v w }
      map_add' := fun v₁ v₂ ↦ by ext w; exact hadd₁ v₁ v₂ w
      map_smul' := fun c v ↦ by ext w; simpa [smul_eq_mul] using hsmul₁ c v w }

@[simp]
private theorem mkBilinCLM_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → V → ℝ)
    (hadd₁ : ∀ v₁ v₂ w, f (v₁ + v₂) w = f v₁ w + f v₂ w)
    (hsmul₁ : ∀ c v w, f (c • v) w = c * f v w)
    (hadd₂ : ∀ v w₁ w₂, f v (w₁ + w₂) = f v w₁ + f v w₂)
    (hsmul₂ : ∀ c v w, f v (c • w) = c * f v w) (v w : V) :
    mkBilinCLM f hadd₁ hsmul₁ hadd₂ hsmul₂ v w = f v w := (rfl)

private theorem alternatingFormInner_one_flatForm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : (x : M) → TangentSpace I x) (x : M) (γ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace I x) 1 (flatForm I u x) γ = γ ![u x] := by
  rw [flatForm_eq_alternatingFormEquiv, alternatingFormInner_apply,
    LinearEquiv.symm_apply_apply, real_inner_comm, inner_alternatingFormEquiv_symm_ιMulti]

end Aux

section Identities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem mdifferentiableAt_cov_section {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (x : M) :
    MDiffAt (fun y ↦ (⟨y, leviCivitaConnection I M u y⟩ :
      TotalSpace (E →L[ℝ] E) fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z)) x :=
  (((((inferInstance : ContMDiffCovariantDerivative (leviCivitaConnection I M)
    ∞).contMDiff.contMDiff hu.contMDiffOn).contMDiffAt Filter.univ_mem)).mdifferentiableAt
    (by simp))

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdiffAt_tangent_inner {x : M} {σ τ : (y : M) → TangentSpace I y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ ⟪σ y, τ y⟫_ℝ) x :=
  MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
    (b := id) hσ hτ

private def covInnerBilin (u : (x : M) → TangentSpace I x) (s : ℝ) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  mkBilinCLM (fun a c ↦ ⟪leviCivitaConnection I M u y a, c⟫_ℝ +
      s * ⟪a, leviCivitaConnection I M u y c⟫_ℝ)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_right]; ring)

omit [T2Space M] in
private theorem mdiffAt_covInnerBilin {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (s : ℝ) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ covInnerBilin u s y (σ y) (τ y)) x := fun _ _ hσ hτ ↦
  (mdiffAt_tangent_inner ((mdifferentiableAt_cov_section hu x).clm_bundle_apply hσ) hτ).add
    (mdifferentiableAt_const.mul (mdiffAt_tangent_inner hσ
      ((mdifferentiableAt_cov_section hu x).clm_bundle_apply hτ)))

private theorem derivBilinearTensor_covInnerBilin {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (s : ℝ) (x : M) (v a c : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor (covInnerBilin u s) x a c v =
      ⟪(leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) u x v a, c⟫_ℝ +
        s * ⟪a, (leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) u x v c⟫_ℝ := by
  let cov := leviCivitaConnection I M
  obtain ⟨A, hA_sm, hA_val⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨C, hC_sm, hC_val⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨V, _, hV_val⟩ := exists_contMDiff_section_eq I E ∞ v
  have hA_md : MDiffAt (T% A) x := hA_sm.mdifferentiableAt (by simp)
  have hC_md : MDiffAt (T% C) x := hC_sm.mdifferentiableAt (by simp)
  rw [← hA_val, ← hC_val,
    cov.derivBilinearTensor_apply (mdiffAt_covInnerBilin hu s x) hA_md hC_md v]
  have hcovA : MDiffAt (T% (fun y ↦ cov u y (A y))) x :=
    (mdifferentiableAt_cov_section hu x).clm_bundle_apply hA_md
  have hcovC : MDiffAt (T% (fun y ↦ cov u y (C y))) x :=
    (mdifferentiableAt_cov_section hu x).clm_bundle_apply hC_md
  have hm1 := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V hcovA hC_md
  have hm2 := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V hA_md hcovC
  dsimp only at hm1 hm2; rw [hV_val] at hm1 hm2
  have heq : (fun y ↦ covInnerBilin u s y (A y) (C y)) =
      fun y ↦ ⟪cov u y (A y), C y⟫_ℝ + s * ⟪A y, cov u y (C y)⟫_ℝ := by
    funext y; simp [covInnerBilin, cov]
  have hadd := mvfderiv_fun_add (g := fun y ↦ ⟪cov u y (A y), C y⟫_ℝ)
      (g' := fun y ↦ s * ⟪A y, cov u y (C y)⟫_ℝ) (x := x)
      (mdiffAt_tangent_inner hcovA hC_md)
      (mdifferentiableAt_const.mul (mdiffAt_tangent_inner hA_md hcovC))
  have hs_eq : (fun y ↦ s * ⟪A y, cov u y (C y)⟫_ℝ) = s • fun y ↦ ⟪A y, cov u y (C y)⟫_ℝ := rfl
  rw [heq, hadd, add_apply, hs_eq, mvfderiv_const_smul_field (fun y ↦ ⟪A y, cov u y (C y)⟫_ℝ) x s,
    smul_apply, smul_eq_mul, hm1, hm2, cov.secondCovariantDerivative_apply cov hu x hA_sm v,
    cov.secondCovariantDerivative_apply cov hu x hC_sm v]
  dsimp only [cov]; simp only [covInnerBilin, mkBilinCLM_apply, inner_sub_left, inner_sub_right,
    hA_val, hC_val]; ring

private theorem mvfderiv_divergence_eq_sum {ι : Type*} [Fintype ι]
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    mvfderiv I (TauCeti.Manifold.divergence I u) x w =
      ∑ i, ⟪(leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) u x w (b i), b i⟫_ℝ := by
  have hdiv_eq : TauCeti.Manifold.divergence I u =
      fun y ↦ bilinFormTrace ((covInnerBilin u 0 y).toLinearMap₁₂) := by
    funext y; let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.Manifold.divergence_eq_sum_inner I u y by_, bilinFormTrace_eq_sum _ by_]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [covInnerBilin]
  rw [hdiv_eq, (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_bilinFormTrace
    (mdiffAt_covInnerBilin hu 0 x) b w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivBilinearTensor_covInnerBilin hu 0 x w (b i) (b i), zero_mul, add_zero]

/-- **Symmetric Laplacian identity**: for a smooth vector field `u`,
`L u = Δ_B u + grad(div u) + Ri(u)`. -/
theorem symmetricLaplacian_eq_bochnerLaplacian_add_mgradient_div_add_ricciOp
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    symmetricLaplacian I u x = bochnerLaplacian I u x +
      TauCeti.Manifold.mgradient I (TauCeti.Manifold.divergence I u) x + ricciOp I u x := by
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_symmetricLaplacian_eq_sum u x b w, inner_add_left, inner_add_left,
    bochnerLaplacian_eq_sum u x b, TauCeti.Manifold.inner_mgradient, inner_ricciOp,
    mvfderiv_divergence_eq_sum hu x b w,
    CovariantDerivative.IsMetricCompatible.ricciTensor_comm cov
      (isMetricCompatible_leviCivitaConnection (M := M) I)
      (torsion_leviCivitaConnection_eq_zero (M := M) I) x (u x) w,
    cov.ricciTensor_eq_sum_inner x b w (u x), sum_inner]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdef_eq : deformationTensor I u = covInnerBilin u 1 := by
    funext y; ext a c; simp [covInnerBilin]
  rw [hdef_eq, derivBilinearTensor_covInnerBilin hu 1 x (b i) (b i) w, one_mul]
  have h2 : cov.secondCovariantDerivative cov u x (b i) w =
      cov.secondCovariantDerivative cov u x w (b i) + cov.curvatureTensor x (b i) w (u x) :=
    sub_eq_iff_eq_add'.mp (cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov
      ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
        (torsion_leviCivitaConnection_eq_zero (M := M) I)) hu x (b i) w)
  dsimp only [cov] at h2 ⊢; rw [real_inner_comm (b i), h2, inner_add_right]; ring

/-- For a smooth divergence-free vector field, `A_1 u = Δ_B u + Ri(u) = L u`. -/
theorem unifiedDiffusion_one_eq_symmetricLaplacian_of_divergence_eq_zero
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (hdiv : ∀ y, TauCeti.Manifold.divergence I u y = 0) (x : M) :
    unifiedDiffusion I 1 u x = symmetricLaplacian I u x := by
  have hgrad : TauCeti.Manifold.mgradient I (TauCeti.Manifold.divergence I u) x = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [TauCeti.Manifold.inner_mgradient, show TauCeti.Manifold.divergence I u = 0 from funext hdiv]
    simp [mvfderiv_zero]
  rw [symmetricLaplacian_eq_bochnerLaplacian_add_mgradient_div_add_ricciOp hu x,
    hgrad, add_zero, unifiedDiffusion_def, one_smul]

/-- Exterior derivative of the flat one-form:
`d(u^♭)_x(v, w) = ⟪∇_v u, w⟫ - ⟪∇_w u, v⟫`. -/
theorem inner_mextDeriv_flatForm_eq_sub {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (x : M) (v w : TangentSpace I x) :
    mextDeriv (flatForm I u) x ![v, w] =
      ⟪leviCivitaConnection I M u x v, w⟫_ℝ - ⟪leviCivitaConnection I M u x w, v⟫_ℝ := by
  let cov := leviCivitaConnection I M
  obtain ⟨V, hV_sm, hV_val⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW_sm, hW_val⟩ := exists_contMDiff_section_eq I E ∞ w
  have hV_md : MDiffAt (T% V) x := hV_sm.mdifferentiableAt (by simp)
  have hW_md : MDiffAt (T% W) x := hW_sm.mdifferentiableAt (by simp)
  rw [← hV_val, ← hW_val]
  have hm := SmoothForm.mextDeriv_apply_one (φ := flatSmooth I hu) hV_md hW_md
  rw [coe_flatSmooth] at hm; rw [hm]
  have h1 : (fun y ↦ flatForm I u y ![W y]) = fun y ↦ ⟪u y, W y⟫_ℝ := by funext y; simp
  have h2 : (fun y ↦ flatForm I u y ![V y]) = fun y ↦ ⟪u y, V y⟫_ℝ := by funext y; simp
  have hm1 := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq
    V (hu.mdifferentiable (by simp) x) hW_md
  have hm2 := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq
    W (hu.mdifferentiable (by simp) x) hV_md
  have hbr := (cov.torsion_eq_zero_iff.mp (torsion_leviCivitaConnection_eq_zero (M := M) I))
    hV_md hW_md
  rw [h1, h2, hm1, hm2, flatForm_apply]
  change ⟪cov u x (V x), W x⟫_ℝ + ⟪u x, cov W x (V x)⟫_ℝ -
      (⟪cov u x (W x), V x⟫_ℝ + ⟪u x, cov V x (W x)⟫_ℝ) -
      ⟪u x, VectorField.mlieBracket I V W x⟫_ℝ = _
  rw [← hbr, inner_sub_right, hV_val, hW_val]; ring

private theorem alternatingFormInner_two_mextDeriv_flatForm
    {W : (x : M) → TangentSpace I x} (hW : CMDiff ∞ (T% W))
    (x : M) (γ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace I x) 2 (mextDeriv (flatForm I W) x) γ =
      -∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        γ ![leviCivitaConnection I M W x (stdOrthonormalBasis ℝ (TangentSpace I x) i),
          stdOrthonormalBasis ℝ (TangentSpace I x) i] := by
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hex : mextDeriv (flatForm I W) x = alternatingFormEquiv (TangentSpace I x) 2
      (∑ i, exteriorPower.ιMulti ℝ 2 ![b i, cov W x (b i)]) := by
    ext v
    rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm,
      inner_mextDeriv_flatForm_eq_sub hW x (v 0) (v 1), map_sum, ContinuousAlternatingMap.sum_apply]
    simp only [alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_sub_distrib]
    have hs1 : ∑ i, ⟪b i, v 0⟫_ℝ * ⟪cov W x (b i), v 1⟫_ℝ = ⟪cov W x (v 0), v 1⟫_ℝ := by
      conv_rhs => rw [← b.sum_repr' (v 0), map_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left]
    have hs2 : ∑ i, ⟪cov W x (b i), v 0⟫_ℝ * ⟪b i, v 1⟫_ℝ = ⟪cov W x (v 1), v 0⟫_ℝ := by
      conv_rhs => rw [← b.sum_repr' (v 1), map_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, real_inner_smul_left, mul_comm]
    dsimp only [cov] at hs1 hs2 ⊢; rw [hs1, hs2]
  rw [hex, alternatingFormInner_apply, LinearEquiv.symm_apply_apply, sum_inner,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_alternatingFormEquiv_symm_ιMulti]
  have hsw := γ.map_swap ![cov W x (b i), b i] (i := 0) (j := 1) Fin.zero_ne_one
  have hvec : (![cov W x (b i), b i] ∘ Equiv.swap (0 : Fin 2) 1) = ![b i, cov W x (b i)] := by
    ext k; fin_cases k <;> rfl
  rw [hvec] at hsw; change γ ![b i, cov W x (b i)] = -γ ![cov W x (b i), b i] at hsw; linarith

private theorem inner_wedge_ιMulti_one_eq_wedgeLeft {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {l : ℕ} (u : V) (y : ⋀[ℝ]^l V)
    (v : Fin (1 + l) → V) :
    ⟪exteriorPower.wedge ℝ V 1 l (exteriorPower.ιMulti ℝ 1 ![u]) y,
        exteriorPower.ιMulti ℝ (1 + l) v⟫_ℝ =
      ⟪ExteriorAlgebra.wedgeLeft u l y,
        exteriorPower.ιMulti ℝ (l + 1) (v ∘ finCongr (Nat.add_comm l 1))⟫_ℝ := by
  have hy : y ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ l)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    have h1 : exteriorPower.wedge ℝ V 1 l (exteriorPower.ιMulti ℝ 1 ![u])
        (exteriorPower.ιMulti ℝ l w) =
        exteriorPower.ιMulti ℝ (1 + l) (Fin.append ![u] w) := by
      ext1; simp [exteriorPower.ιMulti_apply_coe]
    rw [h1, ExteriorAlgebra.wedgeLeft_ιMulti, exteriorPower.inner_ιMulti_ιMulti,
      exteriorPower.inner_ιMulti_ιMulti,
      ← Matrix.det_reindex_self (finCongr (Nat.add_comm l 1)).symm]
    congr 1; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm,
      Function.comp_apply]
    congr 1; cases j using Fin.cases with
    | zero => change Fin.append ![u] w (Fin.castAdd l 0) = u; rw [Fin.append_left]; rfl
    | succ j =>
      simp only [Fin.cons_succ]
      have hsucc : (finCongr (Nat.add_comm l 1) j.succ : Fin (1 + l)) = Fin.natAdd 1 j := by
        ext; simp; omega
      rw [hsucc, Fin.append_right]
  | zero => simp only [map_zero, inner_zero_left]
  | add _ _ _ _ ha hb => simp only [map_add, inner_add_left, ha, hb]
  | smul _ _ _ ha => simp only [map_smul, real_inner_smul_left, ha]

omit [T2Space M] in
private theorem wedge_hodgeStar_flatForm_eq_neg_interior {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (1 + l + 1)))
    (W Y : (x : M) → TangentSpace I x) (β : SmoothForm I M ℝ 2)
    (hY : ∀ x, flatForm I Y x = RoughForm.interior W (β : RoughForm I M ℝ 2) x) :
    RoughForm.wedge (flatForm I W) (SmoothForm.hodgeStar o (add_right_comm 1 1 l) β).1 =
      -((riemannianVolumeForm o).interior Y) := by
  funext x; let _ := o.fact_finrank_tangentSpace x; ext v
  obtain ⟨b, hb⟩ := (alternatingFormEquiv (TangentSpace I x) 2).surjective (β.1 x)
  have h1l : 1 + (l + 1) = Module.finrank ℝ (TangentSpace I x) := by
    rw [(o.fact_finrank_tangentSpace x).out]; omega
  have h2l : 1 + 1 + l = Module.finrank ℝ (TangentSpace I x) := by
    rw [(o.fact_finrank_tangentSpace x).out]; omega
  have hcontr := (o.orientationAt x).hodgeStar_koszulDifferential (W x) h1l h2l b
  simp only [pow_one, neg_smul, one_smul] at hcontr
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, flatForm_eq_alternatingFormEquiv W x,
    ← hb, _root_.Orientation.formHodgeStar_alternatingFormEquiv, ← alternatingFormEquiv_wedge,
    alternatingFormEquiv_apply, inner_wedge_ιMulti_one_eq_wedgeLeft]
  have hneg : ExteriorAlgebra.wedgeLeft (W x) l ((o.orientationAt x).hodgeStar h2l b) =
      -((o.orientationAt x).hodgeStar h1l
        (koszulDifferential (innerₗ (TangentSpace I x) (W x)) 1 b)) := by rw [hcontr, neg_neg]
  rw [hneg, inner_neg_left, ← alternatingFormEquiv_apply,
    ← _root_.Orientation.formHodgeStar_alternatingFormEquiv,
    alternatingFormEquiv_koszulDifferential]
  have hint_eq : ((alternatingFormEquiv (TangentSpace I x) (1 + 1)) b).curryLeft (W x) =
      RoughForm.interior W (β : RoughForm I M ℝ 2) x := by
    change ((alternatingFormEquiv (TangentSpace I x) 2) b).curryLeft (W x) = _
    rw [hb]; ext w; simp [RoughForm.interior_apply]
  rw [hint_eq, ← hY x, flatForm_eq_alternatingFormEquiv Y x,
    _root_.Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, neg_inj, RoughForm.interior_apply,
    riemannianVolumeForm_apply]
  congr 1; ext i; cases i using Fin.cases with
  | zero => change Fin.append ![Y x] _ (Fin.castAdd (l + 1) 0) = Y x; rw [Fin.append_left]; rfl
  | succ i =>
    have hidx : (Fin.cast (Nat.add_assoc 1 l 1) i.succ : Fin (1 + (l + 1))) =
        Fin.natAdd 1 ((finCongr (Nat.add_comm l 1)).symm i) := by ext; simp; omega
    change Fin.append ![Y x] (v ∘ finCongr (Nat.add_comm l 1))
        (Fin.cast (Nat.add_assoc 1 l 1) i.succ) = v i
    rw [hidx, Fin.append_right]; simp

omit [T2Space M] in
private def formBilin (β : SmoothForm I M ℝ 2) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  mkBilinCLM (fun a c ↦ β.1 y ![a, c])
    (fun _ _ _ ↦ by simpa using β.eval₂_add_left _ _ _ _)
    (fun _ _ _ ↦ by simpa using β.eval₂_smul_left _ _ _ _)
    (fun _ _ _ ↦ by simpa using β.eval₂_add_right _ _ _ _)
    (fun _ _ _ ↦ by simpa using β.eval₂_smul_right _ _ _ _)

private theorem codifferential_twoForm_apply {l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (1 + l + 1)))
    (β : SmoothForm I M ℝ 2) (x : M) (w : TangentSpace I x) :
    (SmoothForm.codifferential o (add_right_comm 1 1 l) β).1 x ![w] =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        (leviCivitaConnection I M).derivBilinearTensor (formBilin β) x w
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨W, hW_sm, hW_val⟩ := exists_contMDiff_section_eq I E ∞ w
  let Y : (y : M) → TangentSpace I y := sharpField I (RoughForm.interior W (β : RoughForm I M ℝ 2))
  have hY_sm : CMDiff ∞ (T% Y) := contMDiff_sharpField ((β.isSmoothForm).interior hW_sm)
  have hm := SmoothForm.mextDeriv_wedge_hodgeStar o (flatSmooth I hW_sm) β
  rw [coe_flatSmooth, wedge_hodgeStar_flatForm_eq_neg_interior o W Y β fun y ↦
      congrFun (flatForm_sharpField _) y, mextDeriv_neg,
    mextDeriv_interior_riemannianVolumeForm o (hY_sm.mdifferentiable (by simp))] at hm
  let _ := o.fact_finrank_tangentSpace x
  let b' := b.reindex (finCongr (o.fact_finrank_tangentSpace x).out)
  have hvol_ne : riemannianVolumeForm o x b' ≠ 0 := by
    rw [← abs_ne_zero, riemannianVolumeForm_apply,
      (o.orientationAt x).abs_volumeForm_apply_of_orthonormal b']; exact one_ne_zero
  have hmx := congrArg (fun f : RoughForm I M ℝ (1 + l + 1) ↦ f x b') hm
  simp only [Pi.neg_apply, Pi.sub_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hmx
  have hpt := mul_right_cancel₀ hvol_ne (by simpa [sub_mul] using hmx :
    -TauCeti.Manifold.divergence I Y x * riemannianVolumeForm o x b' =
      (alternatingFormInner (TangentSpace I x) 2 ((mextDerivₗ I 1 (flatSmooth I hW_sm)).1 x)
        (β.1 x) - alternatingFormInner (TangentSpace I x) 1 ((flatSmooth I hW_sm).1 x)
        ((SmoothForm.codifferential o (add_right_comm 1 1 l) β).1 x)) *
        riemannianVolumeForm o x b')
  have h1 : alternatingFormInner (TangentSpace I x) 1 ((flatSmooth I hW_sm).1 x)
      ((SmoothForm.codifferential o (add_right_comm 1 1 l) β).1 x) =
      (SmoothForm.codifferential o (add_right_comm 1 1 l) β).1 x ![w] := by
    rw [coe_flatSmooth, alternatingFormInner_one_flatForm, hW_val]
  have h2 : alternatingFormInner (TangentSpace I x) 2 ((mextDerivₗ I 1 (flatSmooth I hW_sm)).1 x)
      (β.1 x) = -∑ i, β.1 x ![cov W x (b i), b i] := by
    rw [mextDerivₗ_apply, coe_flatSmooth, alternatingFormInner_two_mextDeriv_flatForm hW_sm]
  have hB_diff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ formBilin β y (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    have heq : (fun y ↦ formBilin β y (σ y) (τ y)) = fun y ↦ β.1 y (![σ, τ] · y) := by
      funext y; simp only [formBilin, mkBilinCLM_apply]; congr 1; ext i; fin_cases i <;> rfl
    rw [heq]; exact β.mdifferentiableAt_apply_vectorField (fun i ↦ by fin_cases i <;> assumption)
  have hdivY : TauCeti.Manifold.divergence I Y x =
      ∑ i, (cov.derivBilinearTensor (formBilin β) x w (b i) (b i) +
        β.1 x ![cov W x (b i), b i]) := by
    rw [TauCeti.Manifold.divergence_eq_sum_inner I Y x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨E_i, hE_sm, hE_val⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hE_md : MDiffAt (T% E_i) x := hE_sm.mdifferentiableAt (by simp)
    have hinner := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq E_i
      (hY_sm.mdifferentiable (by simp) x) hE_md
    have hYE : (fun y ↦ ⟪Y y, E_i y⟫_ℝ) = fun y ↦ formBilin β y (W y) (E_i y) := by
      funext y; simp [Y, formBilin]
    rw [hYE] at hinner; dsimp only at hinner
    have hdB := cov.derivBilinearTensor_apply hB_diff
      (hW_sm.mdifferentiable (by simp) x) hE_md (b i)
    rw [hW_val, hE_val] at hdB
    have hstep : ⟪cov Y x (b i), b i⟫_ℝ = mvfderiv I (fun y ↦ formBilin β y (W y) (E_i y)) x
        (b i) - formBilin β x (W x) (cov E_i x (b i)) := by
      have hYx : formBilin β x (W x) (cov E_i x (b i)) = ⟪Y x, cov E_i x (b i)⟫_ℝ := by
        simp [Y, formBilin]
      rw [hE_val] at hinner; linarith
    rw [hstep, hdB, hW_val]; simp only [formBilin, mkBilinCLM_apply]; ring
  rw [h1, h2, hdivY, Finset.sum_add_distrib] at hpt
  dsimp only [cov, b] at hpt; linarith

/-- **Weitzenböck identity for vector fields**: on an oriented smooth Riemannian manifold of
dimension `m = 1 + l`, for any smooth vector field `u`,
`Δ_H u = Δ_B u - Ri(u)`. -/
theorem hodgeLaplacianVec_eq_bochnerLaplacian_sub_ricciOp {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    hodgeLaplacianVec o h1l u x = bochnerLaplacian I u x - ricciOp I u x := by
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [hodgeLaplacianVec_apply o h1l hu]; refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_neg_left, inner_sharpField, inner_sub_left, bochnerLaplacian_eq_sum u x b,
    sum_inner, inner_ricciOp, CovariantDerivative.IsMetricCompatible.ricciTensor_comm cov
      (isMetricCompatible_leviCivitaConnection (M := M) I)
      (torsion_leviCivitaConnection_eq_zero (M := M) I) x (u x) w,
    cov.ricciTensor_eq_sum_inner x b w (u x)]
  have hmext : (mextDerivₗ I 0 (SmoothForm.codifferential o h1l (flatSmooth I hu))).1 x ![w] =
      -mvfderiv I (TauCeti.Manifold.divergence I u) x w := by
    rw [mextDerivₗ_apply, codifferential_flatSmooth o h1l hu, mextDeriv_ofFunction_apply,
      ← mvfderiv_apply_eq_mfderiv_apply]
    change mvfderiv I (-TauCeti.Manifold.divergence I u) x w = _
    rw [show (-TauCeti.Manifold.divergence I u) = (-1 : ℝ) • TauCeti.Manifold.divergence I u
      from by ext y; simp, mvfderiv_const_smul_field]; simp
  cases l with
  | zero =>
    obtain rfl : m = 1 := by omega
    rw [SmoothForm.hodgeLaplacian_add_one_zero]
    have hdimT : Module.finrank ℝ (TangentSpace I x) = 1 := (o.fact_finrank_tangentSpace x).out
    have hricci_zero : ∑ i, ⟪b i, cov.curvatureTensor x (b i) w (u x)⟫_ℝ = 0 := by
      rw [← cov.ricciTensor_eq_sum_inner x b w (u x), cov.ricciTensor_eq_zero_of_finrank_le_one x
        (by simpa [TauCeti.finrank_tangentSpace] using le_of_eq hdimT)]
      simp [LinearMap.zero_apply]
    rw [hmext, neg_neg, mvfderiv_divergence_eq_sum hu x b w, hricci_zero, sub_zero]
    let b1 : OrthonormalBasis (Fin 1) ℝ (TangentSpace I x) := b.reindex (finCongr hdimT)
    have htr : ∀ F : TangentSpace I x → TangentSpace I x → ℝ,
        ∑ i, F (b i) (b i) = F (b1 0) (b1 0) := fun F ↦ by
      rw [← Equiv.sum_comp (finCongr hdimT).symm (fun i ↦ F (b i) (b i)), Fin.sum_univ_one]
      simp only [b1, OrthonormalBasis.coe_reindex, Function.comp_apply]
    rw [htr (fun c d ↦ ⟪cov.secondCovariantDerivative cov u x w c, d⟫_ℝ),
      htr (fun c d ↦ ⟪cov.secondCovariantDerivative cov u x c d, w⟫_ℝ)]
    have hw : w = ⟪b1 0, w⟫_ℝ • b1 0 := by
      conv_lhs => rw [← b1.sum_repr' w, Fin.sum_univ_one]
    conv_lhs => rw [hw, map_smul, LinearMap.smul_apply, real_inner_smul_left]
    conv_rhs => rw [hw, real_inner_smul_right]
  | succ l' =>
    obtain rfl : m = 1 + l' + 1 := by omega
    rw [SmoothForm.hodgeLaplacian_add_one_add_one o h1l (by omega)]
    change -((SmoothForm.codifferential o (by omega) (mextDerivₗ I 1 (flatSmooth I hu))).1 x ![w] +
        (mextDerivₗ I 0 (SmoothForm.codifferential o h1l (flatSmooth I hu))).1 x ![w]) = _
    rw [hmext, mvfderiv_divergence_eq_sum hu x b w,
      codifferential_twoForm_apply o (mextDerivₗ I 1 (flatSmooth I hu)) x w]
    have hbil_eq : formBilin (mextDerivₗ I 1 (flatSmooth I hu)) = covInnerBilin u (-1) := by
      funext y; ext a c
      simp only [formBilin, mkBilinCLM_apply, mextDerivₗ_apply, coe_flatSmooth,
        inner_mextDeriv_flatForm_eq_sub hu y a c, covInnerBilin, neg_one_mul, real_inner_comm a]
      ring
    have hderiv_eq : ∀ i,
        cov.derivBilinearTensor (formBilin (mextDerivₗ I 1 (flatSmooth I hu))) x w (b i) (b i) =
          ⟪cov.secondCovariantDerivative cov u x (b i) w, b i⟫_ℝ -
            ⟪cov.secondCovariantDerivative cov u x (b i) (b i), w⟫_ℝ := fun i ↦ by
      rw [hbil_eq, derivBilinearTensor_covInnerBilin hu (-1) x (b i) w (b i)]
      dsimp only [cov]; rw [neg_one_mul, real_inner_comm w, sub_eq_add_neg]
    dsimp only [cov, b]; rw [Finset.sum_congr rfl fun i _ ↦ hderiv_eq i, Finset.sum_sub_distrib]
    have hdiff : ∑ i, ⟪cov.secondCovariantDerivative cov u x (b i) w, b i⟫_ℝ -
        ∑ i, ⟪cov.secondCovariantDerivative cov u x w (b i), b i⟫_ℝ =
        ∑ i, ⟪b i, cov.curvatureTensor x (b i) w (u x)⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_sub_left, cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov
        ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
          (torsion_leviCivitaConnection_eq_zero (M := M) I)) hu x (b i) w, real_inner_comm]
    dsimp only [cov, b] at hdiff; linarith

/-- For a smooth vector field on an oriented manifold, `A_{-1} u = Δ_B u - Ri(u) = Δ_H u`. -/
theorem unifiedDiffusion_neg_one_eq_hodgeLaplacianVec {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    unifiedDiffusion I (-1) u x = hodgeLaplacianVec o h1l u x := by
  rw [hodgeLaplacianVec_eq_bochnerLaplacian_sub_ricciOp o h1l hu x, unifiedDiffusion_def,
    neg_one_smul, sub_eq_add_neg]

private theorem ricciOp_eq_zero_of_ricciTensor_eq_zero
    (hricci : ∀ x, (leviCivitaConnection I M).ricciTensor x = 0)
    (u : (x : M) → TangentSpace I x) (x : M) : ricciOp I u x = 0 :=
  ext_inner_right ℝ fun _ ↦ by rw [inner_ricciOp, hricci x]; simp

private theorem ricciTensor_eq_zero_of_curvatureTensor_eq_zero
    (hflat : ∀ x, (leviCivitaConnection I M).curvatureTensor x = 0) (y : M) :
    (leviCivitaConnection I M).ricciTensor y = 0 := by
  ext a c; rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner y
    (stdOrthonormalBasis ℝ (TangentSpace I y)) a c]; simp [hflat y]

/-- On a Ricci-flat manifold (`Ric = 0`), the Hodge Laplacian agrees with the Bochner Laplacian. -/
theorem hodgeLaplacianVec_eq_bochnerLaplacian_of_ricciTensor_eq_zero {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hricci : ∀ x, (leviCivitaConnection I M).ricciTensor x = 0)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    hodgeLaplacianVec o h1l u x = bochnerLaplacian I u x := by
  rw [hodgeLaplacianVec_eq_bochnerLaplacian_sub_ricciOp o h1l hu x,
    ricciOp_eq_zero_of_ricciTensor_eq_zero hricci u x, sub_zero]

/-- On a flat manifold (`R = 0`), the Hodge Laplacian agrees with the Bochner Laplacian. -/
theorem hodgeLaplacianVec_eq_bochnerLaplacian_of_curvatureTensor_eq_zero {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (hflat : ∀ x, (leviCivitaConnection I M).curvatureTensor x = 0)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M) :
    hodgeLaplacianVec o h1l u x = bochnerLaplacian I u x :=
  hodgeLaplacianVec_eq_bochnerLaplacian_of_ricciTensor_eq_zero o h1l
    (ricciTensor_eq_zero_of_curvatureTensor_eq_zero hflat) hu x

/-- On a Ricci-flat manifold (`Ric = 0`), the symmetric Laplacian of a smooth divergence-free
vector field agrees with the Bochner Laplacian. -/
theorem symmetricLaplacian_eq_bochnerLaplacian_of_ricciTensor_eq_zero
    (hricci : ∀ x, (leviCivitaConnection I M).ricciTensor x = 0)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (hdiv : ∀ y, TauCeti.Manifold.divergence I u y = 0) (x : M) :
    symmetricLaplacian I u x = bochnerLaplacian I u x := by
  rw [← unifiedDiffusion_one_eq_symmetricLaplacian_of_divergence_eq_zero hu hdiv x,
    unifiedDiffusion_def, one_smul, ricciOp_eq_zero_of_ricciTensor_eq_zero hricci u x, add_zero]

/-- On a flat manifold (`R = 0`), the symmetric Laplacian of a smooth divergence-free vector field
agrees with the Bochner Laplacian. -/
theorem symmetricLaplacian_eq_bochnerLaplacian_of_curvatureTensor_eq_zero
    (hflat : ∀ x, (leviCivitaConnection I M).curvatureTensor x = 0)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (hdiv : ∀ y, TauCeti.Manifold.divergence I u y = 0) (x : M) :
    symmetricLaplacian I u x = bochnerLaplacian I u x :=
  symmetricLaplacian_eq_bochnerLaplacian_of_ricciTensor_eq_zero
    (ricciTensor_eq_zero_of_curvatureTensor_eq_zero hflat) hu hdiv x

end Identities

end Papers.arxiv_2405_11562
