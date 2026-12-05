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
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# L² Energy Nonnegativity for the Unified Diffusion Operator

This module proves the quadratic-form positivity theorem from Section 2.2 ("Navier-Stokes
equations") of Jukka Tuomela, *On the restriction of various Laplace operators on submanifolds*
(`arXiv:2405.11562`): for `|β| ≤ 1`, `-A_β` is `L²`-positive semidefinite on compactly supported
smooth divergence-free vector fields (`integral_inner_neg_unifiedDiffusion_self_nonneg`).

## Source correspondence

- `laplace.tex`, Section 2.2 (remark following `\label{ns}`,
  line 248): energy positivity of `-A_β` for `|β| ≤ 1` on divergence-free vector fields.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2405_11562

section EnergyNonnegativity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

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

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_norm_sq {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖u y‖ ^ 2) := by
  rw [show (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ⟪u y, u y⟫_ℝ from
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
  exact fun y ↦ ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
    (b := id) (hu y) (hu y)

private def covInnerBilinZero (u : (x : M) → TangentSpace I x) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  mkBilinCLM (fun a c ↦ ⟪leviCivitaConnection I M u y a, c⟫_ℝ)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left])
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left])
    (fun _ _ _ ↦ by simp only [inner_add_right])
    (fun _ _ _ ↦ by simp only [real_inner_smul_right])

omit [T2Space M] in
private theorem mdiffAt_covInnerBilinZero {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ covInnerBilinZero u y (σ y) (τ y)) x := fun _ _ hσ hτ ↦
  mdiffAt_tangent_inner ((mdifferentiableAt_cov_section hu x).clm_bundle_apply hσ) hτ

private theorem mvfderiv_divergence_eq_sum {ι : Type*} [Fintype ι]
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u)) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    mvfderiv I (TauCeti.Manifold.divergence I u) x w =
      ∑ i, ⟪(leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) u x w (b i), b i⟫_ℝ := by
  let cov := leviCivitaConnection I M
  have hdiv_eq : TauCeti.Manifold.divergence I u =
      fun y ↦ bilinFormTrace ((covInnerBilinZero u y).toLinearMap₁₂) := by
    funext y; let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.Manifold.divergence_eq_sum_inner I u y by_, bilinFormTrace_eq_sum _ by_]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [covInnerBilinZero]
  rw [hdiv_eq, (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_bilinFormTrace
    (mdiffAt_covInnerBilinZero hu x) b w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨A, hA_sm, hA_val⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  obtain ⟨W, _, hW_val⟩ := exists_contMDiff_section_eq I E ∞ w
  have hA_md : MDiffAt (T% A) x := hA_sm.mdifferentiableAt (by simp)
  rw [← hA_val, cov.derivBilinearTensor_apply (mdiffAt_covInnerBilinZero hu x) hA_md hA_md w]
  have hcovA : MDiffAt (T% (fun y ↦ cov u y (A y))) x :=
    (mdifferentiableAt_cov_section hu x).clm_bundle_apply hA_md
  have hm := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq W hcovA hA_md
  dsimp only at hm; rw [hW_val] at hm
  have heq : (fun y ↦ covInnerBilinZero u y (A y) (A y)) =
      fun y ↦ ⟪cov u y (A y), A y⟫_ℝ := funext fun y ↦ rfl
  rw [heq, hm, cov.secondCovariantDerivative_apply cov hu x hA_sm w]
  dsimp only [cov]; simp only [covInnerBilinZero, mkBilinCLM_apply, inner_sub_left, hA_val]; ring

private theorem divergence_mgradient_norm_sq {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (x : M) :
    (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ‖u y‖ ^ 2) x =
      ⟪bochnerLaplacian I u x, u x⟫_ℝ +
        ∑ i, ‖leviCivitaConnection I M u x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let h := fun y ↦ ‖u y‖ ^ 2
  have hh_sm : ContMDiff I 𝓘(ℝ) ∞ h := contMDiff_norm_sq hu
  let g_dual : (y : M) → TangentSpace I y := fun y ↦ Riemannian.Tensor.rieszDual (I := I) y
    (LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ⟪cov u y v, u y⟫_ℝ
        map_add' := fun _ _ ↦ by simp [inner_add_left]
        map_smul' := fun _ _ ↦ by simp [real_inner_smul_left] })
  have hgrad : ∀ y, TauCeti.Manifold.mgradient I h y = (2 : ℝ) • g_dual y := by
    intro y; refine ext_inner_right ℝ fun v ↦ ?_
    obtain ⟨V, _, hV_val⟩ := exists_contMDiff_section_eq I E ∞ v
    rw [TauCeti.Manifold.inner_mgradient, real_inner_smul_left, Riemannian.Tensor.inner_rieszDual]
    have hnn : h = fun z ↦ ⟪u z, u z⟫_ℝ := funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
    have hm := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V
      (hu.mdifferentiable (by simp) y) (hu.mdifferentiable (by simp) y)
    dsimp only at hm; rw [hV_val] at hm
    change _ = 2 * ⟪cov u y v, u y⟫_ℝ; rw [hnn, hm, real_inner_comm (u y)]; ring
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_eq_sum_inner I _ x b]
  have hcov_grad : ∀ i, ⟪cov (TauCeti.Manifold.mgradient I h) x (b i), b i⟫_ℝ =
      2 * (⟪cov.secondCovariantDerivative cov u x (b i) (b i), u x⟫_ℝ + ‖cov u x (b i)‖ ^ 2) := by
    intro i; obtain ⟨V, hV_sm, hV_val⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hV_md : MDiffAt (T% V) x := hV_sm.mdifferentiableAt (by simp)
    have hg_sm : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I h)) :=
      TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hh_sm)
    have hinner_g := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V
      (hg_sm.mdifferentiable (by simp) x) hV_md
    have hgv : (fun y ↦ ⟪TauCeti.Manifold.mgradient I h y, V y⟫_ℝ) =
        (2 : ℝ) • fun y ↦ ⟪cov u y (V y), u y⟫_ℝ := by
      funext y; simp only [Pi.smul_apply, smul_eq_mul]
      rw [hgrad y, real_inner_smul_left, Riemannian.Tensor.inner_rieszDual]; rfl
    have hinner_uV := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V
      ((mdifferentiableAt_cov_section hu x).clm_bundle_apply hV_md) (hu.mdifferentiable (by simp) x)
    have hgx : ⟪TauCeti.Manifold.mgradient I h x, cov V x (b i)⟫_ℝ =
        2 * ⟪cov u x (cov V x (b i)), u x⟫_ℝ := by
      rw [hgrad x, real_inner_smul_left, Riemannian.Tensor.inner_rieszDual]; rfl
    rw [hgv, mvfderiv_const_smul_field (fun y ↦ ⟪cov u y (V y), u y⟫_ℝ) x 2,
      smul_apply, smul_eq_mul, hinner_uV] at hinner_g
    dsimp only at hinner_g; rw [hV_val] at hinner_g
    have h2 := cov.secondCovariantDerivative_apply cov hu x hV_sm (b i); rw [hV_val] at h2
    have hdiff : ⟪cov (TauCeti.Manifold.mgradient I h) x (b i), b i⟫_ℝ =
        2 * (⟪cov (fun y ↦ cov u y (V y)) x (b i) - cov u x (cov V x (b i)), u x⟫_ℝ +
          ⟪cov u x (b i), cov u x (b i)⟫_ℝ) := by rw [inner_sub_left]; linarith
    rw [hdiff, ← h2, real_inner_self_eq_norm_sq]
  change (1 / 2 : ℝ) * ∑ i, ⟪cov (TauCeti.Manifold.mgradient I h) x (b i), b i⟫_ℝ = _
  simp_rw [hcov_grad]
  rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul,
    Finset.sum_add_distrib, ← sum_inner, ← bochnerLaplacian_eq_sum u x b]

private theorem divergence_leviCivita_self {u : (x : M) → TangentSpace I x}
    (hu : CMDiff ∞ (T% u)) (x : M) :
    TauCeti.Manifold.divergence I (fun y ↦ leviCivitaConnection I M u y (u y)) x =
      mvfderiv I (TauCeti.Manifold.divergence I u) x (u x) +
        (leviCivitaConnection I M).ricciTensor x (u x) (u x) +
        ∑ i, ∑ j, ⟪leviCivitaConnection I M u x (stdOrthonormalBasis ℝ (TangentSpace I x) i),
            stdOrthonormalBasis ℝ (TangentSpace I x) j⟫_ℝ *
          ⟪leviCivitaConnection I M u x (stdOrthonormalBasis ℝ (TangentSpace I x) j),
            stdOrthonormalBasis ℝ (TangentSpace I x) i⟫_ℝ := by
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [TauCeti.Manifold.divergence_eq_sum_inner I _ x b]
  have hterm : ∀ i, ⟪cov (fun y ↦ cov u y (u y)) x (b i), b i⟫_ℝ =
      ⟪cov.secondCovariantDerivative cov u x (u x) (b i), b i⟫_ℝ +
        ⟪b i, cov.curvatureTensor x (b i) (u x) (u x)⟫_ℝ + ⟪cov u x (cov u x (b i)), b i⟫_ℝ := by
    intro i; have h2 := cov.secondCovariantDerivative_apply cov hu x hu (b i)
    have hsw : cov.secondCovariantDerivative cov u x (b i) (u x) =
        cov.secondCovariantDerivative cov u x (u x) (b i) +
          cov.curvatureTensor x (b i) (u x) (u x) := sub_eq_iff_eq_add'.mp
      (cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov
        ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
          (torsion_leviCivitaConnection_eq_zero (M := M) I)) hu x (b i) (u x))
    rw [show cov (fun y ↦ cov u y (u y)) x (b i) =
        cov.secondCovariantDerivative cov u x (b i) (u x) + cov u x (cov u x (b i)) from by
      rw [h2]; abel, hsw, inner_add_left, inner_add_left,
      real_inner_comm (cov.curvatureTensor x (b i) (u x) (u x))]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← mvfderiv_divergence_eq_sum hu x b (u x), ← cov.ricciTensor_eq_sum_inner x b (u x) (u x)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : cov u x (b i) = ∑ j, ⟪cov u x (b i), b j⟫_ℝ • b j := by
    conv_lhs => rw [← b.sum_repr' (cov u x (b i))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  conv_lhs => rw [hexp, map_sum, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_left]

private theorem continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (t : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [T2Space M] in
private theorem continuous_cov_quad {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (β : ℝ) : Continuous fun x ↦
      ∑ i, ‖leviCivitaConnection I M u x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 +
        β * ∑ i, ∑ j,
          ⟪leviCivitaConnection I M u x (stdOrthonormalBasis ℝ (TangentSpace I x) i),
              stdOrthonormalBasis ℝ (TangentSpace I x) j⟫_ℝ *
            ⟪leviCivitaConnection I M u x (stdOrthonormalBasis ℝ (TangentSpace I x) j),
              stdOrthonormalBasis ℝ (TangentSpace I x) i⟫_ℝ := by
  classical
  let cov := leviCivitaConnection I M
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let e := trivializationAt E (TangentSpace I) x₀
  have he : e.baseSet ∈ 𝓝 x₀ :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
  let U : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y := fun i y ↦
    if hy : y ∈ e.baseSet then e.orthonormalBasis (Module.finBasis ℝ E) ⟨y, hy⟩ i else 0
  have heq : ∀ᶠ y in 𝓝 x₀,
      (∑ i, ‖cov u y (stdOrthonormalBasis ℝ (TangentSpace I y) i)‖ ^ 2 + β * ∑ i, ∑ j,
        ⟪cov u y (stdOrthonormalBasis ℝ (TangentSpace I y) i),
          stdOrthonormalBasis ℝ (TangentSpace I y) j⟫_ℝ *
        ⟪cov u y (stdOrthonormalBasis ℝ (TangentSpace I y) j),
          stdOrthonormalBasis ℝ (TangentSpace I y) i⟫_ℝ) =
      ∑ i, ⟪cov u y (U i y), cov u y (U i y)⟫_ℝ +
        β * ∑ i, ⟪cov u y (cov u y (U i y)), U i y⟫_ℝ := by
    filter_upwards [he] with y hy
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    let bU := e.orthonormalBasis (Module.finBasis ℝ E) ⟨y, hy⟩
    have hU : ∀ i, U i y = bU i := fun i ↦ dite_eq_left_of_eq_true (eq_true hy)
    simp_rw [hU]
    let B₁ : LinearMap.BilinForm ℝ (TangentSpace I y) :=
      LinearMap.mk₂ ℝ (fun a c ↦ ⟪cov u y a, cov u y c⟫_ℝ)
        (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
        (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])
    let B₂ : LinearMap.BilinForm ℝ (TangentSpace I y) :=
      LinearMap.mk₂ ℝ (fun a c ↦ ⟪cov u y (cov u y a), c⟫_ℝ)
        (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
        (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])
    have hs1 : ∑ i, ‖cov u y (b i)‖ ^ 2 = ∑ i, ⟪cov u y (bU i), cov u y (bU i)⟫_ℝ := by
      simpa [B₁, real_inner_self_eq_norm_sq] using
        (bilinFormTrace_eq_sum B₁ b).symm.trans (bilinFormTrace_eq_sum B₁ bU)
    have hs2 : ∑ i, ∑ j, ⟪cov u y (b i), b j⟫_ℝ * ⟪cov u y (b j), b i⟫_ℝ =
        ∑ i, ⟪cov u y (cov u y (bU i)), bU i⟫_ℝ := by
      have hlhs : ∑ i, ∑ j, ⟪cov u y (b i), b j⟫_ℝ * ⟪cov u y (b j), b i⟫_ℝ =
          ∑ i, B₂ (b i) (b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hexp : cov u y (b i) = ∑ j, ⟪cov u y (b i), b j⟫_ℝ • b j := by
          conv_lhs => rw [← b.sum_repr' (cov u y (b i))]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
        conv_rhs => simp only [B₂, LinearMap.mk₂_apply]; rw [hexp, map_sum, sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_left]
      rw [hlhs]; exact (bilinFormTrace_eq_sum B₂ b).symm.trans (bilinFormTrace_eq_sum B₂ bU)
    rw [hs1, hs2]
  have hcov_hom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ (⟨y, cov u y⟩ :
        TotalSpace (E →L[ℝ] E) fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z)) e.baseSet :=
    ((inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff hu.contMDiffOn).mono
      (Set.subset_univ _)
  have hcont_inner : ∀ {σ τ : (y : M) → TangentSpace I y},
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) e.baseSet →
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% τ) e.baseSet →
      ContinuousOn (fun y ↦ ⟪σ y, τ y⟫_ℝ) e.baseSet := fun hσ hτ y₀ hy₀ ↦
    (mdiffAt_tangent_inner ((hσ.contMDiffAt (e.open_baseSet.mem_nhds hy₀)).mdifferentiableAt
        (by simp))
      ((hτ.contMDiffAt (e.open_baseSet.mem_nhds hy₀)).mdifferentiableAt
        (by simp))).continuousAt.continuousWithinAt
  have hU_sm : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% (U i)) e.baseSet := fun i ↦
    e.contMDiffOn_orthonormalBasis (Module.finBasis ℝ E) i
  have hcont : ContinuousOn (fun y ↦ ∑ i, ⟪cov u y (U i y), cov u y (U i y)⟫_ℝ +
      β * ∑ i, ⟪cov u y (cov u y (U i y)), U i y⟫_ℝ) e.baseSet :=
    (continuousOn_finset_sum' _ _ _ fun i _ ↦ hcont_inner (hcov_hom.clm_bundle_apply (hU_sm i))
      (hcov_hom.clm_bundle_apply (hU_sm i))).add (continuousOn_const.mul
        (continuousOn_finset_sum' _ _ _ fun i _ ↦ hcont_inner
          (hcov_hom.clm_bundle_apply (hcov_hom.clm_bundle_apply (hU_sm i))) (hU_sm i)))
  exact (hcont.continuousAt he).congr (heq.mono fun _ h ↦ h.symm)

/-- **Energy nonnegativity for `|β| ≤ 1`**: on a boundaryless σ-compact smooth Riemannian
manifold, for any compactly supported smooth divergence-free vector field `u` and any `β` with
`|β| ≤ 1`, the `L²` quadratic form `∫ ⟨-A_β u, u⟩ dV` is nonnegative. -/
theorem integral_inner_neg_unifiedDiffusion_self_nonneg
    [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (β : ℝ) (hβ : |β| ≤ 1) {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (hc : HasCompactSupport (β := E) u) (hdiv : ∀ x, TauCeti.Manifold.divergence I u x = 0) :
    0 ≤ ∫ x, ⟪-unifiedDiffusion I β u x, u x⟫_ℝ ∂riemannianVolume I M := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M; let b := fun y : M ↦ stdOrthonormalBasis ℝ (TangentSpace I y)
  let E_anti : M → ℝ := fun x ↦
    (1 / 2 : ℝ) * ∑ i, ∑ j, (⟪cov u x (b x i), b x j⟫_ℝ - ⟪cov u x (b x j), b x i⟫_ℝ) ^ 2
  let E_symm : M → ℝ := fun x ↦
    (1 / 2 : ℝ) * ∑ i, ∑ j, (⟪cov u x (b x i), b x j⟫_ℝ + ⟪cov u x (b x j), b x i⟫_ℝ) ^ 2
  let E_comb : M → ℝ := fun x ↦ ((1 - β) / 2) * E_anti x + ((1 + β) / 2) * E_symm x
  have hE_eq : ∀ x, E_comb x = ∑ i, ‖cov u x (b x i)‖ ^ 2 +
      β * ∑ i, ∑ j, ⟪cov u x (b x i), b x j⟫_ℝ * ⟪cov u x (b x j), b x i⟫_ℝ := by
    intro x
    have hnorm : ∑ i, ‖cov u x (b x i)‖ ^ 2 = ∑ i, ∑ j, ⟪cov u x (b x i), b x j⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm ((b x) _)] using
        ((b x).sum_sq_norm_inner_right (cov u x (b x i))).symm
    have hswap : ∑ i, ∑ j, ⟪cov u x (b x j), b x i⟫_ℝ ^ 2 =
        ∑ i, ∑ j, ⟪cov u x (b x i), b x j⟫_ℝ ^ 2 := Finset.sum_comm
    have hpair : ∀ i j, ((1 - β) / 2 * (1 / 2 : ℝ)) *
          (⟪cov u x (b x i), b x j⟫_ℝ - ⟪cov u x (b x j), b x i⟫_ℝ) ^ 2 +
          ((1 + β) / 2 * (1 / 2 : ℝ)) *
          (⟪cov u x (b x i), b x j⟫_ℝ + ⟪cov u x (b x j), b x i⟫_ℝ) ^ 2 =
        (1 / 2 : ℝ) * ⟪cov u x (b x i), b x j⟫_ℝ ^ 2 +
          (1 / 2 : ℝ) * ⟪cov u x (b x j), b x i⟫_ℝ ^ 2 +
          β * (⟪cov u x (b x i), b x j⟫_ℝ * ⟪cov u x (b x j), b x i⟫_ℝ) := fun i j ↦ by ring
    simp only [E_comb, E_anti, E_symm, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc]
    simp_rw [hpair, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hswap, ← hnorm]; ring
  let X : (x : M) → TangentSpace I x := fun x ↦
    (1 / 2 : ℝ) • TauCeti.Manifold.mgradient I (fun y ↦ ‖u y‖ ^ 2) x + β • cov u x (u x)
  have hgrad_sm : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I (fun y ↦ ‖u y‖ ^ 2))) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using contMDiff_norm_sq hu)
  have hcu_sm : CMDiff ∞ (T% (fun y ↦ cov u y (u y))) := contMDiffOn_univ.mp
    ((((inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff
      hu.contMDiffOn)).clm_bundle_apply hu.contMDiffOn)
  have hX_sm : CMDiff ∞ (T% X) :=
    (contMDiff_const.smul_section hgrad_sm).add_section (contMDiff_const.smul_section hcu_sm)
  have h_out : ∀ x, x ∉ tsupport u → cov u x = 0 ∧
      TauCeti.Manifold.mgradient I (fun y ↦ ‖u y‖ ^ 2) x = 0 ∧ u x = 0 := by
    intro x hx
    have h0 : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_closure (s := Function.support u)).isOpen_compl.mem_nhds hx]
        with y hy
      by_contra hy0; exact hy (subset_closure hy0)
    have hcov0 : cov u x = 0 := (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hu.mdifferentiable (by simp) x) (mdifferentiableAt_zeroSection ℝ (TangentSpace I))
      Filter.univ_mem h0).trans (cov.isCovariantDerivativeOnUniv.zero)
    have hnorm0 : (fun y ↦ ‖u y‖ ^ 2) =ᶠ[𝓝 x] fun _ : M ↦ (0 : ℝ) := h0.mono fun y hy ↦ by
      simp only [Pi.zero_apply] at hy ⊢; rw [← real_inner_self_eq_norm_sq, hy]
      exact inner_zero_left (0 : TangentSpace I y)
    have hgrad0 : TauCeti.Manifold.mgradient I (fun y ↦ ‖u y‖ ^ 2) x = 0 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [TauCeti.Manifold.inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, hnorm0.mfderiv_eq,
        mfderiv_const]; simp only [inner_zero_left]; rfl
    exact ⟨hcov0, hgrad0, by by_contra hux; exact hx (subset_closure hux)⟩
  have hX_supp : HasCompactSupport (β := E) X := by
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
    by_contra hnot; obtain ⟨hcov0, hgrad0, hu0⟩ := h_out x hnot
    exact hx (show X x = (0 : TangentSpace I x) by
      dsimp [X]; rw [hgrad0, hcov0, hu0, zero_apply, smul_zero, smul_zero, add_zero])
  have hdivX : ∀ x, TauCeti.Manifold.divergence I X x =
      (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ‖u y‖ ^ 2) x +
        β * TauCeti.Manifold.divergence I (fun y ↦ cov u y (u y)) x := fun x ↦ by
    let X₁ : (y : M) → TangentSpace I y :=
      (1 / 2 : ℝ) • TauCeti.Manifold.mgradient I (fun y ↦ ‖u y‖ ^ 2)
    let X₂ : (y : M) → TangentSpace I y := β • fun y ↦ cov u y (u y)
    rw [show X = X₁ + X₂ from rfl, TauCeti.Manifold.divergence_add I X₁ X₂ x
        ((contMDiff_const.smul_section hgrad_sm).mdifferentiable (by simp) x)
        ((contMDiff_const.smul_section hcu_sm).mdifferentiable (by simp) x),
      TauCeti.Manifold.divergence_smul I (1 / 2) _ x (hgrad_sm.mdifferentiable (by simp) x),
      TauCeti.Manifold.divergence_smul I β _ x (hcu_sm.mdifferentiable (by simp) x),
      TauCeti.Manifold.laplaceBeltrami_def]
  have hpt : ∀ x, ⟪-unifiedDiffusion I β u x, u x⟫_ℝ =
      E_comb x - TauCeti.Manifold.divergence I X x := fun x ↦ by
    have hdiv_zero : mvfderiv I (TauCeti.Manifold.divergence I u) x (u x) = 0 := by
      rw [show TauCeti.Manifold.divergence I u = 0 from funext hdiv]; simp [mvfderiv_zero]
    rw [hE_eq x, hdivX x, divergence_mgradient_norm_sq hu x, divergence_leviCivita_self hu x,
      hdiv_zero, zero_add, unifiedDiffusion_def, inner_neg_left, inner_add_left,
      real_inner_smul_left, inner_ricciOp]; ring
  have hE_cont : Continuous E_comb := by
    rw [show E_comb = _ from funext hE_eq]; exact continuous_cov_quad hu β
  have hE_supp : HasCompactSupport E_comb := by
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
    by_contra hnot; obtain ⟨hcov0, _, _⟩ := h_out x hnot
    exact hx (by rw [hE_eq x, hcov0]; simp)
  have hE_int : Integrable E_comb (riemannianVolume I M) :=
    hE_cont.integrable_of_hasCompactSupport hE_supp
  rw [show (fun x ↦ ⟪-unifiedDiffusion I β u x, u x⟫_ℝ) =
      (fun x ↦ E_comb x - TauCeti.Manifold.divergence I X x) from funext hpt,
    integral_sub hE_int (TauCeti.Manifold.integrable_divergence (hX_sm.of_le (by simp)) hX_supp),
    TauCeti.Manifold.integral_divergence_eq_zero (hX_sm.of_le (by simp)) hX_supp, sub_zero]
  refine integral_nonneg fun x ↦ ?_; have hβ_bounds := abs_le.mp hβ
  exact add_nonneg (mul_nonneg (by linarith) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg (by linarith) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

end EnergyNonnegativity

end Papers.arxiv_2405_11562
