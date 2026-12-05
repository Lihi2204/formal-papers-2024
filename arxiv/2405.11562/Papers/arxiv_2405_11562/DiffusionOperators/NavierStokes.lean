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

public import Papers.arxiv_2405_11562.DiffusionOperators.Identities

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Incompressible Navier–Stokes Special Solutions

This module formalizes the Riemannian incompressible Navier–Stokes system and the three classes of
exact steady solutions from Section 2.2 ("Navier-Stokes equations") of Jukka Tuomela, *On the
restriction of various Laplace operators on submanifolds* (`arXiv:2405.11562`):

* **Navier–Stokes predicates**: `IsNavierStokesSol` (time-dependent) and `IsSteadyNavierStokesSol`
  (steady).
* **Special solution classes (items (i)–(iii))**:
  - (i) parallel fields solve steady Navier–Stokes with `β = 0` (`IsParallelField`);
  - (ii) divergence-free harmonic fields solve steady Navier–Stokes with `β = -1` and
    `p = -½ ‖u‖²` under `d(u^♭) = 0`, unconditionally on compact boundaryless (or compactly
    supported) oriented manifolds (`IsHarmonicField`);
  - (iii) Killing fields solve steady Navier–Stokes with `β = 1` and `p = ½ ‖u‖²`.

## Source correspondence

- `laplace.tex`, Section 2.2 (Eq. (8)): Navier–Stokes equations and items (i)–(iii). See
  `README.md ## Formalization Notes` for the item (ii) compactness/closedness repair.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2405_11562

/-! ### 4. Incompressible Navier–Stokes System and Special Solutions -/

section NavierStokes

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Time-dependent incompressible Navier–Stokes equations** on a Riemannian manifold:
`u_t - A_β u + ∇_u u + grad(p) = 0` and `div(u) = 0`. -/
structure IsNavierStokesSol (β : ℝ) (u : ℝ → (x : M) → TangentSpace I x) (p : ℝ → M → ℝ) :
    Prop where
  /-- Spatial smoothness of the velocity field at every time `t`. -/
  smooth : ∀ t, CMDiff ∞ (T% (u t))
  /-- Time differentiability of the velocity field at every `(t, x)`. -/
  diff_t : ∀ t x, DifferentiableAt ℝ (fun s ↦ u s x) t
  /-- Momentum balance `∂_t u - A_β u + ∇_u u + grad p = 0`. -/
  momentum : ∀ t x, deriv (fun s ↦ u s x) t - unifiedDiffusion I β (u t) x +
    (leviCivitaConnection I M) (u t) x (u t x) + TauCeti.Manifold.mgradient I (p t) x = 0
  /-- Incompressibility condition `div u = 0`. -/
  div_zero : ∀ t x, TauCeti.Manifold.divergence I (u t) x = 0

variable (I) in
/-- **Steady incompressible Navier–Stokes equations** on a Riemannian manifold:
`-A_β u + ∇_u u + grad(p) = 0` and `div(u) = 0`. -/
structure IsSteadyNavierStokesSol (β : ℝ) (u : (x : M) → TangentSpace I x) (p : M → ℝ) :
    Prop where
  /-- Smoothness of the velocity field `u`. -/
  smooth : CMDiff ∞ (T% u)
  /-- Steady momentum balance `-A_β u + ∇_u u + grad p = 0`. -/
  momentum : ∀ x, -unifiedDiffusion I β u x + (leviCivitaConnection I M) u x (u x) +
    TauCeti.Manifold.mgradient I p x = 0
  /-- Incompressibility condition `div u = 0`. -/
  div_zero : ∀ x, TauCeti.Manifold.divergence I u x = 0

theorem isSteadyNavierStokesSol_iff_isNavierStokesSol_const (β : ℝ)
    (u : (x : M) → TangentSpace I x) (p : M → ℝ) :
    IsSteadyNavierStokesSol I β u p ↔ IsNavierStokesSol I β (fun _ ↦ u) (fun _ ↦ p) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ h.smooth, fun _ _ ↦ differentiableAt_const _, fun t x ↦ ?_,
      fun _ ↦ h.div_zero⟩,
    fun h ↦ ⟨h.smooth 0, fun x ↦ ?_, h.div_zero 0⟩⟩
  · simpa [deriv_const, zero_sub] using h.momentum x
  · have hm := h.momentum 0 x; simpa [deriv_const, zero_sub] using hm

variable (I) in
/-- A smooth vector field `u` is **parallel** if its covariant derivative vanishes identically:
`∇ u = 0`. -/
structure IsParallelField (u : (x : M) → TangentSpace I x) : Prop where
  /-- Smoothness of the vector field `u`. -/
  smooth : CMDiff ∞ (T% u)
  /-- Vanishing of the Levi-Civita covariant derivative `∇ u = 0`. -/
  cov_eq_zero : ∀ x, leviCivitaConnection I M u x = 0

omit [T2Space M] in
theorem isParallelField_iff (u : (x : M) → TangentSpace I x) :
    IsParallelField I u ↔ CMDiff ∞ (T% u) ∧ ∀ x, leviCivitaConnection I M u x = 0 :=
  ⟨fun h ↦ ⟨h.smooth, h.cov_eq_zero⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

omit [T2Space M] in
theorem IsParallelField.divergence_eq_zero {u : (x : M) → TangentSpace I x}
    (h : IsParallelField I u) (x : M) : TauCeti.Manifold.divergence I u x = 0 := by
  rw [TauCeti.Manifold.divergence_eq_sum_inner I u x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [h.cov_eq_zero x]

theorem IsParallelField.bochnerLaplacian_eq_zero {u : (x : M) → TangentSpace I x}
    (h : IsParallelField I u) (x : M) : bochnerLaplacian I u x = 0 := by
  let cov := leviCivitaConnection I M; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bochnerLaplacian_eq_sum u x b]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨V, hV_sm, hV_val⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  have h2 := cov.secondCovariantDerivative_apply cov h.smooth x hV_sm (b i)
  have hzero : (fun y ↦ cov u y (V y)) = 0 := funext fun y ↦ by
    change cov u y (V y) = 0; rw [h.cov_eq_zero y, zero_apply]
  rw [hV_val, hzero, cov.isCovariantDerivativeOnUniv.zero] at h2
  dsimp only [cov] at h2; rw [h.cov_eq_zero x] at h2; simpa using h2

/-- **Item (i)**: any parallel vector field solves the steady Navier–Stokes equations with `β = 0`
and any constant pressure `p`. -/
theorem IsParallelField.isSteadyNavierStokesSol {u : (x : M) → TangentSpace I x}
    (h : IsParallelField I u) (c : ℝ) : IsSteadyNavierStokesSol I 0 u (fun _ ↦ c) := by
  refine ⟨h.smooth, fun x ↦ ?_, h.divergence_eq_zero⟩
  have hgrad : TauCeti.Manifold.mgradient I (fun _ : M ↦ c) x = 0 := ext_inner_right ℝ fun _ ↦ by
    rw [TauCeti.Manifold.inner_mgradient, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const,
      zero_apply, inner_zero_left]; rfl
  rw [unifiedDiffusion_zero, h.bochnerLaplacian_eq_zero x, h.cov_eq_zero x, zero_apply, hgrad]
  simp

omit [T2Space M] in
/-- A smooth vector field `u` is **harmonic** if its Hodge Laplacian vanishes: `Δ_H u = 0`. -/
structure IsHarmonicField {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    (u : (x : M) → TangentSpace I x) : Prop where
  /-- Smoothness of the vector field `u`. -/
  smooth : CMDiff ∞ (T% u)
  /-- Vanishing of the vector Hodge Laplacian `Δ_H u = 0`. -/
  hodgeLaplacianVec_eq_zero : ∀ x, hodgeLaplacianVec o h1l u x = 0

omit [T2Space M] in
theorem isHarmonicField_iff {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (h1l : 1 + l = m) (u : (x : M) → TangentSpace I x) :
    IsHarmonicField o h1l u ↔ CMDiff ∞ (T% u) ∧ ∀ x, hodgeLaplacianVec o h1l u x = 0 :=
  ⟨fun h ↦ ⟨h.smooth, h.hodgeLaplacianVec_eq_zero⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

private theorem cov_self_eq_neg_mgradient_half_norm_sq_of_mextDeriv_eq_zero
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (hd : ∀ x, mextDeriv (flatForm I u) x = 0) (x : M) :
    (leviCivitaConnection I M) u x (u x) +
      TauCeti.Manifold.mgradient I (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) x = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  refine ext_inner_right ℝ fun v ↦ ?_
  obtain ⟨V, _, hV_val⟩ := exists_contMDiff_section_eq I E ∞ v
  have hinner := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V
    (hu.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)
  dsimp only at hinner; rw [hV_val] at hinner
  have hfn : (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) =
      (-(1 / 2 : ℝ)) • fun y ↦ ⟪u y, u y⟫_ℝ :=
    funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  have hgrad : ⟪TauCeti.Manifold.mgradient I (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) x, v⟫_ℝ =
      -⟪cov u x v, u x⟫_ℝ := by
    rw [TauCeti.Manifold.inner_mgradient, hfn,
      mvfderiv_const_smul_field (fun y ↦ ⟪u y, u y⟫_ℝ) x (-(1 / 2 : ℝ)), smul_apply, smul_eq_mul,
      hinner, real_inner_comm (u x)]; ring
  have hd_val : ⟪cov u x (u x), v⟫_ℝ - ⟪cov u x v, u x⟫_ℝ = 0 := by
    rw [← inner_mextDeriv_flatForm_eq_sub hu x (u x) v, hd x]; rfl
  rw [inner_zero_left, inner_add_left, hgrad]; linarith

/-- **Item (ii) — sharp local version**: a smooth divergence-free harmonic vector field whose flat
one-form is closed (`d(u^♭) = 0`) solves steady Navier–Stokes with `β = -1` and `p = -½ ‖u‖²`. -/
theorem isSteadyNavierStokesSol_neg_one_of_mextDeriv_eq_zero {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (hu : CMDiff ∞ (T% u))
    (hdiv : ∀ x, TauCeti.Manifold.divergence I u x = 0)
    (hharm : ∀ x, hodgeLaplacianVec o h1l u x = 0) (hd : ∀ x, mextDeriv (flatForm I u) x = 0) :
    IsSteadyNavierStokesSol I (-1) u (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) := by
  refine ⟨hu, fun x ↦ ?_, hdiv⟩
  rw [unifiedDiffusion_neg_one_eq_hodgeLaplacianVec o h1l hu x, hharm x, neg_zero, zero_add]
  exact cov_self_eq_neg_mgradient_half_norm_sq_of_mextDeriv_eq_zero hu hd x

/-- On a boundaryless σ-compact oriented Riemannian manifold, any compactly supported harmonic
vector field satisfies `d(u^♭) = 0` and `div u = 0`. -/
theorem IsHarmonicField.mextDeriv_flatForm_eq_zero_of_hasCompactSupport
    [BoundarylessManifold I M] [SigmaCompactSpace M] {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (h : IsHarmonicField o h1l u)
    (hc : HasCompactSupport (β := E) u) :
    (∀ x, mextDeriv (flatForm I u) x = 0) ∧ (∀ x, TauCeti.Manifold.divergence I u x = 0) := by
  have hmem : flatSmooth I h.smooth ∈ compactlySupportedForms I M 1 := by
    rw [mem_compactlySupportedForms]
    refine hc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_) isClosed_closure)
    by_contra hnot; apply hx; ext v; rw [coe_flatSmooth, flatForm_apply]
    have hux : u x = 0 := by by_contra hne; exact hnot (subset_closure hne)
    rw [hux, inner_zero_left]; rfl
  have hΔ : SmoothForm.hodgeLaplacian o h1l (flatSmooth I h.smooth) = 0 := by
    ext x v
    have hsh : sharpField I (SmoothForm.hodgeLaplacian o h1l (flatSmooth I h.smooth)).1 = 0 := by
      funext y; have := h.hodgeLaplacianVec_eq_zero y
      rw [hodgeLaplacianVec_apply o h1l h.smooth, neg_eq_zero] at this; exact this
    rw [sharpField_eq_zero_iff] at hsh; rw [hsh]; rfl
  obtain ⟨hd, hδ⟩ := (SmoothForm.hodgeLaplacian_eq_zero_iff o h1l hmem).mp hΔ
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have := congrArg (fun f : SmoothForm I M ℝ 2 ↦ f.1 x) hd
    simpa [mextDerivₗ_apply, coe_flatSmooth] using this
  · rw [divergence_eq_neg_codifferential_flatSmooth o h1l h.smooth x, hδ]; simp

/-- **Item (ii) — compactly supported repair**: on a boundaryless σ-compact oriented Riemannian
manifold, any compactly supported harmonic field solves steady Navier–Stokes with `β = -1` and
`p = -½ ‖u‖²`. -/
theorem IsHarmonicField.isSteadyNavierStokesSol_neg_one_of_hasCompactSupport
    [BoundarylessManifold I M] [SigmaCompactSpace M] {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (h : IsHarmonicField o h1l u)
    (hc : HasCompactSupport (β := E) u) :
    IsSteadyNavierStokesSol I (-1) u (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) := by
  obtain ⟨hd, hdiv⟩ := h.mextDeriv_flatForm_eq_zero_of_hasCompactSupport o h1l hc
  exact isSteadyNavierStokesSol_neg_one_of_mextDeriv_eq_zero o h1l h.smooth hdiv
    h.hodgeLaplacianVec_eq_zero hd

/-- **Item (ii) — compact boundaryless repair**: on a compact boundaryless oriented Riemannian
manifold, every harmonic vector field solves steady Navier–Stokes with `β = -1` and
`p = -½ ‖u‖²`. -/
theorem IsHarmonicField.isSteadyNavierStokesSol_neg_one_of_compactSpace
    [BoundarylessManifold I M] [CompactSpace M] {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (h1l : 1 + l = m)
    {u : (x : M) → TangentSpace I x} (h : IsHarmonicField o h1l u) :
    IsSteadyNavierStokesSol I (-1) u (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) :=
  h.isSteadyNavierStokesSol_neg_one_of_hasCompactSupport o h1l (HasCompactSupport.of_compactSpace u)

theorem isKillingField_divergence_eq_zero {u : (x : M) → TangentSpace I x}
    (hk : TauCeti.Manifold.IsKillingField I u) (x : M) :
    TauCeti.Manifold.divergence I u x = 0 := by
  obtain ⟨_, hdef⟩ := isKillingField_iff_deformationTensor_eq_zero.mp hk
  have htr := sum_deformationTensor_self u x (stdOrthonormalBasis ℝ (TangentSpace I x))
  simp only [hdef x, zero_apply, Finset.sum_const_zero] at htr; linarith

theorem isKillingField_symmetricLaplacian_eq_zero {u : (x : M) → TangentSpace I x}
    (hk : TauCeti.Manifold.IsKillingField I u) (x : M) : symmetricLaplacian I u x = 0 := by
  obtain ⟨_, hdef⟩ := isKillingField_iff_deformationTensor_eq_zero.mp hk
  have hdef0 : deformationTensor I u = 0 := funext hdef
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_symmetricLaplacian_eq_sum u x (stdOrthonormalBasis ℝ (TangentSpace I x)) w,
    inner_zero_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨A, hA, hAval⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨C, hC, hCval⟩ :=
    exists_contMDiff_section_eq I E ∞ (stdOrthonormalBasis ℝ (TangentSpace I x) i)
  have hdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ deformationTensor I u y (σ y) (τ y)) x := fun _ _ _ _ ↦ by
    simp only [hdef0, Pi.zero_apply, zero_apply]; exact mdifferentiableAt_const
  have hd := (leviCivitaConnection I M).derivBilinearTensor_apply hdiff
    (hC.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)
  rw [hCval, hAval] at hd; rw [hd]; simp only [hdef0, Pi.zero_apply, zero_apply, sub_zero]
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const, zero_apply]; rfl

/-- **Item (iii)**: every Killing vector field solves the steady Navier–Stokes equations with
`β = 1` and `p = ½ ‖u‖²`. -/
theorem isKillingField_isSteadyNavierStokesSol {u : (x : M) → TangentSpace I x}
    (hk : TauCeti.Manifold.IsKillingField I u) :
    IsSteadyNavierStokesSol I 1 u (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) := by
  obtain ⟨hu, hdef⟩ := isKillingField_iff_deformationTensor_eq_zero.mp hk
  refine ⟨hu, fun x ↦ ?_, isKillingField_divergence_eq_zero hk⟩
  rw [unifiedDiffusion_one_eq_symmetricLaplacian_of_divergence_eq_zero hu
    (isKillingField_divergence_eq_zero hk) x, isKillingField_symmetricLaplacian_eq_zero hk x,
    neg_zero, zero_add]
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  refine ext_inner_right ℝ fun v ↦ ?_
  obtain ⟨V, _, hV_val⟩ := exists_contMDiff_section_eq I E ∞ v
  have hinner := (isMetricCompatible_leviCivitaConnection (M := M) I).mvfderiv_inner_eq V
    (hu.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)
  dsimp only at hinner; rw [hV_val] at hinner
  have hfn : (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) = (1 / 2 : ℝ) • fun y ↦ ⟪u y, u y⟫_ℝ :=
    funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  have hgrad : ⟪TauCeti.Manifold.mgradient I (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x, v⟫_ℝ =
      ⟪cov u x v, u x⟫_ℝ := by
    rw [TauCeti.Manifold.inner_mgradient, hfn,
      mvfderiv_const_smul_field (fun y ↦ ⟪u y, u y⟫_ℝ) x (1 / 2 : ℝ), smul_apply, smul_eq_mul,
      hinner, real_inner_comm (u x)]; ring
  have hdef_uv : ⟪cov u x (u x), v⟫_ℝ + ⟪u x, cov u x v⟫_ℝ = 0 := by
    have := congrFun (congrArg (fun L ↦ L (u x)) (hdef x)) v
    simpa [deformationTensor_apply] using this
  rw [inner_zero_left, inner_add_left, hgrad]
  simpa [real_inner_comm] using hdef_uv

end NavierStokes

end Papers.arxiv_2405_11562
