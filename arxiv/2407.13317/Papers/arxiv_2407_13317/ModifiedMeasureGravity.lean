module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13317.EinsteinBianchi
public import Papers.arxiv_2407_13317.PLCBModifiedMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Modified Measure Field Equations, GR Compatibility, and Stress-Energy Non-Conservation

Formalization of the Modified Measure Theory (MMT) tensor and scalar field equations, trace
compatibility with the volume-constrained PLCB Euler-Lagrange constant `M_const`, General
Relativity reduction under constant `χ`, stress-energy non-conservation
(`\eqref{eq:nonconservation}`), and an explicit 4D Minkowski non-conservation witness from Section 6
(`\label{sec:mmt}`, Eqs. `(6.12)`–`(6.14)`) of Isidro, Paganini, and Pesci, *Gravitation as a
Statistical Theory on the Light Cone* (`arXiv:2407.13317v1`), under standard Lean axioms.

## Main declarations

* `metricGrad`, `apply_metricGrad`, `apply_metricGrad_right`
* `covHessian`, `covHessian_comm`, `boxOp`, `boxOp_eq_metricTrace_covHessian`
* `divBilin_covHessian_sub_boxOp`, `IsMMTFieldEquations`
* `mmtScalarEquation_iff_lagrangian_eq_const`, `mmtFieldEquations_gr_iff`,
  `mmtFieldEquations_of_const_chi`
* `IsMMTFieldEquations.divBilin_stressEnergy_eq`,
  `IsMMTFieldEquations.divBilin_stressEnergy_eq_hilbert`, `exists_mmt_nonconserved_minkowski`

## Source correspondence

* `main.tex` (`arXiv:2407.13317v1`, Section 6 `\label{sec:mmt}`):
  - Eqs. `(6.12)`–`(6.14)` (`\eqref{eq:nonconservation}`) and GR reduction remark (`main.tex`
    L498–506).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2407_13317

open Bundle CovariantDerivative Filter LorentzianGeometry MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff Manifold Matrix Topology

section MMTFieldEquations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **pseudo-Riemannian gradient** `∇^μ χ = g^♯(dχ)` of a scalar field `χ : M → ℝ`. -/
def metricGrad (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (χ : M → ℝ) (x : M) :
    TangentSpace I x :=
  g.sharp x (mvfderiv I χ x)

theorem metricGrad_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (χ : M → ℝ) (x : M) :
    metricGrad g χ x = g.sharp x (mvfderiv I χ x) := by rfl

@[simp] theorem apply_metricGrad (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (χ : M → ℝ)
    (x : M) (v : TangentSpace I x) : g x (metricGrad g χ x) v = mvfderiv I χ x v :=
  g.apply_sharp_apply x (mvfderiv I χ x) v

@[simp] theorem apply_metricGrad_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (χ : M → ℝ) (x : M) (v : TangentSpace I x) : g x v (metricGrad g χ x) = mvfderiv I χ x v := by
  rw [g.apply_comm, apply_metricGrad]

private theorem contMDiff_metricGrad (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) : CMDiff ∞ (T% (metricGrad g χ)) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I χ y)) :=
    hχ.contMDiff_totalSpaceMk_mvfderiv (n := ∞)
  exact g.contMDiff_sharp le_rfl h1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_log_comp {χ : M → ℝ} {x : M} (hχ : MDiffAt χ x) (hx : 0 < χ x) :
    mvfderiv I (Real.log ∘ χ) x = (χ x)⁻¹ • mvfderiv I χ x := by
  ext v
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (Real.hasDerivAt_log hx.ne').differentiableAt hχ,
    (Real.hasDerivAt_log hx.ne').hasFDerivAt.fderiv]
  change (mvfderiv I χ x v) * (χ x)⁻¹ = (χ x)⁻¹ * (mvfderiv I χ x v)
  ring

private theorem metricGrad_log_comp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {χ : M → ℝ} {x : M} (hχ : MDiffAt χ x) (hx : 0 < χ x) :
    metricGrad g (Real.log ∘ χ) x = (χ x)⁻¹ • metricGrad g χ x := by
  rw [metricGrad_def, eq_comm, g.eq_sharp_iff]
  intro w
  rw [map_smul, smul_apply, apply_metricGrad, mvfderiv_log_comp hχ hx]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_inv_comp {χ : M → ℝ} {x : M} (hχ : MDiffAt χ x) (hx : χ x ≠ 0) :
    mvfderiv I (fun y ↦ 1 / χ y) x = (-(1 / χ x ^ 2)) • mvfderiv I χ x := by
  ext v
  have hd : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(χ x ^ 2)⁻¹) (χ x) := hasDerivAt_inv hx
  have heq : (fun y ↦ 1 / χ y) = (fun r : ℝ ↦ r⁻¹) ∘ χ := funext fun y ↦ one_div (χ y)
  rw [heq, TauCeti.mvfderiv_comp_apply_of_differentiableAt hd.differentiableAt hχ,
    hd.hasFDerivAt.fderiv]
  change (mvfderiv I χ x v) * (-(χ x ^ 2)⁻¹) = -(1 / χ x ^ 2) * (mvfderiv I χ x v)
  rw [one_div]; ring

private theorem metricGrad_inv_comp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {χ : M → ℝ} {x : M} (hχ : MDiffAt χ x) (hx : χ x ≠ 0) :
    metricGrad g (fun y ↦ 1 / χ y) x = (-(1 / χ x ^ 2)) • metricGrad g χ x := by
  rw [metricGrad_def, eq_comm, g.eq_sharp_iff]
  intro w
  rw [map_smul, smul_apply, apply_metricGrad, mvfderiv_inv_comp hχ hx]
  rfl

/-- The **covariant Hessian** `χ_{,\mu;\nu}(u, v) = g(∇_u (grad χ), v)` on `(M, g, cov)`. -/
def covHessian (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (χ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g x).comp (cov (metricGrad g χ) x)

theorem covHessian_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (χ : M → ℝ) (x : M) :
    covHessian g cov χ x = (g x).comp (cov (metricGrad g χ) x) := by rfl

@[simp] theorem covHessian_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (χ : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    covHessian g cov χ x u v = g x (cov (metricGrad g χ) x u) v := by rfl

/-- **Symmetry of the covariant Hessian (`χ_{,\mu;\nu} = χ_{,\nu;\mu}`)**: for any Levi-Civita
connection `cov` of a smooth nondegenerate metric `g` and smooth scalar `χ`, `covHessian` is
symmetric. -/
theorem covHessian_comm [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (x : M) (u v : TangentSpace I x) :
    covHessian g cov χ x u v = covHessian g cov χ x v u := by
  have _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hZ : MDiffAt (T% (metricGrad g χ)) x :=
    (contMDiff_metricGrad g hχ).mdifferentiableAt (by simp)
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have h1 := hcov.isMetricCompatible.mvfderiv_eq hZ hVd (U x)
  have h2 := hcov.isMetricCompatible.mvfderiv_eq hZ hUd (V x)
  simp only [apply_metricGrad] at h1 h2
  have hbr := mvfderiv_mlieBracket (hχ x) (by simp) hUd hVd
  have htor := (cov.torsion_eq_zero_iff.1 hcov.torsion) hUd hVd
  have htor_apply : mvfderiv I χ x (cov U x (V x)) - mvfderiv I χ x (cov V x (U x)) =
      -(mvfderiv I χ x (VectorField.mlieBracket I U V x)) := by
    rw [← map_sub, ← neg_sub ((cov V x) (U x)), htor, map_neg]
  simp only [covHessian_apply]
  linarith

private theorem apply_cov_metricGrad_comm [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (x : M) (u v : TangentSpace I x) :
    g x (cov (metricGrad g χ) x u) v = g x u (cov (metricGrad g χ) x v) := by
  rw [g.apply_comm x u, ← covHessian_apply, ← covHessian_apply, covHessian_comm hcov hχ]

/-- The **pseudo-Riemannian wave / d'Alembertian operator** `□χ = div_cov (grad_g χ)`. -/
def boxOp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (χ : M → ℝ) (x : M) : ℝ :=
  divVec cov (metricGrad g χ) x

theorem boxOp_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (χ : M → ℝ) (x : M) :
    boxOp g cov χ x = divVec cov (metricGrad g χ) x := by rfl

/-- The wave operator `□χ` equals the metric trace of `covHessian g cov χ`. -/
theorem boxOp_eq_metricTrace_covHessian (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (χ : M → ℝ) (x : M) :
    boxOp g cov χ x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (covHessian g cov χ x).toBilinForm := by
  rw [boxOp_def, divVec_def,
    ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x)]
  rfl

/-- **Bochner / Ricci commutator identity (`∇^μ (∇_μ ∇_ν χ - g_{μν} □χ) = R_{νμ} ∇^μ χ`)**:
for any Levi-Civita connection `cov` of a smooth nondegenerate metric `g` and smooth scalar `χ`,
the divergence of `covHessian g cov χ - (boxOp g cov χ) • g` equals `Ric(grad χ, ·)`. -/
theorem divBilin_covHessian_sub_boxOp [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (x : M) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ covHessian g cov χ y - boxOp g cov χ y • g y) x z =
      cov.ricciTensor x (metricGrad g χ x) z := by
  let Z : Π y : M, TangentSpace I y := metricGrad g χ
  have hZ : CMDiff ∞ (T% Z) := contMDiff_metricGrad g hχ
  let Q : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := cov Z
  have hQ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y (Q y)) := by
    simpa [contMDiffOn_univ] using
      hcov.contMDiffOn le_rfl isOpen_univ (by simpa using hZ.contMDiffOn)
  have hQ_md : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y (Q y)) x :=
    hQ_smooth.mdifferentiableAt (by simp)
  have hbox_eq_tr : boxOp g cov χ =
      fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (Q y).toLinearMap :=
    funext fun y ↦ by rw [boxOp_def, divVec_def]
  have hbox_md : MDiffAt (boxOp g cov χ) x := hbox_eq_tr ▸ mdifferentiableAt_trace_clm hQ_md
  have hH_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ covHessian g cov χ y (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    g.mdifferentiableAt_apply (hQ_md.clm_bundle_apply hσ) hτ
  have hbg_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (boxOp g cov χ y • g y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    hbox_md.mul (g.mdifferentiableAt_apply hσ hτ)
  rw [divBilin_sub_of_mdiffAt g cov hH_md hbg_md z,
    hcov.isMetricCompatible.divBilin_eq_trace_hom hQ_md (fun _ _ _ ↦ rfl)
      (apply_cov_metricGrad_comm hcov hχ) z,
    divBilin_smul_metric hcov.isMetricCompatible hbox_md z]
  have htr_box : mvfderiv I (boxOp g cov χ) x z =
      LinearMap.trace ℝ (TangentSpace I x) (cov.hom cov Q x z).toLinearMap := by
    rw [hbox_eq_tr]; exact cov.mvfderiv_trace_eq_trace_hom hQ_md z
  rw [htr_box, ← map_sub]
  have hop : ((cov.hom cov Q x).toLinearMap₁₂.flip z - (cov.hom cov Q x z).toLinearMap) =
      (((cov.curvatureTensor x).flip z).flip (Z x)) := by
    ext u
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
    have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
    have h1 : (cov.hom cov Q x (U x) (W x)) =
        cov (fun y ↦ Q y (W y)) x (U x) - Q x (cov W x (U x)) :=
      cov.hom_apply cov hQ_md hWd (U x)
    have h2 : (cov.hom cov Q x (W x) (U x)) =
        cov (fun y ↦ Q y (U y)) x (W x) - Q x (cov U x (W x)) :=
      cov.hom_apply cov hQ_md hUd (W x)
    have htor := (cov.torsion_eq_zero_iff.1 hcov.torsion) hUd hWd
    have hcurv := (cov.curvatureTensor_apply x hU hW hZ).symm
    rw [cov.curvatureOperator_apply] at hcurv
    have hsub : (cov (fun y ↦ Q y (W y)) x (U x) - Q x (cov W x (U x))) -
        (cov (fun y ↦ Q y (U y)) x (W x) - Q x (cov U x (W x))) =
        (cov (fun y ↦ cov Z y (W y)) x (U x) - cov (fun y ↦ cov Z y (U y)) x (W x) -
          cov Z x (VectorField.mlieBracket I U W x)) := by
      dsimp only [Q]
      rw [← htor, map_sub]
      abel
    change cov.hom cov Q x (U x) (W x) - cov.hom cov Q x (W x) (U x) = _
    rw [h1, h2, hsub, hcurv]
    rfl
  rw [hop, ← cov.ricciTensor_apply, hcov.ricciTensor_comm]

/-- **Modified Measure Theory (MMT) field equations (`main.tex` Eqs. `(6.12)`–`(6.13)`)**
for a nondegenerate pseudo-Riemannian metric `g`, connection `cov`, coupling `κ`, integration
constant `M_const`, matter Lagrangian `Lm`, stress-energy tensor `T`, and state density `χ`. -/
structure IsMMTFieldEquations [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (κ M_const : ℝ) (Lm : M → ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (χ : M → ℝ) : Prop where
  /-- Tensor gravitational field equation `(6.12)`. -/
  tensor_eq : ∀ (x : M) (u v : TangentSpace I x),
    cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v =
      (κ / 2) * (T x u v + M_const * g x u v) +
        (1 / χ x) * (covHessian g cov χ x u v - boxOp g cov χ x * g x u v)
  /-- Scalar modified-measure equation `(6.13)` in spacetime dimension `D = finrank ℝ E`. -/
  scalar_eq : ∀ x : M,
    boxOp g cov χ x -
      (κ / ((Module.finrank ℝ E : ℝ) - 1)) *
        ((M_const + (1 / 2 : ℝ) * stressEnergyTrace g T x) +
          (((Module.finrank ℝ E : ℝ) - 2) / 2) * Lm x) * χ x = 0

private theorem trace_mmt_tensor_eq [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {κ M_const : ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {χ : M → ℝ} {x : M}
    (htens : ∀ u v : TangentSpace I x,
      cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v =
        (κ / 2) * (T x u v + M_const * g x u v) +
          (1 / χ x) * (covHessian g cov χ x u v - boxOp g cov χ x * g x u v)) :
    -(((Module.finrank ℝ E : ℝ) - 2) / 2) * g.scalarCurvature cov x =
      (κ / 2) * (stressEnergyTrace g T x + (Module.finrank ℝ E : ℝ) * M_const) -
        (((Module.finrank ℝ E : ℝ) - 1) / χ x) * boxOp g cov χ x := by
  have hfin : (Module.finrank ℝ (TangentSpace I x) : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
  set D : ℝ := (Module.finrank ℝ E : ℝ)
  set trT : ℝ := stressEnergyTrace g T x
  have hbilin : cov.ricciTensor x - ((1 / 2 : ℝ) * g.scalarCurvature cov x) • (g x).toBilinForm =
      (κ / 2) • ((T x).toBilinForm + M_const • (g x).toBilinForm) +
        (1 / χ x) • ((covHessian g cov χ x).toBilinForm - boxOp g cov χ x • (g x).toBilinForm) := by
    ext u v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply]
    linear_combination htens u v
  have htr := congrArg ((g x).toBilinForm.metricTrace (g.nondegenerate x)) hbilin
  simp only [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self, hfin,
    ← g.scalarCurvature_def] at htr
  rw [← stressEnergyTrace_def g T x, ← boxOp_eq_metricTrace_covHessian g cov χ x] at htr
  change g.scalarCurvature cov x - (1 / 2) * g.scalarCurvature cov x * D =
    (κ / 2) * (trT + M_const * D) +
      (1 / χ x) * (boxOp g cov χ x - boxOp g cov χ x * D) at htr
  linear_combination htr

/-- **Trace compatibility between `(6.12)` and `(6.13)`**: in dimension `D ≥ 3` (in particular
`D = 4`), assuming the tensor equation `(6.12)` at `x`, `κ ≠ 0`, and `χ x ≠ 0`, the scalar
equation `(6.13)` at `x` holds if and only if `(-1 / κ) R(x) + L_m(x) = M_const` — the exact
volume-constrained PLCB Euler-Lagrange equation! -/
theorem mmtScalarEquation_iff_lagrangian_eq_const [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hD : 3 ≤ Module.finrank ℝ E)
    {κ M_const : ℝ} (hκ : κ ≠ 0) (Lm : M → ℝ)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {χ : M → ℝ} {x : M} (hx : χ x ≠ 0)
    (htens : ∀ u v : TangentSpace I x,
      cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v =
        (κ / 2) * (T x u v + M_const * g x u v) +
          (1 / χ x) * (covHessian g cov χ x u v - boxOp g cov χ x * g x u v)) :
    (boxOp g cov χ x -
      (κ / ((Module.finrank ℝ E : ℝ) - 1)) *
        ((M_const + (1 / 2 : ℝ) * stressEnergyTrace g T x) +
          (((Module.finrank ℝ E : ℝ) - 2) / 2) * Lm x) * χ x = 0) ↔
      (-1 / κ) * g.scalarCurvature cov x + Lm x = M_const := by
  have htr := trace_mmt_tensor_eq g cov htens
  have hD3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hD
  set D : ℝ := (Module.finrank ℝ E : ℝ)
  set trT : ℝ := stressEnergyTrace g T x
  have hD1 : D - 1 ≠ 0 := by linarith
  have hD2 : D - 2 ≠ 0 := by linarith
  have hbox : boxOp g cov χ x =
      (χ x / (D - 1)) *
        ((κ / 2) * (trT + D * M_const) + ((D - 2) / 2) * g.scalarCurvature cov x) := by
    have h1 : (D - 1) * boxOp g cov χ x =
        χ x * ((κ / 2) * (trT + D * M_const) + ((D - 2) / 2) * g.scalarCurvature cov x) := by
      field_simp [hx] at htr ⊢; linarith
    field_simp [hD1]; linarith
  rw [hbox]
  have hfactor : (χ x / (D - 1)) *
      ((κ / 2) * (trT + D * M_const) + ((D - 2) / 2) * g.scalarCurvature cov x) -
      (κ / (D - 1)) * ((M_const + (1 / 2) * trT) + ((D - 2) / 2) * Lm x) * χ x =
      -(κ * χ x * (D - 2) / (2 * (D - 1))) *
        ((-1 / κ) * g.scalarCurvature cov x + Lm x - M_const) := by
    field_simp [hD1, hκ]; ring
  rw [hfactor, mul_eq_zero, sub_eq_zero]
  have hcoef : -(κ * χ x * (D - 2) / (2 * (D - 1))) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero hκ hx) hD2) (by linarith))
  simp [hcoef]

/-- **General Relativity compatibility criterion (`main.tex` L502)**: under `M_const = -2 Λ / κ`,
the MMT tensor equation `(6.12)` reduces to Einstein's field equation
`G_{μν} + Λ g_{μν} = (κ / 2) T_{μν}` if and only if `(1 / χ) (∇_μ ∇_ν χ - g_{μν} □χ) = 0`. -/
theorem mmtFieldEquations_gr_iff [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {κ Λ_eff : ℝ} (hκ : κ ≠ 0)
    (T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (χ : M → ℝ) (x : M) (u v : TangentSpace I x)
    (htens : cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v =
      (κ / 2) * (T x u v + (-2 * Λ_eff / κ) * g x u v) +
        (1 / χ x) * (covHessian g cov χ x u v - boxOp g cov χ x * g x u v)) :
    (cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v +
        Λ_eff * g x u v = (κ / 2) * T x u v) ↔
      (1 / χ x) * (covHessian g cov χ x u v - boxOp g cov χ x * g x u v) = 0 := by
  have hΛ : (κ / 2) * ((-2 * Λ_eff / κ) * g x u v) = -Λ_eff * g x u v := by field_simp [hκ]
  constructor <;> intro h <;> linarith

/-- **Constant state-density reduction (`main.tex` L502)**: if `χ(x) = c ≠ 0` is constant on `M`,
then `covHessian = 0` and `boxOp = 0`, and `(6.12)`–`(6.13)` reduce to Einstein's equations with
`(M_const + (1 / 2) T) + ((D - 2) / 2) L_m = 0`. -/
theorem mmtFieldEquations_of_const_chi [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hD : 2 ≤ Module.finrank ℝ E)
    {κ M_const c : ℝ} (hκ : κ ≠ 0) (hc : c ≠ 0) {Lm : M → ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hMMT : IsMMTFieldEquations g cov κ M_const Lm T (fun _ ↦ c)) (x : M) :
    covHessian g cov (fun _ ↦ c) x = 0 ∧
      boxOp g cov (fun _ ↦ c) x = 0 ∧
      (∀ u v, cov.ricciTensor x u v - (1 / 2 : ℝ) * g.scalarCurvature cov x * g x u v =
        (κ / 2) * (T x u v + M_const * g x u v)) ∧
      (M_const + (1 / 2 : ℝ) * stressEnergyTrace g T x) +
        (((Module.finrank ℝ E : ℝ) - 2) / 2) * Lm x = 0 := by
  have hgrad0 : metricGrad g (fun _ : M ↦ c) = 0 := by
    funext y; simp [metricGrad_def, mvfderiv_const]
  have hH0 : covHessian g cov (fun _ ↦ c) x = 0 := by
    rw [covHessian_def, hgrad0, cov.zero]; ext u v; simp
  have hbox0 : boxOp g cov (fun _ ↦ c) x = 0 := by
    rw [boxOp_def, hgrad0, divVec_zero]
  refine ⟨hH0, hbox0, fun u v ↦ ?_, ?_⟩
  · have ht := hMMT.tensor_eq x u v
    rw [hH0, hbox0] at ht; simpa using ht
  · have hs := hMMT.scalar_eq x
    rw [hbox0, zero_sub, neg_eq_zero] at hs
    have hD1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hD
      linarith
    have hkc : κ / ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := div_ne_zero hκ hD1
    rcases mul_eq_zero.1 hs with hmul | hc0
    · exact (mul_eq_zero.1 hmul).resolve_left hkc
    · exact absurd hc0 hc

/-- **Intrinsic non-conservation of matter stress-energy (`\eqref{eq:nonconservation}`,
Eq. `(6.14)`)**: for any solution of `IsMMTFieldEquations` in dimension `D ≥ 3` with `κ ≠ 0` and
`χ(x) ≠ 0`, `∇^μ T_{μν} = -(T(grad χ, ·) + L_m dχ) / χ`. -/
theorem IsMMTFieldEquations.divBilin_stressEnergy_eq [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (hD : 3 ≤ Module.finrank ℝ E)
    {κ M_const : ℝ} (hκ : κ ≠ 0) {Lm : M → ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) {x : M} (hx : χ x ≠ 0)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (hMMT : IsMMTFieldEquations g cov κ M_const Lm T χ) (z : TangentSpace I x) :
    g.divBilin cov T x z = -(T x (metricGrad g χ x) z + Lm x * mvfderiv I χ x z) / χ x := by
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ covHessian g cov χ y - boxOp g cov χ y • g y
  have heq_global : einsteinTensor g cov =
      fun y ↦ (κ / 2) • (T y + M_const • g y) + (1 / χ y) • B y := by
    funext y; ext u v
    dsimp only [B]
    rw [einsteinTensor_apply, hMMT.tensor_eq y u v]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hQ_md : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y (cov (metricGrad g χ) y)) x := by
    have hsm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun w ↦ TangentSpace I w →L[ℝ] TangentSpace I w) y (cov (metricGrad g χ) y)) := by
      simpa [contMDiffOn_univ] using hcov.contMDiffOn le_rfl isOpen_univ
        (by simpa using (contMDiff_metricGrad g hχ).contMDiffOn)
    exact hsm.mdifferentiableAt (by simp)
  have hbox_md : MDiffAt (boxOp g cov χ) x := by
    have heq : boxOp g cov χ =
        fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (cov (metricGrad g χ) y).toLinearMap :=
      funext fun y ↦ by rw [boxOp_def, divVec_def]
    exact heq ▸ mdifferentiableAt_trace_clm hQ_md
  have hB_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    (g.mdifferentiableAt_apply (hQ_md.clm_bundle_apply hσ) hτ).sub
      (hbox_md.mul (g.mdifferentiableAt_apply hσ hτ))
  have hTM_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (T y + M_const • g y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦
    (hT hσ hτ).add (mdifferentiableAt_const.mul (g.mdifferentiableAt_apply hσ hτ))
  have hχ_md : MDiffAt χ x := hχ.mdifferentiableAt (by simp)
  have hinv_md : MDiffAt (fun y ↦ 1 / χ y) x := mdifferentiableAt_const.div hχ_md hx
  have hgrad_const : g.sharp x (mvfderiv I (fun _ : M ↦ κ / 2) x) = 0 := by
    simp [mvfderiv_const]
  have hdiv0 := divBilin_einsteinTensor_eq_zero_apply hcov x z
  rw [heq_global,
    divBilin_add_of_mdiffAt g cov (fun _ _ h₁ h₂ ↦ mdifferentiableAt_const.mul (hTM_md h₁ h₂))
      (fun _ _ h₁ h₂ ↦ hinv_md.mul (hB_md h₁ h₂)) z,
    divBilin_fun_smul g cov mdifferentiableAt_const hTM_md z, hgrad_const,
    divBilin_add_of_mdiffAt g cov hT
      (fun _ _ h₁ h₂ ↦ mdifferentiableAt_const.mul (g.mdifferentiableAt_apply h₁ h₂)) z,
    divBilin_smul_metric hcov.isMetricCompatible mdifferentiableAt_const z,
    divBilin_fun_smul g cov hinv_md hB_md z,
    show g.sharp x (mvfderiv I (fun y ↦ 1 / χ y) x) =
      (-(1 / χ x ^ 2)) • metricGrad g χ x from metricGrad_inv_comp g hχ_md hx,
    divBilin_covHessian_sub_boxOp hcov hχ x z] at hdiv0
  simp only [mvfderiv_const, map_zero, zero_apply, add_zero, zero_add, map_smul,
    smul_apply, smul_eq_mul] at hdiv0
  have hlag := (mmtScalarEquation_iff_lagrangian_eq_const g cov hD hκ Lm T hx
    (hMMT.tensor_eq x)).1 (hMMT.scalar_eq x)
  have htens_grad := hMMT.tensor_eq x (metricGrad g χ x) z
  rw [apply_metricGrad] at htens_grad
  have hB_val : B x (metricGrad g χ x) z =
      covHessian g cov χ x (metricGrad g χ x) z - boxOp g cov χ x * mvfderiv I χ x z := by
    simp only [B, sub_apply, smul_apply, apply_metricGrad, smul_eq_mul]
  rw [hB_val] at hdiv0
  have hclear : χ x ^ 2 *
      ((κ / 2) * g.divBilin cov T x z +
        (-(1 / χ x ^ 2) *
            (covHessian g cov χ x (metricGrad g χ x) z - boxOp g cov χ x * mvfderiv I χ x z) +
          (1 / χ x) * cov.ricciTensor x (metricGrad g χ x) z)) = 0 := by
    rw [hdiv0, mul_zero]
  have hnum : (κ * χ x / 2) *
      (χ x * g.divBilin cov T x z + (T x (metricGrad g χ x) z + Lm x * mvfderiv I χ x z)) = 0 := by
    have ht := congrArg (fun t ↦ χ x * t) htens_grad
    have hmul := congrArg (fun t ↦ κ * mvfderiv I χ x z * t) hlag
    field_simp [hx, hκ] at hclear ht hmul ⊢
    linear_combination hclear - ht + χ x * hmul
  have hcoef : κ * χ x / 2 ≠ 0 := div_ne_zero (mul_ne_zero hκ hx) two_ne_zero
  have hlin := (mul_eq_zero.1 hnum).resolve_left hcoef
  exact eq_div_of_mul_eq hx (by linear_combination hlin)

/-- **Hilbert-derivative form of stress-energy non-conservation (`\eqref{eq:nonconservation}`,
Eq. `(6.14)` verbatim)**: when `T_{μν} = 2 (∂L_m / ∂g^{μν}) - L_m g_{μν}`, the MMT field equations
imply `∇^μ T_{μν} = -2 (∂L_m / ∂g^{μν}) g^{μα} ∇_α (ln χ)`. -/
theorem IsMMTFieldEquations.divBilin_stressEnergy_eq_hilbert [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (hD : 3 ≤ Module.finrank ℝ E)
    {κ M_const : ℝ} (hκ : κ ≠ 0) {Lm : M → ℝ}
    {T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) {x : M} (hx : 0 < χ x)
    (hT : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ T y (σ y) (τ y)) x)
    (dLm_dg : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hhilb : ∀ u v, T x u v = 2 * dLm_dg u v - Lm x * g x u v)
    (hMMT : IsMMTFieldEquations g cov κ M_const Lm T χ) (z : TangentSpace I x) :
    g.divBilin cov T x z = -2 * dLm_dg (metricGrad g (Real.log ∘ χ) x) z := by
  rw [hMMT.divBilin_stressEnergy_eq hcov hD hκ hχ hx.ne' hT z,
    metricGrad_log_comp g (hχ.mdifferentiableAt (by simp)) hx,
    hhilb (metricGrad g χ x) z, apply_metricGrad]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [hx.ne']; ring

/-- **Non-vacuity witness on flat 4D Minkowski spacetime `(ℝ⁴, η)`**: for `g = minkowskiMetric 3`
with its Levi-Civita connection `cov`, smooth positive state density `χ(x) = x₀² + x₁² + 1 > 0`,
and smooth stress-energy tensor `T`, `IsMMTFieldEquations` holds while `∇^μ T_{μν}` is strictly
nonzero. -/
theorem exists_mmt_nonconserved_minkowski :
    let F := MinkowskiSpace 3
    let I₀ := 𝓘(ℝ, F)
    let g := minkowskiMetric 3
    let cov := g.leviCivitaConnection
    ∃ (χ : F → ℝ)
      (T : (p : F) → TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ)
      (p : F) (z : TangentSpace I₀ p)
      (_ : ContMDiffCovariantDerivative cov ∞),
      ContMDiff I₀ 𝓘(ℝ) ∞ χ ∧ (∀ q, 0 < χ q) ∧
      IsMMTFieldEquations g cov 2 0 (fun _ ↦ 0) T χ ∧ g.divBilin cov T p z ≠ 0 := by
  let F := MinkowskiSpace 3
  let I₀ := 𝓘(ℝ, F)
  let g := minkowskiMetric 3
  let cov := g.leviCivitaConnection
  have hcov : g.IsLeviCivitaConnection cov := g.isLeviCivitaConnection_leviCivitaConnection
  let _ : ContMDiffCovariantDerivative cov ∞ := hcov.contMDiffCovariantDerivative le_rfl
  let c₀ : F →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let c₁ : F →L[ℝ] ℝ := (EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let χ : F → ℝ := fun q ↦ c₀ q ^ 2 + c₁ q ^ 2 + 1
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((c₀.contDiff.pow 2).add (c₁.contDiff.pow 2)).add contDiff_const
  have hχ : ContMDiff I₀ 𝓘(ℝ) ∞ χ := contMDiff_iff_contDiff.2 hχ_cd
  have hχ_pos : ∀ q : F, 0 < χ q := fun q ↦ by dsimp [χ]; positivity
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let G0 : F →L[ℝ] F :=
    (-2 : ℝ) • c₀.smulRight ((1 : ℝ), 0) + (2 : ℝ) • c₁.smulRight (0, e 1)
  let H₀ : F →L[ℝ] F →L[ℝ] ℝ :=
    (2 : ℝ) • (c₀.smulRight c₀ + c₁.smulRight c₁)
  have hfderiv_χ (q : F) : HasFDerivAt χ ((2 * c₀ q) • c₀ + (2 * c₁ q) • c₁) q := by
    have hd0 : HasFDerivAt (fun r : F ↦ c₀ r ^ 2) ((2 * c₀ q) • c₀) q := by
      have hm := (c₀.hasFDerivAt (x := q)).mul (c₀.hasFDerivAt (x := q))
      have hsq : (fun r : F ↦ c₀ r ^ 2) = fun r ↦ c₀ r * c₀ r := funext fun r ↦ sq (c₀ r)
      have hfd : (c₀ q • c₀ + c₀ q • c₀ : F →L[ℝ] ℝ) = (2 * c₀ q) • c₀ :=
        ContinuousLinearMap.ext fun w ↦ by
          change c₀ q * c₀ w + c₀ q * c₀ w = (2 * c₀ q) * c₀ w; ring
      rw [hsq, ← hfd]; exact hm
    have hd1 : HasFDerivAt (fun r : F ↦ c₁ r ^ 2) ((2 * c₁ q) • c₁) q := by
      have hm := (c₁.hasFDerivAt (x := q)).mul (c₁.hasFDerivAt (x := q))
      have hsq : (fun r : F ↦ c₁ r ^ 2) = fun r ↦ c₁ r * c₁ r := funext fun r ↦ sq (c₁ r)
      have hfd : (c₁ q • c₁ + c₁ q • c₁ : F →L[ℝ] ℝ) = (2 * c₁ q) • c₁ :=
        ContinuousLinearMap.ext fun w ↦ by
          change c₁ q * c₁ w + c₁ q * c₁ w = (2 * c₁ q) * c₁ w; ring
      rw [hsq, ← hfd]; exact hm
    exact (hd0.add hd1).add_const (1 : ℝ)
  have hG0_fst (w : F) : (G0 w).1 = -2 * w.1 := by
    change (-2 : ℝ) * (w.1 * (1 : ℝ)) + (2 : ℝ) * (w.2 1 * (0 : ℝ)) = -2 * w.1; ring
  have hG0_snd (w : F) : (G0 w).2 = (2 * w.2 1) • e 1 := by
    ext i
    change (-2 : ℝ) * (w.1 * (0 : EuclideanSpace ℝ (Fin 3)) i) + (2 : ℝ) * (w.2 1 * e 1 i) =
      ((2 * w.2 1) • e 1) i
    simp [PiLp.smul_apply, smul_eq_mul]; ring
  have hH0_apply (u v : F) : H₀ u v = 2 * (u.1 * v.1 + u.2 1 * v.2 1) := by
    change 2 * (u.1 * v.1 + u.2 1 * v.2 1) = 2 * (u.1 * v.1 + u.2 1 * v.2 1); rfl
  have hgrad_eq : ∀ q : F, metricGrad g χ q = (tangentSpaceCastModel I₀ q).symm (G0 q) := fun q ↦ by
    rw [metricGrad_def, eq_comm, g.eq_sharp_iff]
    intro v
    rw [mvfderiv_eq_fderiv, (hfderiv_χ q).fderiv, minkowskiMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    change inner ℝ (G0 q).2 (tangentSpaceCastModel I₀ q v).2 -
        (G0 q).1 * (tangentSpaceCastModel I₀ q v).1 =
      2 * c₀ q * c₀ (tangentSpaceCastModel I₀ q v) + 2 * c₁ q * c₁ (tangentSpaceCastModel I₀ q v)
    rw [hG0_fst, hG0_snd, inner_smul_left]
    have he1 : inner ℝ (e 1) (tangentSpaceCastModel I₀ q v).2 =
        (tangentSpaceCastModel I₀ q v).2 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [e, EuclideanSpace.basisFun_apply]
    rw [he1]
    change (2 * q.2 1) * v.2 1 - (-2 * q.1) * v.1 = 2 * q.1 * v.1 + 2 * q.2 1 * v.2 1
    ring
  have hG_eq : metricGrad g χ =
      fun q ↦ (tangentSpaceCastModel I₀ q).symm (G0 q) := funext hgrad_eq
  have hcov_G : ∀ (q : F) (u : TangentSpace I₀ q),
      cov (fun r : F ↦ (tangentSpaceCastModel I₀ r).symm (G0 r)) q u =
        (tangentSpaceCastModel I₀ q).symm (G0 (tangentSpaceCastModel I₀ q u)) := by
    intro q u
    let s₁ : Π r : F, TangentSpace I₀ r := fun r ↦ (tangentSpaceCastModel I₀ r).symm ((1 : ℝ), 0)
    let s₂ : Π r : F, TangentSpace I₀ r := fun r ↦ (tangentSpaceCastModel I₀ r).symm (0, e 1)
    let f₁ : F → ℝ := fun r ↦ (-2 : ℝ) * c₀ r
    let f₂ : F → ℝ := fun r ↦ (2 : ℝ) * c₁ r
    have hs₁ : MDifferentiableAt I₀ I₀.tangent (T% s₁) q :=
      (minkowskiTimeOrientation 3).timeField.contMDiff_toFun.mdifferentiableAt (by simp)
    have hs₂ : MDifferentiableAt I₀ I₀.tangent (T% s₂) q := by
      have hs : ContMDiff I₀ (I₀.prod I₀) ∞ (fun y : F ↦ TotalSpace.mk' F y (s₂ y)) :=
        fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
          (contMDiffAt_const (c := ((0 : ℝ), e 1))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by
              change ((trivializationAt F (TangentSpace I₀) x₀) ⟨y, s₂ y⟩).2 = (0, e 1)
              rw [trivializationAt_model_space_apply]; rfl)
      exact hs.mdifferentiableAt (by simp)
    have hf₁ : MDifferentiableAt I₀ 𝓘(ℝ) f₁ q :=
      ((-2 : ℝ) • c₀).differentiableAt.mdifferentiableAt
    have hf₂ : MDifferentiableAt I₀ 𝓘(ℝ) f₂ q :=
      ((2 : ℝ) • c₁).differentiableAt.mdifferentiableAt
    have hlin : (fun r : F ↦ (tangentSpaceCastModel I₀ r).symm (G0 r)) = f₁ • s₁ + f₂ • s₂ := by
      funext r
      apply (tangentSpaceCastModel I₀ r).injective
      change G0 r = f₁ r • ((1 : ℝ), 0) + f₂ r • ((0 : ℝ), e 1)
      apply Prod.ext
      · rw [hG0_fst]; change -2 * r.1 = (-2 * r.1) * 1 + (2 * r.2 1) * 0; ring
      · rw [hG0_snd]; change (2 * r.2 1) • e 1 = ((-2 * r.1) • (0 : EuclideanSpace ℝ (Fin 3))) +
          (2 * r.2 1) • e 1
        rw [smul_zero, zero_add]
    have hpar₁ : cov s₁ q = 0 := minkowski3_leviCivita_parallel ((1 : ℝ), 0) q
    have hpar₂ : cov s₂ q = 0 := minkowski3_leviCivita_parallel (0, e 1) q
    rw [hlin, cov.isCovariantDerivativeOnUniv.add (hf₁.smul_section hs₁) (hf₂.smul_section hs₂),
      add_apply, cov.isCovariantDerivativeOnUniv.leibniz hs₁ hf₁,
      cov.isCovariantDerivativeOnUniv.leibniz hs₂ hf₂, hpar₁, hpar₂]
    simp only [zero_apply, smul_zero, add_apply, ContinuousLinearMap.smulRight_apply]
    have hdf₁ : mvfderiv I₀ f₁ q u = -2 * u.1 := by
      rw [mvfderiv_eq_fderiv]
      have h := (c₀.hasFDerivAt (x := q)).const_mul (-2 : ℝ)
      exact (DFunLike.congr_fun h.fderiv u).trans rfl
    have hdf₂ : mvfderiv I₀ f₂ q u = 2 * u.2 1 := by
      rw [mvfderiv_eq_fderiv]
      have h := (c₁.hasFDerivAt (x := q)).const_mul (2 : ℝ)
      exact (DFunLike.congr_fun h.fderiv u).trans rfl
    rw [hdf₁, hdf₂]
    apply (tangentSpaceCastModel I₀ q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · rw [hG0_fst]
      simp only [zero_add, map_add, map_smul, s₁, s₂, ContinuousLinearEquiv.apply_symm_apply]
      change (-2 * u.1) * 1 + (2 * u.2 1) * 0 = -2 * u.1; ring
    · rw [hG0_snd]; ext i
      simp only [zero_add, map_add, map_smul, s₁, s₂, ContinuousLinearEquiv.apply_symm_apply]
      change (-2 * u.1) * (0 : EuclideanSpace ℝ (Fin 3)) i + (2 * u.2 1) * (e 1) i =
        2 * u.2 1 * (e 1) i
      simp only [PiLp.zero_apply, mul_zero, zero_add]
  have hH_eq : ∀ (q : F) (u v : TangentSpace I₀ q),
      covHessian g cov χ q u v =
        H₀ (tangentSpaceCastModel I₀ q u) (tangentSpaceCastModel I₀ q v) := by
    intro q u v
    rw [covHessian_apply, hG_eq, hcov_G q u, minkowskiMetric_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [hG0_fst, hG0_snd, hH0_apply, inner_smul_left]
    have he1 : inner ℝ (e 1) (tangentSpaceCastModel I₀ q v).2 =
        (tangentSpaceCastModel I₀ q v).2 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [e, EuclideanSpace.basisFun_apply]
    rw [he1]
    change (2 * u.2 1) * v.2 1 - (-2 * u.1) * v.1 = 2 * (u.1 * v.1 + u.2 1 * v.2 1)
    ring
  have hbox_eq : ∀ q : F, boxOp g cov χ q = 0 := fun q ↦ by
    let Fq := minkowskiFrame 3 q
    let b := Fq.basis (isLorentzianMetric_minkowskiMetric 3)
    let ε : Option (Fin 3) → ℝ := Option.elim' (-1) (fun _ ↦ 1)
    have hε : ∀ i, ε i ^ 2 = 1 := fun i ↦ by cases i <;> norm_num [ε]
    have hb : ∀ i j, (g q).toBilinForm (b i) (b j) = if i = j then ε i else 0 := fun i j ↦ by
      cases i with
      | none =>
        cases j with
        | none =>
          simp only [b, Fq.basis_apply, Fq.vec_none, ε, Option.elim'_none, ↓reduceIte,
            ContinuousLinearMap.toBilinForm_apply]
          exact Fq.timelike_sq
        | some j =>
          simp only [b, Fq.basis_apply, Fq.vec_none, Fq.vec_some,
            ContinuousLinearMap.toBilinForm_apply, reduceCtorEq, ↓reduceIte]
          exact Fq.timelike_ortho j
      | some i =>
        cases j with
        | none =>
          simp only [b, Fq.basis_apply, Fq.vec_some, Fq.vec_none,
            ContinuousLinearMap.toBilinForm_apply, reduceCtorEq, ↓reduceIte]
          rw [g.apply_comm]
          exact Fq.timelike_ortho i
        | some j =>
          simp only [b, Fq.basis_apply, Fq.vec_some, ContinuousLinearMap.toBilinForm_apply,
            Option.some.injEq, ε, Option.elim'_some]
          exact Fq.spacelike_ortho i j
    rw [boxOp_eq_metricTrace_covHessian,
      LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate q) _ b ε hε hb]
    simp only [Fintype.sum_option, ε, Option.elim'_none, Option.elim'_some, one_mul, neg_one_mul,
      ContinuousLinearMap.toBilinForm_apply, hH_eq q, b, Fq.basis_apply, Fq.vec_none, Fq.vec_some,
      hH0_apply, Fin.sum_univ_three]
    dsimp only [Fq]
    rw [minkowskiFrame_timelike_cast, minkowskiFrame_spacelike_cast, minkowskiFrame_spacelike_cast,
      minkowskiFrame_spacelike_cast]
    simp
  let T : (q : F) → TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ :=
    fun q ↦ (-(1 / χ q)) •
      ((H₀ : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ))
  have hT_apply (q : F) (u v : TangentSpace I₀ q) :
      T q u v = -(1 / χ q) * H₀ (tangentSpaceCastModel I₀ q u) (tangentSpaceCastModel I₀ q v) := rfl
  have hcurv0 : ∀ q : F, cov.curvatureTensor q = 0 :=
    minkowski3_leviCivita_curvatureTensor_eq_zero
  have hRic0 : ∀ q : F, cov.ricciTensor q = 0 := fun q ↦
    cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero q (hcurv0 q)
  have hR0 : ∀ q : F, g.scalarCurvature cov q = 0 := fun q ↦
    g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov q (hcurv0 q)
  have hfin4 : 3 ≤ Module.finrank ℝ F := by
    change 3 ≤ Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3))
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  have htens_all : ∀ (q : F) (u v : TangentSpace I₀ q),
      cov.ricciTensor q u v - (1 / 2 : ℝ) * g.scalarCurvature cov q * g q u v =
        (2 / 2) * (T q u v + 0 * g q u v) +
          (1 / χ q) * (covHessian g cov χ q u v - boxOp g cov χ q * g q u v) := fun q u v ↦ by
    rw [hRic0 q, hR0 q, hT_apply, hH_eq q, hbox_eq q]
    simp only [LinearMap.zero_apply, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  have hMMT : IsMMTFieldEquations g cov 2 0 (fun _ ↦ 0) T χ :=
    ⟨htens_all, fun q ↦ (mmtScalarEquation_iff_lagrangian_eq_const g cov hfin4 (by norm_num)
      (fun _ ↦ 0) T (hχ_pos q).ne' (htens_all q)).2 (by rw [hR0 q]; ring)⟩
  let p₀ : F := (1, 0)
  let z₀ : TangentSpace I₀ p₀ := (tangentSpaceCastModel I₀ p₀).symm (1, 0)
  have hT_md : ∀ ⦃σ τ : Π y : F, TangentSpace I₀ y⦄,
      MDifferentiableAt I₀ I₀.tangent (T% σ) p₀ → MDifferentiableAt I₀ I₀.tangent (T% τ) p₀ →
      MDifferentiableAt I₀ 𝓘(ℝ) (fun y ↦ T y (σ y) (τ y)) p₀ := fun σ τ hσ hτ ↦ by
    have hfσ : DifferentiableAt ℝ σ p₀ := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ
    have hfτ : DifferentiableAt ℝ τ p₀ := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hτ
    have hH_md : MDifferentiableAt I₀ 𝓘(ℝ) (fun y ↦ H₀ (σ y) (τ y)) p₀ :=
      ((H₀.isBoundedBilinearMap.hasFDerivAt (p := (σ p₀, τ p₀))).comp p₀
        (hfσ.hasFDerivAt.prodMk hfτ.hasFDerivAt)).differentiableAt.mdifferentiableAt
    have hinv_md : MDifferentiableAt I₀ 𝓘(ℝ) (fun y ↦ -(1 / χ y)) p₀ :=
      ((mdifferentiableAt_const (c := (1 : ℝ))).div (hχ.mdifferentiableAt (by simp))
        (hχ_pos p₀).ne').neg
    exact hinv_md.mul hH_md
  refine ⟨χ, T, p₀, z₀, _, hχ, hχ_pos, hMMT, ?_⟩
  rw [hMMT.divBilin_stressEnergy_eq hcov hfin4 (by norm_num) hχ (hχ_pos p₀).ne' hT_md z₀,
    hgrad_eq p₀, hT_apply]
  have hχ_val : χ p₀ = 2 := by
    change (1 : ℝ) ^ 2 + ((0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 + 1 = 2; norm_num
  have hH_val : H₀ (tangentSpaceCastModel I₀ p₀ ((tangentSpaceCastModel I₀ p₀).symm (G0 p₀)))
      (tangentSpaceCastModel I₀ p₀ z₀) = -4 := by
    change H₀ (G0 (1, 0)) (1, 0) = -4
    rw [hH0_apply, hG0_fst, hG0_snd]; norm_num
  have hLm0 : (0 : ℝ) * mvfderiv I₀ χ p₀ z₀ = 0 := zero_mul _
  rw [hH_val, hχ_val, hLm0]
  norm_num

end MMTFieldEquations

end Papers.arxiv_2407_13317
end
