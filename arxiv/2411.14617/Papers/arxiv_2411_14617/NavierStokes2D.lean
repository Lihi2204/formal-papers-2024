module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Box

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# 2D Navier–Stokes Streamfunction–Vorticity Formulation on the Unit Square

This module formalizes the continuous-space 2D incompressible Navier–Stokes streamfunction–vorticity
formulation on the unit square $(0, 1)^2$, the weak Dirichlet Poisson inverse $H = \Delta^{-1}$,
velocity magnitude scaling, and the Hurricane Ivan Reynolds-number setup, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2411_14617.unitSquareDomain`, `Papers.arxiv_2411_14617.unitSquareBox`:
  open unit square $(0, 1)^2$ via `TauCeti.PDE.boxDomain` and closed unit square $[0, 1]^2$,
  linked via interior, closure, frontier, ball enclosure, and unit area.
* `Papers.arxiv_2411_14617.partialDeriv`, `Papers.arxiv_2411_14617.spatialDiv`,
  `Papers.arxiv_2411_14617.spatialGrad`: coordinate partial derivatives, divergence, gradient,
  and Laplacian identities on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2411_14617.streamVel`, `Papers.arxiv_2411_14617.vorticity`: velocity field
  $(u, v) = (\psi_y, -\psi_x)$ and scalar vorticity $\omega = v_x - u_y = -\Delta \psi$, with
  classical incompressibility (`isClassicalDivergenceFreeOn_streamVel`).
* `Papers.arxiv_2411_14617.dirichletPoissonInv`: weak Dirichlet inverse $H = \Delta^{-1}$ on
  `unitSquareDomain`, with linearity (`dirichletPoissonInv_add`, `dirichletPoissonInv_smul`) and
  classical identification `value_ae_eq_neg_dirichletPoissonInv_of_contDiffOn`.
* `Papers.arxiv_2411_14617.IsStreamVorticityNS`: classical streamfunction–vorticity 2D
  Navier–Stokes system on $(0, 1)^2 \times (0, T]$, equivalence with the Poisson-eliminated
  vorticity equation (`IsStreamVorticityNS.eq_poisson_evolution_iff`), velocity maximum norm
  `velMaxNorm`, `reynoldsNumber`, `intensityRescale`, and `unitBoxSineMode` witness.

## Source correspondence

* `\label{eq:0}`, `\label{eq:0.01}`: `streamVel`, `vorticity`, `dirichletPoissonInv`,
  `IsStreamVorticityNS`, `IsStreamVorticityNS.eq_poisson_evolution_iff`.
* `\label{eq:0.1}`, `\label{eq:0.2}`: `velMaxNorm`, `reynoldsNumber`, `intensityRescale`,
  `rescaled_velMaxNorm_and_reynolds`, `hurricaneIvan_reynolds_eq`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Real ContDiff Gradient
open InnerProductSpace Laplacian MeasureTheory Set Metric Filter Topology

namespace Papers.arxiv_2411_14617

/-! ### 1. Unit Square Box and Domain Geometry -/

section UnitSquareGeometry

/-- Open unit square $(0, 1)^2$ in `EuclideanSpace ℝ (Fin 2)` via `TauCeti.PDE.boxDomain`. -/
@[expose] def unitSquareDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.boxDomain (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)

/-- Unfolding identity for `unitSquareDomain`. -/
theorem unitSquareDomain_def :
    unitSquareDomain = TauCeti.PDE.boxDomain (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl

/-- Membership characterization for `unitSquareDomain`. -/
@[simp, grind =]
theorem mem_unitSquareDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareDomain ↔ ∀ i : Fin 2, 0 < x i ∧ x i < 1 :=
  TauCeti.PDE.mem_boxDomain

/-- Closed unit square $[0, 1]^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitSquareBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1}

/-- Unfolding identity for `unitSquareBox`. -/
theorem unitSquareBox_def :
    unitSquareBox = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1} := rfl

/-- Membership characterization for `unitSquareBox`. -/
@[simp, grind =]
theorem mem_unitSquareBox_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareBox ↔ ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

private lemma unitSquareBox_eq_preimage :
    unitSquareBox =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
        (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitSquareBox_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
    forall_true_left]
  rfl

private lemma unitSquareDomain_eq_preimage :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
        (Set.univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
  ext x
  simp only [SetLike.mem_coe, mem_unitSquareDomain_iff, Set.mem_preimage, Set.mem_pi,
    Set.mem_univ, Set.mem_Ioo, forall_true_left]
  rfl

/-- `unitSquareBox` is compact. -/
theorem isCompact_unitSquareBox : IsCompact unitSquareBox := by
  rw [unitSquareBox_eq_preimage]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `unitSquareBox` is closed. -/
theorem isClosed_unitSquareBox : IsClosed unitSquareBox :=
  isCompact_unitSquareBox.isClosed

/-- The interior of `unitSquareBox` equals `unitSquareDomain`. -/
@[simp]
theorem interior_unitSquareBox :
    interior unitSquareBox = (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitSquareBox_eq_preimage, unitSquareDomain_eq_preimage,
    ← (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

/-- The closure of `unitSquareDomain` equals `unitSquareBox`. -/
@[simp]
theorem closure_unitSquareDomain :
    closure (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = unitSquareBox := by
  rw [unitSquareDomain_eq_preimage, unitSquareBox_eq_preimage,
    ← (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.preimage_closure, closure_pi_set]
  simp only [closure_Ioo zero_ne_one]

/-- `unitSquareDomain` and `unitSquareBox` share the same topological frontier. -/
theorem frontier_unitSquareDomain_eq_frontier_unitSquareBox :
    frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      frontier unitSquareBox := by
  rw [frontier, frontier, closure_unitSquareDomain, unitSquareDomain.isOpen.interior_eq,
    interior_unitSquareBox, isClosed_unitSquareBox.closure_eq]

/-- `unitSquareBox` is contained in the open ball `Metric.ball 0 2`. -/
theorem unitSquareBox_subset_ball_two :
    unitSquareBox ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num),
    Fin.sum_univ_two]
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [(mem_unitSquareBox_iff x).mp hx 0]
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [(mem_unitSquareBox_iff x).mp hx 1]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- `unitSquareDomain` is contained in `Metric.ball 0 2`. -/
theorem unitSquareDomain_subset_ball_two :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
  (interior_unitSquareBox ▸ interior_subset).trans unitSquareBox_subset_ball_two

/-- `unitSquareDomain` is bounded. -/
theorem isBounded_unitSquareDomain :
    Bornology.IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  TauCeti.PDE.isBounded_boxDomain _ _

/-- `unitSquareDomain` is nonempty. -/
theorem nonempty_unitSquareDomain :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by
    rw [SetLike.mem_coe, mem_unitSquareDomain_iff]; intro i; fin_cases i <;> norm_num⟩

private lemma measure_coord_eq_const_zero (j : Fin 2) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x j = c} = 0 := by
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) j
  have hmpe : MeasurePreserving e volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin 1 → ℝ))) := by
    rw [← Measure.volume_eq_prod]; exact volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) j
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x j = c} = Φ ⁻¹' (e ⁻¹' ({c} ×ˢ univ)) := by
    ext x; simp [Φ, e]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (((measurableSet_singleton _).prod MeasurableSet.univ).preimage
        e.measurable).nullMeasurableSet,
    hmpe.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The boundary `unitSquareBox \ unitSquareDomain` has Lebesgue measure zero. -/
theorem measure_unitSquareBox_diff_unitSquareDomain :
    volume (unitSquareBox \ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) =
      0 := by
  have hsub : unitSquareBox \ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} ∪ {x | x 0 = 1}) ∪
      ({x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∪ {x | x 1 = 1}) := by
    intro x hx
    have hx_box := (mem_unitSquareBox_iff x).mp hx.1
    have hx_not : ¬∀ i : Fin 2, 0 < x i ∧ x i < 1 := by
      simpa [mem_unitSquareDomain_iff] using hx.2
    push Not at hx_not
    obtain ⟨i, hi⟩ := hx_not
    fin_cases i
    · by_cases h0 : 0 < x 0
      · exact Or.inl (Or.inr (le_antisymm (hx_box 0).2 (hi h0)))
      · exact Or.inl (Or.inl (le_antisymm (not_lt.mp h0) (hx_box 0).1))
    · by_cases h1 : 0 < x 1
      · exact Or.inr (Or.inr (le_antisymm (hx_box 1).2 (hi h1)))
      · exact Or.inr (Or.inl (le_antisymm (not_lt.mp h1) (hx_box 1).1))
  exact measure_mono_null hsub (measure_union_null
    (measure_union_null (measure_coord_eq_const_zero 0 0) (measure_coord_eq_const_zero 0 1))
    (measure_union_null (measure_coord_eq_const_zero 1 0) (measure_coord_eq_const_zero 1 1)))

/-- `unitSquareDomain` and `unitSquareBox` agree a.e. under Lebesgue volume. -/
theorem unitSquareDomain_ae_eq_unitSquareBox :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] unitSquareBox := by
  refine ae_eq_set.mpr ⟨?_, measure_unitSquareBox_diff_unitSquareDomain⟩
  rw [sdiff_eq_empty.mpr (interior_unitSquareBox ▸ interior_subset), measure_empty]

/-- Volume restriction to `unitSquareBox` equals restriction to `unitSquareDomain`. -/
theorem restrict_unitSquareBox_eq_unitSquareDomain :
    volume.restrict unitSquareBox =
      volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  Measure.restrict_congr_set unitSquareDomain_ae_eq_unitSquareBox.symm

/-- Lebesgue measure of `unitSquareDomain` equals `1`. -/
@[simp]
theorem volume_unitSquareDomain :
    volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (univ.pi fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) =
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; simp [mem_unitSquareDomain_iff]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioo]
  norm_num

/-- Real Lebesgue area of `unitSquareDomain` equals `1`. -/
@[simp]
theorem volume_real_unitSquareDomain :
    volume.real (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  simp [Measure.real]

/-- Real Lebesgue area of `unitSquareBox` equals `1`. -/
@[simp]
theorem volume_real_unitSquareBox : volume.real unitSquareBox = 1 := by
  rw [measureReal_def, ← measure_congr unitSquareDomain_ae_eq_unitSquareBox,
    volume_unitSquareDomain, ENNReal.toReal_one]

end UnitSquareGeometry

/-! ### 2. Spatial Partial Derivatives, Divergence, Gradient, and Laplacian -/

section SpatialCalculus

/-- Coordinate partial derivative $\partial_i f(x) = Df(x)(e_i)$ on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Unfolding identity for `partialDeriv`. -/
theorem partialDeriv_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation formula for `partialDeriv`. -/
@[simp]
theorem partialDeriv_apply {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Constant-scalar-multiplication rule for `partialDeriv`. -/
theorem partialDeriv_const_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c • f y) x = c • partialDeriv i f x := by
  simp [partialDeriv, fderiv_fun_const_smul hf]

/-- Negation rule for `partialDeriv`. -/
theorem partialDeriv_neg {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp [partialDeriv, fderiv_fun_neg]

/-- Addition rule for `partialDeriv`. -/
theorem partialDeriv_add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

/-- Subtraction rule for `partialDeriv`. -/
theorem partialDeriv_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

/-- Finite-sum rule for `partialDeriv`. -/
theorem partialDeriv_sum {d : ℕ} {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  simp [partialDeriv, fderiv_fun_sum hf]

/-- Coordinate projection commutes with `partialDeriv`. -/
theorem partialDeriv_proj {d m : ℕ} (i : Fin d) (j : Fin m)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    partialDeriv i (fun y ↦ u y j) x = (partialDeriv i u x) j := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) (u x) := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hcomp := (hproj.comp x hu.hasFDerivAt).fderiv
  change fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin m) ↦ z j) ∘ u) x
      (EuclideanSpace.single i 1) = _
  rw [hcomp]; rfl

/-- Local congruence of `partialDeriv` on a neighborhood. -/
theorem partialDeriv_congr_nhds {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (h : f =ᶠ[𝓝 x] g) : partialDeriv i f x = partialDeriv i g x := by
  rw [partialDeriv, partialDeriv, h.fderiv_eq]

/-- Regularity preservation for `partialDeriv` on an open set. -/
theorem contDiffOn_partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ n f Ω) (hm : m + 1 ≤ n) (i : Fin d) :
    ContDiffOn ℝ m (partialDeriv i f) Ω :=
  (hf.fderiv_of_isOpen hΩ hm).clm_apply contDiffOn_const

/-- Schwarz symmetry of mixed second partial derivatives at a $C^2$ point. -/
theorem partialDeriv_comm {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : ∀ a b : Fin d,
      partialDeriv a (partialDeriv b f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] F :=
      ContinuousLinearMap.apply ℝ F (EuclideanSpace.single b 1)
    have hcomp : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    rw [partialDeriv, show partialDeriv b f = ev ∘ fderiv ℝ f from rfl, hcomp.fderiv]
    rfl
  rw [heq i j, heq j i]
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Coordinate divergence $\mathrm{div}\, u(x) = \sum_i \partial_i u_i(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def spatialDiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x

/-- Pointwise evaluation formula for `spatialDiv`. -/
@[simp]
theorem spatialDiv_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ i : Fin d, partialDeriv i (fun y ↦ u y i) x := rfl

/-- `spatialDiv` equals the trace of `fderiv` at every differentiable point. -/
theorem spatialDiv_eq_trace_fderiv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    spatialDiv u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ u x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_proj i i hu, partialDeriv_apply]
  simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

/-- `spatialDiv` equals `TauCeti.PDE.pointwiseDiv` at every differentiable point. -/
theorem spatialDiv_eq_pointwiseDiv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) :
    spatialDiv u x = TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, spatialDiv_eq_trace_fderiv hu]

/-- Coordinate gradient $\nabla f(x) = (\partial_0 f(x), \dots, \partial_{d-1} f(x))$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def spatialGrad {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ partialDeriv i f x

/-- Coordinate evaluation of `spatialGrad`. -/
@[simp]
theorem spatialGrad_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spatialGrad f x i = partialDeriv i f x := rfl

/-- `spatialGrad` coincides with `InnerProductSpace.gradient`. -/
theorem spatialGrad_eq_gradient {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad f x = ∇ f x := by
  ext i
  rw [spatialGrad_apply, partialDeriv_apply]
  have h1 : ⟪∇ f x, EuclideanSpace.single i 1⟫_ℝ = fderiv ℝ f x (EuclideanSpace.single i 1) :=
    inner_gradient_left
  have h2 : ⟪∇ f x, EuclideanSpace.single i 1⟫_ℝ = (∇ f x) i := by
    rw [EuclideanSpace.inner_single_right]; simp
  linarith

/-- Product rule for `spatialDiv` of a scalar multiple `f • u`. -/
theorem spatialDiv_smul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ f y • u y) x =
      ⟪spatialGrad f x, u x⟫_ℝ + f x * spatialDiv u x := by
  rw [spatialDiv_apply, spatialDiv_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  have hprod : HasFDerivAt (fun y ↦ f y * u y i)
      (f x • fderiv ℝ (fun y ↦ u y i) x + u x i • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hui.hasFDerivAt
  change fderiv ℝ (fun y ↦ f y * u y i) x (EuclideanSpace.single i 1) = _
  rw [hprod.fderiv]
  simp [partialDeriv, spatialGrad_apply, add_comm]

/-- Laplacian equals the sum of pure second coordinate partial derivatives at a $C^2$ point. -/
theorem laplacian_eq_sum_partialDeriv_of_contDiffAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  rfl

/-- Divergence of the coordinate gradient equals the Laplacian at a $C^2$ point. -/
theorem spatialDiv_spatialGrad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    spatialDiv (spatialGrad f) x = Δ f x := by
  rw [spatialDiv_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hf]
  rfl

/-- Componentwise evaluation of the vector Laplacian at a $C^2$ point. -/
theorem laplacian_vec_apply {d m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    (Δ u x) i = Δ (fun y ↦ u y i) x := by
  have hui : ContDiffAt ℝ 2 (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hu,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hui]
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ j : Fin d, partialDeriv j (partialDeriv j u) x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdj : DifferentiableAt ℝ (partialDeriv j u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hev : (fun y ↦ partialDeriv j (fun z ↦ u z i) y) =ᶠ[𝓝 x]
      (fun y ↦ (partialDeriv j u y) i) :=
    ((hu.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)).mono
      fun y hy ↦ partialDeriv_proj j i hy
  rw [partialDeriv_congr_nhds j hev, partialDeriv_proj j i hdj]
  rfl

end SpatialCalculus

/-! ### 3. Streamfunction–Vorticity 2D Navier–Stokes System -/

section StreamVorticity

/-- Velocity field $(u, v) = (\psi_y, -\psi_x)$ generated by a scalar streamfunction $\psi$. -/
@[expose] def streamVel (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[partialDeriv 1 ψ x, -partialDeriv 0 ψ x]

/-- Function-level unfolding identity for `streamVel`. -/
theorem streamVel_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    streamVel ψ = fun x ↦ !₂[partialDeriv 1 ψ x, -partialDeriv 0 ψ x] :=
  rfl

/-- First velocity component $u = \psi_y$ of `streamVel`. -/
@[simp, grind =]
theorem streamVel_apply_zero (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    streamVel ψ x 0 = partialDeriv 1 ψ x := rfl

/-- Second velocity component $v = -\psi_x$ of `streamVel`. -/
@[simp, grind =]
theorem streamVel_apply_one (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    streamVel ψ x 1 = -partialDeriv 0 ψ x := rfl

/-- Scalar vorticity $\omega = v_x - u_y$ of a planar velocity field $(u, v)$. -/
@[expose] def vorticity (uv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  partialDeriv 0 (fun y ↦ uv y 1) x - partialDeriv 1 (fun y ↦ uv y 0) x

/-- Function-level unfolding identity for `vorticity`. -/
theorem vorticity_def (uv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    vorticity uv = fun x ↦
      partialDeriv 0 (fun y ↦ uv y 1) x -
        partialDeriv 1 (fun y ↦ uv y 0) x := rfl

/-- Pointwise evaluation formula for `vorticity`. -/
@[simp, grind =]
theorem vorticity_apply (uv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vorticity uv x =
      partialDeriv 0 (fun y ↦ uv y 1) x -
        partialDeriv 1 (fun y ↦ uv y 0) x := rfl

/-- Every $C^2$ scalar streamfunction on an open planar domain generates a classically
divergence-free velocity field. -/
theorem isClassicalDivergenceFreeOn_streamVel
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiffOn ℝ 2 ψ Ω) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (streamVel ψ) := by
  have h1 : ContDiffOn ℝ 1 (partialDeriv 1 ψ) Ω :=
    contDiffOn_partialDeriv hΩ hψ (m := 1) (by norm_num) 1
  have h0 : ContDiffOn ℝ 1 (fun y ↦ -partialDeriv 0 ψ y) Ω :=
    (contDiffOn_partialDeriv hΩ hψ (m := 1) (by norm_num) 0).neg
  have hvel_cd : ContDiffOn ℝ 1 (streamVel ψ) Ω := by
    have heq : streamVel ψ = fun y ↦
        partialDeriv 1 ψ y • EuclideanSpace.single (0 : Fin 2) 1 +
          (-partialDeriv 0 ψ y) • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext y i; fin_cases i <;> simp
    rw [heq]
    exact (h1.smul contDiffOn_const).add (h0.smul contDiffOn_const)
  refine ⟨hvel_cd.differentiableOn one_ne_zero, fun x hx ↦ ?_⟩
  have hdx : DifferentiableAt ℝ (streamVel ψ) x :=
    (hvel_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  rw [← spatialDiv_eq_pointwiseDiv hdx, spatialDiv_apply, Fin.sum_univ_two]
  have hneg : partialDeriv 1 (fun y ↦ streamVel ψ y 1) x =
      -partialDeriv 1 (partialDeriv 0 ψ) x := by
    change partialDeriv 1 (fun y ↦ -partialDeriv 0 ψ y) x = _
    exact partialDeriv_neg 1 (partialDeriv 0 ψ) x
  have hzero : partialDeriv 0 (fun y ↦ streamVel ψ y 0) x =
      partialDeriv 0 (partialDeriv 1 ψ) x := rfl
  rw [hzero, hneg, partialDeriv_comm (hψ.contDiffAt (hΩ.mem_nhds hx)) 0 1]
  ring

/-- The vorticity of `streamVel ψ` equals $-\Delta \psi$ at every $C^2$ point of $\psi$. -/
theorem vorticity_streamVel_eq_neg_laplacian {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    vorticity (streamVel ψ) x = -Δ ψ x := by
  rw [vorticity_apply, laplacian_eq_sum_partialDeriv_of_contDiffAt hψ,
    Fin.sum_univ_two]
  have h0 : partialDeriv 0 (fun y ↦ streamVel ψ y 1) x =
      -partialDeriv 0 (partialDeriv 0 ψ) x := by
    change partialDeriv 0 (fun y ↦ -partialDeriv 0 ψ y) x = _
    exact partialDeriv_neg 0 (partialDeriv 0 ψ) x
  have h1 : partialDeriv 1 (fun y ↦ streamVel ψ y 0) x =
      partialDeriv 1 (partialDeriv 1 ψ) x := rfl
  rw [h0, h1]
  ring

/-- Weak Dirichlet Poisson solution operator $H = \Delta^{-1}$ on `unitSquareDomain`,
returning the unique element $u \in H^1_0(\Omega)$ solving $\Delta u = f$ weakly (equivalently
$-\Delta u = -f$). -/
def dirichletPoissonInv
    (f : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.W1p0 volume unitSquareDomain 2 :=
  (TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    unitSquareDomain_subset_ball_two (-f)).choose

/-- `dirichletPoissonInv f` solves $-\Delta u = -f$ (i.e. $\Delta u = f$) weakly on
`unitSquareDomain`. -/
theorem dirichletPoissonInv_spec
    (f : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-f) (dirichletPoissonInv f) :=
  (TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    unitSquareDomain_subset_ball_two (-f)).choose_spec.1

/-- Uniqueness characterization for `dirichletPoissonInv`. -/
theorem dirichletPoissonInv_unique
    {f : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))}
    {u : TauCeti.W1p0 volume unitSquareDomain 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-f) u) :
    u = dirichletPoissonInv f :=
  (TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball
    unitSquareDomain_subset_ball_two (-f)).choose_spec.2 u hu

/-- Additivity of the weak Dirichlet Poisson inverse `dirichletPoissonInv`. -/
theorem dirichletPoissonInv_add
    (f g : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    dirichletPoissonInv (f + g) = dirichletPoissonInv f + dirichletPoissonInv g := by
  symm
  obtain ⟨hcoeff, -⟩ :=
    TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded isBounded_unitSquareDomain
  refine dirichletPoissonInv_unique ((TauCeti.PDE.isWeakSolutionDirichlet_iff _ _).2 fun v ↦ ?_)
  have hf := (TauCeti.PDE.isWeakSolutionDirichlet_iff _ _).1 (dirichletPoissonInv_spec f) v
  have hg := (TauCeti.PDE.isWeakSolutionDirichlet_iff _ _).1 (dirichletPoissonInv_spec g) v
  have hv := Lp.memLp (TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareDomain 2))
  have hint1 : Integrable (fun x ↦ (-f) x * TauCeti.W1p.value
      (v : TauCeti.W1p volume unitSquareDomain 2) x)
      (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp (-f)).integrable_mul hv
  have hint2 : Integrable (fun x ↦ (-g) x * TauCeti.W1p.value
      (v : TauCeti.W1p volume unitSquareDomain 2) x)
      (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (Lp.memLp (-g)).integrable_mul hv
  have hadd := TauCeti.PDE.energyFormH1_add_left hcoeff
    (dirichletPoissonInv f : TauCeti.W1p volume unitSquareDomain 2)
    (v : TauCeti.W1p volume unitSquareDomain 2)
    (dirichletPoissonInv g : TauCeti.W1p volume unitSquareDomain 2)
  have hsum : (∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        (-f) x * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareDomain 2) x) +
      (∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        (-g) x * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareDomain 2) x) =
      ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        (-(f + g)) x * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareDomain 2) x := by
    rw [neg_add]
    refine (integral_add hint1 hint2).symm.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_add (-f) (-g)] with x hx
    rw [hx, Pi.add_apply, add_mul]
  have hcoe : ((dirichletPoissonInv f + dirichletPoissonInv g :
      TauCeti.W1p0 volume unitSquareDomain 2) : TauCeti.W1p volume unitSquareDomain 2) =
      (dirichletPoissonInv f : TauCeti.W1p volume unitSquareDomain 2) +
        (dirichletPoissonInv g : TauCeti.W1p volume unitSquareDomain 2) :=
    Submodule.coe_add _ _
  rw [hcoe]
  exact hadd.trans ((congrArg₂ (· + ·) hf hg).trans hsum)

/-- Real scalar homogeneity of the weak Dirichlet Poisson inverse `dirichletPoissonInv`. -/
theorem dirichletPoissonInv_smul (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) :
    dirichletPoissonInv (c • f) = c • dirichletPoissonInv f := by
  symm
  refine dirichletPoissonInv_unique ((TauCeti.PDE.isWeakSolutionDirichlet_iff _ _).2 fun v ↦ ?_)
  have hf := (TauCeti.PDE.isWeakSolutionDirichlet_iff _ _).1 (dirichletPoissonInv_spec f) v
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hf ⊢
  rw [show ((c • dirichletPoissonInv f :
      TauCeti.W1p0 volume unitSquareDomain 2) : TauCeti.W1p volume unitSquareDomain 2) =
      c • (dirichletPoissonInv f : TauCeti.W1p volume unitSquareDomain 2) from rfl]
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
    real_inner_smul_left, hf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (c • f), Lp.coeFn_smul c f, Lp.coeFn_neg f] with x hx0 hx1 hx2
  rw [hx0, Pi.neg_apply, hx1, Pi.smul_apply, smul_eq_mul, hx2, Pi.neg_apply]
  ring

/-- Classical–weak identification for the Poisson equation $\Delta \psi = -\omega$ with homogeneous
Dirichlet boundary condition $\psi = 0$ on $\partial\Omega$: $\psi = -H\omega$ almost everywhere on
$\Omega$. -/
theorem value_ae_eq_neg_dirichletPoissonInv_of_contDiffOn
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_cd : ContDiffOn ℝ 2 ψ unitSquareDomain)
    (hψ_cont : ContinuousOn ψ (closure (unitSquareDomain : Set _)))
    (hψ_bdy : ∀ x ∈ frontier (unitSquareDomain : Set _), ψ x = 0)
    {vort : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))}
    (hvort : vort =ᵐ[volume.restrict (unitSquareDomain : Set _)] fun x ↦ -Δ ψ x) :
    ψ =ᵐ[volume.restrict (unitSquareDomain : Set _)] fun x ↦
      -TauCeti.W1p.value (dirichletPoissonInv vort :
        TauCeti.W1p volume unitSquareDomain 2) x := by
  have hneg_cd : ContDiffOn ℝ 2 (-ψ) unitSquareDomain := hψ_cd.neg
  have hneg_cont : ContinuousOn (-ψ) (closure (unitSquareDomain : Set _)) := hψ_cont.neg
  have hneg_bdy : ∀ x ∈ frontier (unitSquareDomain : Set _), (-ψ) x = 0 :=
    fun x hx ↦ by simp [hψ_bdy x hx]
  have hneg_vort : (-vort : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set _))) =ᵐ[
      volume.restrict (unitSquareDomain : Set _)] -Δ (-ψ) := by
    filter_upwards [Lp.coeFn_neg vort, hvort] with x hx1 hx2
    rw [hx1, Pi.neg_apply, hx2, Pi.neg_apply, laplacian_neg, Pi.neg_apply, neg_neg]
  have hae := (dirichletPoissonInv_spec vort).value_ae_eq_of_contDiffOn
    unitSquareDomain_subset_ball_two hneg_cd hneg_cont hneg_bdy hneg_vort
  filter_upwards [hae] with x hx
  have hval : TauCeti.W1p.value (dirichletPoissonInv vort :
      TauCeti.W1p volume unitSquareDomain 2) x = -ψ x := hx
  linarith

/-- Classical streamfunction–vorticity 2D Navier–Stokes system on the unit square
$\Omega \times (0, T]$ with continuous homogeneous boundary conditions on
$\partial\Omega \times [0, T]$. -/
@[expose] def IsStreamVorticityNS (ν T : ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (vort : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T,
    ContDiffOn ℝ 2 (ψ t) unitSquareDomain ∧
    ContinuousOn (ψ t) (closure (unitSquareDomain : Set _)) ∧
    ContinuousOn (uv t) (closure (unitSquareDomain : Set _)) ∧
    ContDiffOn ℝ 2 (vort t) unitSquareDomain ∧
    ContinuousOn (vort t) (closure (unitSquareDomain : Set _)) ∧
    (∀ x ∈ unitSquareDomain, uv t x = streamVel (ψ t) x ∧ Δ (ψ t) x = -vort t x) ∧
    (∀ x ∈ frontier (unitSquareDomain : Set _), ψ t x = 0 ∧ uv t x = 0 ∧ vort t x = 0)) ∧
  (∀ t ∈ Ioc 0 T, ∀ x ∈ unitSquareDomain,
    DifferentiableAt ℝ (fun s ↦ vort s x) t ∧
    deriv (fun s ↦ vort s x) t +
      uv t x 0 * partialDeriv 0 (vort t) x +
      uv t x 1 * partialDeriv 1 (vort t) x -
      ν * Δ (vort t) x = 0)

/-- Characterization of `IsStreamVorticityNS`. -/
@[grind =]
theorem isStreamVorticityNS_iff {ν T : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vort : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsStreamVorticityNS ν T ψ uv vort ↔
      (∀ t ∈ Icc 0 T,
        ContDiffOn ℝ 2 (ψ t) unitSquareDomain ∧
        ContinuousOn (ψ t) (closure (unitSquareDomain : Set _)) ∧
        ContinuousOn (uv t) (closure (unitSquareDomain : Set _)) ∧
        ContDiffOn ℝ 2 (vort t) unitSquareDomain ∧
        ContinuousOn (vort t) (closure (unitSquareDomain : Set _)) ∧
        (∀ x ∈ unitSquareDomain, uv t x = streamVel (ψ t) x ∧ Δ (ψ t) x = -vort t x) ∧
        (∀ x ∈ frontier (unitSquareDomain : Set _), ψ t x = 0 ∧ uv t x = 0 ∧ vort t x = 0)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ unitSquareDomain,
        DifferentiableAt ℝ (fun s ↦ vort s x) t ∧
        deriv (fun s ↦ vort s x) t +
          uv t x 0 * partialDeriv 0 (vort t) x +
          uv t x 1 * partialDeriv 1 (vort t) x -
          ν * Δ (vort t) x = 0) := Iff.rfl

/-- Every classical solution of `IsStreamVorticityNS` has a classically divergence-free velocity
field on `unitSquareDomain` for all $t \in [0, T]$. -/
theorem IsStreamVorticityNS.isClassicalDivergenceFreeOn
    {ν T : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vort : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsStreamVorticityNS ν T ψ uv vort) {t : ℝ} (ht : t ∈ Icc 0 T) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn unitSquareDomain (uv t) := by
  obtain ⟨hψ_cd, _, _, _, _, huv_lap, _⟩ := hsol.1 t ht
  have hdiv_s := isClassicalDivergenceFreeOn_streamVel unitSquareDomain.isOpen hψ_cd
  have heq : Set.EqOn (uv t) (streamVel (ψ t)) unitSquareDomain :=
    fun x hx ↦ (huv_lap x hx).1
  refine ⟨hdiv_s.differentiableOn.congr heq, fun x hx ↦ ?_⟩
  have hnhds : uv t =ᶠ[𝓝 x] streamVel (ψ t) :=
    Filter.eventually_of_mem (unitSquareDomain.isOpen.mem_nhds hx) heq
  rw [TauCeti.PDE.pointwiseDiv_apply, hnhds.fderiv_eq]
  exact hdiv_s.pointwiseDiv_eq_zero hx

/-- On `unitSquareDomain`, two continuous functions that agree a.e. agree everywhere. -/
private lemma eqOn_of_continuousOn_of_ae_eq_unitSquareDomain {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f unitSquareDomain)
    (hg : ContinuousOn g unitSquareDomain)
    (hae : f =ᵐ[volume.restrict (unitSquareDomain : Set _)] g) :
    ∀ x ∈ unitSquareDomain, f x = g x := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcont : ContinuousOn (fun y ↦ |f y - g y|) unitSquareDomain := (hf.sub hg).abs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((hcont.continuousAt (unitSquareDomain.isOpen.mem_nhds hx)).preimage_mem_nhds
      (Ioi_mem_nhds hpos))
    (unitSquareDomain.isOpen.mem_nhds hx)
  have hnull : volume.restrict (unitSquareDomain : Set _) {y | f y ≠ g y} = 0 := ae_iff.mp hae
  have hnull' : volume ({y | f y ≠ g y} ∩
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
    have hle : volume ({y | f y ≠ g y} ∩ (unitSquareDomain : Set _)) ≤
        volume.restrict (unitSquareDomain : Set _) {y | f y ≠ g y} := by
      rw [Measure.restrict_apply' unitSquareDomain.isOpen.measurableSet]
    exact le_antisymm (hle.trans hnull.le) bot_le
  have hsub : Metric.ball x r ⊆ {y | f y ≠ g y} ∩ (unitSquareDomain : Set _) :=
    fun y hy ↦ ⟨sub_ne_zero.mp (abs_pos.mp (hball hy).1), (hball hy).2⟩
  exact (measure_ball_pos volume x hr).ne' (measure_mono_null hsub hnull')

/-- Equivalence between the classical streamfunction–vorticity Navier–Stokes evolution and the
Poisson-eliminated vorticity equation $\omega_t - (H\omega)_y \omega_x + (H\omega)_x \omega_y -
\nu \Delta \omega = 0$ on $\Omega \times (0, T]$ for any $C^1$ spatial representative $H\omega$ of
`dirichletPoissonInv`. -/
theorem IsStreamVorticityNS.eq_poisson_evolution_iff
    {ν T : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vort : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hkin : ∀ t ∈ Icc 0 T,
      ContDiffOn ℝ 2 (ψ t) unitSquareDomain ∧
      ContinuousOn (ψ t) (closure (unitSquareDomain : Set _)) ∧
      ContinuousOn (uv t) (closure (unitSquareDomain : Set _)) ∧
      ContDiffOn ℝ 2 (vort t) unitSquareDomain ∧
      ContinuousOn (vort t) (closure (unitSquareDomain : Set _)) ∧
      (∀ x ∈ unitSquareDomain, uv t x = streamVel (ψ t) x ∧ Δ (ψ t) x = -vort t x) ∧
      (∀ x ∈ frontier (unitSquareDomain : Set _), ψ t x = 0 ∧ uv t x = 0 ∧ vort t x = 0))
    (vortLp : ∀ t ∈ Ioc 0 T,
      Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))
    (hvortLp : ∀ t (ht : t ∈ Ioc 0 T),
      (vortLp t ht : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (unitSquareDomain : Set _)] vort t)
    {Hvort : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hHvort_cd : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 1 (Hvort t) unitSquareDomain)
    (hHvort_ae : ∀ t (ht : t ∈ Ioc 0 T),
      Hvort t =ᵐ[volume.restrict (unitSquareDomain : Set _)]
        TauCeti.W1p.value (dirichletPoissonInv (vortLp t ht) :
          TauCeti.W1p volume unitSquareDomain 2)) :
    (∀ t ∈ Ioc 0 T, ∀ x ∈ unitSquareDomain, ψ t x = -Hvort t x) ∧
      (IsStreamVorticityNS ν T ψ uv vort ↔
        ∀ t ∈ Ioc 0 T, ∀ x ∈ unitSquareDomain,
          DifferentiableAt ℝ (fun s ↦ vort s x) t ∧
          deriv (fun s ↦ vort s x) t -
            partialDeriv 1 (Hvort t) x * partialDeriv 0 (vort t) x +
            partialDeriv 0 (Hvort t) x * partialDeriv 1 (vort t) x -
            ν * Δ (vort t) x = 0) := by
  have hψ_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ unitSquareDomain, ψ t x = -Hvort t x := by
    intro t ht x hx
    obtain ⟨hψ_cd, hψ_cont, _, _, _, huv_lap, hbdy⟩ := hkin t (Ioc_subset_Icc_self ht)
    have hvort_lap : (vortLp t ht : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (unitSquareDomain : Set _)] fun y ↦ -Δ (ψ t) y := by
      filter_upwards [hvortLp t ht, ae_restrict_mem
        unitSquareDomain.isOpen.measurableSet] with y hy1 hy2
      rw [hy1, (huv_lap y hy2).2, neg_neg]
    have hae1 := value_ae_eq_neg_dirichletPoissonInv_of_contDiffOn hψ_cd hψ_cont
      (fun y hy ↦ (hbdy y hy).1) hvort_lap
    have hae2 : ψ t =ᵐ[volume.restrict (unitSquareDomain : Set _)] fun y ↦ -Hvort t y := by
      filter_upwards [hae1, hHvort_ae t ht] with y hy1 hy2
      rw [hy1, hy2]
    exact eqOn_of_continuousOn_of_ae_eq_unitSquareDomain hψ_cd.continuousOn
      (hHvort_cd t ht).continuousOn.neg hae2 x hx
  have huv_eq : ∀ t ∈ Ioc 0 T, ∀ x ∈ unitSquareDomain,
      uv t x 0 = -partialDeriv 1 (Hvort t) x ∧ uv t x 1 = partialDeriv 0 (Hvort t) x := by
    intro t ht x hx
    have hderiv_eq : ∀ i : Fin 2, partialDeriv i (ψ t) x = -partialDeriv i (Hvort t) x := fun i ↦ by
      have hnhds : ψ t =ᶠ[𝓝 x] fun y ↦ -Hvort t y :=
        Filter.eventually_of_mem (unitSquareDomain.isOpen.mem_nhds hx) (hψ_eq t ht)
      rw [partialDeriv_congr_nhds i hnhds, partialDeriv_neg]
    obtain ⟨_, _, _, _, _, huv_lap, _⟩ := hkin t (Ioc_subset_Icc_self ht)
    have huv : uv t x = streamVel (ψ t) x := (huv_lap x hx).1
    exact ⟨by rw [huv, streamVel_apply_zero, hderiv_eq 1],
      by rw [huv, streamVel_apply_one, hderiv_eq 0, neg_neg]⟩
  refine ⟨hψ_eq, ?_⟩
  constructor
  · intro hns t ht x hx
    obtain ⟨h0, h1⟩ := huv_eq t ht x hx
    have hpde := hns.2 t ht x hx
    refine ⟨hpde.1, ?_⟩
    have hp := hpde.2
    rw [h0, h1] at hp
    linarith
  · intro hevol
    refine ⟨hkin, fun t ht x hx ↦ ?_⟩
    obtain ⟨h0, h1⟩ := huv_eq t ht x hx
    have hpde := hevol t ht x hx
    refine ⟨hpde.1, ?_⟩
    have hp := hpde.2
    rw [h0, h1]
    linarith

/-- Maximum velocity magnitude $U_{\max} = \sup_{\Omega \times [0, T]} (u^2 + v^2)^{1/2}$. -/
@[expose] def velMaxNorm
    (uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  sSup ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖uv q.1 q.2‖) ''
    (Icc 0 T ×ˢ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))))

/-- Unfolding identity for `velMaxNorm`. -/
theorem velMaxNorm_def (uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    velMaxNorm uv T =
      sSup ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖uv q.1 q.2‖) ''
        (Icc 0 T ×ˢ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) := rfl

/-- Coordinate square-root formula `‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_euclideanFin2_eq_sqrt (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `velMaxNorm` written in terms of $(u^2 + v^2)^{1/2}$. -/
theorem velMaxNorm_eq_sSup_sqrt (uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) :
    velMaxNorm uv T =
      sSup ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (uv q.1 q.2 0 ^ 2 + uv q.1 q.2 1 ^ 2)) ''
        (Icc 0 T ×ˢ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))) := by
  rw [velMaxNorm_def]
  congr 1
  ext r
  simp only [Set.mem_image, norm_euclideanFin2_eq_sqrt]

/-- Reynolds number $\mathrm{RE} = (\sqrt{A} / \nu) U_{\max}$. -/
@[expose] def reynoldsNumber (A ν Umax : ℝ) : ℝ :=
  (Real.sqrt A / ν) * Umax

/-- Unfolding identity for `reynoldsNumber`. -/
theorem reynoldsNumber_def (A ν Umax : ℝ) :
    reynoldsNumber A ν Umax = (Real.sqrt A / ν) * Umax := rfl

/-- Image-intensity rescaling factor $0.0025 = 1 / 400$. -/
@[expose] def intensityRescale : ℝ := 0.0025

/-- Unfolding identity for `intensityRescale`. -/
theorem intensityRescale_def : intensityRescale = 0.0025 := rfl

/-- `intensityRescale` equals `1 / 400`. -/
theorem intensityRescale_eq_inv_400 : intensityRescale = (400 : ℝ)⁻¹ := by
  norm_num [intensityRescale_def]

private lemma sSup_const_mul_image {S : Set ℝ} {c : ℝ} (hc : 0 ≤ c) :
    sSup ((fun r ↦ c * r) '' S) = c * sSup S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · by_cases hS : S.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hS
      have himg : ((fun _ : ℝ ↦ (0 : ℝ)) '' S) = {0} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨r₀, hr₀, hy.symm⟩⟩
      rw [show (fun r : ℝ ↦ 0 * r) = fun _ ↦ 0 by ext; simp, himg, csSup_singleton, zero_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, Real.sSup_empty, zero_mul]
  · by_cases hS : S.Nonempty
    · by_cases hB : BddAbove S
      · have hB' : BddAbove ((fun r ↦ c * r) '' S) := by
          obtain ⟨M, hM⟩ := hB
          refine ⟨c * M, fun y hy ↦ ?_⟩
          obtain ⟨r, hr, rfl⟩ := hy
          exact mul_le_mul_of_nonneg_left (hM hr) hc
        refine le_antisymm ?_ ?_
        · refine csSup_le (hS.image _) fun y hy ↦ ?_
          obtain ⟨r, hr, rfl⟩ := hy
          exact mul_le_mul_of_nonneg_left (le_csSup hB hr) hc
        · rw [← le_div_iff₀' hc_pos]
          refine csSup_le hS fun r hr ↦ ?_
          rw [le_div_iff₀' hc_pos]
          exact le_csSup hB' ⟨r, hr, rfl⟩
      · have hB' : ¬ BddAbove ((fun r ↦ c * r) '' S) := by
          intro ⟨M, hM⟩
          apply hB
          refine ⟨M / c, fun r hr ↦ ?_⟩
          rw [le_div_iff₀ hc_pos, mul_comm]
          exact hM ⟨r, hr, rfl⟩
        rw [Real.sSup_of_not_bddAbove hB, Real.sSup_of_not_bddAbove hB', mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, Real.sSup_empty, mul_zero]

/-- Positive scalar homogeneity of `velMaxNorm` under velocity scaling. -/
theorem velMaxNorm_smul {c : ℝ} (hc : 0 ≤ c)
    (uv : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    velMaxNorm (fun t x ↦ c • uv t x) T = c * velMaxNorm uv T := by
  rw [velMaxNorm_def, velMaxNorm_def]
  have himg : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖c • uv q.1 q.2‖) ''
      (Icc 0 T ×ˢ (unitSquareDomain : Set _)) =
      (fun r ↦ c * r) '' ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖uv q.1 q.2‖) ''
        (Icc 0 T ×ˢ (unitSquareDomain : Set _))) := by
    ext y
    simp only [Set.mem_image, norm_smul, Real.norm_of_nonneg hc]
    exact ⟨fun ⟨q, hq, hy⟩ ↦ ⟨‖uv q.1 q.2‖, ⟨q, hq, rfl⟩, hy⟩,
      fun ⟨r, ⟨q, hq, hr⟩, hy⟩ ↦ ⟨q, hq, hr ▸ hy⟩⟩
  rw [himg, sSup_const_mul_image hc]

/-- Rescaling the streamfunction by `intensityRescale` ($0.0025$) divides both $U_{\max}$ and
$\mathrm{RE}$ by $400$. -/
theorem rescaled_velMaxNorm_and_reynolds
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {T A ν : ℝ}
    (hψ : ∀ t ∈ Icc 0 T, DifferentiableOn ℝ (ψ t) unitSquareDomain) :
    velMaxNorm (fun t ↦ streamVel (fun y ↦ intensityRescale * ψ t y)) T =
      velMaxNorm (fun t ↦ streamVel (ψ t)) T / 400 ∧
    reynoldsNumber A ν
        (velMaxNorm (fun t ↦ streamVel (fun y ↦ intensityRescale * ψ t y)) T) =
      reynoldsNumber A ν (velMaxNorm (fun t ↦ streamVel (ψ t)) T) / 400 := by
  have hsv_eq : ∀ q ∈ Icc 0 T ×ˢ (unitSquareDomain : Set _),
      streamVel (fun y ↦ intensityRescale * ψ q.1 y) q.2 =
        intensityRescale • streamVel (ψ q.1) q.2 := by
    rintro q ⟨hq1, hq2⟩
    have hdx : DifferentiableAt ℝ (ψ q.1) q.2 :=
      (hψ q.1 hq1).differentiableAt (unitSquareDomain.isOpen.mem_nhds hq2)
    have h0 : streamVel (fun y ↦ intensityRescale * ψ q.1 y) q.2 0 =
        (intensityRescale • streamVel (ψ q.1) q.2) 0 := by
      rw [streamVel_apply_zero, PiLp.smul_apply, smul_eq_mul, streamVel_apply_zero]
      exact partialDeriv_const_smul 1 intensityRescale hdx
    have h1 : streamVel (fun y ↦ intensityRescale * ψ q.1 y) q.2 1 =
        (intensityRescale • streamVel (ψ q.1) q.2) 1 := by
      rw [streamVel_apply_one, PiLp.smul_apply, smul_eq_mul, streamVel_apply_one]
      have hd0 : partialDeriv 0 (fun y ↦ intensityRescale * ψ q.1 y) q.2 =
          intensityRescale * partialDeriv 0 (ψ q.1) q.2 :=
        partialDeriv_const_smul 0 intensityRescale hdx
      rw [hd0, mul_neg]
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ‖streamVel (fun y ↦ intensityRescale * ψ q.1 y) q.2‖) ''
        (Icc 0 T ×ˢ (unitSquareDomain : Set _)) =
      (fun r ↦ intensityRescale * r) ''
        ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖streamVel (ψ q.1) q.2‖) ''
          (Icc 0 T ×ˢ (unitSquareDomain : Set _))) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨‖streamVel (ψ q.1) q.2‖, ⟨q, hq, rfl⟩, ?_⟩
      rw [hsv_eq q hq, norm_smul, Real.norm_of_nonneg (by norm_num [intensityRescale_def])]
    · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      rw [hsv_eq q hq, norm_smul, Real.norm_of_nonneg (by norm_num [intensityRescale_def])]
  have hU : velMaxNorm (fun t ↦ streamVel (fun y ↦ intensityRescale * ψ t y)) T =
      velMaxNorm (fun t ↦ streamVel (ψ t)) T / 400 := by
    rw [velMaxNorm_def, heq, sSup_const_mul_image (by norm_num [intensityRescale_def]),
      intensityRescale_eq_inv_400, inv_mul_eq_div]
    rfl
  refine ⟨hU, ?_⟩
  rw [reynoldsNumber_def, hU, reynoldsNumber_def]
  ring

/-- Hurricane Ivan Reynolds number: with unit area $A = 1$, viscosity $\nu = 0.01$, and
$U_{\max} = 111$, the Reynolds number equals $11100$. -/
theorem hurricaneIvan_reynolds_eq : reynoldsNumber 1 0.01 111 = 11100 := by
  norm_num [reynoldsNumber_def]

/-- Rescaled maximum 8-bit grayscale intensity: $0.0025 \times 255 = 0.6375$. -/
theorem hurricaneIvan_rescaled_max_intensity : intensityRescale * 255 = 0.6375 := by
  norm_num [intensityRescale_def]

/-! #### Non-vacuity witness via the fundamental box sine mode -/

/-- Fundamental Dirichlet sine mode $\sin(\pi x_0) \sin(\pi x_1)$ on the unit square. -/
@[expose] def unitBoxSineMode (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.PDE.boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ![1, 1] x

/-- Explicit product-sine evaluation of `unitBoxSineMode`. -/
theorem unitBoxSineMode_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitBoxSineMode x = Real.sin (π * x 0) * Real.sin (π * x 1) := by
  rw [unitBoxSineMode, TauCeti.PDE.boxSineMode_def, Fin.prod_univ_two]
  simp

/-- `unitBoxSineMode` is globally $C^\infty$. -/
theorem contDiff_unitBoxSineMode : ContDiff ℝ ⊤ unitBoxSineMode :=
  TauCeti.PDE.contDiff_boxSineMode _ _ _

/-- `unitBoxSineMode` vanishes identically on `frontier unitSquareDomain`. -/
theorem unitBoxSineMode_eq_zero_on_frontier
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    unitBoxSineMode x = 0 := by
  rw [unitSquareDomain_def] at hx
  exact TauCeti.PDE.boxSineMode_eq_zero_of_mem_frontier (fun _ ↦ zero_lt_one) ![1, 1] hx

/-- Exact Laplacian of `unitBoxSineMode`: $\Delta \psi = -2\pi^2 \psi$. -/
theorem laplacian_unitBoxSineMode (x : EuclideanSpace ℝ (Fin 2)) :
    Δ unitBoxSineMode x = -(2 * π ^ 2) * unitBoxSineMode x := by
  have hfun : unitBoxSineMode =
      TauCeti.PDE.boxSineMode (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) ![1, 1] := rfl
  rw [hfun, TauCeti.PDE.laplacian_boxSineMode, Fin.sum_univ_two]
  simp only [Nat.cast_one, one_mul, sub_zero, div_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Non-vacuity witness: `unitBoxSineMode` yields a divergence-free velocity field on
`unitSquareDomain`, vorticity $2\pi^2 \psi$, nonvanishing midpoint value, and agrees
a.e. with `-dirichletPoissonInv` applied to its vorticity. -/
theorem unitBoxSineMode_streamVel_and_poisson_witness :
    TauCeti.PDE.IsClassicalDivergenceFreeOn unitSquareDomain (streamVel unitBoxSineMode) ∧
      (∀ x, vorticity (streamVel unitBoxSineMode) x = 2 * π ^ 2 * unitBoxSineMode x) ∧
      unitBoxSineMode (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 1 ∧
      ∃ vort : Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))),
        (vort : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (unitSquareDomain : Set _)]
          vorticity (streamVel unitBoxSineMode) ∧
        unitBoxSineMode =ᵐ[volume.restrict (unitSquareDomain : Set _)] fun x ↦
          -TauCeti.W1p.value (dirichletPoissonInv vort :
            TauCeti.W1p volume unitSquareDomain 2) x := by
  have hdiv := isClassicalDivergenceFreeOn_streamVel unitSquareDomain.isOpen
    (contDiff_unitBoxSineMode.of_le le_top).contDiffOn
  have hvort : ∀ x, vorticity (streamVel unitBoxSineMode) x = 2 * π ^ 2 * unitBoxSineMode x :=
    fun x ↦ by
      rw [vorticity_streamVel_eq_neg_laplacian (contDiff_unitBoxSineMode.of_le le_top).contDiffAt,
        laplacian_unitBoxSineMode]
      ring
  have hmid : unitBoxSineMode (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 1 := by
    rw [unitBoxSineMode_apply]
    change Real.sin (π * (1 / 2)) * Real.sin (π * (1 / 2)) = 1
    rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hmem : MemLp (vorticity (streamVel unitBoxSineMode)) 2
      (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have heq : vorticity (streamVel unitBoxSineMode) = fun x ↦ 2 * π ^ 2 * unitBoxSineMode x :=
      funext hvort
    rw [heq]
    have hcont : Continuous fun x ↦ 2 * π ^ 2 * unitBoxSineMode x :=
      continuous_const.mul (contDiff_unitBoxSineMode.continuous)
    have hfin : volume (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
      rw [volume_unitSquareDomain]; exact ENNReal.one_ne_top
    have : IsFiniteMeasure (volume.restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.mpr hfin
    exact MemLp.of_bound hcont.aestronglyMeasurable (2 * π ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), unitBoxSineMode_apply,
          abs_mul]
        refine mul_le_of_le_one_right (by positivity) ?_
        calc |Real.sin (π * x 0)| * |Real.sin (π * x 1)|
            ≤ |Real.sin (π * x 0)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ ≤ 1 := by rw [mul_one]; exact Real.abs_sin_le_one _)
  refine ⟨hdiv, hvort, hmid, hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  refine value_ae_eq_neg_dirichletPoissonInv_of_contDiffOn
    (contDiff_unitBoxSineMode.of_le le_top).contDiffOn
    contDiff_unitBoxSineMode.continuous.continuousOn
    (fun _ hx ↦ unitBoxSineMode_eq_zero_on_frontier hx) ?_
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx, hvort x, laplacian_unitBoxSineMode]
  ring

end StreamVorticity

end Papers.arxiv_2411_14617

end
