module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2409_08362.TrainingEnergies

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nitsche Weak Boundary Conditions, Discrete Elliptic Training, and 1D Lagrange FE Witness

Formalization of Sections 1.5, 1.6 (discrete energy and quadrature assumptions), and a concrete
1D uniform-mesh `P_1` Lagrange finite element instantiation from
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- Nitsche weak boundary-condition penalty (`\eqref{Nitsche_bcs}`) and energy
  `\E_{\tilde{\S}_h, wb}` (`\eqref{E_hFE_nitsche}`), with `n`-dimensional Hausdorff measure
  `\muHE[n]`.
- Discrete general self-adjoint elliptic training energy `\frac12 B_h(I_{\S_h} g, I_{\S_h} g) -
  \int_\Omega I_{\S_h}(f g) dx` (`\eqref{E_hFE_genEll}`), uniform coercivity, and quadrature
  consistency (`\eqref{genEll_quadr_ass}`).
- Explicit 1D uniform-mesh `P_1` instantiation `unitIntervalLagrangeFE` on
  `unitIntervalOpen = (0, 1)` with Kronecker property, boundary vanishing, global Lipschitz bounds,
  nontrivial `W^{1,2}_0(0, 1)` elements, and membership in `piecewisePolyZeroSubmodule`.

## Main declarations

- Section 1.5 (`\label{bc}`, `\eqref{Nitsche_bcs}`, `\eqref{E_hFE_nitsche}`,
  `\eqref{ieE-minimize_NN_wbFE}`): `nitscheBoundaryPenalty`, `nitscheBoundaryPenalty_nonneg`,
  `nitscheBoundaryPenalty_zero_of_eqOn`, `nitscheFEDeepRitzEnergy`,
  `feDeepRitzEnergy_le_nitscheFEDeepRitzEnergy`,
  `nitscheFEDeepRitzEnergy_eq_feDeepRitzEnergy_of_homogeneous`, `IsNitscheFEDeepRitzMinimizer`.
- Section 1.6 (`\label{gen_ell}`, `\eqref{genEll_quadr_ass}`, `\eqref{E_hFE_genEll}`):
  `laplacianBilinearForm`, `energyFormH1LM`, `feGeneralEllipticDeepRitzEnergy`,
  `IsFEGeneralEllipticDeepRitzMinimizer`, `IsDiscreteEllipticCoercive`,
  `feGeneralEllipticDeepRitzEnergy_laplacian`, `IsDiscreteEllipticConsistent`,
  `isDiscreteEllipticConsistent_iff_tendsto_sSup`.
- Concrete 1D FE instantiation: `unitIntervalOpen`, `closure_unitIntervalOpen`,
  `mem_frontier_unitIntervalOpen_iff`, `isBounded_unitIntervalOpen`, `volume_unitIntervalOpen`,
  `lipschitzWith_hatBasisFun`, `unitIntervalLagrangeFE`, `isKronecker_unitIntervalLagrangeFE`,
  `vanishesOnFrontier_unitIntervalLagrangeFE`, `hasLipschitzBasisOn_unitIntervalLagrangeFE`,
  `interp_unitIntervalLagrangeFE`, `exists_nontrivial_unitIntervalLagrangeFE_w1p0`,
  `basis_unitIntervalLagrangeFE_mem_piecewisePolyZero`.

## Source correspondence

- Section 1.5 (`\label{bc}`, `\eqref{Nitsche_bcs}`, `\eqref{E_hFE_nitsche}`,
  `\eqref{ieE-minimize_NN_wbFE}`): `nitscheBoundaryPenalty`, `nitscheFEDeepRitzEnergy`,
  `IsNitscheFEDeepRitzMinimizer`.
- Section 1.6 (`\label{gen_ell}`, `\eqref{genEll_quadr_ass}`, `\eqref{E_hFE_genEll}`):
  `feGeneralEllipticDeepRitzEnergy`, `IsFEGeneralEllipticDeepRitzMinimizer`,
  `IsDiscreteEllipticCoercive`, `IsDiscreteEllipticConsistent`.
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Nitsche Weak Boundary Conditions (Section 1.5) -/

section NitscheBoundary

/-- Nitsche weak Dirichlet boundary penalty
`\sum_{e \in E_h^b} \frac{\alpha}{h_e} \int_e |u - g_0|^2 ds` (`\eqref{Nitsche_bcs}`)
with `n`-dimensional Euclidean Hausdorff surface measure `\muHE[n]` on `\R^{n+1}`. -/
noncomputable def nitscheBoundaryPenalty {n : ℕ}
    (bdryEdges : Finset (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (α : ℝ) (g₀ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
  ∑ e ∈ bdryEdges, (α / Metric.diam e) *
    ∫ x in e, (u x - g₀ x) ^ 2 ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1))))

/-- Definitional expansion of `nitscheBoundaryPenalty`. -/
lemma nitscheBoundaryPenalty_def {n : ℕ}
    (bdryEdges : Finset (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (α : ℝ) (g₀ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    nitscheBoundaryPenalty bdryEdges α g₀ u =
      ∑ e ∈ bdryEdges, (α / Metric.diam e) *
        ∫ x in e, (u x - g₀ x) ^ 2 ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rfl

/-- Nonnegativity of `nitscheBoundaryPenalty` when `\alpha > 0` and all edges have `h_e > 0`. -/
theorem nitscheBoundaryPenalty_nonneg {n : ℕ}
    (bdryEdges : Finset (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {α : ℝ} (hα : 0 < α) (hdiam : ∀ e ∈ bdryEdges, 0 < Metric.diam e)
    (g₀ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    0 ≤ nitscheBoundaryPenalty bdryEdges α g₀ u := by
  rw [nitscheBoundaryPenalty_def]
  refine Finset.sum_nonneg fun e he ↦ mul_nonneg (div_nonneg hα.le (hdiam e he).le) ?_
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- When `u` matches `g_0` on every boundary edge `e \in E_h^b`, the Nitsche penalty vanishes. -/
theorem nitscheBoundaryPenalty_zero_of_eqOn {n : ℕ}
    (bdryEdges : Finset (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (α : ℝ) {g₀ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (heq : ∀ e ∈ bdryEdges, Set.EqOn u g₀ e) :
    nitscheBoundaryPenalty bdryEdges α g₀ u = 0 := by
  rw [nitscheBoundaryPenalty_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hint :
      ∫ x in e, (u x - g₀ x) ^ 2 ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [heq e he hx, sub_self, zero_pow two_ne_zero]
  rw [hint, mul_zero]

section NitscheEnergy

variable {n numDof : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  (S : LagrangeFESpace (n + 1) numDof)
  (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
  (bdryEdges : Finset (Set (EuclideanSpace ℝ (Fin (n + 1)))))

/-- Nitsche finite element Deep Ritz energy `\mathcal{E}_{\tilde{\S}_h, wb}`
(`\eqref{E_hFE_nitsche}`). -/
noncomputable def nitscheFEDeepRitzEnergy (α : ℝ) (g₀ f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ℝ :=
  feDeepRitzEnergy hOmega S hLip f g + nitscheBoundaryPenalty bdryEdges α g₀ (S.interp g)

/-- Definitional expansion of `nitscheFEDeepRitzEnergy`. -/
lemma nitscheFEDeepRitzEnergy_def (α : ℝ) (g₀ f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    nitscheFEDeepRitzEnergy hOmega S hLip bdryEdges α g₀ f g =
      feDeepRitzEnergy hOmega S hLip f g + nitscheBoundaryPenalty bdryEdges α g₀ (S.interp g) := by
  rfl

/-- Lower bound `feDeepRitzEnergy \le nitscheFEDeepRitzEnergy` under positive penalty and edge
diameters. -/
theorem feDeepRitzEnergy_le_nitscheFEDeepRitzEnergy {α : ℝ} (hα : 0 < α)
    (hdiam : ∀ e ∈ bdryEdges, 0 < Metric.diam e) (g₀ f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    feDeepRitzEnergy hOmega S hLip f g ≤ nitscheFEDeepRitzEnergy hOmega S hLip bdryEdges α g₀ f g :=
  le_add_of_nonneg_right (nitscheBoundaryPenalty_nonneg bdryEdges hα hdiam g₀ (S.interp g))

/-- When `g_0 = 0`, `S` vanishes on `\partial\Omega`, and every edge `e \in E_h^b` lies in
`\partial\Omega`, `nitscheFEDeepRitzEnergy` reduces exactly to `feDeepRitzEnergy`. -/
theorem nitscheFEDeepRitzEnergy_eq_feDeepRitzEnergy_of_homogeneous
    (hzero : S.VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hedges : ∀ e ∈ bdryEdges, e ⊆ frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (α : ℝ) (f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    nitscheFEDeepRitzEnergy hOmega S hLip bdryEdges α 0 f g =
      feDeepRitzEnergy hOmega S hLip f g := by
  rw [nitscheFEDeepRitzEnergy_def, nitscheBoundaryPenalty_zero_of_eqOn, add_zero]
  intro e he x hx
  exact S.interp_frontier_eq_zero hzero g (hedges e he hx)

/-- Minimizer of the Nitsche boundary-penalized FE Deep Ritz problem
(`\eqref{ieE-minimize_NN_wbFE}`). -/
def IsNitscheFEDeepRitzMinimizer (α : ℝ) (g₀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    (vStar : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  vStar ∈ V ∧ IsMinOn (nitscheFEDeepRitzEnergy hOmega S hLip bdryEdges α g₀ f) V vStar

/-- Characterization of `IsNitscheFEDeepRitzMinimizer`. -/
lemma isNitscheFEDeepRitzMinimizer_iff (α : ℝ) (g₀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    (vStar : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IsNitscheFEDeepRitzMinimizer hOmega S hLip bdryEdges α g₀ f V vStar ↔
      vStar ∈ V ∧ IsMinOn (nitscheFEDeepRitzEnergy hOmega S hLip bdryEdges α g₀ f) V vStar :=
  Iff.rfl

end NitscheEnergy

end NitscheBoundary

/-! ### 2. Discrete General Elliptic Problem and Quadrature Consistency (Section 1.6) -/

section DiscreteGeneralElliptic

/-- Bundled `ℝ`-bilinear Dirichlet form `(u, v) \mapsto \langle \nabla u, \nabla v \rangle` on
`W^{1,2}(\Omega)`. -/
noncomputable def laplacianBilinearForm {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by rw [TauCeti.W1p.gradient_add, inner_add_right]
      map_smul' := fun c v ↦ by
        have hv : TauCeti.W1p.gradient (c • v) = c • TauCeti.W1p.gradient v := by
          rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
        rw [hv, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TauCeti.W1p.gradient_add,
      inner_add_left]
  map_smul' c u := LinearMap.ext fun v ↦ by
    have hu : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, hu, inner_smul_left, conj_trivial]

/-- Evaluation of `laplacianBilinearForm`. -/
@[simp]
theorem laplacianBilinearForm_apply {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : TauCeti.W1p volume Omega 2) :
    laplacianBilinearForm Omega u v = ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by rfl

/-- Identification of `laplacianBilinearForm` with `TauCeti.PDE.energyFormH1 1 0 0`. -/
theorem laplacianBilinearForm_eq_energyFormH1 {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : TauCeti.W1p volume Omega 2) :
    laplacianBilinearForm Omega u v = TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u v :=
  (TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner u v).symm

/-- Bundled `ℝ`-bilinear divergence-form energy `(u, v) \mapsto B(u, v)` on `W^{1,2}(\Omega)`. -/
noncomputable def energyFormH1LM {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ where
  toFun u := (TauCeti.PDE.energyFormH1L hcoeff u).toLinearMap
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by simp [TauCeti.PDE.energyFormH1L_apply]
  map_smul' r u := LinearMap.ext fun v ↦ by simp [TauCeti.PDE.energyFormH1L_apply]

/-- Evaluation of `energyFormH1LM`. -/
@[simp]
theorem energyFormH1LM_apply {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) (c x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : TauCeti.W1p volume Omega 2) :
    energyFormH1LM hcoeff u v = TauCeti.PDE.energyFormH1 a 0 c u v :=
  TauCeti.PDE.energyFormH1L_apply hcoeff u v

section SingleMesh

variable {d numDof : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  (S : LagrangeFESpace d numDof)
  (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  (Bh : TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)

/-- General elliptic FE-Deep Ritz energy `\mathcal{E}_{\S_h}(g) =
\frac12 B_h(I_{\S_h} g, I_{\S_h} g) - \int_\Omega I_{\S_h}(f g) dx` (`\eqref{E_hFE_genEll}`). -/
noncomputable def feGeneralEllipticDeepRitzEnergy (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Bh (S.interpW1p hOmega hLip g) (S.interpW1p hOmega hLip g) -
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), S.interp (fun y ↦ f y * g y) x

/-- Definitional expansion of `feGeneralEllipticDeepRitzEnergy`. -/
lemma feGeneralEllipticDeepRitzEnergy_def (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f g =
      (1 / 2 : ℝ) * Bh (S.interpW1p hOmega hLip g) (S.interpW1p hOmega hLip g) -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
          S.interp (fun y ↦ f y * g y) x := by rfl

/-- Minimizer of `feGeneralEllipticDeepRitzEnergy` over `V`. -/
def IsFEGeneralEllipticDeepRitzMinimizer (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (vStar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  vStar ∈ V ∧ IsMinOn (feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f) V vStar

/-- Characterization of `IsFEGeneralEllipticDeepRitzMinimizer`. -/
lemma isFEGeneralEllipticDeepRitzMinimizer_iff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (vStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsFEGeneralEllipticDeepRitzMinimizer hOmega S hLip Bh f V vStar ↔
      vStar ∈ V ∧ IsMinOn (feGeneralEllipticDeepRitzEnergy hOmega S hLip Bh f) V vStar := Iff.rfl

/-- Discrete uniform `H^1(\Omega)` coercivity `\tilde{\alpha} \|v_h\|_{H^1}^2 \le B_h(v_h, v_h)`
on `\S_h` (`\eqref{genEll_quadr_ass}`, first line). -/
def IsDiscreteEllipticCoercive (alphaTilde : ℝ) : Prop :=
  0 < alphaTilde ∧ ∀ v ∈ S.spaceW1p hOmega hLip, alphaTilde * ‖v‖ ^ 2 ≤ Bh v v

/-- Characterization of `IsDiscreteEllipticCoercive`. -/
lemma isDiscreteEllipticCoercive_iff (alphaTilde : ℝ) :
    IsDiscreteEllipticCoercive hOmega S hLip Bh alphaTilde ↔
      0 < alphaTilde ∧ ∀ v ∈ S.spaceW1p hOmega hLip, alphaTilde * ‖v‖ ^ 2 ≤ Bh v v := Iff.rfl

end SingleMesh

/-- Exact reduction of `feGeneralEllipticDeepRitzEnergy` to `feDeepRitzEnergy` for the Dirichlet
bilinear form `B_h(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}`. -/
@[simp]
theorem feGeneralEllipticDeepRitzEnergy_laplacian {d numDof : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (S : LagrangeFESpace d numDof)
    (hLip : S.HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    feGeneralEllipticDeepRitzEnergy hOmega S hLip (laplacianBilinearForm Omega) f g =
      feDeepRitzEnergy hOmega S hLip f g := by
  rw [feGeneralEllipticDeepRitzEnergy_def, feDeepRitzEnergy_def, laplacianBilinearForm_apply,
    real_inner_self_eq_norm_sq]

section ConsistencySeq

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
  (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
  {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
  (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
  (B : TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
  (Bh : (ℓ : ℕ) → TauCeti.W1p volume Omega 2 →ₗ[ℝ] TauCeti.W1p volume Omega 2 →ₗ[ℝ] ℝ)
  (g : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Quadrature consistency `\lim_{\ell\to\infty} \sup_{w_h \in \S_{h(\ell)} \setminus \{0\}}
|B(I_{\S_{h(\ell)}} g, w_h) - B_{h(\ell)}(I_{\S_{h(\ell)}} g, w_h)| / \|w_h\|_{H^1} = 0`
(`\eqref{genEll_quadr_ass}`, second line), formulated without `0 / 0` ambiguity. -/
def IsDiscreteEllipticConsistent : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ ℓ ≥ N, ∀ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ),
    |B ((S ℓ).interpW1p hOmega (hLip ℓ) g) w - Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) w| ≤
      ε * ‖w‖

/-- Characterization of `IsDiscreteEllipticConsistent`. -/
lemma isDiscreteEllipticConsistent_iff :
    IsDiscreteEllipticConsistent hOmega S hLip B Bh g ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ℓ ≥ N, ∀ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ),
        |B ((S ℓ).interpW1p hOmega (hLip ℓ) g) w - Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) w| ≤
          ε * ‖w‖ := Iff.rfl

/-- Equivalence between `IsDiscreteEllipticConsistent` and vanishing of the operator-norm ratio
supremum over nonzero test functions `w \in \S_{h(\ell)} \setminus \{0\}`. -/
theorem isDiscreteEllipticConsistent_iff_tendsto_sSup
    (hne : ∀ ℓ, ∃ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ), w ≠ 0) :
    IsDiscreteEllipticConsistent hOmega S hLip B Bh g ↔
      Filter.Tendsto
        (fun ℓ ↦ sSup {r : ℝ | ∃ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ), w ≠ 0 ∧
          r = |B ((S ℓ).interpW1p hOmega (hLip ℓ) g) w -
            Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) w| / ‖w‖})
        Filter.atTop (nhds 0) := by
  let R (ℓ : ℕ) : Set ℝ := {r : ℝ | ∃ w ∈ (S ℓ).spaceW1p hOmega (hLip ℓ), w ≠ 0 ∧
    r = |B ((S ℓ).interpW1p hOmega (hLip ℓ) g) w -
      Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) w| / ‖w‖}
  have hR_ne : ∀ ℓ, (R ℓ).Nonempty := fun ℓ ↦ by
    obtain ⟨w, hw, hw0⟩ := hne ℓ
    exact ⟨_, ⟨w, hw, hw0, rfl⟩⟩
  have hR_nonneg : ∀ ℓ, 0 ≤ sSup (R ℓ) := fun ℓ ↦ by
    obtain ⟨w, hw, hw0⟩ := hne ℓ
    by_cases hbdd : BddAbove (R ℓ)
    · exact le_csSup_of_le hbdd ⟨w, hw, hw0, rfl⟩ (div_nonneg (abs_nonneg _) (norm_nonneg _))
    · simp [Real.sSup_of_not_bddAbove hbdd]
  constructor
  · intro hcons
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hcons (ε / 2) (half_pos hε)
    refine ⟨N, fun ℓ hℓ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR_nonneg ℓ)]
    refine (csSup_le (hR_ne ℓ) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨w, hw, hw0, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hw0)).mpr (hN ℓ hℓ w hw)
  · intro htend ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨N, fun ℓ hℓ w hw ↦ ?_⟩
    have hlt : sSup (R ℓ) < ε := by
      have hd := hN ℓ hℓ
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hR_nonneg ℓ)] at hd
    by_cases hw0 : w = 0
    · subst hw0
      simp only [map_zero, sub_zero, abs_zero, norm_zero, mul_zero, le_refl]
    · have hbdd : BddAbove (R ℓ) := by
        let V := Submodule.span ℝ (Set.range ((S ℓ).basisW1p hOmega (hLip ℓ)))
        have hVeq : (S ℓ).spaceW1p hOmega (hLip ℓ) = V :=
          LagrangeFESpace.spaceW1p_def hOmega (S ℓ) (hLip ℓ)
        have hFinV : FiniteDimensional ℝ V :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
        let L : V →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ B ((S ℓ).interpW1p hOmega (hLip ℓ) g) v.1 -
              Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) v.1
            map_add' := fun u v ↦ by simp [map_add]; ring
            map_smul' := fun c v ↦ by simp [map_smul]; ring }
        let CL : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
        refine ⟨‖CL‖, ?_⟩
        rintro _ ⟨v, hv, hv0, rfl⟩
        rw [hVeq] at hv
        have hnorm : ‖(⟨v, hv⟩ : V)‖ = ‖v‖ := rfl
        have hle : |L ⟨v, hv⟩| ≤ ‖CL‖ * ‖v‖ := hnorm ▸ CL.le_opNorm ⟨v, hv⟩
        exact (div_le_iff₀ (norm_pos_iff.mpr hv0)).mpr <| by simpa [CL, L] using hle
      have hleSup : |B ((S ℓ).interpW1p hOmega (hLip ℓ) g) w -
          Bh ℓ ((S ℓ).interpW1p hOmega (hLip ℓ) g) w| / ‖w‖ ≤ sSup (R ℓ) :=
        le_csSup hbdd ⟨w, hw, hw0, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hw0)).mp (hleSup.trans hlt.le)

end ConsistencySeq

end DiscreteGeneralElliptic

/-! ### 3. Concrete 1D Uniform-Mesh Lagrange Finite Element Instantiation -/

section ConcreteFEInstantiations

private def euclid1Homeo : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ (0 : Fin 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- Open 1D unit interval `(0, 1)` as an `Opens (EuclideanSpace ℝ (Fin 1))`. -/
@[expose] def unitIntervalOpen : Opens (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  is_open' := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))

/-- Characterization of membership in `unitIntervalOpen`. -/
@[simp]
theorem mem_unitIntervalOpen_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalOpen ↔ x 0 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Closure of `unitIntervalOpen` in `EuclideanSpace ℝ (Fin 1)` is `[0, 1]`. -/
@[simp]
theorem closure_unitIntervalOpen :
    closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
  have hpre : (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) = euclid1Homeo ⁻¹' Ioo 0 1 := rfl
  rw [hpre, ← euclid1Homeo.preimage_closure, closure_Ioo (zero_ne_one' ℝ)]
  rfl

/-- Frontier of `unitIntervalOpen` consists of points with `x 0 = 0` or `x 0 = 1`. -/
@[simp]
theorem mem_frontier_unitIntervalOpen_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) ↔ x 0 = 0 ∨ x 0 = 1 := by
  rw [frontier, closure_unitIntervalOpen, unitIntervalOpen.isOpen.interior_eq]
  simp only [Set.mem_sdiff, mem_ofPred_eq, SetLike.mem_coe, mem_unitIntervalOpen_iff, mem_Icc,
    mem_Ioo]
  constructor
  · rintro ⟨⟨h0, h1⟩, hnot⟩
    by_cases hx0 : x 0 = 0
    · exact Or.inl hx0
    · by_cases hx1 : x 0 = 1
      · exact Or.inr hx1
      · exact False.elim (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hx1⟩)
  · rintro (hx0 | hx1)
    · exact ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩

/-- `unitIntervalOpen` is bounded in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isBounded_unitIntervalOpen :
    Bornology.IsBounded (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [Metric.isBounded_iff_subset_ball 0]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hx' : x 0 ∈ Ioo (0 : ℝ) 1 := hx
  nlinarith [norm_nonneg x, hx'.1, hx'.2]

/-- Lebesgue measure of `unitIntervalOpen` equals `1`. -/
@[simp]
theorem volume_unitIntervalOpen :
    (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  let rect : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  have hpre : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹' rect =
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x; simp [rect, Fin.forall_fin_one]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)) rect = 1
  rw [Measure.pi_pi, Fin.prod_univ_one, Real.volume_Ioo]
  norm_num

/-- Every uniform-mesh nodal hat function `Real.hatBasisFun a b N j` is globally `(1/h)`-Lipschitz
on `ℝ`. -/
theorem lipschitzWith_hatBasisFun {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    LipschitzWith ⟨(Real.uniformMeshStep a b N)⁻¹, by
      have := Real.uniformMeshStep_pos hab hN; positivity⟩ (Real.hatBasisFun a b N j) := by
  have hh : 0 < Real.uniformMeshStep a b N := Real.uniformMeshStep_pos hab hN
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.hatBasisFun_def, Real.hatBasisFun_def]
  set u := 1 - |x - Real.uniformMeshNode a b N j| / Real.uniformMeshStep a b N
  set v := 1 - |y - Real.uniformMeshNode a b N j| / Real.uniformMeshStep a b N
  have hmax : |max 0 u - max 0 v| ≤ |u - v| := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
  refine hmax.trans ?_
  have hdiff : u - v =
      (|y - Real.uniformMeshNode a b N j| - |x - Real.uniformMeshNode a b N j|) /
        Real.uniformMeshStep a b N := by
    dsimp only [u, v]; ring
  rw [hdiff, abs_div, abs_of_pos hh, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
  calc abs (|y - Real.uniformMeshNode a b N j| - |x - Real.uniformMeshNode a b N j|)
      ≤ |(y - Real.uniformMeshNode a b N j) - (x - Real.uniformMeshNode a b N j)| :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = |x - y| := by rw [abs_sub_comm]; congr 1; ring

/-- Uniform-mesh 1D `P_1` homogeneous Lagrange finite element space `\S_h(0, 1)` with `N`
interior nodes (`h = 1 / (N + 1)`). -/
noncomputable def unitIntervalLagrangeFE (N : ℕ) : LagrangeFESpace 1 N where
  dofNode i := WithLp.toLp 2 (fun _ ↦ Real.uniformMeshNode 0 1 (N + 1) (i.1 + 1))
  basis i x := Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) (x 0)

@[simp]
theorem unitIntervalLagrangeFE_dofNode (N : ℕ) (i : Fin N) :
    (unitIntervalLagrangeFE N).dofNode i =
      WithLp.toLp 2 (fun _ ↦ Real.uniformMeshNode 0 1 (N + 1) (i.1 + 1)) := by rfl

@[simp]
theorem unitIntervalLagrangeFE_basis (N : ℕ) (i : Fin N) (x : EuclideanSpace ℝ (Fin 1)) :
    (unitIntervalLagrangeFE N).basis i x =
      Real.hatBasisFun 0 1 (N + 1) (i.1 + 1) (x 0) := by rfl

/-- `unitIntervalLagrangeFE N` satisfies the Kronecker-delta nodal property. -/
theorem isKronecker_unitIntervalLagrangeFE (N : ℕ) :
    (unitIntervalLagrangeFE N).IsKronecker := by
  rw [LagrangeFESpace.isKronecker_iff]
  intro i j
  dsimp only [unitIntervalLagrangeFE]
  rw [Real.hatBasisFun_node zero_lt_one (Nat.succ_pos N)]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hij (Fin.ext (Nat.succ.inj h))
    simp only [hne, hij, ↓reduceIte]

/-- Every basis function of `unitIntervalLagrangeFE N` vanishes on `frontier unitIntervalOpen`. -/
theorem vanishesOnFrontier_unitIntervalLagrangeFE (N : ℕ) :
    (unitIntervalLagrangeFE N).VanishesOnFrontier
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [LagrangeFESpace.vanishesOnFrontier_iff]
  intro i x hx
  rw [mem_frontier_unitIntervalOpen_iff] at hx
  dsimp only [unitIntervalLagrangeFE]
  rcases hx with hx0 | hx1
  · rw [show x 0 = Real.uniformMeshNode 0 1 (N + 1) 0 by rw [hx0, Real.uniformMeshNode_zero]]
    exact Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N) (Nat.succ_ne_zero _)
  · rw [show x 0 = Real.uniformMeshNode 0 1 (N + 1) (N + 1) by
      rw [hx1, Real.uniformMeshNode_self _ _ (Nat.succ_ne_zero N)]]
    exact Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N)
      (Nat.ne_of_lt (Nat.succ_lt_succ i.isLt))

/-- Every basis function of `unitIntervalLagrangeFE N` is Lipschitz on
`closure unitIntervalOpen`. -/
theorem hasLipschitzBasisOn_unitIntervalLagrangeFE (N : ℕ) :
    (unitIntervalLagrangeFE N).HasLipschitzBasisOn
      (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) := fun i ↦ by
  have hcoord : LipschitzWith (1 : ℝ≥0) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      simpa using PiLp.norm_apply_le (x - y) (0 : Fin 1)
  exact ⟨_, ((lipschitzWith_hatBasisFun zero_lt_one (Nat.succ_pos N) (i.1 + 1)).comp
    hcoord).lipschitzOnWith⟩

/-- Identification of `(unitIntervalLagrangeFE N).interp` with `Real.globalP1Interp 0 1 (N + 1)`. -/
theorem interp_unitIntervalLagrangeFE (N : ℕ) (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (unitIntervalLagrangeFE N).interp u x =
      Real.globalP1Interp 0 1 (N + 1) (fun t ↦ u (WithLp.toLp 2 (fun _ ↦ t))) (x 0) := by
  rw [LagrangeFESpace.interp_def, Real.globalP1Interp_def]
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Ioo.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun r hr ↦ ⟨⟨r - 1, by rw [Finset.mem_Ioo] at hr; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Ioo.mp hr).1⟩) fun _ _ ↦ rfl

/-- For `N \ge 1`, `unitIntervalLagrangeFE N` contains a nonzero finite element function in
`H^1_0(0, 1)`. -/
theorem exists_nontrivial_unitIntervalLagrangeFE_w1p0 {N : ℕ} (hN : 1 ≤ N) :
    ∃ v ∈ (unitIntervalLagrangeFE N).spaceW1p isBounded_unitIntervalOpen
        (hasLipschitzBasisOn_unitIntervalLagrangeFE N),
      v ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 ∧ v ≠ 0 := by
  let i0 : Fin N := ⟨0, hN⟩
  let S := unitIntervalLagrangeFE N
  let hLip := hasLipschitzBasisOn_unitIntervalLagrangeFE N
  refine ⟨S.basisW1p isBounded_unitIntervalOpen hLip i0, ?_,
    S.basisW1p_mem_w1p0Submodule isBounded_unitIntervalOpen hLip
      (vanishesOnFrontier_unitIntervalLagrangeFE N) i0, ?_⟩
  · rw [LagrangeFESpace.spaceW1p_def]
    exact Submodule.subset_span ⟨i0, rfl⟩
  intro hv0
  have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦ S.basis i0 x)
      =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))] 0 := by
    refine (value_w1pOfLipschitzOn_ae isBounded_unitIntervalOpen
      (hLip i0).choose_spec).symm.trans ?_
    rw [← S.basisW1p_def isBounded_unitIntervalOpen hLip i0, hv0, ← TauCeti.W1p.valueL_apply,
      map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  let x₀ : EuclideanSpace ℝ (Fin 1) := S.dofNode i0
  have hx₀_mem : x₀ ∈ (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    change Real.uniformMeshNode 0 1 (N + 1) 1 ∈ Ioo (0 : ℝ) 1
    rw [Real.uniformMeshNode_def, Real.uniformMeshStep_def, zero_add, Nat.cast_one, one_mul,
      sub_zero]
    exact ⟨div_pos one_pos (by positivity), (div_lt_one (by positivity)).mpr
      (by exact_mod_cast Nat.lt_add_of_pos_left hN)⟩
  have hcont : ContinuousAt (S.basis i0) x₀ :=
    (Real.continuous_hatBasisFun 0 1 (N + 1) 1).continuousAt.comp
      (PiLp.continuous_apply 2 _ (0 : Fin 1)).continuousAt
  have hne : S.basis i0 x₀ = 1 := by
    simp [S, x₀]
  have hU : {x : EuclideanSpace ℝ (Fin 1) | 1 / 2 < S.basis i0 x} ∈ 𝓝 x₀ :=
    hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show (1 / 2 : ℝ) < S.basis i0 x₀ by linarith))
  obtain ⟨V, hVsub, hVopen, hxV⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hU (unitIntervalOpen.isOpen.mem_nhds hx₀_mem))
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨x₀, hxV⟩
  have hVnull : volume V = 0 := by
    have hnull1 : (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))))
        {x : EuclideanSpace ℝ (Fin 1) | S.basis i0 x ≠ 0} = 0 :=
      ae_iff.mp hzero
    have hsub0 : V ⊆ {x : EuclideanSpace ℝ (Fin 1) | S.basis i0 x ≠ 0} := fun x hx h0 ↦ by
      have hgt : (1 / 2 : ℝ) < S.basis i0 x := (hVsub hx).1
      linarith
    have hVres : (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) V = 0 :=
      measure_mono_null hsub0 hnull1
    rw [Measure.restrict_apply' unitIntervalOpen.isOpen.measurableSet,
      inter_eq_left.mpr fun x hx ↦ (hVsub hx).2] at hVres
    exact hVres
  exact hVpos.ne' hVnull

/-- Membership of `unitIntervalLagrangeFE N` basis functions in the 1D piecewise linear
zero-boundary space `\S_h(0, 1)`. -/
theorem basis_unitIntervalLagrangeFE_mem_piecewisePolyZero (N : ℕ) (i : Fin N) :
    (unitIntervalLagrangeFE N).basis i ∈
      piecewisePolyZeroSubmodule 1 (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))
        {G | ∃ m : Fin (N + 1), G = {x : EuclideanSpace ℝ (Fin 1) |
          x 0 ∈ Icc (Real.uniformMeshNode 0 1 (N + 1) m.1)
            (Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1))}} 1 := by
  rw [mem_piecewisePolyZeroSubmodule_iff, mem_piecewisePolySubmodule_iff]
  refine ⟨⟨?_, ?_⟩,
    (LagrangeFESpace.vanishesOnFrontier_iff _ _).mp (vanishesOnFrontier_unitIntervalLagrangeFE N) i⟩
  · exact ((Real.continuous_hatBasisFun 0 1 (N + 1) (i.1 + 1)).comp
      (PiLp.continuous_apply 2 _ (0 : Fin 1))).continuousOn
  · rintro K ⟨m, rfl⟩
    let φ := Real.hatBasisFun 0 1 (N + 1) (i.1 + 1)
    let xL := Real.uniformMeshNode 0 1 (N + 1) m.1
    let xR := Real.uniformMeshNode 0 1 (N + 1) (m.1 + 1)
    let slope := (φ xR - φ xL) / (xR - xL)
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ φ xL + slope * (x 0 - xL)
    refine ⟨p, ?_, ?_⟩
    · rw [Module.mem_polyFunSubmodule_euclidean_iff]
      let q : MvPolynomial (Fin 1) ℝ :=
        MvPolynomial.C (φ xL - slope * xL) + MvPolynomial.C slope * MvPolynomial.X 0
      refine ⟨q, (MvPolynomial.mem_restrictTotalDegree (Fin 1) 1 _).mpr ?_, fun x ↦ ?_⟩
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
        · exact (MvPolynomial.totalDegree_mul _ _).trans <| by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 0).le
      · simp only [q, p, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
    · intro x hx
      have hmem : φ ∈ Real.homogP1Submodule 0 1 (N + 1) :=
        Real.hatBasisFun_mem_homogP1Submodule 0 1 (N + 1) (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)
      have h0 : φ 0 = 0 :=
        (congrArg φ (Real.uniformMeshNode_zero 0 1 (N + 1)).symm).trans
          (Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N) (Nat.succ_ne_zero _))
      have h1 : φ 1 = 0 :=
        (congrArg φ (Real.uniformMeshNode_self 0 1 (Nat.succ_ne_zero N)).symm).trans
          (Real.hatBasisFun_node_of_ne zero_lt_one (Nat.succ_pos N)
            (Nat.ne_of_lt (Nat.succ_lt_succ i.isLt)))
      have hloc := Real.globalP1Interp_eq_endpointLinearInterp zero_lt_one (Nat.succ_pos N) h0 h1
        (j := m.1 + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt m.isLt) (by simpa using hx)
      rw [Real.globalP1Interp_eq_self_of_mem_homogP1Submodule zero_lt_one hmem,
        Real.endpointLinearInterp_def, Nat.add_sub_cancel] at hloc
      exact hloc

end ConcreteFEInstantiations

end Papers.arxiv_2409_08362
