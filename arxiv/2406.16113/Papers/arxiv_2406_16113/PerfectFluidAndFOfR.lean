module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uday Chand De, Krishnendu De, "Pseudo
   generalized Ricci-recurrent spacetimes with certain applications to modified gravity",
   arXiv:2406.16113 (v1), https://arxiv.org/abs/2406.16113, DOI:
   https://doi.org/10.1016/j.cjph.2024.05.025. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16113.Defs
import all Papers.arxiv_2406_16113.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# `P(GR_4)` Perfect Fluid Spacetimes and `f(R)` Gravity (Sections 4 and 5)

Formalization of Sections 4 and 5 of U. C. De and K. De, "Pseudo generalized Ricci-recurrent
spacetimes with certain applications to modified gravity" (`arXiv:2406.16113v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sec. 4**: `alpha_eq_of_pfs`, `beta_eq_of_pfs`, `contMDiff_{alpha,beta}_of_pfs`, (5.1)–(5.6),
  `pgr4_pfs_mvfderiv_beta`, `beta_eq_zero_or_ne_zero_of_connected`, `pgr4_pfs_beta_dichotomy`,
  and Theorem 5 (`pgr4_pfs_{beta_zero_darkEnergy,beta_ne_zero_static,classification}`).
- **Sec. 5**: `fOfR_{trace_eq,einstein_effective}` (37–41), GRW identities (`grw_pgr4_*`),
  `thm6_{parallel_v_impossible,repaired_constant_R}`, `pgr4_grw_fOfR_isPerfectFluidEMT`,
  refutations/sharp forms (10z, 14z, 17z–22z, Cor. 2, Rem. 1, Subsec. 5.1 `tanh` model),
  Theorem 7 (`thm7_p_eq`, `thm7_sigma_eq_repaired`, `eq_d7_refutation`), and Subsec. 5.3 / Table 1
  (`effectivePressure`, `effectiveEnergyDensity`, `fOfREffectiveEMT_const_eq`,
  `subsec53_{pEff,sigmaEff}_eq`, `subsec53_{nec,tec,wec,dec,sec}_iff`, `subsec53_grw_epochs_ec`,
  `table1_refutation_*`).
-/

public section

namespace Papers.arxiv_2406_16113

open Bundle CovariantDerivative FiberBundle Module Set TauCeti TauCeti.Manifold
open TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Smoothness of Scalar Curvature and Perfect Fluid Coefficients -/

section SmoothnessAndAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private def dualFrameAt (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis (Fin (finrank ℝ E)) ℝ E) (i : Fin (finrank ℝ E)) :
    Π y : M, TangentSpace I y := fun y ↦ by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  exact if _ : y ∈ e.baseSet then
    g.sharp y ((LinearMap.toContinuousLinearMap (b.coord i)).comp (e.continuousLinearMapAt ℝ y))
  else 0

omit [T2Space M] in
private lemma contMDiffAt_dualFrameAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin (finrank ℝ E)) ℝ E) (i : Fin (finrank ℝ E)) :
    CMDiffAt ∞ (T% (dualFrameAt g x b i)) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let e' := trivializationAt ℝ (Trivial M ℝ) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let A : Π y : M, TangentSpace I y →L[ℝ] Trivial M ℝ y :=
    fun y ↦ (LinearMap.toContinuousLinearMap (b.coord i)).comp (e.continuousLinearMapAt ℝ y)
  have hA : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] Trivial M ℝ z) y (A y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b
      contMDiffOn_id (fun y hy ↦ ⟨hy, by simp [e', Trivial.eq_trivialization]⟩) (A := A) ?_
    intro j; let c : ℝ := if i = j then 1 else 0
    have hconst : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) y c) := fun y ↦ by
      rw [contMDiffAt_section_iff]
      simpa [Trivial.eq_trivialization] using (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ _ y)
    refine (hconst.contMDiffOn (s := e.baseSet)).congr fun y hy ↦ ?_
    simp only [id_eq, Bundle.TotalSpace.mk_inj, A, ContinuousLinearMap.comp_apply,
      TauCeti.Manifold.continuousLinearMapAt_localFrame b hy,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, c]
    simp [eq_comm]
  refine ((g.contMDiffOn_sharp (Φ := A) (le_rfl : (∞ : ℕ∞ω) ≤ ∞) hA).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  dsimp only [dualFrameAt]; rw [dite_eq_left_of_eq_true (eq_true hy)]

omit [T2Space M] in
private lemma apply_dualFrameAt_localFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet)
    (i j : Fin (finrank ℝ E)) :
    g y (dualFrameAt g x b i y)
        ((trivializationAt E (TangentSpace I : M → Type _) x).localFrame b j y) =
      if i = j then 1 else 0 := by
  dsimp only [dualFrameAt]; rw [dite_eq_left_of_eq_true (eq_true hy), g.apply_sharp_apply]
  change (b.coord i) ((trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearMapAt
    ℝ y ((trivializationAt E (TangentSpace I : M → Type _) x).localFrame b j y)) = _
  rw [TauCeti.Manifold.continuousLinearMapAt_localFrame b hy, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply]; simp [eq_comm]

private lemma contMDiff_scalarCurvature_of_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature cov) := by
  intro x
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hev : g.scalarCurvature cov =ᶠ[𝓝 x]
      fun y ↦ ∑ i, cov.ricciTensor y (e.localFrame b i y) (dualFrameAt g x b i y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [g.scalarCurvature_def]
    have hsum := LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
      (cov.ricciTensor y) (e.basisAt b hy) (fun i ↦ dualFrameAt g x b i y) fun i j ↦ by
      rw [← e.localFrame_apply_of_mem_baseSet b hy, ContinuousLinearMap.toBilinForm_apply,
        g.apply_comm y]
      simpa only [eq_comm] using apply_dualFrameAt_localFrame g x b hy j i
    simpa only [← e.localFrame_apply_of_mem_baseSet b hy] using hsum
  exact (ContMDiffAt.sum fun i _ ↦ cov.contMDiffAt_ricciTensor_apply
    (contMDiffAt_localFrame_of_mem (n := ∞) e b i hx)
    (contMDiffAt_dualFrameAt g x b i)).congr_of_eventuallyEq hev

omit [T2Space M] in
private lemma metricTrace_flat_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} {u : TangentSpace I x} (hu : g x u u = -1) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      ((g x u).toLinearMap.smulRight (g x u).toLinearMap) = -1 := by
  rw [← covectorInner_eq_metricTrace_smulRight, covectorInner_flat_flat, hu]

omit [T2Space M] in
private lemma metricTrace_metric_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g x).toBilinForm = 4 := by
  rw [LinearMap.BilinForm.metricTrace_self]
  exact_mod_cast (hdim : Module.finrank ℝ (TangentSpace I x) = 4)

omit [T2Space M] in
private lemma eq_of_perfectFluid_tensor_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {x : M} {u : TangentSpace I x} (hu : g x u u = -1)
    {α₁ β₁ α₂ β₂ : ℝ} (heq : ∀ l k : TangentSpace I x,
      α₁ * g x l k + β₁ * (g x u l * g x u k) = α₂ * g x l k + β₂ * (g x u l * g x u k)) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have htr := congrArg (fun B ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) B)
    (by ext l k; exact heq l k :
      α₁ • (g x).toBilinForm + β₁ • (g x u).toLinearMap.smulRight (g x u).toLinearMap =
        α₂ • (g x).toBilinForm + β₂ • (g x u).toLinearMap.smulRight (g x u).toLinearMap)
  simp only [LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_metric_self g hdim x, metricTrace_flat_self g hu] at htr
  have huu := heq u u; rw [hu] at huu; constructor <;> linarith

private lemma scalarCurvature_pfs (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} (hu : ∀ x : M, g x (u x) (u x) = -1)
    {α β : M → ℝ} (hRic : IsPerfectFluidRicci g cov u α β) (x : M) :
    g.scalarCurvature cov x = 4 * α x - β x := by
  rw [isPerfectFluidRicci_iff] at hRic
  rw [g.scalarCurvature_def,
    show cov.ricciTensor x = α x • (g x).toBilinForm +
        β x • ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) from
      by ext l k; exact hRic x l k,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, metricTrace_metric_self g hdim x,
    metricTrace_flat_self g (hu x)]; ring

/-- Expression for `\alpha` in terms of `R` and `Ric(u, u)` in a 4D perfect fluid spacetime. -/
theorem alpha_eq_of_pfs (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {α β : M → ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) (x : M) :
    α x = (g.scalarCurvature cov x + cov.ricciTensor x (u x) (u x)) / 3 := by
  have := scalarCurvature_pfs g cov hdim hPFS.u_unit_timelike hPFS.ricci_eq x
  have huu := (isPerfectFluidRicci_iff _ _ _ _ _).mp hPFS.ricci_eq x (u x) (u x)
  rw [hPFS.u_unit_timelike x] at huu; linarith

/-- Expression for `\beta` in terms of `R` and `Ric(u, u)` in a 4D perfect fluid spacetime. -/
theorem beta_eq_of_pfs (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {α β : M → ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) (x : M) :
    β x = (g.scalarCurvature cov x + 4 * cov.ricciTensor x (u x) (u x)) / 3 := by
  have := scalarCurvature_pfs g cov hdim hPFS.u_unit_timelike hPFS.ricci_eq x
  have huu := (isPerfectFluidRicci_iff _ _ _ _ _).mp hPFS.ricci_eq x (u x) (u x)
  rw [hPFS.u_unit_timelike x] at huu; linarith

/-- Unconditional smoothness of `\alpha` in a 4D perfect fluid spacetime. -/
theorem contMDiff_alpha_of_pfs (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {α β : M → ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) : ContMDiff I 𝓘(ℝ) ∞ α := by
  rw [show α = fun x ↦ (g.scalarCurvature cov x + cov.ricciTensor x (u x) (u x)) / 3 from
    funext (alpha_eq_of_pfs g cov hdim hPFS)]
  exact fun x ↦ ((contMDiff_scalarCurvature_of_metric g cov x).add
    (cov.contMDiffAt_ricciTensor_apply (hPFS.u_smooth x) (hPFS.u_smooth x))).div_const 3

/-- Unconditional smoothness of `\beta` in a 4D perfect fluid spacetime. -/
theorem contMDiff_beta_of_pfs (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {α β : M → ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) : ContMDiff I 𝓘(ℝ) ∞ β := by
  rw [show β = fun x ↦ (g.scalarCurvature cov x + 4 * cov.ricciTensor x (u x) (u x)) / 3 from
    funext (beta_eq_of_pfs g cov hdim hPFS)]
  exact fun x ↦ ((contMDiff_scalarCurvature_of_metric g cov x).add (contMDiffAt_const.mul
    (cov.contMDiffAt_ricciTensor_apply (hPFS.u_smooth x) (hPFS.u_smooth x)))).div_const 3

end SmoothnessAndAlgebra

section ManifoldEnv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-! ### 2. Section 4: `P(GR_4)` Perfect Fluid Spacetimes (Eqs. 5.1–5.10, c5, Theorem 5) -/

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Orthogonality of a unit timelike velocity field and its covariant derivative (eq. 5.3):
`g(u, \nabla_k u) = 0`. -/
theorem unit_timelike_ortho_cov (hcov : g.IsMetricCompatible cov)
    {u : Π x : M, TangentSpace I x}
    (hu_s : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)))
    (hu : ∀ x : M, g x (u x) (u x) = -1) (x : M) (k : TangentSpace I x) :
    g x (u x) (cov u x k) = 0 := by
  have hd := congrArg (fun f ↦ mvfderiv I f x k) (funext hu : (fun y ↦ g y (u y) (u y)) = _)
  have hud : MDiffAt (T% u) x := (hu_s x).mdifferentiableAt (by simp)
  rw [hcov.mvfderiv_eq hud hud k, mvfderiv_const, zero_apply, g.apply_comm x (cov u x k) (u x)]
    at hd
  linarith

/-- Covariant derivative of the perfect-fluid Ricci tensor (paper eq. 5.1). -/
theorem pgr4_pfs_derivRicci [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {α β : M → ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) (x : M) (i j k : TangentSpace I x) :
    cov.derivRicciTensor x i j k =
      mvfderiv I α x k * g x i j + mvfderiv I β x k * (g x (u x) i * g x (u x) j) +
        β x * (g x (u x) i * g x (cov u x k) j + g x (u x) j * g x (cov u x k) i) := by
  obtain ⟨Is, hIs, rfl⟩ := exists_contMDiff_section_eq I E ∞ i
  obtain ⟨Js, hJs, rfl⟩ := exists_contMDiff_section_eq I E ∞ j
  have hαd : MDiffAt α x := (contMDiff_alpha_of_pfs g cov hdim hPFS x).mdifferentiableAt (by simp)
  have hβd : MDiffAt β x := (contMDiff_beta_of_pfs g cov hdim hPFS x).mdifferentiableAt (by simp)
  have hud : MDiffAt (T% u) x := (hPFS.u_smooth x).mdifferentiableAt (by simp)
  have hId : MDiffAt (T% Is) x := (hIs x).mdifferentiableAt (by simp)
  have hJd : MDiffAt (T% Js) x := (hJs x).mdifferentiableAt (by simp)
  have hgIJ := g.mdifferentiableAt_apply hId hJd
  have hguI := g.mdifferentiableAt_apply hud hId
  have hguJ := g.mdifferentiableAt_apply hud hJd
  have h1 : MDiffAt (fun y ↦ α y * g y (Is y) (Js y)) x := hαd.mul hgIJ
  have h2 : MDiffAt (fun y ↦ g y (u y) (Is y) * g y (u y) (Js y)) x := hguI.mul hguJ
  have h3 : MDiffAt (fun y ↦ β y * (g y (u y) (Is y) * g y (u y) (Js y))) x := hβd.mul h2
  have hRic := (isPerfectFluidRicci_iff _ _ _ _ _).mp hPFS.ricci_eq
  rw [cov.derivRicciTensor_apply hId hJd k,
    show (fun y ↦ cov.ricciTensor y (Is y) (Js y)) =
        fun y ↦ α y * g y (Is y) (Js y) + β y * (g y (u y) (Is y) * g y (u y) (Js y)) from
      funext fun y ↦ hRic y (Is y) (Js y),
    mvfderiv_fun_add h1 h3, mvfderiv_fun_mul hαd hgIJ, mvfderiv_fun_mul hβd h2,
    mvfderiv_fun_mul hguI hguJ]
  simp only [add_apply, smul_apply, smul_eq_mul, hcov.mvfderiv_eq hId hJd k,
    hcov.mvfderiv_eq hud hId k, hcov.mvfderiv_eq hud hJd k,
    hRic x (cov Is x k) (Js x), hRic x (Is x) (cov Js x k)]; ring

section PGR4PFS

variable [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov)
  (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x}
  {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
  (hP : IsPseudoGenRicciRecurrent g cov u v w D)
  {α β : M → ℝ} (hPFS : IsPerfectFluidSpacetime g cov u α β)
include hcov hdim hP hPFS

/-- Recurrence identity for a `P(GR_4)` perfect fluid spacetime (paper eq. 5.2). -/
theorem pgr4_pfs_recurrence_eq (x : M) (i j k : TangentSpace I x) :
    β x * (g x (u x) i * g x (cov u x k) j + g x (u x) j * g x (cov u x k) i) =
      (α x * g x (u x) k + v x k - mvfderiv I α x k) * g x i j +
        (β x * g x (u x) k - mvfderiv I β x k) * (g x (u x) i * g x (u x) j) +
        w x k * D x i j := by
  have h1 := pgr4_pfs_derivRicci hcov hdim hPFS x i j k
  have h2 := hP.ricci_recurrence x i j k
  rw [(isPerfectFluidRicci_iff _ _ _ _ _).mp hPFS.ricci_eq x i j] at h2; linarith

/-- Contracting eq. (5.2) with `u^i` (paper eq. 5.4). -/
theorem pgr4_pfs_beta_cov_eq_p_smul (x : M) (k j : TangentSpace I x) :
    β x * g x (cov u x k) j =
      (β x * g x (u x) k - mvfderiv I β x k - α x * g x (u x) k - v x k + mvfderiv I α x k) *
        g x (u x) j := by
  have h52 := pgr4_pfs_recurrence_eq hcov hdim hP hPFS x (u x) j k
  have hD0 : D x (u x) j = 0 := by rw [(hP.D_symm x).eq]; exact hP.D_ortho x j
  rw [hP.u_unit_timelike x, hD0, g.apply_comm x (cov u x k) (u x),
    unit_timelike_ortho_cov hcov hP.u_smooth hP.u_unit_timelike x k] at h52; linarith

/-- Vanishing of the auxiliary 1-form `p_k` in eq. (5.4) (paper eq. 5.5). -/
theorem pgr4_pfs_p_eq_zero (x : M) (k : TangentSpace I x) :
    β x * g x (u x) k - mvfderiv I β x k - α x * g x (u x) k - v x k + mvfderiv I α x k = 0 := by
  have h54 := pgr4_pfs_beta_cov_eq_p_smul hcov hdim hP hPFS x k (u x)
  rw [hP.u_unit_timelike x, g.apply_comm x (cov u x k) (u x),
    unit_timelike_ortho_cov hcov hP.u_smooth hP.u_unit_timelike x k] at h54; linarith

/-- Fundamental dichotomy equation `\beta \nabla_k u = 0` (paper eq. 5.6). -/
theorem pgr4_pfs_beta_smul_cov_eq_zero (x : M) (k : TangentSpace I x) :
    β x • cov u x k = 0 := by
  refine (g.nondegenerate x).1 _ fun j ↦ ?_; change g x (β x • cov u x k) j = 0
  rw [map_smul, smul_apply, smul_eq_mul, pgr4_pfs_beta_cov_eq_p_smul hcov hdim hP hPFS x k j,
    pgr4_pfs_p_eq_zero hcov hdim hP hPFS x k, zero_mul]

/-- Tracing eq. (5.2) with `g^{ij}` yields the linear ODE `d\beta = \beta u^\flat`. -/
theorem pgr4_pfs_mvfderiv_beta (x : M) (k : TangentSpace I x) :
    mvfderiv I β x k = β x * g x (u x) k := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    (α x * g x (u x) k + v x k - mvfderiv I α x k) • (g x).toBilinForm +
      (β x * g x (u x) k - mvfderiv I β x k) •
        ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) +
      w x k • D x
  have hB0 : B = 0 := by
    ext i j; have h52 := pgr4_pfs_recurrence_eq hcov hdim hP hPFS x i j k
    have h56 (w' : TangentSpace I x) : β x * g x (cov u x k) w' = 0 := by
      simpa only [map_smul, smul_apply, smul_eq_mul, map_zero, zero_apply] using congrArg
        (fun z ↦ g x z w') (pgr4_pfs_beta_smul_cov_eq_zero hcov hdim hP hPFS x k)
    rw [show β x * (g x (u x) i * g x (cov u x k) j + g x (u x) j * g x (cov u x k) i) = 0 by
      linear_combination g x (u x) i * h56 j + g x (u x) j * h56 i] at h52
    simpa [B] using h52.symm
  have htr := congrArg (fun T ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) T) hB0
  simp only [B, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_metric_self g hdim x, metricTrace_flat_self g (hP.u_unit_timelike x),
    hP.D_trace_zero x, mul_zero, add_zero, LinearMap.BilinForm.metricTrace_zero] at htr
  linarith [pgr4_pfs_p_eq_zero hcov hdim hP hPFS x k]

end PGR4PFS

omit [T2Space M] in
/-- Global connected ODE dichotomy: any smooth scalar `\beta` solving `d\beta = \beta u^\flat`
along a smooth vector field `u` on a preconnected manifold either vanishes everywhere or vanishes
nowhere. -/
theorem beta_eq_zero_or_ne_zero_of_connected {u : Π x : M, TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M)))
    {β : M → ℝ} (hβ : ContMDiff I 𝓘(ℝ) ∞ β) [PreconnectedSpace M]
    (hderiv : ∀ (x : M) (k : TangentSpace I x), mvfderiv I β x k = β x * g x (u x) k) :
    (∀ x : M, β x = 0) ∨ (∀ x : M, β x ≠ 0) := by
  let Z : Set M := {x : M | β x = 0}
  have hZ_closed : IsClosed Z := isClosed_eq hβ.continuous continuous_const
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
    let c := extChartAt I x₀; let b := Module.finBasis ℝ E
    let e := trivializationAt E (TangentSpace I : M → Type _) x₀
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x₀)
    let S : Set E := range I ∩ Metric.ball (c x₀) r
    have hS_conv : Convex ℝ S := I.convex_range.inter (convex_ball _ _)
    have hcx₀ : c x₀ ∈ S :=
      ⟨extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀), Metric.mem_ball_self hr⟩
    have hzero_S : ∀ z ∈ S, β (c.symm z) = 0 := by
      intro z hz
      let γ : ℝ → E := fun t ↦ (1 - t) • c x₀ + t • z
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
        hS_conv hcx₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hγ_tgt : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ c.target := fun t ht ↦
        hball ⟨(hγ_mem t ht).2, (hγ_mem t ht).1⟩
      let ψ : ℝ → M := c.symm ∘ γ; let φ : ℝ → ℝ := β ∘ ψ; let w : E := z - c x₀
      let a : ℝ → ℝ := fun t ↦ ∑ i, b.coord i w * g (ψ t) (u (ψ t)) (e.localFrame b i (ψ t))
      have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
        (continuousOn_extChartAt_symm x₀).comp (by fun_prop : Continuous γ).continuousOn hγ_tgt
      have ha_cont : ContinuousOn a (Icc 0 1) :=
        continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul fun t ht ↦ by
          have hψe : ψ t ∈ e.baseSet := by
            have := c.map_target (hγ_tgt t ht)
            dsimp only [e]; rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
          exact (g.mdifferentiableAt_apply ((hu (ψ t)).mdifferentiableAt (by simp))
            ((contMDiffAt_localFrame_of_mem (n := ∞) e b i hψe).mdifferentiableAt
              (by simp))).continuousAt.comp_continuousWithinAt (hψ_cont t ht)
      obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn ha_cont.abs).bddAbove
      have hφ0 : φ 0 = 0 := by
        simpa [φ, ψ, γ, c.left_inv (mem_extChartAt_source x₀)] using show β x₀ = 0 from hx₀
      have hφ_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ (φ t * a t) (Ici t) t := by
        intro t ht
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        have hψt_chart : ψ t ∈ (chartAt H x₀).source := by
          have := c.map_target (hγ_tgt t ht01); rwa [← extChartAt_source I]
        have hψt_base : ψ t ∈ e.baseSet := by
          dsimp only [e]; rw [TangentBundle.trivializationAt_baseSet]; exact hψt_chart
        have hγ_d : HasDerivAt γ w t := by
          have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (c x₀)
          simpa [γ, w, sub_eq_add_neg, add_comm] using h1.fun_add ((hasDerivAt_id t).smul_const z)
        have hψ_mf := (mdifferentiableWithinAt_extChartAt_symm
          (hγ_tgt t ht01)).hasMFDerivWithinAt.comp t
          (hγ_d.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt (s := Icc 0 1))
          (fun s hs ↦ (hγ_mem s hs).1)
        have hφ_mf := ((hβ (ψ t)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t hψ_mf
        have hφ_fd : HasDerivWithinAt φ
            (mvfderiv I β (ψ t) (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (γ t) w))
            (Icc 0 1) t := by
          rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
          refine hφ_mf.hasFDerivWithinAt.congr_fderiv ?_
          ext; change (mfderiv% β (ψ t))
              ((mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (γ t)) ((1 : ℝ) • w)) =
            (1 : ℝ) • (mvfderiv I β (ψ t) (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (γ t) w))
          rw [one_smul, one_smul]; exact (mvfderiv_apply_eq_mfderiv_apply β (ψ t) _).symm
        have hsymm_w : mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (γ t) w = e.symmL ℝ (ψ t) w :=
          DFunLike.congr_fun (by rw [← c.right_inv (hγ_tgt t ht01)]; exact
            (TangentBundle.symmL_trivializationAt hψt_chart).symm) w
        have he_sum : e.symmL ℝ (ψ t) w = ∑ i, b.coord i w • e.localFrame b i (ψ t) := by
          conv_lhs => rw [← b.sum_repr w]
          simp only [map_sum, map_smul, ← b.coord_apply, symmL_basis_eq_localFrame b hψt_base]
        have hval : mvfderiv I β (ψ t) (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (γ t) w) =
            φ t * a t := by
          rw [hsymm_w, he_sum, hderiv (ψ t), map_sum]
          dsimp only [φ, a, Function.comp_apply]; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        rw [hval] at hφ_fd; exact hφ_fd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
      have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ t * a t‖ ≤ K * ‖φ t‖ := fun t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) (abs_nonneg _)
      simpa only [φ, Function.comp_apply, ψ, γ, sub_self, zero_smul, one_smul, zero_add] using
        eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
          (hβ.continuous.comp_continuousOn hψ_cont) hφ_deriv hφ0 hbound 1 ⟨zero_le_one, le_rfl⟩
    filter_upwards [(continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
      (isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source x₀)] with y hy hy_s
    exact (c.left_inv hy_s ▸ hzero_S (c y)
      ⟨extChartAt_target_subset_range x₀ (c.map_source hy_s), hy⟩ : β y = 0)
  rcases isClopen_iff.mp ⟨hZ_closed, hZ_open⟩ with hbot | htop
  · right; exact fun x hbx ↦ (hbot ▸ hbx : x ∈ (∅ : Set M)).elim
  · left; exact fun x ↦ (htop ▸ _root_.trivial : x ∈ Z)

/-- Global dichotomy `\beta \equiv 0 \vee \forall x, \beta x \ne 0` for a connected `P(GR_4)`
perfect fluid spacetime. -/
theorem pgr4_pfs_beta_dichotomy [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (hdim : Module.finrank ℝ E = 4) [PreconnectedSpace M]
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    {α β : M → ℝ} (hPFS : IsPerfectFluidSpacetime g cov u α β) :
    (∀ x : M, β x = 0) ∨ (∀ x : M, β x ≠ 0) :=
  beta_eq_zero_or_ne_zero_of_connected hP.u_smooth (contMDiff_beta_of_pfs g cov hdim hPFS)
    (pgr4_pfs_mvfderiv_beta hcov hdim hP hPFS)

/-- Case 1 of Theorem 5: if `\beta \equiv 0` and Einstein's field equations hold for a perfect
fluid (`\kappa \ne 0`), the spacetime represents a dark energy epoch. -/
theorem pgr4_pfs_beta_zero_darkEnergy [ContMDiffCovariantDerivative cov ∞]
    (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x} {α β σ p : M → ℝ} {κ : ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) (hβ0 : ∀ x : M, β x = 0)
    (hEFE : SatisfiesEinsteinFieldEqs g cov (perfectFluidEMT g u σ p) κ) (hκ : κ ≠ 0) :
    IsDarkEnergyEpoch σ p := by
  have hRic := (perfectFluid_efe_iff g cov hdim hPFS.u_unit_timelike σ p κ).mp hEFE
  intro x
  have heq := (eq_of_perfectFluid_tensor_eq g hdim (hPFS.u_unit_timelike x) fun l k ↦
    ((isPerfectFluidRicci_iff _ _ _ _ _).mp hPFS.ricci_eq x l k).symm.trans
      ((isPerfectFluidRicci_iff _ _ _ _ _).mp hRic x l k)).2
  rw [hβ0 x] at heq; exact (mul_eq_zero.mp heq.symm).resolve_left hκ

/-- Case 2 of Theorem 5: if `\beta` vanishes nowhere in a `P(GR_4)` perfect fluid spacetime, then
`u` is parallel, conservative, acceleration-free, divergence-free, vorticity-free, shear-free, and
the spacetime is static. -/
theorem pgr4_pfs_beta_ne_zero_static [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {α β : M → ℝ}
    (hPFS : IsPerfectFluidSpacetime g cov u α β) (hβne : ∀ x : M, β x ≠ 0) :
    IsParallelVectorField cov u ∧ IsConservativeVectorField g cov u ∧ IsAccelFree cov u ∧
      (∀ x, TauCeti.Manifold.divVec cov u x = 0) ∧
      IsVorticityFree g cov u ∧ IsShearFree g cov u ∧ IsStaticSpacetime g cov u := by
  have hpar : IsParallelVectorField cov u := fun x k ↦
    (smul_eq_zero.mp (pgr4_pfs_beta_smul_cov_eq_zero hcov hdim hP hPFS x k)).resolve_left (hβne x)
  obtain ⟨hc, ha, hd, hv, hs, hk, hi⟩ := hpar.kinematics
  exact ⟨hpar, hc, ha, hd, hv, hs, ⟨hP.isTimelikeVectorField, hk, hi⟩⟩

/-- **Theorem 5** (connected `P(GR_4)` perfect fluid spacetime classification). -/
theorem pgr4_pfs_classification [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (hdim : Module.finrank ℝ E = 4) [ConnectedSpace M]
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    {α β σ p : M → ℝ} (hPFS : IsPerfectFluidSpacetime g cov u α β)
    {κ : ℝ} (hEFE : SatisfiesEinsteinFieldEqs g cov (perfectFluidEMT g u σ p) κ) (hκ : κ ≠ 0) :
    IsDarkEnergyEpoch σ p ∨
      (IsParallelVectorField cov u ∧ IsConservativeVectorField g cov u ∧ IsAccelFree cov u ∧
        (∀ x, TauCeti.Manifold.divVec cov u x = 0) ∧
        IsVorticityFree g cov u ∧ IsShearFree g cov u ∧ IsStaticSpacetime g cov u) := by
  rcases pgr4_pfs_beta_dichotomy hcov hdim hP hPFS with h0 | hne
  · exact Or.inl (pgr4_pfs_beta_zero_darkEnergy hdim hPFS h0 hEFE hκ)
  · exact Or.inr (pgr4_pfs_beta_ne_zero_static hcov hdim hP hPFS hne)

/-! ### 3. Section 5: `f(\mathcal{R})` Field Equations and Standing `P(GR_4)` GRW Identities -/

/-- Trace of the `f(\mathcal{R})` field equations in 4D (paper eq. 37). -/
theorem fOfR_trace_eq [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    (F : ℝ → ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (coeff : ℝ)
    (hF : SatisfiesFOfRGravity g cov F T coeff) (x : M) :
    3 * dAlembertian g cov (fun y ↦ deriv F (g.scalarCurvature cov y)) x +
        g.scalarCurvature cov x * deriv F (g.scalarCurvature cov x) -
        2 * F (g.scalarCurvature cov x) =
      coeff * (g x).toBilinForm.metricTrace (g.nondegenerate x) (T x) := by
  let R := g.scalarCurvature cov
  have htr := congrArg (fun B ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) B)
    (by ext l k; exact hF x l k :
      deriv F (R x) • cov.ricciTensor x - (F (R x) / 2) • (g x).toBilinForm +
        dAlembertian g cov (fun y ↦ deriv F (R y)) x • (g x).toBilinForm -
        covHessian cov (fun y ↦ deriv F (R y)) x = coeff • T x)
  simp only [LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, ← g.scalarCurvature_def cov x, ← dAlembertian_def,
    metricTrace_metric_self g hdim x] at htr
  linarith

/-- Effective Einstein form of the `f(\mathcal{R})` field equations (paper eqs. 38 and 41). -/
theorem fOfR_einstein_effective [ContMDiffCovariantDerivative cov ∞]
    (F : ℝ → ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (coeff : ℝ)
    (hF : SatisfiesFOfRGravity g cov F T coeff) (hcoeff : coeff ≠ 0) (x : M)
    (l k : TangentSpace I x) :
    (deriv F (g.scalarCurvature cov x) * cov.ricciTensor x l k -
        (g.scalarCurvature cov x * deriv F (g.scalarCurvature cov x) / 2) * g x l k =
      coeff * fOfREffectiveEMT g cov F T coeff x l k) ∧
      (deriv F (g.scalarCurvature cov x) ≠ 0 →
        cov.ricciTensor x l k - (g.scalarCurvature cov x / 2) * g x l k =
          (coeff / deriv F (g.scalarCurvature cov x)) *
            fOfREffectiveEMT g cov F T coeff x l k) := by
  have hfe := hF x l k; dsimp only at hfe
  rw [fOfREffectiveEMT_apply, fOfRCurvatureEMT_apply, mul_add, ← mul_assoc,
    mul_inv_cancel₀ hcoeff, one_mul]
  exact ⟨by linarith, fun hF' ↦ by field_simp [hF']; linarith⟩

section GRWIdentities

variable [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov)
  (ht : cov.torsion = 0) {u : Π x : M, TangentSpace I x}
  {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
  (hP : IsPseudoGenRicciRecurrent g cov u v w D)
  {φ θ : M → ℝ} (hG : IsGRWTorseFormingData g cov u φ θ)
include hcov hP hG

private lemma grw_pgr4_phi_mul_ricci (x : M) (a k' : TangentSpace I x) :
    φ x * cov.ricciTensor x a k' =
      θ x * φ x * g x k' a + mvfderiv I θ x k' * g x (u x) a -
        θ x * g x (u x) k' * g x (u x) a - v x k' * g x (u x) a := by
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  have hAd : MDiffAt (T% A) x := (hA x).mdifferentiableAt (by simp)
  have hud : MDiffAt (T% u) x := (hP.u_smooth x).mdifferentiableAt (by simp)
  have hrec := hP.ricci_recurrence x (A x) (u x) k'
  rw [hG.ricci_eigen x (A x), hP.D_ortho x (A x), mul_zero, add_zero] at hrec
  have hda := cov.derivRicciTensor_apply hAd hud k'
  rw [show (fun y ↦ cov.ricciTensor y (A y) (u y)) = fun y ↦ θ y * g y (u y) (A y) from
      funext fun y ↦ hG.ricci_eigen y (A y),
    mvfderiv_fun_mul ((hG.contMDiff_θ x).mdifferentiableAt (by simp))
      (g.mdifferentiableAt_apply hud hAd)] at hda
  simp only [add_apply, smul_apply, smul_eq_mul] at hda
  rw [hcov.mvfderiv_eq hud hAd k', hG.ricci_eigen x (cov A x k')] at hda
  have hric_cov : cov.ricciTensor x (A x) (cov u x k') =
      φ x * cov.ricciTensor x (A x) k' + φ x * θ x * g x (u x) k' * g x (u x) (A x) := by
    rw [hG.cov_apply x k', map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
      hG.ricci_eigen x (A x)]; ring
  rw [hrec, hric_cov, hG.torse_forming x k' (A x), g.apply_comm x (A x) (u x)] at hda; linarith

include ht

private lemma grw_pgr4_mvfderiv_theta_sub_v (x : M) (k : TangentSpace I x) :
    mvfderiv I θ x k - v x k = θ x * g x (u x) k := by
  have h45 := grw_pgr4_phi_mul_ricci hcov hP hG x (u x) k
  rw [hcov.ricciTensor_comm ht x (u x) k, hG.ricci_eigen x k, hP.u_unit_timelike x,
    g.apply_comm x k (u x)] at h45; linarith

/-- Unconditional scalar relation `f_1 - f_3 - \theta = 0` in a `P(GR_n)` GRW spacetime. -/
theorem grw_pgr4_f1_sub_f3_sub_theta_eq_zero (x : M) :
    v x (u x) - mvfderiv I θ x (u x) - θ x = 0 := by
  have h := grw_pgr4_mvfderiv_theta_sub_v hcov ht hP hG x (u x)
  rw [hP.u_unit_timelike x] at h; linarith

/-- Perfect-fluid form of the Ricci tensor in a `P(GR_4)` GRW spacetime (paper eq. 4.10). -/
theorem grw_pgr4_ricci_eq (x : M) (l k : TangentSpace I x) :
    cov.ricciTensor x l k = θ x * g x l k +
      ((v x (u x) - mvfderiv I θ x (u x) - θ x) / φ x) * (g x (u x) l * g x (u x) k) := by
  have h45 := grw_pgr4_phi_mul_ricci hcov hP hG x l k
  have h49 := grw_pgr4_mvfderiv_theta_sub_v hcov ht hP hG x k
  have h49u := grw_pgr4_f1_sub_f3_sub_theta_eq_zero hcov ht hP hG x
  rw [g.apply_comm x k l, show mvfderiv I θ x k = (v x (u x) - mvfderiv I θ x (u x)) *
    g x (u x) k + v x k by linear_combination h49 - g x (u x) k * h49u] at h45
  field_simp [hG.φ_ne_zero x]; linarith

variable (hdim : Module.finrank ℝ E = 4)
include hdim

/-- Contracted expression for `\beta` in a `P(GR_4)` GRW spacetime (paper eq. ee5). -/
theorem grw_pgr4_beta_eq (x : M) :
    (v x (u x) - mvfderiv I θ x (u x) - θ x) / φ x = 4 * θ x - g.scalarCurvature cov x := by
  have hRic : IsPerfectFluidRicci g cov u θ
      (fun y ↦ (v y (u y) - mvfderiv I θ y (u y) - θ y) / φ y) :=
    (isPerfectFluidRicci_iff _ _ _ _ _).mpr (grw_pgr4_ricci_eq hcov ht hP hG)
  linarith [scalarCurvature_pfs g cov hdim hP.u_unit_timelike hRic x]

/-- Ricci tensor expressed via `\theta` and `R` (paper eq. eee5). -/
theorem grw_pgr4_ricci_scalar_eq (x : M) (l k : TangentSpace I x) :
    cov.ricciTensor x l k =
      θ x * g x l k + (4 * θ x - g.scalarCurvature cov x) * (g x (u x) l * g x (u x) k) := by
  rw [grw_pgr4_ricci_eq hcov ht hP hG x l k, grw_pgr4_beta_eq hcov ht hP hG hdim x]

/-- Covariant derivative of eq. (eee5) (paper eq. 1z). -/
theorem grw_pgr4_derivRicci_eq (x : M) (j k i : TangentSpace I x) :
    cov.derivRicciTensor x j k i =
      mvfderiv I θ x i * g x j k +
        (4 * mvfderiv I θ x i - mvfderiv I (g.scalarCurvature cov) x i) *
          (g x (u x) j * g x (u x) k) +
        (4 * θ x - g.scalarCurvature cov x) *
          (g x (u x) k * g x (cov u x i) j + g x (u x) j * g x (cov u x i) k) := by
  have hPFS : IsPerfectFluidSpacetime g cov u θ (fun y ↦ 4 * θ y - g.scalarCurvature cov y) :=
    ⟨hP.u_smooth, hP.u_unit_timelike, ⟨x, Or.inl (hG.θ_ne_zero x)⟩,
      (isPerfectFluidRicci_iff _ _ _ _ _).mpr (grw_pgr4_ricci_scalar_eq hcov ht hP hG hdim)⟩
  have h51 := pgr4_pfs_derivRicci hcov hdim hPFS x j k i
  have hθd : MDiffAt θ x := (hG.contMDiff_θ x).mdifferentiableAt (by simp)
  have h4θd : MDiffAt (fun y ↦ 4 * θ y) x := mdifferentiableAt_const.mul hθd
  have hdβ : mvfderiv I (fun y ↦ 4 * θ y - g.scalarCurvature cov y) x i =
      4 * mvfderiv I θ x i - mvfderiv I (g.scalarCurvature cov) x i := by
    rw [mvfderiv_fun_sub h4θd (g.mdifferentiableAt_scalarCurvature cov x), sub_apply,
      show (fun y ↦ 4 * θ y) = fun y ↦ (4 : ℝ) • θ y from rfl, mvfderiv_const_smul hθd (4 : ℝ),
      smul_apply, smul_eq_mul]
  change _ = _ at h51; rw [hdβ] at h51; linear_combination h51

/-- Paper eq. (2z): contracting eq. (1z) with `u^k`. -/
theorem grw_pgr4_two_z (x : M) (i j : TangentSpace I x) :
    (4 * θ x - g.scalarCurvature cov x) * g x (cov u x i) j =
      (mvfderiv I (g.scalarCurvature cov) x i - 3 * mvfderiv I θ x i) * g x (u x) j -
        cov.derivRicciTensor x j (u x) i := by
  have h1z := grw_pgr4_derivRicci_eq hcov ht hP hG hdim x j (u x) i
  rw [hP.u_unit_timelike x, g.apply_comm x j (u x), g.apply_comm x (cov u x i) (u x),
    unit_timelike_ortho_cov hcov hP.u_smooth hP.u_unit_timelike x i] at h1z; linarith

/-- Paper eq. (3z): contracting eq. (2z) with `u^i`. -/
theorem grw_pgr4_three_z (x : M) (j : TangentSpace I x) :
    (4 * θ x - g.scalarCurvature cov x) * g x (accelVec cov u x) j =
      (mvfderiv I (g.scalarCurvature cov) x (u x) - 3 * mvfderiv I θ x (u x) + θ x - v x (u x)) *
        g x (u x) j := by
  have h2z := grw_pgr4_two_z hcov ht hP hG hdim x (u x) j
  have hrec := hP.ricci_recurrence x j (u x) (u x)
  rw [hG.ricci_eigen x j, hP.u_unit_timelike x, hP.D_ortho x j, mul_zero, add_zero,
    g.apply_comm x j (u x)] at hrec
  rw [accelVec_def, h2z, hrec]; ring

/-- Unconditional identity `4\theta = \mathcal{R}` in a `P(GR_4)` GRW spacetime. -/
theorem grw_pgr4_four_mul_theta_eq_scalarCurvature (x : M) :
    4 * θ x = g.scalarCurvature cov x := by
  have hβ := grw_pgr4_beta_eq hcov ht hP hG hdim x
  rw [grw_pgr4_f1_sub_f3_sub_theta_eq_zero hcov ht hP hG x, zero_div] at hβ; linarith

/-- Unconditional Ricci proportionality `\mathrm{Ric} = \theta g` in a `P(GR_4)` GRW spacetime. -/
theorem grw_pgr4_ricci_eq_theta_mul_g (x : M) (l k : TangentSpace I x) :
    cov.ricciTensor x l k = θ x * g x l k := by
  rw [grw_pgr4_ricci_scalar_eq hcov ht hP hG hdim x l k,
    grw_pgr4_four_mul_theta_eq_scalarCurvature hcov ht hP hG hdim x, sub_self, zero_mul, add_zero]

private lemma grw_pgr4_isRicciProportional : g.IsRicciProportional cov θ := by
  rw [g.isRicciProportional_iff]; intro x; rw [g.isPseudoEinsteinAt_iff]
  exact grw_pgr4_ricci_eq_theta_mul_g hcov ht hP hG hdim x

/-- On a connected `P(GR_4)` GRW spacetime, Schur's lemma forces `\theta` to be constant. -/
theorem grw_pgr4_theta_const [ConnectedSpace M] (x y : M) : θ x = θ y :=
  hcov.schur_lemma ht (by omega) (grw_pgr4_isRicciProportional hcov ht hP hG hdim) x y

/-- On a connected `P(GR_4)` GRW spacetime, the scalar curvature `\mathcal{R}` is constant. -/
theorem grw_pgr4_scalarCurvature_const [ConnectedSpace M] (x y : M) :
    g.scalarCurvature cov x = g.scalarCurvature cov y := by
  have h4θ := grw_pgr4_four_mul_theta_eq_scalarCurvature hcov ht hP hG hdim
  rw [← h4θ x, ← h4θ y, grw_pgr4_theta_const hcov ht hP hG hdim x y]

/-- Paper eq. (9z) on a `P(GR_4)` GRW spacetime:
`v = -\theta u^\flat = -(v u) u^\flat` (with `v u = \theta`). -/
theorem grw_pgr4_v_eq (x : M) :
    v x = (-θ x) • g x (u x) ∧ v x (u x) = θ x ∧ v x = (-(v x (u x))) • g x (u x) := by
  have hd : mvfderiv I θ x = 0 := ContinuousLinearMap.ext
    (hcov.mvfderiv_einsteinFactor_eq_zero ht (by omega)
      (grw_pgr4_isRicciProportional hcov ht hP hG hdim) x)
  have hv_eq : v x = (-θ x) • g x (u x) := by
    ext k; have hsub := grw_pgr4_mvfderiv_theta_sub_v hcov ht hP hG x k
    rw [hd, zero_apply, zero_sub] at hsub; simp only [smul_apply, smul_eq_mul]; linarith
  have hvu : v x (u x) = θ x := by rw [hv_eq, smul_apply, smul_eq_mul, hP.u_unit_timelike x]; ring
  exact ⟨hv_eq, hvu, by rw [hvu]; exact hv_eq⟩

end GRWIdentities

/-- Vanishing of the acceleration vector field `\dot{u} = 0` (paper eq. 4z). -/
theorem grw_pgr4_accelVec_eq_zero [ContMDiffCovariantDerivative cov ∞]
    {u : Π x : M, TangentSpace I x} {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) (x : M) : accelVec cov u x = 0 := by
  rw [accelVec_def, hG.cov_apply x (u x), hG.u_unit_timelike x]; simp

section CurvatureDiffEqs

variable [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov)
  (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x}
  {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
  {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
  (hP : IsPseudoGenRicciRecurrent g cov u v w D)
include hcov hdim hP

/-- Derivative of scalar curvature in a `P(GR_4)` spacetime (paper eq. 1.9):
`d\mathcal{R} = \mathcal{R} u^\flat + 4 v`. -/
theorem grw_pgr4_mvfderiv_scalarCurvature (x : M) (i : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature cov) x i =
      g.scalarCurvature cov x * g x (u x) i + 4 * v x i := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [hcov.mvfderiv_scalarCurvature_eq_sum_dualBasis x b i,
    Finset.sum_congr rfl fun a _ ↦ hP.ricci_recurrence x (d a) (b a) i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ a, cov.ricciTensor x (d a) (b a) = g.scalarCurvature cov x by
      rw [g.scalarCurvature_def,
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b],
    show ∑ a, g x (d a) (b a) = 4 by
      rw [← metricTrace_metric_self g hdim x,
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl,
    show ∑ a, D x (d a) (b a) = 0 by
      rw [← hP.D_trace_zero x,
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]]; ring

/-- Paper eq. (5z): `\dot{\mathcal{R}} + \mathcal{R} = 4 f_1`. -/
theorem grw_pgr4_five_z (x : M) :
    mvfderiv I (g.scalarCurvature cov) x (u x) + g.scalarCurvature cov x = 4 * v x (u x) := by
  have h19 := grw_pgr4_mvfderiv_scalarCurvature hcov hdim hP x (u x)
  rw [hP.u_unit_timelike x] at h19; linarith

private lemma contMDiff_v_of_pgr4 :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (v y)) := by
  have hM2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hR_s : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) (g.scalarCurvature cov) := by
    simpa using contMDiff_scalarCurvature_of_metric g cov
  have hRflat := (contMDiff_scalarCurvature_of_metric g cov).smul_section
    (fun y ↦ (g.contMDiff y).clm_bundle_apply (hP.u_smooth y))
  refine (((hR_s.contMDiff_totalSpaceMk_mvfderiv (n := ∞)).sub_section hRflat).const_smul_section
    (a := (1 / 4 : ℝ))).congr fun y ↦ ?_
  rw [Bundle.TotalSpace.mk_inj]; ext i
  have h19 := grw_pgr4_mvfderiv_scalarCurvature hcov hdim hP y i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply', sub_apply, smul_apply, smul_eq_mul]
  linarith

/-- Paper eq. (6z) (and eq. 7z by swapping `i, j`): second covariant derivative of
`\mathcal{R}`. -/
theorem grw_pgr4_six_z (x : M) (j i : TangentSpace I x) :
    covHessian cov (g.scalarCurvature cov) x j i =
      g x (u x) i * mvfderiv I (g.scalarCurvature cov) x j +
        g.scalarCurvature cov x * g x (cov u x j) i + 4 * covDerivCovector cov v x j i := by
  let R := g.scalarCurvature cov; have hv_c := contMDiff_v_of_pgr4 hcov hdim hP
  have hRs : ContMDiff I 𝓘(ℝ) ∞ R := contMDiff_scalarCurvature_of_metric g cov
  have hud : MDiffAt (T% u) x := (hP.u_smooth x).mdifferentiableAt (by simp)
  have hflat : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (g y (u y))) x :=
    ((g.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply hud
  have hdR_eq : mvfderiv I R = (R • fun y ↦ g y (u y)) + (fun _ : M ↦ (4 : ℝ)) • v := by
    ext y a; simpa [R, Pi.add_apply, Pi.smul_apply', smul_eq_mul] using
      grw_pgr4_mvfderiv_scalarCurvature hcov hdim hP y a
  rw [covHessian_eq_covDerivCovector cov hRs x j i, hdR_eq,
    covDerivCovector_add cov ((hRs.smul_section (fun y ↦ (g.contMDiff y).clm_bundle_apply
      (hP.u_smooth y)) x).mdifferentiableAt (by simp)) (((contMDiff_const (c :=
      (4 : ℝ))).smul_section hv_c x).mdifferentiableAt (by simp)) j i,
    covDerivCovector_smul cov ((hRs x).mdifferentiableAt (by simp)) hflat j i,
    covDerivCovector_smul cov mdifferentiableAt_const ((hv_c x).mdifferentiableAt (by simp)) j i,
    covDerivCovector_flat_apply g hcov hud j i]
  simp only [hdR_eq, Pi.add_apply, Pi.smul_apply', add_apply, smul_apply, smul_eq_mul,
    mvfderiv_const, zero_apply, zero_mul, zero_add]; ring

/-- Paper eq. (8z): antisymmetrizing eqs. (6z)–(7z). -/
theorem grw_pgr4_eight_z (ht : cov.torsion = 0) (x : M) (i j : TangentSpace I x) :
    g.scalarCurvature cov x * (g x (cov u x i) j - g x (cov u x j) i) +
      (4 * v x i * g x (u x) j - 4 * g x (u x) i * v x j) +
      4 * (covDerivCovector cov v x i j - covDerivCovector cov v x j i) = 0 := by
  have hsymm := covHessian_symm cov ht (contMDiff_scalarCurvature_of_metric g cov) x i j
  have h6 := grw_pgr4_six_z hcov hdim hP x j i; have h7 := grw_pgr4_six_z hcov hdim hP x i j
  rw [grw_pgr4_mvfderiv_scalarCurvature hcov hdim hP x j] at h6
  rw [grw_pgr4_mvfderiv_scalarCurvature hcov hdim hP x i] at h7; linarith

end CurvatureDiffEqs

/-! ### 4. Theorem 6 Impossibility, Repaired Form, Refutations, and `tanh` Model -/

/-- Covariant Hessian of a constant scalar vanishes identically. -/
theorem covHessian_const_eq_zero (c : ℝ) (x : M) (a b : TangentSpace I x) :
    covHessian cov (fun _ : M ↦ c) x a b = 0 := by
  have hmvf : mvfderiv I (fun _ : M ↦ c) = fun _ ↦ 0 := by ext y z; simp [mvfderiv_const]
  rw [covHessian_eq_covDerivCovector cov (contMDiff_const (c := c)) x a b, hmvf,
    ← extend_apply_self (F := E) b, covDerivCovector_apply_section cov
    (((contMDiff_zeroSection ℝ (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) (n := ∞))
      x).mdifferentiableAt (by simp)) (mdifferentiableAt_extend I E b) a]; simp [mvfderiv_const]

/-- d'Alembertian of a constant scalar vanishes identically. -/
theorem dAlembertian_const_eq_zero (c : ℝ) (x : M) :
    dAlembertian g cov (fun _ : M ↦ c) x = 0 := by
  rw [dAlembertian_def, show covHessian cov (fun _ : M ↦ c) x = 0 from
    by ext a b; exact covHessian_const_eq_zero c x a b, LinearMap.BilinForm.metricTrace_zero]

private lemma covHessian_of_const {f : M → ℝ} (hf : ∀ x y : M, f x = f y) (x : M)
    (a b : TangentSpace I x) : covHessian cov f x a b = 0 := by
  rw [show f = fun _ : M ↦ f x from funext fun y ↦ hf y x]; exact covHessian_const_eq_zero _ x a b

private lemma dAlembertian_of_const {f : M → ℝ} (hf : ∀ x y : M, f x = f y) (x : M) :
    dAlembertian g cov f x = 0 := by
  rw [show f = fun _ : M ↦ f x from funext fun y ↦ hf y x]; exact dAlembertian_const_eq_zero _ x

/-- **Theorem 6 impossibility**: on a connected `P(GR_4)` GRW spacetime, assuming `v` is parallel
(`\nabla v = 0`) is inconsistent with `\theta \ne 0` and `\varphi \ne 0`. -/
theorem thm6_parallel_v_impossible [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    [ConnectedSpace M] {u : Π x : M, TangentSpace I x}
    {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    {φ θ : M → ℝ} (hG : IsGRWTorseFormingData g cov u φ θ)
    (hv_par : ∀ (x : M) (a b : TangentSpace I x), covDerivCovector cov v x a b = 0) : False := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  have hv_eq : v = (fun _ : M ↦ -θ x₀) • fun y ↦ g y (u y) := by
    ext y k; simpa [Pi.smul_apply, smul_apply, smul_eq_mul,
        grw_pgr4_theta_const hcov ht hP hG hdim y x₀] using
      congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L k) (grw_pgr4_v_eq hcov ht hP hG hdim y).1
  have hud : MDiffAt (T% u) x₀ := (hP.u_smooth x₀).mdifferentiableAt (by simp)
  obtain ⟨b, ε, -, -, hε, hb, hbu⟩ := g.exists_pseudoOrthonormalBasis_with_unit_timelike x₀
    (by change Module.finrank ℝ E = 3 + 1; omega) (u x₀) (hP.u_unit_timelike x₀)
  have h0 := hv_par x₀ (b 1) (b 1)
  rw [hv_eq, covDerivCovector_smul cov mdifferentiableAt_const
      (((g.contMDiff x₀).mdifferentiableAt (by simp)).clm_bundle_apply hud) (b 1) (b 1),
    mvfderiv_const, zero_apply, zero_mul, zero_add,
    covDerivCovector_flat_apply g hcov hud (b 1) (b 1), hG.torse_forming x₀ (b 1) (b 1),
    hb 1 1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    show g x₀ (u x₀) (b 1) = 0 by rw [g.apply_comm]; exact hbu 0, mul_zero, add_zero] at h0
  have hε1 : ε 1 ≠ 0 := fun h ↦ by have := hε 1; rw [h] at this; norm_num at this
  exact absurd (by linear_combination h0 : (-θ x₀) * (φ x₀ * ε 1) = 0)
    (mul_ne_zero (neg_ne_zero.mpr (hG.θ_ne_zero x₀)) (mul_ne_zero (hG.φ_ne_zero x₀) hε1))

/-- True perfect-fluid pressure and energy density under `f(\mathcal{R})` gravity with
`\nabla f'(\mathcal{R}) = 0` and `\mathrm{Ric} = \theta g + (4\theta - \mathcal{R}) u^\flat
\otimes u^\flat`, showing paper eq. (17z) flipped the sign of `(4\theta - \mathcal{R}) f'`. -/
theorem fOfR_const_perfectFluid_true_coeffs [ContMDiffCovariantDerivative cov ∞]
    (hdim : Module.finrank ℝ E = 4) {u : Π x : M, TangentSpace I x}
    (hu : ∀ x : M, g x (u x) (u x) = -1) {θ σ p : M → ℝ}
    (hRic : IsPerfectFluidRicci g cov u θ (fun y ↦ 4 * θ y - g.scalarCurvature cov y))
    {F : ℝ → ℝ} {coeff : ℝ} (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) coeff)
    (hcoeff : coeff ≠ 0) (x : M)
    (hH0 : ∀ l k, covHessian cov (fun y ↦ deriv F (g.scalarCurvature cov y)) x l k = 0)
    (hD0 : dAlembertian g cov (fun y ↦ deriv F (g.scalarCurvature cov y)) x = 0) :
    let R := g.scalarCurvature cov x
    p x = -(F R - 2 * θ x * deriv F R) / (2 * coeff) ∧
      σ x = ((6 * θ x - 2 * R) * deriv F R + F R) / (2 * coeff) ∧
      (∀ (κ f' R0 θ0 : ℝ), κ ≠ 0 →
        (((6 * θ0 - 2 * R0) * f' + F R0) / (2 * κ ^ 2) =
          (F R0 - (10 * θ0 - 2 * R0) * f') / (2 * κ ^ 2) ↔ (4 * θ0 - R0) * f' = 0)) := by
  have hRic_x := (isPerfectFluidRicci_iff _ _ _ _ _).mp hRic x
  have heq : deriv F (g.scalarCurvature cov x) * θ x =
        coeff * p x + F (g.scalarCurvature cov x) / 2 ∧
      deriv F (g.scalarCurvature cov x) * (4 * θ x - g.scalarCurvature cov x) =
        coeff * (σ x + p x) :=
    eq_of_perfectFluid_tensor_eq g hdim (hu x) fun l k ↦ by
      have hfe := hF x l k; dsimp only at hfe
      rw [hH0 l k, hD0, hRic_x l k, perfectFluidEMT_apply] at hfe; linarith
  refine ⟨by field_simp [hcoeff]; linarith [heq.1],
    by field_simp [hcoeff]; linarith [heq.1, heq.2], fun κ f' R0 θ0 hκ ↦ ?_⟩
  exact ⟨fun h ↦ by have hm := congrArg (· * (2 * κ ^ 2)) h; field_simp [hκ] at hm; linarith,
    fun h ↦ by field_simp [hκ]; linarith⟩

private lemma grw_pgr4_isPerfectFluidRicci [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D)
    {φ θ : M → ℝ} (hG : IsGRWTorseFormingData g cov u φ θ) :
    IsPerfectFluidRicci g cov u θ (fun y ↦ 4 * θ y - g.scalarCurvature cov y) := by
  rw [isPerfectFluidRicci_iff]; intro y l k
  rw [grw_pgr4_ricci_eq_theta_mul_g hcov ht hP hG hdim y l k,
    grw_pgr4_four_mul_theta_eq_scalarCurvature hcov ht hP hG hdim y]; ring

/-- **Repaired Theorem 6** (connected `P(GR_4)` GRW spacetime in `f(\mathcal{R})` gravity with
constant `\mathcal{R}`, without `\nabla v = 0`): exact `p`, `\sigma`, and `\sigma + p = 0`. -/
theorem thm6_repaired_constant_R [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    [ConnectedSpace M] {u : Π x : M, TangentSpace I x}
    {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) {F : ℝ → ℝ} {σ p : M → ℝ} {κ : ℝ}
    (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) (κ ^ 2)) (hκ : κ ≠ 0) (x : M) :
    p x = -(F (g.scalarCurvature cov x) - 2 * θ x * deriv F (g.scalarCurvature cov x)) /
        (2 * κ ^ 2) ∧
      σ x = (6 * θ x * deriv F (g.scalarCurvature cov x) -
          2 * g.scalarCurvature cov x * deriv F (g.scalarCurvature cov x) +
          F (g.scalarCurvature cov x)) / (2 * κ ^ 2) ∧
      σ x = -p x := by
  have hF'_const : ∀ y z : M, deriv F (g.scalarCurvature cov y) =
      deriv F (g.scalarCurvature cov z) := fun y z ↦ by
    rw [grw_pgr4_scalarCurvature_const hcov ht hP hG hdim y z]
  obtain ⟨hp, hσ, _⟩ := fOfR_const_perfectFluid_true_coeffs hdim hP.u_unit_timelike
    (grw_pgr4_isPerfectFluidRicci hcov ht hdim hP hG) hF (pow_ne_zero 2 hκ) x
    (fun l k ↦ covHessian_of_const hF'_const x l k) (dAlembertian_of_const hF'_const x)
  refine ⟨hp, by rw [hσ]; ring, ?_⟩
  rw [hp, hσ, ← grw_pgr4_four_mul_theta_eq_scalarCurvature hcov ht hP hG hdim x]; ring

/-- **Discussion proposition** (Sec. 6): any connected `P(GR_4)` GRW spacetime satisfying
`f(\mathcal{R})` gravity (`coeff ≠ 0`) forces the energy-momentum tensor `T` to have perfect-fluid
form `T = perfectFluidEMT g u σ p` (specifically `T_{lk} = p g_{lk}` with `\sigma + p = 0`). -/
theorem pgr4_grw_fOfR_isPerfectFluidEMT [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    [ConnectedSpace M] {u : Π x : M, TangentSpace I x}
    {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) {F : ℝ → ℝ}
    {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {coeff : ℝ}
    (hF : SatisfiesFOfRGravity g cov F T coeff) (hcoeff : coeff ≠ 0) :
    ∃ σ p : M → ℝ, IsDarkEnergyEpoch σ p ∧ ∀ x : M, T x = perfectFluidEMT g u σ p x := by
  let p : M → ℝ := fun x ↦
    (deriv F (g.scalarCurvature cov x) * θ x - F (g.scalarCurvature cov x) / 2) / coeff
  refine ⟨-p, p, fun x ↦ by simp [neg_add_cancel], fun x ↦ ?_⟩
  ext l k
  have hF'_const : ∀ y z : M, deriv F (g.scalarCurvature cov y) =
      deriv F (g.scalarCurvature cov z) := fun y z ↦ by
    rw [grw_pgr4_scalarCurvature_const hcov ht hP hG hdim y z]
  have hfe := hF x l k
  dsimp only at hfe
  rw [covHessian_of_const hF'_const x l k, dAlembertian_of_const hF'_const x,
    grw_pgr4_ricci_eq_theta_mul_g hcov ht hP hG hdim x l k] at hfe
  rw [perfectFluidEMT_apply]
  dsimp only [Pi.neg_apply, p]
  rw [neg_add_cancel, zero_mul, zero_add]
  field_simp [hcoeff]
  linarith

/-- Sharp conditional Hessian identity under `v = -f_1 u^\flat` and `\nabla v = 0`: eq. (10z)
omits `+ \mathcal{R} \varphi (g_{ij} + u_i u_j)`. -/
theorem grw_pgr4_hessian_R_of_v_eq_and_parallel [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) (x : M) (hv_eq : v x = (-(v x (u x))) • g x (u x))
    (hv_par : ∀ a b : TangentSpace I x, covDerivCovector cov v x a b = 0)
    (i j : TangentSpace I x) :
    covHessian cov (g.scalarCurvature cov) x i j =
      (g.scalarCurvature cov x - 4 * v x (u x)) * (g x (u x) i * g x (u x) j) +
        g.scalarCurvature cov x * φ x * (g x i j + g x (u x) i * g x (u x) j) := by
  have h6z := grw_pgr4_six_z hcov hdim hP x i j
  have hvi : v x i = -v x (u x) * g x (u x) i := by
    simpa [smul_apply, smul_eq_mul] using congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L i) hv_eq
  rw [grw_pgr4_mvfderiv_scalarCurvature hcov hdim hP x i, hvi, hG.torse_forming x i j,
    hv_par i j] at h6z; linarith

omit [T2Space M] in
/-- The omitted term in eq. (10z) vanishes identically at `x` iff `\mathcal{R} \varphi = 0`. -/
theorem eq10z_discrepancy_iff (hdim : Module.finrank ℝ E = 4) (x : M)
    {u : TangentSpace I x} (hu : g x u u = -1) (R φ : ℝ) :
    (∀ i j : TangentSpace I x, R * φ * (g x i j + g x u i * g x u j) = 0) ↔ R * φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h0 i j ↦ by rw [h0]; ring⟩
  obtain ⟨b, ε, -, -, hε, hb, hbu⟩ := g.exists_pseudoOrthonormalBasis_with_unit_timelike x
    (by change Module.finrank ℝ E = 3 + 1; omega) u hu
  have h1 := h (b 1) (b 1)
  rw [hb 1 1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    show g x u (b 1) = 0 by rw [g.apply_comm]; exact hbu 0, mul_zero, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right fun h0 ↦ by
    have := hε 1; rw [h0] at this; norm_num at this

omit [T2Space M] in
/-- True metric trace of eq. (13z) (general `v` and eq. 9z specialization `v = -f_1 u^\flat`),
showing eq. (14z) flipped the sign of `(8\mathcal{R} f_1 - \mathcal{R}^2)` and replaced `f_1^2`
by `1`. -/
theorem eq13z_trace_true (x : M) {u : TangentSpace I x} (hu : g x u u = -1)
    (v : TangentSpace I x →L[ℝ] ℝ) (R f1 f'' f''' : ℝ) :
    let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      ((R - 4 * f1) * f'' + (R ^ 2 - 8 * R * f1) * f''') •
          ((g x u).toLinearMap.smulRight (g x u).toLinearMap) +
        (16 * f''') • (v.toLinearMap.smulRight v.toLinearMap)
    (g x).toBilinForm.metricTrace (g.nondegenerate x) B =
      (4 * f1 - R) * f'' + (8 * R * f1 - R ^ 2) * f''' + 16 * covectorInner g x v v * f''' ∧
      (v = (-f1) • g x u →
        (g x).toBilinForm.metricTrace (g.nondegenerate x) B =
          (4 * f1 - R) * f'' + (8 * R * f1 - R ^ 2 - 16 * f1 ^ 2) * f''') := by
  intro B
  have htr : (g x).toBilinForm.metricTrace (g.nondegenerate x) B =
      (4 * f1 - R) * f'' + (8 * R * f1 - R ^ 2) * f''' + 16 * covectorInner g x v v * f''' := by
    simp only [B, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
      metricTrace_flat_self g hu, ← covectorInner_eq_metricTrace_smulRight]; ring
  exact ⟨htr, fun hv ↦ by
    rw [htr, hv, covectorInner_smul_left, covectorInner_smul_right, covectorInner_flat_flat, hu]
    ring⟩

/-- Concrete refutation of eq. (14z). -/
theorem eq14z_refutation :
    ∃ (R f1 f'' f''' : ℝ),
      (4 * f1 - R) * f'' + (8 * R * f1 - R ^ 2 - 16 * f1 ^ 2) * f''' ≠
        (4 * f1 - R) * f'' - (8 * R * f1 - R ^ 2 + 16) * f''' :=
  ⟨2, 1, 0, 1, by norm_num⟩

/-- **Repaired Corollary 2**: for `F = id` and `Ric = \theta g + \beta u^\flat \otimes u^\flat`,
`p = -(\mathcal{R} - 2\theta)/(2\kappa^2)` (eq. 20z) and `\sigma = (6\theta - \mathcal{R})/
(2\kappa^2)` (vs claimed eq. 21z `(3\mathcal{R} - 10\theta)/(2\kappa^2)`). -/
theorem cor2_true_formulas [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} (hu : ∀ x : M, g x (u x) (u x) = -1)
    {θ β σ p : M → ℝ} (hRic : IsPerfectFluidRicci g cov u θ β)
    {κ : ℝ} (hF : SatisfiesFOfRGravity g cov id (perfectFluidEMT g u σ p) (κ ^ 2))
    (hκ : κ ≠ 0) (x : M) :
    p x = -(g.scalarCurvature cov x - 2 * θ x) / (2 * κ ^ 2) ∧
      σ x = (6 * θ x - g.scalarCurvature cov x) / (2 * κ ^ 2) ∧
      (σ x = (3 * g.scalarCurvature cov x - 10 * θ x) / (2 * κ ^ 2) ↔
        g.scalarCurvature cov x = 4 * θ x) := by
  have hRic2 : IsPerfectFluidRicci g cov u θ (fun y ↦ 4 * θ y - g.scalarCurvature cov y) := by
    rw [isPerfectFluidRicci_iff]; intro y l k
    have hy := (isPerfectFluidRicci_iff _ _ _ _ _).mp hRic y l k
    rwa [← show β y = 4 * θ y - g.scalarCurvature cov y by
      linarith [scalarCurvature_pfs g cov hdim hu hRic y]]
  have hdid : (fun y : M ↦ deriv (id : ℝ → ℝ) (g.scalarCurvature cov y)) = fun _ ↦ 1 := by
    ext; simp
  obtain ⟨hp, hσ, _⟩ := fOfR_const_perfectFluid_true_coeffs hdim hu hRic2 hF (pow_ne_zero 2 hκ)
    x (fun l k ↦ by rw [hdid]; exact covHessian_const_eq_zero 1 x l k)
    (by rw [hdid]; exact dAlembertian_const_eq_zero 1 x)
  simp only [deriv_id, id_eq] at hp hσ
  refine ⟨by rw [hp]; ring, by rw [hσ]; ring, ⟨fun h ↦ ?_, fun h ↦ by rw [hσ, h]; ring⟩⟩
  have hm := congrArg (· * (2 * κ ^ 2)) h; rw [hσ] at hm; field_simp [hκ] at hm; linarith

/-- Concrete refutation of eq. (21z): at `(0, 1, 1)`, true `\sigma = 3` vs claimed `-5`. -/
theorem cor2_eq21z_refutation :
    ∃ R θ κ : ℝ, κ ≠ 0 ∧ (6 * θ - R) / (2 * κ ^ 2) ≠ (3 * R - 10 * θ) / (2 * κ ^ 2) :=
  ⟨0, 1, 1, one_ne_zero, by norm_num⟩

/-- **Repaired Remark 1**: true state equation `p / \sigma = -(\mathcal{R} - 2\theta) /
(6\theta - \mathcal{R})` and exact epoch equivalences (radiation era is `\mathcal{R} = 0`,
not `\mathcal{R} = (8/3)\theta`). -/
theorem remark1_epochs_and_refutation {R θ κ p σ : ℝ} (hκ : κ ≠ 0)
    (hp : p = -(R - 2 * θ) / (2 * κ ^ 2)) (hσ : σ = (6 * θ - R) / (2 * κ ^ 2)) :
    (6 * θ - R ≠ 0 → p / σ = -(R - 2 * θ) / (6 * θ - R)) ∧
      (p = 0 ↔ R = 2 * θ) ∧ (σ = 3 * p ↔ R = 0) ∧ (σ + p = 0 ↔ R = 4 * θ) := by
  have hκ2 : 2 * κ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hκ)
  rw [hp, hσ]
  refine ⟨fun hne ↦ by field_simp [hκ2, hne], ?_, ?_, ?_⟩ <;> exact
    ⟨fun h ↦ by have hm := congrArg (· * (2 * κ ^ 2)) h; field_simp [hκ2] at hm; linarith,
      fun h ↦ by rw [h]; ring⟩

/-- Concrete refutation of Remark 1 item 3 at `\mathcal{R} = (8/3)\theta`, `\theta = \kappa = 1`.
-/
theorem remark1_radiation_era_refutation :
    ∃ θ κ : ℝ, κ ≠ 0 ∧ θ ≠ 0 ∧
      let R := (8 / 3 : ℝ) * θ
      (-(R - 2 * θ) / (2 * κ ^ 2)) * 3 ≠ (6 * θ - R) / (2 * κ ^ 2) :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by norm_num⟩

/-- **Subsection 5.1 (true `tanh` model equations)**: plugging `tanhGravityModel \mu R_c` into a
connected `P(GR_4)` GRW spacetime under `f(\mathcal{R})` gravity (`coeff \ne 0`, `R_c \ne 0`)
yields exact `\sigma, p` with zero `f''` or `f'''` terms. -/
theorem tanhGravityModel_true_eqs [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    [ConnectedSpace M] {u : Π x : M, TangentSpace I x}
    {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) {μ Rc coeff : ℝ} (hRc : Rc ≠ 0)
    (hcoeff : coeff ≠ 0) {σ p : M → ℝ}
    (hF : SatisfiesFOfRGravity g cov (tanhGravityModel μ Rc) (perfectFluidEMT g u σ p) coeff)
    (x : M) :
    let R := g.scalarCurvature cov x
    coeff * p x =
        -(R - μ * Rc * Real.tanh (R / Rc) -
          2 * θ x * (1 - μ * (1 - Real.tanh (R / Rc) ^ 2))) / 2 ∧
      coeff * σ x =
        (R - μ * Rc * Real.tanh (R / Rc) -
          2 * θ x * (1 - μ * (1 - Real.tanh (R / Rc) ^ 2))) / 2 := by
  have hF'_const : ∀ y z : M, deriv (tanhGravityModel μ Rc) (g.scalarCurvature cov y) =
      deriv (tanhGravityModel μ Rc) (g.scalarCurvature cov z) := fun y z ↦ by
    rw [grw_pgr4_scalarCurvature_const hcov ht hP hG hdim y z]
  obtain ⟨hp, hσ, _⟩ := fOfR_const_perfectFluid_true_coeffs hdim hP.u_unit_timelike
    (grw_pgr4_isPerfectFluidRicci hcov ht hdim hP hG) hF hcoeff x
    (fun l k ↦ covHessian_of_const hF'_const x l k) (dAlembertian_of_const hF'_const x)
  rw [tanhGravityModel_def, deriv_tanhGravityModel μ Rc hRc] at hp hσ
  refine ⟨by rw [hp]; field_simp [hcoeff], ?_⟩
  rw [hσ, ← grw_pgr4_four_mul_theta_eq_scalarCurvature hcov ht hP hG hdim x]
  field_simp [hcoeff]; ring

/-- Exact discrepancies between paper eqs. (5.11)–(5.12) and the true connected `tanh` equations:
`-(32\theta^2 + 16) f'''(4\theta)` and `-(16\theta^2 + 16) f'''(4\theta)`. -/
theorem tanhGravityModel_paper_eqs_5_11_5_12_discrepancy (μ Rc θ : ℝ) (hRc : Rc ≠ 0) :
    let R := 4 * θ; let f1 := θ; let t := Real.tanh (R / Rc); let f' := 1 - μ * (1 - t ^ 2)
    let f''' := deriv (deriv (deriv (tanhGravityModel μ Rc))) R
    let true_κσ := (R - μ * Rc * t - 2 * θ * f') / 2
    let true_κp := -(R - μ * Rc * t - 2 * θ * f') / 2
    let paper_5_11 := R / 2 - μ * Rc * t / 2 - (5 * θ - R) * f' -
      (16 * R * f1 - 2 * R ^ 2 + 16) * f'''
    let paper_5_12 := -R / 2 + μ * Rc * t / 2 + θ * f' - (8 * R * f1 - R ^ 2 + 16) * f''' -
      2 * (4 * f1 - R) * μ * t ^ 2 * (1 - t ^ 2) / Rc
    paper_5_11 - true_κσ = -(32 * θ ^ 2 + 16) * f''' ∧
      paper_5_12 - true_κp = -(16 * θ ^ 2 + 16) * f''' := by
  dsimp only; rw [deriv_deriv_deriv_tanhGravityModel μ Rc hRc (4 * θ)]
  constructor <;> field_simp [hRc] <;> ring

/-- Concrete refutation of eqs. (5.11)–(5.12) at `\mu = 1, R_c = 1, \theta = 1` (`f'''(4) < 0`).
-/
theorem tanhGravityModel_paper_eqs_5_11_5_12_refutation :
    let μ : ℝ := 1; let Rc : ℝ := 1; let θ : ℝ := 1
    let R := 4 * θ; let f1 := θ; let t := Real.tanh (R / Rc); let f' := 1 - μ * (1 - t ^ 2)
    let f''' := deriv (deriv (deriv (tanhGravityModel μ Rc))) R
    let true_κσ := (R - μ * Rc * t - 2 * θ * f') / 2
    let true_κp := -(R - μ * Rc * t - 2 * θ * f') / 2
    let paper_5_11 := R / 2 - μ * Rc * t / 2 - (5 * θ - R) * f' -
      (16 * R * f1 - 2 * R ^ 2 + 16) * f'''
    let paper_5_12 := -R / 2 + μ * Rc * t / 2 + θ * f' - (8 * R * f1 - R ^ 2 + 16) * f''' -
      2 * (4 * f1 - R) * μ * t ^ 2 * (1 - t ^ 2) / Rc
    paper_5_11 ≠ true_κσ ∧ paper_5_12 ≠ true_κp := by
  obtain ⟨h11, h12⟩ := tanhGravityModel_paper_eqs_5_11_5_12_discrepancy 1 1 1 one_ne_zero
  have hf'''_ne : deriv (deriv (deriv (tanhGravityModel 1 1))) 4 ≠ 0 := by
    rw [deriv_deriv_deriv_tanhGravityModel 1 1 one_ne_zero 4]
    have ht_gt : (3 / 4 : ℝ) < Real.tanh (4 / 1) := by
      have hexp4 : (5 : ℝ) < Real.exp 4 := by
        linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
      have hp := Real.exp_pos 4
      rw [div_one, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
        lt_div_iff₀ (by positivity)]
      nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.mpr hp]
    have ht_lt : Real.tanh (4 / 1) < 1 := Real.tanh_lt_one (4 / 1)
    rw [show 2 * 1 * (1 - Real.tanh (4 / 1) ^ 2) ^ 2 / 1 ^ 2 -
        4 * 1 * Real.tanh (4 / 1) ^ 2 * (1 - Real.tanh (4 / 1) ^ 2) / 1 ^ 2 =
        2 * (1 - Real.tanh (4 / 1) ^ 2) * (1 - 3 * Real.tanh (4 / 1) ^ 2) by ring]
    exact ne_of_lt (mul_neg_of_pos_of_neg (mul_pos two_pos (by nlinarith)) (by nlinarith))
  exact ⟨fun h ↦ hf'''_ne (by linarith), fun h ↦ hf'''_ne (by linarith)⟩

/-! ### 5. Subsections 5.2–5.3: Theorem 7, Effective Quantities, and Table 1 Refutation -/

/-- Reduced `f(\mathcal{R})` field equations for constant scalar curvature (paper eq. d2). -/
theorem fOfR_const_reduced_eq [ContMDiffCovariantDerivative cov ∞]
    {F : ℝ → ℝ} {T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)} {κ : ℝ}
    (hF : SatisfiesFOfRGravity g cov F T κ)
    (hR_const : ∀ y z : M, g.scalarCurvature cov y = g.scalarCurvature cov z)
    (x : M) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) (l k : TangentSpace I x) :
    cov.ricciTensor x l k -
        (F (g.scalarCurvature cov x) / (2 * deriv F (g.scalarCurvature cov x))) * g x l k =
      (κ / deriv F (g.scalarCurvature cov x)) * T x l k := by
  have hfe := hF x l k; dsimp only at hfe
  rw [covHessian_of_const (fun y z ↦ congrArg (deriv F) (hR_const y z)) x l k,
    dAlembertian_of_const (fun y z ↦ congrArg (deriv F) (hR_const y z)) x] at hfe
  field_simp [hF']; linarith

/-- Ricci tensor expression from eq. (d2) for a perfect fluid (paper eq. d3). -/
theorem fOfR_const_ricci_eq [ContMDiffCovariantDerivative cov ∞]
    {u : Π x : M, TangentSpace I x} {F : ℝ → ℝ} {σ p : M → ℝ} {κ : ℝ}
    (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) κ)
    (hR_const : ∀ y z : M, g.scalarCurvature cov y = g.scalarCurvature cov z)
    (x : M) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) (l k : TangentSpace I x) :
    cov.ricciTensor x l k =
      (F (g.scalarCurvature cov x) / (2 * deriv F (g.scalarCurvature cov x)) +
          κ * p x / deriv F (g.scalarCurvature cov x)) * g x l k +
        (κ * (σ x + p x) / deriv F (g.scalarCurvature cov x)) *
          (g x (u x) l * g x (u x) k) := by
  have hd2 := fOfR_const_reduced_eq hF hR_const x hF' l k
  rw [perfectFluidEMT_apply] at hd2; field_simp [hF'] at hd2 ⊢; linarith

end ManifoldEnv

/-- Effective pressure `p^{eff} = p + (f - \mathcal{R} f') / (2\kappa)` (Subsec. 5.3). -/
def effectivePressure {M : Type*} (F : ℝ → ℝ) (R p : M → ℝ) (κ : ℝ) (x : M) : ℝ :=
  p x + (F (R x) - R x * deriv F (R x)) / (2 * κ)

theorem effectivePressure_def {M : Type*} (F : ℝ → ℝ) (R p : M → ℝ) (κ : ℝ) (x : M) :
    effectivePressure F R p κ x = p x + (F (R x) - R x * deriv F (R x)) / (2 * κ) := by rfl

/-- Effective energy density `\sigma^{eff} = \sigma - (f - \mathcal{R} f') / (2\kappa)`
(Subsec. 5.3). -/
def effectiveEnergyDensity {M : Type*} (F : ℝ → ℝ) (R σ : M → ℝ) (κ : ℝ) (x : M) : ℝ :=
  σ x - (F (R x) - R x * deriv F (R x)) / (2 * κ)

theorem effectiveEnergyDensity_def {M : Type*} (F : ℝ → ℝ) (R σ : M → ℝ) (κ : ℝ) (x : M) :
    effectiveEnergyDensity F R σ κ x = σ x - (F (R x) - R x * deriv F (R x)) / (2 * κ) := by rfl

section Section5Subsec2And3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

section ConstantRPerfectFluid

variable [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4)
  {u : Π x : M, TangentSpace I x} (hu : ∀ x : M, g x (u x) (u x) = -1)
  {φ θ f1 f3 : M → ℝ}
  (hRic410 : IsPerfectFluidRicci g cov u θ (fun y ↦ (f1 y - f3 y - θ y) / φ y))
  {F : ℝ → ℝ} {σ p : M → ℝ} {κ : ℝ}
  (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) κ)
  (hR_const : ∀ y z : M, g.scalarCurvature cov y = g.scalarCurvature cov z)
include hdim hu hRic410 hF hR_const

/-- Coefficient identities eqs. (d4)–(d5) combining eq. (4.10) with constant-`\mathcal{R}`
`f(\mathcal{R})` gravity. -/
theorem fOfR_const_sum_and_p_rel (x : M) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) :
    (κ / deriv F (g.scalarCurvature cov x)) * (σ x + p x) = (f1 x - f3 x - θ x) / φ x ∧
      p x * κ / deriv F (g.scalarCurvature cov x) +
        F (g.scalarCurvature cov x) / (2 * deriv F (g.scalarCurvature cov x)) = θ x := by
  have heq := eq_of_perfectFluid_tensor_eq g hdim (hu x) fun l k ↦
    ((isPerfectFluidRicci_iff _ _ _ _ _).mp hRic410 x l k).symm.trans
      (fOfR_const_ricci_eq hF hR_const x hF' l k)
  exact ⟨by rw [div_mul_eq_mul_div]; exact heq.2.symm,
    by rw [mul_comm (p x), add_comm]; exact heq.1.symm⟩

/-- **Theorem 7 (pressure, eq. d6)**: `p = f' \theta / \kappa - f / (2\kappa)`. -/
theorem thm7_p_eq (x : M) (hκ : κ ≠ 0) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) :
    p x = deriv F (g.scalarCurvature cov x) * θ x / κ -
      F (g.scalarCurvature cov x) / (2 * κ) := by
  have h1 := congrArg (· * deriv F (g.scalarCurvature cov x) / κ)
    (fOfR_const_sum_and_p_rel hdim hu hRic410 hF hR_const x hF').2
  field_simp [hF', hκ] at h1 ⊢; linarith

/-- **Repaired Theorem 7 (energy density, eq. d7)**:
`\sigma = f'(f_1 - f_3 - \theta - \theta\varphi)/(\kappa\varphi) + f/(2\kappa)` (note `+` sign,
correcting the extraneous leading `-` in paper eq. d7). -/
theorem thm7_sigma_eq_repaired
    (x : M) (hκ : κ ≠ 0) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) (hφ : φ x ≠ 0) :
    σ x = deriv F (g.scalarCurvature cov x) * (f1 x - f3 x - θ x - θ x * φ x) / (κ * φ x) +
      F (g.scalarCurvature cov x) / (2 * κ) := by
  have hd4 := (fOfR_const_sum_and_p_rel hdim hu hRic410 hF hR_const x hF').1
  have hp := thm7_p_eq hdim hu hRic410 hF hR_const x hκ hF'
  have hsum : σ x + p x =
      deriv F (g.scalarCurvature cov x) * (f1 x - f3 x - θ x) / (κ * φ x) := by
    field_simp [hF', hκ, hφ] at hd4 ⊢; linarith
  rw [show σ x = (σ x + p x) - p x by ring, hsum, hp]; field_simp [hκ, hφ]; ring

/-- Paper eq. (d11): `p^{eff} = f' \theta / \kappa - \mathcal{R} f' / (2\kappa)`. -/
theorem subsec53_pEff_eq (x : M) (hκ : κ ≠ 0) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) :
    effectivePressure F (g.scalarCurvature cov) p κ x =
      deriv F (g.scalarCurvature cov x) * θ x / κ -
        g.scalarCurvature cov x * deriv F (g.scalarCurvature cov x) / (2 * κ) := by
  rw [effectivePressure_def, thm7_p_eq hdim hu hRic410 hF hR_const x hκ hF']; ring

/-- Paper eq. (d12): `\sigma^{eff} = f'(f_1 - f_3 - \theta - \theta\varphi)/(\kappa\varphi) +
\mathcal{R} f' / (2\kappa)`. -/
theorem subsec53_sigmaEff_eq
    (x : M) (hκ : κ ≠ 0) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) (hφ : φ x ≠ 0) :
    effectiveEnergyDensity F (g.scalarCurvature cov) σ κ x =
      deriv F (g.scalarCurvature cov x) * (f1 x - f3 x - θ x - θ x * φ x) / (κ * φ x) +
        g.scalarCurvature cov x * deriv F (g.scalarCurvature cov x) / (2 * κ) := by
  rw [effectiveEnergyDensity_def, thm7_sigma_eq_repaired hdim hu hRic410 hF hR_const x hκ hF' hφ]
  ring

end ConstantRPerfectFluid

/-- Refutation of paper eq. (d7): on every `P(GR_4)` GRW spacetime with constant `\mathcal{R}`
and `\kappa \ne 0`, `f'(\mathcal{R}) \ne 0`, the paper's negative-sign formula for `\sigma` always
fails. -/
theorem eq_d7_refutation [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) {F : ℝ → ℝ} {σ p : M → ℝ} {κ : ℝ}
    (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) κ)
    (hR_const : ∀ y z : M, g.scalarCurvature cov y = g.scalarCurvature cov z)
    (x : M) (hκ : κ ≠ 0) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) :
    let f1 := v x (u x); let f3 := mvfderiv I θ x (u x)
    σ x ≠ -deriv F (g.scalarCurvature cov x) * (f1 - f3 - θ x - θ x * φ x) / (κ * φ x) +
      F (g.scalarCurvature cov x) / (2 * κ) := by
  have hRic410 : IsPerfectFluidRicci g cov u θ
      (fun y ↦ (v y (u y) - mvfderiv I θ y (u y) - θ y) / φ y) :=
    (isPerfectFluidRicci_iff _ _ _ _ _).mpr (grw_pgr4_ricci_eq hcov ht hP hG)
  have hσ := thm7_sigma_eq_repaired hdim hP.u_unit_timelike hRic410 hF hR_const x hκ hF'
    (hG.φ_ne_zero x)
  have hcol := grw_pgr4_f1_sub_f3_sub_theta_eq_zero hcov ht hP hG x
  intro f1 f3 hbad; dsimp only [f1, f3] at hbad; have hφ := hG.φ_ne_zero x
  have h0 := hσ.symm.trans hbad; rw [neg_mul, neg_div] at h0
  have hnum : deriv F (g.scalarCurvature cov x) * (-(θ x * φ x)) / (κ * φ x) = 0 := by
    rw [← show v x (u x) - mvfderiv I θ x (u x) - θ x - θ x * φ x = -(θ x * φ x) by linarith]
    linarith
  field_simp [hκ, hφ] at hnum; exact mul_ne_zero hF' (hG.θ_ne_zero x) (by linarith)

/-- Effective EMT decomposition eqs. (d8)–(d10) for constant `\mathcal{R}`. -/
theorem fOfREffectiveEMT_const_eq [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x) (F : ℝ → ℝ) (σ p : M → ℝ) (κ : ℝ)
    (hR_const : ∀ y z : M, g.scalarCurvature cov y = g.scalarCurvature cov z)
    (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) κ) (hκ : κ ≠ 0)
    (x : M) (hF' : deriv F (g.scalarCurvature cov x) ≠ 0) (l k : TangentSpace I x) :
    let R := g.scalarCurvature cov
    let σEff := effectiveEnergyDensity F R σ κ; let pEff := effectivePressure F R p κ
    fOfREffectiveEMT g cov F (perfectFluidEMT g u σ p) κ x l k =
        perfectFluidEMT g u σEff pEff x l k ∧
      cov.ricciTensor x l k - (R x / 2) * g x l k =
        (κ / deriv F (R x)) * perfectFluidEMT g u σEff pEff x l k := by
  have h1 : fOfREffectiveEMT g cov F (perfectFluidEMT g u σ p) κ x l k =
      perfectFluidEMT g u (effectiveEnergyDensity F (g.scalarCurvature cov) σ κ)
        (effectivePressure F (g.scalarCurvature cov) p κ) x l k := by
    rw [fOfREffectiveEMT_apply, fOfRCurvatureEMT_apply,
      covHessian_of_const (fun y z ↦ congrArg (deriv F) (hR_const y z)) x l k,
      dAlembertian_of_const (fun y z ↦ congrArg (deriv F) (hR_const y z)) x,
      perfectFluidEMT_apply, perfectFluidEMT_apply, effectiveEnergyDensity_def,
      effectivePressure_def]; ring_nf
  have h2 := (fOfR_einstein_effective F (perfectFluidEMT g u σ p) κ hF hκ x l k).2 hF'
  rw [h1] at h2; exact ⟨h1, h2⟩

section EnergyConditionIffs

private lemma eff_combos {f1 f3 θ φ R f' κ σEff pEff : ℝ} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (hp : pEff = f' * θ / κ - R * f' / (2 * κ))
    (hσ : σEff = f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)) :
    σEff + pEff = (f' / (κ * φ)) * (f1 - f3 - θ) ∧
      σEff - 3 * pEff = (f' / (κ * φ)) * (f1 - f3 - θ - 4 * θ * φ + 2 * φ * R) ∧
      σEff = (f' / (κ * φ)) * (f1 - f3 - θ - θ * φ + φ * R / 2) ∧
      σEff - pEff = (f' / (κ * φ)) * (f1 - f3 - θ - 2 * θ * φ + φ * R) ∧
      σEff + 3 * pEff = (f' / (κ * φ)) * (f1 - f3 - θ + 2 * θ * φ - φ * R) := by
  rw [hp, hσ]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hκ, hφ] <;> ring

private lemma nonneg_mul_pos_iff {c a : ℝ} (hc : 0 < c) : 0 ≤ c * a ↔ 0 ≤ a :=
  ⟨fun h ↦ nonneg_of_mul_nonneg_right h hc, fun h ↦ mul_nonneg hc.le h⟩

/-- Exact NEC characterization for `(d11)–(d12)`: `0 \le f_1 - f_3 - \theta`. -/
theorem subsec53_nec_iff {f1 f3 θ φ R f' κ σEff pEff : ℝ}
    (hκ : 0 < κ) (hF' : 0 < f') (hφ : 0 < φ) (hp : pEff = f' * θ / κ - R * f' / (2 * κ))
    (hσ : σEff = f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)) :
    SatisfiesNECScalar σEff pEff ↔ 0 ≤ f1 - f3 - θ := by
  obtain ⟨hnec, _⟩ := eff_combos hκ.ne' hφ.ne' hp hσ
  change 0 ≤ σEff + pEff ↔ _; rw [hnec, nonneg_mul_pos_iff (div_pos hF' (mul_pos hκ hφ))]

/-- Exact TEC characterization for `(d11)–(d12)`: `0 \le f_1 - f_3 - \theta - 4\theta\varphi +
2\varphi\mathcal{R}` (note `2\varphi\mathcal{R}`, correcting Table 1's `-\varphi\mathcal{R}`). -/
theorem subsec53_tec_iff {f1 f3 θ φ R f' κ σEff pEff : ℝ}
    (hκ : 0 < κ) (hF' : 0 < f') (hφ : 0 < φ) (hp : pEff = f' * θ / κ - R * f' / (2 * κ))
    (hσ : σEff = f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)) :
    SatisfiesTECScalar σEff pEff ↔ 0 ≤ f1 - f3 - θ - 4 * θ * φ + 2 * φ * R := by
  obtain ⟨_, htec, _⟩ := eff_combos hκ.ne' hφ.ne' hp hσ
  change 0 ≤ σEff - 3 * pEff ↔ _; rw [htec, nonneg_mul_pos_iff (div_pos hF' (mul_pos hκ hφ))]

/-- Exact WEC characterization for `(d11)–(d12)`: `0 \le f_1 - f_3 - \theta` and
`0 \le f_1 - f_3 - \theta - \theta\varphi + \varphi\mathcal{R}/2`. -/
theorem subsec53_wec_iff {f1 f3 θ φ R f' κ σEff pEff : ℝ}
    (hκ : 0 < κ) (hF' : 0 < f') (hφ : 0 < φ) (hp : pEff = f' * θ / κ - R * f' / (2 * κ))
    (hσ : σEff = f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)) :
    SatisfiesWECScalar σEff pEff ↔
      0 ≤ f1 - f3 - θ ∧ 0 ≤ f1 - f3 - θ - θ * φ + φ * R / 2 := by
  obtain ⟨hnec, _, hwec, _⟩ := eff_combos hκ.ne' hφ.ne' hp hσ
  change 0 ≤ σEff + pEff ∧ 0 ≤ σEff ↔ _
  rw [hnec, hwec, nonneg_mul_pos_iff (div_pos hF' (mul_pos hκ hφ)),
    nonneg_mul_pos_iff (div_pos hF' (mul_pos hκ hφ))]

/-- Exact DEC characterization for `(d11)–(d12)`: `0 \le f_1 - f_3 - \theta - 2\theta\varphi +
\varphi\mathcal{R}` and `0 \le f_1 - f_3 - \theta` (`\sigma^{eff} \ge 0` follows). -/
theorem subsec53_dec_iff {f1 f3 θ φ R f' κ σEff pEff : ℝ}
    (hκ : 0 < κ) (hF' : 0 < f') (hφ : 0 < φ) (hp : pEff = f' * θ / κ - R * f' / (2 * κ))
    (hσ : σEff = f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)) :
    SatisfiesDECScalar σEff pEff ↔
      0 ≤ f1 - f3 - θ - 2 * θ * φ + φ * R ∧ 0 ≤ f1 - f3 - θ := by
  have hc : 0 < f' / (κ * φ) := div_pos hF' (mul_pos hκ hφ)
  obtain ⟨hnec, _, _, hdec, _⟩ := eff_combos hκ.ne' hφ.ne' hp hσ
  change (0 ≤ σEff - pEff ∧ 0 ≤ σEff + pEff ∧ 0 ≤ σEff) ↔ _
  rw [hdec, hnec, nonneg_mul_pos_iff hc, nonneg_mul_pos_iff hc]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2,
    by linarith [add_nonneg (hdec ▸ mul_nonneg hc.le h1) (hnec ▸ mul_nonneg hc.le h2)]⟩⟩

/-- Exact SEC characterization for `(d11)–(d12)`: `0 \le f_1 - f_3 - \theta` and
`0 \le f_1 - f_3 - \theta + 2\theta\varphi - \varphi\mathcal{R}`. -/
theorem subsec53_sec_iff {f1 f3 θ φ R f' κ σEff pEff : ℝ}
    (hκ : 0 < κ) (hF' : 0 < f') (hφ : 0 < φ) (hp : pEff = f' * θ / κ - R * f' / (2 * κ))
    (hσ : σEff = f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)) :
    SatisfiesSECScalar σEff pEff ↔
      0 ≤ f1 - f3 - θ ∧ 0 ≤ f1 - f3 - θ + 2 * θ * φ - φ * R := by
  obtain ⟨hnec, _, _, _, hsec⟩ := eff_combos hκ.ne' hφ.ne' hp hσ
  change 0 ≤ σEff + pEff ∧ 0 ≤ σEff + 3 * pEff ↔ _
  rw [hnec, hsec, nonneg_mul_pos_iff (div_pos hF' (mul_pos hκ hφ)),
    nonneg_mul_pos_iff (div_pos hF' (mul_pos hκ hφ))]

end EnergyConditionIffs

/-- Energy condition specialization on a `P(GR_4)` GRW spacetime (`f_1 - f_3 - \theta = 0`,
`\mathcal{R} = 4\theta`) with `0 < \kappa, 0 < f', 0 < \varphi`. -/
theorem subsec53_grw_epochs_ec [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) {F : ℝ → ℝ} {σ p : M → ℝ} {κ : ℝ}
    (hF : SatisfiesFOfRGravity g cov F (perfectFluidEMT g u σ p) κ)
    (hR_const : ∀ y z : M, g.scalarCurvature cov y = g.scalarCurvature cov z)
    (x : M) (hκ : 0 < κ) (hF' : 0 < deriv F (g.scalarCurvature cov x)) (hφ : 0 < φ x) :
    let σEff := effectiveEnergyDensity F (g.scalarCurvature cov) σ κ x
    let pEff := effectivePressure F (g.scalarCurvature cov) p κ x
    SatisfiesNECScalar σEff pEff ∧ (SatisfiesTECScalar σEff pEff ↔ 0 ≤ θ x) ∧
      (SatisfiesWECScalar σEff pEff ↔ 0 ≤ θ x) ∧ (SatisfiesDECScalar σEff pEff ↔ 0 ≤ θ x) ∧
      (SatisfiesSECScalar σEff pEff ↔ θ x ≤ 0) := by
  have hRic410 : IsPerfectFluidRicci g cov u θ
      (fun y ↦ (v y (u y) - mvfderiv I θ y (u y) - θ y) / φ y) :=
    (isPerfectFluidRicci_iff _ _ _ _ _).mpr (grw_pgr4_ricci_eq hcov ht hP hG)
  have hp := subsec53_pEff_eq hdim hP.u_unit_timelike hRic410 hF hR_const x hκ.ne' hF'.ne'
  have hσ := subsec53_sigmaEff_eq hdim hP.u_unit_timelike hRic410 hF hR_const x hκ.ne' hF'.ne'
    hφ.ne'
  have hcol := grw_pgr4_f1_sub_f3_sub_theta_eq_zero hcov ht hP hG x
  have h4θ := grw_pgr4_four_mul_theta_eq_scalarCurvature hcov ht hP hG hdim x
  refine ⟨(subsec53_nec_iff hκ hF' hφ hp hσ).mpr (by linarith), ?_, ?_, ?_, ?_⟩
  · rw [subsec53_tec_iff hκ hF' hφ hp hσ, show v x (u x) - mvfderiv I θ x (u x) - θ x -
        4 * θ x * φ x + 2 * φ x * g.scalarCurvature cov x = 4 * θ x * φ x by
      rw [hcol, ← h4θ]; ring]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_left (by linarith : 0 ≤ θ x * (4 * φ x)) (by linarith),
      fun h ↦ by nlinarith⟩
  · rw [subsec53_wec_iff hκ hF' hφ hp hσ, show v x (u x) - mvfderiv I θ x (u x) - θ x -
        θ x * φ x + φ x * g.scalarCurvature cov x / 2 = θ x * φ x by rw [hcol, ← h4θ]; ring]
    exact ⟨fun ⟨_, h⟩ ↦ nonneg_of_mul_nonneg_left h hφ, fun h ↦ ⟨by linarith, mul_nonneg h hφ.le⟩⟩
  · rw [subsec53_dec_iff hκ hF' hφ hp hσ, show v x (u x) - mvfderiv I θ x (u x) - θ x -
        2 * θ x * φ x + φ x * g.scalarCurvature cov x = 2 * θ x * φ x by rw [hcol, ← h4θ]; ring]
    exact ⟨fun ⟨h, _⟩ ↦ nonneg_of_mul_nonneg_left (by linarith : 0 ≤ θ x * (2 * φ x))
      (by linarith), fun h ↦ ⟨by nlinarith, by linarith⟩⟩
  · rw [subsec53_sec_iff hκ hF' hφ hp hσ, show v x (u x) - mvfderiv I θ x (u x) - θ x +
        2 * θ x * φ x - φ x * g.scalarCurvature cov x = -2 * θ x * φ x by rw [hcol, ← h4θ]; ring]
    exact ⟨fun ⟨_, h⟩ ↦ neg_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith :
        0 ≤ (-θ x) * (2 * φ x)) (by linarith)), fun h ↦ ⟨by linarith, by nlinarith⟩⟩

/-- **Table 1 false-negative refutation**: at
`(f_1, f_3, \theta, \varphi, \mathcal{R}, f', \kappa) = (2, 0, 1, 1, 2, 1, 1)`,
`(\sigma^{eff}, p^{eff}) = (1, 0)` satisfies all 5 true energy conditions while failing all 5
claimed conditions in Table 1. -/
theorem table1_refutation_false_negative :
    let f1 : ℝ := 2; let f3 : ℝ := 0; let θ : ℝ := 1; let φ : ℝ := 1
    let R : ℝ := 2; let f' : ℝ := 1; let κ : ℝ := 1
    let pEff := f' * θ / κ - R * f' / (2 * κ)
    let σEff := f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)
    (SatisfiesNECScalar σEff pEff ∧ SatisfiesTECScalar σEff pEff ∧
        SatisfiesWECScalar σEff pEff ∧ SatisfiesDECScalar σEff pEff ∧
        SatisfiesSECScalar σEff pEff) ∧
      ¬(R ≤ f1 - f3 - θ) ∧ ¬(R ≤ (f1 - f3 - θ - 4 * θ * φ) / φ) ∧
      ¬(R ≤ (f1 - f3 - θ - θ * φ) / φ ∧ R ≤ f1 - f3 - θ) ∧
      ¬(0 ≤ (f1 - f3) / (θ * (1 + 2 * φ)) ∧
          R ≤ (f1 - f3 - θ - θ * φ) / φ ∧ R ≤ f1 - f3 - θ) ∧
      ¬(R ≤ (f1 - f3 - θ - θ * φ) / φ ∧ 0 ≤ f1 - f3 - θ - 4 * θ * φ + φ * R) := by
  refine ⟨⟨by change 0 ≤ _; norm_num, by change 0 ≤ _; norm_num,
    by change 0 ≤ _ ∧ 0 ≤ _; norm_num, by change 0 ≤ _ ∧ 0 ≤ _ ∧ 0 ≤ _; norm_num,
    by change 0 ≤ _ ∧ 0 ≤ _; norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- **Table 1 false-positive refutation**: each Table 1 condition can hold while the true energy
condition fails (`\kappa = 1, f' = 1, \varphi = 1`). -/
theorem table1_refutation_false_positive :
    (∃ f1 f3 θ φ R f' κ : ℝ, 0 < κ ∧ 0 < f' ∧ 0 < φ ∧
      let pEff := f' * θ / κ - R * f' / (2 * κ)
      let σEff := f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)
      R ≤ f1 - f3 - θ ∧ ¬SatisfiesNECScalar σEff pEff) ∧
    (∃ f1 f3 θ φ R f' κ : ℝ, 0 < κ ∧ 0 < f' ∧ 0 < φ ∧
      let pEff := f' * θ / κ - R * f' / (2 * κ)
      let σEff := f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)
      R ≤ (f1 - f3 - θ - 4 * θ * φ) / φ ∧ ¬SatisfiesTECScalar σEff pEff) ∧
    (∃ f1 f3 θ φ R f' κ : ℝ, 0 < κ ∧ 0 < f' ∧ 0 < φ ∧
      let pEff := f' * θ / κ - R * f' / (2 * κ)
      let σEff := f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)
      (R ≤ (f1 - f3 - θ - θ * φ) / φ ∧ R ≤ f1 - f3 - θ) ∧ ¬SatisfiesWECScalar σEff pEff) ∧
    (∃ f1 f3 θ φ R f' κ : ℝ, 0 < κ ∧ 0 < f' ∧ 0 < φ ∧
      let pEff := f' * θ / κ - R * f' / (2 * κ)
      let σEff := f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)
      (0 ≤ (f1 - f3) / (θ * (1 + 2 * φ)) ∧
        R ≤ (f1 - f3 - θ - θ * φ) / φ ∧ R ≤ f1 - f3 - θ) ∧ ¬SatisfiesDECScalar σEff pEff) ∧
    (∃ f1 f3 θ φ R f' κ : ℝ, 0 < κ ∧ 0 < f' ∧ 0 < φ ∧
      let pEff := f' * θ / κ - R * f' / (2 * κ)
      let σEff := f' * (f1 - f3 - θ - θ * φ) / (κ * φ) + R * f' / (2 * κ)
      (R ≤ (f1 - f3 - θ - θ * φ) / φ ∧ 0 ≤ f1 - f3 - θ - 4 * θ * φ + φ * R) ∧
        ¬SatisfiesSECScalar σEff pEff) :=
  ⟨⟨0, 0, 1, 1, -2, 1, 1, one_pos, one_pos, one_pos, by norm_num, by change ¬(0 ≤ _); norm_num⟩,
   ⟨0, 0, 1, 1, -6, 1, 1, one_pos, one_pos, one_pos, by norm_num, by change ¬(0 ≤ _); norm_num⟩,
   ⟨1, 0, 1, 1, -1, 1, 1, one_pos, one_pos, one_pos, by norm_num, by change ¬(_ ∧ _); norm_num⟩,
   ⟨1, 0, 1, 1, -1, 1, 1, one_pos, one_pos, one_pos, by norm_num,
     by change ¬(_ ∧ _ ∧ _); norm_num⟩,
   ⟨0, 0, -1, 1, 1, 1, 1, one_pos, one_pos, one_pos, by norm_num, by change ¬(_ ∧ _); norm_num⟩⟩

end Section5Subsec2And3

end

end Papers.arxiv_2406_16113
