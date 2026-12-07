module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantanu Singh, Nikolaos Bekiaris-Liberis,
   "Numerical and Lyapunov-Based Investigation of the Effect of Stenosis on Blood Transport
   Stability Using a Control-Theoretic PDE Model of Cardiovascular Flow", arXiv:2408.01058,
   https://arxiv.org/abs/2408.01058v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# 1-D Cardiovascular Blood-Flow PDE Model, Riemann Coordinates, and Finite-Volume Discretization

This module formalizes Sections II and III of Singh and Bekiaris-Liberis (`arXiv:2408.01058v1`)
under standard Lean axioms on canonical real, vector, matrix, and subset carriers:

1. **Space-time domain and partial derivatives on `[0, L] × [0, ∞)`**:
   `spaceTimeDomain`, one-sided/interior partial derivatives `partialX` and `partialT`, Fréchet
   derivative bridge lemmas, continuity on `C¹` fields, and differentiation rules.
2. **Physical arterial parameters and nonlinear `(A, V)` model (Section II, eqs. (1)–(5))**:
   `ArteryParams`, `wallStiffness`, `stenosisPercent`, clinical abdominal-aorta parameters
   `abdominalAortaParams` and `healthyAortaParams`, elastic tube-law pressure `arterialPressure`,
   nonlinear PDE predicate `IsNonlinearBloodFlowSol`, and boundary conditions `InletFlowBC`,
   `stenosisDropResidual`, `physicalStenosisDropResidual`, `StenosisOutletBC`, and
   `PhysicalStenosisOutletBC`.
3. **Subcritical physiological domain `Ω` and eigenvalues**:
   `waveSpeedFactor`, `waveSpeed`, `subcriticalDomain` (nonemptiness, openness, connectedness),
   characteristic wave speeds `charSpeed₁` and `charSpeed₂`, hetero-directional hyperbolicity
   `λ₂ < 0 < λ₁` on `Ω`, and eigenvalue characterization of `bloodFlowFluxMatrix`.
4. **Riemann invariants and quasilinear PDE equivalence (eqs. (8)–(16))**:
   forward/inverse Riemann maps `(riemannU, riemannV)` and `(invRiemannA, invRiemannV)`,
   `riemannSubcriticalDomain`, `subcriticalRiemannEquiv` / `subcriticalRiemannHomeomorph`,
   `IsQuasilinearRiemannSol`, chain-rule equivalence
   `isNonlinearBloodFlowSol_iff_isQuasilinearRiemannSol`, and transformed boundary relations
   `inletFlowRiemann`, `stenosisBoundaryG`, `inletFlowBC_iff_riemann`, and
   `physicalStenosisOutletBC_iff_stenosisBoundaryG`.
5. **Conservative `(A, Q)` formulation and finite-volume scheme**:
   `conservativeFlux`, `conservativeSource`, `IsConservativeBloodFlowSol`, equivalence
   `isNonlinearBloodFlowSol_iff_isConservativeBloodFlowSol`, smooth `vanLeerLimiter`, HLL
   interface flux `bloodFlowHLLFlux`, and semi-implicit updates `semiImplicitStep` and
   `semiImplicitMeshStep` with friction damping and discrete mass conservation.

## Main declarations

- `Papers.arxiv_2408_01058`: `spaceTimeDomain`, `partialX`, `partialX_def`, `partialT`,
  `partialT_def`, `ArteryParams`, `wallStiffness`, `stenosisPercent`, `abdominalAortaParams`,
  `healthyAortaParams`, `arterialPressure`, `arterialPressure_def`, `IsNonlinearBloodFlowSol`,
  `isNonlinearBloodFlowSol_def`, `InletFlowBC`, `stenosisDropResidual`, `stenosisDropResidual_def`,
  `physicalStenosisDropResidual`, `physicalStenosisDropResidual_def`, `StenosisOutletBC`,
  `PhysicalStenosisOutletBC`, `waveSpeedFactor`, `waveSpeed`, `subcriticalDomain`,
  `subcriticalDomain_nonempty`, `isOpen_subcriticalDomain`, `isConnected_subcriticalDomain`,
  `charSpeed₁`, `charSpeed₂`, `charSpeed₂_lt_zero_and_zero_lt_charSpeed₁`, `bloodFlowFluxMatrix`,
  `hasEigenvalue_bloodFlowFluxMatrix_iff`, `riemannU`, `riemannV`, `invRiemannA`, `invRiemannV`,
  `riemannSubcriticalDomain`, `subcriticalRiemannEquiv`, `subcriticalRiemannHomeomorph`,
  `riemannSpeed₁`, `riemannSpeed₂`, `riemannFluxMatrix`, `riemannKappa`, `riemannFrictionTerm`,
  `riemannSourceVec`, `IsQuasilinearRiemannSol`, `isQuasilinearRiemannSol_def`,
  `isNonlinearBloodFlowSol_iff_isQuasilinearRiemannSol`, `inletFlowRiemann`,
  `inletFlowRiemann_def`, `compiledInletFlowRiemann`, `d₁Coeff`, `d₂Coeff`, `stenosisBoundaryG`,
  `stenosisBoundaryG_def`, `InletFlowRiemannBC`, `StenosisOutletRiemannBC`,
  `inletFlowBC_iff_riemann`, `physicalStenosisOutletBC_iff_stenosisBoundaryG`,
  `conservativeFlux`, `conservativeFlux_def`, `conservativeSource`, `conservativeSource_def`,
  `IsConservativeBloodFlowSol`, `isConservativeBloodFlowSol_def`,
  `isNonlinearBloodFlowSol_iff_isConservativeBloodFlowSol`, `vanLeerLimiter`, `vanLeerLimiter_def`,
  `bloodFlowHLLFlux`, `bloodFlowHLLFlux_def`, `semiImplicitStep`, `semiImplicitStep_def`,
  `semiImplicitMeshStep`, `semiImplicitMeshStep_def`, `sum_semiImplicitMeshStep_area`.

## Source correspondence

Corresponds to `BloodFlow_Lyapunov_Numerical_Analysis.tex`
(`arXiv:2408.01058v1`):
- Section II: eqs. (1)–(16).
- Section III: eq. (17),
  HLL / Van Leer / semi-implicit finite-volume scheme (line 292), and abdominal-aorta parameters
  (line 294).

## Formalization Notes

1. In Section II, eq. (13), the denominator is typeset as
   `4^{\frac{11}{2}\beta^2}` rather than `4^{\frac{11}{2}} \beta^2 = 2048 \beta^2`; substituting
   eq. (9) into `A(0, t) V(0, t) = Q_{\mathrm{in}}(t)` gives `inletFlowRiemann`
   (`inletFlowRiemann_riemann`), whereas `compiledInletFlowRiemann` strictly disagrees whenever
   `1 < \beta` (`compiledInletFlowRiemann_lt_inletFlow_of_one_lt_beta`), including on
   `abdominalAortaParams`.
2. In Section II, eq. (5) writes the stenosis loss factor as `K_s / \rho`, while
   `G(u, v)` in eq. (15) uses `-4 K_s \rho (u + v)^2 (d_2 (u - v)^4 - 1)^2`, equal
   to `32` times `physicalStenosisDropResidual` with dynamic-pressure factor `K_s \rho / 2`
   (`stenosisBoundaryG_riemann_eq_32_mul_physicalStenosisDropResidual`). Both expressions coincide
   at `A = A_s` (`stenosisDropResidual_at_stenosisArea_eq`) and differ whenever `A \ne A_s`,
   `V \ne 0`, and `\rho \ne \sqrt{2}` (`stenosisBoundaryG_riemann_ne_32_mul_stenosisDropResidual`).
-/

public section

namespace Papers.arxiv_2408_01058

/-! ### 1. Space-Time Domain and Partial Derivatives on `[0, L] × [0, ∞)` -/

/-- Closed space-time strip $[0, L] \times [0, \infty) \subset \mathbb{R}^2$. -/
def spaceTimeDomain (L : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Ici 0
@[simp, grind =]
theorem mem_spaceTimeDomain {L : ℝ} {q : ℝ × ℝ} :
    q ∈ spaceTimeDomain L ↔ q.1 ∈ Set.Icc 0 L ∧ q.2 ∈ Set.Ici 0 := Set.mem_prod

theorem uniqueDiffOn_spaceTimeDomain {L : ℝ} (hL : 0 < L) :
    UniqueDiffOn ℝ (spaceTimeDomain L) :=
  (uniqueDiffOn_Icc hL).prod (uniqueDiffOn_Ici 0)

/-- Spatial partial derivative $\partial_x f(x, t)$ along $[0, L]$ via `derivWithin` on
`Set.Icc 0 L`. -/
noncomputable def partialX (L : ℝ) (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ f (y, t)) (Set.Icc 0 L) x
theorem partialX_def (L : ℝ) (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX L f x t = derivWithin (fun y ↦ f (y, t)) (Set.Icc 0 L) x := by rfl

/-- Temporal partial derivative $\partial_t f(x, t)$ along $[0, \infty)$ via `derivWithin` on
`Set.Ici 0`. -/
noncomputable def partialT (f : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun s ↦ f (x, s)) (Set.Ici 0) t
theorem partialT_def (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT f x t = derivWithin (fun s ↦ f (x, s)) (Set.Ici 0) t := by rfl

theorem hasDerivWithinAt_partialX_of_contDiffOn {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun y ↦ f (y, t)) (partialX L f x t) (Set.Icc 0 L) x :=
  ((hf.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).comp x
    (differentiableAt_id.prodMk (differentiableAt_const t)).differentiableWithinAt
    fun _ hy ↦ (⟨hy, ht⟩ : (_, _) ∈ spaceTimeDomain L)).hasDerivWithinAt

theorem hasDerivWithinAt_partialT_of_contDiffOn {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun s ↦ f (x, s)) (partialT f x t) (Set.Ici 0) t :=
  ((hf.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).comp t
    ((differentiableAt_const x).prodMk differentiableAt_id).differentiableWithinAt
    fun _ hs ↦ (⟨hx, hs⟩ : (_, _) ∈ spaceTimeDomain L)).hasDerivWithinAt

theorem partialX_eq_fderivWithin {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialX L f x t = fderivWithin ℝ f (spaceTimeDomain L) (x, t) (1, 0) := by
  have hp : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact ((hf.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    x hp.hasDerivWithinAt fun _ hy ↦ (⟨hy, ht⟩ : (_, _) ∈ spaceTimeDomain L)).derivWithin
    (uniqueDiffOn_Icc hL x hx)

theorem partialT_eq_fderivWithin {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialT f x t = fderivWithin ℝ f (spaceTimeDomain L) (x, t) (0, 1) := by
  have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hf.differentiableOn one_ne_zero (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hp.hasDerivWithinAt fun _ hs ↦ (⟨hx, hs⟩ : (_, _) ∈ spaceTimeDomain L)).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

theorem continuousOn_partialX_of_contDiffOn {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ partialX L f q.1 q.2) (spaceTimeDomain L) :=
  ((hf.continuousOn_fderivWithin (uniqueDiffOn_spaceTimeDomain hL) le_rfl).clm_apply
    (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))).congr fun _ hq ↦
    partialX_eq_fderivWithin hL hf hq.1 hq.2

theorem continuousOn_partialT_of_contDiffOn {L : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ partialT f q.1 q.2) (spaceTimeDomain L) :=
  ((hf.continuousOn_fderivWithin (uniqueDiffOn_spaceTimeDomain hL) le_rfl).clm_apply
    (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))).congr fun _ hq ↦
    partialT_eq_fderivWithin hf hq.1 hq.2

theorem partialX_add {L : ℝ} (hL : 0 < L) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) (hg : ContDiffOn ℝ 1 g (spaceTimeDomain L))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialX L (fun q ↦ f q + g q) x t = partialX L f x t + partialX L g x t :=
  ((hasDerivWithinAt_partialX_of_contDiffOn hf hx ht).add
    (hasDerivWithinAt_partialX_of_contDiffOn hg hx ht)).derivWithin (uniqueDiffOn_Icc hL x hx)

theorem partialX_sub {L : ℝ} (hL : 0 < L) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) (hg : ContDiffOn ℝ 1 g (spaceTimeDomain L))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialX L (fun q ↦ f q - g q) x t = partialX L f x t - partialX L g x t :=
  ((hasDerivWithinAt_partialX_of_contDiffOn hf hx ht).sub
    (hasDerivWithinAt_partialX_of_contDiffOn hg hx ht)).derivWithin (uniqueDiffOn_Icc hL x hx)

theorem partialX_mul {L : ℝ} (hL : 0 < L) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) (hg : ContDiffOn ℝ 1 g (spaceTimeDomain L))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialX L (fun q ↦ f q * g q) x t =
      partialX L f x t * g (x, t) + f (x, t) * partialX L g x t :=
  ((hasDerivWithinAt_partialX_of_contDiffOn hf hx ht).mul
    (hasDerivWithinAt_partialX_of_contDiffOn hg hx ht)).derivWithin (uniqueDiffOn_Icc hL x hx)

theorem partialT_add {L : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) (hg : ContDiffOn ℝ 1 g (spaceTimeDomain L))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialT (fun q ↦ f q + g q) x t = partialT f x t + partialT g x t :=
  ((hasDerivWithinAt_partialT_of_contDiffOn hf hx ht).add
    (hasDerivWithinAt_partialT_of_contDiffOn hg hx ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem partialT_sub {L : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) (hg : ContDiffOn ℝ 1 g (spaceTimeDomain L))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialT (fun q ↦ f q - g q) x t = partialT f x t - partialT g x t :=
  ((hasDerivWithinAt_partialT_of_contDiffOn hf hx ht).sub
    (hasDerivWithinAt_partialT_of_contDiffOn hg hx ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem partialT_mul {L : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (spaceTimeDomain L)) (hg : ContDiffOn ℝ 1 g (spaceTimeDomain L))
    {x t : ℝ} (hx : x ∈ Set.Icc 0 L) (ht : t ∈ Set.Ici 0) :
    partialT (fun q ↦ f q * g q) x t =
      partialT f x t * g (x, t) + f (x, t) * partialT g x t :=
  ((hasDerivWithinAt_partialT_of_contDiffOn hf hx ht).mul
    (hasDerivWithinAt_partialT_of_contDiffOn hg hx ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-! ### 2. Arterial Physical Parameters and Nonlinear `(A, V)` Blood-Flow Model -/

/-- Physical parameters of a 1-D compliant arterial segment with stenotic right boundary. -/
@[ext]
structure ArteryParams where
  /-- Arterial segment length $L$ ($\mathrm{m}$). -/
  L : ℝ
  /-- Unstressed reference cross-sectional area $A_0$ ($\mathrm{m}^2$). -/
  A₀ : ℝ
  /-- Blood mass density $\rho$ ($\mathrm{kg/m}^3$). -/
  ρ : ℝ
  /-- Viscous friction resistance coefficient $K_r$ ($\mathrm{m}^2/\mathrm{s}$). -/
  Kr : ℝ
  /-- Elastic arterial wall stiffness parameter $\beta$ ($\mathrm{Pa/m}$). -/
  β : ℝ
  /-- Terminal peripheral resistance $R_T$ ($\mathrm{Pa\cdot s/m}^3$). -/
  RT : ℝ
  /-- Stenotic pressure-loss coefficient $K_s$. -/
  Ks : ℝ
  /-- Stenotic throat cross-sectional area $A_{\mathrm{s}}$ ($\mathrm{m}^2$). -/
  As : ℝ
  hL : 0 < L
  hA₀ : 0 < A₀
  hρ : 0 < ρ
  hKr : 0 < Kr
  hβ : 0 < β
  hRT : 0 < RT
  hKs : 0 < Ks
  hAs : 0 < As

/-- Arterial wall elastic stiffness $\beta = h E \sqrt{\pi} b$. -/
noncomputable def wallStiffness (h E b : ℝ) : ℝ := h * E * Real.sqrt Real.pi * b

theorem wallStiffness_pos {h E b : ℝ} (hh : 0 < h) (hE : 0 < E) (hb : 0 < b) :
    0 < wallStiffness h E b := by unfold wallStiffness; positivity

/-- Percentage cross-sectional area reduction $100 \cdot (A_0 - A_{\mathrm{s}}) / A_0$. -/
noncomputable def stenosisPercent (A₀ As : ℝ) : ℝ := 100 * (A₀ - As) / A₀
@[simp, grind =]
theorem stenosisPercent_self (A₀ : ℝ) : stenosisPercent A₀ A₀ = 0 := by simp [stenosisPercent]

/-- Clinical abdominal-aorta parameters (in SI units) parameterized by $r_L^+ > 0$. -/
noncomputable def abdominalAortaParams (rLPlus : ℝ) (hr : 0 < rLPlus) : ArteryParams where
  L := 6 / 100
  A₀ := Real.pi * (55 / 10000) ^ 2
  ρ := 1060
  Kr := 8 * Real.pi * (35 / 10000)
  β := wallStiffness (5 / 10000) (4 * 10 ^ 5) (4 / 3)
  RT := 133 * 10 ^ 6
  Ks := 152 / 100
  As := Real.pi * rLPlus ^ 2
  hL := by norm_num
  hA₀ := by positivity
  hρ := by norm_num
  hKr := by positivity
  hβ := wallStiffness_pos (by norm_num) (by norm_num) (by norm_num)
  hRT := by norm_num
  hKs := by norm_num
  hAs := by positivity

/-- Healthy abdominal-aorta benchmark parameters with $r_L^+ = r_0 = 0.0055\,\mathrm{m}$. -/
noncomputable def healthyAortaParams : ArteryParams :=
  abdominalAortaParams (55 / 10000) (by norm_num)
@[simp, grind =]
theorem stenosisPercent_healthyAortaParams :
    stenosisPercent healthyAortaParams.A₀ healthyAortaParams.As = 0 := by
  simp [healthyAortaParams, abdominalAortaParams]

theorem stenosisPercent_abdominalAortaParams_strictAnti {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hlt : r₁ < r₂) :
    stenosisPercent (abdominalAortaParams r₂ hr₂).A₀ (abdominalAortaParams r₂ hr₂).As <
      stenosisPercent (abdominalAortaParams r₁ hr₁).A₀ (abdominalAortaParams r₁ hr₁).As := by
  have hA₀ : 0 < Real.pi * (55 / 10000 : ℝ) ^ 2 := by positivity
  have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr₁, abs_of_pos hr₂])
  have hAs : Real.pi * r₁ ^ 2 < Real.pi * r₂ ^ 2 := mul_lt_mul_of_pos_left hsq Real.pi_pos
  simp only [abdominalAortaParams, stenosisPercent]
  exact div_lt_div_of_pos_right (by linarith) hA₀

theorem stenosisPercent_abdominalAortaParams_anti {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hle : r₁ ≤ r₂) :
    stenosisPercent (abdominalAortaParams r₂ hr₂).A₀ (abdominalAortaParams r₂ hr₂).As ≤
      stenosisPercent (abdominalAortaParams r₁ hr₁).A₀ (abdominalAortaParams r₁ hr₁).As :=
  hle.eq_or_lt.elim (fun h ↦ by subst h; rfl)
    (fun h ↦ (stenosisPercent_abdominalAortaParams_strictAnti hr₁ hr₂ h).le)

theorem one_lt_beta_abdominalAortaParams (rLPlus : ℝ) (hr : 0 < rLPlus) :
    1 < (abdominalAortaParams rLPlus hr).β := by
  have hpi : (1 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  simp only [abdominalAortaParams, wallStiffness]; nlinarith

/-- Left-end inlet volumetric flow boundary condition $A(0, t) V(0, t) = Q_{\mathrm{in}}(t)$. -/
def InletFlowBC (Q_in : ℝ → ℝ) (A V : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), A (0, t) * V (0, t) = Q_in t

/-- Inverse Riemann velocity recovery $V(u, v) = (u + v) / 2$. -/
noncomputable def invRiemannV (u v : ℝ) : ℝ := (u + v) / 2

/-- Image of the physiological subcritical domain $\Omega$ in Riemann coordinates:
$\Omega_{\mathrm{R}} = \{(u, v) \in \mathbb{R}^2 \mid 0 < u + v \text{ and } 3 u + 5 v < 0\}$. -/
def riemannSubcriticalDomain : Set (ℝ × ℝ) :=
  {uv | 0 < uv.1 + uv.2 ∧ 3 * uv.1 + 5 * uv.2 < 0}
@[simp, grind =]
theorem mem_riemannSubcriticalDomain {uv : ℝ × ℝ} :
    uv ∈ riemannSubcriticalDomain ↔ 0 < uv.1 + uv.2 ∧ 3 * uv.1 + 5 * uv.2 < 0 := by rfl

theorem sub_pos_of_mem_riemannSubcriticalDomain {uv : ℝ × ℝ}
    (h : uv ∈ riemannSubcriticalDomain) : 0 < uv.1 - uv.2 := by linarith [h.1, h.2]

theorem isOpen_riemannSubcriticalDomain : IsOpen riemannSubcriticalDomain :=
  (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
    (isOpen_lt ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const)

/-- First diagonal characteristic speed in Riemann coordinates: $(5 u + 3 v) / 8$. -/
noncomputable def riemannSpeed₁ (u v : ℝ) : ℝ := (5 * u + 3 * v) / 8

/-- Second diagonal characteristic speed in Riemann coordinates: $(3 u + 5 v) / 8$. -/
noncomputable def riemannSpeed₂ (u v : ℝ) : ℝ := (3 * u + 5 * v) / 8

theorem riemannSpeed₂_lt_zero_and_zero_lt_riemannSpeed₁ {u v : ℝ}
    (h : (u, v) ∈ riemannSubcriticalDomain) :
    riemannSpeed₂ u v < 0 ∧ 0 < riemannSpeed₁ u v := by
  have huv := sub_pos_of_mem_riemannSubcriticalDomain h
  rw [riemannSpeed₂, riemannSpeed₁]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Diagonal quasilinear transport matrix
$\mathcal{F}(u, v) = \mathrm{diag}((5 u + 3 v)/8, (3 u + 5 v)/8)$. -/
noncomputable def riemannFluxMatrix (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![riemannSpeed₁ u v, riemannSpeed₂ u v]

namespace ArteryParams

/-- Elastic tube-law transmural pressure $P(A) = (\beta / A_0)(\sqrt{A} - \sqrt{A_0})$. -/
noncomputable def arterialPressure (P : ArteryParams) (A : ℝ) : ℝ :=
  (P.β / P.A₀) * (Real.sqrt A - Real.sqrt P.A₀)
theorem arterialPressure_def (P : ArteryParams) (A : ℝ) :
    P.arterialPressure A = (P.β / P.A₀) * (Real.sqrt A - Real.sqrt P.A₀) := by rfl
@[simp, grind =]
theorem arterialPressure_rest (P : ArteryParams) : P.arterialPressure P.A₀ = 0 := by
  simp [P.arterialPressure_def]

theorem arterialPressure_strictMonoOn (P : ArteryParams) :
    StrictMonoOn P.arterialPressure (Set.Ici 0) := fun _ hA₁ _ _ hlt ↦
  mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.sqrt_lt_sqrt hA₁ hlt) _) (div_pos P.hβ P.hA₀)

/-- Exact derivative $P'(A) = \beta / (2 A_0 \sqrt{A})$ for $A > 0$. -/
theorem hasDerivAt_arterialPressure (P : ArteryParams) {A : ℝ} (hA : 0 < A) :
    HasDerivAt P.arterialPressure (P.β / (2 * P.A₀ * Real.sqrt A)) A := by
  have hsqrt : HasDerivAt Real.sqrt ((1 / 2 : ℝ) * A ^ ((1 : ℝ) / 2 - 1)) A := by
    simpa [funext Real.sqrt_eq_rpow] using
      Real.hasDerivAt_rpow_const (x := A) (p := (1 : ℝ) / 2) (Or.inl hA.ne')
  refine ((hsqrt.sub_const (Real.sqrt P.A₀)).const_mul (P.β / P.A₀)).congr_deriv ?_
  rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hA₀ : P.A₀ ≠ 0 := P.hA₀.ne'
  field_simp

/-- Classical $C^1$ solution predicate for the nonlinear 1-D blood-flow PDE in $(A, V)$. -/
def IsNonlinearBloodFlowSol (P : ArteryParams) (A V : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 A (spaceTimeDomain P.L) ∧
    ContDiffOn ℝ 1 V (spaceTimeDomain P.L) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t)) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      partialT A x t = -V (x, t) * partialX P.L A x t - A (x, t) * partialX P.L V x t) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      partialT V x t = -V (x, t) * partialX P.L V x t -
        (1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t -
        P.Kr * (V (x, t) / A (x, t)))
theorem isNonlinearBloodFlowSol_def (P : ArteryParams) (A V : ℝ × ℝ → ℝ) :
    P.IsNonlinearBloodFlowSol A V ↔
      ContDiffOn ℝ 1 A (spaceTimeDomain P.L) ∧
        ContDiffOn ℝ 1 V (spaceTimeDomain P.L) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t)) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT A x t = -V (x, t) * partialX P.L A x t - A (x, t) * partialX P.L V x t) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT V x t = -V (x, t) * partialX P.L V x t -
            (1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t -
            P.Kr * (V (x, t) / A (x, t))) := by rfl

/-- Outlet stenosis pressure-drop residual with coefficient $K_s / \rho$. -/
noncomputable def stenosisDropResidual (P : ArteryParams) (A V : ℝ) : ℝ :=
  P.arterialPressure A - P.RT * A * V - V ^ 2 * (P.Ks / P.ρ) * (A / P.As - 1) ^ 2
theorem stenosisDropResidual_def (P : ArteryParams) (A V : ℝ) :
    P.stenosisDropResidual A V =
      P.arterialPressure A - P.RT * A * V - V ^ 2 * (P.Ks / P.ρ) * (A / P.As - 1) ^ 2 := by rfl

/-- Physical Seeley–Young outlet stenosis pressure-drop residual with factor $K_s \rho / 2$. -/
noncomputable def physicalStenosisDropResidual (P : ArteryParams) (A V : ℝ) : ℝ :=
  P.arterialPressure A - P.RT * A * V - V ^ 2 * (P.Ks * P.ρ / 2) * (A / P.As - 1) ^ 2
theorem physicalStenosisDropResidual_def (P : ArteryParams) (A V : ℝ) :
    P.physicalStenosisDropResidual A V =
      P.arterialPressure A - P.RT * A * V - V ^ 2 * (P.Ks * P.ρ / 2) * (A / P.As - 1) ^ 2 :=
  by rfl
@[simp, grind =]
theorem stenosisDropResidual_at_stenosisArea_eq (P : ArteryParams) (V : ℝ) :
    P.stenosisDropResidual P.As V = P.physicalStenosisDropResidual P.As V := by
  simp [stenosisDropResidual, physicalStenosisDropResidual, div_self P.hAs.ne']

/-- Right-end stenosis boundary condition at $x = L$ (compiled eq. (5), factor $K_s / \rho$). -/
def StenosisOutletBC (P : ArteryParams) (A V : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), P.stenosisDropResidual (A (P.L, t)) (V (P.L, t)) = 0

/-- Physical Seeley–Young right-end stenosis boundary condition at $x = L$
(`physicalStenosisDropResidual`, factor $K_s \rho / 2$). -/
def PhysicalStenosisOutletBC (P : ArteryParams) (A V : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), P.physicalStenosisDropResidual (A (P.L, t)) (V (P.L, t)) = 0

/-! ### 3. Subcritical Domain `Ω` and Eigenvalues -/

/-- Moens–Korteweg wave-speed prefactor $\frac{1}{2} \sqrt{2 \beta / (\rho A_0)}$. -/
noncomputable def waveSpeedFactor (P : ArteryParams) : ℝ :=
  (1 / 2) * Real.sqrt (2 * P.β / (P.ρ * P.A₀))

theorem waveSpeedFactor_pos (P : ArteryParams) : 0 < P.waveSpeedFactor := by
  unfold waveSpeedFactor
  have hrad : 0 < 2 * P.β / (P.ρ * P.A₀) :=
    div_pos (mul_pos zero_lt_two P.hβ) (mul_pos P.hρ P.hA₀)
  positivity

theorem waveSpeedFactor_sq (P : ArteryParams) :
    P.waveSpeedFactor ^ 2 = P.β / (2 * P.ρ * P.A₀) := by
  have hrad : 0 ≤ 2 * P.β / (P.ρ * P.A₀) :=
    div_nonneg (mul_nonneg zero_le_two P.hβ.le) (mul_nonneg P.hρ.le P.hA₀.le)
  calc
    P.waveSpeedFactor ^ 2 = (1 / 4 : ℝ) * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) ^ 2 := by
      rw [waveSpeedFactor]; ring
    _ = (1 / 4 : ℝ) * (2 * P.β / (P.ρ * P.A₀)) := by rw [Real.sq_sqrt hrad]
    _ = P.β / (2 * P.ρ * P.A₀) := by ring

/-- Local pulse wave speed $c(A) = \frac{1}{2}\sqrt{2\beta/(\rho A_0)}\,A^{1/4}$. -/
noncomputable def waveSpeed (P : ArteryParams) (A : ℝ) : ℝ :=
  P.waveSpeedFactor * A ^ ((1 : ℝ) / 4)
@[simp, grind =]
theorem waveSpeed_zero (P : ArteryParams) : P.waveSpeed 0 = 0 :=
  show P.waveSpeedFactor * (0 : ℝ) ^ ((1 : ℝ) / 4) = 0 by
    rw [Real.zero_rpow (by norm_num), mul_zero]

theorem waveSpeed_pos (P : ArteryParams) {A : ℝ} (hA : 0 < A) : 0 < P.waveSpeed A :=
  mul_pos P.waveSpeedFactor_pos (Real.rpow_pos_of_pos hA _)

theorem waveSpeed_sq (P : ArteryParams) {A : ℝ} (hA : 0 ≤ A) :
    P.waveSpeed A ^ 2 = (P.β / (2 * P.ρ * P.A₀)) * Real.sqrt A := by
  calc
    P.waveSpeed A ^ 2 = P.waveSpeedFactor ^ 2 * (A ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by
      rw [waveSpeed]; ring
    _ = (P.β / (2 * P.ρ * P.A₀)) * A ^ ((1 : ℝ) / 2) := by
      rw [P.waveSpeedFactor_sq, ← Real.rpow_natCast (A ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hA]
      norm_num
    _ = (P.β / (2 * P.ρ * P.A₀)) * Real.sqrt A := by rw [Real.sqrt_eq_rpow]

/-- Physiological subcritical state domain
$\Omega = \{(A, V) \in \mathbb{R}^2 \mid 0 < A,\; 0 < V,\; V < c(A)\}$. -/
def subcriticalDomain (P : ArteryParams) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < P.waveSpeed q.1}
@[simp, grind =]
theorem mem_subcriticalDomain (P : ArteryParams) {q : ℝ × ℝ} :
    q ∈ P.subcriticalDomain ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.2 < P.waveSpeed q.1 := by rfl

theorem subcriticalDomain_nonempty (P : ArteryParams) : P.subcriticalDomain.Nonempty :=
  ⟨(1, P.waveSpeed 1 / 2), zero_lt_one, half_pos (P.waveSpeed_pos zero_lt_one),
    half_lt_self (P.waveSpeed_pos zero_lt_one)⟩

theorem isOpen_subcriticalDomain (P : ArteryParams) : IsOpen P.subcriticalDomain := by
  have hcw : Continuous (fun q : ℝ × ℝ ↦ P.waveSpeed q.1) :=
    continuous_const.mul (continuous_fst.rpow_const fun _ ↦ Or.inr (by norm_num))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd hcw))

/-- The physiological subcritical domain $\Omega \subset \mathbb{R}^2$ is connected. -/
theorem isConnected_subcriticalDomain (P : ArteryParams) : IsConnected P.subcriticalDomain := by
  let S : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioo 0 1
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 * P.waveSpeed p.1)
  have hS : IsConnected S := isConnected_Ioi.prod (isConnected_Ioo zero_lt_one)
  have hφ : Continuous φ :=
    continuous_fst.prodMk (continuous_snd.mul
      (continuous_const.mul (continuous_fst.rpow_const fun _ ↦ Or.inr (by norm_num))))
  have himg : φ '' S = P.subcriticalDomain := by
    ext ⟨A, V⟩; constructor
    · rintro ⟨⟨a, θ⟩, ⟨ha, hθ0, hθ1⟩, hpa⟩
      have hpa' : a = A ∧ θ * P.waveSpeed a = V := by simpa [φ] using hpa
      rcases hpa' with ⟨rfl, rfl⟩
      have hc := P.waveSpeed_pos ha
      exact ⟨ha, mul_pos hθ0 hc, by simpa using mul_lt_mul_of_pos_right hθ1 hc⟩
    · rintro ⟨hA, hV, hVc⟩
      have hc := P.waveSpeed_pos hA
      exact ⟨(A, V / P.waveSpeed A), ⟨hA, div_pos hV hc, (div_lt_one hc).mpr hVc⟩,
        by simp [φ, div_mul_cancel₀ _ hc.ne']⟩
  rw [← himg]; exact hS.image φ hφ.continuousOn

/-- Forward-propagating characteristic speed $\lambda_1(A, V) = V + c(A)$. -/
noncomputable def charSpeed₁ (P : ArteryParams) (A V : ℝ) : ℝ := V + P.waveSpeed A

/-- Backward-propagating characteristic speed $\lambda_2(A, V) = V - c(A)$. -/
noncomputable def charSpeed₂ (P : ArteryParams) (A V : ℝ) : ℝ := V - P.waveSpeed A

theorem charSpeed₂_lt_zero_and_zero_lt_charSpeed₁ (P : ArteryParams) {A V : ℝ}
    (h : (A, V) ∈ P.subcriticalDomain) :
    P.charSpeed₂ A V < 0 ∧ 0 < P.charSpeed₁ A V :=
  ⟨sub_neg.mpr h.2.2, add_pos h.2.1 (P.waveSpeed_pos h.1)⟩

/-- Spatial quasilinear Jacobian matrix of the `(A, V)` blood-flow PDE. -/
noncomputable def bloodFlowFluxMatrix (P : ArteryParams) (A V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![V, A], ![(P.β / (2 * P.ρ * P.A₀)) * A ^ (-(1 : ℝ) / 2), V]]

private lemma offDiag_bloodFlowFluxMatrix (P : ArteryParams) {A : ℝ} (hA : 0 < A) :
    (P.β / (2 * P.ρ * P.A₀)) * A ^ (-(1 : ℝ) / 2) * A = P.waveSpeed A ^ 2 := by
  calc
    (P.β / (2 * P.ρ * P.A₀)) * A ^ (-(1 : ℝ) / 2) * A =
        (P.β / (2 * P.ρ * P.A₀)) * (A ^ (1 : ℝ) * A ^ (-(1 : ℝ) / 2)) := by
      rw [Real.rpow_one]; ring
    _ = (P.β / (2 * P.ρ * P.A₀)) * A ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hA, show (1 : ℝ) + -(1 : ℝ) / 2 = (1 : ℝ) / 2 by norm_num]
    _ = (P.β / (2 * P.ρ * P.A₀)) * Real.sqrt A := by rw [Real.sqrt_eq_rpow]
    _ = P.waveSpeed A ^ 2 := (P.waveSpeed_sq hA.le).symm

/-- Characteristic determinant factorization of `bloodFlowFluxMatrix` for $A > 0$. -/
theorem det_sub_bloodFlowFluxMatrix (P : ArteryParams) {A : ℝ} (hA : 0 < A) (V μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P.bloodFlowFluxMatrix A V) =
      (μ - P.charSpeed₁ A V) * (μ - P.charSpeed₂ A V) := by
  have h00 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P.bloodFlowFluxMatrix A V) 0 0 = μ - V := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; rfl
  have h01 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P.bloodFlowFluxMatrix A V) 0 1 = -A := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one, smul_zero,
      zero_sub]; rfl
  have h10 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P.bloodFlowFluxMatrix A V) 1 0 =
      -((P.β / (2 * P.ρ * P.A₀)) * A ^ (-(1 : ℝ) / 2)) := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne Fin.zero_ne_one.symm, smul_zero,
      zero_sub]; rfl
  have h11 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P.bloodFlowFluxMatrix A V) 1 1 = μ - V := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; rfl
  rw [Matrix.det_fin_two, h00, h01, h10, h11, charSpeed₁, charSpeed₂]
  linear_combination -P.offDiag_bloodFlowFluxMatrix hA

/-- Exact eigenvalue characterization of `bloodFlowFluxMatrix` for $A > 0$. -/
theorem hasEigenvalue_bloodFlowFluxMatrix_iff (P : ArteryParams) {A : ℝ} (hA : 0 < A)
    (V μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (P.bloodFlowFluxMatrix A V)) μ ↔
      μ = P.charSpeed₁ A V ∨ μ = P.charSpeed₂ A V := by
  have hoff := P.offDiag_bloodFlowFluxMatrix hA
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro hne
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨w, hw_mem, hw_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw_mem
    have h0 := congr_fun hw_mem 0
    have h1 := congr_fun hw_mem 1
    simp only [bloodFlowFluxMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hw0 : w 0 ≠ 0 := fun hz0 ↦ by
      rw [hz0] at h0
      have hz1 : w 1 = 0 := mul_eq_zero.mp (by linarith : A * w 1 = 0) |>.resolve_left hA.ne'
      exact hw_ne (funext fun i ↦ by fin_cases i <;> assumption)
    have hquad : (μ - V) ^ 2 = P.waveSpeed A ^ 2 := by
      apply mul_right_cancel₀ hw0
      have hsub0 : A * w 1 = (μ - V) * w 0 := by linarith
      have hsub1 : (P.β / (2 * P.ρ * P.A₀)) * A ^ (-(1 : ℝ) / 2) * w 0 = (μ - V) * w 1 := by
        linarith
      calc (μ - V) ^ 2 * w 0 = (μ - V) * (A * w 1) := by rw [sq, mul_assoc, hsub0]
        _ = A * ((μ - V) * w 1) := by ring
        _ = ((P.β / (2 * P.ρ * P.A₀)) * A ^ (-(1 : ℝ) / 2) * A) * w 0 := by rw [← hsub1]; ring
        _ = P.waveSpeed A ^ 2 * w 0 := by rw [hoff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
    · left; rw [charSpeed₁]; linarith
    · right; rw [charSpeed₂]; linarith
  · rintro (rfl | rfl)
    · rw [Submodule.ne_bot_iff]
      refine ⟨![A, P.waveSpeed A], ?_, fun h ↦ hA.ne' (by simpa using congr_fun h 0)⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      ext i; fin_cases i <;>
        simp only [bloodFlowFluxMatrix, charSpeed₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.smul_apply, smul_eq_mul]
      · ring
      · linear_combination hoff
    · rw [Submodule.ne_bot_iff]
      refine ⟨![A, -P.waveSpeed A], ?_, fun h ↦ hA.ne' (by simpa using congr_fun h 0)⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      ext i; fin_cases i <;>
        simp only [bloodFlowFluxMatrix, charSpeed₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.smul_apply, smul_eq_mul]
      · ring
      · linear_combination hoff

/-! ### 4. Riemann Coordinates and Quasilinear PDE Equivalence (eqs. (8)–(16)) -/

/-- Forward Riemann invariant $u(A, V) = V + 4 c(A) = V + 2 \sqrt{2\beta/(\rho A_0)}\,A^{1/4}$. -/
noncomputable def riemannU (P : ArteryParams) (A V : ℝ) : ℝ := V + 4 * P.waveSpeed A

theorem riemannU_eq_formula (P : ArteryParams) (A V : ℝ) :
    P.riemannU A V = V + 2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) * A ^ ((1 : ℝ) / 4) :=
  show V + 4 * P.waveSpeed A = _ by rw [waveSpeed, waveSpeedFactor]; ring

/-- Backward Riemann invariant $v(A, V) = V - 4 c(A) = V - 2 \sqrt{2\beta/(\rho A_0)}\,A^{1/4}$. -/
noncomputable def riemannV (P : ArteryParams) (A V : ℝ) : ℝ := V - 4 * P.waveSpeed A

theorem riemannV_eq_formula (P : ArteryParams) (A V : ℝ) :
    P.riemannV A V = V - 2 * Real.sqrt (2 * P.β / (P.ρ * P.A₀)) * A ^ ((1 : ℝ) / 4) :=
  show V - 4 * P.waveSpeed A = _ by rw [waveSpeed, waveSpeedFactor]; ring

/-- Inverse Riemann area recovery $A(u, v) = \frac{\rho^2 A_0^2}{4^5 \beta^2} (u - v)^4$. -/
noncomputable def invRiemannA (P : ArteryParams) (u v : ℝ) : ℝ :=
  (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2)) * (u - v) ^ 4

theorem invRiemannA_eq_fourth_pow (P : ArteryParams) (u v : ℝ) :
    P.invRiemannA u v = ((u - v) / (8 * P.waveSpeedFactor)) ^ 4 := by
  have hw4 : (8 * P.waveSpeedFactor) ^ 4 = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
    calc
      (8 * P.waveSpeedFactor) ^ 4 = (64 : ℝ) ^ 2 * (P.waveSpeedFactor ^ 2) ^ 2 := by ring
      _ = (64 : ℝ) ^ 2 * (P.β / (2 * P.ρ * P.A₀)) ^ 2 := by rw [P.waveSpeedFactor_sq]
      _ = (4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by ring
  rw [div_pow, hw4, invRiemannA]
  have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
  field_simp
@[simp, grind =] theorem invRiemannA_riemann (P : ArteryParams) {A : ℝ} (hA : 0 ≤ A) (V : ℝ) :
    P.invRiemannA (P.riemannU A V) (P.riemannV A V) = A := by
  have hw : P.waveSpeedFactor ≠ 0 := P.waveSpeedFactor_pos.ne'
  rw [P.invRiemannA_eq_fourth_pow]
  have hsub : (P.riemannU A V - P.riemannV A V) / (8 * P.waveSpeedFactor) =
      A ^ ((1 : ℝ) / 4) := by rw [riemannU, riemannV, waveSpeed]; field_simp; ring
  rw [hsub, ← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
@[simp, grind =] theorem invRiemannV_riemann (P : ArteryParams) (A V : ℝ) :
    invRiemannV (P.riemannU A V) (P.riemannV A V) = V := by
  rw [invRiemannV, riemannU, riemannV]; ring
theorem waveSpeed_invRiemannA (P : ArteryParams) {u v : ℝ} (huv : v ≤ u) :
    P.waveSpeed (P.invRiemannA u v) = (u - v) / 8 := by
  have hw := P.waveSpeedFactor_pos
  have hz : 0 ≤ (u - v) / (8 * P.waveSpeedFactor) :=
    div_nonneg (sub_nonneg.mpr huv) (by positivity)
  rw [waveSpeed, P.invRiemannA_eq_fourth_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hz]
  norm_num; field_simp [hw.ne']
@[simp, grind =] theorem riemannU_invRiemann (P : ArteryParams) {u v : ℝ} (huv : v ≤ u) :
    P.riemannU (P.invRiemannA u v) (invRiemannV u v) = u := by
  rw [riemannU, P.waveSpeed_invRiemannA huv, invRiemannV]; ring
@[simp, grind =] theorem riemannV_invRiemann (P : ArteryParams) {u v : ℝ} (huv : v ≤ u) :
    P.riemannV (P.invRiemannA u v) (invRiemannV u v) = v := by
  rw [riemannV, P.waveSpeed_invRiemannA huv, invRiemannV]; ring
theorem riemann_mem_riemannSubcriticalDomain (P : ArteryParams) {A V : ℝ}
    (h : (A, V) ∈ P.subcriticalDomain) :
    (P.riemannU A V, P.riemannV A V) ∈ riemannSubcriticalDomain := by
  simp only [mem_riemannSubcriticalDomain, riemannU, riemannV]
  exact ⟨by linarith [h.2.1, h.2.2], by linarith [h.2.1, h.2.2]⟩
theorem invRiemann_mem_subcriticalDomain (P : ArteryParams) {u v : ℝ}
    (h : (u, v) ∈ riemannSubcriticalDomain) :
    (P.invRiemannA u v, invRiemannV u v) ∈ P.subcriticalDomain := by
  have huv_pos := sub_pos_of_mem_riemannSubcriticalDomain h
  refine ⟨?_, by rw [invRiemannV]; linarith [h.1], ?_⟩
  · rw [P.invRiemannA_eq_fourth_pow]
    exact pow_pos (div_pos huv_pos (mul_pos (by norm_num) P.waveSpeedFactor_pos)) 4
  · rw [P.waveSpeed_invRiemannA (by linarith), invRiemannV]; linarith [h.2]
/-- Bijection between `P.subcriticalDomain` and `riemannSubcriticalDomain`. -/
noncomputable def subcriticalRiemannEquiv (P : ArteryParams) :
    P.subcriticalDomain ≃ riemannSubcriticalDomain where
  toFun q := ⟨(P.riemannU q.1.1 q.1.2, P.riemannV q.1.1 q.1.2),
    P.riemann_mem_riemannSubcriticalDomain q.2⟩
  invFun uv := ⟨(P.invRiemannA uv.1.1 uv.1.2, invRiemannV uv.1.1 uv.1.2),
    P.invRiemann_mem_subcriticalDomain uv.2⟩
  left_inv q := by ext <;> simp [P.invRiemannA_riemann q.2.1.le, P.invRiemannV_riemann]
  right_inv uv := by
    have huv : uv.1.2 ≤ uv.1.1 := by linarith [sub_pos_of_mem_riemannSubcriticalDomain uv.2]
    ext <;> simp [P.riemannU_invRiemann huv, P.riemannV_invRiemann huv]
/-- Homeomorphism between `P.subcriticalDomain` and `riemannSubcriticalDomain`. -/
noncomputable def subcriticalRiemannHomeomorph (P : ArteryParams) :
    P.subcriticalDomain ≃ₜ riemannSubcriticalDomain where
  toEquiv := P.subcriticalRiemannEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcw : Continuous (fun q : P.subcriticalDomain ↦ P.waveSpeed q.1.1) :=
      continuous_const.mul
        ((continuous_fst.comp continuous_subtype_val).rpow_const fun _ ↦ Or.inr (by norm_num))
    have hV : Continuous (fun q : P.subcriticalDomain ↦ q.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (hV.add (continuous_const.mul hcw)).prodMk (hV.sub (continuous_const.mul hcw))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous (fun uv : riemannSubcriticalDomain ↦ uv.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hv : Continuous (fun uv : riemannSubcriticalDomain ↦ uv.1.2) :=
      continuous_snd.comp continuous_subtype_val
    exact (continuous_const.mul ((hu.sub hv).pow 4)).prodMk ((hu.add hv).div_const 2)
@[simp, grind =] theorem riemannSpeed₁_riemann_eq_charSpeed₁ (P : ArteryParams) (A V : ℝ) :
    riemannSpeed₁ (P.riemannU A V) (P.riemannV A V) = P.charSpeed₁ A V := by
  rw [riemannSpeed₁, riemannU, riemannV, charSpeed₁]; ring
@[simp, grind =] theorem riemannSpeed₂_riemann_eq_charSpeed₂ (P : ArteryParams) (A V : ℝ) :
    riemannSpeed₂ (P.riemannU A V) (P.riemannV A V) = P.charSpeed₂ A V := by
  rw [riemannSpeed₂, riemannU, riemannV, charSpeed₂]; ring
/-- Viscous friction parameter $\kappa = 4^{9/2} K_r \beta^2 / (\rho^2 A_0^2)$. -/
noncomputable def riemannKappa (P : ArteryParams) : ℝ :=
  (4 : ℝ) ^ ((9 : ℝ) / 2) * P.Kr * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2)
theorem riemannKappa_eq_512 (P : ArteryParams) :
    P.riemannKappa = 512 * P.Kr * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) := by
  have h4 : (4 : ℝ) ^ ((9 : ℝ) / 2) = 512 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
  rw [show P.riemannKappa = (4 : ℝ) ^ ((9 : ℝ) / 2) * P.Kr * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2) from
    rfl, h4]
theorem riemannKappa_pos (P : ArteryParams) : 0 < P.riemannKappa := by
  rw [P.riemannKappa_eq_512]
  exact div_pos (mul_pos (mul_pos (by norm_num) P.hKr) (sq_pos_of_pos P.hβ))
    (mul_pos (sq_pos_of_pos P.hρ) (sq_pos_of_pos P.hA₀))
/-- Scalar viscous friction term $f_1(u, v) = \kappa (u + v) / (u - v)^4$. -/
noncomputable def riemannFrictionTerm (P : ArteryParams) (u v : ℝ) : ℝ :=
  P.riemannKappa * (u + v) / (u - v) ^ 4
theorem riemannFrictionTerm_riemann (P : ArteryParams) {A : ℝ} (hA : 0 < A) (V : ℝ) :
    P.riemannFrictionTerm (P.riemannU A V) (P.riemannV A V) = P.Kr * (V / A) := by
  have hA_eq := P.invRiemannA_riemann hA.le V
  rw [invRiemannA] at hA_eq
  have hβ := P.hβ.ne'; have hρ := P.hρ.ne'; have hA₀ := P.hA₀.ne'
  have huv4 : (P.riemannU A V - P.riemannV A V) ^ 4 =
      ((4 : ℝ) ^ 5 * P.β ^ 2 / (P.ρ ^ 2 * P.A₀ ^ 2)) * A := by
    field_simp at hA_eq ⊢; linarith
  have hsum : P.riemannU A V + P.riemannV A V = 2 * V := by rw [riemannU, riemannV]; ring
  rw [riemannFrictionTerm, P.riemannKappa_eq_512, hsum, huv4]
  have hA_ne := hA.ne'; field_simp; ring
/-- Source vector $\mathcal{G}(u, v) = [f_1(u, v), f_1(u, v)]^\top$. -/
noncomputable def riemannSourceVec (P : ArteryParams) (u v : ℝ) : Fin 2 → ℝ :=
  ![P.riemannFrictionTerm u v, P.riemannFrictionTerm u v]

/-- Classical $C^1$ solution predicate for the diagonal quasilinear PDE in Riemann coordinates. -/
def IsQuasilinearRiemannSol (P : ArteryParams) (u v : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (spaceTimeDomain P.L) ∧
    ContDiffOn ℝ 1 v (spaceTimeDomain P.L) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (u (x, t), v (x, t)) ∈ riemannSubcriticalDomain) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      ![partialT u x t, partialT v x t] +
        Matrix.mulVec (riemannFluxMatrix (u (x, t)) (v (x, t)))
          ![partialX P.L u x t, partialX P.L v x t] +
        P.riemannSourceVec (u (x, t)) (v (x, t)) = 0)
theorem isQuasilinearRiemannSol_def (P : ArteryParams) (u v : ℝ × ℝ → ℝ) :
    P.IsQuasilinearRiemannSol u v ↔
      ContDiffOn ℝ 1 u (spaceTimeDomain P.L) ∧
        ContDiffOn ℝ 1 v (spaceTimeDomain P.L) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (u (x, t), v (x, t)) ∈ riemannSubcriticalDomain) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          ![partialT u x t, partialT v x t] +
            Matrix.mulVec (riemannFluxMatrix (u (x, t)) (v (x, t)))
              ![partialX P.L u x t, partialX P.L v x t] +
            P.riemannSourceVec (u (x, t)) (v (x, t)) = 0) := by rfl

theorem isQuasilinearRiemannSol_iff_components (P : ArteryParams) (u v : ℝ × ℝ → ℝ) :
    P.IsQuasilinearRiemannSol u v ↔
      ContDiffOn ℝ 1 u (spaceTimeDomain P.L) ∧
        ContDiffOn ℝ 1 v (spaceTimeDomain P.L) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (u (x, t), v (x, t)) ∈ riemannSubcriticalDomain) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT u x t + riemannSpeed₁ (u (x, t)) (v (x, t)) * partialX P.L u x t +
            P.riemannFrictionTerm (u (x, t)) (v (x, t)) = 0) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT v x t + riemannSpeed₂ (u (x, t)) (v (x, t)) * partialX P.L v x t +
            P.riemannFrictionTerm (u (x, t)) (v (x, t)) = 0) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hpde
    refine ⟨fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · have h0 := congr_fun (hpde x hx t ht) 0
      simpa [riemannFluxMatrix, riemannSourceVec, Matrix.mulVec_diagonal, Matrix.vecHead] using h0
    · have h1 := congr_fun (hpde x hx t ht) 1
      simpa [riemannFluxMatrix, riemannSourceVec, Matrix.mulVec_diagonal, Matrix.vecHead,
        Matrix.vecTail] using h1
  · rintro ⟨hu_eq, hv_eq⟩ x hx t ht
    ext i; fin_cases i
    · simpa [riemannFluxMatrix, riemannSourceVec, Matrix.mulVec_diagonal, Matrix.vecHead] using
        hu_eq x hx t ht
    · simpa [riemannFluxMatrix, riemannSourceVec, Matrix.mulVec_diagonal, Matrix.vecHead,
        Matrix.vecTail] using hv_eq x hx t ht

private lemma isQuasilinearRiemannSol_congr_of_eq (P : ArteryParams) {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ}
    (hu : ∀ q ∈ spaceTimeDomain P.L, u₁ q = u₂ q) (hv : ∀ q ∈ spaceTimeDomain P.L, v₁ q = v₂ q)
    (h : P.IsQuasilinearRiemannSol u₁ v₁) : P.IsQuasilinearRiemannSol u₂ v₂ := by
  rw [P.isQuasilinearRiemannSol_iff_components] at h ⊢
  rcases h with ⟨hu_cd, hv_cd, hΩ, hpdeU, hpdeV⟩
  refine ⟨hu_cd.congr fun q hq ↦ (hu q hq).symm, hv_cd.congr fun q hq ↦ (hv q hq).symm,
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
  · rw [← hu (x, t) ⟨hx, ht⟩, ← hv (x, t) ⟨hx, ht⟩]; exact hΩ x hx t ht
  · have htu : partialT u₂ x t = partialT u₁ x t :=
      derivWithin_congr (fun s hs ↦ (hu (x, s) ⟨hx, hs⟩).symm) (hu (x, t) ⟨hx, ht⟩).symm
    have hxu : partialX P.L u₂ x t = partialX P.L u₁ x t :=
      derivWithin_congr (fun y hy ↦ (hu (y, t) ⟨hy, ht⟩).symm) (hu (x, t) ⟨hx, ht⟩).symm
    rw [htu, hxu, ← hu (x, t) ⟨hx, ht⟩, ← hv (x, t) ⟨hx, ht⟩]; exact hpdeU x hx t ht
  · have htv : partialT v₂ x t = partialT v₁ x t :=
      derivWithin_congr (fun s hs ↦ (hv (x, s) ⟨hx, hs⟩).symm) (hv (x, t) ⟨hx, ht⟩).symm
    have hxv : partialX P.L v₂ x t = partialX P.L v₁ x t :=
      derivWithin_congr (fun y hy ↦ (hv (y, t) ⟨hy, ht⟩).symm) (hv (x, t) ⟨hx, ht⟩).symm
    rw [htv, hxv, ← hu (x, t) ⟨hx, ht⟩, ← hv (x, t) ⟨hx, ht⟩]; exact hpdeV x hx t ht

private lemma hasDerivAt_four_mul_waveSpeed (P : ArteryParams) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun z ↦ 4 * P.waveSpeed z) (P.waveSpeed a / a) a := by
  have hd := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 4) (Or.inl ha.ne')).const_mul
    (4 * P.waveSpeedFactor)
  have hfun : (fun z ↦ 4 * P.waveSpeedFactor * z ^ ((1 : ℝ) / 4)) =
      (fun z ↦ 4 * P.waveSpeed z) := by ext z; rw [waveSpeed]; ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  calc
    4 * P.waveSpeedFactor * ((1 : ℝ) / 4 * a ^ ((1 : ℝ) / 4 - 1)) =
        P.waveSpeedFactor * (a ^ ((1 : ℝ) / 4) * a ^ (-1 : ℝ)) := by
      rw [← Real.rpow_add ha]; norm_num; ring
    _ = P.waveSpeed a / a := by rw [Real.rpow_neg_one, waveSpeed]; ring

private lemma contDiffOn_waveSpeed_of_pos (P : ArteryParams) {A : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ 1 A (spaceTimeDomain P.L))
    (hA_pos : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t)) :
    ContDiffOn ℝ 1 (fun q ↦ P.waveSpeed (A q)) (spaceTimeDomain P.L) :=
  contDiffOn_const.mul fun q hq ↦
    (Real.contDiffAt_rpow_const_of_ne (hA_pos q.1 hq.1 q.2 hq.2).ne').comp_contDiffWithinAt q
      (hA q hq)

/-- Exact chain-rule equivalence between the nonlinear `(A, V)` cardiovascular blood-flow PDE and
the diagonal quasilinear Riemann PDE in `(u, v)` on `subcriticalDomain`. -/
theorem isNonlinearBloodFlowSol_iff_isQuasilinearRiemannSol (P : ArteryParams)
    (A V : ℝ × ℝ → ℝ)
    (hΩ : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (A (x, t), V (x, t)) ∈ P.subcriticalDomain) :
    P.IsNonlinearBloodFlowSol A V ↔
      P.IsQuasilinearRiemannSol (fun q ↦ P.riemannU (A q) (V q))
        (fun q ↦ P.riemannV (A q) (V q)) := by
  let u : ℝ × ℝ → ℝ := fun q ↦ P.riemannU (A q) (V q)
  let v : ℝ × ℝ → ℝ := fun q ↦ P.riemannV (A q) (V q)
  rw [P.isQuasilinearRiemannSol_iff_components]
  have hA_pos : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t) :=
    fun x hx t ht ↦ (hΩ x hx t ht).1
  have hreg_iff :
      (ContDiffOn ℝ 1 A (spaceTimeDomain P.L) ∧ ContDiffOn ℝ 1 V (spaceTimeDomain P.L)) ↔
        (ContDiffOn ℝ 1 u (spaceTimeDomain P.L) ∧ ContDiffOn ℝ 1 v (spaceTimeDomain P.L)) := by
    constructor
    · rintro ⟨hA_cd, hV_cd⟩
      have hcw := P.contDiffOn_waveSpeed_of_pos hA_cd hA_pos
      exact ⟨hV_cd.add (contDiffOn_const.mul hcw), hV_cd.sub (contDiffOn_const.mul hcw)⟩
    · rintro ⟨hu_cd, hv_cd⟩
      have hA_cd : ContDiffOn ℝ 1 (fun q ↦ P.invRiemannA (u q) (v q)) (spaceTimeDomain P.L) :=
        contDiffOn_const.mul ((hu_cd.sub hv_cd).pow 4)
      have hV_cd : ContDiffOn ℝ 1 (fun q ↦ invRiemannV (u q) (v q)) (spaceTimeDomain P.L) :=
        (hu_cd.add hv_cd).mul contDiffOn_const
      exact ⟨hA_cd.congr fun q hq ↦ (P.invRiemannA_riemann (hA_pos q.1 hq.1 q.2 hq.2).le _).symm,
        hV_cd.congr fun q _ ↦ (P.invRiemannV_riemann _ _).symm⟩
  have hchain :
      ContDiffOn ℝ 1 A (spaceTimeDomain P.L) → ContDiffOn ℝ 1 V (spaceTimeDomain P.L) →
        ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT u x t = partialT V x t + (P.waveSpeed (A (x, t)) / A (x, t)) * partialT A x t ∧
          partialT v x t = partialT V x t - (P.waveSpeed (A (x, t)) / A (x, t)) * partialT A x t ∧
          partialX P.L u x t =
            partialX P.L V x t + (P.waveSpeed (A (x, t)) / A (x, t)) * partialX P.L A x t ∧
          partialX P.L v x t =
            partialX P.L V x t - (P.waveSpeed (A (x, t)) / A (x, t)) * partialX P.L A x t ∧
          (1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t =
            (P.waveSpeed (A (x, t)) ^ 2 / A (x, t)) * partialX P.L A x t := by
    intro hA_cd hV_cd x hx t ht
    have ha := hA_pos x hx t ht
    have hAt := hasDerivWithinAt_partialT_of_contDiffOn hA_cd hx ht
    have hVt := hasDerivWithinAt_partialT_of_contDiffOn hV_cd hx ht
    have hAx := hasDerivWithinAt_partialX_of_contDiffOn hA_cd hx ht
    have hVx := hasDerivWithinAt_partialX_of_contDiffOn hV_cd hx ht
    have h4c := P.hasDerivAt_four_mul_waveSpeed ha
    have hct := h4c.comp_hasDerivWithinAt t hAt
    have hcx := h4c.comp_hasDerivWithinAt x hAx
    have hPx : partialX P.L (fun q ↦ P.arterialPressure (A q)) x t =
        (P.β / (2 * P.A₀ * Real.sqrt (A (x, t)))) * partialX P.L A x t := by
      simpa [partialX, Function.comp_def] using
        ((P.hasDerivAt_arterialPressure ha).comp_hasDerivWithinAt x hAx).derivWithin
          (uniqueDiffOn_Icc P.hL x hx)
    refine ⟨(hVt.add hct).derivWithin (uniqueDiffOn_Ici 0 t ht),
      (hVt.sub hct).derivWithin (uniqueDiffOn_Ici 0 t ht),
      (hVx.add hcx).derivWithin (uniqueDiffOn_Icc P.hL x hx),
      (hVx.sub hcx).derivWithin (uniqueDiffOn_Icc P.hL x hx), ?_⟩
    rw [hPx, P.waveSpeed_sq ha.le]
    have hsq : Real.sqrt (A (x, t)) ^ 2 = A (x, t) := Real.sq_sqrt ha.le
    have hsq_ne := (Real.sqrt_pos.mpr ha).ne'
    have hρ_ne := P.hρ.ne'; have hA₀_ne := P.hA₀.ne'; have ha_ne := ha.ne'
    field_simp
    linear_combination -P.β * partialX P.L A x t * hsq
  constructor
  · rintro ⟨hA_cd, hV_cd, _, hpdeA, hpdeV⟩
    rcases hreg_iff.mp ⟨hA_cd, hV_cd⟩ with ⟨hu_cd, hv_cd⟩
    refine ⟨hu_cd, hv_cd, fun x hx t ht ↦ P.riemann_mem_riemannSubcriticalDomain (hΩ x hx t ht),
      fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · rcases hchain hA_cd hV_cd x hx t ht with ⟨hut, _, hux, _, hP⟩
      have ha := hA_pos x hx t ht
      rw [hut, hux, riemannSpeed₁_riemann_eq_charSpeed₁, P.riemannFrictionTerm_riemann ha,
        charSpeed₁, hpdeA x hx t ht, hpdeV x hx t ht, hP]
      have ha_ne := ha.ne'; field_simp; ring
    · rcases hchain hA_cd hV_cd x hx t ht with ⟨_, hvt, _, hvx, hP⟩
      have ha := hA_pos x hx t ht
      rw [hvt, hvx, riemannSpeed₂_riemann_eq_charSpeed₂, P.riemannFrictionTerm_riemann ha,
        charSpeed₂, hpdeA x hx t ht, hpdeV x hx t ht, hP]
      have ha_ne := ha.ne'; field_simp; ring
  · rintro ⟨hu_cd, hv_cd, _, hpdeU, hpdeV⟩
    rcases hreg_iff.mpr ⟨hu_cd, hv_cd⟩ with ⟨hA_cd, hV_cd⟩
    have hback : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
        (partialT A x t = -V (x, t) * partialX P.L A x t - A (x, t) * partialX P.L V x t) ∧
        (partialT V x t = -V (x, t) * partialX P.L V x t -
          (1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t -
          P.Kr * (V (x, t) / A (x, t))) := by
      intro x hx t ht
      rcases hchain hA_cd hV_cd x hx t ht with ⟨hut, hvt, hux, hvx, hP⟩
      have ha := hA_pos x hx t ht; have ha_ne := ha.ne'; have hc := P.waveSpeed_pos ha
      have hu0 := hpdeU x hx t ht; have hv0 := hpdeV x hx t ht
      rw [hut, hux, riemannSpeed₁_riemann_eq_charSpeed₁, P.riemannFrictionTerm_riemann ha,
        charSpeed₁] at hu0
      rw [hvt, hvx, riemannSpeed₂_riemann_eq_charSpeed₂, P.riemannFrictionTerm_riemann ha,
        charSpeed₂] at hv0
      have hdiff : 2 * (P.waveSpeed (A (x, t)) / A (x, t)) *
          (partialT A x t + V (x, t) * partialX P.L A x t +
            A (x, t) * partialX P.L V x t) = 0 := by
        linear_combination (norm := (field_simp; ring)) hu0 - hv0
      have hsum : 2 * (partialT V x t + V (x, t) * partialX P.L V x t +
          (P.waveSpeed (A (x, t)) ^ 2 / A (x, t)) * partialX P.L A x t +
          P.Kr * (V (x, t) / A (x, t))) = 0 := by
        linear_combination (norm := (field_simp; ring)) hu0 + hv0
      have hca_ne : 2 * (P.waveSpeed (A (x, t)) / A (x, t)) ≠ 0 :=
        mul_ne_zero two_ne_zero (div_pos hc ha).ne'
      exact ⟨by linarith [mul_eq_zero.mp hdiff |>.resolve_left hca_ne], by rw [hP]; linarith⟩
    exact ⟨hA_cd, hV_cd, hA_pos, fun x hx t ht ↦ (hback x hx t ht).1,
      fun x hx t ht ↦ (hback x hx t ht).2⟩

/-- Dual inverse-coordinate form of the quasilinear-to-nonlinear PDE equivalence. -/
theorem isQuasilinearRiemannSol_iff_isNonlinearBloodFlowSol_invRiemann (P : ArteryParams)
    (u v : ℝ × ℝ → ℝ)
    (hΩ : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, (u (x, t), v (x, t)) ∈ riemannSubcriticalDomain) :
    P.IsQuasilinearRiemannSol u v ↔
      P.IsNonlinearBloodFlowSol (fun q ↦ P.invRiemannA (u q) (v q))
        (fun q ↦ invRiemannV (u q) (v q)) := by
  let A : ℝ × ℝ → ℝ := fun q ↦ P.invRiemannA (u q) (v q)
  let V : ℝ × ℝ → ℝ := fun q ↦ invRiemannV (u q) (v q)
  rw [P.isNonlinearBloodFlowSol_iff_isQuasilinearRiemannSol A V
    (fun x hx t ht ↦ P.invRiemann_mem_subcriticalDomain (hΩ x hx t ht))]
  have hu : ∀ q ∈ spaceTimeDomain P.L, P.riemannU (A q) (V q) = u q := fun q hq ↦
    P.riemannU_invRiemann
      (by linarith [sub_pos_of_mem_riemannSubcriticalDomain (hΩ q.1 hq.1 q.2 hq.2)])
  have hv : ∀ q ∈ spaceTimeDomain P.L, P.riemannV (A q) (V q) = v q := fun q hq ↦
    P.riemannV_invRiemann
      (by linarith [sub_pos_of_mem_riemannSubcriticalDomain (hΩ q.1 hq.1 q.2 hq.2)])
  exact ⟨P.isQuasilinearRiemannSol_congr_of_eq (fun q hq ↦ (hu q hq).symm)
    (fun q hq ↦ (hv q hq).symm), P.isQuasilinearRiemannSol_congr_of_eq hu hv⟩

/-- Inlet volumetric flow $Q = \frac{\rho^2 A_0^2}{4^{11/2} \beta^2} (u + v) (u - v)^4$. -/
noncomputable def inletFlowRiemann (P : ArteryParams) (u v : ℝ) : ℝ :=
  (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) * (u + v) * (u - v) ^ 4
theorem inletFlowRiemann_def (P : ArteryParams) (u v : ℝ) :
    P.inletFlowRiemann u v =
      (P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2)) * (u + v) * (u - v) ^ 4 :=
  by rfl

theorem inletFlowRiemann_eq_mul_invRiemann (P : ArteryParams) (u v : ℝ) :
    P.inletFlowRiemann u v = P.invRiemannA u v * invRiemannV u v := by
  have h4 : (4 : ℝ) ^ ((11 : ℝ) / 2) = 2048 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
  rw [P.inletFlowRiemann_def, h4, invRiemannA, invRiemannV]; ring
@[simp, grind =]
theorem inletFlowRiemann_riemann (P : ArteryParams) {A : ℝ} (hA : 0 ≤ A) (V : ℝ) :
    P.inletFlowRiemann (P.riemannU A V) (P.riemannV A V) = A * V := by
  rw [P.inletFlowRiemann_eq_mul_invRiemann, P.invRiemannA_riemann hA, P.invRiemannV_riemann]

/-- Literal denominator-exponent expression $\frac{\rho^2 A_0^2}{4^{(11/2)\beta^2}} (u + v)
(u - v)^4$. -/
noncomputable def compiledInletFlowRiemann (P : ArteryParams) (u v : ℝ) : ℝ :=
  (P.ρ ^ 2 * P.A₀ ^ 2 / (4 : ℝ) ^ ((11 : ℝ) / 2 * P.β ^ 2)) * (u + v) * (u - v) ^ 4

theorem compiledInletFlowRiemann_lt_inletFlow_of_one_lt_beta (P : ArteryParams) (hβ1 : 1 < P.β)
    {A V : ℝ} (hΩ : (A, V) ∈ P.subcriticalDomain) :
    P.compiledInletFlowRiemann (P.riemannU A V) (P.riemannV A V) < A * V := by
  have h4 : (4 : ℝ) ^ ((11 : ℝ) / 2) = 2048 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hx : 1 < P.β ^ 2 := by nlinarith
  have hlog : 1 < Real.log 2048 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hexp : P.β ^ 2 < (2048 : ℝ) ^ (P.β ^ 2 - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hpos : 0 < P.β ^ 2 - 1 := sub_pos.mpr hx
    have hmul : P.β ^ 2 - 1 < Real.log 2048 * (P.β ^ 2 - 1) := by nlinarith
    linarith [Real.add_one_le_exp (Real.log 2048 * (P.β ^ 2 - 1))]
  have hden : (4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2 < (4 : ℝ) ^ ((11 : ℝ) / 2 * P.β ^ 2) := by
    have hpow : (4 : ℝ) ^ ((11 : ℝ) / 2 * P.β ^ 2) = 2048 * (2048 : ℝ) ^ (P.β ^ 2 - 1) := by
      calc
        (4 : ℝ) ^ ((11 : ℝ) / 2 * P.β ^ 2) = ((4 : ℝ) ^ ((11 : ℝ) / 2)) ^ (P.β ^ 2) :=
          Real.rpow_mul (by norm_num) _ _
        _ = (2048 : ℝ) ^ (1 + (P.β ^ 2 - 1)) := by rw [h4]; ring_nf
        _ = 2048 * (2048 : ℝ) ^ (P.β ^ 2 - 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h4, hpow]; linarith
  have huv := P.riemann_mem_riemannSubcriticalDomain hΩ
  have huv4 : 0 < (P.riemannU A V - P.riemannV A V) ^ 4 :=
    pow_pos (sub_pos_of_mem_riemannSubcriticalDomain huv) 4
  have hnum : 0 < P.ρ ^ 2 * P.A₀ ^ 2 := mul_pos (sq_pos_of_pos P.hρ) (sq_pos_of_pos P.hA₀)
  have hd1 : 0 < (4 : ℝ) ^ ((11 : ℝ) / 2) * P.β ^ 2 := by rw [h4]; positivity
  rw [← P.inletFlowRiemann_riemann hΩ.1.le V, compiledInletFlowRiemann, inletFlowRiemann]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hnum hd1 hden) huv.1) huv4

theorem compiledInletFlowRiemann_ne_mul_abdominalAorta (rLPlus : ℝ) (hr : 0 < rLPlus)
    {A V : ℝ} (hΩ : (A, V) ∈ (abdominalAortaParams rLPlus hr).subcriticalDomain) :
    (abdominalAortaParams rLPlus hr).compiledInletFlowRiemann
      ((abdominalAortaParams rLPlus hr).riemannU A V)
      ((abdominalAortaParams rLPlus hr).riemannV A V) ≠ A * V :=
  ((abdominalAortaParams rLPlus hr).compiledInletFlowRiemann_lt_inletFlow_of_one_lt_beta
    (one_lt_beta_abdominalAortaParams rLPlus hr) hΩ).ne

/-- Terminal-resistance boundary coefficient $d_1 = R_T \rho^2 A_0^2 / (4^3 \beta^2)$. -/
noncomputable def d₁Coeff (P : ArteryParams) : ℝ :=
  P.RT * P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 3 * P.β ^ 2)

/-- Stenosis-area ratio boundary coefficient $d_2 = \rho^2 A_0^2 / (4^5 \beta^2 A_{\mathrm{s}})$. -/
noncomputable def d₂Coeff (P : ArteryParams) : ℝ :=
  P.ρ ^ 2 * P.A₀ ^ 2 / ((4 : ℝ) ^ 5 * P.β ^ 2 * P.As)

/-- Right-boundary stenosis constraint function $G(u, v)$ in Riemann coordinates. -/
noncomputable def stenosisBoundaryG (P : ArteryParams) (u v : ℝ) : ℝ :=
  P.ρ * (u - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ - P.d₁Coeff * (u - v) ^ 4 * (u + v) -
    4 * P.Ks * P.ρ * (u + v) ^ 2 * (P.d₂Coeff * (u - v) ^ 4 - 1) ^ 2
theorem stenosisBoundaryG_def (P : ArteryParams) (u v : ℝ) :
    P.stenosisBoundaryG u v =
      P.ρ * (u - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ - P.d₁Coeff * (u - v) ^ 4 * (u + v) -
        4 * P.Ks * P.ρ * (u + v) ^ 2 * (P.d₂Coeff * (u - v) ^ 4 - 1) ^ 2 := by rfl

theorem stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann
    (P : ArteryParams) (u v : ℝ) :
    P.stenosisBoundaryG u v =
      32 * P.physicalStenosisDropResidual (P.invRiemannA u v) (invRiemannV u v) := by
  have hsq : Real.sqrt (P.invRiemannA u v) =
      (P.ρ * P.A₀ / (32 * P.β)) * (u - v) ^ 2 := by
    have hpos : 0 ≤ (P.ρ * P.A₀ / (32 * P.β)) * (u - v) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg P.hρ.le P.hA₀.le) (mul_nonneg (by norm_num) P.hβ.le))
        (sq_nonneg _)
    rw [← Real.sqrt_sq hpos]; congr 1; rw [invRiemannA]; ring
  have hpress : 32 * P.arterialPressure (P.invRiemannA u v) =
      P.ρ * (u - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ := by
    have hA₀_sq : Real.sqrt P.A₀ ^ 2 = P.A₀ := Real.sq_sqrt P.hA₀.le
    have hA₀_sqrt_ne := (Real.sqrt_pos.mpr P.hA₀).ne'
    have hA₀_ne := P.hA₀.ne'; have hβ_ne := P.hβ.ne'
    rw [arterialPressure, hsq]
    calc
      32 * ((P.β / P.A₀) * (P.ρ * P.A₀ / (32 * P.β) * (u - v) ^ 2 - Real.sqrt P.A₀)) =
          P.ρ * (u - v) ^ 2 - 32 * P.β * Real.sqrt P.A₀ / P.A₀ := by field_simp
      _ = P.ρ * (u - v) ^ 2 - 32 * P.β * Real.sqrt P.A₀ / (Real.sqrt P.A₀ ^ 2) := by
          rw [hA₀_sq]
      _ = P.ρ * (u - v) ^ 2 - 32 * P.β / Real.sqrt P.A₀ := by field_simp
  have hA₀_ne := P.hA₀.ne'; have hβ_ne := P.hβ.ne'; have hAs_ne := P.hAs.ne'
  calc
    P.stenosisBoundaryG u v =
        32 * P.arterialPressure (P.invRiemannA u v) - P.d₁Coeff * (u - v) ^ 4 * (u + v) -
          4 * P.Ks * P.ρ * (u + v) ^ 2 * (P.d₂Coeff * (u - v) ^ 4 - 1) ^ 2 := by
      rw [stenosisBoundaryG, hpress]
    _ = 32 * P.physicalStenosisDropResidual (P.invRiemannA u v) (invRiemannV u v) := by
      rw [physicalStenosisDropResidual, invRiemannA, invRiemannV, d₁Coeff, d₂Coeff]
      field_simp; ring

theorem stenosisBoundaryG_riemann_eq_32_mul_physicalStenosisDropResidual
    (P : ArteryParams) {A : ℝ} (hA : 0 ≤ A) (V : ℝ) :
    P.stenosisBoundaryG (P.riemannU A V) (P.riemannV A V) =
      32 * P.physicalStenosisDropResidual A V := by
  rw [P.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann,
    P.invRiemannA_riemann hA, P.invRiemannV_riemann]

theorem stenosisBoundaryG_riemann_at_stenosisArea_eq (P : ArteryParams) (V : ℝ) :
    P.stenosisBoundaryG (P.riemannU P.As V) (P.riemannV P.As V) =
      32 * P.stenosisDropResidual P.As V := by
  rw [P.stenosisBoundaryG_riemann_eq_32_mul_physicalStenosisDropResidual P.hAs.le,
    P.stenosisDropResidual_at_stenosisArea_eq]

theorem stenosisBoundaryG_riemann_sub_32_mul_stenosisDropResidual
    (P : ArteryParams) {A : ℝ} (hA : 0 ≤ A) (V : ℝ) :
    P.stenosisBoundaryG (P.riemannU A V) (P.riemannV A V) - 32 * P.stenosisDropResidual A V =
      32 * V ^ 2 * P.Ks * (1 / P.ρ - P.ρ / 2) * (A / P.As - 1) ^ 2 := by
  rw [P.stenosisBoundaryG_riemann_eq_32_mul_physicalStenosisDropResidual hA,
    physicalStenosisDropResidual, stenosisDropResidual]
  ring

theorem stenosisBoundaryG_riemann_ne_32_mul_stenosisDropResidual
    (P : ArteryParams) {A V : ℝ} (hA : 0 ≤ A) (hAs_ne : A ≠ P.As) (hV : V ≠ 0)
    (hρ : P.ρ ≠ Real.sqrt 2) :
    P.stenosisBoundaryG (P.riemannU A V) (P.riemannV A V) ≠ 32 * P.stenosisDropResidual A V := by
  rw [← sub_ne_zero, P.stenosisBoundaryG_riemann_sub_32_mul_stenosisDropResidual hA]
  have hρ_diff : 1 / P.ρ - P.ρ / 2 ≠ 0 := fun h0 ↦ by
    have hρ_ne := P.hρ.ne'
    have hsq : P.ρ ^ 2 = 2 := by field_simp at h0; linarith
    exact hρ (by rw [← Real.sqrt_sq P.hρ.le, hsq])
  have hratio : A / P.As - 1 ≠ 0 := fun h1 ↦
    hAs_ne ((div_eq_one_iff_eq P.hAs.ne').mp (sub_eq_zero.mp h1))
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hV)) P.hKs.ne') hρ_diff)
    (pow_ne_zero 2 hratio)

/-- Riemann-coordinate inlet flow boundary condition. -/
def InletFlowRiemannBC (P : ArteryParams) (Q_in : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), P.inletFlowRiemann (u (0, t)) (v (0, t)) = Q_in t

/-- Riemann-coordinate stenotic outlet boundary condition (eq. (14)). -/
def StenosisOutletRiemannBC (P : ArteryParams) (u v : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), P.stenosisBoundaryG (u (P.L, t)) (v (P.L, t)) = 0

/-- Exact equivalence between the physical inlet flow BC (`InletFlowBC`) and its amended Riemann
formulation (`InletFlowRiemannBC`) for $A(0, t) \ge 0$. -/
theorem inletFlowBC_iff_riemann (P : ArteryParams) (Q_in : ℝ → ℝ) (A V : ℝ × ℝ → ℝ)
    (hA : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ A (0, t)) :
    InletFlowBC Q_in A V ↔
      P.InletFlowRiemannBC Q_in (fun q ↦ P.riemannU (A q) (V q))
        (fun q ↦ P.riemannV (A q) (V q)) :=
  forall₂_congr fun t ht ↦ by rw [P.inletFlowRiemann_riemann (hA t ht)]

/-- Dual inverse-Riemann equivalence between `InletFlowRiemannBC` and `InletFlowBC`. -/
theorem inletFlowRiemannBC_iff_invRiemann (P : ArteryParams) (Q_in : ℝ → ℝ)
    (u v : ℝ × ℝ → ℝ) :
    P.InletFlowRiemannBC Q_in u v ↔
      InletFlowBC Q_in (fun q ↦ P.invRiemannA (u q) (v q))
        (fun q ↦ invRiemannV (u q) (v q)) :=
  forall₂_congr fun _ _ ↦ by rw [P.inletFlowRiemann_eq_mul_invRiemann]

/-- Exact equivalence between the physical Seeley–Young outlet stenosis BC
(`PhysicalStenosisOutletBC`) and the Riemann boundary condition $G(u(L, t), v(L, t)) = 0$
(`StenosisOutletRiemannBC`) for $A(L, t) \ge 0$. -/
theorem physicalStenosisOutletBC_iff_stenosisBoundaryG (P : ArteryParams) (A V : ℝ × ℝ → ℝ)
    (hA : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ A (P.L, t)) :
    P.PhysicalStenosisOutletBC A V ↔
      P.StenosisOutletRiemannBC (fun q ↦ P.riemannU (A q) (V q))
        (fun q ↦ P.riemannV (A q) (V q)) :=
  forall₂_congr fun t ht ↦ by
    rw [P.stenosisBoundaryG_riemann_eq_32_mul_physicalStenosisDropResidual (hA t ht)]
    exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num)⟩

/-- Dual inverse-Riemann equivalence between `StenosisOutletRiemannBC` and
`PhysicalStenosisOutletBC`. -/
theorem stenosisOutletRiemannBC_iff_invRiemann (P : ArteryParams) (u v : ℝ × ℝ → ℝ) :
    P.StenosisOutletRiemannBC u v ↔
      P.PhysicalStenosisOutletBC (fun q ↦ P.invRiemannA (u q) (v q))
        (fun q ↦ invRiemannV (u q) (v q)) :=
  forall₂_congr fun _ _ ↦ by
    rw [P.stenosisBoundaryG_eq_32_mul_physicalStenosisDropResidual_invRiemann]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (by norm_num), fun h ↦ by rw [h, mul_zero]⟩

/-! ### 5. Conservative `(A, Q)` Formulation and Finite-Volume Discretization -/

/-- Conservative flux vector $F(A, Q) = [Q,\; Q^2 / A + (\beta / (3 \rho A_0)) A^{3/2}]^\top$. -/
noncomputable def conservativeFlux (P : ArteryParams) (A Q : ℝ) : Fin 2 → ℝ :=
  ![Q, Q ^ 2 / A + (P.β / (3 * P.ρ * P.A₀)) * A ^ ((3 : ℝ) / 2)]
theorem conservativeFlux_def (P : ArteryParams) (A Q : ℝ) :
    P.conservativeFlux A Q =
      ![Q, Q ^ 2 / A + (P.β / (3 * P.ρ * P.A₀)) * A ^ ((3 : ℝ) / 2)] := by rfl
@[simp, grind =]
theorem conservativeFlux_zero (P : ArteryParams) (A Q : ℝ) : P.conservativeFlux A Q 0 = Q := by rfl
@[simp, grind =]
theorem conservativeFlux_one (P : ArteryParams) (A Q : ℝ) :
    P.conservativeFlux A Q 1 = Q ^ 2 / A + (P.β / (3 * P.ρ * P.A₀)) * A ^ ((3 : ℝ) / 2) := by rfl

/-- Viscous friction source vector $S(A, Q) = [0,\; K_r (Q / A)]^\top$. -/
noncomputable def conservativeSource (P : ArteryParams) (A Q : ℝ) : Fin 2 → ℝ :=
  ![0, P.Kr * (Q / A)]
theorem conservativeSource_def (P : ArteryParams) (A Q : ℝ) :
    P.conservativeSource A Q = ![0, P.Kr * (Q / A)] := by rfl
@[simp, grind =]
theorem conservativeSource_zero (P : ArteryParams) (A Q : ℝ) :
    P.conservativeSource A Q 0 = 0 := by rfl
@[simp, grind =]
theorem conservativeSource_one (P : ArteryParams) (A Q : ℝ) :
    P.conservativeSource A Q 1 = P.Kr * (Q / A) := by rfl

/-- Classical $C^1$ solution predicate for the conservative `(A, Q)` cardiovascular PDE. -/
def IsConservativeBloodFlowSol (P : ArteryParams) (A Q : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 A (spaceTimeDomain P.L) ∧
    ContDiffOn ℝ 1 Q (spaceTimeDomain P.L) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t)) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      partialT A x t + partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q q) 0) x t +
        P.conservativeSource (A (x, t)) (Q (x, t)) 0 = 0) ∧
    (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
      partialT Q x t + partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q q) 1) x t +
        P.conservativeSource (A (x, t)) (Q (x, t)) 1 = 0)
theorem isConservativeBloodFlowSol_def (P : ArteryParams) (A Q : ℝ × ℝ → ℝ) :
    P.IsConservativeBloodFlowSol A Q ↔
      ContDiffOn ℝ 1 A (spaceTimeDomain P.L) ∧
        ContDiffOn ℝ 1 Q (spaceTimeDomain P.L) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t)) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT A x t + partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q q) 0) x t +
            P.conservativeSource (A (x, t)) (Q (x, t)) 0 = 0) ∧
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT Q x t + partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q q) 1) x t +
            P.conservativeSource (A (x, t)) (Q (x, t)) 1 = 0) := by rfl

private lemma isConservativeBloodFlowSol_congr_of_eq (P : ArteryParams) {A Q₁ Q₂ : ℝ × ℝ → ℝ}
    (hQ : ∀ q ∈ spaceTimeDomain P.L, Q₁ q = Q₂ q)
    (h : P.IsConservativeBloodFlowSol A Q₁) : P.IsConservativeBloodFlowSol A Q₂ := by
  rcases h with ⟨hA_cd, hQ_cd, hA_pos, hpde0, hpde1⟩
  refine ⟨hA_cd, hQ_cd.congr fun q hq ↦ (hQ q hq).symm, hA_pos,
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
  · have hx0 : partialX P.L Q₁ x t = partialX P.L Q₂ x t :=
      derivWithin_congr (fun y hy ↦ hQ (y, t) ⟨hy, ht⟩) (hQ (x, t) ⟨hx, ht⟩)
    simpa [conservativeFlux_zero, conservativeSource_zero, ← hx0] using hpde0 x hx t ht
  · have hF : ∀ y ∈ Set.Icc 0 P.L,
        P.conservativeFlux (A (y, t)) (Q₁ (y, t)) 1 = P.conservativeFlux (A (y, t)) (Q₂ (y, t)) 1 :=
      fun y hy ↦ by rw [hQ (y, t) ⟨hy, ht⟩]
    have hqt : partialT Q₂ x t = partialT Q₁ x t :=
      derivWithin_congr (fun s hs ↦ (hQ (x, s) ⟨hx, hs⟩).symm) (hQ (x, t) ⟨hx, ht⟩).symm
    have hfx : partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q₂ q) 1) x t =
        partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q₁ q) 1) x t :=
      derivWithin_congr (fun y hy ↦ (hF y hy).symm) (hF x hx).symm
    rw [hqt, hfx, ← hQ (x, t) ⟨hx, ht⟩]
    exact hpde1 x hx t ht

private lemma hasDerivAt_elasticFluxTerm (P : ArteryParams) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun z ↦ (P.β / (3 * P.ρ * P.A₀)) * z ^ ((3 : ℝ) / 2))
      ((P.β / (2 * P.ρ * P.A₀)) * Real.sqrt a) a := by
  refine ((Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl ha.ne')).const_mul
    (P.β / (3 * P.ρ * P.A₀))).congr_deriv ?_
  rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring

/-- Exact equivalence between the nonconservative `(A, V)` cardiovascular blood-flow PDE and the
conservative `(A, Q)` formulation under $Q = A V$. -/
theorem isNonlinearBloodFlowSol_iff_isConservativeBloodFlowSol (P : ArteryParams)
    (A V : ℝ × ℝ → ℝ) :
    P.IsNonlinearBloodFlowSol A V ↔
      P.IsConservativeBloodFlowSol A (fun q ↦ A q * V q) := by
  let Q : ℝ × ℝ → ℝ := fun q ↦ A q * V q
  have hmom_ident :
      ContDiffOn ℝ 1 A (spaceTimeDomain P.L) → ContDiffOn ℝ 1 V (spaceTimeDomain P.L) →
        (∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0, 0 < A (x, t)) →
        ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
          partialT Q x t + partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q q) 1) x t +
            P.conservativeSource (A (x, t)) (Q (x, t)) 1 =
          V (x, t) * (partialT A x t + V (x, t) * partialX P.L A x t +
              A (x, t) * partialX P.L V x t) +
            A (x, t) * (partialT V x t + V (x, t) * partialX P.L V x t +
              (1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t +
              P.Kr * (V (x, t) / A (x, t))) := by
    intro hA_cd hV_cd hA_pos x hx t ht
    have ha := hA_pos x hx t ht
    have hQt := partialT_mul hA_cd hV_cd hx ht
    have hAx := hasDerivWithinAt_partialX_of_contDiffOn hA_cd hx ht
    have hVx := hasDerivWithinAt_partialX_of_contDiffOn hV_cd hx ht
    have hV2 : HasDerivWithinAt (fun y ↦ V (y, t) ^ 2) (2 * V (x, t) * partialX P.L V x t)
        (Set.Icc 0 P.L) x := by
      simpa [Function.comp_def, pow_one] using
        (hasDerivAt_pow 2 (V (x, t))).comp_hasDerivWithinAt x hVx
    have helast := (P.hasDerivAt_elasticFluxTerm ha).comp_hasDerivWithinAt x hAx
    have hF1_congr : ∀ y ∈ Set.Icc 0 P.L,
        P.conservativeFlux (A (y, t)) (Q (y, t)) 1 =
          A (y, t) * V (y, t) ^ 2 + (P.β / (3 * P.ρ * P.A₀)) * A (y, t) ^ ((3 : ℝ) / 2) := by
      intro y hy
      have hay := (hA_pos y hy t ht).ne'
      simp only [conservativeFlux_one, Q]; field_simp
    have hF1_deriv : partialX P.L (fun q ↦ P.conservativeFlux (A q) (Q q) 1) x t =
        (partialX P.L A x t * V (x, t) ^ 2 + A (x, t) * (2 * V (x, t) * partialX P.L V x t)) +
          ((P.β / (2 * P.ρ * P.A₀)) * Real.sqrt (A (x, t))) * partialX P.L A x t :=
      (((hAx.mul hV2).add helast).congr hF1_congr (hF1_congr x hx)).derivWithin
        (uniqueDiffOn_Icc P.hL x hx)
    have hPx : partialX P.L (fun q ↦ P.arterialPressure (A q)) x t =
        (P.β / (2 * P.A₀ * Real.sqrt (A (x, t)))) * partialX P.L A x t := by
      simpa [partialX, Function.comp_def] using
        ((P.hasDerivAt_arterialPressure ha).comp_hasDerivWithinAt x hAx).derivWithin
          (uniqueDiffOn_Icc P.hL x hx)
    have hAPx : A (x, t) * ((1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t) =
        ((P.β / (2 * P.ρ * P.A₀)) * Real.sqrt (A (x, t))) * partialX P.L A x t := by
      rw [hPx]
      have hsq : Real.sqrt (A (x, t)) ^ 2 = A (x, t) := Real.sq_sqrt ha.le
      have hsq_ne := (Real.sqrt_pos.mpr ha).ne'
      have hρ_ne := P.hρ.ne'; have hA₀_ne := P.hA₀.ne'
      field_simp
      linear_combination -P.β * partialX P.L A x t * hsq
    have hKr_eq : P.Kr * (Q (x, t) / A (x, t)) = A (x, t) * (P.Kr * (V (x, t) / A (x, t))) := by
      have ha_ne := ha.ne'; simp only [Q]; field_simp
    rw [hQt, hF1_deriv, conservativeSource_one, hKr_eq]
    linear_combination -hAPx
  constructor
  · rintro ⟨hA_cd, hV_cd, hA_pos, hpdeA, hpdeV⟩
    refine ⟨hA_cd, hA_cd.mul hV_cd, hA_pos, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · simp only [conservativeFlux_zero, conservativeSource_zero, add_zero]
      rw [partialX_mul P.hL hA_cd hV_cd hx ht, hpdeA x hx t ht]; ring
    · rw [hmom_ident hA_cd hV_cd hA_pos x hx t ht, hpdeA x hx t ht, hpdeV x hx t ht]; ring
  · rintro ⟨hA_cd, hQ_cd, hA_pos, hpde0, hpde1⟩
    have hV_cd : ContDiffOn ℝ 1 V (spaceTimeDomain P.L) :=
      (hQ_cd.div hA_cd fun q hq ↦ (hA_pos q.1 hq.1 q.2 hq.2).ne').congr fun q hq ↦
        (mul_div_cancel_left₀ _ (hA_pos q.1 hq.1 q.2 hq.2).ne').symm
    have hpdeA : ∀ x ∈ Set.Icc 0 P.L, ∀ t ∈ Set.Ici 0,
        partialT A x t = -V (x, t) * partialX P.L A x t - A (x, t) * partialX P.L V x t := by
      intro x hx t ht
      have h0 := hpde0 x hx t ht
      simp only [conservativeFlux_zero, conservativeSource_zero, add_zero] at h0
      rw [partialX_mul P.hL hA_cd hV_cd hx ht] at h0; linarith
    refine ⟨hA_cd, hV_cd, hA_pos, hpdeA, fun x hx t ht ↦ ?_⟩
    have h1 := hpde1 x hx t ht
    rw [hmom_ident hA_cd hV_cd hA_pos x hx t ht, hpdeA x hx t ht] at h1
    have hmul : A (x, t) * (partialT V x t + V (x, t) * partialX P.L V x t +
        (1 / P.ρ) * partialX P.L (fun q ↦ P.arterialPressure (A q)) x t +
        P.Kr * (V (x, t) / A (x, t))) = 0 := by linarith
    linarith [mul_eq_zero.mp hmul |>.resolve_left (hA_pos x hx t ht).ne']

/-- Dual conservative-to-nonconservative equivalence under $V = Q / A$. -/
theorem isConservativeBloodFlowSol_iff_isNonlinearBloodFlowSol (P : ArteryParams)
    (A Q : ℝ × ℝ → ℝ) :
    P.IsConservativeBloodFlowSol A Q ↔
      P.IsNonlinearBloodFlowSol A (fun q ↦ Q q / A q) := by
  rw [P.isNonlinearBloodFlowSol_iff_isConservativeBloodFlowSol]
  exact ⟨fun h ↦ P.isConservativeBloodFlowSol_congr_of_eq
      (fun q hq ↦ (mul_div_cancel₀ _ (h.2.2.1 q.1 hq.1 q.2 hq.2).ne').symm) h,
    fun h ↦ P.isConservativeBloodFlowSol_congr_of_eq
      (fun q hq ↦ mul_div_cancel₀ _ (h.2.2.1 q.1 hq.1 q.2 hq.2).ne') h⟩

/-- HLL approximate Riemann interface flux for the conservative `(A, Q)` blood-flow PDE. -/
noncomputable def bloodFlowHLLFlux (P : ArteryParams) (sL sR : ℝ) (uL uR : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  NumericalAnalysis.FiniteVolume.hllFlux sL sR uL uR
    (P.conservativeFlux (uL 0) (uL 1)) (P.conservativeFlux (uR 0) (uR 1))
theorem bloodFlowHLLFlux_def (P : ArteryParams) (sL sR : ℝ) (uL uR : Fin 2 → ℝ) :
    P.bloodFlowHLLFlux sL sR uL uR =
      NumericalAnalysis.FiniteVolume.hllFlux sL sR uL uR
        (P.conservativeFlux (uL 0) (uL 1)) (P.conservativeFlux (uR 0) (uR 1)) := by rfl

theorem bloodFlowHLLFlux_self_of_lt (P : ArteryParams) {sL sR : ℝ} (hs : sL < sR)
    (u : Fin 2 → ℝ) :
    P.bloodFlowHLLFlux sL sR u u = P.conservativeFlux (u 0) (u 1) :=
  NumericalAnalysis.FiniteVolume.hllFlux_self hs u (P.conservativeFlux (u 0) (u 1))

theorem bloodFlowHLLFlux_self (P : ArteryParams) {sL sR : ℝ} (hsL : sL < 0) (hsR : 0 < sR)
    (u : Fin 2 → ℝ) :
    P.bloodFlowHLLFlux sL sR u u = P.conservativeFlux (u 0) (u 1) :=
  P.bloodFlowHLLFlux_self_of_lt (hsL.trans hsR) u

/-- Left HLL speed $S_L = \min(\lambda_2(U_L), \lambda_2(U_R))$ (Sec. III, line 286). -/
noncomputable def bloodFlowWaveSpeedLeft (P : ArteryParams) (uL uR : Fin 2 → ℝ) : ℝ :=
  min (P.charSpeed₂ (uL 0) (uL 1 / uL 0)) (P.charSpeed₂ (uR 0) (uR 1 / uR 0))

/-- Right HLL speed $S_R = \max(\lambda_1(U_L), \lambda_1(U_R))$ (Sec. III, line 286). -/
noncomputable def bloodFlowWaveSpeedRight (P : ArteryParams) (uL uR : Fin 2 → ℝ) : ℝ :=
  max (P.charSpeed₁ (uL 0) (uL 1 / uL 0)) (P.charSpeed₁ (uR 0) (uR 1 / uR 0))

theorem bloodFlowWaveSpeedLeft_neg_and_pos_right (P : ArteryParams) {uL uR : Fin 2 → ℝ}
    (hL : (uL 0, uL 1 / uL 0) ∈ P.subcriticalDomain)
    (hR : (uR 0, uR 1 / uR 0) ∈ P.subcriticalDomain) :
    P.bloodFlowWaveSpeedLeft uL uR < 0 ∧ 0 < P.bloodFlowWaveSpeedRight uL uR := by
  rcases P.charSpeed₂_lt_zero_and_zero_lt_charSpeed₁ hL with ⟨hL2, hL1⟩
  rcases P.charSpeed₂_lt_zero_and_zero_lt_charSpeed₁ hR with ⟨_, _⟩
  exact ⟨min_lt_iff.mpr (Or.inl hL2), lt_max_of_lt_left hL1⟩

/-- Semi-implicit (SI) single-cell finite-volume time step for the `(A, Q)` blood-flow PDE. -/
noncomputable def semiImplicitStep (P : ArteryParams) (dt dx : ℝ)
    (F_left F_right u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let A_next := u 0 - (dt / dx) * (F_right 0 - F_left 0)
  let Q_star := u 1 - (dt / dx) * (F_right 1 - F_left 1)
  ![A_next, Q_star / (1 + dt * P.Kr / A_next)]
theorem semiImplicitStep_def (P : ArteryParams) (dt dx : ℝ) (F_left F_right u : Fin 2 → ℝ) :
    P.semiImplicitStep dt dx F_left F_right u =
      ![u 0 - (dt / dx) * (F_right 0 - F_left 0),
        (u 1 - (dt / dx) * (F_right 1 - F_left 1)) /
          (1 + dt * P.Kr / (u 0 - (dt / dx) * (F_right 0 - F_left 0)))] := by rfl

theorem semiImplicitStep_balance (P : ArteryParams) {dt dx : ℝ} (hdt : 0 < dt) (hdx : dx ≠ 0)
    (F_left F_right u : Fin 2 → ℝ)
    (hA_next : 0 < (P.semiImplicitStep dt dx F_left F_right u) 0) :
    ((P.semiImplicitStep dt dx F_left F_right u) 0 - u 0) / dt +
        (F_right 0 - F_left 0) / dx = 0 ∧
      ((P.semiImplicitStep dt dx F_left F_right u) 1 - u 1) / dt +
        (F_right 1 - F_left 1) / dx +
        P.Kr * ((P.semiImplicitStep dt dx F_left F_right u) 1 /
          (P.semiImplicitStep dt dx F_left F_right u) 0) = 0 := by
  set A_next : ℝ := u 0 - (dt / dx) * (F_right 0 - F_left 0)
  have hA_pos : 0 < A_next := hA_next
  have hdt_Kr : 0 < dt * P.Kr := mul_pos hdt P.hKr
  have hdiv_pos : 0 < dt * P.Kr / A_next := div_pos hdt_Kr hA_pos
  have hdt_ne := hdt.ne'; have hA_ne := hA_pos.ne'
  have hden_ne : 1 + dt * P.Kr / A_next ≠ 0 := by linarith
  have hsum_ne : A_next + dt * P.Kr ≠ 0 := by linarith
  have hsum_ne' : dt * P.Kr + A_next ≠ 0 := by linarith
  simp only [semiImplicitStep_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    show u 0 - dt / dx * (F_right 0 - F_left 0) = A_next from rfl]
  constructor
  · rw [show A_next = u 0 - (dt / dx) * (F_right 0 - F_left 0) from rfl]; field_simp; ring
  · field_simp; ring

/-- Unconditional semi-implicit viscous friction damping: $|Q^{n+1}| < |Q^*|$. -/
theorem abs_semiImplicitStep_discharge_lt (P : ArteryParams) {dt : ℝ} (hdt : 0 < dt) (dx : ℝ)
    (F_left F_right u : Fin 2 → ℝ)
    (hA_next : 0 < (P.semiImplicitStep dt dx F_left F_right u) 0)
    (hQ_star : u 1 - (dt / dx) * (F_right 1 - F_left 1) ≠ 0) :
    |(P.semiImplicitStep dt dx F_left F_right u) 1| <
      |u 1 - (dt / dx) * (F_right 1 - F_left 1)| := by
  set A_next : ℝ := u 0 - (dt / dx) * (F_right 0 - F_left 0)
  have hden : 1 < 1 + dt * P.Kr / A_next :=
    lt_add_of_pos_right 1 (div_pos (mul_pos hdt P.hKr) hA_next)
  simp only [semiImplicitStep_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    show u 0 - dt / dx * (F_right 0 - F_left 0) = A_next from rfl]
  rw [abs_div, abs_of_pos (zero_lt_one.trans hden)]
  exact div_lt_self (abs_pos.mpr hQ_star) hden

/-- Global `N`-cell mesh update operator applying `semiImplicitStep` on each cell `i : Fin N`. -/
noncomputable def semiImplicitMeshStep (P : ArteryParams) {N : ℕ} (dt dx : ℝ)
    (F_iface : Fin (N + 1) → Fin 2 → ℝ) (u : Fin N → Fin 2 → ℝ) (i : Fin N) : Fin 2 → ℝ :=
  P.semiImplicitStep dt dx (F_iface i.castSucc) (F_iface i.succ) (u i)
theorem semiImplicitMeshStep_def (P : ArteryParams) {N : ℕ} (dt dx : ℝ)
    (F_iface : Fin (N + 1) → Fin 2 → ℝ) (u : Fin N → Fin 2 → ℝ) (i : Fin N) :
    P.semiImplicitMeshStep dt dx F_iface u i =
      P.semiImplicitStep dt dx (F_iface i.castSucc) (F_iface i.succ) (u i) := by rfl

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, (g i.succ - g i.castSucc) = g (Fin.last N) - g 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j ↦ g j.castSucc)
    simp only [Fin.castSucc_zero] at hprev; simp_rw [← Fin.succ_castSucc] at hprev
    rw [hprev, Fin.succ_last]; ring

/-- Exact discrete mass conservation across an `N`-cell arterial mesh. -/
theorem sum_semiImplicitMeshStep_area (P : ArteryParams) {N : ℕ} (dt dx : ℝ)
    (F_iface : Fin (N + 1) → Fin 2 → ℝ) (u : Fin N → Fin 2 → ℝ) :
    ∑ i : Fin N, (P.semiImplicitMeshStep dt dx F_iface u i) 0 =
      (∑ i : Fin N, (u i) 0) - (dt / dx) * (F_iface (Fin.last N) 0 - F_iface 0 0) := by
  have hcell : ∀ i : Fin N, (P.semiImplicitMeshStep dt dx F_iface u i) 0 =
      (u i) 0 - (dt / dx) * (F_iface i.succ 0 - F_iface i.castSucc 0) :=
    fun _ ↦ by simp [semiImplicitMeshStep_def, semiImplicitStep_def]
  simp only [hcell, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fin_succ_sub_castSucc (fun j ↦ F_iface j 0)]

end ArteryParams

/-- Smooth harmonic-mean Van Leer slope limiter: returns $0$ when $a b \le 0$, and
$2 a b / (a + b)$ when $a$ and $b$ share strict sign ($a b > 0 \implies a + b \ne 0$). -/
noncomputable def vanLeerLimiter (a b : ℝ) : ℝ :=
  if a * b ≤ 0 then 0 else 2 * a * b / (a + b)
theorem vanLeerLimiter_def (a b : ℝ) :
    vanLeerLimiter a b = if a * b ≤ 0 then 0 else 2 * a * b / (a + b) := by rfl
theorem vanLeerLimiter_comm (a b : ℝ) : vanLeerLimiter a b = vanLeerLimiter b a := by
  unfold vanLeerLimiter; rw [mul_comm a b, add_comm a b, mul_right_comm 2 b a]
@[simp, grind =] theorem vanLeerLimiter_self (a : ℝ) : vanLeerLimiter a a = a := by
  unfold vanLeerLimiter; split_ifs with h
  · exact (mul_self_eq_zero.mp (le_antisymm h (mul_self_nonneg a))).symm
  · have ha : a ≠ 0 := fun h0 ↦ h (by simp [h0]); field_simp; ring
theorem vanLeerLimiter_eq_zero_of_mul_nonpos {a b : ℝ} (h : a * b ≤ 0) :
    vanLeerLimiter a b = 0 := by simp [vanLeerLimiter, h]
@[simp, grind =] theorem vanLeerLimiter_zero_left (b : ℝ) : vanLeerLimiter 0 b = 0 := by
  simp [vanLeerLimiter]
@[simp, grind =] theorem vanLeerLimiter_zero_right (a : ℝ) : vanLeerLimiter a 0 = 0 := by
  simp [vanLeerLimiter]
theorem vanLeerLimiter_neg (a b : ℝ) : vanLeerLimiter (-a) (-b) = -vanLeerLimiter a b := by
  unfold vanLeerLimiter; rw [neg_mul_neg]; split_ifs with h
  · simp
  · rw [show 2 * -a * -b = 2 * a * b by ring, show -a + -b = -(a + b) by ring, div_neg]
theorem vanLeerLimiter_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < vanLeerLimiter a b := by
  unfold vanLeerLimiter; split_ifs; · { linarith [mul_pos ha hb] }; · positivity
theorem vanLeerLimiter_nonneg_of_nonneg {a b : ℝ} (ha : 0 ≤ a) : 0 ≤ vanLeerLimiter a b := by
  unfold vanLeerLimiter; split_ifs with h
  · exact le_rfl
  · have hb_pos : 0 < b := pos_of_mul_pos_right (not_le.mp h) ha; positivity
theorem vanLeerLimiter_nonpos_of_nonpos {a b : ℝ} (ha : a ≤ 0) : vanLeerLimiter a b ≤ 0 := by
  have h := vanLeerLimiter_nonneg_of_nonneg (b := -b) (neg_nonneg.mpr ha)
  rw [vanLeerLimiter_neg] at h; linarith

/-- Sweby second-order TVD range bound: $|\phi_{\mathrm{VL}}(a, b)| \le 2 \min(|a|, |b|)$. -/
theorem abs_vanLeerLimiter_le_two_mul_min (a b : ℝ) :
    |vanLeerLimiter a b| ≤ 2 * min |a| |b| := by
  unfold vanLeerLimiter; split_ifs with h
  · rw [abs_zero]; exact mul_nonneg zero_le_two (le_min (abs_nonneg a) (abs_nonneg b))
  · have hab : 0 < a * b := not_le.mp h
    have hsum_abs : |a + b| = |a| + |b| := by
      rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos (add_pos ha hb), abs_of_pos ha, abs_of_pos hb]
      · rw [abs_of_neg (add_neg ha hb), abs_of_neg ha, abs_of_neg hb]; ring
    have hsum_pos : 0 < |a| + |b| :=
      add_pos_of_pos_of_nonneg (abs_pos.mpr (left_ne_zero_of_mul hab.ne')) (abs_nonneg b)
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hsum_abs,
      mul_min_of_nonneg _ _ zero_le_two]
    refine le_min ((div_le_iff₀ hsum_pos).mpr ?_) ((div_le_iff₀ hsum_pos).mpr ?_) <;>
      nlinarith [abs_nonneg a, abs_nonneg b]

end Papers.arxiv_2408_01058
