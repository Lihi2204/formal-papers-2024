module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soonpil Kang, James F. Kelly, Anthony P.
   Austin, Francis X. Giraldo, "Multiscale Modeling Framework using Element-based Galerkin
   Methods for Moist Atmospheric Limited-Area Simulations", arXiv:2407.05927 (v1),
   https://arxiv.org/abs/2407.05927v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Papers.arxiv_2407_05927.GoverningEquations
public import Papers.arxiv_2407_05927.SpectralElement

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Multiscale Coupling, IMEX Time Integration, and Nonconforming Column Feedback

Formalizes the multiscale modeling framework (MMF) coupling between the large-scale process (LSP)
and small-scale process (SSP) models, periodic horizontal averaging, selective variable coupling,
implicit-explicit (IMEX) temporal discretization, staggered sub-stepping, spectral-element
coupling assembly, nonconforming vertical grid coupling, and the exact coupling-vanishing analysis
under standard Lean axioms.

## Main declarations

- **Periodic horizontal averaging and scale coupling**:
  `horizAvg`, `horizAvg_eq_integral`, `horizAvg_const`, `horizAvg_periodic_shift`,
  `horizAvg_deriv_eq_zero_of_periodic`, `IsHorizIntegrableState`, `horizAvgState`,
  `IsColumnCoupled`, and `IsMMFCoupled`.
- **Selective variable coupling and continuous coupled MMF system**:
  `horizVelProj`, `coupledStateProj`, `lspCoupledTendencyOp`, `sspCoupledTendencyOp`,
  `IsContinuousMMFEvolution`, `isContinuousMMFEvolution_advectedThermal`, and
  `semiDiscreteTendency_dssAssemble_coupled`.
- **IMEX temporal discretization, Grabowski tendency identity, and staggered sub-stepping**:
  `imexTendencyOp`, `mmfForcing`, `mmfFeedback`, `IsLSPIMEXStep`, `IsSSPSubstepChain`,
  `mmfFeedback_eq_imexTendencyOp`, `ars111_odeStageOut_iff_imexStep`,
  `imexTableau_mmfFeedback_eq`, `ars222Tableau_mmfFeedback_eq`, `sspSubstepChain_final_eq`,
  `horizAvgState_sspStep_eq`, and `isColumnCoupled_next_iff`.
- **Nonconforming vertical grid MMF coupling**:
  `mixedGramL2S_eq_colocated_quad`, `mixedGramS2L_eq_colocated_quad`, `projS2LMoistState`,
  `projL2SMoistState`, `nonconformingColumnAvgS2L`, and `nonconforming_mmf_roundtrip_coupling`.
- **Coupling-vanishing analysis and PDE counterexample**:
  `mmfForcing_eq_zero_iff`, `mmfFeedback_eq_zero_iff_of_coupled`, `advectedThermalLSP`,
  `advectedThermalSSPSub`, `isMoistEvolution_advectedThermalLSP`, and
  `exists_coupled_moistPDE_trajectory_feedback_ne_zero`.

## Source correspondence

Formalizes compiled sections of `arXiv:2407.05927v1`:

- `sections/MMF.tex`:
  `\label{sec:mmf}`, horizontal average over `[-L_x/2, L_x/2]`, IMEX operator
  `\mathcal{S}_\delta`, selective variable coupling, and
  `\label{algorithm:time_loop}`.
- `sections/EBG.tex` (line 40):
  semi-discrete spectral-element tendency augmented with `\mathbf{F}` or `\mathbf{f}`.
- `sections/Nonconforming_Grids.tex` and
  `sections/Squall_Line.tex` (line 178):
  co-located quadrature evaluation of mixed Gram matrices and nonconforming vertical MMF coupling.

## Formalization Notes

In `sections/MMF.tex` (line 56, `arXiv:2407.05927v1`), the prose
remarks that both `\eqref{eq:forcing}` and `\eqref{eq:feedback}` vanish if the coupling condition
`\eqref{eq:coupling_condition}` is satisfied at each time step. Because `\eqref{eq:feedback}`
compares `\mathbf{Q}^{n+1}` against `\langle \mathbf{q}^n \rangle` across staggered time levels,
`\eqref{eq:forcing}` vanishes unconditionally under `\mathbf{Q}^n = \langle \mathbf{q}^n \rangle`,
whereas `\eqref{eq:feedback}` equals `\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1})` and
vanishes if and only if `\mathbf{Q}^{n+1} = \mathbf{Q}^n`. Both the sharp characterization
(`mmfFeedback_eq_zero_iff_of_coupled`) and a smooth moist Navier–Stokes counterexample on
`squallDomain` (`exists_coupled_moistPDE_trajectory_feedback_ne_zero`) are proved here; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Matrix Polynomial Set TopologicalSpace
open scoped BigOperators InnerProductSpace Polynomial

namespace Papers.arxiv_2407_05927

/-! ### 1. Periodic Horizontal Averaging and Scale Coupling -/

/-- Horizontal interval-average operator
$\langle f \rangle = \frac{1}{L_x} \int_{-L_x/2}^{L_x/2} f(\xi)\,\mathrm{d}\xi$ over an SSP domain
of horizontal length $L_x$. -/
def horizAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx : ℝ) (f : ℝ → E) : E :=
  ⨍ ξ in (-Lx / 2)..(Lx / 2), f ξ

theorem horizAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx : ℝ) (f : ℝ → E) :
    horizAvg Lx f = ⨍ ξ in (-Lx / 2)..(Lx / 2), f ξ := by rfl

/-- Integral scaling representation of `horizAvg` over `[-L_x / 2, L_x / 2]`. -/
theorem horizAvg_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx : ℝ) (f : ℝ → E) :
    horizAvg Lx f = (1 / Lx) • ∫ ξ in (-Lx / 2)..(Lx / 2), f ξ := by
  rw [horizAvg_def, interval_average_eq, show Lx / 2 - -Lx / 2 = Lx by ring, one_div]

@[simp, grind =]
theorem horizAvg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx : ℝ) : horizAvg Lx (0 : ℝ → E) = 0 := by simp [horizAvg_eq_integral]

/-- For $L_x > 0$, `horizAvg` reproduces every horizontally uniform vector $c \in E$. -/
@[simp]
theorem horizAvg_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Lx : ℝ} (hLx : 0 < Lx) (c : E) : horizAvg Lx (fun _ ↦ c) = c := by
  rw [horizAvg_eq_integral, intervalIntegral.integral_const, smul_smul]
  have hlen : Lx / 2 - -Lx / 2 = Lx := by ring
  rw [hlen, one_div_mul_cancel hLx.ne', one_smul]

/-- Idempotence of horizontal averaging on `[-L_x / 2, L_x / 2]` for $L_x > 0$. -/
theorem horizAvg_idempotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Lx : ℝ} (hLx : 0 < Lx) (f : ℝ → E) :
    horizAvg Lx (fun _ ↦ horizAvg Lx f) = horizAvg Lx f :=
  horizAvg_const hLx (horizAvg Lx f)

theorem horizAvg_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx : ℝ) {f g : ℝ → E}
    (hf : IntervalIntegrable f volume (-Lx / 2) (Lx / 2))
    (hg : IntervalIntegrable g volume (-Lx / 2) (Lx / 2)) :
    horizAvg Lx (fun ξ ↦ f ξ + g ξ) = horizAvg Lx f + horizAvg Lx g := by
  rw [horizAvg_eq_integral, intervalIntegral.integral_add hf hg, smul_add,
    ← horizAvg_eq_integral, ← horizAvg_eq_integral]

theorem horizAvg_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx : ℝ) {f g : ℝ → E}
    (hf : IntervalIntegrable f volume (-Lx / 2) (Lx / 2))
    (hg : IntervalIntegrable g volume (-Lx / 2) (Lx / 2)) :
    horizAvg Lx (fun ξ ↦ f ξ - g ξ) = horizAvg Lx f - horizAvg Lx g := by
  rw [horizAvg_eq_integral, intervalIntegral.integral_sub hf hg, smul_sub,
    ← horizAvg_eq_integral, ← horizAvg_eq_integral]

theorem horizAvg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Lx c : ℝ) (f : ℝ → E) :
    horizAvg Lx (fun ξ ↦ c • f ξ) = c • horizAvg Lx f := by
  rw [horizAvg_eq_integral, intervalIntegral.integral_smul, smul_comm, ← horizAvg_eq_integral]

theorem horizAvg_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (Lx : ℝ) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-Lx / 2) (Lx / 2)) :
    horizAvg Lx (fun ξ ↦ ∑ i ∈ s, f i ξ) = ∑ i ∈ s, horizAvg Lx (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [horizAvg_eq_integral]
  | insert a s ha ih =>
    have ha_int : IntervalIntegrable (f a) volume (-Lx / 2) (Lx / 2) :=
      hf a (Finset.mem_insert_self a s)
    have hs_int : IntervalIntegrable (fun ξ ↦ ∑ i ∈ s, f i ξ) volume (-Lx / 2) (Lx / 2) := by
      have hfn : (fun ξ ↦ ∑ i ∈ s, f i ξ) = ∑ i ∈ s, f i := by ext ξ; simp [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [horizAvg_add Lx ha_int hs_int, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Translation invariance of `horizAvg` for any horizontally `L_x`-periodic scalar profile. -/
theorem horizAvg_periodic_shift {Lx : ℝ} {f : ℝ → ℝ} (hper : Function.Periodic f Lx) (x₀ : ℝ) :
    horizAvg Lx (fun ξ ↦ f (ξ + x₀)) = horizAvg Lx f := by
  rw [horizAvg_eq_integral, horizAvg_eq_integral, intervalIntegral.integral_comp_add_right]
  have h1 : -Lx / 2 + x₀ + Lx = Lx / 2 + x₀ := by ring
  have h2 : -Lx / 2 + Lx = Lx / 2 := by ring
  have hpeq := hper.intervalIntegral_add_eq (-Lx / 2 + x₀) (-Lx / 2)
  rw [h1, h2] at hpeq
  rw [hpeq]

/-- On a periodic SSP domain, the horizontal derivative of any `L_x`-periodic differentiable
scalar field has zero horizontal average. -/
theorem horizAvg_deriv_eq_zero_of_periodic {Lx : ℝ} {f f' : ℝ → ℝ}
    (hper : Function.Periodic f Lx)
    (hderiv : ∀ ξ ∈ Set.uIcc (-Lx / 2) (Lx / 2), HasDerivAt f (f' ξ) ξ)
    (hint : IntervalIntegrable f' volume (-Lx / 2) (Lx / 2)) :
    horizAvg Lx f' = 0 := by
  rw [horizAvg_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hend : f (Lx / 2) = f (-Lx / 2) := by
    have h := hper (-Lx / 2); rwa [show -Lx / 2 + Lx = Lx / 2 by ring] at h
  rw [hend, sub_self, smul_zero]

/-- Componentwise interval integrability of a `MoistState m` SSP profile over `[-L_x/2, L_x/2]`.
-/
def IsHorizIntegrableState {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) : Prop :=
  IntervalIntegrable (fun ξ ↦ (q ξ).ρPrime) volume (-Lx / 2) (Lx / 2) ∧
    IntervalIntegrable (fun ξ ↦ (q ξ).vel) volume (-Lx / 2) (Lx / 2) ∧
    IntervalIntegrable (fun ξ ↦ (q ξ).θvPrime) volume (-Lx / 2) (Lx / 2) ∧
    IntervalIntegrable (fun ξ ↦ (q ξ).qvPrime) volume (-Lx / 2) (Lx / 2) ∧
    IntervalIntegrable (fun ξ ↦ (q ξ).qc) volume (-Lx / 2) (Lx / 2) ∧
    IntervalIntegrable (fun ξ ↦ (q ξ).qr) volume (-Lx / 2) (Lx / 2)

@[simp, grind =]
theorem isHorizIntegrableState_iff {m : ℕ} {Lx : ℝ} {q : ℝ → MoistState m} :
    IsHorizIntegrableState Lx q ↔
      IntervalIntegrable (fun ξ ↦ (q ξ).ρPrime) volume (-Lx / 2) (Lx / 2) ∧
        IntervalIntegrable (fun ξ ↦ (q ξ).vel) volume (-Lx / 2) (Lx / 2) ∧
        IntervalIntegrable (fun ξ ↦ (q ξ).θvPrime) volume (-Lx / 2) (Lx / 2) ∧
        IntervalIntegrable (fun ξ ↦ (q ξ).qvPrime) volume (-Lx / 2) (Lx / 2) ∧
        IntervalIntegrable (fun ξ ↦ (q ξ).qc) volume (-Lx / 2) (Lx / 2) ∧
        IntervalIntegrable (fun ξ ↦ (q ξ).qr) volume (-Lx / 2) (Lx / 2) := by rfl

theorem isHorizIntegrableState_const {m : ℕ} (Lx : ℝ) (c : MoistState m) :
    IsHorizIntegrableState Lx (fun _ ↦ c) :=
  ⟨intervalIntegrable_const, intervalIntegrable_const, intervalIntegrable_const,
    intervalIntegrable_const, intervalIntegrable_const, intervalIntegrable_const⟩

theorem IsHorizIntegrableState.add {m : ℕ} {Lx : ℝ} {p q : ℝ → MoistState m}
    (hp : IsHorizIntegrableState Lx p) (hq : IsHorizIntegrableState Lx q) :
    IsHorizIntegrableState Lx (fun ξ ↦ p ξ + q ξ) :=
  ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, hp.2.2.1.add hq.2.2.1,
    hp.2.2.2.1.add hq.2.2.2.1, hp.2.2.2.2.1.add hq.2.2.2.2.1, hp.2.2.2.2.2.add hq.2.2.2.2.2⟩

theorem IsHorizIntegrableState.sub {m : ℕ} {Lx : ℝ} {p q : ℝ → MoistState m}
    (hp : IsHorizIntegrableState Lx p) (hq : IsHorizIntegrableState Lx q) :
    IsHorizIntegrableState Lx (fun ξ ↦ p ξ - q ξ) :=
  ⟨hp.1.sub hq.1, hp.2.1.sub hq.2.1, hp.2.2.1.sub hq.2.2.1,
    hp.2.2.2.1.sub hq.2.2.2.1, hp.2.2.2.2.1.sub hq.2.2.2.2.1, hp.2.2.2.2.2.sub hq.2.2.2.2.2⟩

theorem IsHorizIntegrableState.smul {m : ℕ} {Lx : ℝ} (c : ℝ) {q : ℝ → MoistState m}
    (hq : IsHorizIntegrableState Lx q) :
    IsHorizIntegrableState Lx (fun ξ ↦ c • q ξ) :=
  ⟨hq.1.smul c, hq.2.1.smul c, hq.2.2.1.smul c,
    hq.2.2.2.1.smul c, hq.2.2.2.2.1.smul c, hq.2.2.2.2.2.smul c⟩

/-- Componentwise horizontal average $\langle \mathbf{q} \rangle$ of an SSP `MoistState m` field
over `[-L_x/2, L_x/2]`. -/
def horizAvgState {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) : MoistState m where
  ρPrime := horizAvg Lx (fun ξ ↦ (q ξ).ρPrime)
  vel := horizAvg Lx (fun ξ ↦ (q ξ).vel)
  θvPrime := horizAvg Lx (fun ξ ↦ (q ξ).θvPrime)
  qvPrime := horizAvg Lx (fun ξ ↦ (q ξ).qvPrime)
  qc := horizAvg Lx (fun ξ ↦ (q ξ).qc)
  qr := horizAvg Lx (fun ξ ↦ (q ξ).qr)

@[simp, grind =] theorem horizAvgState_ρPrime {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) :
    (horizAvgState Lx q).ρPrime = horizAvg Lx (fun ξ ↦ (q ξ).ρPrime) := by rfl
@[simp, grind =] theorem horizAvgState_vel {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) :
    (horizAvgState Lx q).vel = horizAvg Lx (fun ξ ↦ (q ξ).vel) := by rfl
@[simp, grind =] theorem horizAvgState_θvPrime {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) :
    (horizAvgState Lx q).θvPrime = horizAvg Lx (fun ξ ↦ (q ξ).θvPrime) := by rfl
@[simp, grind =] theorem horizAvgState_qvPrime {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) :
    (horizAvgState Lx q).qvPrime = horizAvg Lx (fun ξ ↦ (q ξ).qvPrime) := by rfl
@[simp, grind =] theorem horizAvgState_qc {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) :
    (horizAvgState Lx q).qc = horizAvg Lx (fun ξ ↦ (q ξ).qc) := by rfl
@[simp, grind =] theorem horizAvgState_qr {m : ℕ} (Lx : ℝ) (q : ℝ → MoistState m) :
    (horizAvgState Lx q).qr = horizAvg Lx (fun ξ ↦ (q ξ).qr) := by rfl

@[simp, grind =] theorem horizAvgState_zero {m : ℕ} (Lx : ℝ) :
    horizAvgState Lx (0 : ℝ → MoistState m) = 0 := by ext <;> simp [horizAvg_eq_integral]

@[simp] theorem horizAvgState_const {m : ℕ} {Lx : ℝ} (hLx : 0 < Lx) (c : MoistState m) :
    horizAvgState Lx (fun _ ↦ c) = c := by ext <;> simp [horizAvg_const hLx]

theorem horizAvgState_idempotent {m : ℕ} {Lx : ℝ} (hLx : 0 < Lx) (q : ℝ → MoistState m) :
    horizAvgState Lx (fun _ ↦ horizAvgState Lx q) = horizAvgState Lx q :=
  horizAvgState_const hLx (horizAvgState Lx q)

theorem horizAvgState_add {m : ℕ} (Lx : ℝ) {p q : ℝ → MoistState m}
    (hp : IsHorizIntegrableState Lx p) (hq : IsHorizIntegrableState Lx q) :
    horizAvgState Lx (fun ξ ↦ p ξ + q ξ) = horizAvgState Lx p + horizAvgState Lx q := by
  ext
  · exact horizAvg_add Lx hp.1 hq.1
  · exact congrFun (congrArg WithLp.ofLp (horizAvg_add Lx hp.2.1 hq.2.1)) _
  · exact horizAvg_add Lx hp.2.2.1 hq.2.2.1
  · exact horizAvg_add Lx hp.2.2.2.1 hq.2.2.2.1
  · exact horizAvg_add Lx hp.2.2.2.2.1 hq.2.2.2.2.1
  · exact horizAvg_add Lx hp.2.2.2.2.2 hq.2.2.2.2.2

theorem horizAvgState_sub {m : ℕ} (Lx : ℝ) {p q : ℝ → MoistState m}
    (hp : IsHorizIntegrableState Lx p) (hq : IsHorizIntegrableState Lx q) :
    horizAvgState Lx (fun ξ ↦ p ξ - q ξ) = horizAvgState Lx p - horizAvgState Lx q := by
  ext
  · exact horizAvg_sub Lx hp.1 hq.1
  · exact congrFun (congrArg WithLp.ofLp (horizAvg_sub Lx hp.2.1 hq.2.1)) _
  · exact horizAvg_sub Lx hp.2.2.1 hq.2.2.1
  · exact horizAvg_sub Lx hp.2.2.2.1 hq.2.2.2.1
  · exact horizAvg_sub Lx hp.2.2.2.2.1 hq.2.2.2.2.1
  · exact horizAvg_sub Lx hp.2.2.2.2.2 hq.2.2.2.2.2

theorem horizAvgState_smul {m : ℕ} (Lx c : ℝ) (q : ℝ → MoistState m) :
    horizAvgState Lx (fun ξ ↦ c • q ξ) = c • horizAvgState Lx q := by
  ext
  · simpa using horizAvg_smul Lx c (fun ξ ↦ (q ξ).ρPrime)
  · exact congrFun (congrArg WithLp.ofLp (horizAvg_smul Lx c (fun ξ ↦ (q ξ).vel))) _
  · simpa using horizAvg_smul Lx c (fun ξ ↦ (q ξ).θvPrime)
  · simpa using horizAvg_smul Lx c (fun ξ ↦ (q ξ).qvPrime)
  · simpa using horizAvg_smul Lx c (fun ξ ↦ (q ξ).qc)
  · simpa using horizAvg_smul Lx c (fun ξ ↦ (q ξ).qr)

theorem IsHorizIntegrableState.sum {m : ℕ} {ι : Type*} (s : Finset ι) (Lx : ℝ)
    (q : ι → ℝ → MoistState m) (hq : ∀ i ∈ s, IsHorizIntegrableState Lx (q i)) :
    IsHorizIntegrableState Lx (fun ξ ↦ ∑ i ∈ s, q i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHorizIntegrableState_const Lx 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hq a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))

theorem horizAvgState_sum {m : ℕ} {ι : Type*} (s : Finset ι) (Lx : ℝ)
    (q : ι → ℝ → MoistState m) (hq : ∀ i ∈ s, IsHorizIntegrableState Lx (q i)) :
    horizAvgState Lx (fun ξ ↦ ∑ i ∈ s, q i ξ) = ∑ i ∈ s, horizAvgState Lx (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun _ : ℝ ↦ (0 : MoistState m)) = (0 : ℝ → MoistState m) := rfl; simp [hz]
  | insert a s ha ih =>
    have hs_int : IsHorizIntegrableState Lx (fun ξ ↦ ∑ i ∈ s, q i ξ) :=
      IsHorizIntegrableState.sum s Lx q fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [horizAvgState_add Lx (hq a (Finset.mem_insert_self a s)) hs_int,
      ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))]

/-- Single-level column coupling condition $\mathbf{Q} = \langle \mathbf{q} \rangle$ between an
LSP state and the horizontal average of its embedded SSP state. -/
def IsColumnCoupled {m : ℕ} (Lx : ℝ) (Q : MoistState m) (q : ℝ → MoistState m) : Prop :=
  Q = horizAvgState Lx q

@[simp, grind =]
theorem isColumnCoupled_iff {m : ℕ} {Lx : ℝ} {Q : MoistState m} {q : ℝ → MoistState m} :
    IsColumnCoupled Lx Q q ↔ Q = horizAvgState Lx q := by rfl

/-- Full space-time MMF coupling condition
$\mathbf{Q}(X, Y, Z, t) = \langle \mathbf{q}(\cdot, 0, Z, t) \rangle|_{(X, Y)}$ across a column
index set `Col`, vertical domain `ZSet`, and time set `TSet`. -/
def IsMMFCoupled {Col : Type*} {m : ℕ} (Lx : ℝ) (ZSet TSet : Set ℝ)
    (Q : Col → ℝ → ℝ → MoistState m) (q : Col → ℝ → ℝ → ℝ → MoistState m) : Prop :=
  ∀ col : Col, ∀ Z ∈ ZSet, ∀ t ∈ TSet, IsColumnCoupled Lx (Q col Z t) (fun ξ ↦ q col ξ Z t)

@[simp, grind =]
theorem isMMFCoupled_iff {Col : Type*} {m : ℕ} {Lx : ℝ} {ZSet TSet : Set ℝ}
    {Q : Col → ℝ → ℝ → MoistState m} {q : Col → ℝ → ℝ → ℝ → MoistState m} :
    IsMMFCoupled Lx ZSet TSet Q q ↔
      ∀ col : Col, ∀ Z ∈ ZSet, ∀ t ∈ TSet,
        IsColumnCoupled Lx (Q col Z t) (fun ξ ↦ q col ξ Z t) := by rfl

/-! ### 2. Selective Variable Coupling and Continuous Coupled MMF System -/

/-- Orthogonal projection
$\mathbf{u} \mapsto \mathbf{u} - (\mathbf{k} \cdot \mathbf{u})\mathbf{k}$ onto the horizontal
velocity subspace perpendicular to `verticalUnitVec m`. -/
def horizVelProj (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun u := u - ⟪verticalUnitVec m, u⟫_ℝ • verticalUnitVec m
  map_add' u v := by simp [inner_add_right, add_smul]; abel
  map_smul' c u := by simp [inner_smul_right, mul_smul, smul_sub]

theorem horizVelProj_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    horizVelProj m u = u - ⟪verticalUnitVec m, u⟫_ℝ • verticalUnitVec m := by rfl

@[simp, grind =]
theorem horizVelProj_apply_last {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    horizVelProj m u (Fin.last m) = 0 := by simp [horizVelProj_apply]

@[simp, grind =]
theorem horizVelProj_apply_ne_last {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    horizVelProj m u i = u i := by simp [horizVelProj_apply, hi]

@[grind =]
theorem inner_horizVelProj_verticalUnitVec {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪horizVelProj m u, verticalUnitVec m⟫_ℝ = 0 := by
  simp [horizVelProj_apply, inner_sub_left, inner_smul_left]

@[simp, grind =]
theorem horizVelProj_idem {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    horizVelProj m (horizVelProj m u) = horizVelProj m u := by
  ext i; by_cases hi : i = Fin.last m <;> simp [hi]

/-- Orthogonal decomposition $\mathbf{u} = \mathbf{u}_h + (\mathbf{k} \cdot \mathbf{u})\mathbf{k}$
into coupled horizontal velocity and uncoupled vertical velocity. -/
theorem horizVelProj_add_vertical {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) :
    horizVelProj m u + ⟪verticalUnitVec m, u⟫_ℝ • verticalUnitVec m = u :=
  sub_add_cancel u _

/-- Selective MMF coupling projection on `MoistState m`: retains horizontal velocity, virtual
potential temperature perturbation, and the three water mixing ratios (`q_v'`, `q_c`, `q_r`),
while zeroing out density perturbation `ρ'` and vertical velocity `w = u (Fin.last m)`. -/
def coupledStateProj (m : ℕ) : MoistState m →ₗ[ℝ] MoistState m where
  toFun q := ⟨0, horizVelProj m q.vel, q.θvPrime, q.qvPrime, q.qc, q.qr⟩
  map_add' p q := by
    change _ = (⟨0, horizVelProj m p.vel, p.θvPrime, p.qvPrime, p.qc, p.qr⟩ : MoistState m) +
      ⟨0, horizVelProj m q.vel, q.θvPrime, q.qvPrime, q.qc, q.qr⟩
    ext <;> simp [map_add]
  map_smul' c q := by
    change _ = c • (⟨0, horizVelProj m q.vel, q.θvPrime, q.qvPrime, q.qc, q.qr⟩ : MoistState m)
    ext <;> simp [map_smul]

@[simp, grind =] theorem coupledStateProj_ρPrime {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).ρPrime = 0 := by rfl
@[simp, grind =] theorem coupledStateProj_vel {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).vel = horizVelProj m q.vel := by rfl
@[grind =] theorem coupledStateProj_vel_last {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).vel (Fin.last m) = 0 := by simp
@[grind =] theorem coupledStateProj_vel_ne_last {m : ℕ} (q : MoistState m)
    {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    (coupledStateProj m q).vel i = q.vel i := by simp [hi]
@[simp, grind =] theorem coupledStateProj_θvPrime {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).θvPrime = q.θvPrime := by rfl
@[simp, grind =] theorem coupledStateProj_qvPrime {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).qvPrime = q.qvPrime := by rfl
@[simp, grind =] theorem coupledStateProj_qc {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).qc = q.qc := by rfl
@[simp, grind =] theorem coupledStateProj_qr {m : ℕ} (q : MoistState m) :
    (coupledStateProj m q).qr = q.qr := by rfl

/-- `coupledStateProj m` is an idempotent linear projection on `MoistState m`. -/
@[simp, grind =]
theorem coupledStateProj_idem {m : ℕ} (q : MoistState m) :
    coupledStateProj m (coupledStateProj m q) = coupledStateProj m q := by ext <;> simp

/-- Every Kessler microphysics tendency lies entirely within the coupled prognostic subspace. -/
@[simp, grind =]
theorem coupledStateProj_microphysicsToMoistState (m : ℕ) (s : MicrophysicsTendency) :
    coupledStateProj m (microphysicsToMoistState m s) = microphysicsToMoistState m s := by
  ext <;> simp

/-- `coupledStateProj m` commutes with `horizAvgState Lx` on horizontally integrable profiles. -/
theorem horizAvgState_coupledStateProj {m : ℕ} (Lx : ℝ) {q : ℝ → MoistState m}
    (hq : IsHorizIntegrableState Lx q) :
    horizAvgState Lx (fun ξ ↦ coupledStateProj m (q ξ)) =
      coupledStateProj m (horizAvgState Lx q) := by
  let hclm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearMap.toContinuousLinearMap (horizVelProj m)
  have hcoe : ∀ v, hclm v = horizVelProj m v := fun _ ↦ rfl
  have hvel : horizAvg Lx (fun ξ ↦ horizVelProj m (q ξ).vel) =
      horizVelProj m (horizAvg Lx (fun ξ ↦ (q ξ).vel)) := by
    rw [horizAvg_eq_integral, horizAvg_eq_integral]; simp_rw [← hcoe]
    rw [hclm.intervalIntegral_comp_comm hq.2.1, map_smul]
  ext
  · simp [horizAvg_eq_integral]
  · exact congrFun (congrArg WithLp.ofLp hvel) _
  all_goals rfl

/-- Coupled LSP spatial tendency $\mathcal{S}(\mathbf{Q}) + \mathbf{F}$, where the LSP carries
pure water-species transport (`src = 0`) and receives feedback forcing `F` from the SSP. -/
def lspCoupledTendencyOp {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (PPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (F : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (Q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (X : EuclideanSpace ℝ (Fin (m + 1))) : MoistState m :=
  moistTendencyOp params ref PPrime 0 Q X + F X

/-- Coupled SSP spatial tendency $\mathcal{S}(\mathbf{q}) + \mathbf{f}$, where the SSP includes
Kessler microphysical source terms `src` and receives large-scale forcing `f` from the LSP. -/
def sspCoupledTendencyOp {m : ℕ} (params : MoistParameters) (ref : ReferenceAtmosphere)
    (pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (f : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : MoistState m :=
  moistTendencyOp params ref pPrime src q x + f x

/-- Selective coupling preserves local mass conservation and leaves vertical momentum uncoupled in
both `lspCoupledTendencyOp` and `sspCoupledTendencyOp`. -/
theorem selective_coupling_preserves_mass_and_vertical_vel {m : ℕ}
    (params : MoistParameters) (ref : ReferenceAtmosphere)
    (PPrime pPrime : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (src : EuclideanSpace ℝ (Fin (m + 1)) → MicrophysicsTendency)
    (rawF rawf Q q : EuclideanSpace ℝ (Fin (m + 1)) → MoistState m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (lspCoupledTendencyOp params ref PPrime (fun y ↦ coupledStateProj m (rawF y)) Q x).ρPrime =
        (moistTendencyOp params ref PPrime 0 Q x).ρPrime ∧
      (lspCoupledTendencyOp params ref PPrime (fun y ↦ coupledStateProj m (rawF y)) Q x).vel
          (Fin.last m) = (moistTendencyOp params ref PPrime 0 Q x).vel (Fin.last m) ∧
      (sspCoupledTendencyOp params ref pPrime src
          (fun y ↦ coupledStateProj m (rawf y)) q x).ρPrime =
        (moistTendencyOp params ref pPrime src q x).ρPrime ∧
      (sspCoupledTendencyOp params ref pPrime src
          (fun y ↦ coupledStateProj m (rawf y)) q x).vel (Fin.last m) =
        (moistTendencyOp params ref pPrime src q x).vel (Fin.last m) := by
  simp [lspCoupledTendencyOp, sspCoupledTendencyOp]

/-- Continuous-time coupled MMF PDE evolution
$\partial_t \mathbf{Q} = \mathcal{S}(\mathbf{Q}) + \mathbf{F}$ on $\Omega_{\mathrm{LSP}}$ and
$\partial_t \mathbf{q}_c = \mathcal{S}(\mathbf{q}_c) + \mathbf{f}_c$ on $\Omega_{\mathrm{SSP}}$
over $t \in (0, t_f]$ with classical spatial regularity (`IsSpatiallyRegularMoistField`) and
positive total air density, using identical nonhydrostatic moist Navier–Stokes operators. -/
def IsContinuousMMFEvolution {Col : Type*} {mL mS : ℕ}
    (params : MoistParameters) (ref : ReferenceAtmosphere)
    (ΩLSP : Set (EuclideanSpace ℝ (Fin (mL + 1))))
    (ΩSSP : Set (EuclideanSpace ℝ (Fin (mS + 1)))) (tf : ℝ)
    (PPrime : ℝ → EuclideanSpace ℝ (Fin (mL + 1)) → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin (mL + 1)) → MoistState mL)
    (Q : ℝ → EuclideanSpace ℝ (Fin (mL + 1)) → MoistState mL)
    (pPrime : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → ℝ)
    (src : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → MicrophysicsTendency)
    (f : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → MoistState mS)
    (q : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → MoistState mS) : Prop :=
  (∀ t ∈ Set.Ioc 0 tf, ∀ X ∈ ΩLSP,
    let SL := lspCoupledTendencyOp params ref (PPrime t) (F t) (Q t) X
    IsSpatiallyRegularMoistField ref (PPrime t) (Q t) X ∧
      0 < ref.ρ₀ (X (Fin.last mL)) + (Q t X).ρPrime ∧
      HasDerivAt (fun τ ↦ (Q τ X).ρPrime) SL.ρPrime t ∧
      HasDerivAt (fun τ ↦ (Q τ X).vel) SL.vel t ∧
      HasDerivAt (fun τ ↦ (Q τ X).θvPrime) SL.θvPrime t ∧
      HasDerivAt (fun τ ↦ (Q τ X).qvPrime) SL.qvPrime t ∧
      HasDerivAt (fun τ ↦ (Q τ X).qc) SL.qc t ∧
      HasDerivAt (fun τ ↦ (Q τ X).qr) SL.qr t) ∧
  (∀ col : Col, ∀ t ∈ Set.Ioc 0 tf, ∀ x ∈ ΩSSP,
    let SS := sspCoupledTendencyOp params ref (pPrime col t) (src col t) (f col t) (q col t) x
    IsSpatiallyRegularMoistField ref (pPrime col t) (q col t) x ∧
      0 < ref.ρ₀ (x (Fin.last mS)) + (q col t x).ρPrime ∧
      HasDerivAt (fun τ ↦ (q col τ x).ρPrime) SS.ρPrime t ∧
      HasDerivAt (fun τ ↦ (q col τ x).vel) SS.vel t ∧
      HasDerivAt (fun τ ↦ (q col τ x).θvPrime) SS.θvPrime t ∧
      HasDerivAt (fun τ ↦ (q col τ x).qvPrime) SS.qvPrime t ∧
      HasDerivAt (fun τ ↦ (q col τ x).qc) SS.qc t ∧
      HasDerivAt (fun τ ↦ (q col τ x).qr) SS.qr t)

@[simp, grind =]
theorem isContinuousMMFEvolution_iff {Col : Type*} {mL mS : ℕ}
    {params : MoistParameters} {ref : ReferenceAtmosphere}
    {ΩLSP : Set (EuclideanSpace ℝ (Fin (mL + 1)))}
    {ΩSSP : Set (EuclideanSpace ℝ (Fin (mS + 1)))} {tf : ℝ}
    {PPrime : ℝ → EuclideanSpace ℝ (Fin (mL + 1)) → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin (mL + 1)) → MoistState mL}
    {Q : ℝ → EuclideanSpace ℝ (Fin (mL + 1)) → MoistState mL}
    {pPrime : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → ℝ}
    {src : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → MicrophysicsTendency}
    {f : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → MoistState mS}
    {q : Col → ℝ → EuclideanSpace ℝ (Fin (mS + 1)) → MoistState mS} :
    IsContinuousMMFEvolution params ref ΩLSP ΩSSP tf PPrime F Q pPrime src f q ↔
      (∀ t ∈ Set.Ioc 0 tf, ∀ X ∈ ΩLSP,
        let SL := lspCoupledTendencyOp params ref (PPrime t) (F t) (Q t) X
        IsSpatiallyRegularMoistField ref (PPrime t) (Q t) X ∧
          0 < ref.ρ₀ (X (Fin.last mL)) + (Q t X).ρPrime ∧
          HasDerivAt (fun τ ↦ (Q τ X).ρPrime) SL.ρPrime t ∧
          HasDerivAt (fun τ ↦ (Q τ X).vel) SL.vel t ∧
          HasDerivAt (fun τ ↦ (Q τ X).θvPrime) SL.θvPrime t ∧
          HasDerivAt (fun τ ↦ (Q τ X).qvPrime) SL.qvPrime t ∧
          HasDerivAt (fun τ ↦ (Q τ X).qc) SL.qc t ∧
          HasDerivAt (fun τ ↦ (Q τ X).qr) SL.qr t) ∧
      (∀ col : Col, ∀ t ∈ Set.Ioc 0 tf, ∀ x ∈ ΩSSP,
        let SS := sspCoupledTendencyOp params ref (pPrime col t) (src col t) (f col t) (q col t) x
        IsSpatiallyRegularMoistField ref (pPrime col t) (q col t) x ∧
          0 < ref.ρ₀ (x (Fin.last mS)) + (q col t x).ρPrime ∧
          HasDerivAt (fun τ ↦ (q col τ x).ρPrime) SS.ρPrime t ∧
          HasDerivAt (fun τ ↦ (q col τ x).vel) SS.vel t ∧
          HasDerivAt (fun τ ↦ (q col τ x).θvPrime) SS.θvPrime t ∧
          HasDerivAt (fun τ ↦ (q col τ x).qvPrime) SS.qvPrime t ∧
          HasDerivAt (fun τ ↦ (q col τ x).qc) SS.qc t ∧
          HasDerivAt (fun τ ↦ (q col τ x).qr) SS.qr t) := by rfl

/-- **Spectral-element semi-discrete coupling augmentation**: when a global nodal coupling
tendency `F : Fin Np → ℝ` (`\mathbf{F}` or `\mathbf{f}`) is integrated by co-located LGL
quadrature and assembled via DSS alongside an element right-hand side `Rs`, inverting
`dssGlobalMass` splits additively into
`semiDiscreteTendency locToGlob jacDet (dssAssembleVec locToGlob Rs) + F`. -/
theorem semiDiscreteTendency_dssAssemble_coupled {Ne N d Np : ℕ} (hN : 1 ≤ N)
    {locToGlob : Fin Ne → (Fin d → Fin (N + 1)) → Fin Np}
    (hsurj : Function.Surjective (Function.uncurry locToGlob))
    {jacDet : Fin Ne → (Fin d → Fin (N + 1)) → ℝ}
    (hJ : ∀ e α, 0 < jacDet e α)
    (Rs : Fin Ne → (Fin d → Fin (N + 1)) → ℝ) (F : Fin Np → ℝ) :
    semiDiscreteTendency locToGlob jacDet
        (dssAssembleVec locToGlob fun e α ↦
          Rs e α + elemTensorWeight N d α * jacDet e α * F (locToGlob e α)) =
      semiDiscreteTendency locToGlob jacDet (dssAssembleVec locToGlob Rs) + F := by
  have hadd : dssAssembleVec locToGlob (fun e α ↦
      Rs e α + elemTensorWeight N d α * jacDet e α * F (locToGlob e α)) =
      dssAssembleVec locToGlob Rs + dssGlobalMass locToGlob jacDet *ᵥ F := by
    ext I
    rw [dssGlobalMass_def, dssAssembleMatrix_mulVec, Pi.add_apply, dssAssembleVec_apply,
      dssAssembleVec_apply, dssAssembleVec_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [elemCoLocatedMass_eq_diagonal, Matrix.mulVec_diagonal, ← elemTensorWeight_def]
    split_ifs with h <;> [rw [h]; ring]
  have hM : (dssGlobalMass locToGlob jacDet)⁻¹ *ᵥ (dssGlobalMass locToGlob jacDet *ᵥ F) = F := by
    obtain ⟨_, hpt⟩ := dssGlobalMass_mulVec_semiDiscreteTendency hN hsurj hJ
      (dssGlobalMass locToGlob jacDet *ᵥ F)
    rw [← semiDiscreteTendency_def]; ext I
    have hdiag_ne : dssGlobalMassDiag locToGlob jacDet I ≠ 0 :=
      (dssGlobalMassDiag_pos hN hsurj hJ I).ne'
    rw [hpt I, dssGlobalMass_eq_diagonal, Matrix.mulVec_diagonal, inv_mul_cancel_left₀ hdiag_ne]
  rw [hadd, semiDiscreteTendency_def, Matrix.mulVec_add, ← semiDiscreteTendency_def, hM]

/-! ### 3. IMEX Discretization, Staggered SSP Sub-Stepping, and Grabowski Tendency Identity -/

/-- Linear IMEX split operator
$\mathcal{S}_\delta(u, v) = (\mathcal{S}(u) - \delta \mathcal{L}(u)) + \delta \mathcal{L}(v)$,
switching between explicit forward Euler ($\delta = 0$) and linear IMEX ($\delta = 1$). -/
def imexTendencyOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ : ℝ) (u v : E) : E :=
  (S u - δ • L u) + δ • L v

theorem imexTendencyOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ : ℝ) (u v : E) :
    imexTendencyOp S L δ u v = (S u - δ • L u) + δ • L v := by rfl

/-- At $\delta = 0$, `imexTendencyOp` reduces to the explicit operator $\mathcal{S}(u)$. -/
@[simp, grind =]
theorem imexTendencyOp_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (u v : E) :
    imexTendencyOp S L 0 u v = S u := by simp [imexTendencyOp]

/-- At $\delta = 1$, `imexTendencyOp` evaluates the slow nonlinear part $\mathcal{S}(u) -
\mathcal{L}(u)$ explicitly at $u$ and the fast linear part $\mathcal{L}(v)$ implicitly at $v$. -/
@[simp, grind =]
theorem imexTendencyOp_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (u v : E) :
    imexTendencyOp S L 1 u v = (S u - L u) + L v := by simp [imexTendencyOp]

/-- Linear implicit-system reformulation of a forced IMEX step: solving
$v = u + \Delta t (\mathcal{S}_\delta(u, v) + F)$ is equivalent to solving the linear
Helmholtz-type system $(I - \Delta t\,\delta\,\mathcal{L}) v =
u + \Delta t (\mathcal{S}(u) - \delta\mathcal{L}(u) + F)$. -/
theorem imexStep_iff_linear_system {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ Δt : ℝ) (u v F : E) :
    v = u + Δt • (imexTendencyOp S L δ u v + F) ↔
      (LinearMap.id (R := ℝ) (M := E) - (Δt * δ) • L) v =
        u + Δt • (S u - δ • L u + F) := by
  simp only [imexTendencyOp_def, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    mul_smul, smul_add]
  constructor <;> intro h
  · rw [sub_eq_iff_eq_add]
    calc v = u + (Δt • (S u - δ • L u) + Δt • δ • L v + Δt • F) := h
      _ = u + (Δt • (S u - δ • L u) + Δt • F) + Δt • δ • L v := by abel
  · calc v = u + (Δt • (S u - δ • L u) + Δt • F) + Δt • δ • L v := sub_eq_iff_eq_add.mp h
      _ = u + (Δt • (S u - δ • L u) + Δt • δ • L v + Δt • F) := by abel

/-- Unique solvability of the implicit step whenever $I - \Delta t\,\delta\,\mathcal{L}$ is
bijective. -/
theorem existsUnique_imexStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ Δt : ℝ) (u F : E)
    (hbij : Function.Bijective (LinearMap.id (R := ℝ) (M := E) - (Δt * δ) • L)) :
    ∃! v : E, v = u + Δt • (imexTendencyOp S L δ u v + F) := by
  simp_rw [imexStep_iff_linear_system]
  exact hbij.existsUnique _

/-- Equivalence between the $\delta = 1$ linear IMEX update and the canonical 2-stage stiffly
accurate `ars111Tableau` (`IMEXButcherTableau 2`) applied to `L` and `N w = S w - L w + F`. -/
theorem ars111_odeStageOut_iff_imexStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (Δt : ℝ) (u v F : E) :
    (∃ X : Fin 2 → E,
        ars111Tableau.IsDAEStageSolution LinearMap.id L (fun w ↦ S w - L w + F) Δt u X ∧
        ars111Tableau.odeStageOut L (fun w ↦ S w - L w + F) Δt u X = v) ↔
      v = u + Δt • (imexTendencyOp S L 1 u v + F) := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    have hSA := ars111Tableau.odeStageOut_eq_last_of_isDAEStageSolution
      ars111Tableau_isStifflyAccurate hX
    have h0 : X 0 = u := by
      have hX0 := (IMEXButcherTableau.isDAEStageSolution_iff.mp hX) 0
      simpa [Fin.sum_univ_two] using hX0
    have hstage := ars111Tableau_stage_one_eq hX h0
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply] at hstage
    have heq : X 1 = u + Δt • (imexTendencyOp S L 1 u (X 1) + F) := by
      calc X 1 = Δt • L (X 1) + (u + Δt • (S u - L u + F)) := sub_eq_iff_eq_add'.mp hstage
        _ = u + Δt • (imexTendencyOp S L 1 u (X 1) + F) := by
            rw [imexTendencyOp_one]; simp only [smul_add]; abel
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rwa [hSA, hlast]
  · intro hv
    let X : Fin 2 → E := ![u, v]
    refine ⟨X, ?_, ?_⟩
    · refine (ars111Tableau_isDAEStageSolution_iff_of_stage_zero (u₀ := u) rfl).mpr ?_
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, X,
        Matrix.cons_val_one]
      rw [sub_eq_iff_eq_add']
      calc v = u + Δt • (imexTendencyOp S L 1 u v + F) := hv
        _ = Δt • L v + (u + Δt • (S u - L u + F)) := by
            rw [imexTendencyOp_one]; simp only [smul_add]; abel
    · simp only [IMEXButcherTableau.odeStageOut_apply, Fin.sum_univ_two, Fin.isValue,
        ars111Tableau_implicit_weights_zero, zero_smul, ars111Tableau_implicit_weights_one,
        one_smul, zero_add, ars111Tableau_explicit_weights_zero,
        ars111Tableau_explicit_weights_one, add_zero, X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc u + Δt • L v + Δt • (S u - L u + F)
          = u + Δt • (imexTendencyOp S L 1 u v + F) := by
              rw [imexTendencyOp_one]; simp only [smul_add]; abel
        _ = v := hv.symm

/-- Large-scale forcing tendency $\mathbf{F}^n(\mathbf{Q}^n, \mathbf{q}^n) =
(\langle \mathbf{q}^n \rangle - \mathbf{Q}^n) / \Delta T$. -/
def mmfForcing {E : Type*} [AddCommGroup E] [Module ℝ E] (ΔT : ℝ) (Q qAvg : E) : E :=
  (1 / ΔT) • (qAvg - Q)

theorem mmfForcing_def {E : Type*} [AddCommGroup E] [Module ℝ E] (ΔT : ℝ) (Q qAvg : E) :
    mmfForcing ΔT Q qAvg = (1 / ΔT) • (qAvg - Q) := by rfl

/-- Small-scale feedback tendency $\mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1}) =
(\mathbf{Q}^{n+1} - \langle \mathbf{q}^n \rangle) / \Delta T$. -/
def mmfFeedback {E : Type*} [AddCommGroup E] [Module ℝ E] (ΔT : ℝ) (QNext qAvg : E) : E :=
  (1 / ΔT) • (QNext - qAvg)

theorem mmfFeedback_def {E : Type*} [AddCommGroup E] [Module ℝ E] (ΔT : ℝ) (QNext qAvg : E) :
    mmfFeedback ΔT QNext qAvg = (1 / ΔT) • (QNext - qAvg) := by rfl

/-- Coupled LSP IMEX time-step relation
$\mathbf{Q}^{n+1} = \mathbf{Q}^n + \Delta T [\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1}) +
\mathbf{F}^n(\mathbf{Q}^n, \mathbf{q}^n)]$. -/
def IsLSPIMEXStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ ΔT : ℝ) (Q qAvg QNext : E) : Prop :=
  QNext = Q + ΔT • (imexTendencyOp S L δ Q QNext + mmfForcing ΔT Q qAvg)

@[simp, grind =]
theorem isLSPIMEXStep_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E → E} {L : E →ₗ[ℝ] E} {δ ΔT : ℝ} {Q qAvg QNext : E} :
    IsLSPIMEXStep S L δ ΔT Q qAvg QNext ↔
      QNext = Q + ΔT • (imexTendencyOp S L δ Q QNext + mmfForcing ΔT Q qAvg) := by rfl

/-- **Exact LSP state-replacement identity**: for $\Delta T \neq 0$, the relaxation term
$(\langle \mathbf{q}^n \rangle - \mathbf{Q}^n)/\Delta T$ cancels $\mathbf{Q}^n$ in the LSP update,
yielding $\mathbf{Q}^{n+1} = \langle \mathbf{q}^n \rangle +
\Delta T\,\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1})$. -/
theorem isLSPIMEXStep_iff_eq_avg_add_tendency {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ : ℝ) {ΔT : ℝ} (hΔT : ΔT ≠ 0) (Q qAvg QNext : E) :
    IsLSPIMEXStep S L δ ΔT Q qAvg QNext ↔
      QNext = qAvg + ΔT • imexTendencyOp S L δ Q QNext := by
  rw [isLSPIMEXStep_iff, mmfForcing_def, smul_add, smul_smul, mul_one_div_cancel hΔT, one_smul]
  have hcancel : Q + (ΔT • imexTendencyOp S L δ Q QNext + (qAvg - Q)) =
      qAvg + ΔT • imexTendencyOp S L δ Q QNext := by abel
  rw [hcancel]

/-- **Grabowski large-scale tendency identity**: whenever $\Delta T \neq 0$ and `QNext` satisfies
the coupled LSP IMEX update `IsLSPIMEXStep`, the SSP feedback term `mmfFeedback ΔT QNext qAvg`
equals the large-scale IMEX tendency $\mathcal{S}_\delta(\mathbf{Q}^n, \mathbf{Q}^{n+1})$. -/
theorem mmfFeedback_eq_imexTendencyOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E → E} {L : E →ₗ[ℝ] E} {δ ΔT : ℝ} (hΔT : ΔT ≠ 0) {Q qAvg QNext : E}
    (hstep : IsLSPIMEXStep S L δ ΔT Q qAvg QNext) :
    mmfFeedback ΔT QNext qAvg = imexTendencyOp S L δ Q QNext := by
  have hQ := (isLSPIMEXStep_iff_eq_avg_add_tendency S L δ hΔT Q qAvg QNext).mp hstep
  have hsub : QNext - qAvg = ΔT • imexTendencyOp S L δ Q QNext := by
    rw [add_comm] at hQ
    exact sub_eq_iff_eq_add.mpr hQ
  rw [mmfFeedback_def, hsub, smul_smul, one_div_mul_cancel hΔT, one_smul]

/-- Multistage `IMEXButcherTableau` invariance of constant forcing: for any consistent IMEX-RK
tableau `T` (`T.IsIMEXOrderOne`, including second-order ARK2 schemes such as `ars222Tableau`),
augmenting the explicit tendency `N` by a constant forcing vector `F` shifts `odeStageOut` by
`ΔT • F`. -/
theorem odeStageOut_add_const_forcing {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : IMEXButcherTableau s} (hT : T.IsIMEXOrderOne)
    (L : E →ₗ[ℝ] E) (N : E → E) (F : E) (ΔT : ℝ) (u₀ : E) (X : Fin s → E) :
    T.odeStageOut L (fun w ↦ N w + F) ΔT u₀ X = T.odeStageOut L N ΔT u₀ X + ΔT • F := by
  have hb : (∑ i : Fin s, T.explicit.weights i) = 1 :=
    ButcherTableau.isOrderOne_iff.mp (IMEXButcherTableau.isIMEXOrderOne_iff.mp hT).2
  simp only [IMEXButcherTableau.odeStageOut_apply, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, hb, one_smul]
  abel

/-- **Multistage additive Runge–Kutta (`IMEXButcherTableau`) Grabowski tendency identity**: for
any consistent `T : IMEXButcherTableau s` (`T.IsIMEXOrderOne`) and $\Delta T \neq 0$, updating
$\mathbf{Q}^{n+1} = T.\mathrm{odeStageOut}\ \mathcal{L}\ (\mathcal{N} + \mathbf{F}^n)\ \Delta T\
\mathbf{Q}^n\ X$ yields $\mathbf{f}^n(\mathbf{q}^n, \mathbf{Q}^{n+1}) =
\sum_i \tilde{b}_i \mathcal{L}(X_i) + \sum_i b_i \mathcal{N}(X_i)$. -/
theorem imexTableau_mmfFeedback_eq {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : IMEXButcherTableau s} (hT : T.IsIMEXOrderOne)
    (L : E →ₗ[ℝ] E) (N : E → E) {ΔT : ℝ} (hΔT : ΔT ≠ 0) (Q qAvg : E) (X : Fin s → E) :
    let QNext := T.odeStageOut L (fun w ↦ N w + mmfForcing ΔT Q qAvg) ΔT Q X
    mmfFeedback ΔT QNext qAvg =
      (∑ i : Fin s, T.implicit.weights i • L (X i)) +
        ∑ i : Fin s, T.explicit.weights i • N (X i) := by
  dsimp only
  rw [odeStageOut_add_const_forcing hT, IMEXButcherTableau.odeStageOut_apply, mmfForcing_def,
    smul_smul, mul_one_div_cancel hΔT, one_smul]
  have hQ : Q + ΔT • ∑ i, T.implicit.weights i • L (X i) +
      ΔT • ∑ i, T.explicit.weights i • N (X i) + (qAvg - Q) - qAvg =
      ΔT • ((∑ i, T.implicit.weights i • L (X i)) + ∑ i, T.explicit.weights i • N (X i)) := by
    rw [smul_add]; abel
  rw [mmfFeedback_def, hQ, smul_smul, one_div_mul_cancel hΔT, one_smul]

/-- Specialization of `imexTableau_mmfFeedback_eq` to the 3-stage second-order stiffly accurate
ARK2 tableau `ars222Tableau : IMEXButcherTableau 3`. -/
theorem ars222Tableau_mmfFeedback_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] E) (N : E → E) {ΔT : ℝ} (hΔT : ΔT ≠ 0) (Q qAvg : E) (X : Fin 3 → E) :
    let QNext := ars222Tableau.odeStageOut L (fun w ↦ N w + mmfForcing ΔT Q qAvg) ΔT Q X
    mmfFeedback ΔT QNext qAvg =
      (∑ i : Fin 3, ars222Tableau.implicit.weights i • L (X i)) +
        ∑ i : Fin 3, ars222Tableau.explicit.weights i • N (X i) ∧
      ars222Tableau.IsDIRKExplicit ∧ ars222Tableau.IsIMEXOrderTwo :=
  ⟨imexTableau_mmfFeedback_eq ars222Tableau_isIMEXOrderTwo.isIMEXOrderOne L N hΔT Q qAvg X,
    ars222Tableau_isDIRKExplicit, ars222Tableau_isIMEXOrderTwo⟩

/-- Staggered SSP sub-stepping loop: starting at `qSub 0`, each of the `M` sub-steps advances by
`Δt` under `imexTendencyOp S L δ`, constant LSP feedback `fb`, and optional split microphysical
source increment `srcSub m`. -/
def IsSSPSubstepChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → E) (L : E →ₗ[ℝ] E) (δ Δt : ℝ) (fb : E) (srcSub : ℕ → E)
    (M : ℕ) (qSub : ℕ → E) : Prop :=
  ∀ m : ℕ, m < M →
    qSub (m + 1) =
      qSub m + Δt • (imexTendencyOp S L δ (qSub m) (qSub (m + 1)) + fb) + Δt • srcSub m

/-- **Telescoping equivalence of staggered SSP sub-stepping and the summed SSP update**: iterating
`M` staggered sub-steps accumulates the `M` sub-step IMEX tendencies, `M` feedback increments, and
`M` source increments. -/
theorem sspSubstepChain_final_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E → E} {L : E →ₗ[ℝ] E} {δ Δt : ℝ} {fb : E} {srcSub : ℕ → E}
    {M : ℕ} {qSub : ℕ → E}
    (hchain : IsSSPSubstepChain S L δ Δt fb srcSub M qSub) :
    qSub M = qSub 0 +
      (∑ m : Fin M, Δt • (imexTendencyOp S L δ (qSub m.val) (qSub (m.val + 1)) + fb)) +
      ∑ m : Fin M, Δt • srcSub m.val := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hprev : IsSSPSubstepChain S L δ Δt fb srcSub M qSub :=
      fun m hm ↦ hchain m (Nat.lt_succ_of_lt hm)
    calc qSub (M + 1)
        = qSub M + Δt • (imexTendencyOp S L δ (qSub M) (qSub (M + 1)) + fb) +
            Δt • srcSub M := hchain M (Nat.lt_succ_self M)
      _ = (qSub 0 +
            (∑ m : Fin M, Δt • (imexTendencyOp S L δ (qSub m.val) (qSub (m.val + 1)) + fb)) +
            ∑ m : Fin M, Δt • srcSub m.val) +
          Δt • (imexTendencyOp S L δ (qSub M) (qSub (M + 1)) + fb) + Δt • srcSub M :=
            congrArg (fun z ↦ z + Δt • (imexTendencyOp S L δ (qSub M) (qSub (M + 1)) + fb) +
              Δt • srcSub M) (ih hprev)
      _ = _ := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]; abel

/-- When microphysical sources are included directly inside `S` (`srcSub = 0`),
`IsSSPSubstepChain` telescopes verbatim to the summed SSP temporal discretization formula. -/
theorem sspSubstepChain_final_eq_zero_src {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E → E} {L : E →ₗ[ℝ] E} {δ Δt : ℝ} {fb : E} {M : ℕ} {qSub : ℕ → E}
    (hchain : IsSSPSubstepChain S L δ Δt fb (fun _ ↦ 0) M qSub) :
    qSub M = qSub 0 +
      ∑ m : Fin M, Δt • (imexTendencyOp S L δ (qSub m.val) (qSub (m.val + 1)) + fb) := by
  simpa using sspSubstepChain_final_eq hchain

/-- **Horizontal-average coupling identity across `M` SSP sub-steps**: for $0 < L_x$,
$0 < \Delta T$, $1 \le M$, and $\Delta t = \Delta T / M$, horizontally averaging the `M`-substep
SSP update cancels $\langle \mathbf{q}^n \rangle$ and yields
$\langle \mathbf{q}^{n+1} \rangle = \mathbf{Q}^{n+1} + \sum_{m=0}^{M-1} \Delta t\,\langle
\mathcal{S}_\delta(\mathbf{q}^{n+m/M}, \mathbf{q}^{n+(m+1)/M}) \rangle$. -/
theorem horizAvgState_sspStep_eq {m : ℕ} {Lx ΔT : ℝ} (hLx : 0 < Lx) (hΔT : 0 < ΔT)
    {M : ℕ} (hM : 1 ≤ M)
    (S : (ℝ → MoistState m) → (ℝ → MoistState m))
    (L : (ℝ → MoistState m) →ₗ[ℝ] (ℝ → MoistState m)) (δ : ℝ)
    (QNext : MoistState m) (qSub : ℕ → ℝ → MoistState m)
    (hchain : IsSSPSubstepChain S L δ (ΔT / M)
      (fun _ ↦ mmfFeedback ΔT QNext (horizAvgState Lx (qSub 0))) (fun _ ↦ 0) M qSub)
    (hq0 : IsHorizIntegrableState Lx (qSub 0))
    (hS : ∀ k : Fin M,
      IsHorizIntegrableState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)))) :
    horizAvgState Lx (qSub M) = QNext +
      ∑ k : Fin M, (ΔT / M) •
        horizAvgState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1))) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel := congrFun (sspSubstepChain_final_eq_zero_src hchain)
  let fb : MoistState m := mmfFeedback ΔT QNext (horizAvgState Lx (qSub 0))
  have hfb_int : IsHorizIntegrableState Lx (fun _ ↦ fb) := isHorizIntegrableState_const Lx fb
  have hterm_int : ∀ k ∈ (Finset.univ : Finset (Fin M)), IsHorizIntegrableState Lx
      (fun ξ ↦ (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb)) :=
    fun k _ ↦ ((hS k).add hfb_int).smul (ΔT / M)
  have hsum_int : IsHorizIntegrableState Lx (fun ξ ↦ ∑ k : Fin M,
      (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb)) :=
    IsHorizIntegrableState.sum Finset.univ Lx _ hterm_int
  have hfun : qSub M = fun ξ ↦ qSub 0 ξ + ∑ k : Fin M,
      (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb) := by
    ext ξ <;> simp [htel ξ, Finset.sum_apply, fb]
  rw [hfun, horizAvgState_add Lx hq0 hsum_int, horizAvgState_sum Finset.univ Lx _ hterm_int]
  have heach : ∀ k : Fin M, horizAvgState Lx
      (fun ξ ↦ (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb)) =
      (ΔT / M) • horizAvgState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1))) +
        (ΔT / M) • fb := fun k ↦ by
    rw [horizAvgState_smul, horizAvgState_add Lx (hS k) hfb_int, horizAvgState_const hLx,
      smul_add]
  simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have hMfb : (M : ℝ) • ((ΔT / M) • fb) = QNext - horizAvgState Lx (qSub 0) := by
    rw [smul_smul, mul_div_cancel₀ ΔT hM_ne]; dsimp only [fb]
    rw [mmfFeedback_def, smul_smul, mul_one_div_cancel hΔT.ne', one_smul]
  rw [hMfb]; abel

/-- **Exact next-step coupling criterion**: under the `M`-substep SSP update,
`IsColumnCoupled Lx QNext (qSub M)` holds at time level $n + 1$ if and only if the cumulative
horizontally averaged SSP tendency over the `M` sub-steps vanishes, even if
$\mathbf{Q}^n \neq \langle \mathbf{q}^n \rangle$ at step $n$. -/
theorem isColumnCoupled_next_iff {m : ℕ} {Lx ΔT : ℝ} (hLx : 0 < Lx) (hΔT : 0 < ΔT)
    {M : ℕ} (hM : 1 ≤ M)
    (S : (ℝ → MoistState m) → (ℝ → MoistState m))
    (L : (ℝ → MoistState m) →ₗ[ℝ] (ℝ → MoistState m)) (δ : ℝ)
    (QNext : MoistState m) (qSub : ℕ → ℝ → MoistState m)
    (hchain : IsSSPSubstepChain S L δ (ΔT / M)
      (fun _ ↦ mmfFeedback ΔT QNext (horizAvgState Lx (qSub 0))) (fun _ ↦ 0) M qSub)
    (hq0 : IsHorizIntegrableState Lx (qSub 0))
    (hS : ∀ k : Fin M,
      IsHorizIntegrableState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)))) :
    IsColumnCoupled Lx QNext (qSub M) ↔
      ∑ k : Fin M, (ΔT / M) •
        horizAvgState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1))) = 0 := by
  rw [isColumnCoupled_iff, horizAvgState_sspStep_eq hLx hΔT hM S L δ QNext qSub hchain hq0 hS]
  exact ⟨fun h ↦ by simpa using congrArg (fun x ↦ x - QNext) h.symm, fun h ↦ by rw [h, add_zero]⟩

/-- **Selective-coupling horizontal-average identity**: when only the coupled prognostic subspace
(`coupledStateProj m`) receives feedback, the coupled components satisfy
`coupledStateProj m (horizAvgState Lx (qSub M)) = coupledStateProj m QNext + ...` while `ρ'` and
vertical velocity `w` evolve purely by the internal SSP physics. -/
theorem coupledStateProj_horizAvgState_sspStep_eq {m : ℕ} {Lx ΔT : ℝ}
    (hLx : 0 < Lx) (hΔT : 0 < ΔT) {M : ℕ} (hM : 1 ≤ M)
    (S : (ℝ → MoistState m) → (ℝ → MoistState m))
    (L : (ℝ → MoistState m) →ₗ[ℝ] (ℝ → MoistState m)) (δ : ℝ)
    (QNext : MoistState m) (qSub : ℕ → ℝ → MoistState m)
    (hchain : IsSSPSubstepChain S L δ (ΔT / M)
      (fun _ ↦ coupledStateProj m (mmfFeedback ΔT QNext (horizAvgState Lx (qSub 0))))
      (fun _ ↦ 0) M qSub)
    (hq0 : IsHorizIntegrableState Lx (qSub 0))
    (hS : ∀ k : Fin M,
      IsHorizIntegrableState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)))) :
    coupledStateProj m (horizAvgState Lx (qSub M)) = coupledStateProj m QNext +
      ∑ k : Fin M, (ΔT / M) •
        coupledStateProj m
          (horizAvgState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)))) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel := congrFun (sspSubstepChain_final_eq_zero_src hchain)
  let fb : MoistState m := coupledStateProj m (mmfFeedback ΔT QNext (horizAvgState Lx (qSub 0)))
  have hfb_int : IsHorizIntegrableState Lx (fun _ ↦ fb) := isHorizIntegrableState_const Lx fb
  have hterm_int : ∀ k ∈ (Finset.univ : Finset (Fin M)), IsHorizIntegrableState Lx
      (fun ξ ↦ (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb)) :=
    fun k _ ↦ ((hS k).add hfb_int).smul (ΔT / M)
  have hsum_int : IsHorizIntegrableState Lx (fun ξ ↦ ∑ k : Fin M,
      (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb)) :=
    IsHorizIntegrableState.sum Finset.univ Lx _ hterm_int
  have hfun : qSub M = fun ξ ↦ qSub 0 ξ + ∑ k : Fin M,
      (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb) := by
    ext ξ <;> simp [htel ξ, Finset.sum_apply, fb]
  rw [hfun, horizAvgState_add Lx hq0 hsum_int, horizAvgState_sum Finset.univ Lx _ hterm_int,
    map_add, map_sum]
  have heach : ∀ k : Fin M, coupledStateProj m (horizAvgState Lx
      (fun ξ ↦ (ΔT / M) • (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)) ξ + fb))) =
      (ΔT / M) • coupledStateProj m
        (horizAvgState Lx (imexTendencyOp S L δ (qSub k.val) (qSub (k.val + 1)))) +
        (ΔT / M) • fb := fun k ↦ by
    rw [horizAvgState_smul, horizAvgState_add Lx (hS k) hfb_int, horizAvgState_const hLx,
      map_smul, map_add]
    have hidem : coupledStateProj m fb = fb := coupledStateProj_idem _
    rw [hidem, smul_add]
  simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have hMfb : (M : ℝ) • ((ΔT / M) • fb) =
      coupledStateProj m QNext - coupledStateProj m (horizAvgState Lx (qSub 0)) := by
    rw [smul_smul, mul_div_cancel₀ ΔT hM_ne]; dsimp only [fb]
    rw [mmfFeedback_def, map_smul, map_sub, smul_smul, mul_one_div_cancel hΔT.ne', one_smul]
  rw [hMfb]; abel

/-! ### 4. Nonconforming Vertical Grid MMF Coupling -/

/-- Co-located LGL quadrature derivation of `mixedGramL2S`: evaluating the sub-element product of
$\tilde{\psi}_i(\tilde{\zeta})$ and $\hat{\psi}_j(s \tilde{\zeta} + o^{(k)})$ at the LGL nodes
collapses via Kronecker cardinality to `mixedGramL2S N nSL (k, i) j`, and agrees with the exact
integral whenever the coarse factor has polynomial degree at most $N - 1$. -/
theorem mixedGramL2S_eq_colocated_quad (N nSL : ℕ) (k : Fin nSL) (i j : Fin (N + 1)) :
    (∑ m : Fin (N + 1), Quadrature.gaussLobattoWeights N m *
        ((lglLagrangePoly N i).eval (Quadrature.gaussLobattoNodes N m) *
          (lglLagrangePoly N j).eval (subElemMap nSL k (Quadrature.gaussLobattoNodes N m)))) =
      mixedGramL2S N nSL (k, i) j := by
  rw [Finset.sum_eq_single i]
  · simp [mixedGramL2S_apply, mul_comm]
  · intro m _ hmi; simp [lglLagrangePoly_eval_node, hmi.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Co-located LGL quadrature derivation of `mixedGramS2L`: scaling by $s = 1 / N_{S/L}$ and
evaluating at the $k$-th sub-element LGL nodes yields `mixedGramS2L N nSL i (k, j)`. -/
theorem mixedGramS2L_eq_colocated_quad (N nSL : ℕ) (i : Fin (N + 1)) (k : Fin nSL)
    (j : Fin (N + 1)) :
    subElemScale nSL * (∑ m : Fin (N + 1), Quadrature.gaussLobattoWeights N m *
        ((lglLagrangePoly N i).eval (subElemMap nSL k (Quadrature.gaussLobattoNodes N m)) *
          (lglLagrangePoly N j).eval (Quadrature.gaussLobattoNodes N m))) =
      mixedGramS2L N nSL i (k, j) := by
  rw [Finset.sum_eq_single j]
  · simp only [lglLagrangePoly_eval_node, ↓reduceIte, mul_one, mixedGramS2L_apply]; ring
  · intro m _ hmj; simp [lglLagrangePoly_eval_node, hmj.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Componentwise `S → L` vertical projection of an SSP `MoistState m` column onto an LSP
element. -/
def projS2LMoistState {m : ℕ} (N nSL : ℕ)
    (qCol : Fin nSL × Fin (N + 1) → MoistState m) (i : Fin (N + 1)) : MoistState m where
  ρPrime := (projS2L N nSL *ᵥ fun kj ↦ (qCol kj).ρPrime) i
  vel := WithLp.toLp 2 fun r ↦ (projS2L N nSL *ᵥ fun kj ↦ (qCol kj).vel r) i
  θvPrime := (projS2L N nSL *ᵥ fun kj ↦ (qCol kj).θvPrime) i
  qvPrime := (projS2L N nSL *ᵥ fun kj ↦ (qCol kj).qvPrime) i
  qc := (projS2L N nSL *ᵥ fun kj ↦ (qCol kj).qc) i
  qr := (projS2L N nSL *ᵥ fun kj ↦ (qCol kj).qr) i

/-- Componentwise `L → S` vertical projection of an LSP `MoistState m` column onto SSP
sub-elements. -/
def projL2SMoistState {m : ℕ} (N nSL : ℕ)
    (QCol : Fin (N + 1) → MoistState m) (kj : Fin nSL × Fin (N + 1)) : MoistState m where
  ρPrime := (projL2S N nSL *ᵥ fun j ↦ (QCol j).ρPrime) kj
  vel := WithLp.toLp 2 fun r ↦ (projL2S N nSL *ᵥ fun j ↦ (QCol j).vel r) kj
  θvPrime := (projL2S N nSL *ᵥ fun j ↦ (QCol j).θvPrime) kj
  qvPrime := (projL2S N nSL *ᵥ fun j ↦ (QCol j).qvPrime) kj
  qc := (projL2S N nSL *ᵥ fun j ↦ (QCol j).qc) kj
  qr := (projL2S N nSL *ᵥ fun j ↦ (QCol j).qr) kj

/-- Composite nonconforming `S → L` MMF column operator: horizontally averages the 2D SSP field at
each vertical sub-element node and projects onto the parent LSP vertical element via `projS2L`. -/
def nonconformingColumnAvgS2L {m : ℕ} (N nSL : ℕ) (Lx : ℝ)
    (q : (Fin nSL × Fin (N + 1)) → ℝ → MoistState m) : Fin (N + 1) → MoistState m :=
  projS2LMoistState N nSL (fun kj ↦ horizAvgState Lx (q kj))

/-- In the vertically conforming case `nSL = 1`, `nonconformingColumnAvgS2L` and
`projL2SMoistState` reduce identically to node-wise horizontal averaging and identity transfer. -/
theorem nonconformingColumnAvgS2L_conforming_one {m N : ℕ} (hN : 1 ≤ N) (Lx : ℝ)
    (q : (Fin 1 × Fin (N + 1)) → ℝ → MoistState m)
    (Q : Fin (N + 1) → MoistState m) (i : Fin (N + 1)) :
    nonconformingColumnAvgS2L N 1 Lx q i = horizAvgState Lx (q (0, i)) ∧
      projL2SMoistState N 1 Q (0, i) = Q i := by
  obtain ⟨hL, hS, _, _⟩ := projS2L_projL2S_conforming_one hN
  exact ⟨by ext <;> simp [nonconformingColumnAvgS2L, projS2LMoistState, hS],
    by ext <;> simp [projL2SMoistState, hL]⟩

/-- **Nonconforming vertical MMF coupling preservation**: when an LSP column variable `QNext` of
polynomial degree at most $N - 1$ drives `M` sub-steps of a nonconforming SSP column ($N_{S/L} \ge
1$) via projected feedback `(projL2S QNext - ⟨q⁰⟩) / ΔT` and the horizontally averaged SSP
internal tendency vanishes at each SSP node, projecting the horizontally averaged SSP state back
to the LSP column via `nonconformingColumnAvgS2L` recovers `QNext` at every LSP node. -/
theorem nonconforming_mmf_roundtrip_coupling {m N nSL : ℕ} (hN : 1 ≤ N) (hnSL : 1 ≤ nSL)
    {Lx ΔT : ℝ} (hLx : 0 < Lx) (hΔT : 0 < ΔT) {M : ℕ} (hM : 1 ≤ M)
    (S : (Fin nSL × Fin (N + 1)) → (ℝ → MoistState m) → (ℝ → MoistState m))
    (L : (Fin nSL × Fin (N + 1)) → (ℝ → MoistState m) →ₗ[ℝ] (ℝ → MoistState m)) (δ : ℝ)
    (pθ : ℝ[X]) (hpθ : pθ.natDegree ≤ N - 1)
    (QNext : Fin (N + 1) → MoistState m)
    (hQθ : ∀ j : Fin (N + 1), (QNext j).θvPrime = pθ.eval (Quadrature.gaussLobattoNodes N j))
    (qSub : (Fin nSL × Fin (N + 1)) → ℕ → ℝ → MoistState m)
    (hchain : ∀ kj, IsSSPSubstepChain (S kj) (L kj) δ (ΔT / M)
      (fun _ ↦ mmfFeedback ΔT (projL2SMoistState N nSL QNext kj) (horizAvgState Lx (qSub kj 0)))
      (fun _ ↦ 0) M (qSub kj))
    (hq0 : ∀ kj, IsHorizIntegrableState Lx (qSub kj 0))
    (hS : ∀ kj (k : Fin M), IsHorizIntegrableState Lx
      (imexTendencyOp (S kj) (L kj) δ (qSub kj k.val) (qSub kj (k.val + 1))))
    (hzero : ∀ kj, ∑ k : Fin M, (ΔT / M) •
      horizAvgState Lx
        (imexTendencyOp (S kj) (L kj) δ (qSub kj k.val) (qSub kj (k.val + 1))) = 0) :
    ∀ i : Fin (N + 1),
      (nonconformingColumnAvgS2L N nSL Lx (fun kj ↦ qSub kj M) i).θvPrime =
        (QNext i).θvPrime := by
  intro i
  have hkj : ∀ kj, (horizAvgState Lx (qSub kj M)).θvPrime =
      (projL2S N nSL *ᵥ fun j ↦ pθ.eval (Quadrature.gaussLobattoNodes N j)) kj := fun kj ↦ by
    have hstep := horizAvgState_sspStep_eq hLx hΔT hM (S kj) (L kj) δ
      (projL2SMoistState N nSL QNext kj) (qSub kj) (hchain kj) (hq0 kj) (hS kj)
    rw [hzero kj, add_zero] at hstep
    simpa [projL2SMoistState, hQθ] using congrArg MoistState.θvPrime hstep
  change (projS2L N nSL *ᵥ fun kj ↦ (horizAvgState Lx (qSub kj M)).θvPrime) i = (QNext i).θvPrime
  simp_rw [hkj, hQθ]
  exact congrFun (projS2L_mulVec_projL2S_mulVec_eval_poly hN hnSL hpθ) i

/-! ### 5. Exact Coupling-Vanishing Characterization and Moist Navier–Stokes Counterexample -/

/-- For $\Delta T \neq 0$, the large-scale forcing term `mmfForcing ΔT Q (horizAvgState Lx q)`
vanishes if and only if the column coupling condition
$\mathbf{Q}^n = \langle \mathbf{q}^n \rangle$ holds at step $n$. -/
theorem mmfForcing_eq_zero_iff {m : ℕ} {ΔT : ℝ} (hΔT : ΔT ≠ 0) (Lx : ℝ)
    (Q : MoistState m) (q : ℝ → MoistState m) :
    mmfForcing ΔT Q (horizAvgState Lx q) = 0 ↔ IsColumnCoupled Lx Q q := by
  rw [mmfForcing_def, smul_eq_zero_iff_right (one_div_ne_zero hΔT), sub_eq_zero,
    isColumnCoupled_iff, eq_comm]

/-- **Sharp characterization of feedback vanishing under exact coupling**: when $\Delta T \neq 0$
and the coupling condition $\mathbf{Q}^k = \langle \mathbf{q}^k \rangle$ holds at both steps $n$
and $n + 1$, the staggered feedback `mmfFeedback ΔT QNext (horizAvgState Lx q)` vanishes if and
only if $\mathbf{Q}^{n+1} = \mathbf{Q}^n$ (stationary LSP state across step $n \to n + 1$),
whereas the same-time relaxation `mmfFeedback ΔT QNext (horizAvgState Lx qNext)` vanishes
unconditionally. -/
theorem mmfFeedback_eq_zero_iff_of_coupled {m : ℕ} {ΔT : ℝ} (hΔT : ΔT ≠ 0) (Lx : ℝ)
    {Q QNext : MoistState m} {q qNext : ℝ → MoistState m}
    (hc : IsColumnCoupled Lx Q q) (hcNext : IsColumnCoupled Lx QNext qNext) :
    (mmfFeedback ΔT QNext (horizAvgState Lx q) = 0 ↔ QNext = Q) ∧
      mmfFeedback ΔT QNext (horizAvgState Lx qNext) = 0 := by
  rw [isColumnCoupled_iff] at hc hcNext
  exact ⟨by rw [mmfFeedback_def, ← hc, smul_eq_zero_iff_right (one_div_ne_zero hΔT), sub_eq_zero],
    by rw [mmfFeedback_def, ← hcNext, sub_self, smul_zero]⟩

/-- Smooth 2D moist atmospheric horizontal advection wave
$\mathbf{Q}(t, X, Z) = (0, u_0 \mathbf{e}_0, a (u_0 t - X), 0, 0, 0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def advectedThermalLSP (u₀ a t : ℝ) (X : EuclideanSpace ℝ (Fin 2)) : MoistState 1 :=
  ⟨0, u₀ • EuclideanSpace.single 0 1, a * (u₀ * t - X 0), 0, 0, 0⟩

/-- Horizontally uniform (`L_x`-periodic) 2D SSP sub-step state attached to column $X_0$,
matching `advectedThermalLSP` at $t = n \Delta T + m \Delta t$. -/
def advectedThermalSSPSub (u₀ a X₀ ΔT Δt : ℝ) (n m : ℕ)
    (_x : EuclideanSpace ℝ (Fin 2)) : MoistState 1 :=
  ⟨0, u₀ • EuclideanSpace.single 0 1, a * (u₀ * ((n : ℝ) * ΔT + (m : ℝ) * Δt) - X₀), 0, 0, 0⟩

private theorem moistTendencyOp_const_horiz_wind_affine_theta
    (params : MoistParameters) (ρs H θvs u₀ c₀ c₁ : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    moistTendencyOp params (isothermalReferenceAtmosphere ρs params.g H θvs) 0 0
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (⟨0, u₀ • EuclideanSpace.single 0 1, c₀ + c₁ * y 0, 0, 0, 0⟩ : MoistState 1)) X =
      ⟨0, 0, -c₁ * u₀, 0, 0, 0⟩ := by
  let ref := isothermalReferenceAtmosphere ρs params.g H θvs
  let v₀ : EuclideanSpace ℝ (Fin 2) := u₀ • EuclideanSpace.single 0 1
  have hρ_deriv : ∀ z : ℝ,
      HasDerivAt (isothermalDensity ρs H) (isothermalDensity ρs H z * (-1 / H)) z := fun z ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ ρs * Real.exp (-w / H))
        (ρs * (Real.exp (-z / H) * (-1 / H))) z :=
      (((hasDerivAt_id z).neg.div_const H).exp).const_mul ρs
    have hfn : isothermalDensity ρs H = fun w : ℝ ↦ ρs * Real.exp (-w / H) :=
      funext (isothermalDensity_def ρs H)
    rw [hfn]; dsimp only; rw [mul_assoc]; exact hd
  have hρ_lift_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ isothermalDensity ρs H (y 1)) X := by
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) 1
    exact ((hρ_deriv (X 1)).comp_hasFDerivAt X p1.hasFDerivAt).differentiableAt
  have hdiv : spatialDiv (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (isothermalDensity ρs H (y 1) + 0) • v₀) X = 0 := by
    simp only [add_zero]
    rw [spatialDiv_smul hρ_lift_diff (differentiableAt_const v₀), spatialDiv_const, mul_zero,
      add_zero]
    have hgrad := gradient_verticalLift (m := 1) (hρ_deriv (X (Fin.last 1)))
    change ⟪gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
      isothermalDensity ρs H (y (Fin.last 1))) X, v₀⟫_ℝ = 0
    rw [hgrad, inner_smul_left, inner_verticalUnitVec_left]; simp [v₀, Fin.last]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) 0
  have hθ_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ θvs + (c₀ + c₁ * z 0)) (c₁ • p0) y :=
    fun _ ↦ ((p0.hasFDerivAt.const_mul c₁).const_add c₀).const_add θvs
  have hθ_conv : convectiveScalar (fun _ ↦ v₀)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ θvs + (c₀ + c₁ * y 0)) X = c₁ * u₀ := by
    rw [convectiveScalar_def, (hθ_fderiv X).fderiv]; simp [v₀, p0]; ring
  have hθ_lap : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + c₁ * y 0) X = 0 :=
    laplacian_const_add_mul_coord c₀ c₁ 0 X
  have hb : buoyancyVec params ref
      (⟨0, v₀, c₀ + c₁ * X 0, 0, 0, 0⟩ : MoistState 1) (X (Fin.last 1)) = 0 := by
    rw [buoyancyVec_def]; simp
  have hgrad0 : gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) X = 0 := by
    rw [Pi.zero_def]; exact gradient_fun_const X 0
  have hlap_v : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ v₀) X = 0 :=
    congrFun InnerProductSpace.laplacian_const X
  have hlap0 : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) X = 0 :=
    congrFun InnerProductSpace.laplacian_const X
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  ext i
  · rw [moistTendencyOp_ρPrime]; simp only [isothermalReferenceAtmosphere_ρ₀, hlast]
    exact neg_eq_zero.mpr hdiv
  · have hvel := moistTendencyOp_vel params ref 0 0
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (⟨0, v₀, c₀ + c₁ * y 0, 0, 0, 0⟩ : MoistState 1)) X
    rw [hb, hgrad0] at hvel; dsimp only at hvel; rw [hlap_v] at hvel
    simp only [convectiveVec_const, neg_zero, smul_zero, sub_zero, add_zero] at hvel
    exact congrFun (congrArg WithLp.ofLp hvel) i
  · rw [moistTendencyOp_θvPrime]
    simp only [isothermalReferenceAtmosphere_θv₀, Pi.zero_apply,
      MicrophysicsTendency.zero_sThetaV, add_zero]
    change -convectiveScalar (fun _ ↦ v₀)
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ θvs + (c₀ + c₁ * y 0)) X +
      params.ν * Laplacian.laplacian
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + c₁ * y 0) X = -c₁ * u₀
    rw [hθ_conv, hθ_lap]; ring
  · rw [moistTendencyOp_qvPrime]; simp [hlap0]
  · rw [moistTendencyOp_qc]; simp [hlap0]
  · rw [moistTendencyOp_qr]; simp [hlap0]

private theorem isSpatiallyRegularMoistField_const_horiz_wind_affine_theta
    (params : MoistParameters) (ρs H θvs u₀ c₀ c₁ : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    IsSpatiallyRegularMoistField (isothermalReferenceAtmosphere ρs params.g H θvs) 0
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (⟨0, u₀ • EuclideanSpace.single 0 1, c₀ + c₁ * y 0, 0, 0, 0⟩ : MoistState 1)) X := by
  rw [isSpatiallyRegularMoistField_iff]
  simp only [isothermalReferenceAtmosphere_ρ₀, isothermalReferenceAtmosphere_θv₀,
    isothermalReferenceAtmosphere_qv₀, Pi.zero_def]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) 0
  exact ⟨differentiableAt_isothermalDensity ρs H _, differentiableAt_const θvs,
    differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ),
    differentiableAt_const (0 : ℝ), contDiffAt_const,
    contDiffAt_const.add (contDiffAt_const.mul p0.contDiff.contDiffAt),
    contDiffAt_const, contDiffAt_const, contDiffAt_const⟩

/-- `advectedThermalLSP` is an exact smooth solution of the continuum nonhydrostatic moist
Navier–Stokes equations (`IsMoistEvolution`) on `squallDomain` above the hydrostatic isothermal
reference atmosphere for all `ρs > 0`, `H : ℝ`, and `tf : ℝ`. -/
theorem isMoistEvolution_advectedThermalLSP (params : MoistParameters) {ρs : ℝ}
    (hρs : 0 < ρs) (H θvs u₀ a tf : ℝ) :
    IsMoistEvolution params (isothermalReferenceAtmosphere ρs params.g H θvs)
      (squallDomain : Set (EuclideanSpace ℝ (Fin 2))) tf 0 0 (advectedThermalLSP u₀ a) := by
  rw [isMoistEvolution_iff]; intro t _ X _; dsimp only
  have hEq : advectedThermalLSP u₀ a t = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (⟨0, u₀ • EuclideanSpace.single 0 1, (a * u₀ * t) + (-a) * y 0,
        0, 0, 0⟩ : MoistState 1) := by
    ext y <;> simp [advectedThermalLSP]; ring
  have hreg : IsSpatiallyRegularMoistField
      (isothermalReferenceAtmosphere ρs params.g H θvs) 0 (advectedThermalLSP u₀ a t) X := by
    rw [hEq]
    exact isSpatiallyRegularMoistField_const_horiz_wind_affine_theta
      params ρs H θvs u₀ (a * u₀ * t) (-a) X
  have hS : moistTendencyOp params (isothermalReferenceAtmosphere ρs params.g H θvs) 0 0
      (advectedThermalLSP u₀ a t) X = ⟨0, 0, a * u₀, 0, 0, 0⟩ := by
    rw [hEq, moistTendencyOp_const_horiz_wind_affine_theta params ρs H θvs u₀ (a * u₀ * t) (-a) X]
    ext <;> simp
  simp only [Pi.zero_apply, hS, isothermalReferenceAtmosphere_ρ₀, advectedThermalLSP, add_zero]
  have hθ_deriv : HasDerivAt (fun τ : ℝ ↦ a * (u₀ * τ - X 0)) (a * u₀) t := by
    simpa [mul_assoc] using (((hasDerivAt_id t).const_mul u₀).sub_const (X 0)).const_mul a
  exact ⟨hreg, isothermalDensity_pos hρs H _,
    hasDerivAt_const t (0 : ℝ), hasDerivAt_const t _, hθ_deriv,
    hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩

/-- Non-vacuous intended-domain instantiation of `IsContinuousMMFEvolution` on `squallDomain`
above the hydrostatic isothermal reference atmosphere (`ρs > 0`, `H ≠ 0`, `Lx > 0`): the smooth
advection wave `advectedThermalLSP u₀ a` coupled to horizontally uniform column SSP fields driven
by selective large-scale tendency feedback satisfies hydrostatic balance, exact column coupling
`IsColumnCoupled Lx`, and classical coupled PDE evolution `IsContinuousMMFEvolution`. -/
theorem isContinuousMMFEvolution_advectedThermal (params : MoistParameters)
    {ρs H Lx : ℝ} (hρs : 0 < ρs) (hH : H ≠ 0) (hLx : 0 < Lx) (θvs u₀ a tf : ℝ) :
    let ref := isothermalReferenceAtmosphere ρs params.g H θvs
    let q : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → MoistState 1 :=
      fun X₀ t _x ↦ advectedThermalLSP u₀ a t X₀
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → MoistState 1 :=
      fun _X₀ _t _x ↦ coupledStateProj 1 ⟨0, 0, a * u₀, 0, 0, 0⟩
    IsHydrostaticBalance params.g ref.p₀ ref.ρ₀ ∧
      (squallDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      (∀ X₀ ∈ squallDomain, ∀ t : ℝ,
        IsColumnCoupled Lx (advectedThermalLSP u₀ a t X₀)
          (fun ξ ↦ q X₀ t (WithLp.toLp 2 ![ξ, X₀ 1]))) ∧
      IsContinuousMMFEvolution params ref
        (squallDomain : Set (EuclideanSpace ℝ (Fin 2)))
        (squallDomain : Set (EuclideanSpace ℝ (Fin 2))) tf
        0 0 (advectedThermalLSP u₀ a)
        (fun _ ↦ 0) (fun _ ↦ 0) f q := by
  dsimp only
  have hbal : IsHydrostaticBalance params.g
      (isothermalReferenceAtmosphere ρs params.g H θvs).p₀
      (isothermalReferenceAtmosphere ρs params.g H θvs).ρ₀ := by
    simp only [isothermalReferenceAtmosphere_p₀, isothermalReferenceAtmosphere_ρ₀]
    exact isHydrostaticBalance_isothermal ρs params.g hH
  refine ⟨hbal, squallBenchmark_nondegenerate.1,
    fun X₀ _ t ↦ by rw [isColumnCoupled_iff, horizAvgState_const hLx], ?_⟩
  rw [isContinuousMMFEvolution_iff]
  refine ⟨fun t ht X hX ↦ ?_, fun X₀ t _ x _ ↦ ?_⟩
  · simpa [lspCoupledTendencyOp] using isMoistEvolution_iff.mp
      (isMoistEvolution_advectedThermalLSP params hρs H θvs u₀ a tf) t ht X hX
  · dsimp only; simp only [Pi.zero_apply]
    have hEq : (fun _x : EuclideanSpace ℝ (Fin 2) ↦ advectedThermalLSP u₀ a t X₀) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          (⟨0, u₀ • EuclideanSpace.single 0 1, a * (u₀ * t - X₀ 0) + 0 * y 0,
            0, 0, 0⟩ : MoistState 1) := by ext y <;> simp [advectedThermalLSP]
    have hreg : IsSpatiallyRegularMoistField
        (isothermalReferenceAtmosphere ρs params.g H θvs) 0
        (fun _x : EuclideanSpace ℝ (Fin 2) ↦ advectedThermalLSP u₀ a t X₀) x := by
      rw [hEq]
      exact isSpatiallyRegularMoistField_const_horiz_wind_affine_theta
        params ρs H θvs u₀ (a * (u₀ * t - X₀ 0)) 0 x
    have hS0 : moistTendencyOp params (isothermalReferenceAtmosphere ρs params.g H θvs) 0 0
        (fun _x : EuclideanSpace ℝ (Fin 2) ↦ advectedThermalLSP u₀ a t X₀) x = 0 := by
      rw [hEq, moistTendencyOp_const_horiz_wind_affine_theta]; ext <;> simp
    have hSS : sspCoupledTendencyOp params (isothermalReferenceAtmosphere ρs params.g H θvs) 0 0
        (fun _x ↦ coupledStateProj 1 ⟨0, 0, a * u₀, 0, 0, 0⟩)
        (fun _x ↦ advectedThermalLSP u₀ a t X₀) x = ⟨0, 0, a * u₀, 0, 0, 0⟩ := by
      rw [sspCoupledTendencyOp, hS0, zero_add]; ext <;> simp
    have hθ_deriv : HasDerivAt (fun τ : ℝ ↦ a * (u₀ * τ - X₀ 0)) (a * u₀) t := by
      simpa [mul_assoc] using (((hasDerivAt_id t).const_mul u₀).sub_const (X₀ 0)).const_mul a
    rw [hSS]; simp only [isothermalReferenceAtmosphere_ρ₀, advectedThermalLSP, add_zero]
    exact ⟨hreg, isothermalDensity_pos hρs H _,
      hasDerivAt_const t (0 : ℝ), hasDerivAt_const t _, hθ_deriv,
      hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩

/-- **Moist Navier–Stokes counterexample to simultaneous vanishing of forcing and feedback**: on
`squallDomain` with `standardMoistParameters`, hydrostatic `isothermalReferenceAtmosphere`,
periodic SSP width `Lx = 8000` m, LSP step `ΔT = 2` s, and `M = 10` SSP sub-steps (`Δt = 0.2` s),
there exist smooth LSP and horizontally periodic SSP trajectories evolving under `moistTendencyOp`
such that at every step `n : ℕ` and every interior point `X₀ ∈ squallDomain`:
1. Exact column coupling `IsColumnCoupled 8000` holds at every time step `n`;
2. Both the coupled LSP update (`IsLSPIMEXStep`) and the 10-substep SSP loop (`IsSSPSubstepChain`)
   hold under both full coupling and selective variable coupling (`coupledStateProj 1`);
3. The large-scale forcing `mmfForcing` vanishes at every step `n`;
4. Yet the small-scale staggered feedback `mmfFeedback` is strictly non-zero at every step `n`. -/
theorem exists_coupled_moistPDE_trajectory_feedback_ne_zero :
    let ref := isothermalReferenceAtmosphere 1 standardMoistParameters.g 8000 300
    let Lx : ℝ := 8000
    let M : ℕ := 10
    let ΔT : ℝ := 2
    let Δt : ℝ := ΔT / M
    IsHydrostaticBalance standardMoistParameters.g ref.p₀ ref.ρ₀ ∧
      ∃ (Q : ℕ → EuclideanSpace ℝ (Fin 2) → MoistState 1)
        (qSub : EuclideanSpace ℝ (Fin 2) → ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → MoistState 1),
        (squallDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
        (∀ X₀ ∈ squallDomain, ∀ n : ℕ,
          (∀ m ≤ M, ∀ z : ℝ,
            Function.Periodic (fun ξ : ℝ ↦ qSub X₀ n m (WithLp.toLp 2 ![ξ, z])) Lx) ∧
          qSub X₀ n M = qSub X₀ (n + 1) 0 ∧
          IsColumnCoupled Lx (Q n X₀)
            (fun ξ ↦ qSub X₀ n 0 (WithLp.toLp 2 ![ξ, X₀ 1])) ∧
          IsLSPIMEXStep
            (moistTendencyOp standardMoistParameters ref 0 0) 0 0 ΔT
            (Q n) (fun X ↦ horizAvgState Lx (fun ξ ↦ qSub X n 0 (WithLp.toLp 2 ![ξ, X 1])))
            (Q (n + 1)) ∧
          IsSSPSubstepChain
            (moistTendencyOp standardMoistParameters ref 0 0) 0 0 Δt
            (fun _ ↦ coupledStateProj 1 (mmfFeedback ΔT (Q (n + 1) X₀)
              (horizAvgState Lx (fun ξ ↦ qSub X₀ n 0 (WithLp.toLp 2 ![ξ, X₀ 1])))))
            (fun _ ↦ 0) M (qSub X₀ n) ∧
          mmfForcing ΔT (Q n X₀)
            (horizAvgState Lx (fun ξ ↦ qSub X₀ n 0 (WithLp.toLp 2 ![ξ, X₀ 1]))) = 0 ∧
          mmfFeedback ΔT (Q (n + 1) X₀)
            (horizAvgState Lx (fun ξ ↦ qSub X₀ n 0 (WithLp.toLp 2 ![ξ, X₀ 1]))) ≠ 0) := by
  dsimp only
  let ref := isothermalReferenceAtmosphere 1 standardMoistParameters.g 8000 300
  have hH : (8000 : ℝ) ≠ 0 := by norm_num
  have hbal : IsHydrostaticBalance standardMoistParameters.g ref.p₀ ref.ρ₀ := by
    simp only [ref, isothermalReferenceAtmosphere_p₀, isothermalReferenceAtmosphere_ρ₀]
    exact isHydrostaticBalance_isothermal 1 standardMoistParameters.g hH
  refine ⟨hbal, fun n ↦ advectedThermalLSP 10 1 (n * 2),
    fun X₀ n m ↦ advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n m,
    squallBenchmark_nondegenerate.1, ?_⟩
  intro X₀ _ n
  have hLx : (0 : ℝ) < 8000 := by norm_num
  have havg : (fun X : EuclideanSpace ℝ (Fin 2) ↦
      horizAvgState 8000 (fun ξ ↦
        advectedThermalSSPSub 10 1 (X 0) 2 (2 / 10) n 0 (WithLp.toLp 2 ![ξ, X 1]))) =
      advectedThermalLSP 10 1 (n * 2) := by
    funext X
    have hc : (fun ξ : ℝ ↦
        advectedThermalSSPSub 10 1 (X 0) 2 (2 / 10) n 0 (WithLp.toLp 2 ![ξ, X 1])) =
        fun _ ↦ advectedThermalLSP 10 1 (n * 2) X := by
      ext ξ <;> simp [advectedThermalSSPSub, advectedThermalLSP]
    rw [hc, horizAvgState_const hLx]
  have havgX₀ : horizAvgState 8000 (fun ξ ↦
      advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n 0 (WithLp.toLp 2 ![ξ, X₀ 1])) =
      advectedThermalLSP 10 1 (n * 2) X₀ := congrFun havg X₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ z ξ; rfl
  · ext x <;> simp [advectedThermalSSPSub]; ring
  · rw [isColumnCoupled_iff, havgX₀]
  · rw [isLSPIMEXStep_iff, havg, mmfForcing_def, sub_self, smul_zero, add_zero,
      imexTendencyOp_zero]
    funext X
    have hEq : advectedThermalLSP 10 1 (n * 2) = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (⟨0, (10 : ℝ) • EuclideanSpace.single 0 1, (10 * ((n : ℝ) * 2)) + (-1) * y 0,
          0, 0, 0⟩ : MoistState 1) := by ext y <;> simp [advectedThermalLSP]; ring
    have hS : moistTendencyOp standardMoistParameters ref 0 0
        (advectedThermalLSP 10 1 (n * 2)) X = ⟨0, 0, 10, 0, 0, 0⟩ := by
      rw [hEq]
      simpa [ref] using moistTendencyOp_const_horiz_wind_affine_theta standardMoistParameters 1
        8000 300 10 (10 * ((n : ℝ) * 2)) (-1) X
    change advectedThermalLSP 10 1 (((n + 1 : ℕ) : ℝ) * 2) X =
      advectedThermalLSP 10 1 ((n : ℝ) * 2) X +
        (2 : ℝ) • moistTendencyOp standardMoistParameters ref 0 0
          (advectedThermalLSP 10 1 ((n : ℝ) * 2)) X
    rw [hS]; ext <;> simp [advectedThermalLSP, Nat.cast_add]; ring
  · intro m _
    rw [imexTendencyOp_zero, smul_zero, add_zero, havgX₀]
    have hfb : coupledStateProj 1 (mmfFeedback (2 : ℝ)
        (advectedThermalLSP 10 1 (((n + 1 : ℕ) : ℝ) * 2) X₀)
        (advectedThermalLSP 10 1 ((n : ℝ) * 2) X₀)) = ⟨0, 0, 10, 0, 0, 0⟩ := by
      ext <;> simp [mmfFeedback_def, advectedThermalLSP]; ring
    funext x
    have hEq : advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n m =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          (⟨0, (10 : ℝ) • EuclideanSpace.single 0 1,
            (10 * ((n : ℝ) * 2 + (m : ℝ) * (2 / 10)) - X₀ 0) + 0 * y 0,
            0, 0, 0⟩ : MoistState 1) := by ext y <;> simp [advectedThermalSSPSub]
    have hS0 : moistTendencyOp standardMoistParameters ref 0 0
        (advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n m) x = 0 := by
      rw [hEq]; dsimp only [ref]; rw [moistTendencyOp_const_horiz_wind_affine_theta]; ext <;> simp
    change advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n (m + 1) x =
      advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n m x +
        (2 / 10 : ℝ) • (moistTendencyOp standardMoistParameters ref 0 0
          (advectedThermalSSPSub 10 1 (X₀ 0) 2 (2 / 10) n m) x +
          coupledStateProj 1 (mmfFeedback 2
            (advectedThermalLSP 10 1 (((n + 1 : ℕ) : ℝ) * 2) X₀)
            (advectedThermalLSP 10 1 ((n : ℝ) * 2) X₀)))
    rw [hS0, hfb, zero_add]; ext <;> simp [advectedThermalSSPSub, Nat.cast_add]; ring
  · rw [havgX₀, mmfForcing_def, sub_self, smul_zero]
  · rw [havgX₀]; intro hzero
    have hθ := congrArg MoistState.θvPrime hzero
    simp only [mmfFeedback_def, MoistState.smul_θvPrime, MoistState.sub_θvPrime,
      advectedThermalLSP, Nat.cast_add, Nat.cast_one, MoistState.zero_θvPrime] at hθ
    linarith

end Papers.arxiv_2407_05927
