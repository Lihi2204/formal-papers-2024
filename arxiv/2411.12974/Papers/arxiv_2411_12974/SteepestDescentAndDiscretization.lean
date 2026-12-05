module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewa Kim, Demetrio Labate, Kamrun Mily,
   Annalisa Quaini, "Data driven learning to enhance a kinetic model of distressed crowd
   dynamics", arXiv:2411.12974 (v1), https://arxiv.org/abs/2411.12974. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2411_12974.BenchmarkConfigurations
public import Papers.arxiv_2411_12974.DomainAndKinematics
public import Papers.arxiv_2411_12974.KineticForwardAndInverse
public import Papers.arxiv_2411_12974.TransitionOperators
public import Papers.arxiv_2411_12974.VariationalKKT

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steepest-Descent Algorithm and Structured Finite-Difference Discretization

Formalization of the steepest-descent optimization algorithm, fixed-point equivalence with the
time-discrete KKT system, structured rectangular finite-difference grid $[0, L] \times [0, H]$,
adjoint cell-average integral discrepancy counterexample and cell-Lagrangian repair, and joint
$N_d = 8$ KKT and CFL evolution witness from Sections 4 and 4.1 of Kim, Labate, Mily, and Quaini,
*Data driven learning to enhance a kinetic model of distressed crowd dynamics*
(`arXiv:2411.12974v1`).

## Main declarations

- **Steepest-descent algorithm**: `steepestDescentStateStep`, `steepestDescentAdjointStep`,
  `steepestDescentResidual`, `steepestDescentStressUpdate`, `steepestDescentStoppingNorm`,
  `steepestDescent_fixedPoint_iff_isTimeDiscreteKKT`.
- **Structured finite-difference mesh and cell-Lagrangian repair**: `StructuredRectMesh`,
  `fdAdjointCell`, `fdInteractionQuadVecDeriv`, `fdStressUpdate`, `cellAvg`,
  `cellAvg_globalAdjoint_eq`, `exists_cellAvg_globalAdjoint_ne_fdAdjointCell`, `cellLagrangian`,
  `hasGradientAt_cellLagrangian_state`, `hasDerivAt_cellLagrangian_control`.
- **Joint $N_d = 8$ KKT and CFL evolution witness**:
  `hasDerivAt_interactionQuadVec_eight_one_fifth`, `exists_benchmark_kkt_and_cfl_witness`.

## Source correspondence

Anchored to `arXiv.tex`:

- Section 4:
  - Steepest-descent iteration (`\label{eq:statek}`–`\label{eq:stop}`) and fixed-point equivalence
    with KKT: `steepestDescentStateStep`, `steepestDescentAdjointStep`, `steepestDescentResidual`,
    `steepestDescentStressUpdate`, `steepestDescentStoppingNorm`,
    `steepestDescent_fixedPoint_iff_isTimeDiscreteKKT`.
- Section 4.1:
  - Structured rectangular grid $[0, L] \times [0, H]$ (`\label{eq:adj_simpl}`–`\label{eq:2a}`):
    `StructuredRectMesh`, `fdAdjointCell`, `fdInteractionQuadVecDeriv`, `fdStressUpdate`,
    `cellAvg`, `cellAvg_globalAdjoint_eq`, `exists_cellAvg_globalAdjoint_ne_fdAdjointCell`,
    `cellLagrangian`, `hasGradientAt_cellLagrangian_state`, `hasDerivAt_cellLagrangian_control`.

## Formalization Notes

In `arXiv:2411.12974v1` (Section 4.1), the semi-discrete adjoint
$\lambda_{k+1}^i = -\Delta t \int_\Omega (\rho_{k+1} - \rho_v^{n+1})\,d\mathbf{x}$ is spatially
constant over $\Omega$, so its cell average on `cell_{pq}`
equals $-\Delta t \int_\Omega (\rho_{k+1} - \rho_v^{n+1})\,d\mathbf{x}$
(`cellAvg_globalAdjoint_eq`), rather than the cell-restricted integral `fdAdjointCell` on the next
display line (`exists_cellAvg_globalAdjoint_ne_fdAdjointCell`). Defining `cellLagrangian` restores
exact KKT stationarity (`hasGradientAt_cellLagrangian_state`, `hasDerivAt_cellLagrangian_control`)
for `fdAdjointCell` and `fdStressUpdate`.
-/

@[expose] public section

open scoped ENNReal Gradient InnerProductSpace

namespace Papers.arxiv_2411_12974

section SteepestDescentSection

/-! ### 1. Steepest-Descent Algorithm for the Time-Discrete Inverse Problem -/

/-- Step 1 of steepest descent: explicit solve `F_{k+1} = Δt (ρ^n b(f^n, ε_k) + g^n)`. -/
noncomputable def steepestDescentStateStep {N_d : ℕ} (dt ρ_n : ℝ)
    (b_k g_n : EuclideanSpace ℝ (Fin N_d)) : EuclideanSpace ℝ (Fin N_d) := dt • (ρ_n • b_k + g_n)

/-- Definitional equation for `steepestDescentStateStep`. -/
theorem steepestDescentStateStep_def {N_d : ℕ} (dt ρ_n : ℝ)
    (b_k g_n : EuclideanSpace ℝ (Fin N_d)) : steepestDescentStateStep dt ρ_n b_k g_n =
      dt • (ρ_n • b_k + g_n) := rfl

/-- Evaluation lemma for `steepestDescentStateStep`. -/
@[simp, grind =] theorem steepestDescentStateStep_apply {N_d : ℕ} (dt ρ_n : ℝ)
    (b_k g_n : EuclideanSpace ℝ (Fin N_d)) : steepestDescentStateStep dt ρ_n b_k g_n =
      dt • (ρ_n • b_k + g_n) := rfl

/-- Equivalence between `F_next = steepestDescentStateStep dt ρ_n b_k g_n` and the KKT state
equation `(1 / dt) • F_next - ρ_n • b_k - g_n = 0` when `dt ≠ 0`. -/
theorem steepestDescentStateStep_eq_iff {N_d : ℕ} {dt : ℝ} (hdt : dt ≠ 0) (ρ_n : ℝ)
    (b_k g_n F_next : EuclideanSpace ℝ (Fin N_d)) :
    F_next = steepestDescentStateStep dt ρ_n b_k g_n ↔ (1 / dt) • F_next - ρ_n • b_k - g_n = 0 := by
  rw [steepestDescentStateStep_def]; constructor
  · intro h; rw [h, smul_smul, one_div, inv_mul_cancel₀ hdt, one_smul]; abel
  · intro h
    have h1 : (1 / dt) • F_next = ρ_n • b_k + g_n := by
      ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin N_d) ↦ v i) h
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        PiLp.add_apply] at hi ⊢; linarith
    calc F_next = dt • ((1 / dt) • F_next) := by
          rw [smul_smul, one_div, mul_inv_cancel₀ hdt, one_smul]
      _ = dt • (ρ_n • b_k + g_n) := by rw [h1]

/-- Step 2 of steepest descent: semi-discrete adjoint `λ_{k+1}^i = -Δt ∫_Ω (ρ_{k+1} - ρ_v) dx`. -/
noncomputable def steepestDescentAdjointStep (N_d : ℕ) (W : WalkableDomain) (dt : ℝ)
    (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin N_d) :=
  WithLp.toLp 2 fun _ : Fin N_d ↦ -dt * (∫ x in W.domain, (ρ_k x - ρ_v x))

/-- Definitional equation for `steepestDescentAdjointStep`. -/
theorem steepestDescentAdjointStep_def (N_d : ℕ) (W : WalkableDomain) (dt : ℝ)
    (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) : steepestDescentAdjointStep N_d W dt ρ_k ρ_v =
      WithLp.toLp 2 fun _ : Fin N_d ↦ -dt * (∫ x in W.domain, (ρ_k x - ρ_v x)) := rfl

/-- Evaluation lemma for `steepestDescentAdjointStep`. -/
@[simp, grind =] theorem steepestDescentAdjointStep_apply (N_d : ℕ) (W : WalkableDomain) (dt : ℝ)
    (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) : steepestDescentAdjointStep N_d W dt ρ_k ρ_v =
      WithLp.toLp 2 fun _ : Fin N_d ↦ -dt * (∫ x in W.domain, (ρ_k x - ρ_v x)) := rfl

/-- Equivalence between `Λ_next = steepestDescentAdjointStep N_d W dt ρ_k ρ_v` and the KKT
adjoint equation when `dt ≠ 0`. -/
theorem steepestDescentAdjointStep_eq_iff {N_d : ℕ} (W : WalkableDomain)
    {dt : ℝ} (hdt : dt ≠ 0) (F_next : EuclideanSpace ℝ (Fin N_d))
    (ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) (Λ_next : EuclideanSpace ℝ (Fin N_d)) :
    Λ_next = steepestDescentAdjointStep N_d W dt
        (fun _ ↦ localDensity (F_next : Fin N_d → ℝ)) ρ_v ↔
      (∫ x in W.domain, (localDensity (F_next : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ_next = 0 := by
  rw [steepestDescentAdjointStep_def]; simp_rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one, PiLp.zero_apply]
  constructor
  · intro h; rw [h]; field_simp [hdt]; ring
  · intro h; field_simp [hdt] at h ⊢; linarith

/-- Sensitivity residual `ξ ∫_Ω (ε_k - ε_ref) dx - ρ^n (∂b/∂E)[ε_k] · λ_{k+1}`. -/
noncomputable def steepestDescentResidual {N_d : ℕ} (W : WalkableDomain)
    (ξ ρ_n E_k : ℝ) (ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b'_k Λ_next : EuclideanSpace ℝ (Fin N_d)) : ℝ :=
  ξ * (∫ x in W.domain, (E_k - ε_ref x)) - ρ_n * inner ℝ b'_k Λ_next

/-- Definitional equation for `steepestDescentResidual`. -/
theorem steepestDescentResidual_def {N_d : ℕ} (W : WalkableDomain) (ξ ρ_n E_k : ℝ)
    (ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b'_k Λ_next : EuclideanSpace ℝ (Fin N_d)) :
    steepestDescentResidual W ξ ρ_n E_k ε_ref b'_k Λ_next =
      ξ * (∫ x in W.domain, (E_k - ε_ref x)) - ρ_n * inner ℝ b'_k Λ_next := rfl

/-- Evaluation lemma for `steepestDescentResidual`. -/
@[simp, grind =] theorem steepestDescentResidual_apply {N_d : ℕ} (W : WalkableDomain)
    (ξ ρ_n E_k : ℝ) (ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b'_k Λ_next : EuclideanSpace ℝ (Fin N_d)) :
    steepestDescentResidual W ξ ρ_n E_k ε_ref b'_k Λ_next =
      ξ * (∫ x in W.domain, (E_k - ε_ref x)) - ρ_n * inner ℝ b'_k Λ_next := rfl

/-- `steepestDescentResidual` equals `deriv` of `discreteDotLagrangian` in `E`. -/
theorem steepestDescentResidual_eq_deriv {N_d : ℕ} (W : WalkableDomain)
    (ξ dt ρ_n : ℝ) (ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict W.domain))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b'_k : EuclideanSpace ℝ (Fin N_d)} {E_k : ℝ}
    (hb : HasDerivAt b b'_k E_k) (g_n F_next Λ_next : EuclideanSpace ℝ (Fin N_d)) :
    deriv (fun E' ↦ discreteDotLagrangian W ξ dt ρ_n ρ_v ε_ref b g_n F_next Λ_next E') E_k =
      steepestDescentResidual W ξ ρ_n E_k ε_ref b'_k Λ_next :=
  (hasDerivAt_discreteDotLagrangian_control W ξ dt ρ_n ρ_v hεref hb g_n F_next Λ_next).deriv

/-- Step 3 of steepest descent: `ε_{k+1} = ε_k + δ_{k+1} * res_k`. -/
def steepestDescentStressUpdate (δ_next E_k res_k : ℝ) : ℝ := E_k + δ_next * res_k

/-- Definitional equation for `steepestDescentStressUpdate`. -/
theorem steepestDescentStressUpdate_def (δ_next E_k res_k : ℝ) :
    steepestDescentStressUpdate δ_next E_k res_k = E_k + δ_next * res_k := rfl

/-- Evaluation lemma for `steepestDescentStressUpdate`. -/
@[simp, grind =] theorem steepestDescentStressUpdate_apply (δ_next E_k res_k : ℝ) :
    steepestDescentStressUpdate δ_next E_k res_k = E_k + δ_next * res_k := rfl

/-- Step 4 stopping functional `(1 / |Ω|) ‖res‖_{L^2(Ω)}` of steepest descent. -/
noncomputable def steepestDescentStoppingNorm (W : WalkableDomain)
    (res : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / MeasureTheory.volume.real W.domain) * Real.sqrt (∫ x in W.domain, (res x) ^ 2)

/-- Definitional equation for `steepestDescentStoppingNorm`. -/
theorem steepestDescentStoppingNorm_def (W : WalkableDomain) (res : EuclideanSpace ℝ (Fin 2) → ℝ) :
    steepestDescentStoppingNorm W res = (1 / MeasureTheory.volume.real W.domain) *
      Real.sqrt (∫ x in W.domain, (res x) ^ 2) := rfl

/-- Evaluation lemma for `steepestDescentStoppingNorm`. -/
@[simp, grind =] theorem steepestDescentStoppingNorm_apply (W : WalkableDomain)
    (res : EuclideanSpace ℝ (Fin 2) → ℝ) : steepestDescentStoppingNorm W res =
      (1 / MeasureTheory.volume.real W.domain) * Real.sqrt (∫ x in W.domain, (res x) ^ 2) := rfl

/-- Nonnegativity of `steepestDescentStoppingNorm`. -/
theorem steepestDescentStoppingNorm_nonneg (W : WalkableDomain)
    (res : EuclideanSpace ℝ (Fin 2) → ℝ) : 0 ≤ steepestDescentStoppingNorm W res := by
  rw [steepestDescentStoppingNorm_def]; positivity

/-- Evaluation of `steepestDescentStoppingNorm` on a constant residual `r : ℝ`. -/
theorem steepestDescentStoppingNorm_const_eq (W : WalkableDomain) (r : ℝ) :
    steepestDescentStoppingNorm W (fun _ ↦ r) = (Real.sqrt (MeasureTheory.volume.real W.domain) /
      MeasureTheory.volume.real W.domain) * |r| := by
  rw [steepestDescentStoppingNorm_def, MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.sqrt_mul MeasureTheory.measureReal_nonneg, Real.sqrt_sq_eq_abs]; ring

/-- On a domain of positive Lebesgue measure, `steepestDescentStoppingNorm W (fun _ ↦ r)`
vanishes if and only if `r = 0`. -/
theorem steepestDescentStoppingNorm_const_eq_zero_iff (W : WalkableDomain)
    (hvol : 0 < MeasureTheory.volume.real W.domain) (r : ℝ) :
    steepestDescentStoppingNorm W (fun _ ↦ r) = 0 ↔ r = 0 := by
  rw [steepestDescentStoppingNorm_const_eq, mul_eq_zero, div_eq_zero_iff, Real.sqrt_eq_zero']
  simp [not_le.mpr hvol, hvol.ne']

/-- Fixed-point equivalence between steepest descent (`dt ≠ 0`, `δ_next ≠ 0`) and
`IsTimeDiscreteKKT`. -/
theorem steepestDescent_fixedPoint_iff_isTimeDiscreteKKT {N_d : ℕ} (W : WalkableDomain)
    (ξ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ρ_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (b'_k : EuclideanSpace ℝ (Fin N_d))
    (g_n F_next Λ_next : EuclideanSpace ℝ (Fin N_d)) (E_k : ℝ) {δ_next : ℝ} (hδ : δ_next ≠ 0) :
    (F_next = steepestDescentStateStep dt ρ_n (b E_k) g_n ∧
      Λ_next = steepestDescentAdjointStep N_d W dt
        (fun _ ↦ localDensity (F_next : Fin N_d → ℝ)) ρ_v ∧
      steepestDescentStressUpdate δ_next E_k
        (steepestDescentResidual W ξ ρ_n E_k ε_ref b'_k Λ_next) = E_k) ↔
      IsTimeDiscreteKKT W ξ dt ρ_n ρ_v ε_ref b b'_k g_n F_next Λ_next E_k := by
  rw [steepestDescentStateStep_eq_iff hdt, steepestDescentAdjointStep_eq_iff W hdt,
    steepestDescentStressUpdate_def, steepestDescentResidual_def, isTimeDiscreteKKT_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h ↦ (mul_eq_zero.mp (by
    linarith : δ_next * (ξ * (∫ x in W.domain, (E_k - ε_ref x)) -
      ρ_n * inner ℝ b'_k Λ_next) = 0)).resolve_left hδ, fun h ↦ by rw [h, mul_zero, add_zero]⟩)

end SteepestDescentSection

section FiniteDifferenceDiscretizationSection

/-! ### 2. Structured Rectangular Finite-Difference Mesh and Adjoint Cell-Average Discrepancy -/

/-- Structured rectangular finite-difference mesh partitioning `[0, L] × [0, H]` (`L, H > 0`)
into `N_x × N_y` cells (`N_x, N_y ≥ 1`). -/
structure StructuredRectMesh where
  /-- Horizontal domain length `L > 0`. -/
  L : ℝ
  /-- Vertical domain height `H > 0`. -/
  H : ℝ
  /-- Number of horizontal mesh cells `N_x ≥ 1`. -/
  N_x : ℕ
  /-- Number of vertical mesh cells `N_y ≥ 1`. -/
  N_y : ℕ
  /-- Positivity of the horizontal domain length `L`. -/
  hL : 0 < L
  /-- Positivity of the vertical domain height `H`. -/
  hH : 0 < H
  /-- Positivity of the horizontal cell count `N_x`. -/
  hNx : 0 < N_x
  /-- Positivity of the vertical cell count `N_y`. -/
  hNy : 0 < N_y

namespace StructuredRectMesh

/-- Horizontal mesh step size `Δx = L / N_x`. -/
noncomputable def dx (M : StructuredRectMesh) : ℝ := M.L / M.N_x

/-- Definitional equation for `StructuredRectMesh.dx`. -/
theorem dx_def (M : StructuredRectMesh) : M.dx = M.L / M.N_x := rfl

/-- Positivity of `StructuredRectMesh.dx`. -/
theorem dx_pos (M : StructuredRectMesh) : 0 < M.dx := div_pos M.hL (Nat.cast_pos.mpr M.hNx)

/-- Nonvanishing of `StructuredRectMesh.dx`. -/
theorem dx_ne_zero (M : StructuredRectMesh) : M.dx ≠ 0 := M.dx_pos.ne'

/-- Vertical mesh step size `Δy = H / N_y`. -/
noncomputable def dy (M : StructuredRectMesh) : ℝ := M.H / M.N_y

/-- Definitional equation for `StructuredRectMesh.dy`. -/
theorem dy_def (M : StructuredRectMesh) : M.dy = M.H / M.N_y := rfl

/-- Positivity of `StructuredRectMesh.dy`. -/
theorem dy_pos (M : StructuredRectMesh) : 0 < M.dy := div_pos M.hH (Nat.cast_pos.mpr M.hNy)

/-- Nonvanishing of `StructuredRectMesh.dy`. -/
theorem dy_ne_zero (M : StructuredRectMesh) : M.dy ≠ 0 := M.dy_pos.ne'

/-- Horizontal grid node `x_p = p Δx`. -/
noncomputable def nodeX (M : StructuredRectMesh) (p : ℕ) : ℝ := p * M.dx

/-- Definitional equation for `StructuredRectMesh.nodeX`. -/
theorem nodeX_def (M : StructuredRectMesh) (p : ℕ) : M.nodeX p = p * M.dx := rfl

/-- Evaluation lemma for `StructuredRectMesh.nodeX`. -/
@[simp, grind =] theorem nodeX_apply (M : StructuredRectMesh) (p : ℕ) : M.nodeX p = p * M.dx := rfl

/-- Vertical grid node `y_q = q Δy`. -/
noncomputable def nodeY (M : StructuredRectMesh) (q : ℕ) : ℝ := q * M.dy

/-- Definitional equation for `StructuredRectMesh.nodeY`. -/
theorem nodeY_def (M : StructuredRectMesh) (q : ℕ) : M.nodeY q = q * M.dy := rfl

/-- Evaluation lemma for `StructuredRectMesh.nodeY`. -/
@[simp, grind =] theorem nodeY_apply (M : StructuredRectMesh) (q : ℕ) : M.nodeY q = q * M.dy := rfl

/-- Staggered horizontal cell interface `x_{p+1/2} = (p + 1/2) Δx`. -/
noncomputable def centerX (M : StructuredRectMesh) (p : ℕ) : ℝ := (p + (1 / 2 : ℝ)) * M.dx

/-- Definitional equation for `StructuredRectMesh.centerX`. -/
theorem centerX_def (M : StructuredRectMesh) (p : ℕ) : M.centerX p = (p + (1 / 2 : ℝ)) * M.dx := rfl

/-- Evaluation lemma for `StructuredRectMesh.centerX`. -/
@[simp, grind =] theorem centerX_apply (M : StructuredRectMesh) (p : ℕ) : M.centerX p =
    (p + (1 / 2 : ℝ)) * M.dx := rfl

/-- Identity `x_{p+1/2} = x_p + Δx / 2`. -/
theorem centerX_eq_nodeX_add (M : StructuredRectMesh) (p : ℕ) :
    M.centerX p = M.nodeX p + M.dx / 2 := by rw [centerX_def, nodeX_def]; ring

/-- Staggered vertical cell interface `y_{q+1/2} = (q + 1/2) Δy`. -/
noncomputable def centerY (M : StructuredRectMesh) (q : ℕ) : ℝ := (q + (1 / 2 : ℝ)) * M.dy

/-- Definitional equation for `StructuredRectMesh.centerY`. -/
theorem centerY_def (M : StructuredRectMesh) (q : ℕ) : M.centerY q = (q + (1 / 2 : ℝ)) * M.dy := rfl

/-- Evaluation lemma for `StructuredRectMesh.centerY`. -/
@[simp, grind =] theorem centerY_apply (M : StructuredRectMesh) (q : ℕ) : M.centerY q =
    (q + (1 / 2 : ℝ)) * M.dy := rfl

/-- Identity `y_{q+1/2} = y_q + Δy / 2`. -/
theorem centerY_eq_nodeY_add (M : StructuredRectMesh) (q : ℕ) :
    M.centerY q = M.nodeY q + M.dy / 2 := by rw [centerY_def, nodeY_def]; ring

/-- Left staggered horizontal cell interface `x_{p-1/2} = (p - 1/2) Δx`. -/
noncomputable def halfNodeX (M : StructuredRectMesh) (p : ℕ) : ℝ := (p - (1 / 2 : ℝ)) * M.dx

/-- Bottom staggered vertical cell interface `y_{q-1/2} = (q - 1/2) Δy`. -/
noncomputable def halfNodeY (M : StructuredRectMesh) (q : ℕ) : ℝ := (q - (1 / 2 : ℝ)) * M.dy

/-- Closed dual cell `[x_{p-1/2}, x_{p+1/2}] × [y_{q-1/2}, y_{q+1/2}]` centered at `(x_p, y_q)`. -/
def cellSet (M : StructuredRectMesh) (p q : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (M.halfNodeX p) (M.centerX p) ∧ x 1 ∈ Set.Icc (M.halfNodeY q) (M.centerY q)}

/-- Definitional equation for `StructuredRectMesh.cellSet`. -/
theorem cellSet_def (M : StructuredRectMesh) (p q : ℕ) : M.cellSet p q = {x |
    x 0 ∈ Set.Icc (M.halfNodeX p) (M.centerX p) ∧ x 1 ∈ Set.Icc (M.halfNodeY q) (M.centerY q)} :=
  rfl

/-- Membership characterization for `StructuredRectMesh.cellSet`. -/
@[simp, grind =] theorem mem_cellSet_iff (M : StructuredRectMesh) (p q : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : x ∈ M.cellSet p q ↔
      x 0 ∈ Set.Icc (M.halfNodeX p) (M.centerX p) ∧ x 1 ∈ Set.Icc (M.halfNodeY q) (M.centerY q) :=
  Iff.rfl

/-- Boundedness of every dual cell `M.cellSet p q`. -/
theorem isBounded_cellSet (M : StructuredRectMesh) (p q : ℕ) :
    Bornology.IsBounded (M.cellSet p q) := by
  set R : ℝ := max |M.halfNodeX p| |M.centerX p| + max |M.halfNodeY q| |M.centerY q|
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2 * R)).subset
    fun x hx ↦ ?_
  rw [mem_cellSet_iff] at hx
  have h0 : |x 0| ≤ R :=
    (abs_le_max_abs_abs hx.1.1 hx.1.2).trans (le_add_of_nonneg_right (by positivity))
  have h1 : |x 1| ≤ R :=
    (abs_le_max_abs_abs hx.2.1 hx.2.2).trans (le_add_of_nonneg_left (by positivity))
  have hR : 0 ≤ R := by positivity
  have hnorm_sq : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]

end StructuredRectMesh

private lemma volume_box_eq (I : ℝ → ℝ → Set ℝ) (hI_meas : ∀ u v : ℝ, MeasurableSet (I u v))
    (hI_vol : ∀ u v : ℝ, u ≤ v → MeasureTheory.volume (I u v) = ENNReal.ofReal (v - u))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    MeasureTheory.volume.real
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ I a b ∧ x 1 ∈ I c d} = (b - a) * (d - c) := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ I a b ∧ x 1 ∈ I c d}
  have hs_meas : MeasurableSet s :=
    ((hI_meas a b).preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable).inter
      ((hI_meas c d).preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable)
  have hvol : MeasureTheory.volume s = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hs_meas.nullMeasurableSet, show
      (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' s =
        Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then I a b else I c d) from by
          ext y; simp [s, Fin.forall_fin_two],
      show MeasureTheory.volume (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then I a b else I c d) =
        (MeasureTheory.Measure.pi fun _ : Fin 2 ↦ MeasureTheory.volume)
          (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then I a b else I c d) from rfl,
      MeasureTheory.Measure.pi_pi]; simp [Fin.prod_univ_two, hI_vol a b hab, hI_vol c d hcd]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

/-- Exact two-dimensional Lebesgue measure `Δx Δy` of every dual cell `M.cellSet p q`. -/
theorem StructuredRectMesh.volume_cellSet_eq (M : StructuredRectMesh) (p q : ℕ) :
    MeasureTheory.volume.real (M.cellSet p q) = M.dx * M.dy := by
  rw [StructuredRectMesh.cellSet_def, volume_box_eq Set.Icc (fun _ _ ↦ measurableSet_Icc)
    (fun _ _ _ ↦ Real.volume_Icc)
    (by rw [StructuredRectMesh.halfNodeX, StructuredRectMesh.centerX]; nlinarith [M.dx_pos])
    (by rw [StructuredRectMesh.halfNodeY, StructuredRectMesh.centerY]; nlinarith [M.dy_pos]),
    StructuredRectMesh.halfNodeX, StructuredRectMesh.centerX, StructuredRectMesh.halfNodeY,
    StructuredRectMesh.centerY]; ring

/-- Cell-restricted finite-difference adjoint
`Λ_{k+1}^{i,pq} = -Δt ∫_{cell_{pq}} (ρ_{k+1} - ρ_v^{n+1}) dx dy`. -/
noncomputable def fdAdjointCell (M : StructuredRectMesh) (p q : ℕ) (dt : ℝ)
    (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ := -dt * (∫ x in M.cellSet p q, (ρ_k x - ρ_v x))

/-- Definitional equation for `fdAdjointCell`. -/
theorem fdAdjointCell_def (M : StructuredRectMesh) (p q : ℕ) (dt : ℝ)
    (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fdAdjointCell M p q dt ρ_k ρ_v = -dt * (∫ x in M.cellSet p q, (ρ_k x - ρ_v x)) := rfl

/-- Evaluation lemma for `fdAdjointCell`. -/
@[simp, grind =] theorem fdAdjointCell_apply (M : StructuredRectMesh) (p q : ℕ) (dt : ℝ)
    (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fdAdjointCell M p q dt ρ_k ρ_v = -dt * (∫ x in M.cellSet p q, (ρ_k x - ρ_v x)) := rfl

/-- Finite-difference `i`-th entry `(F^{n,pq})^T (∂B^i / ∂E)[ε_k] F^{n,pq}`. -/
noncomputable def fdInteractionQuadVecDeriv (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ)
    (F_n : Fin N_d → ℝ) (E_k : ℝ) (i : Fin N_d) : ℝ :=
  ∑ h : Fin N_d, ∑ k : Fin N_d, F_n h * interactionTransitionDeriv (unitCircleVec (dirAngle N_d k))
    (congestionAvoidDir N_d gradRhoDir h) (unitCircleVec (dirAngle N_d i)) E_k * F_n k

/-- Definitional equation for `fdInteractionQuadVecDeriv`. -/
theorem fdInteractionQuadVecDeriv_def (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (F_n : Fin N_d → ℝ)
    (E_k : ℝ) (i : Fin N_d) : fdInteractionQuadVecDeriv N_d gradRhoDir F_n E_k i = ∑ h : Fin N_d,
      ∑ k : Fin N_d, F_n h * interactionTransitionDeriv (unitCircleVec (dirAngle N_d k))
        (congestionAvoidDir N_d gradRhoDir h) (unitCircleVec (dirAngle N_d i)) E_k * F_n k := rfl

/-- Evaluation lemma for `fdInteractionQuadVecDeriv`. -/
@[simp, grind =] theorem fdInteractionQuadVecDeriv_apply (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ)
    (F_n : Fin N_d → ℝ) (E_k : ℝ) (i : Fin N_d) : fdInteractionQuadVecDeriv N_d gradRhoDir F_n E_k
      i = ∑ h : Fin N_d, ∑ k : Fin N_d, F_n h * interactionTransitionDeriv (unitCircleVec
        (dirAngle N_d k)) (congestionAvoidDir N_d gradRhoDir h)
        (unitCircleVec (dirAngle N_d i)) E_k * F_n k := rfl

/-- Finite-difference cell-level stress update `E_{k+1}^{pq}`. -/
noncomputable def fdStressUpdate {N_d : ℕ} (δ_next E_k ξ_pq : ℝ) (M : StructuredRectMesh)
    (p q : ℕ) (ε_k ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (P_n : ℝ)
    (bDeriv_pq Λ_next_pq : EuclideanSpace ℝ (Fin N_d)) : ℝ :=
  E_k + δ_next *
    (ξ_pq * (∫ x in M.cellSet p q, (ε_k x - ε_ref x)) - P_n * inner ℝ bDeriv_pq Λ_next_pq)

/-- Definitional equation for `fdStressUpdate`. -/
theorem fdStressUpdate_def {N_d : ℕ} (δ_next E_k ξ_pq : ℝ) (M : StructuredRectMesh) (p q : ℕ)
    (ε_k ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (P_n : ℝ)
    (bDeriv_pq Λ_next_pq : EuclideanSpace ℝ (Fin N_d)) : fdStressUpdate δ_next E_k ξ_pq M p q ε_k
      ε_ref P_n bDeriv_pq Λ_next_pq = E_k + δ_next *
      (ξ_pq * (∫ x in M.cellSet p q, (ε_k x - ε_ref x)) - P_n * inner ℝ bDeriv_pq Λ_next_pq) := rfl

/-- Evaluation lemma for `fdStressUpdate`. -/
@[simp, grind =] theorem fdStressUpdate_apply {N_d : ℕ} (δ_next E_k ξ_pq : ℝ)
    (M : StructuredRectMesh) (p q : ℕ) (ε_k ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (P_n : ℝ)
    (bDeriv_pq Λ_next_pq : EuclideanSpace ℝ (Fin N_d)) : fdStressUpdate δ_next E_k ξ_pq M p q ε_k
      ε_ref P_n bDeriv_pq Λ_next_pq = E_k + δ_next *
      (ξ_pq * (∫ x in M.cellSet p q, (ε_k x - ε_ref x)) - P_n * inner ℝ bDeriv_pq Λ_next_pq) := rfl

/-- Exact cell average `(1 / (Δx Δy)) ∫_{cell_{pq}} φ(x) dx dy` on `M.cellSet p q`. -/
noncomputable def cellAvg (M : StructuredRectMesh) (p q : ℕ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ := (1 / (M.dx * M.dy)) * (∫ x in M.cellSet p q, φ x)

/-- Definitional equation for `cellAvg`. -/
theorem cellAvg_def (M : StructuredRectMesh) (p q : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cellAvg M p q φ = (1 / (M.dx * M.dy)) * (∫ x in M.cellSet p q, φ x) := rfl

/-- Evaluation lemma for `cellAvg`. -/
@[simp, grind =] theorem cellAvg_apply (M : StructuredRectMesh) (p q : ℕ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : cellAvg M p q φ =
      (1 / (M.dx * M.dy)) * (∫ x in M.cellSet p q, φ x) := rfl

/-- Exact cell average of the spatially constant semi-discrete adjoint `λ_{k+1}^i`. -/
theorem cellAvg_globalAdjoint_eq (M : StructuredRectMesh) (p q : ℕ) (W : WalkableDomain)
    (dt : ℝ) (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 8) :
    cellAvg M p q (fun _ ↦ (steepestDescentAdjointStep 8 W dt ρ_k ρ_v) i) =
      -dt * (∫ x in W.domain, (ρ_k x - ρ_v x)) := by
  rw [cellAvg_def, steepestDescentAdjointStep_def, MeasureTheory.setIntegral_const, smul_eq_mul,
    M.volume_cellSet_eq p q]; field_simp [M.dx_ne_zero, M.dy_ne_zero]

/-- Exact Lebesgue area `31 × 31 = 961` of `squareChamberDomain.domain`. -/
theorem volume_squareChamberDomain_eq :
    MeasureTheory.volume.real squareChamberDomain.domain = 961 := by
  rw [squareChamberDomain_domain, squareDomainSet_def, volume_box_eq Set.Ioo
    (fun _ _ ↦ measurableSet_Ioo) (fun _ _ _ ↦ Real.volume_Ioo) (by norm_num) (by norm_num)]
  norm_num

/-- Counterexample on a `2 × 2` mesh of `squareChamberDomain` showing that the exact cell average
of `λ_{k+1}^i` (`-961`) differs from `fdAdjointCell` (`-961 / 4`). -/
theorem exists_cellAvg_globalAdjoint_ne_fdAdjointCell :
    ∃ (M : StructuredRectMesh) (p q : ℕ) (dt : ℝ) (ρ_k ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ),
      M.N_x = 2 ∧ M.N_y = 2 ∧ 0 < dt ∧
        cellAvg M p q (fun _ ↦ (steepestDescentAdjointStep 8 squareChamberDomain dt ρ_k ρ_v) 0) ≠
          fdAdjointCell M p q dt ρ_k ρ_v := by
  refine ⟨⟨31, 31, 2, 2, by norm_num, by norm_num, by decide, by decide⟩, 1, 1, 1, fun _ ↦ 1,
    fun _ ↦ 0, rfl, rfl, by norm_num, ?_⟩
  rw [cellAvg_globalAdjoint_eq, fdAdjointCell_def]
  simp only [sub_zero, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [volume_squareChamberDomain_eq, StructuredRectMesh.volume_cellSet_eq]
  simp [StructuredRectMesh.dx, StructuredRectMesh.dy]; norm_num

/-- Cell-integrated time-discrete Lagrangian on dual cell `(p, q)` restoring exact KKT
stationarity for `fdAdjointCell` and `fdStressUpdate`. -/
noncomputable def cellLagrangian {N_d : ℕ} (M : StructuredRectMesh) (p q : ℕ) (ξ_pq dt P_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : ℝ :=
  setDotLagrangian (M.cellSet p q) ξ_pq dt P_n ρ_v ε_ref b g_n F Λ E

/-- Definitional equation for `cellLagrangian`. -/
theorem cellLagrangian_def {N_d : ℕ} (M : StructuredRectMesh) (p q : ℕ) (ξ_pq dt P_n : ℝ)
    (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) : cellLagrangian M p q ξ_pq dt P_n ρ_v ε_ref
      b g_n F Λ E = (1 / 2 : ℝ) * (∫ x in M.cellSet p q,
        (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
      (ξ_pq / 2) * (∫ x in M.cellSet p q, (E - ε_ref x) ^ 2) +
      inner ℝ ((1 / dt) • F - P_n • b E - g_n) Λ := rfl

/-- Evaluation lemma for `cellLagrangian`. -/
@[simp, grind =] theorem cellLagrangian_apply {N_d : ℕ} (M : StructuredRectMesh) (p q : ℕ)
    (ξ_pq dt P_n : ℝ) (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin N_d)) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    cellLagrangian M p q ξ_pq dt P_n ρ_v ε_ref b g_n F Λ E =
      (1 / 2 : ℝ) * (∫ x in M.cellSet p q, (localDensity (F : Fin N_d → ℝ) - ρ_v x) ^ 2) +
        (ξ_pq / 2) * (∫ x in M.cellSet p q, (E - ε_ref x) ^ 2) +
        inner ℝ ((1 / dt) • F - P_n • b E - g_n) Λ := rfl

/-- Exact partial gradient of `cellLagrangian` with respect to `F`. -/
theorem hasGradientAt_cellLagrangian_state {N_d : ℕ} (M : StructuredRectMesh) (p q : ℕ)
    (ξ_pq dt P_n : ℝ) {ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρv : MeasureTheory.MemLp ρ_v 2 (MeasureTheory.volume.restrict (M.cellSet p q)))
    (ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin N_d))
    (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) (E : ℝ) :
    HasGradientAt (fun F' ↦ cellLagrangian M p q ξ_pq dt P_n ρ_v ε_ref b g_n F' Λ E)
      ((∫ x in M.cellSet p q, (localDensity (F : Fin N_d → ℝ) - ρ_v x)) •
        (WithLp.toLp 2 fun _ : Fin N_d ↦ (1 : ℝ)) + (1 / dt) • Λ) F :=
  hasGradientAt_setDotLagrangian_state (M.cellSet p q) (M.isBounded_cellSet p q)
    ξ_pq dt P_n hρv ε_ref b g_n F Λ E

/-- Exact partial derivative of `cellLagrangian` with respect to `E`. -/
theorem hasDerivAt_cellLagrangian_control {N_d : ℕ} (M : StructuredRectMesh) (p q : ℕ)
    (ξ_pq dt P_n : ℝ) (ρ_v : EuclideanSpace ℝ (Fin 2) → ℝ)
    {ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hεref : MeasureTheory.MemLp ε_ref 2 (MeasureTheory.volume.restrict (M.cellSet p q)))
    {b : ℝ → EuclideanSpace ℝ (Fin N_d)} {b' : EuclideanSpace ℝ (Fin N_d)} {E : ℝ}
    (hb : HasDerivAt b b' E) (g_n F Λ : EuclideanSpace ℝ (Fin N_d)) :
    HasDerivAt (fun E' ↦ cellLagrangian M p q ξ_pq dt P_n ρ_v ε_ref b g_n F Λ E')
      (ξ_pq * (∫ x in M.cellSet p q, (E - ε_ref x)) - P_n * inner ℝ b' Λ) E :=
  hasDerivAt_setDotLagrangian_control (M.cellSet p q) (M.isBounded_cellSet p q)
    ξ_pq dt P_n ρ_v hεref hb g_n F Λ

end FiniteDifferenceDiscretizationSection

section BenchmarkKKTAndCFLSection

/-! ### 3. Joint `N_d = 8` KKT Optimality and CFL Evolution Witness -/

private lemma piLp_sum_apply {ι κ : Type*} [Fintype ι] (f : ι → EuclideanSpace ℝ κ) (k : κ) :
    (∑ i : ι, f i) k = ∑ i : ι, f i k := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def eightCos : Fin 8 → ℝ
  | 0 => 1 | 1 => Real.sqrt 2 / 2 | 2 => 0 | 3 => -(Real.sqrt 2 / 2)
  | 4 => -1 | 5 => -(Real.sqrt 2 / 2) | 6 => 0 | 7 => Real.sqrt 2 / 2

private lemma cos_nat_mul_pi_div_four (n : ℕ) :
    Real.cos ((n : ℝ) * (Real.pi / 4)) = eightCos ⟨n % 8, Nat.mod_lt n (by decide)⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 8 with hn | hn
    · interval_cases n <;> simp [eightCos, Real.cos_pi_div_four, Real.cos_pi_div_two,
        Real.cos_add_pi, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
        show (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
        show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring,
        show (5 : ℝ) * (Real.pi / 4) = Real.pi / 4 + Real.pi by ring,
        show (6 : ℝ) * (Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
        show (7 : ℝ) * (Real.pi / 4) = 2 * Real.pi - Real.pi / 4 by ring]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, (Nat.sub_add_cancel hn).symm⟩
      rw [Nat.cast_add, Nat.cast_ofNat, add_mul, show (8 : ℝ) * (Real.pi / 4) = 2 * Real.pi by
        ring, Real.cos_add_two_pi, ih m (by omega)]; simp [Nat.add_mod_right]

private lemma inner_unitCircleVec_dirAngle_eight (a b : Fin 8) :
    inner ℝ (unitCircleVec (dirAngle 8 a)) (unitCircleVec (dirAngle 8 b)) =
      eightCos ⟨(a.val + 8 - b.val) % 8, Nat.mod_lt _ (by decide)⟩ := by
  rw [inner_unitCircleVec_eq_cos, dirAngle_eight_eq, dirAngle_eight_eq, show
    (a : ℝ) * (Real.pi / 4) - (b : ℝ) * (Real.pi / 4) =
      ((a.val + 8 - b.val : ℕ) : ℝ) * (Real.pi / 4) - 2 * Real.pi by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]; ring,
    Real.cos_sub_two_pi, cos_nat_mul_pi_div_four]

private lemma eight_one_fifth_dot_ne (d₁ d₂ : Fin 8) (hd₁0 : d₁ ≠ 0) (hd₁4 : d₁ ≠ 4) :
    ((1 / 5 : ℝ) * eightCos ⟨(d₁.val + d₂.val) % 8, Nat.mod_lt _ (by decide)⟩ +
      (1 - (1 / 5 : ℝ)) * eightCos d₂) ^ 2 ≠ interactionWeightNormSq (1 / 5) (eightCos d₁) ∧
    2 * ((1 / 5 : ℝ) * eightCos ⟨(d₁.val + d₂.val) % 8, Nat.mod_lt _ (by decide)⟩ +
      (1 - (1 / 5 : ℝ)) * eightCos d₂) ^ 2 ≠ interactionWeightNormSq (1 / 5) (eightCos d₁) := by
  have hs_lo : (141 / 100 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases d₁ <;> fin_cases d₂ <;> first
    | exact absurd rfl hd₁0 | exact absurd rfl hd₁4
    | (dsimp only [eightCos, interactionWeightNormSq_def]
       constructor <;> intro h <;> ring_nf at h <;> (try simp only [hs_sq] at h) <;>
         linarith [hs_lo, hs_hi])

private lemma hasDerivAt_interactionTransition_eight_one_fifth (k m i : Fin 8) :
    HasDerivAt (interactionTransition (unitCircleVec (dirAngle 8 k))
      (unitCircleVec (dirAngle 8 m)) (unitCircleVec (dirAngle 8 i)))
      (interactionTransitionDeriv (unitCircleVec (dirAngle 8 k))
        (unitCircleVec (dirAngle 8 m)) (unitCircleVec (dirAngle 8 i)) (1 / 5)) (1 / 5) := by
  set uF := unitCircleVec (dirAngle 8 k); set uC := unitCircleVec (dirAngle 8 m)
  set ui := unitCircleVec (dirAngle 8 i)
  have huF : ‖uF‖ = 1 := norm_unitCircleVec _; have huC : ‖uC‖ = 1 := norm_unitCircleVec _
  have hui : ‖ui‖ = 1 := norm_unitCircleVec _
  have huC1 : inner ℝ uC uC = 1 := by rw [real_inner_self_eq_norm_sq, huC, one_pow]
  let d₁ : Fin 8 := ⟨(k.val + 8 - m.val) % 8, Nat.mod_lt _ (by decide)⟩
  let d₂ : Fin 8 := ⟨(m.val + 8 - i.val) % 8, Nat.mod_lt _ (by decide)⟩
  let d₁₂ : Fin 8 := ⟨(d₁.val + d₂.val) % 8, Nat.mod_lt _ (by decide)⟩
  have hFC : inner ℝ uF uC = eightCos d₁ := inner_unitCircleVec_dirAngle_eight k m
  have hCi : inner ℝ uC ui = eightCos d₂ := inner_unitCircleVec_dirAngle_eight m i
  have hFi : inner ℝ uF ui = eightCos d₁₂ := by
    rw [inner_unitCircleVec_dirAngle_eight k i]; congr 1; apply Fin.ext
    dsimp only [d₁, d₂, d₁₂]; have := k.isLt; have := m.isLt; have := i.isLt; omega
  by_cases hd₁0 : d₁ = 0
  · have heq : uF = uC := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real, huF, huC, show inner ℝ uF uC = 1 by rw [hFC, hd₁0]; rfl]; ring)))
    rw [show interactionTransitionDeriv uF uC ui (1 / 5) = 0 by
      rw [interactionTransitionDeriv_def, interactionDotDeriv_def, heq, huC1]; split_ifs <;> simp]
    refine (hasDerivAt_const (1 / 5 : ℝ) (interactionTransition uF uC ui (1 / 5))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp only [interactionTransition_def, show interactionDot uF uC ui t =
          interactionDot uF uC ui (1 / 5) by rw [interactionDot_def, interactionDot_def, heq,
            huC1, show interactionWeightNormSq t 1 = 1 by rw [interactionWeightNormSq_def]; ring,
            show interactionWeightNormSq (1 / 5) 1 = 1 by rw [interactionWeightNormSq_def]; ring,
            Real.sqrt_one, div_one, div_one]; ring])
  · by_cases hd₁4 : d₁ = 4
    · have heq_neg : uF = -uC := add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by rw [norm_add_sq_real, huF, huC, show inner ℝ uF uC = -1 by rw [hFC, hd₁4]; rfl]; ring)))
      rw [show interactionTransitionDeriv uF uC ui (1 / 5) = 0 by
        rw [interactionTransitionDeriv_def, interactionDotDeriv_def, heq_neg,
          inner_neg_left, inner_neg_left, huC1]; split_ifs <;> simp]
      refine (hasDerivAt_const (1 / 5 : ℝ) (interactionTransition uF uC ui (1 / 5))
        ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.eventually_mem (by norm_num : (1 / 5 : ℝ) < 1 / 2)] with t ht
      have ht_pos : 0 < 1 - 2 * t := sub_pos.mpr (by linarith [Set.mem_Iio.mp ht])
      simp only [interactionTransition_def, show interactionDot uF uC ui t =
        interactionDot uF uC ui (1 / 5) by rw [interactionDot_def, interactionDot_def, heq_neg,
          inner_neg_left, inner_neg_left, huC1,
          show interactionWeightNormSq t (-1) = (1 - 2 * t) ^ 2 by
            rw [interactionWeightNormSq_def]; ring,
          show interactionWeightNormSq (1 / 5) (-1) = (1 - 2 * (1 / 5 : ℝ)) ^ 2 by
            rw [interactionWeightNormSq_def]; ring,
          Real.sqrt_sq ht_pos.le, Real.sqrt_sq (by norm_num),
          show t * (-inner ℝ uC ui) + (1 - t) * inner ℝ uC ui = (1 - 2 * t) * inner ℝ uC ui by ring,
          show (1 / 5 : ℝ) * (-inner ℝ uC ui) + (1 - (1 / 5 : ℝ)) * inner ℝ uC ui =
            (1 - 2 * (1 / 5 : ℝ)) * inner ℝ uC ui by ring,
          mul_div_cancel_left₀ _ ht_pos.ne', mul_div_cancel_left₀ _ (by norm_num)]]
    · have hc_mem : inner ℝ uF uC ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [huF, huC] using abs_le.mp (abs_real_inner_le_norm uF uC)
      have hpos : 0 < interactionWeightNormSq (1 / 5) (inner ℝ uF uC) :=
        interactionWeightNormSq_pos ⟨by norm_num, by norm_num⟩ hc_mem (by norm_num)
      have hvec : interactionPreferredVec (1 / 5) uF uC ≠ 0 :=
        interactionPreferredVec_ne_zero huF huC ⟨by norm_num, by norm_num⟩ (by norm_num)
      set y : ℝ := interactionDot uF uC ui (1 / 5)
      have hy_le : y ≤ 1 := (abs_le.mp (abs_interactionDot_le_one huF huC hui hvec)).2
      have hne_pair := eight_one_fifth_dot_ne d₁ d₂ hd₁0 hd₁4
      have hsqrt_pos : 0 < Real.sqrt (interactionWeightNormSq (1 / 5) (eightCos d₁)) :=
        Real.sqrt_pos.mpr (hFC ▸ hpos)
      have hy_eq_div : y = ((1 / 5 : ℝ) * eightCos d₁₂ + (1 - (1 / 5 : ℝ)) * eightCos d₂) /
          Real.sqrt (interactionWeightNormSq (1 / 5) (eightCos d₁)) := by
        dsimp only [y]; rw [interactionDot_def, hFC, hCi, hFi]
      have hne_one : y ≠ 1 := fun hy1 ↦ hne_pair.1 (by
        rw [hy_eq_div, div_eq_one_iff_eq hsqrt_pos.ne'] at hy1
        rw [hy1, Real.sq_sqrt (hFC ▸ hpos.le)])
      have hne_half : y ≠ Real.sqrt 2 / 2 := fun hyh ↦ hne_pair.2 (by
        rw [hy_eq_div, div_eq_iff hsqrt_pos.ne'] at hyh
        rw [hyh, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (hFC ▸ hpos.le)]; ring)
      rcases lt_or_gt_of_ne hne_half with hy_lt | hy_gt
      · rw [interactionTransitionDeriv_eq_zero_of_lt hy_lt]
        refine (hasDerivAt_const (1 / 5 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [(hasDerivAt_interactionDot hpos).continuousAt.eventually
          (isOpen_Iio.eventually_mem hy_lt)] with t ht
        rw [interactionTransition_def]; split_ifs with harc
        · exfalso; have hlt_pi : Real.pi / 4 < Real.arccos (interactionDot uF uC ui t) := by
            by_cases ht1 : interactionDot uF uC ui t ≤ -1
            · rw [Real.arccos_of_le_neg_one ht1]; linarith [Real.pi_pos]
            · push Not at ht1
              have hle1 : Real.sqrt 2 / 2 ≤ 1 := by
                rw [← Real.cos_pi_div_four]; exact Real.cos_le_one _
              rw [← show Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 by
                rw [← Real.cos_pi_div_four]
                exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
              exact Real.strictAntiOn_arccos ⟨ht1.le, (ht.trans_le hle1).le⟩
                ⟨by linarith [Real.sqrt_nonneg 2], hle1⟩ ht
          linarith
        · rfl
      · exact hasDerivAt_interactionTransition_active hpos hy_gt (lt_of_le_of_ne hy_le hne_one)

/-- Exact differentiability of the `N_d = 8` peer interaction vector `E' ↦ b(f^n, E')` at
`E = 1 / 5` with derivative `fdInteractionQuadVecDeriv 8 gradRhoDir f_n (1 / 5)`. -/
theorem hasDerivAt_interactionQuadVec_eight_one_fifth (gradRhoDir f_n : Fin 8 → ℝ) :
    HasDerivAt (fun E' : ℝ ↦
        WithLp.toLp 2 (interactionQuadVec (interactionTransitionTensor 8 gradRhoDir) f_n E'))
      (WithLp.toLp 2 (fdInteractionQuadVecDeriv 8 gradRhoDir f_n (1 / 5))) (1 / 5) := by
  have hsum : HasDerivAt (fun E' : ℝ ↦ ∑ h : Fin 8, ∑ k : Fin 8, ∑ i : Fin 8, (f_n h *
        interactionTransition (unitCircleVec (dirAngle 8 k)) (congestionAvoidDir 8 gradRhoDir h)
          (unitCircleVec (dirAngle 8 i)) E' * f_n k) •
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 8)))
      (∑ h : Fin 8, ∑ k : Fin 8, ∑ i : Fin 8, (f_n h * interactionTransitionDeriv (unitCircleVec
        (dirAngle 8 k)) (congestionAvoidDir 8 gradRhoDir h) (unitCircleVec (dirAngle 8 i)) (1 / 5) *
        f_n k) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 8))) (1 / 5) :=
    HasDerivAt.sum (u := Finset.univ) fun h _ ↦ HasDerivAt.sum (u := Finset.univ) fun k _ ↦
      HasDerivAt.sum (u := Finset.univ) fun i _ ↦
        (((hasDerivAt_interactionTransition_eight_one_fifth k
          (congestionAvoidIdx 8 gradRhoDir h) i).const_mul (f_n h)).mul_const (f_n k)).smul_const
          (EuclideanSpace.single i (1 : ℝ))
  refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun E' ↦ ?_)
  · ext j; simp only [piLp_sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  · ext j; simp only [piLp_sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      interactionQuadVec_def, interactionTransitionTensor_def, congestionAvoidDir_def]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Joint benchmark existence theorem instantiating a `31 × 31` structured rectangular mesh,
the `N_d = 8` kinetic forward step satisfying the CFL nonnegativity and `[0, 1]` density bounds,
an exact KKT solution of `IsTimeDiscreteKKT` and `timeDiscreteNLP.IsKKTPoint`, and a fixed point
of the steepest-descent iteration. -/
theorem exists_benchmark_kkt_and_cfl_witness :
    ∃ (M : StructuredRectMesh) (dt c_cfl ξ : ℝ) (A : Fin 8 → Fin 8 → ℝ)
      (B : ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ) (divJ_n f_n : Fin 8 → ℝ)
      (ρ_v ε_ref : EuclideanSpace ℝ (Fin 2) → ℝ) (b : ℝ → EuclideanSpace ℝ (Fin 8))
      (b' g_n F Λ : EuclideanSpace ℝ (Fin 8)) (E : ℝ),
      MeasureTheory.volume.real (M.cellSet 1 1) = 1 ∧ 0 < dt ∧ dt * (c_cfl + 1) ≤ 1 ∧
        (∀ i : Fin 8, F i = discreteForwardStep dt A B divJ_n f_n E i) ∧
        (∀ i : Fin 8, 0 ≤ F i) ∧ localDensity (F : Fin 8 → ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        HasDerivAt b b' E ∧
        IsTimeDiscreteKKT squareChamberDomain ξ dt (localDensity f_n)
          ρ_v ε_ref b b' g_n F Λ E ∧
        (timeDiscreteNLP squareChamberDomain ξ dt (localDensity f_n) ρ_v ε_ref b g_n).IsKKTPoint
          (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) F E)) (fun i ↦ -Λ i) (fun _ ↦ 0) ∧
        (F = steepestDescentStateStep dt (localDensity f_n) (b E) g_n ∧
          Λ = steepestDescentAdjointStep 8 squareChamberDomain dt
            (fun _ ↦ localDensity (F : Fin 8 → ℝ)) ρ_v ∧
          steepestDescentStressUpdate (-1) E
            (steepestDescentResidual squareChamberDomain ξ (localDensity f_n) E ε_ref b' Λ) =
            E) := by
  let A : Fin 8 → Fin 8 → ℝ := fun h i ↦ envTransition 8 (unitCircleVec (dirAngle 8 h)) i
  let B : ℝ → Fin 8 → Fin 8 → Fin 8 → ℝ := interactionTransitionTensor 8 (fun _ ↦ 0)
  let f_n : Fin 8 → ℝ := fun _ ↦ 1 / 16
  let F : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 (discreteForwardStep (1 / 2) A B (fun _ ↦ 0) f_n (1 / 5))
  let b : ℝ → EuclideanSpace ℝ (Fin 8) := fun E' ↦ WithLp.toLp 2 (interactionQuadVec B f_n E')
  let g_n : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (discreteForwardRhs (1 / 2) A (fun _ ↦ 0) f_n)
  have hdt : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hA1 : ∀ h : Fin 8, (∑ i : Fin 8, A h i) = 1 :=
    fun h ↦ sum_envTransition_eight_eq_one (norm_unitCircleVec _)
  have hB1 : ∀ h k : Fin 8, (∑ i : Fin 8, B (1 / 5) h k i) = 1 := fun h k ↦
    sum_interactionTransitionTensor_eight_eq_one (fun _ ↦ 0) ⟨by norm_num, by norm_num⟩ h k
      (fun ⟨hhalf, _⟩ ↦ by norm_num at hhalf)
  have hρ : localDensity f_n = 1 / 2 := by simp [f_n]; norm_num
  have hb := hasDerivAt_interactionQuadVec_eight_one_fifth (fun _ ↦ 0) f_n
  have hkkt : IsTimeDiscreteKKT squareChamberDomain (1 / 10) (1 / 2) (localDensity f_n)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 5) b
      (WithLp.toLp 2 (fdInteractionQuadVecDeriv 8 (fun _ ↦ 0) f_n (1 / 5))) g_n F 0 (1 / 5) := by
    rw [isTimeDiscreteKKT_iff]; refine ⟨?_, ?_, by simp⟩
    · ext i; have hstep := (discreteForwardStep_eq_iff hdt A B (fun _ ↦ 0) f_n F (1 / 5) i).mp rfl
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, b, g_n]; linarith
    · rw [show localDensity (F : Fin 8 → ℝ) = 1 / 2 by
        change localDensity (discreteForwardStep (1 / 2) A B (fun _ ↦ 0) f_n (1 / 5)) = 1 / 2
        rw [sum_discreteForwardStep_eq hdt hA1 hB1 (fun _ ↦ 0), hρ]; simp]
      simp
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict squareChamberDomain.domain) :=
    ⟨by simpa using squareChamberDomain.bounded.measure_lt_top⟩
  exact ⟨⟨31, 31, 31, 31, by norm_num, by norm_num, by decide, by decide⟩, 1 / 2, 1, 1 / 10, A, B,
    fun _ ↦ 0, f_n, fun _ ↦ 1 / 2, fun _ ↦ 1 / 5, b, _, g_n, F, 0, 1 / 5, by
      rw [StructuredRectMesh.volume_cellSet_eq _ 1 1]; simp [StructuredRectMesh.dx,
        StructuredRectMesh.dy], by norm_num, by norm_num, fun _ ↦ rfl,
    discreteForwardStep_nonneg_of_cfl (c_cfl := 1) (by norm_num) (fun _ _ ↦ envTransition_nonneg _
      _ _) (fun _ _ _ ↦ interactionTransitionTensor_nonneg _ _ _ _ _ _) (fun _ ↦ by norm_num)
      (by linarith) (fun _ ↦ by simp [f_n]) (by norm_num),
    localDensity_discreteForwardStep_mem_Icc (c_cfl := 1) (by norm_num) (fun _ _ ↦
      envTransition_nonneg _ _ _) hA1 (fun _ _ _ ↦ interactionTransitionTensor_nonneg _ _ _ _ _ _)
      hB1 (fun _ ↦ by norm_num) (by linarith) (fun _ ↦ by simp [f_n]) (by norm_num) (by simp),
    hb, hkkt, isKKTPoint_of_isTimeDiscreteKKT squareChamberDomain (1 / 10) (1 / 2)
      (localDensity f_n) (MeasureTheory.memLp_const _) (MeasureTheory.memLp_const _) hb g_n F 0
      hkkt,
    (steepestDescent_fixedPoint_iff_isTimeDiscreteKKT squareChamberDomain (1 / 10) hdt
      (localDensity f_n) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 5) b _ g_n F 0 (1 / 5)
      (by norm_num : (-1 : ℝ) ≠ 0)).mpr hkkt⟩

end BenchmarkKKTAndCFLSection

end Papers.arxiv_2411_12974
