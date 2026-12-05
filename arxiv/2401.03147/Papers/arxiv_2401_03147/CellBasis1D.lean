module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_03147.Quadrature1D

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# 1D Tailored Finite Point Cell Bases, Spectral Existence, and ODE Exactness

Formalizes the 1D tailored finite point method (TFPM) cell discretization, piecewise cell-averaged
coefficients, exact cell discrete-ordinate ODE verification,
discrete energy dissipation, exponential and zero-absorption polynomial basis modes, linear
independence of
basis modes, singular-perturbation boundary-layer decay as `ε → 0⁺` (`main.tex:587–588`),
closed-form two-ordinate (`M = 1`) and general `2 * M`-ordinate (`M ≥ 1`) spectral basis existence
on symmetric Gauss–Legendre quadrature, global interface/boundary assembly, and witnesses for the
Section 2.2 display discrepancies of `arXiv:2401.03147v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03147.Cell1D`, `Cell1D.ofAverages`, `Cell1D.matLambda`, `Cell1D.SolvesODE`,
  `Cell1D.solvesODE_iff_balance`, `Cell1D.solvesODE_energy_dissipation`: 1D spatial cell carrier,
  construction from cell-averaged continuous cross sections, discrete-ordinate transport matrix
  `Λ_i`, exact ODE predicate, and quadratic flux energy dissipation.
- `Papers.arxiv_2401_03147.Mode1D`, `Mode1D.eval`, `Mode1D.IsBasisMode`, `Mode1D.solvesODE`:
  individual exponential and zero-absorption polynomial basis modes and their exact ODE theorem.
- `Papers.arxiv_2401_03147.CellBasis1D`, `CellBasis1D.matrixAt`, `CellBasis1D.topMatrixAt`,
  `CellBasis1D.botMatrixAt`, `CellBasis1D.eval`, `CellBasis1D.eval_solvesODE`,
  `CellBasis1D.expMode_abs_le_one_on_cell`, `CellBasis1D.ModesLinearIndependent`: bundled `2 * M`
  cell basis, top/bottom half-velocity subblocks, uniform boundedness on `[xL, xR]`, and mode
  linear independence criteria.
- `Papers.arxiv_2401_03147.Partition1D`, `Partition1D.leftBdyBlock`, `Partition1D.rightBdyBlock`,
  `Partition1D.IsGlobalSolution`, `Partition1D.reconstructed_field_exact`: multi-cell 1D mesh
  assembly and exact cellwise ODE + inflow/interface satisfaction.
- `Papers.arxiv_2401_03147.expMode_neg_tendsto_zero_at_xR`: right-endpoint singular decay
  `exp(λ (xR - xL) / ε) → 0` as `ε → 0⁺` for negative eigenvalues `λ < 0`.
- `Papers.arxiv_2401_03147.gaussLegendre1D_one_cellBasis`,
  `gaussLegendre1D_one_cellBasis_modesLinearIndependent`, `exists_gaussLegendre1D_cellBasis`:
  explicit `M = 1` cell basis and general `M ≥ 1` secular-equation spectral existence of `2 * M`
  linearly independent basis modes on `gaussLegendre1D`.
- `Papers.arxiv_2401_03147.errata_1D_swapped_exp_blowup`, `rescaled_linear_mode_relation`,
  `correct_1D_zero_abs_linear_mode_solves_ode`: concrete witnesses for the Section 2.2 display
  discrepancies on genuine discrete-ordinate eigenpairs.

## Source correspondence

- Section 2.2: `Cell1D`,
  `Cell1D.ofAverages`, `Cell1D.matLambda`, `Cell1D.SolvesODE`, `Mode1D`, `CellBasis1D`,
  `exists_gaussLegendre1D_cellBasis`, `Partition1D`, `Partition1D.reconstructed_field_exact`.
- Section 3.1 (`\label{bcalpha1}`, `main.tex:587–588`):
  `CellBasis1D.topMatrixAt`, `CellBasis1D.botMatrixAt`, `Partition1D.leftBdyBlock`,
  `Partition1D.rightBdyBlock`, `expMode_neg_tendsto_zero_at_xR`.

## Formalization Notes

- Section 2.2 (`main.tex:349`, `\eqref{psin0}`, `arXiv:2401.03147v1`): swaps the eigenvalue sign
  conditions `λ > 0` and `λ < 0` on the cell anchors `x - x_{i-1}` and `x - x_i` relative to
  `\eqref{defpsik}` (`main.tex:337–338`); `errata_1D_swapped_exp_blowup` exhibits a genuine
  two-ordinate eigenpair where the printed factor exceeds `100` at the cell midpoint while the
  anchored mode stays below `1`.
- Section 2.2 (`main.tex:353`, `\eqref{psie0}`, `arXiv:2401.03147v1`): repeats the swapped anchor
  signs, omits `+` before `α_{1,i} e`, and writes `x e - (ε_i / σ_{T,i}) μ` in place of the linear
  mode `(σ_{T,i} / ε_i) x e - μ` from `main.tex:344`; `rescaled_linear_mode_relation` proves that
  the rescaled vector equals `(ε_i / σ_{T,i})` times `Mode1D.linearMode` and still solves the cell
  ODE when `σ_{a,i} = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open Real Finset

/-! ### 1. 1D Spatial Cells, Cell Averages, Cell ODE, and Energy Dissipation -/

/-- Physical and geometric quantities `(xL, xR, σT, σa, ε)` on a 1D spatial cell `[xL, xR]` with
strict width `xL < xR`, positive total cross section `0 < σT`, nonnegative absorption `0 ≤ σa`, and
positive scaling parameter `0 < ε`. -/
@[ext]
structure Cell1D where
  /-- Left cell endpoint `x_{i-1}`. -/
  xL : ℝ
  /-- Right cell endpoint `x_i`. -/
  xR : ℝ
  /-- Cell-constant total cross section `σ_{T,i} > 0`. -/
  sigmaT : ℝ
  /-- Cell-constant absorption cross section `σ_{a,i} ≥ 0`. -/
  sigmaA : ℝ
  /-- Cell-constant scaling parameter `ε_i > 0`. -/
  eps : ℝ
  /-- Strict cell interval condition `x_{i-1} < x_i`. -/
  xL_lt_xR : xL < xR
  /-- Positivity of the total cross section. -/
  sigmaT_pos : 0 < sigmaT
  /-- Nonnegativity of the absorption cross section. -/
  sigmaA_nonneg : 0 ≤ sigmaA
  /-- Positivity of the scaling parameter. -/
  eps_pos : 0 < eps

namespace Cell1D

section OfAverages

variable {xL xR : ℝ} (hx : xL < xR) (σT_fn σA_fn ε_fn : ℝ → ℝ)
  (hσT_cont : ContinuousOn σT_fn (Set.Icc xL xR))
  (hσA_cont : ContinuousOn σA_fn (Set.Icc xL xR))
  (hε_cont : ContinuousOn ε_fn (Set.Icc xL xR))
  (hσT_pos : ∀ x ∈ Set.Icc xL xR, 0 < σT_fn x)
  (hσA_nonneg : ∀ x ∈ Set.Icc xL xR, 0 ≤ σA_fn x)
  (hε_pos : ∀ x ∈ Set.Icc xL xR, 0 < ε_fn x)

/-- Construct a `Cell1D` on `[xL, xR]` from continuous spatially varying functions
`(σT_fn, σA_fn, ε_fn)` on `[xL, xR]` (`0 < σT_fn`, `0 ≤ σA_fn`, `0 < ε_fn`) via cell
averages `(∫ x in xL..xR, f x) / (xR - xL)`. -/
noncomputable def ofAverages : Cell1D where
  xL := xL
  xR := xR
  sigmaT := (∫ x in xL..xR, σT_fn x) / (xR - xL)
  sigmaA := (∫ x in xL..xR, σA_fn x) / (xR - xL)
  eps := (∫ x in xL..xR, ε_fn x) / (xR - xL)
  xL_lt_xR := hx
  sigmaT_pos := div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
    (hσT_cont.intervalIntegrable_of_Icc hx.le)
    (fun x hm ↦ hσT_pos x (Set.Ioo_subset_Icc_self hm)) hx) (sub_pos.mpr hx)
  sigmaA_nonneg := by
    have hint : (0 : ℝ) ≤ ∫ x in xL..xR, σA_fn x := by
      simpa using intervalIntegral.integral_mono_on hx.le intervalIntegrable_const
        (hσA_cont.intervalIntegrable_of_Icc hx.le) hσA_nonneg
    exact div_nonneg hint (sub_nonneg.mpr hx.le)
  eps_pos := div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
    (hε_cont.intervalIntegrable_of_Icc hx.le)
    (fun x hm ↦ hε_pos x (Set.Ioo_subset_Icc_self hm)) hx) (sub_pos.mpr hx)

/-- Left endpoint projection of `Cell1D.ofAverages`. -/
@[simp, grind =] theorem ofAverages_xL :
    (ofAverages hx σT_fn σA_fn ε_fn hσT_cont hσA_cont hε_cont
      hσT_pos hσA_nonneg hε_pos).xL = xL := rfl

/-- Right endpoint projection of `Cell1D.ofAverages`. -/
@[simp, grind =] theorem ofAverages_xR :
    (ofAverages hx σT_fn σA_fn ε_fn hσT_cont hσA_cont hε_cont
      hσT_pos hσA_nonneg hε_pos).xR = xR := rfl

/-- Cell-averaged total cross section projection of `Cell1D.ofAverages`. -/
@[simp, grind =] theorem ofAverages_sigmaT :
    (ofAverages hx σT_fn σA_fn ε_fn hσT_cont hσA_cont hε_cont
      hσT_pos hσA_nonneg hε_pos).sigmaT = (∫ x in xL..xR, σT_fn x) / (xR - xL) := rfl

/-- Cell-averaged absorption cross section projection of `Cell1D.ofAverages`. -/
@[simp, grind =] theorem ofAverages_sigmaA :
    (ofAverages hx σT_fn σA_fn ε_fn hσT_cont hσA_cont hε_cont
      hσT_pos hσA_nonneg hε_pos).sigmaA = (∫ x in xL..xR, σA_fn x) / (xR - xL) := rfl

/-- Cell-averaged scaling parameter projection of `Cell1D.ofAverages`. -/
@[simp, grind =] theorem ofAverages_eps :
    (ofAverages hx σT_fn σA_fn ε_fn hσT_cont hσA_cont hε_cont
      hσT_pos hσA_nonneg hε_pos).eps = (∫ x in xL..xR, ε_fn x) / (xR - xL) := rfl

end OfAverages

/-- The `(2 * M) × (2 * M)` discrete-ordinate cell transport eigenmatrix `Λ_i`. -/
noncomputable def matLambda {M : ℕ} (C : Cell1D) (Q : Quad1D M) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  transportEigMatrix Q.mu Q.omega C.sigmaT C.sigmaA C.eps

/-- Unfolding formula for `Cell1D.matLambda`. -/
theorem matLambda_def {M : ℕ} (C : Cell1D) (Q : Quad1D M) :
    C.matLambda Q = transportEigMatrix Q.mu Q.omega C.sigmaT C.sigmaA C.eps := rfl

/-- Exact 1D constant-coefficient discrete-ordinate ODE predicate on `ℝ` for an angular flux vector
`ψ : ℝ → Fin (2 * M) → ℝ`. -/
def SolvesODE {M : ℕ} (C : Cell1D) (Q : Quad1D M) (ψ : ℝ → Fin (2 * M) → ℝ) : Prop :=
  ∀ x : ℝ, ∀ m : Fin (2 * M),
    HasDerivAt (fun t ↦ ψ t m)
      ((-(C.sigmaT / C.eps) * ψ x m +
        (C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ k : Fin (2 * M), Q.omega k * ψ x k) / Q.mu m) x

/-- Unfolding formula for `Cell1D.SolvesODE`. -/
theorem solvesODE_def {M : ℕ} (C : Cell1D) (Q : Quad1D M) (ψ : ℝ → Fin (2 * M) → ℝ) :
    C.SolvesODE Q ψ ↔
      ∀ x : ℝ, ∀ m : Fin (2 * M),
        HasDerivAt (fun t ↦ ψ t m)
          ((-(C.sigmaT / C.eps) * ψ x m +
            (C.sigmaT / C.eps - C.eps * C.sigmaA) *
              ∑ k : Fin (2 * M), Q.omega k * ψ x k) / Q.mu m) x := Iff.rfl

/-- Equivalence between `Cell1D.SolvesODE` and the transport balance form
`μ_m ψ_m'(x) + (σ_T / ε) ψ_m(x) = (σ_T / ε - ε σ_a) ∑ ω_k ψ_k(x)` for differentiable `ψ`. -/
theorem solvesODE_iff_balance {M : ℕ} (C : Cell1D) (Q : Quad1D M)
    {ψ : ℝ → Fin (2 * M) → ℝ} (hdiff : ∀ x m, DifferentiableAt ℝ (fun t ↦ ψ t m) x) :
    C.SolvesODE Q ψ ↔
      ∀ x m, Q.mu m * deriv (fun t ↦ ψ t m) x + (C.sigmaT / C.eps) * ψ x m =
        (C.sigmaT / C.eps - C.eps * C.sigmaA) * ∑ k : Fin (2 * M), Q.omega k * ψ x k := by
  constructor
  · intro h x m
    rw [(h x m).deriv]; field_simp [Q.mu_ne_zero m]; ring
  · intro h x m
    have hd := (hdiff x m).hasDerivAt
    have heq := h x m
    have hval : deriv (fun t ↦ ψ t m) x =
        (-(C.sigmaT / C.eps) * ψ x m + (C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ k : Fin (2 * M), Q.omega k * ψ x k) / Q.mu m :=
      eq_div_of_mul_eq (Q.mu_ne_zero m) (by linarith)
    rwa [hval] at hd

/-- Quadratic angular-flux energy dissipation for solutions of `Cell1D.SolvesODE`: whenever
`ε² σ_a ≤ σ_T` and `∑ ω_k = 1`, the spatial derivative `d` of `(1/2) ∑ ω_m μ_m ψ_m(t)²` at `x`
satisfies `d ≤ -ε σ_a ∑ ω_m ψ_m(x)²`. -/
theorem solvesODE_energy_dissipation {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    {ψ : ℝ → Fin (2 * M) → ℝ} (hode : C.SolvesODE Q ψ)
    (hscat : C.eps ^ 2 * C.sigmaA ≤ C.sigmaT)
    (hw : ∑ k : Fin (2 * M), Q.omega k = 1) (x : ℝ) :
    ∃ d : ℝ,
      HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ m : Fin (2 * M), Q.omega m * Q.mu m * (ψ t m) ^ 2) d x ∧
      d ≤ -C.eps * C.sigmaA * ∑ m : Fin (2 * M), Q.omega m * (ψ x m) ^ 2 := by
  let S : ℝ := ∑ k : Fin (2 * M), Q.omega k * ψ x k
  let E2 : ℝ := ∑ m : Fin (2 * M), Q.omega m * (ψ x m) ^ 2
  let dm : Fin (2 * M) → ℝ := fun m ↦
    (-(C.sigmaT / C.eps) * ψ x m + (C.sigmaT / C.eps - C.eps * C.sigmaA) * S) / Q.mu m
  have hterm : ∀ m : Fin (2 * M), HasDerivAt (fun t ↦ Q.omega m * Q.mu m * (ψ t m) ^ 2)
      (Q.omega m * Q.mu m * (2 * ψ x m * dm m)) x := fun m ↦ by
    have hp : HasDerivAt (fun t ↦ (ψ t m) ^ 2) (2 * ψ x m * dm m) x := by
      rw [funext fun t ↦ sq (ψ t m), show 2 * ψ x m * dm m = dm m * ψ x m + ψ x m * dm m by ring]
      exact (hode x m).mul (hode x m)
    exact hp.const_mul (Q.omega m * Q.mu m)
  have hsum : HasDerivAt
      (fun t ↦ (1 / 2 : ℝ) * ∑ m : Fin (2 * M), Q.omega m * Q.mu m * (ψ t m) ^ 2)
      ((1 / 2 : ℝ) * ∑ m : Fin (2 * M), Q.omega m * Q.mu m * (2 * ψ x m * dm m)) x :=
    (HasDerivAt.fun_sum fun m _ ↦ hterm m).const_mul (1 / 2 : ℝ)
  refine ⟨(1 / 2 : ℝ) * ∑ m : Fin (2 * M), Q.omega m * Q.mu m * (2 * ψ x m * dm m), hsum, ?_⟩
  have hd_eq : (1 / 2 : ℝ) * (∑ m : Fin (2 * M), Q.omega m * Q.mu m * (2 * ψ x m * dm m)) =
      -(C.sigmaT / C.eps) * E2 + (C.sigmaT / C.eps - C.eps * C.sigmaA) * S ^ 2 := by
    have hcongr : (∑ m : Fin (2 * M), Q.omega m * Q.mu m * (2 * ψ x m * dm m)) =
        ∑ m : Fin (2 * M), 2 * (-(C.sigmaT / C.eps) * (Q.omega m * (ψ x m) ^ 2) +
          (C.sigmaT / C.eps - C.eps * C.sigmaA) * S * (Q.omega m * ψ x m)) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [dm]; field_simp [Q.mu_ne_zero m]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [E2, S]; ring
  have hcs : S ^ 2 ≤ E2 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun k : Fin (2 * M) ↦ Real.sqrt (Q.omega k))
      (g := fun k : Fin (2 * M) ↦ Real.sqrt (Q.omega k) * ψ x k)
    have hfg : (∑ k : Fin (2 * M), Real.sqrt (Q.omega k) * (Real.sqrt (Q.omega k) * ψ x k)) = S :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← sq, Real.sq_sqrt (Q.omega_pos k).le]
    have hf2 : (∑ k : Fin (2 * M), Real.sqrt (Q.omega k) ^ 2) = 1 := by
      rw [← hw]; exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (Q.omega_pos k).le
    have hg2 : (∑ k : Fin (2 * M), (Real.sqrt (Q.omega k) * ψ x k) ^ 2) = E2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (Q.omega_pos k).le]
    rwa [hfg, hf2, hg2, one_mul] at hraw
  have hcoeff_nn : 0 ≤ C.sigmaT / C.eps - C.eps * C.sigmaA := by
    rw [show C.sigmaT / C.eps - C.eps * C.sigmaA =
      (C.sigmaT - C.eps ^ 2 * C.sigmaA) / C.eps by field_simp [C.eps_pos.ne']]
    exact div_nonneg (sub_nonneg.mpr hscat) C.eps_pos.le
  rw [hd_eq]; linarith [mul_le_mul_of_nonneg_left hcs hcoeff_nn]

end Cell1D

/-! ### 2. 1D Basis Modes, Cell Basis Matrices, and Global Mesh Assembly -/

/-- An individual 1D TFPM cell basis mode: either a cell-endpoint-anchored exponential eigenmode
`exp(λ (x - anchor) / ε) ξ`, the constant isotropic mode `1`, or the zero-absorption linear mode
`(σ_T / ε) x - μ_m`. -/
inductive Mode1D (M : ℕ) where
  /-- Endpoint-anchored exponential mode `exp(λ (x - anchor) / ε) ξ` (`anchor = xL` if `λ < 0`,
  `anchor = xR` if `λ ≥ 0`). -/
  | expMode (lam : ℝ) (xi : Fin (2 * M) → ℝ)
  /-- Constant isotropic mode `e = (1, ..., 1)` for `σ_a = 0`. -/
  | constMode
  /-- Linear anisotropic mode `(σ_T / ε) x e - μ` for `σ_a = 0`. -/
  | linearMode

namespace Mode1D

/-- Evaluate a `Mode1D M` at spatial coordinate `x : ℝ` and discrete ordinate `m : Fin (2 * M)`. -/
noncomputable def eval {M : ℕ} (C : Cell1D) (Q : Quad1D M) :
    Mode1D M → ℝ → Fin (2 * M) → ℝ
  | .expMode lam xi => fun x m ↦
      Real.exp (lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps) * xi m
  | .constMode => fun _ _ ↦ 1
  | .linearMode => fun x m ↦ (C.sigmaT / C.eps) * x - Q.mu m

/-- Pointwise evaluation of `Mode1D.expMode`. -/
@[simp, grind =] theorem eval_expMode {M : ℕ} (C : Cell1D) (Q : Quad1D M) (lam : ℝ)
    (xi : Fin (2 * M) → ℝ) (x : ℝ) (m : Fin (2 * M)) :
    (expMode lam xi).eval C Q x m =
      Real.exp (lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps) * xi m := rfl

/-- Pointwise evaluation of `Mode1D.constMode`. -/
@[simp, grind =] theorem eval_constMode {M : ℕ} (C : Cell1D) (Q : Quad1D M)
    (x : ℝ) (m : Fin (2 * M)) : (constMode : Mode1D M).eval C Q x m = 1 := rfl

/-- Pointwise evaluation of `Mode1D.linearMode`. -/
@[simp, grind =] theorem eval_linearMode {M : ℕ} (C : Cell1D) (Q : Quad1D M)
    (x : ℝ) (m : Fin (2 * M)) :
    (linearMode : Mode1D M).eval C Q x m = (C.sigmaT / C.eps) * x - Q.mu m := rfl

/-- Spectral and moment conditions under which a `Mode1D M` is a fundamental cell basis mode on
`(C, Q)`. -/
def IsBasisMode {M : ℕ} (C : Cell1D) (Q : Quad1D M) : Mode1D M → Prop
  | .expMode lam xi => C.matLambda Q *ᵥ xi = lam • xi ∧ lam ≠ 0
  | .constMode => C.sigmaA = 0 ∧ (∑ k : Fin (2 * M), Q.omega k = 1)
  | .linearMode =>
      C.sigmaA = 0 ∧ (∑ k : Fin (2 * M), Q.omega k = 1) ∧
        (∑ k : Fin (2 * M), Q.omega k * Q.mu k = 0)

/-- Characterization of `Mode1D.IsBasisMode` on `Mode1D.expMode`. -/
@[simp, grind =] theorem isBasisMode_expMode_iff {M : ℕ} (C : Cell1D) (Q : Quad1D M) (lam : ℝ)
    (xi : Fin (2 * M) → ℝ) :
    (expMode lam xi).IsBasisMode C Q ↔ C.matLambda Q *ᵥ xi = lam • xi ∧ lam ≠ 0 := Iff.rfl

/-- Characterization of `Mode1D.IsBasisMode` on `Mode1D.constMode`. -/
@[simp, grind =] theorem isBasisMode_constMode_iff {M : ℕ} (C : Cell1D) (Q : Quad1D M) :
    (constMode : Mode1D M).IsBasisMode C Q ↔
      C.sigmaA = 0 ∧ (∑ k : Fin (2 * M), Q.omega k = 1) := Iff.rfl

/-- Characterization of `Mode1D.IsBasisMode` on `Mode1D.linearMode`. -/
@[simp, grind =] theorem isBasisMode_linearMode_iff {M : ℕ} (C : Cell1D) (Q : Quad1D M) :
    (linearMode : Mode1D M).IsBasisMode C Q ↔
      C.sigmaA = 0 ∧ (∑ k : Fin (2 * M), Q.omega k = 1) ∧
        (∑ k : Fin (2 * M), Q.omega k * Q.mu k = 0) := Iff.rfl

/-- Every fundamental cell basis mode satisfies `Cell1D.SolvesODE` identically on `ℝ`. -/
theorem solvesODE {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    {mode : Mode1D M} (hmode : mode.IsBasisMode C Q) :
    C.SolvesODE Q (mode.eval C Q) := by
  intro x m
  cases mode with
  | expMode lam xi =>
    rcases hmode with ⟨heig, _⟩
    dsimp only [eval]
    set a := if lam < 0 then C.xL else C.xR
    have hlin : HasDerivAt (fun t ↦ lam * (t - a) / C.eps) (lam / C.eps) x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul lam).div_const C.eps
    have hexp : HasDerivAt (fun t ↦ Real.exp (lam * (t - a) / C.eps) * xi m)
        (Real.exp (lam * (x - a) / C.eps) * (lam / C.eps) * xi m) x := by
      simpa [mul_assoc] using hlin.exp.mul_const (xi m)
    have hbal := transportEigenpair_balance C.eps_pos.ne' Q.mu_ne_zero heig m
    have hsum : (∑ k : Fin (2 * M), Q.omega k * (Real.exp (lam * (x - a) / C.eps) * xi k)) =
        Real.exp (lam * (x - a) / C.eps) * ∑ k : Fin (2 * M), Q.omega k * xi k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs : Real.exp (lam * (x - a) / C.eps) * (lam / C.eps) * xi m =
        (-(C.sigmaT / C.eps) * (Real.exp (lam * (x - a) / C.eps) * xi m) +
          (C.sigmaT / C.eps - C.eps * C.sigmaA) *
            ∑ k : Fin (2 * M), Q.omega k * (Real.exp (lam * (x - a) / C.eps) * xi k)) /
          Q.mu m := by
      rw [hsum]
      refine eq_div_of_mul_eq (Q.mu_ne_zero m) ?_
      linear_combination Real.exp (lam * (x - a) / C.eps) * hbal
    exact hrhs ▸ hexp
  | constMode =>
    rcases hmode with ⟨hsa, hw⟩
    dsimp only [eval]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 x := hasDerivAt_const x 1
    have hsum : (∑ k : Fin (2 * M), Q.omega k * (1 : ℝ)) = 1 := by simpa using hw
    have hrhs : (0 : ℝ) = (-(C.sigmaT / C.eps) * 1 +
        (C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ k : Fin (2 * M), Q.omega k * (1 : ℝ)) / Q.mu m := by rw [hsum, hsa]; ring
    exact hrhs ▸ h0
  | linearMode =>
    rcases hmode with ⟨hsa, hw, hm1⟩
    dsimp only [eval]
    have hd : HasDerivAt (fun t : ℝ ↦ (C.sigmaT / C.eps) * t - Q.mu m) (C.sigmaT / C.eps) x := by
      simpa using ((hasDerivAt_id x).const_mul (C.sigmaT / C.eps)).sub_const (Q.mu m)
    have hsum : (∑ k : Fin (2 * M), Q.omega k * ((C.sigmaT / C.eps) * x - Q.mu k)) =
        (C.sigmaT / C.eps) * x := by
      have hterm : ∀ k : Fin (2 * M), Q.omega k * ((C.sigmaT / C.eps) * x - Q.mu k) =
          ((C.sigmaT / C.eps) * x) * Q.omega k - Q.omega k * Q.mu k := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hm1]; ring
    have hrhs : C.sigmaT / C.eps =
        (-(C.sigmaT / C.eps) * ((C.sigmaT / C.eps) * x - Q.mu m) +
          (C.sigmaT / C.eps - C.eps * C.sigmaA) *
            ∑ k : Fin (2 * M), Q.omega k * ((C.sigmaT / C.eps) * x - Q.mu k)) / Q.mu m := by
      rw [hsum, hsa]; field_simp [Q.mu_ne_zero m, C.eps_pos.ne']; ring
    exact hrhs ▸ hd

end Mode1D

/-- Bundled `2 * M`-column fundamental cell basis on `(C, Q)`, generating the `(2 * M) × (2 * M)`
fundamental matrix `A_i(x)` and linear-combination field `ψ_i(x) = A_i(x) α_i`. -/
@[ext]
structure CellBasis1D (M : ℕ) (C : Cell1D) (Q : Quad1D M) where
  /-- The `2 * M` fundamental basis modes forming the columns of `A_i(x)`. -/
  modes : Fin (2 * M) → Mode1D M
  /-- Proof that every column satisfies `Mode1D.IsBasisMode`. -/
  isBasis : ∀ k, (modes k).IsBasisMode C Q

namespace CellBasis1D

section SingleCell

variable {M : ℕ} {C : Cell1D} {Q : Quad1D M} (B : CellBasis1D M C Q)

/-- Fundamental `(2 * M) × (2 * M)` cell matrix `A_i(x)` whose `k`-th column evaluates `modes k`. -/
noncomputable def matrixAt (x : ℝ) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m k ↦ (B.modes k).eval C Q x m

/-- Unfolding formula for `CellBasis1D.matrixAt`. -/
theorem matrixAt_def (x : ℝ) : B.matrixAt x = Matrix.of fun m k ↦ (B.modes k).eval C Q x m := rfl

/-- Negative-velocity (`m < M`, top) `M × (2 * M)` subblock `A_i^t(x)`. -/
noncomputable def topMatrixAt (x : ℝ) : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  Matrix.of fun i k ↦ B.matrixAt x (Quad1D.negIdx i) k

/-- Unfolding formula for `CellBasis1D.topMatrixAt`. -/
theorem topMatrixAt_def (x : ℝ) :
    B.topMatrixAt x = Matrix.of fun i k ↦ B.matrixAt x (Quad1D.negIdx i) k := rfl

/-- Positive-velocity (`M ≤ m`, bottom) `M × (2 * M)` subblock `A_i^b(x)`. -/
noncomputable def botMatrixAt (x : ℝ) : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  Matrix.of fun i k ↦ B.matrixAt x (Quad1D.posIdx i) k

/-- Unfolding formula for `CellBasis1D.botMatrixAt`. -/
theorem botMatrixAt_def (x : ℝ) :
    B.botMatrixAt x = Matrix.of fun i k ↦ B.matrixAt x (Quad1D.posIdx i) k := rfl

/-- Entrywise evaluation of `CellBasis1D.matrixAt`. -/
@[simp, grind =] theorem matrixAt_apply (x : ℝ) (m k : Fin (2 * M)) :
    B.matrixAt x m k = (B.modes k).eval C Q x m := rfl

/-- Entrywise evaluation of `CellBasis1D.topMatrixAt`. -/
@[simp, grind =] theorem topMatrixAt_apply (x : ℝ) (i : Fin M) (k : Fin (2 * M)) :
    B.topMatrixAt x i k = (B.modes k).eval C Q x (Quad1D.negIdx i) := rfl

/-- Entrywise evaluation of `CellBasis1D.botMatrixAt`. -/
@[simp, grind =] theorem botMatrixAt_apply (x : ℝ) (i : Fin M) (k : Fin (2 * M)) :
    B.botMatrixAt x i k = (B.modes k).eval C Q x (Quad1D.posIdx i) := rfl

/-- Evaluated 1D cell angular flux `ψ_i(x) = A_i(x) α_i` for coefficient vector `α`. -/
noncomputable def eval (α : Fin (2 * M) → ℝ) (x : ℝ) : Fin (2 * M) → ℝ :=
  B.matrixAt x *ᵥ α

/-- Unfolding formula for `CellBasis1D.eval`. -/
theorem eval_def (α : Fin (2 * M) → ℝ) (x : ℝ) : B.eval α x = B.matrixAt x *ᵥ α := rfl

/-- Ordinate-wise expansion of `CellBasis1D.eval` as a linear combination of basis modes. -/
@[simp, grind =] theorem eval_apply (α : Fin (2 * M) → ℝ) (x : ℝ) (m : Fin (2 * M)) :
    B.eval α x m = ∑ k : Fin (2 * M), (B.modes k).eval C Q x m * α k := by
  simp [eval, Matrix.mulVec, dotProduct]

/-- Evaluating `topMatrixAt x *ᵥ α` at `i : Fin M` extracts the `negIdx i` ordinate of `eval`. -/
theorem topMatrixAt_mulVec_apply (x : ℝ) (α : Fin (2 * M) → ℝ) (i : Fin M) :
    (B.topMatrixAt x *ᵥ α) i = B.eval α x (Quad1D.negIdx i) := by
  simp [Matrix.mulVec, dotProduct]

/-- Evaluating `botMatrixAt x *ᵥ α` at `i : Fin M` extracts the `posIdx i` ordinate of `eval`. -/
theorem botMatrixAt_mulVec_apply (x : ℝ) (α : Fin (2 * M) → ℝ) (i : Fin M) :
    (B.botMatrixAt x *ᵥ α) i = B.eval α x (Quad1D.posIdx i) := by
  simp [Matrix.mulVec, dotProduct]

end SingleCell

/-- Full `2 * M`-ordinate equality `A₁(x₁) α₁ = A₂(x₂) α₂` splits into equality of the negative-half
(`topMatrixAt`) and positive-half (`botMatrixAt`) `M`-vectors. -/
theorem matrixAt_mulVec_eq_iff {M : ℕ} {C₁ C₂ : Cell1D} {Q₁ Q₂ : Quad1D M}
    (B₁ : CellBasis1D M C₁ Q₁) (B₂ : CellBasis1D M C₂ Q₂)
    (x₁ x₂ : ℝ) (α₁ α₂ : Fin (2 * M) → ℝ) :
    B₁.matrixAt x₁ *ᵥ α₁ = B₂.matrixAt x₂ *ᵥ α₂ ↔
      B₁.topMatrixAt x₁ *ᵥ α₁ = B₂.topMatrixAt x₂ *ᵥ α₂ ∧
        B₁.botMatrixAt x₁ *ᵥ α₁ = B₂.botMatrixAt x₂ *ᵥ α₂ := by
  constructor
  · intro h
    constructor <;> ext i
    · rw [topMatrixAt_mulVec_apply, topMatrixAt_mulVec_apply, eval_def, eval_def, h]
    · rw [botMatrixAt_mulVec_apply, botMatrixAt_mulVec_apply, eval_def, eval_def, h]
  · rintro ⟨htop, hbot⟩
    ext m
    by_cases hm : m.val < M
    · rw [← Quad1D.negIdx_of_lt hm]
      have hi := congrFun htop ⟨m.val, hm⟩
      rwa [topMatrixAt_mulVec_apply, topMatrixAt_mulVec_apply, eval_def, eval_def] at hi
    · rw [← Quad1D.posIdx_of_not_lt hm]
      have hi := congrFun hbot ⟨m.val - M, by omega⟩
      rwa [botMatrixAt_mulVec_apply, botMatrixAt_mulVec_apply, eval_def, eval_def] at hi

/-- Every linear combination `ψ_i(x) = A_i(x) α_i` solves `Cell1D.SolvesODE` identically on `ℝ`. -/
theorem eval_solvesODE {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    (B : CellBasis1D M C Q) (α : Fin (2 * M) → ℝ) :
    C.SolvesODE Q (B.eval α) := by
  intro x m
  have hsum : HasDerivAt (fun t ↦ ∑ k : Fin (2 * M), (B.modes k).eval C Q t m * α k)
      (∑ k : Fin (2 * M), ((-(C.sigmaT / C.eps) * (B.modes k).eval C Q x m +
        (C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ j : Fin (2 * M), Q.omega j * (B.modes k).eval C Q x j) / Q.mu m) * α k) x :=
    HasDerivAt.fun_sum fun k _ ↦ ((B.modes k).solvesODE (B.isBasis k) x m).mul_const (α k)
  have hfun : (fun t ↦ B.eval α t m) =
      fun t ↦ ∑ k : Fin (2 * M), (B.modes k).eval C Q t m * α k :=
    funext fun t ↦ eval_apply B α t m
  have hrhs : (∑ k : Fin (2 * M), ((-(C.sigmaT / C.eps) * (B.modes k).eval C Q x m +
      (C.sigmaT / C.eps - C.eps * C.sigmaA) *
        ∑ j : Fin (2 * M), Q.omega j * (B.modes k).eval C Q x j) / Q.mu m) * α k) =
      (-(C.sigmaT / C.eps) * B.eval α x m +
        (C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ j : Fin (2 * M), Q.omega j * B.eval α x j) / Q.mu m := by
    have hcomm : (C.sigmaT / C.eps - C.eps * C.sigmaA) *
        ∑ j : Fin (2 * M), Q.omega j * B.eval α x j =
        ∑ k : Fin (2 * M), ((C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ j : Fin (2 * M), Q.omega j * (B.modes k).eval C Q x j) * α k := by
      simp_rw [eval_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm, eval_apply B α x m, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hfun ▸ hrhs ▸ hsum

/-- Uniform boundedness on `[xL, xR]` of every endpoint-anchored exponential mode with respect to
`ε > 0`: `‖(expMode lam xi).eval C Q x m‖ ≤ ‖xi m‖`. -/
theorem expMode_abs_le_one_on_cell {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    {lam : ℝ} {xi : Fin (2 * M) → ℝ} {x : ℝ} (hx : x ∈ Set.Icc C.xL C.xR) (m : Fin (2 * M)) :
    ‖(Mode1D.expMode lam xi).eval C Q x m‖ ≤ ‖xi m‖ := by
  rw [Mode1D.eval_expMode]
  have hexp_le : Real.exp (lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ C.eps_pos.le
    split_ifs with hneg
    · exact mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hx.1)
    · exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hneg) (sub_nonpos.mpr hx.2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) hexp_le

end CellBasis1D

/-- Multi-cell 1D partitioned domain `x_0 < x_1 < ... < x_{k + 1}` with `k + 1` cells, compatible
`Cell1D` records, and a `CellBasis1D` on every cell. -/
@[ext]
structure Partition1D (M I_minus_one : ℕ) (Q : Quad1D M) where
  /-- Strictly increasing spatial grid nodes `x_0 < x_1 < ... < x_I`. -/
  nodes : Fin (I_minus_one + 2) → ℝ
  /-- Strict monotonicity of the spatial grid nodes. -/
  nodes_strictMono : StrictMono nodes
  /-- Cell geometry and cross sections on each cell `i : Fin (I_minus_one + 1)`. -/
  cells : Fin (I_minus_one + 1) → Cell1D
  /-- Left endpoint compatibility `(cells i).xL = nodes i.castSucc`. -/
  cell_xL : ∀ i : Fin (I_minus_one + 1), (cells i).xL = nodes i.castSucc
  /-- Right endpoint compatibility `(cells i).xR = nodes i.succ`. -/
  cell_xR : ∀ i : Fin (I_minus_one + 1), (cells i).xR = nodes i.succ
  /-- Fundamental `2 * M`-mode cell basis `A_i(x)` on each cell. -/
  basis : ∀ i : Fin (I_minus_one + 1), CellBasis1D M (cells i) Q

namespace Partition1D

section Global

variable {M k : ℕ} {Q : Quad1D M} (G : Partition1D M k Q)

/-- Left inflow boundary block `A_0^b(x_0)` on the first cell. -/
noncomputable def leftBdyBlock : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  (G.basis 0).botMatrixAt (G.nodes 0)

/-- Unfolding formula for `Partition1D.leftBdyBlock`. -/
theorem leftBdyBlock_def : G.leftBdyBlock = (G.basis 0).botMatrixAt (G.nodes 0) := rfl

/-- Entrywise evaluation of `Partition1D.leftBdyBlock`. -/
@[simp, grind =] theorem leftBdyBlock_apply (r : Fin M) (c : Fin (2 * M)) :
    G.leftBdyBlock r c = ((G.basis 0).modes c).eval (G.cells 0) Q (G.nodes 0) (Quad1D.posIdx r) :=
  rfl

/-- Action of `leftBdyBlock` on a cell coefficient vector `α` in terms of `CellBasis1D.eval`. -/
theorem leftBdyBlock_mulVec_apply (α : Fin (2 * M) → ℝ) (i : Fin M) :
    (G.leftBdyBlock *ᵥ α) i = (G.basis 0).eval α (G.nodes 0) (Quad1D.posIdx i) :=
  (G.basis 0).botMatrixAt_mulVec_apply (G.nodes 0) α i

/-- Right inflow boundary block `A_k^t(x_{k + 1})` on the last cell. -/
noncomputable def rightBdyBlock : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  (G.basis (Fin.last k)).topMatrixAt (G.nodes (Fin.last (k + 1)))

/-- Unfolding formula for `Partition1D.rightBdyBlock`. -/
theorem rightBdyBlock_def :
    G.rightBdyBlock = (G.basis (Fin.last k)).topMatrixAt (G.nodes (Fin.last (k + 1))) := rfl

/-- Entrywise evaluation of `Partition1D.rightBdyBlock`. -/
@[simp, grind =] theorem rightBdyBlock_apply (r : Fin M) (c : Fin (2 * M)) :
    G.rightBdyBlock r c =
      ((G.basis (Fin.last k)).modes c).eval (G.cells (Fin.last k)) Q
        (G.nodes (Fin.last (k + 1))) (Quad1D.negIdx r) := rfl

/-- Action of `rightBdyBlock` on a cell coefficient vector `α` in terms of `CellBasis1D.eval`. -/
theorem rightBdyBlock_mulVec_apply (α : Fin (2 * M) → ℝ) (i : Fin M) :
    (G.rightBdyBlock *ᵥ α) i =
      (G.basis (Fin.last k)).eval α (G.nodes (Fin.last (k + 1))) (Quad1D.negIdx i) :=
  (G.basis (Fin.last k)).topMatrixAt_mulVec_apply (G.nodes (Fin.last (k + 1))) α i

/-- Global boundary and interface continuity predicate on cell coefficient vectors
`α : Fin (k + 1) → Fin (2 * M) → ℝ` for inflow boundary data `(psiL, psiR)`. -/
def IsGlobalSolution (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) : Prop :=
  G.leftBdyBlock *ᵥ α 0 = psiL ∧
    (∀ i : Fin k, (G.basis i.castSucc).matrixAt (G.nodes i.castSucc.succ) *ᵥ α i.castSucc =
      (G.basis i.succ).matrixAt (G.nodes i.succ.castSucc) *ᵥ α i.succ) ∧
    G.rightBdyBlock *ᵥ α (Fin.last k) = psiR

/-- Unfolding formula for `Partition1D.IsGlobalSolution`. -/
theorem isGlobalSolution_def (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    G.IsGlobalSolution psiL psiR α ↔
      G.leftBdyBlock *ᵥ α 0 = psiL ∧
        (∀ i : Fin k, (G.basis i.castSucc).matrixAt (G.nodes i.castSucc.succ) *ᵥ α i.castSucc =
          (G.basis i.succ).matrixAt (G.nodes i.succ.castSucc) *ᵥ α i.succ) ∧
        G.rightBdyBlock *ᵥ α (Fin.last k) = psiR := Iff.rfl

/-- Whenever `α` satisfies `Partition1D.IsGlobalSolution`, the reconstructed piecewise angular flux
`ψ_i(x) = A_i(x) α_i` solves `Cell1D.SolvesODE` on every cell and satisfies all discrete inflow
boundary and interior interface continuity conditions. -/
theorem reconstructed_field_exact {psiL psiR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hsol : G.IsGlobalSolution psiL psiR α) :
    (∀ i : Fin (k + 1), (G.cells i).SolvesODE Q ((G.basis i).eval (α i))) ∧
    (∀ m : Fin M, (G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.posIdx m) = psiL m) ∧
    (∀ i : Fin k, ∀ m : Fin (2 * M),
      (G.basis i.castSucc).eval (α i.castSucc) (G.nodes i.castSucc.succ) m =
        (G.basis i.succ).eval (α i.succ) (G.nodes i.succ.castSucc) m) ∧
    (∀ m : Fin M,
      (G.basis (Fin.last k)).eval (α (Fin.last k)) (G.nodes (Fin.last (k + 1)))
        (Quad1D.negIdx m) = psiR m) :=
  ⟨fun i ↦ (G.basis i).eval_solvesODE (α i),
    fun m ↦ by rw [← G.leftBdyBlock_mulVec_apply, hsol.1],
    fun i m ↦ congrFun (hsol.2.1 i) m,
    fun m ↦ by rw [← G.rightBdyBlock_mulVec_apply, hsol.2.2]⟩

end Global

end Partition1D

/-! ### 3. Linear Independence of 1D Cell Basis Modes and Asymptotic Singular Decay -/

private lemma exp_linear_combination_eq_zero {ι : Type*} (S : Finset ι) (r c : ι → ℝ)
    (hr : Set.InjOn r S) (hsum : ∀ x : ℝ, ∑ i ∈ S, c i * Real.exp (r i * x) = 0) :
    ∀ i ∈ S, c i = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | @insert a T ha ih =>
    have hderiv_zero : ∀ x : ℝ, ∑ i ∈ insert a T, (c i * r i) * Real.exp (r i * x) = 0 := fun x ↦ by
      have hd1 : HasDerivAt (fun t ↦ ∑ i ∈ insert a T, c i * Real.exp (r i * t))
          (∑ i ∈ insert a T, (c i * r i) * Real.exp (r i * x)) x :=
        HasDerivAt.fun_sum fun i _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ r i * t) (r i) x := by
            simpa using (hasDerivAt_id x).const_mul (r i)
          simpa [mul_assoc, mul_comm, mul_left_comm] using hlin.exp.const_mul (c i)
      have hd0 : HasDerivAt (fun t ↦ ∑ i ∈ insert a T, c i * Real.exp (r i * t)) 0 x := by
        rw [funext hsum]; exact hasDerivAt_const x 0
      exact hd1.unique hd0
    have hT_sum : ∀ x : ℝ, ∑ i ∈ T, (c i * (r i - r a)) * Real.exp (r i * x) = 0 := fun x ↦ by
      have hsub : (∑ i ∈ insert a T, (c i * r i) * Real.exp (r i * x)) -
          r a * (∑ i ∈ insert a T, c i * Real.exp (r i * x)) = 0 := by
        rw [hderiv_zero x, hsum x, mul_zero, sub_zero]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha] at hsub
      rw [show (c a * r a) * Real.exp (r a * x) - r a * (c a * Real.exp (r a * x)) = 0 by ring,
        zero_add] at hsub
      rw [← hsub]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcT_mul := ih (fun i ↦ c i * (r i - r a)) (hr.mono (Finset.subset_insert a T)) hT_sum
    have hcT : ∀ i ∈ T, c i = 0 := fun i hi ↦ by
      have hne_idx : i ≠ a := fun hia ↦ ha (hia ▸ hi)
      have hne_r : r i - r a ≠ 0 := sub_ne_zero.mpr fun hreq ↦ hne_idx
        (hr (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a T) hreq)
      exact (mul_eq_zero.mp (hcT_mul i hi)).resolve_right hne_r
    have hca : c a = 0 := by
      have h0 := hsum 0
      rw [Finset.sum_insert ha, mul_zero, Real.exp_zero, mul_one,
        Finset.sum_eq_zero (fun i hi ↦ by rw [hcT i hi, zero_mul]), add_zero] at h0
      exact h0
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiT
    · exact hca
    · exact hcT i hiT

namespace CellBasis1D

/-- Linear independence of the `2 * M` cell basis modes over `ℝ`: any coefficient vector `α` whose
reconstructed field `B.eval α` vanishes identically on `ℝ` must be zero. -/
def ModesLinearIndependent {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    (B : CellBasis1D M C Q) : Prop :=
  ∀ α : Fin (2 * M) → ℝ, (∀ x : ℝ, B.eval α x = 0) → α = 0

/-- Unfolding formula for `CellBasis1D.ModesLinearIndependent`. -/
theorem modesLinearIndependent_def {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    (B : CellBasis1D M C Q) :
    B.ModesLinearIndependent ↔ ∀ α : Fin (2 * M) → ℝ, (∀ x : ℝ, B.eval α x = 0) → α = 0 :=
  Iff.rfl

private theorem expMode_eval_mul_split {M : ℕ} (C : Cell1D) (Q : Quad1D M)
    (lam : ℝ) (xi : Fin (2 * M) → ℝ) (a x : ℝ) (m : Fin (2 * M)) :
    (Mode1D.expMode lam xi).eval C Q x m * a =
      (a * Real.exp (-(lam * (if lam < 0 then C.xL else C.xR) / C.eps)) * xi m) *
        Real.exp ((lam / C.eps) * x) := by
  rw [Mode1D.eval_expMode, show lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps =
    -(lam * (if lam < 0 then C.xL else C.xR) / C.eps) + (lam / C.eps) * x by ring, Real.exp_add]
  ring

/-- Linear independence criterion for pure exponential bases: if all `2 * M` modes are exponential
modes with pairwise distinct eigenvalues `lam_k` and nonzero eigenvectors `xi_k ≠ 0`, then
`B.ModesLinearIndependent` holds. -/
theorem modesLinearIndependent_of_expModes {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    (B : CellBasis1D M C Q) (lam : Fin (2 * M) → ℝ) (xi : Fin (2 * M) → Fin (2 * M) → ℝ)
    (hmodes : ∀ k, B.modes k = .expMode (lam k) (xi k))
    (hlam_inj : Function.Injective lam) (hxi_ne : ∀ k, xi k ≠ 0) :
    B.ModesLinearIndependent := by
  intro α hzero
  have hr_inj : Set.InjOn (fun k : Fin (2 * M) ↦ lam k / C.eps)
      (Finset.univ : Finset (Fin (2 * M))) :=
    fun _ _ _ _ heq ↦ hlam_inj ((div_left_inj₀ C.eps_pos.ne').mp heq)
  have hcoeff : ∀ m k : Fin (2 * M),
      α k * Real.exp (-(lam k * (if lam k < 0 then C.xL else C.xR) / C.eps)) * xi k m = 0 := by
    intro m k
    refine exp_linear_combination_eq_zero Finset.univ (fun j ↦ lam j / C.eps)
      (fun j ↦ α j * Real.exp (-(lam j * (if lam j < 0 then C.xL else C.xR) / C.eps)) * xi j m)
      hr_inj (fun x ↦ ?_) k (Finset.mem_univ k)
    have hx := congrFun (hzero x) m
    rw [eval_apply, Pi.zero_apply] at hx
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [hmodes j, expMode_eval_mul_split]).symm.trans hx
  ext k
  obtain ⟨m, hm⟩ : ∃ m, xi k m ≠ 0 := Function.ne_iff.mp (hxi_ne k)
  rcases mul_eq_zero.mp (hcoeff m k) with h1 | h2
  · exact (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)
  · exact False.elim (hm h2)

/-- Linear independence criterion for zero-absorption bases (`1 ≤ M`): if mode `0` is `constMode`,
mode `1` is `linearMode`, and all modes `k` with `2 ≤ k.val` are exponential modes with nonzero
pairwise distinct eigenvalues `lam_k` and nonzero eigenvectors `xi_k ≠ 0`, then
`B.ModesLinearIndependent` holds. -/
theorem modesLinearIndependent_of_zeroAbsModes {M : ℕ} (hM : 1 ≤ M) {C : Cell1D} {Q : Quad1D M}
    (B : CellBasis1D M C Q) (lam : Fin (2 * M) → ℝ) (xi : Fin (2 * M) → Fin (2 * M) → ℝ)
    (hmode0 : B.modes ⟨0, by omega⟩ = .constMode)
    (hmode1 : B.modes ⟨1, by omega⟩ = .linearMode)
    (hmodes_exp : ∀ k : Fin (2 * M), 2 ≤ k.val → B.modes k = .expMode (lam k) (xi k))
    (hlam_ne : ∀ k : Fin (2 * M), 2 ≤ k.val → lam k ≠ 0)
    (hlam_inj : ∀ k₁ k₂ : Fin (2 * M), 2 ≤ k₁.val → 2 ≤ k₂.val → lam k₁ = lam k₂ → k₁ = k₂)
    (hxi_ne : ∀ k : Fin (2 * M), 2 ≤ k.val → xi k ≠ 0) :
    B.ModesLinearIndependent := by
  intro α hzero
  let k0 : Fin (2 * M) := ⟨0, by omega⟩
  let k1 : Fin (2 * M) := ⟨1, by omega⟩
  let S : Finset (Fin (2 * M)) := Finset.univ.filter fun k ↦ 2 ≤ k.val
  let r : Fin (2 * M) → ℝ := fun k ↦ lam k / C.eps
  let c : Fin (2 * M) → Fin (2 * M) → ℝ := fun m k ↦
    α k * Real.exp (-(lam k * (if lam k < 0 then C.xL else C.xR) / C.eps)) * xi k m
  have hsplit : ∀ x : ℝ, ∀ m : Fin (2 * M),
      α k0 + α k1 * ((C.sigmaT / C.eps) * x - Q.mu m) +
        ∑ k ∈ S, c m k * Real.exp (r k * x) = 0 := by
    intro x m
    have hx := congrFun (hzero x) m
    rw [eval_apply, Pi.zero_apply] at hx
    have huniv : Finset.univ = insert k0 (insert k1 S) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, S, k0, k1, Fin.ext_iff,
        true_and, true_iff]; omega
    have hk0_not : k0 ∉ insert k1 S := by simp [S, k0, k1, Fin.ext_iff]
    have hk1_not : k1 ∉ S := by simp [S, k1]
    rw [huniv, Finset.sum_insert hk0_not, Finset.sum_insert hk1_not, hmode0,
      Mode1D.eval_constMode, one_mul, hmode1, Mode1D.eval_linearMode] at hx
    have hexp_sum : (∑ k ∈ S, (B.modes k).eval C Q x m * α k) =
        ∑ k ∈ S, c m k * Real.exp (r k * x) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hmodes_exp k (Finset.mem_filter.mp hk).2, expMode_eval_mul_split]
    rw [hexp_sum] at hx; linarith
  have hd1 : ∀ x : ℝ, ∀ m : Fin (2 * M),
      α k1 * (C.sigmaT / C.eps) + ∑ k ∈ S, (c m k * r k) * Real.exp (r k * x) = 0 := by
    intro x m
    have h_lin : HasDerivAt (fun t : ℝ ↦ α k1 * ((C.sigmaT / C.eps) * t - Q.mu m))
        (α k1 * (C.sigmaT / C.eps)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (C.sigmaT / C.eps) * t - Q.mu m)
          (C.sigmaT / C.eps) x := by
        simpa using ((hasDerivAt_id x).const_mul (C.sigmaT / C.eps)).sub_const (Q.mu m)
      exact h1.const_mul (α k1)
    have h_exp : HasDerivAt (fun t ↦ ∑ k ∈ S, c m k * Real.exp (r k * t))
        (∑ k ∈ S, (c m k * r k) * Real.exp (r k * x)) x :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ r k * t) (r k) x := by
          simpa using (hasDerivAt_id x).const_mul (r k)
        simpa [mul_assoc, mul_comm, mul_left_comm] using hlin.exp.const_mul (c m k)
    have h_tot := ((hasDerivAt_const x (α k0)).add h_lin).add h_exp
    rw [zero_add] at h_tot
    have h_zero : HasDerivAt (fun t ↦ α k0 + α k1 * ((C.sigmaT / C.eps) * t - Q.mu m) +
        ∑ k ∈ S, c m k * Real.exp (r k * t)) 0 x := by
      rw [funext fun t ↦ hsplit t m]; exact hasDerivAt_const x 0
    exact h_tot.unique h_zero
  have hd2 : ∀ x : ℝ, ∀ m : Fin (2 * M),
      ∑ k ∈ S, (c m k * r k ^ 2) * Real.exp (r k * x) = 0 := by
    intro x m
    have h_exp : HasDerivAt (fun t ↦ ∑ k ∈ S, (c m k * r k) * Real.exp (r k * t))
        (∑ k ∈ S, (c m k * r k ^ 2) * Real.exp (r k * x)) x :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ r k * t) (r k) x := by
          simpa using (hasDerivAt_id x).const_mul (r k)
        convert hlin.exp.const_mul (c m k * r k) using 1; ring
    have h_tot := (hasDerivAt_const x (α k1 * (C.sigmaT / C.eps))).add h_exp
    rw [zero_add] at h_tot
    have h_zero : HasDerivAt (fun t ↦ α k1 * (C.sigmaT / C.eps) +
        ∑ k ∈ S, (c m k * r k) * Real.exp (r k * t)) 0 x := by
      rw [funext fun t ↦ hd1 t m]; exact hasDerivAt_const x 0
    exact h_tot.unique h_zero
  have hr_inj : Set.InjOn r S := fun k₁ hk₁ k₂ hk₂ heq ↦
    hlam_inj k₁ k₂ (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
      ((div_left_inj₀ C.eps_pos.ne').mp heq)
  have hα_exp : ∀ k : Fin (2 * M), 2 ≤ k.val → α k = 0 := fun k hk2 ↦ by
    obtain ⟨m, hm⟩ : ∃ m, xi k m ≠ 0 := Function.ne_iff.mp (hxi_ne k hk2)
    have hcm := exp_linear_combination_eq_zero S r (fun j ↦ c m j * r j ^ 2)
      hr_inj (fun x ↦ hd2 x m) k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk2⟩)
    have hr_ne : r k ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero (hlam_ne k hk2) C.eps_pos.ne')
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hcm).resolve_right hr_ne) with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)
    · exact False.elim (hm h2)
  have hα1 : α k1 = 0 := by
    have h10 := hd1 0 k0
    rw [Finset.sum_eq_zero (fun k hk ↦ by
      dsimp only [c]; rw [hα_exp k (Finset.mem_filter.mp hk).2]; ring), add_zero] at h10
    exact (mul_eq_zero.mp h10).resolve_right (div_ne_zero C.sigmaT_pos.ne' C.eps_pos.ne')
  have hα0 : α k0 = 0 := by
    have h00 := hsplit 0 k0
    rw [hα1, zero_mul, add_zero, Finset.sum_eq_zero (fun k hk ↦ by
      dsimp only [c]; rw [hα_exp k (Finset.mem_filter.mp hk).2]; ring), add_zero] at h00
    exact h00
  ext k
  by_cases hk0 : k.val = 0
  · rw [show k = k0 from Fin.ext hk0, hα0, Pi.zero_apply]
  · by_cases hk1 : k.val = 1
    · rw [show k = k1 from Fin.ext hk1, hα1, Pi.zero_apply]
    · exact hα_exp k (by omega)

/-- Combined linear independence criterion covering both the pure exponential regime and the
zero-absorption polynomial-plus-exponential regime. -/
theorem modesLinearIndependent_of_cases {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    (B : CellBasis1D M C Q)
    (h : (∃ (lam : Fin (2 * M) → ℝ) (xi : Fin (2 * M) → Fin (2 * M) → ℝ),
            (∀ k, B.modes k = .expMode (lam k) (xi k)) ∧
            Function.Injective lam ∧ ∀ k, xi k ≠ 0) ∨
          ∃ (hM : 1 ≤ M) (lam : Fin (2 * M) → ℝ) (xi : Fin (2 * M) → Fin (2 * M) → ℝ),
            B.modes ⟨0, by omega⟩ = .constMode ∧
            B.modes ⟨1, by omega⟩ = .linearMode ∧
            (∀ k : Fin (2 * M), 2 ≤ k.val → B.modes k = .expMode (lam k) (xi k)) ∧
            (∀ k : Fin (2 * M), 2 ≤ k.val → lam k ≠ 0) ∧
            (∀ k₁ k₂ : Fin (2 * M), 2 ≤ k₁.val → 2 ≤ k₂.val → lam k₁ = lam k₂ → k₁ = k₂) ∧
            (∀ k : Fin (2 * M), 2 ≤ k.val → xi k ≠ 0)) :
    B.ModesLinearIndependent := by
  rcases h with ⟨lam, xi, hm, hinj, hne⟩ | ⟨hM, lam, xi, h0, h1, hm, hnz, hinj, hne⟩
  · exact B.modesLinearIndependent_of_expModes lam xi hm hinj hne
  · exact B.modesLinearIndependent_of_zeroAbsModes hM lam xi h0 h1 hm hnz hinj hne

end CellBasis1D

/-- Singular-perturbation boundary-layer decay at the right cell endpoint `xR`: for `xL < xR` and
any negative eigenvalue `lam < 0`, `exp(lam * (xR - xL) / ε) → 0` as `ε → 0⁺`. -/
theorem expMode_neg_tendsto_zero_at_xR {xL xR lam : ℝ} (hx : xL < xR) (hlam : lam < 0) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.exp (lam * (xR - xL) / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let c : ℝ := lam * (xR - xL)
  have hc : c < 0 := mul_neg_of_neg_of_pos hlam (sub_pos.mpr hx)
  have hdiv : Filter.Tendsto (fun ε : ℝ ↦ c / ε)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro B
    by_cases hB : 0 ≤ B
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
        (div_neg_of_neg_of_pos hc hε).le.trans hB
    · push Not at hB
      have hB1 : 0 < -B + 1 := by linarith
      have hδ : 0 < (-c) / (-B + 1) := div_pos (neg_pos.mpr hc) hB1
      refine Filter.eventually_of_mem
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)) self_mem_nhdsWithin)
        fun ε ⟨hε_lt, hε_pos⟩ ↦ ?_
      have hmul1 : ε * (-B + 1) < -c := (lt_div_iff₀ hB1).mp hε_lt
      exact ((div_lt_iff₀ hε_pos).mpr (by nlinarith)).le
  exact Real.tendsto_exp_atBot.comp hdiv

/-! ### 4. Closed-Form `M = 1` Basis and General `M ≥ 1` Spectral Existence on `gaussLegendre1D` -/

private theorem gl1D_one_eigenpair (C : Cell1D) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    let Q := gaussLegendre1D (M := 1) le_rfl
    let lam := sgn * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))
    let xi : Fin 2 → ℝ := ![C.sigmaT + lam / Real.sqrt 3, C.sigmaT - lam / Real.sqrt 3]
    C.matLambda Q *ᵥ xi = lam • xi := by
  intro Q lam xi
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hlam_sq : lam ^ 2 = 3 * C.eps ^ 2 * C.sigmaT * C.sigmaA := by
    dsimp only [lam]
    have hnn : 0 ≤ 3 * C.sigmaT * C.sigmaA := by positivity [C.sigmaT_pos, C.sigmaA_nonneg]
    rw [mul_pow, hsgn, one_mul, mul_pow, Real.sq_sqrt hnn]; ring
  have havg : 1 / 2 * xi 0 + 1 / 2 * xi 1 = C.sigmaT := by
    simp only [xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  ext m
  rw [Cell1D.matLambda_def, transportEigMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, gaussLegendre1D_one_omega 0, gaussLegendre1D_one_omega 1, havg]
  fin_cases m
  · change (Q.mu 0)⁻¹ * ((C.sigmaT - C.eps ^ 2 * C.sigmaA) * C.sigmaT - C.sigmaT * xi 0) =
      lam * xi 0
    rw [gaussLegendre1D_one_mu_zero, one_div, inv_neg, inv_inv]
    dsimp only [xi]; simp only [Matrix.cons_val_zero]
    field_simp [h3ne]
    linear_combination -hlam_sq + C.sigmaT * C.eps ^ 2 * C.sigmaA * hsq3
  · change (Q.mu 1)⁻¹ * ((C.sigmaT - C.eps ^ 2 * C.sigmaA) * C.sigmaT - C.sigmaT * xi 1) =
      lam * xi 1
    rw [gaussLegendre1D_one_mu_one, one_div, inv_inv]
    dsimp only [xi]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [h3ne]
    linear_combination hlam_sq - C.sigmaT * C.eps ^ 2 * C.sigmaA * hsq3

/-- Closed-form two-ordinate (`M = 1`) fundamental `CellBasis1D` on `gaussLegendre1D le_rfl` for
any `C : Cell1D`, using `constMode` and `linearMode` when `C.sigmaA = 0` and the exact
`± ε √(3 σ_T σ_a)` exponential eigenmodes when `0 < C.sigmaA`. -/
noncomputable def gaussLegendre1D_one_cellBasis (C : Cell1D) :
    CellBasis1D 1 C (gaussLegendre1D le_rfl) where
  modes :=
    if C.sigmaA = 0 then
      ![.constMode, .linearMode]
    else
      let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
      ![.expMode (-lam) ![C.sigmaT - lam / Real.sqrt 3, C.sigmaT + lam / Real.sqrt 3],
        .expMode lam ![C.sigmaT + lam / Real.sqrt 3, C.sigmaT - lam / Real.sqrt 3]]
  isBasis k := by
    split_ifs with hsa
    · fin_cases k
      · exact ⟨hsa, gaussLegendre1D_sum_weights le_rfl⟩
      · exact ⟨hsa, gaussLegendre1D_sum_weights le_rfl, gaussLegendre1D_first_moment le_rfl⟩
    · have hsa_pos : 0 < C.sigmaA := lt_of_le_of_ne C.sigmaA_nonneg (Ne.symm hsa)
      have hlam_pos : 0 < C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA) := by
        positivity [C.eps_pos, C.sigmaT_pos, hsa_pos]
      fin_cases k
      · refine ⟨?_, neg_ne_zero.mpr hlam_pos.ne'⟩
        have hn := gl1D_one_eigenpair C (-1) (by norm_num)
        dsimp only at hn; convert hn using 2 <;> ring_nf
      · refine ⟨?_, hlam_pos.ne'⟩
        simpa using gl1D_one_eigenpair C 1 (by norm_num)

/-- Unconditional linear independence of `gaussLegendre1D_one_cellBasis C` for all `C : Cell1D`. -/
theorem gaussLegendre1D_one_cellBasis_modesLinearIndependent (C : Cell1D) :
    (gaussLegendre1D_one_cellBasis C).ModesLinearIndependent := by
  by_cases hsa : C.sigmaA = 0
  · refine (gaussLegendre1D_one_cellBasis C).modesLinearIndependent_of_zeroAbsModes le_rfl
      (fun _ ↦ 0) (fun _ _ ↦ 0) (by simp [gaussLegendre1D_one_cellBasis, hsa])
      (by simp [gaussLegendre1D_one_cellBasis, hsa]) (fun _ hk ↦ by omega) (fun _ hk ↦ by omega)
      (fun _ _ hk _ _ ↦ by omega) (fun _ hk ↦ by omega)
  · have hsa_pos : 0 < C.sigmaA := lt_of_le_of_ne C.sigmaA_nonneg (Ne.symm hsa)
    let lam := C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)
    have hlam_pos : 0 < lam := by positivity [C.eps_pos, C.sigmaT_pos, hsa_pos]
    let xiNeg : Fin 2 → ℝ := ![C.sigmaT - lam / Real.sqrt 3, C.sigmaT + lam / Real.sqrt 3]
    let xiPos : Fin 2 → ℝ := ![C.sigmaT + lam / Real.sqrt 3, C.sigmaT - lam / Real.sqrt 3]
    refine (gaussLegendre1D_one_cellBasis C).modesLinearIndependent_of_expModes
      ![-lam, lam] ![xiNeg, xiPos]
      (fun k ↦ by fin_cases k <;> simp [gaussLegendre1D_one_cellBasis, hsa, lam, xiNeg, xiPos])
      ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · change -lam = lam at hij; linarith
      · change lam = -lam at hij; linarith
      · rfl
    · intro k
      have hpos_coord : 0 < C.sigmaT + lam / Real.sqrt 3 := by positivity [C.sigmaT_pos, hlam_pos]
      fin_cases k <;> intro h0
      · have h1 : C.sigmaT + lam / Real.sqrt 3 = 0 := congrFun h0 1; linarith
      · have h1 : C.sigmaT + lam / Real.sqrt 3 = 0 := congrFun h0 0; linarith

section SecularSpectralExistence

private lemma neg_one_pow_mul_succ (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
  rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]; norm_num

private lemma exists_root_Ioo_of_mul_neg {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hsign : f a * f b < 0) :
    ∃ s ∈ Set.Ioo a b, f s = 0 := by
  have hfa_ne : f a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsign; exact lt_irrefl 0 hsign
  have hfb_ne : f b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  rcases lt_or_gt_of_ne hfa_ne with hfa_neg | hfa_pos
  · obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hab.le hf ⟨hfa_neg.le, by nlinarith⟩
    exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 (by rintro rfl; exact hfa_ne hs_eq),
      lt_of_le_of_ne hs_mem.2 (by rintro rfl; exact hfb_ne hs_eq)⟩, hs_eq⟩
  · obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hab.le hf ⟨by nlinarith, hfa_pos.le⟩
    exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 (by rintro rfl; exact hfa_ne hs_eq),
      lt_of_le_of_ne hs_mem.2 (by rintro rfl; exact hfb_ne hs_eq)⟩, hs_eq⟩

private lemma card_filter_gt_fin {M : ℕ} (r : Fin M) :
    (Finset.univ.filter fun i : Fin M ↦ r < i).card = M - 1 - r.val := by
  rw [← Fintype.card_fin (M - 1 - r.val), ← Finset.card_univ]
  refine Finset.card_bij (fun i hi ↦ (⟨i.val - (r.val + 1), by
      have hlt := Fin.lt_def.mp (Finset.mem_filter.mp hi).2; omega⟩ : Fin (M - 1 - r.val)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ := Fin.lt_def.mp (Finset.mem_filter.mp hi₁).2
    have h₂ := Fin.lt_def.mp (Finset.mem_filter.mp hi₂).2
    have hv := congrArg Fin.val heq; dsimp only at hv; ext; omega
  · intro j _
    exact ⟨⟨j.val + r.val + 1, by omega⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, Fin.lt_def, true_and]; omega,
      by ext; dsimp only; omega⟩

private noncomputable def secularPoly {M : ℕ} (hM : 1 ≤ M) (C : Cell1D) (t : ℝ) : ℝ :=
  let Q := gaussLegendre1D hM
  let γ := C.sigmaT - C.eps ^ 2 * C.sigmaA
  let ν : Fin M → ℝ := fun j ↦ Q.mu (Quad1D.posIdx j)
  let w : Fin M → ℝ := fun j ↦ Q.omega (Quad1D.posIdx j)
  (∏ j : Fin M, (C.sigmaT ^ 2 - t * ν j ^ 2)) -
    ∑ j : Fin M, (2 * γ * w j * C.sigmaT) *
      ∏ i ∈ Finset.univ.erase j, (C.sigmaT ^ 2 - t * ν i ^ 2)

private noncomputable def secularPole {M : ℕ} (hM : 1 ≤ M) (C : Cell1D) (r : Fin M) : ℝ :=
  (C.sigmaT / (gaussLegendre1D hM).mu (Quad1D.posIdx r)) ^ 2

private lemma continuous_secularPoly {M : ℕ} (hM : 1 ≤ M) (C : Cell1D) :
    Continuous (secularPoly hM C) := by
  change Continuous fun t ↦ (∏ j : Fin M, (C.sigmaT ^ 2 - t * (gaussLegendre1D hM).mu
    (Quad1D.posIdx j) ^ 2)) - ∑ j : Fin M, (2 * (C.sigmaT - C.eps ^ 2 * C.sigmaA) *
      (gaussLegendre1D hM).omega (Quad1D.posIdx j) * C.sigmaT) *
        ∏ i ∈ Finset.univ.erase j,
          (C.sigmaT ^ 2 - t * (gaussLegendre1D hM).mu (Quad1D.posIdx i) ^ 2)
  fun_prop

private lemma secularPole_pos {M : ℕ} (hM : 1 ≤ M) (C : Cell1D) (r : Fin M) :
    0 < secularPole hM C r :=
  pow_pos (div_pos C.sigmaT_pos ((gaussLegendre1D hM).mu_posIdx_pos r)) 2

private lemma secularPole_strictAnti {M : ℕ} (hM : 1 ≤ M) (C : Cell1D) :
    StrictAnti (secularPole hM C) := fun i j hij ↦ by
  dsimp only [secularPole]
  have hpos_i := (gaussLegendre1D hM).mu_posIdx_pos i
  have hmono := gaussLegendre1D_strictMono hM (show Quad1D.posIdx i < Quad1D.posIdx j by
    simp only [Fin.lt_def, Quad1D.posIdx_val]; exact Nat.add_lt_add_left (Fin.lt_def.mp hij) M)
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_left C.sigmaT_pos hpos_i hmono)
    (by positivity [C.sigmaT_pos, hpos_i.trans hmono]) (by decide)

private lemma secularPoly_pole_sign {M : ℕ} (hM : 1 ≤ M) (C : Cell1D)
    (hγ : 0 < C.sigmaT - C.eps ^ 2 * C.sigmaA) (r : Fin M) :
    0 < (-1 : ℝ) ^ (M - r.val) * secularPoly hM C (secularPole hM C r) := by
  let Q := gaussLegendre1D hM
  let γ := C.sigmaT - C.eps ^ 2 * C.sigmaA
  let ν : Fin M → ℝ := fun j ↦ Q.mu (Quad1D.posIdx j)
  let w : Fin M → ℝ := fun j ↦ Q.omega (Quad1D.posIdx j)
  have hν_pos : ∀ j, 0 < ν j := fun j ↦ Q.mu_posIdx_pos j
  have hν_mono : StrictMono ν := fun i j hij ↦ gaussLegendre1D_strictMono hM
    (by simp only [Fin.lt_def, Quad1D.posIdx_val]; exact Nat.add_lt_add_left hij M)
  have hterm_eq : ∀ i : Fin M, C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2 =
      (C.sigmaT / ν r) ^ 2 * (ν r ^ 2 - ν i ^ 2) := fun i ↦ by
    have h1 : (C.sigmaT / ν r) ^ 2 * ν r ^ 2 = C.sigmaT ^ 2 := by
      rw [← mul_pow, div_mul_cancel₀ _ (hν_pos r).ne']
    change C.sigmaT ^ 2 - (C.sigmaT / ν r) ^ 2 * ν i ^ 2 =
      (C.sigmaT / ν r) ^ 2 * (ν r ^ 2 - ν i ^ 2)
    linarith [show (C.sigmaT / ν r) ^ 2 * (ν r ^ 2 - ν i ^ 2) =
      (C.sigmaT / ν r) ^ 2 * ν r ^ 2 - (C.sigmaT / ν r) ^ 2 * ν i ^ 2 by ring]
  have hzero_r : C.sigmaT ^ 2 - secularPole hM C r * ν r ^ 2 = 0 := by
    rw [hterm_eq r, sub_self, mul_zero]
  have hval : secularPoly hM C (secularPole hM C r) = -(2 * γ * w r * C.sigmaT) *
      ∏ i ∈ Finset.univ.erase r, (C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2) := by
    dsimp only [secularPoly, Q, γ, ν, w]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero_r,
      Finset.sum_eq_single r (fun j _ hjr ↦ by
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩) hzero_r,
          mul_zero]) (fun hr_not ↦ False.elim (hr_not (mem_univ r))), zero_sub, neg_mul]
  let S_lt := Finset.univ.filter fun i : Fin M ↦ i < r
  let S_gt := Finset.univ.filter fun i : Fin M ↦ r < i
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : S_lt ∪ S_gt = Finset.univ.erase r := by
    ext i; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    exact ⟨fun h ↦ ⟨by rcases h with h | h; exacts [h.ne, h.ne'], trivial⟩,
      fun ⟨hne, _⟩ ↦ lt_or_gt_of_ne hne⟩
  have hlt_pos : 0 < ∏ i ∈ S_lt, (C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2) :=
    Finset.prod_pos fun i hi ↦ by
      rw [hterm_eq i]; exact mul_pos (secularPole_pos hM C r) (sub_pos.mpr
        (pow_lt_pow_left₀ (hν_mono (Finset.mem_filter.mp hi).2) (hν_pos i).le (by decide)))
  have hgt_rw : (∏ i ∈ S_gt, (C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2)) =
      (-1 : ℝ) ^ (M - 1 - r.val) * ∏ i ∈ S_gt, (secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2) := by
    rw [Finset.prod_congr rfl (fun i _ ↦ show C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2 =
      (-1 : ℝ) * (secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2) by ring),
      Finset.prod_mul_distrib, Finset.prod_const, card_filter_gt_fin r]
  have hgt_pos : 0 < ∏ i ∈ S_gt, (secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2) :=
    Finset.prod_pos fun i hi ↦ by
      rw [show secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2 =
        (C.sigmaT / ν r) ^ 2 * (ν i ^ 2 - ν r ^ 2) by linarith [hterm_eq i]]
      exact mul_pos (secularPole_pos hM C r) (sub_pos.mpr
        (pow_lt_pow_left₀ (hν_mono (Finset.mem_filter.mp hi).2) (hν_pos r).le (by decide)))
  have hsign : (-1 : ℝ) ^ (M - 1 - r.val) * (-1 : ℝ) ^ (M - r.val) = -1 := by
    rw [show M - r.val = (M - 1 - r.val) + 1 by omega]; exact neg_one_pow_mul_succ _
  rw [hval, ← hunion, Finset.prod_union hdisj, hgt_rw]
  have hprod_eq : (-1 : ℝ) ^ (M - r.val) * (-(2 * γ * w r * C.sigmaT) *
      ((∏ i ∈ S_lt, (C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2)) *
        ((-1 : ℝ) ^ (M - 1 - r.val) *
          ∏ i ∈ S_gt, (secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2)))) =
      (2 * γ * w r * C.sigmaT) *
        (∏ i ∈ S_lt, (C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2)) *
        (∏ i ∈ S_gt, (secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2)) := by
    linear_combination -(2 * γ * w r * C.sigmaT) *
      (∏ i ∈ S_lt, (C.sigmaT ^ 2 - secularPole hM C r * ν i ^ 2)) *
      (∏ i ∈ S_gt, (secularPole hM C r * ν i ^ 2 - C.sigmaT ^ 2)) * hsign
  rw [hprod_eq]; positivity [hγ, Q.omega_pos (Quad1D.posIdx r), C.sigmaT_pos, hlt_pos, hgt_pos]

private lemma secularPoly_adj_mul_neg {M : ℕ} (hM : 1 ≤ M) (C : Cell1D)
    (hγ : 0 < C.sigmaT - C.eps ^ 2 * C.sigmaA) (r : Fin (M - 1)) :
    secularPoly hM C (secularPole hM C ⟨r.val + 1, by omega⟩) *
      secularPoly hM C (secularPole hM C ⟨r.val, by omega⟩) < 0 := by
  have hmul := mul_pos (secularPoly_pole_sign hM C hγ ⟨r.val + 1, by omega⟩)
    (secularPoly_pole_sign hM C hγ ⟨r.val, by omega⟩)
  dsimp only at hmul
  have hsign : (-1 : ℝ) ^ (M - (r.val + 1)) * (-1 : ℝ) ^ (M - r.val) = -1 := by
    rw [show M - r.val = (M - (r.val + 1)) + 1 by omega]; exact neg_one_pow_mul_succ _
  have hid : ((-1 : ℝ) ^ (M - (r.val + 1)) *
      secularPoly hM C (secularPole hM C ⟨r.val + 1, by omega⟩)) *
      ((-1 : ℝ) ^ (M - r.val) * secularPoly hM C (secularPole hM C ⟨r.val, by omega⟩)) =
      -(secularPoly hM C (secularPole hM C ⟨r.val + 1, by omega⟩) *
        secularPoly hM C (secularPole hM C ⟨r.val, by omega⟩)) := by
    linear_combination secularPoly hM C (secularPole hM C ⟨r.val + 1, by omega⟩) *
      secularPoly hM C (secularPole hM C ⟨r.val, by omega⟩) * hsign
  linarith

private lemma secularPoly_eval_zero {M : ℕ} (hM : 1 ≤ M) (C : Cell1D) :
    secularPoly hM C 0 = C.sigmaT * (C.eps ^ 2 * C.sigmaA) * (C.sigmaT ^ 2) ^ (M - 1) := by
  dsimp only [secularPoly]
  simp only [zero_mul, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have herase : ∀ j : Fin M,
      (C.sigmaT ^ 2) ^ (Finset.univ.erase j).card = (C.sigmaT ^ 2) ^ (M - 1) := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  simp_rw [herase]
  have hsum : (∑ j : Fin M, (2 * (C.sigmaT - C.eps ^ 2 * C.sigmaA) *
      (gaussLegendre1D hM).omega (Quad1D.posIdx j) * C.sigmaT) * (C.sigmaT ^ 2) ^ (M - 1)) =
      (2 * ∑ j : Fin M, (gaussLegendre1D hM).omega (Quad1D.posIdx j)) *
        ((C.sigmaT - C.eps ^ 2 * C.sigmaA) * C.sigmaT * (C.sigmaT ^ 2) ^ (M - 1)) := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpowM : (C.sigmaT ^ 2) ^ M = (C.sigmaT ^ 2) ^ (M - 1) * C.sigmaT ^ 2 := by
    rw [← pow_succ, show M - 1 + 1 = M by omega]
  rw [hsum, gaussLegendre1D_sum_pos_weights hM, hpowM]; ring

private lemma eigenpair_of_secularPoly_root {M : ℕ} (hM : 1 ≤ M) (C : Cell1D)
    (hγ : 0 < C.sigmaT - C.eps ^ 2 * C.sigmaA) {t lam : ℝ}
    (hpole : ∀ j : Fin M, t ≠ secularPole hM C j)
    (hroot : secularPoly hM C t = 0) (hlam_sq : lam ^ 2 = t) :
    let Q := gaussLegendre1D hM
    let γ := C.sigmaT - C.eps ^ 2 * C.sigmaA
    let xi : Fin (2 * M) → ℝ := fun m ↦ γ / (C.sigmaT + lam * Q.mu m)
    C.matLambda Q *ᵥ xi = lam • xi ∧ xi ≠ 0 := by
  intro Q γ xi
  let ν : Fin M → ℝ := fun j ↦ Q.mu (Quad1D.posIdx j)
  let w : Fin M → ℝ := fun j ↦ Q.omega (Quad1D.posIdx j)
  have hdenom_sq_ne : ∀ j : Fin M, C.sigmaT ^ 2 - t * ν j ^ 2 ≠ 0 := fun j h0 ↦ by
    have hν : ν j ≠ 0 := (Q.mu_posIdx_pos j).ne'
    apply hpole j; dsimp only [secularPole]; dsimp only [ν, Q] at h0 hν; rw [div_pow]
    exact (eq_div_iff (pow_ne_zero 2 hν)).mpr (by linarith)
  have hdenom_pm_ne : ∀ j : Fin M,
      C.sigmaT - lam * ν j ≠ 0 ∧ C.sigmaT + lam * ν j ≠ 0 := fun j ↦ by
    have hprod : (C.sigmaT - lam * ν j) * (C.sigmaT + lam * ν j) ≠ 0 := by
      rw [show (C.sigmaT - lam * ν j) * (C.sigmaT + lam * ν j) =
        C.sigmaT ^ 2 - t * ν j ^ 2 by rw [← hlam_sq]; ring]; exact hdenom_sq_ne j
    exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩
  have hdenom_all_ne : ∀ m : Fin (2 * M), C.sigmaT + lam * Q.mu m ≠ 0 := fun m ↦ by
    by_cases hm : m.val < M
    · rw [← Quad1D.negIdx_of_lt hm]
      let i : Fin M := ⟨m.val, hm⟩
      have hrev : Quad1D.negIdx i = (Quad1D.posIdx i.rev).rev := by simp
      rw [hrev, Q.mu_symm, show C.sigmaT + lam * -ν i.rev = C.sigmaT - lam * ν i.rev by ring]
      exact (hdenom_pm_ne i.rev).1
    · rw [← Quad1D.posIdx_of_not_lt hm]; exact (hdenom_pm_ne ⟨m.val - M, by omega⟩).2
  have hsec_sum : (∑ j : Fin M, (2 * γ * w j * C.sigmaT) / (C.sigmaT ^ 2 - t * ν j ^ 2)) = 1 := by
    let P : ℝ := ∏ j : Fin M, (C.sigmaT ^ 2 - t * ν j ^ 2)
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdenom_sq_ne j
    have herase : ∀ j : Fin M, ∏ i ∈ Finset.univ.erase j, (C.sigmaT ^ 2 - t * ν i ^ 2) =
        P / (C.sigmaT ^ 2 - t * ν j ^ 2) := fun j ↦ by
      have hm := Finset.mul_prod_erase Finset.univ
        (fun i ↦ C.sigmaT ^ 2 - t * ν i ^ 2) (Finset.mem_univ j)
      exact eq_div_of_mul_eq (hdenom_sq_ne j) (by dsimp only [P]; linarith)
    have hr := hroot; dsimp only [secularPoly, Q, γ, ν, w] at hr
    change P - ∑ j : Fin M, (2 * γ * w j * C.sigmaT) *
        ∏ i ∈ Finset.univ.erase j, (C.sigmaT ^ 2 - t * ν i ^ 2) = 0 at hr
    have hsum_P : (∑ j : Fin M, (2 * γ * w j * C.sigmaT) *
        ∏ i ∈ Finset.univ.erase j, (C.sigmaT ^ 2 - t * ν i ^ 2)) =
        P * ∑ j : Fin M, (2 * γ * w j * C.sigmaT) / (C.sigmaT ^ 2 - t * ν j ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [herase j]; ring
    rw [hsum_P] at hr; exact mul_left_cancel₀ hP_ne (by linarith)
  have hxi_sum : ∑ k : Fin (2 * M), Q.omega k * xi k = 1 := by
    rw [Quad1D.sum_half_split]
    have hneg_sum : (∑ i : Fin M, Q.omega (Quad1D.negIdx i) * xi (Quad1D.negIdx i)) =
        ∑ j : Fin M, w j * (γ / (C.sigmaT - lam * ν j)) :=
      Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
        have hrev : Quad1D.negIdx i = (Quad1D.posIdx (Fin.revPerm i)).rev := by simp
        dsimp only [xi, w, ν]; rw [hrev, Q.omega_symm, Q.mu_symm]; ring_nf
    rw [hneg_sum, ← Finset.sum_add_distrib, ← hsec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : γ / (C.sigmaT - lam * ν j) + γ / (C.sigmaT + lam * ν j) =
        (2 * γ * C.sigmaT) / (C.sigmaT ^ 2 - t * ν j ^ 2) := by
      rw [div_add_div _ _ (hdenom_pm_ne j).1 (hdenom_pm_ne j).2,
        show (C.sigmaT - lam * ν j) * (C.sigmaT + lam * ν j) = C.sigmaT ^ 2 - t * ν j ^ 2 by
          rw [← hlam_sq]; ring]; congr 1; ring
    change w j * (γ / (C.sigmaT - lam * ν j)) + w j * (γ / (C.sigmaT + lam * ν j)) =
      (2 * γ * w j * C.sigmaT) / (C.sigmaT ^ 2 - t * ν j ^ 2)
    rw [← mul_add, h1]; ring
  refine ⟨?_, fun h0 ↦
    div_ne_zero hγ.ne' (hdenom_all_ne ⟨0, by omega⟩) (congrFun h0 ⟨0, by omega⟩)⟩
  ext m
  rw [Cell1D.matLambda_def, transportEigMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hxi_sum]
  refine mul_left_cancel₀ (Q.mu_ne_zero m) ?_
  rw [← mul_assoc, mul_inv_cancel₀ (Q.mu_ne_zero m), one_mul]
  have hd := hdenom_all_ne m
  refine mul_left_cancel₀ hd ?_
  dsimp only [xi]
  change (C.sigmaT + lam * Q.mu m) * (γ * 1 - C.sigmaT * (γ / (C.sigmaT + lam * Q.mu m))) =
    (C.sigmaT + lam * Q.mu m) * (Q.mu m * (lam * (γ / (C.sigmaT + lam * Q.mu m))))
  calc (C.sigmaT + lam * Q.mu m) * (γ * 1 - C.sigmaT * (γ / (C.sigmaT + lam * Q.mu m)))
      = (C.sigmaT + lam * Q.mu m) * γ -
          C.sigmaT * ((C.sigmaT + lam * Q.mu m) * (γ / (C.sigmaT + lam * Q.mu m))) := by ring
    _ = (C.sigmaT + lam * Q.mu m) * γ - C.sigmaT * γ := by rw [mul_div_cancel₀ _ hd]
    _ = Q.mu m * lam * ((C.sigmaT + lam * Q.mu m) * (γ / (C.sigmaT + lam * Q.mu m))) := by
          rw [mul_div_cancel₀ _ hd]; ring
    _ = (C.sigmaT + lam * Q.mu m) * (Q.mu m * (lam * (γ / (C.sigmaT + lam * Q.mu m)))) := by ring

private noncomputable def signedSqrt {K : ℕ} (s : Fin K → ℝ) (b : Bool) (r : Fin K) : ℝ :=
  if b then -Real.sqrt (s r) else Real.sqrt (s r)

private lemma signedSqrt_sq {K : ℕ} {s : Fin K → ℝ} (hs_pos : ∀ r, 0 < s r)
    (b : Bool) (r : Fin K) : (signedSqrt s b r) ^ 2 = s r := by
  dsimp [signedSqrt]; cases b <;> simp [Real.sq_sqrt (hs_pos r).le]

private lemma signedSqrt_ne_zero {K : ℕ} {s : Fin K → ℝ} (hs_pos : ∀ r, 0 < s r)
    (b : Bool) (r : Fin K) : signedSqrt s b r ≠ 0 := by
  dsimp [signedSqrt]; cases b <;> simp [(hs_pos r).ne', (hs_pos r).le]

private lemma signedSqrt_eq_iff {K : ℕ} {s : Fin K → ℝ} (hs_pos : ∀ r, 0 < s r)
    (hs_inj : Function.Injective s) {b₁ b₂ : Bool} {r₁ r₂ : Fin K}
    (heq : signedSqrt s b₁ r₁ = signedSqrt s b₂ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  have hp1 : 0 < Real.sqrt (s r₁) := Real.sqrt_pos.mpr (hs_pos r₁)
  have hp2 : 0 < Real.sqrt (s r₂) := Real.sqrt_pos.mpr (hs_pos r₂)
  have hsq : s r₁ = s r₂ := by
    have h := congrArg (· ^ 2) heq; rwa [signedSqrt_sq hs_pos, signedSqrt_sq hs_pos] at h
  dsimp [signedSqrt] at heq
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
  · exact ⟨rfl, hs_inj hsq⟩
  · linarith
  · linarith
  · exact ⟨rfl, hs_inj hsq⟩

/-- Existence of a fundamental `2 * M`-mode `CellBasis1D` with linearly independent modes on the
symmetric `2 * M`-point Gauss–Legendre rule `gaussLegendre1D hM` for every `M ≥ 1` and every
physical cell `C : Cell1D` in the scattering-consistent regime `C.eps ^ 2 * C.sigmaA ≤ C.sigmaT`. -/
theorem exists_gaussLegendre1D_cellBasis {M : ℕ} (hM : 1 ≤ M) (C : Cell1D)
    (hscat : C.eps ^ 2 * C.sigmaA ≤ C.sigmaT) :
    ∃ B : CellBasis1D M C (gaussLegendre1D hM), B.ModesLinearIndependent := by
  classical
  let Q := gaussLegendre1D hM
  let γ := C.sigmaT - C.eps ^ 2 * C.sigmaA
  rcases eq_or_lt_of_le (sub_nonneg.mpr hscat : 0 ≤ γ) with hγ_zero | hγ_pos
  · let lam : Fin (2 * M) → ℝ := fun k ↦ -C.sigmaT / Q.mu k
    let xi : Fin (2 * M) → Fin (2 * M) → ℝ := fun k m ↦ if m = k then 1 else 0
    have heig : ∀ k, (C.matLambda Q *ᵥ xi k = lam k • xi k) ∧ lam k ≠ 0 := fun k ↦ by
      refine ⟨?_, div_ne_zero (neg_ne_zero.mpr C.sigmaT_pos.ne') (Q.mu_ne_zero k)⟩
      ext m; rw [Cell1D.matLambda_def, transportEigMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [xi, lam]
      rw [show C.sigmaT - C.eps ^ 2 * C.sigmaA = 0 from hγ_zero.symm, zero_mul, zero_sub]
      split_ifs with hmk; · subst hmk; ring
      · simp
    let B : CellBasis1D M C Q := ⟨fun k ↦ .expMode (lam k) (xi k), heig⟩
    refine ⟨B, B.modesLinearIndependent_of_expModes lam xi (fun _ ↦ rfl) ?_ ?_⟩
    · intro k₁ k₂ heq
      have hmul := (div_eq_div_iff (Q.mu_ne_zero k₁) (Q.mu_ne_zero k₂)).mp heq
      exact (gaussLegendre1D_strictMono hM).injective
        ((mul_right_inj' (neg_ne_zero.mpr C.sigmaT_pos.ne')).mp hmul.symm)
    · intro k h0; have hk := congrFun h0 k; simp [xi] at hk
  · by_cases hsa : C.sigmaA = 0
    · have hroots : ∀ r : Fin (M - 1),
          ∃ s ∈ Set.Ioo (secularPole hM C ⟨r.val + 1, by omega⟩)
            (secularPole hM C ⟨r.val, by omega⟩), secularPoly hM C s = 0 := fun r ↦
        exists_root_Ioo_of_mul_neg (secularPole_strictAnti hM C (by simp [Fin.lt_def]))
          (continuous_secularPoly hM C).continuousOn (secularPoly_adj_mul_neg hM C hγ_pos r)
      choose s hs_mem hs_root using hroots
      have hs_pos : ∀ r : Fin (M - 1), 0 < s r := fun r ↦
        (secularPole_pos hM C ⟨r.val + 1, by omega⟩).trans (hs_mem r).1
      have hs_anti : StrictAnti s := fun r₁ r₂ hr ↦
        ((hs_mem r₂).2.trans_le ((secularPole_strictAnti hM C).antitone
          (by simp only [Fin.le_def]; omega))).trans (hs_mem r₁).1
      have hs_pole : ∀ (r : Fin (M - 1)) (j : Fin M), s r ≠ secularPole hM C j := fun r j _ ↦ by
        by_cases hj : j.val ≤ r.val
        · linarith [(hs_mem r).2, (secularPole_strictAnti hM C).antitone
            (show j ≤ ⟨r.val, by omega⟩ by simp only [Fin.le_def]; exact hj)]
        · linarith [(hs_mem r).1, (secularPole_strictAnti hM C).antitone
            (show (⟨r.val + 1, by omega⟩ : Fin M) ≤ j by simp only [Fin.le_def]; omega)]
      let rIdx : (k : Fin (2 * M)) → 2 ≤ k.val → Fin (M - 1) := fun k _ ↦
        if hlt : k.val - 2 < M - 1 then ⟨k.val - 2, hlt⟩ else ⟨k.val - 2 - (M - 1), by omega⟩
      let lam : Fin (2 * M) → ℝ := fun k ↦
        if hk2 : 2 ≤ k.val then signedSqrt s (decide (k.val - 2 < M - 1)) (rIdx k hk2) else 0
      let xi : Fin (2 * M) → Fin (2 * M) → ℝ := fun k m ↦ γ / (C.sigmaT + lam k * Q.mu m)
      have hlam_eq : ∀ (k : Fin (2 * M)) (hk2 : 2 ≤ k.val),
          lam k = signedSqrt s (decide (k.val - 2 < M - 1)) (rIdx k hk2) := fun k hk2 ↦ by
        simp only [lam, hk2, ↓reduceDIte]
      let modes : Fin (2 * M) → Mode1D M := fun k ↦
        if k.val = 0 then .constMode else if k.val = 1 then .linearMode else .expMode (lam k) (xi k)
      have hisBasis : ∀ k : Fin (2 * M), (modes k).IsBasisMode C Q := fun k ↦ by
        dsimp only [modes]; split_ifs with hk0 hk1
        · exact ⟨hsa, gaussLegendre1D_sum_weights hM⟩
        · exact ⟨hsa, gaussLegendre1D_sum_weights hM, gaussLegendre1D_first_moment hM⟩
        · have hk2 : 2 ≤ k.val := by omega
          have hsq : lam k ^ 2 = s (rIdx k hk2) := by rw [hlam_eq k hk2, signedSqrt_sq hs_pos]
          have hnz : lam k ≠ 0 := by rw [hlam_eq k hk2]; exact signedSqrt_ne_zero hs_pos _ _
          exact ⟨(eigenpair_of_secularPoly_root hM C hγ_pos (hs_pole _) (hs_root _) hsq).1, hnz⟩
      let B : CellBasis1D M C Q := ⟨modes, hisBasis⟩
      refine ⟨B, B.modesLinearIndependent_of_zeroAbsModes hM lam xi
        (by simp [B, modes]) (by simp [B, modes]) ?_ ?_ ?_ ?_⟩
      · intro k hk2; simp [B, modes, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
      · intro k hk2; rw [hlam_eq k hk2]; exact signedSqrt_ne_zero hs_pos _ _
      · intro k₁ k₂ hk₁ hk₂ heq; rw [hlam_eq k₁ hk₁, hlam_eq k₂ hk₂] at heq
        obtain ⟨hb_eq, hr_eq⟩ := signedSqrt_eq_iff hs_pos hs_anti.injective heq
        have hv := congrArg Fin.val hr_eq; dsimp only [rIdx] at hv
        by_cases h₁ : k₁.val - 2 < M - 1 <;> by_cases h₂ : k₂.val - 2 < M - 1
        · simp only [h₁, h₂, ↓reduceDIte] at hv; ext; omega
        · simp [h₁, h₂] at hb_eq
        · simp [h₁, h₂] at hb_eq
        · simp only [h₁, h₂, ↓reduceDIte] at hv; ext; omega
      · intro k hk2
        have hsq : lam k ^ 2 = s (rIdx k hk2) := by rw [hlam_eq k hk2, signedSqrt_sq hs_pos]
        exact (eigenpair_of_secularPoly_root hM C hγ_pos (hs_pole _) (hs_root _) hsq).2
    · have hsa_pos : 0 < C.sigmaA := lt_of_le_of_ne C.sigmaA_nonneg (Ne.symm hsa)
      let lowerBd : Fin M → ℝ := fun r ↦
        if hr : r.val + 1 < M then secularPole hM C ⟨r.val + 1, hr⟩ else 0
      have hroots : ∀ r : Fin M,
          ∃ s ∈ Set.Ioo (lowerBd r) (secularPole hM C r), secularPoly hM C s = 0 := fun r ↦ by
        dsimp only [lowerBd]; split_ifs with hr
        · exact exists_root_Ioo_of_mul_neg (secularPole_strictAnti hM C (by simp [Fin.lt_def]))
            (continuous_secularPoly hM C).continuousOn
            (secularPoly_adj_mul_neg hM C hγ_pos ⟨r.val, by omega⟩)
        · have h0_pos : 0 < secularPoly hM C 0 := by
            rw [secularPoly_eval_zero hM C]; positivity [C.sigmaT_pos, C.eps_pos, hsa_pos]
          have hp_sign := secularPoly_pole_sign hM C hγ_pos r
          rw [show M - r.val = 1 by omega, pow_one] at hp_sign
          exact exists_root_Ioo_of_mul_neg (secularPole_pos hM C r)
            (continuous_secularPoly hM C).continuousOn (mul_neg_of_pos_of_neg h0_pos (by linarith))
      choose s hs_mem hs_root using hroots
      have hs_pos : ∀ r : Fin M, 0 < s r := fun r ↦ by
        refine (?_ : 0 ≤ lowerBd r).trans_lt (hs_mem r).1
        dsimp only [lowerBd]; split_ifs with hr
        · exact (secularPole_pos hM C ⟨r.val + 1, hr⟩).le
        · exact le_rfl
      have hs_gt_succ : ∀ (r : Fin M) (hr : r.val + 1 < M),
          secularPole hM C ⟨r.val + 1, hr⟩ < s r := fun r hr ↦ by
        have hm := (hs_mem r).1; simp only [lowerBd, hr, ↓reduceDIte] at hm; exact hm
      have hs_anti : StrictAnti s := fun r₁ r₂ hr ↦ by
        have hr1 : r₁.val + 1 < M := by rw [Fin.lt_def] at hr; omega
        exact ((hs_mem r₂).2.trans_le ((secularPole_strictAnti hM C).antitone
          (by simp only [Fin.le_def]; rw [Fin.lt_def] at hr; omega))).trans (hs_gt_succ r₁ hr1)
      have hs_pole : ∀ r j : Fin M, s r ≠ secularPole hM C j := fun r j _ ↦ by
        by_cases hj : j ≤ r
        · linarith [(hs_mem r).2, (secularPole_strictAnti hM C).antitone hj]
        · push Not at hj
          have hr1 : r.val + 1 < M := by rw [Fin.lt_def] at hj; omega
          linarith [hs_gt_succ r hr1, (secularPole_strictAnti hM C).antitone
            (show (⟨r.val + 1, hr1⟩ : Fin M) ≤ j by
              simp only [Fin.le_def]; rw [Fin.lt_def] at hj; omega)]
      let rIdx : Fin (2 * M) → Fin M := fun k ↦
        if hk : k.val < M then ⟨k.val, hk⟩ else ⟨k.val - M, by omega⟩
      let lam : Fin (2 * M) → ℝ := fun k ↦ signedSqrt s (decide (k.val < M)) (rIdx k)
      let xi : Fin (2 * M) → Fin (2 * M) → ℝ := fun k m ↦ γ / (C.sigmaT + lam k * Q.mu m)
      let B : CellBasis1D M C Q := ⟨fun k ↦ .expMode (lam k) (xi k), fun k ↦
        ⟨(eigenpair_of_secularPoly_root hM C hγ_pos (hs_pole (rIdx k))
          (hs_root (rIdx k)) (signedSqrt_sq hs_pos _ _)).1, signedSqrt_ne_zero hs_pos _ _⟩⟩
      refine ⟨B, B.modesLinearIndependent_of_expModes lam xi (fun _ ↦ rfl) ?_ ?_⟩
      · intro k₁ k₂ heq
        obtain ⟨hb_eq, hr_eq⟩ := signedSqrt_eq_iff hs_pos hs_anti.injective heq
        have hv := congrArg Fin.val hr_eq; dsimp only [rIdx] at hv
        by_cases h₁ : k₁.val < M <;> by_cases h₂ : k₂.val < M
        · simp only [h₁, h₂, ↓reduceDIte] at hv; ext; exact hv
        · simp [h₁, h₂] at hb_eq
        · simp [h₁, h₂] at hb_eq
        · simp only [h₁, h₂, ↓reduceDIte] at hv; ext; omega
      · exact fun k ↦ (eigenpair_of_secularPoly_root hM C hγ_pos (hs_pole (rIdx k))
          (hs_root (rIdx k)) (signedSqrt_sq hs_pos _ _)).2

end SecularSpectralExistence

/-! ### 5. Witnesses for Section 2.2 Exponential-Anchor and Linear-Mode Discrepancies -/

/-- On the genuine two-ordinate Gauss–Legendre rule (`M = 1`) and physical cell `[0, 20]` with
`σ_T = 3`, `σ_a = 1`, `ε = 1/2` (`ε² σ_a = 1/4 ≤ 3 = σ_T`), the positive eigenvalue `λ = 3/2` of
`C.matLambda Q` with nonzero eigenvector `xiPos` has anchored exponential factor `exp(-30) < 1` at
the cell midpoint `x = 10`, whereas swapping the anchor to `x - xL` yields `exp(30) > 100`. -/
theorem errata_1D_swapped_exp_blowup :
    let C : Cell1D := ⟨0, 20, 3, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let Q := gaussLegendre1D (M := 1) le_rfl
    let lam : ℝ := 3 / 2
    let xiPos : Fin 2 → ℝ := ![3 + lam / Real.sqrt 3, 3 - lam / Real.sqrt 3]
    let x : ℝ := 10
    let printed_factor : ℝ := Real.exp (lam * (x - C.xL) / C.eps)
    let anchored_factor : ℝ := Real.exp (lam * (x - (if lam < 0 then C.xL else C.xR)) / C.eps)
    C.eps ^ 2 * C.sigmaA ≤ C.sigmaT ∧ C.matLambda Q *ᵥ xiPos = lam • xiPos ∧ xiPos ≠ 0 ∧
      x ∈ Set.Icc C.xL C.xR ∧ anchored_factor < 1 ∧ 100 < printed_factor := by
  intro C Q lam xiPos x printed_factor anchored_factor
  have hlam_eq : 1 * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA)) = lam := by
    dsimp only [C, lam]
    rw [show (3 : ℝ) * 3 * 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have heig : C.matLambda Q *ᵥ xiPos = lam • xiPos := by
    have hp := gl1D_one_eigenpair C 1 (by norm_num)
    change C.matLambda Q *ᵥ
        ![C.sigmaT + (1 * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))) / Real.sqrt 3,
          C.sigmaT - (1 * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))) / Real.sqrt 3] =
      (1 * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))) •
        ![C.sigmaT + (1 * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))) / Real.sqrt 3,
          C.sigmaT - (1 * (C.eps * Real.sqrt (3 * C.sigmaT * C.sigmaA))) / Real.sqrt 3] at hp
    rwa [hlam_eq] at hp
  have hxi_ne : xiPos ≠ 0 := fun h0 ↦ by
    have h1 : (3 : ℝ) + (3 / 2) / Real.sqrt 3 = 0 := congrFun h0 0
    linarith [show (0 : ℝ) < 3 + (3 / 2) / Real.sqrt 3 by positivity]
  have hanch : anchored_factor = Real.exp (-30) := by
    dsimp only [anchored_factor, C, x, lam]; split_ifs with hneg
    · norm_num at hneg
    · norm_num
  have hprint : printed_factor = Real.exp 30 := by dsimp only [printed_factor, C, x, lam]; norm_num
  have hexp30 : 100 < Real.exp 30 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hpow : Real.exp 30 = Real.exp 1 ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 30,
      show (100 : ℝ) < (2 : ℝ) ^ 30 by norm_num]
  refine ⟨by norm_num [C], heig, hxi_ne, ⟨by norm_num [C, x], by norm_num [C, x]⟩,
    by rw [hanch, Real.exp_lt_one_iff]; norm_num, by rwa [hprint]⟩

/-- The rescaled linear expression `x - (ε / σ_T) μ_m` equals `(ε / σ_T)` times `Mode1D.linearMode`,
hence also solves `Cell1D.SolvesODE` when `σ_a = 0`, `∑ ω_k = 1`, and `∑ ω_k μ_k = 0`, while
differing pointwise from `Mode1D.linearMode` at `x = 0` whenever `ε ≠ σ_T`. -/
theorem rescaled_linear_mode_relation {M : ℕ} (C : Cell1D) (Q : Quad1D M)
    (hsa : C.sigmaA = 0) (hw : ∑ k : Fin (2 * M), Q.omega k = 1)
    (hm : ∑ k : Fin (2 * M), Q.omega k * Q.mu k = 0) :
    let rescaled : ℝ → Fin (2 * M) → ℝ := fun x m ↦ x - (C.eps / C.sigmaT) * Q.mu m
    (∀ x m, rescaled x m = (C.eps / C.sigmaT) * Mode1D.linearMode.eval C Q x m) ∧
      (C.eps ≠ C.sigmaT → ∀ m, rescaled 0 m ≠ Mode1D.linearMode.eval C Q 0 m) ∧
      C.SolvesODE Q rescaled := by
  intro rescaled
  have hrel : ∀ x m, rescaled x m = (C.eps / C.sigmaT) * Mode1D.linearMode.eval C Q x m :=
    fun x m ↦ by
      dsimp only [rescaled]; rw [Mode1D.eval_linearMode]
      field_simp [C.sigmaT_pos.ne', C.eps_pos.ne']
  have hne : C.eps ≠ C.sigmaT → ∀ m, rescaled 0 m ≠ Mode1D.linearMode.eval C Q 0 m :=
    fun hdiff m heq ↦ by
      dsimp only [rescaled] at heq; rw [Mode1D.eval_linearMode] at heq
      exact hdiff ((div_eq_one_iff_eq C.sigmaT_pos.ne').mp
        (mul_right_cancel₀ (Q.mu_ne_zero m) (by linarith)))
  refine ⟨hrel, hne, fun x m ↦ ?_⟩
  have hd := (Mode1D.solvesODE (C := C) (Q := Q) (mode := .linearMode)
    ⟨hsa, hw, hm⟩ x m).const_mul (C.eps / C.sigmaT)
  have hfun : (fun t ↦ rescaled t m) =
      fun t ↦ (C.eps / C.sigmaT) * Mode1D.linearMode.eval C Q t m := funext fun t ↦ hrel t m
  have hsum : (∑ k : Fin (2 * M), Q.omega k * rescaled x k) =
      (C.eps / C.sigmaT) * ∑ k : Fin (2 * M), Q.omega k * Mode1D.linearMode.eval C Q x k := by
    simp_rw [hrel, ← mul_assoc]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (C.eps / C.sigmaT) * ((-(C.sigmaT / C.eps) * Mode1D.linearMode.eval C Q x m +
      (C.sigmaT / C.eps - C.eps * C.sigmaA) *
        ∑ k : Fin (2 * M), Q.omega k * Mode1D.linearMode.eval C Q x k) / Q.mu m) =
      (-(C.sigmaT / C.eps) * rescaled x m +
        (C.sigmaT / C.eps - C.eps * C.sigmaA) *
          ∑ k : Fin (2 * M), Q.omega k * rescaled x k) / Q.mu m := by rw [hsum, hrel]; ring
  exact hfun ▸ hrhs ▸ hd

/-- The zero-absorption linear mode `(σ_T / ε) x - μ_m` solves `Cell1D.SolvesODE` on every `Cell1D`
with `σ_a = 0` and every `Quad1D` rule with unit weight sum and vanishing first moment. -/
theorem correct_1D_zero_abs_linear_mode_solves_ode {M : ℕ} (C : Cell1D) (Q : Quad1D M)
    (hsa : C.sigmaA = 0) (hw : ∑ k : Fin (2 * M), Q.omega k = 1)
    (hm : ∑ k : Fin (2 * M), Q.omega k * Q.mu k = 0) :
    C.SolvesODE Q (Mode1D.linearMode.eval C Q) :=
  Mode1D.solvesODE ⟨hsa, hw, hm⟩

end Papers.arxiv_2401_03147
