module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16746.PnQuadrature
public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuous Gray TRT Equations, Macro-Micro Equivalence, Modal P_N, and DLRA/BUG Models

Formalizes the continuous and semi-discrete models from Sections 2.1, 2.2, and 4 of
`arXiv:2402.16746`:

1. **Continuous gray TRT equations & Rosseland approximation (`eq:RTE`, `eq:RosselandApprox`)**:
   Stefan-Boltzmann emission `B(T) = a c T⁴`, cubic derivative factor `Ψ(T) = 4 T³`, scalar flux
   `φ = (1/2) ∫_{-1}^1 f dμ`, pointwise TRT predicate `IsTRTSolutionAt`, and Hilbert-expansion
   derivation of the Rosseland limit `rosseland_from_hilbert_orders` (via `integral_sq_Icc`).
2. **Macro-micro decomposition & equivalence (`eq:macromicrodecomp`, `eq:MacMicSys`, `eq:ICBC`)**:
   Microscopic and mesoscopic variables `g, h`, mass-zero property `∫_{-1}^1 g dμ = 0`, algebraic
   reconstruction identity, bidirectional PDE equivalence `macMicSys_iff_rte` proved via Leibniz
   differentiation under the integral sign on `[-1, 1]`, and `O(ε⁰)` Rosseland recovery.
3. **Angular `P_N` moment projection (`subsection:Modal MM`, `eq:ModalMacMicSys`)**:
   Legendre moments `pnMoment`, `P_N` expansion `pnExpansion`, three-term advection recursion
   recovering `fluxMatrix N` and `momentCouplingVec N`, and `modalMacMic_of_pnAnsatz`.
4. **DLRA tangent space, Koch-Lubich equations, and BUG integrators (`subsection:DLRA`, Sec. 4)**:
   Factorized column/row projectors `colProj_mul_factorized` and `rowProj_mul_factorized`,
   explicit tangent projection `lowRankTangentProj_factorized`, Frobenius best-approximation
   property, Koch-Lubich factor equations `kochLubich_equations`, fixed-rank and modal BUG step
   right-hand sides, and augmented BUG subspace/tangent-projection invariance.

## Source correspondence

- `main.tex`, Section 2.1 (`eq:RTE`, `eq:RosselandApprox`,
  `eq:macromicrodecomp`, `eq:MacMicSys`, `eq:ICBC`, `eq:ModalMacMicSys`), Section 2.2
  (`subsection:DLRA`), and Section 4 (`\label{section:DLRAforMMM}`).
-/

public section

namespace Papers.arxiv_2402_16746

open scoped InnerProductSpace Matrix
open Polynomial

/-! ### 1. Continuous Gray TRT Equations and Rosseland Limit -/

/-- Stefan-Boltzmann blackbody emission `B(T) = a c T⁴`. -/
def stefanBoltzmann (a c T : ℝ) : ℝ := a * c * T ^ 4

/-- Definitional expansion of `stefanBoltzmann`. -/
theorem stefanBoltzmann_def : stefanBoltzmann = fun a c T ↦ a * c * T ^ 4 := (rfl)

/-- `@[simp]` evaluation of `stefanBoltzmann`. -/
@[simp] theorem stefanBoltzmann_apply (a c T : ℝ) :
    stefanBoltzmann a c T = a * c * T ^ 4 := (rfl)

/-- Temperature derivative `B'(T) = 4 a c T³` of the Stefan-Boltzmann emission law. -/
def stefanBoltzmannDeriv (a c T : ℝ) : ℝ := 4 * a * c * T ^ 3

/-- Definitional expansion of `stefanBoltzmannDeriv`. -/
theorem stefanBoltzmannDeriv_def : stefanBoltzmannDeriv = fun a c T ↦ 4 * a * c * T ^ 3 := (rfl)

/-- `@[simp]` evaluation of `stefanBoltzmannDeriv`. -/
@[simp] theorem stefanBoltzmannDeriv_apply (a c T : ℝ) :
    stefanBoltzmannDeriv a c T = 4 * a * c * T ^ 3 := (rfl)

/-- Cubic surrogate `Ψ(T) = 4 T³` appearing in `B'(T) = a c Ψ(T)`. -/
def psiCubic (T : ℝ) : ℝ := 4 * T ^ 3

/-- Definitional expansion of `psiCubic`. -/
theorem psiCubic_def : psiCubic = fun T ↦ 4 * T ^ 3 := (rfl)

/-- `@[simp]` evaluation of `psiCubic`. -/
@[simp] theorem psiCubic_apply (T : ℝ) : psiCubic T = 4 * T ^ 3 := (rfl)

/-- Factorization `B'(T) = a c Ψ(T)`. -/
theorem stefanBoltzmannDeriv_eq_mul_psiCubic (a c T : ℝ) :
    stefanBoltzmannDeriv a c T = a * c * psiCubic T := by
  simp only [stefanBoltzmannDeriv_apply, psiCubic_apply]; ring

/-- Derivative of `stefanBoltzmann a c` with respect to `T`. -/
theorem hasDerivAt_stefanBoltzmann (a c T : ℝ) :
    HasDerivAt (stefanBoltzmann a c) (stefanBoltzmannDeriv a c T) T := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 4) (((4 : ℕ) : ℝ) * T ^ (4 - 1)) T := hasDerivAt_pow 4 T
  refine (hp.const_mul (a * c)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, stefanBoltzmannDeriv_apply]; ring

/-- Heat-capacity ratio `κ = 2 / c_ν`. -/
noncomputable def kappaConst (c_ν : ℝ) : ℝ := 2 / c_ν

/-- Definitional expansion of `kappaConst`. -/
theorem kappaConst_def : kappaConst = fun c_ν ↦ 2 / c_ν := (rfl)

/-- Applied form of `kappaConst`. -/
theorem kappaConst_apply (c_ν : ℝ) : kappaConst c_ν = 2 / c_ν := (rfl)

/-- Normalized angular scalar flux `φ = (1/2) ∫_{-1}^1 f(μ) dμ`. -/
noncomputable def scalarFlux (f : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, f μ

/-- Definitional expansion of `scalarFlux`. -/
theorem scalarFlux_def :
    scalarFlux = fun f ↦ (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, f μ := (rfl)

/-- Applied form of `scalarFlux`. -/
theorem scalarFlux_apply (f : ℝ → ℝ) :
    scalarFlux f = (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, f μ := (rfl)

private lemma integral_id_Icc : ∫ μ in (-1 : ℝ)..1, μ = 0 := by rw [integral_id]; norm_num

/-- Exact angular integral `∫_{-1}^1 μ² dμ = 2/3`. -/
theorem integral_sq_Icc : ∫ μ in (-1 : ℝ)..1, μ ^ 2 = 2 / 3 := by rw [integral_pow]; norm_num

/-- Scalar flux of a constant angular function `α` equals `α`. -/
@[simp] theorem scalarFlux_const (α : ℝ) : scalarFlux (fun _ ↦ α) = α := by
  rw [scalarFlux_apply, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Pointwise solution predicate for the continuous gray thermal radiative transfer equations
`eq:RTEKin` and `eq:RTETemp` (`main.tex:120-125`) at `(t, x)`. -/
def IsTRTSolutionAt (c ε c_ν : ℝ) (σa B : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ (ft fx : ℝ → ℝ) (Tt : ℝ),
    (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun τ ↦ f τ x μ) (ft μ) t ∧
      HasDerivAt (fun y ↦ f t y μ) (fx μ) x ∧
      (ε ^ 2 / c) * ft μ + ε * μ * fx μ = σa x * (B (T t x) - f t x μ)) ∧
    HasDerivAt (fun τ ↦ T τ x) Tt t ∧
    ε ^ 2 * c_ν * Tt = ∫ μ in (-1 : ℝ)..1, σa x * (f t x μ - B (T t x))

/-- Definitional expansion of `IsTRTSolutionAt`. -/
theorem isTRTSolutionAt_def (c ε c_ν : ℝ) (σa B : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsTRTSolutionAt c ε c_ν σa B f T t x ↔
      ∃ (ft fx : ℝ → ℝ) (Tt : ℝ),
        (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
          HasDerivAt (fun τ ↦ f τ x μ) (ft μ) t ∧
          HasDerivAt (fun y ↦ f t y μ) (fx μ) x ∧
          (ε ^ 2 / c) * ft μ + ε * μ * fx μ = σa x * (B (T t x) - f t x μ)) ∧
        HasDerivAt (fun τ ↦ T τ x) Tt t ∧
        ε ^ 2 * c_ν * Tt = ∫ μ in (-1 : ℝ)..1, σa x * (f t x μ - B (T t x)) :=
  Iff.rfl

/-- **Rosseland approximation from Hilbert expansion orders** (`main.tex:129-133`,
`eq:RosselandApprox`): matching the `O(ε¹)` relation `μ B'(T) ∂_x T = -σ^a g` on a spatial
neighborhood of `x` and the `O(ε²)` balances `(1/c) ∂_t(B(T)) + μ ∂_x g = -σ^a h` and
`c_ν ∂_t T = ∫_{-1}^1 σ^a h dμ` yields
`c_ν ∂_t T = (2/3) ∂_x ((1/σ^a) B'(T) ∂_x T) - (2/c) B'(T) ∂_t T`. -/
theorem rosseland_from_hilbert_orders {c c_ν : ℝ} (hc : c ≠ 0) {σa B B' : ℝ → ℝ}
    {g h : ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} {Tx q : ℝ → ℝ} {t x δ Tt BTt qx : ℝ}
    (hδ : 0 < δ)
    (hσa : ∀ y ∈ Set.Ioo (x - δ) (x + δ), σa y ≠ 0)
    (hTt : HasDerivAt (fun τ ↦ T τ x) Tt t)
    (hB : HasDerivAt B (B' (T t x)) (T t x))
    (hBTt : HasDerivAt (fun τ ↦ B (T τ x)) BTt t)
    (hq_eq : ∀ y ∈ Set.Ioo (x - δ) (x + δ), q y = (1 / σa y) * B' (T t y) * Tx y)
    (hq : HasDerivAt q qx x)
    (hO1 : ∀ y ∈ Set.Ioo (x - δ) (x + δ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * B' (T t y) * Tx y = -σa y * g t y μ)
    (hO2_kin : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∃ gxμ,
      HasDerivAt (fun y ↦ g t y μ) gxμ x ∧ (1 / c) * BTt + μ * gxμ = -σa x * h t x μ)
    (hO2_temp : c_ν * Tt = ∫ μ in (-1 : ℝ)..1, σa x * h t x μ) :
    c_ν * Tt = (2 / 3 : ℝ) * qx - (2 / c) * B' (T t x) * Tt := by
  have hBTt_eq : BTt = B' (T t x) * Tt := hBTt.unique (hB.comp t hTt)
  have hIoo : Set.Ioo (x - δ) (x + δ) ∈ nhds x := Ioo_mem_nhds (by linarith) (by linarith)
  have hint_eq : Set.EqOn (fun μ ↦ σa x * h t x μ)
      (fun μ ↦ -(1 / c) * (B' (T t x) * Tt) + μ ^ 2 * qx) (Set.uIcc (-1) 1) := by
    intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ
    rcases hO2_kin μ hμ with ⟨gxμ, hgx, hkin⟩
    have hg_ev : (fun y ↦ g t y μ) =ᶠ[nhds x] (fun y ↦ -μ * q y) := by
      refine Filter.eventually_of_mem hIoo fun y hy ↦ ?_
      have h1 := hO1 y hy μ hμ; have hσy := hσa y hy
      dsimp only; rw [hq_eq y hy]
      calc g t y μ = -((-σa y * g t y μ) / σa y) := by field_simp [hσy]
        _ = -(μ * B' (T t y) * Tx y / σa y) := by rw [← h1]
        _ = -μ * ((1 / σa y) * B' (T t y) * Tx y) := by ring
    have hgx_eq : gxμ = -μ * qx := hgx.unique ((hq.const_mul (-μ)).congr_of_eventuallyEq hg_ev)
    rw [hgx_eq, hBTt_eq] at hkin
    linarith [show μ * (-μ * qx) = -(μ ^ 2 * qx) by ring]
  have hi2 : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2 * qx) MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous fun μ : ℝ ↦ μ ^ 2 * qx).intervalIntegrable _ _
  rw [hO2_temp, intervalIntegral.integral_congr hint_eq,
    intervalIntegral.integral_add intervalIntegrable_const hi2,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const,
    integral_sq_Icc]
  field_simp [hc]; ring

/-! ### 2. Macro-Micro Decomposition and Equivalence -/

/-- Microscopic variable `g = (f - φ) / ε` (`eq:ICBCmic`, `main.tex:166`). -/
noncomputable def microDecomp (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x μ : ℝ) : ℝ :=
  (f t x μ - scalarFlux (f t x)) / ε

/-- Definitional expansion of `microDecomp`. -/
theorem microDecomp_def :
    microDecomp = fun ε f t x μ ↦ (f t x μ - scalarFlux (f t x)) / ε := (rfl)

/-- Applied form of `microDecomp`. -/
theorem microDecomp_apply (ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x μ : ℝ) :
    microDecomp ε f t x μ = (f t x μ - scalarFlux (f t x)) / ε := (rfl)

/-- Mesoscopic variable `h = (φ - B(T)) / ε²` (`eq:ICBCmeso`, `main.tex:169`). -/
noncomputable def mesoDecomp (ε : ℝ) (B : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (scalarFlux (f t x) - B (T t x)) / ε ^ 2

/-- Definitional expansion of `mesoDecomp`. -/
theorem mesoDecomp_def :
    mesoDecomp = fun ε B f T t x ↦ (scalarFlux (f t x) - B (T t x)) / ε ^ 2 := (rfl)

/-- Applied form of `mesoDecomp`. -/
theorem mesoDecomp_apply (ε : ℝ) (B : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) (t x : ℝ) :
    mesoDecomp ε B f T t x = (scalarFlux (f t x) - B (T t x)) / ε ^ 2 := (rfl)

/-- Zero angular mean `∫_{-1}^1 g dμ = 0` (`main.tex:143`) for `g = microDecomp ε f`. -/
theorem integral_microDecomp_eq_zero {ε : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : IntervalIntegrable (f t x) MeasureTheory.volume (-1) 1) :
    ∫ μ in (-1 : ℝ)..1, microDecomp ε f t x μ = 0 := by
  have hfun : (fun μ ↦ microDecomp ε f t x μ) = fun μ ↦ (f t x μ - scalarFlux (f t x)) * ε⁻¹ := by
    ext μ; rw [microDecomp_apply, div_eq_mul_inv]
  rw [hfun, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, scalarFlux_apply]
  ring

/-- Macro-micro reconstruction identity `B(T) + ε g + ε² h = f` (`eq:macromicrodecomp`,
`main.tex:141`). -/
theorem macroMicro_decomp_identity {ε : ℝ} (hε : ε ≠ 0) (B : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (t x μ : ℝ) :
    B (T t x) + ε * microDecomp ε f t x μ + ε ^ 2 * mesoDecomp ε B f T t x = f t x μ := by
  rw [microDecomp_apply, mesoDecomp_apply]; field_simp [hε]; ring

/-- Pointwise solution predicate for the macro-micro system `eq:MacMicSys` (`main.tex:150-160`)
together with the zero-mean microscopic gauge `∫_{-1}^1 g dμ = 0` (`main.tex:143`) at `(t, x)`. -/
def IsMacMicSolutionAt (c ε c_ν : ℝ) (σa B' : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (h T : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ (ht hx Tt Tx Iμx : ℝ) (gt gx : ℝ → ℝ),
    HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (fun y ↦ h t y) hx x ∧
    HasDerivAt (fun τ ↦ T τ x) Tt t ∧ HasDerivAt (fun y ↦ T t y) Tx x ∧
    (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun τ ↦ g τ x μ) (gt μ) t ∧ HasDerivAt (fun y ↦ g t y μ) (gx μ) x) ∧
    HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * g t y μ) Iμx x ∧
    (ε ^ 2 / c) * ht + (kappaConst c_ν / c) * σa x * B' (T t x) * h t x + (1 / 2 : ℝ) * Iμx =
      -σa x * h t x ∧
    (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      (ε ^ 2 / c) * gt μ + ε * (μ * gx μ - (1 / 2 : ℝ) * ∫ ν in (-1 : ℝ)..1, ν * gx ν) +
        B' (T t x) * μ * Tx + ε ^ 2 * μ * hx = -σa x * g t x μ) ∧
    Tt = kappaConst c_ν * σa x * h t x ∧
    ∫ μ in (-1 : ℝ)..1, g t x μ = 0

/-- Definitional expansion of `IsMacMicSolutionAt`. -/
theorem isMacMicSolutionAt_def (c ε c_ν : ℝ) (σa B' : ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ)
    (h T : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsMacMicSolutionAt c ε c_ν σa B' g h T t x ↔
      ∃ (ht hx Tt Tx Iμx : ℝ) (gt gx : ℝ → ℝ),
        HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (fun y ↦ h t y) hx x ∧
        HasDerivAt (fun τ ↦ T τ x) Tt t ∧ HasDerivAt (fun y ↦ T t y) Tx x ∧
        (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
          HasDerivAt (fun τ ↦ g τ x μ) (gt μ) t ∧ HasDerivAt (fun y ↦ g t y μ) (gx μ) x) ∧
        HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * g t y μ) Iμx x ∧
        (ε ^ 2 / c) * ht + (kappaConst c_ν / c) * σa x * B' (T t x) * h t x +
            (1 / 2 : ℝ) * Iμx = -σa x * h t x ∧
        (∀ μ ∈ Set.Icc (-1 : ℝ) 1,
          (ε ^ 2 / c) * gt μ +
            ε * (μ * gx μ - (1 / 2 : ℝ) * ∫ ν in (-1 : ℝ)..1, ν * gx ν) +
            B' (T t x) * μ * Tx + ε ^ 2 * μ * hx = -σa x * g t x μ) ∧
        Tt = kappaConst c_ν * σa x * h t x ∧
        ∫ μ in (-1 : ℝ)..1, g t x μ = 0 :=
  Iff.rfl

private lemma hasDerivAt_integral_Icc_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {t₀ δ : ℝ}
    (hδ : 0 < δ)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (fun p : ℝ × ℝ ↦ Ft p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ F μ s) (Ft μ τ) τ) :
    HasDerivAt (fun τ ↦ ∫ μ in (-1 : ℝ)..1, F μ τ) (∫ μ in (-1 : ℝ)..1, Ft μ t₀) t₀ := by
  simpa using intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ
    (show ContinuousOn (Function.uncurry F) _ from hF)
    (show ContinuousOn (Function.uncurry Ft) _ from hFt) hderiv
    (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
    (Filter.Eventually.of_forall fun _ ↦ by norm_num :
      ∀ᶠ _ in nhds t₀, (1 : ℝ) ∈ Set.Icc (-1) 1)
    (hasDerivAt_const t₀ (1 : ℝ))

private lemma hasDerivAt_integral_mul_Icc_of_continuousOn {F Ft : ℝ → ℝ → ℝ} {t₀ δ : ℝ}
    (hδ : 0 < δ)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (fun p : ℝ × ℝ ↦ Ft p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ F μ s) (Ft μ τ) τ) :
    HasDerivAt (fun τ ↦ ∫ μ in (-1 : ℝ)..1, μ * F μ τ)
      (∫ μ in (-1 : ℝ)..1, μ * Ft μ t₀) t₀ :=
  hasDerivAt_integral_Icc_of_continuousOn (F := fun μ τ ↦ μ * F μ τ)
    (Ft := fun μ τ ↦ μ * Ft μ τ) hδ (continuousOn_fst.mul hF) (continuousOn_fst.mul hFt)
    fun μ hμ τ hτ ↦ (hderiv μ hμ τ hτ).const_mul μ

private lemma integral_mul_sub_const_div {q : ℝ → ℝ}
    (hq : IntervalIntegrable (fun μ ↦ μ * q μ) MeasureTheory.volume (-1) 1) (c ε : ℝ) :
    ∫ μ in (-1 : ℝ)..1, μ * ((q μ - c) / ε) = ε⁻¹ * ∫ μ in (-1 : ℝ)..1, μ * q μ := by
  have hfun : (fun μ ↦ μ * ((q μ - c) / ε)) = fun μ ↦ (μ * q μ - μ * c) * ε⁻¹ := by
    ext μ; ring
  have hc_int : IntervalIntegrable (fun μ : ℝ ↦ μ * c) MeasureTheory.volume (-1) 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hq hc_int,
    intervalIntegral.integral_mul_const, integral_id_Icc, zero_mul, sub_zero, mul_comm]

/-- **Bidirectional equivalence of `eq:MacMicSys` and `eq:RTE`** (`main.tex:150-171`) for
`ε ≠ 0`, `c ≠ 0`, `c_ν ≠ 0`, proving differentiation under `∫_{-1}^1` on compact `[-1, 1]` from
continuous-partial-derivative (`C¹`) assumptions on `f` and `T` without callbacks. -/
theorem macMicSys_iff_rte {c ε c_ν : ℝ} (hε : ε ≠ 0) (hc : c ≠ 0) (hcν : c_ν ≠ 0)
    (σa B B' : ℝ → ℝ) (f ft fx : ℝ → ℝ → ℝ → ℝ) (T : ℝ → ℝ → ℝ) {t x δ Tx : ℝ} (hδ : 0 < δ)
    (hf_t : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2 x p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ)))
    (hft_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.2 x p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (t - δ) (t + δ)))
    (hft_deriv : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ ∈ Set.Icc (t - δ) (t + δ),
      HasDerivAt (fun s ↦ f s x μ) (ft τ x μ) τ)
    (hf_x : ContinuousOn (fun p : ℝ × ℝ ↦ f t p.2 p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (x - δ) (x + δ)))
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fx t p.2 p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (x - δ) (x + δ)))
    (hfx_deriv : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (x - δ) (x + δ),
      HasDerivAt (fun s ↦ f t s μ) (fx t y μ) y)
    (hTx : HasDerivAt (fun y ↦ T t y) Tx x)
    (hB : HasDerivAt B (B' (T t x)) (T t x)) :
    IsMacMicSolutionAt c ε c_ν σa B' (microDecomp ε f) (mesoDecomp ε B f T) T t x ↔
      IsTRTSolutionAt c ε c_ν σa B f T t x := by
  have hInt_f_t := hasDerivAt_integral_Icc_of_continuousOn hδ hf_t hft_cont hft_deriv
  have hInt_f_x := hasDerivAt_integral_Icc_of_continuousOn hδ hf_x hfx_cont hfx_deriv
  have hInt_μf_x := hasDerivAt_integral_mul_Icc_of_continuousOn hδ hf_x hfx_cont hfx_deriv
  have hflux_t : HasDerivAt (fun τ ↦ scalarFlux (f τ x))
      ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, ft t x μ)) t := hInt_f_t.const_mul (1 / 2 : ℝ)
  have hflux_x : HasDerivAt (fun y ↦ scalarFlux (f t y))
      ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, fx t x μ)) x := hInt_f_x.const_mul (1 / 2 : ℝ)
  have ht_mem : t ∈ Set.Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ Set.Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hf_int : IntervalIntegrable (f t x) MeasureTheory.volume (-1) 1 :=
    intervalIntegral.intervalIntegrable_slice_left
      (show ContinuousOn (Function.uncurry fun μ τ ↦ f τ x μ) _ from hf_t)
      (by norm_num) (by norm_num) ht_mem
  have hft_int : IntervalIntegrable (ft t x) MeasureTheory.volume (-1) 1 :=
    intervalIntegral.intervalIntegrable_slice_left
      (show ContinuousOn (Function.uncurry fun μ τ ↦ ft τ x μ) _ from hft_cont)
      (by norm_num) (by norm_num) ht_mem
  have hμfx_int : IntervalIntegrable (fun μ ↦ μ * fx t x μ) MeasureTheory.volume (-1) 1 :=
    intervalIntegral.intervalIntegrable_slice_left
      (show ContinuousOn (Function.uncurry fun μ y ↦ μ * fx t y μ) _ from
        continuousOn_fst.mul hfx_cont)
      (by norm_num) (by norm_num) hx_mem
  have hIoo_x : Set.Ioo (x - δ) (x + δ) ∈ nhds x := Ioo_mem_nhds (by linarith) (by linarith)
  have hμg_ev : (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * microDecomp ε f t y μ) =ᶠ[nhds x]
      fun y ↦ ε⁻¹ * ∫ μ in (-1 : ℝ)..1, μ * f t y μ := by
    refine Filter.eventually_of_mem hIoo_x fun y hy ↦ ?_
    have hμf_y : IntervalIntegrable (fun μ ↦ μ * f t y μ) MeasureTheory.volume (-1) 1 :=
      intervalIntegral.intervalIntegrable_slice_left
        (show ContinuousOn (Function.uncurry fun μ s ↦ μ * f t s μ) _ from
          continuousOn_fst.mul hf_x)
        (by norm_num) (by norm_num) (Set.Ioo_subset_Icc_self hy)
    simpa [microDecomp_apply] using integral_mul_sub_const_div hμf_y (scalarFlux (f t y)) ε
  have hInt_μg_x : HasDerivAt (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * microDecomp ε f t y μ)
      (ε⁻¹ * ∫ μ in (-1 : ℝ)..1, μ * fx t x μ) x :=
    (hInt_μf_x.const_mul ε⁻¹).congr_of_eventuallyEq hμg_ev
  constructor
  · rintro ⟨ht, hx, Tt, Tx₀, Iμx, gt, gx, hht, hhx, hTt, hTx₀, hg_deriv, hIμx,
      hmes, hmic, hmac, -⟩
    have hTx_eq : Tx₀ = Tx := hTx₀.unique hTx
    have hIμx_eq : Iμx = ε⁻¹ * ∫ μ in (-1 : ℝ)..1, μ * fx t x μ := hIμx.unique hInt_μg_x
    have hgx_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        gx μ = (fx t x μ - (1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, fx t x ν)) / ε := fun μ hμ ↦
      (hg_deriv μ hμ).2.unique (((hfx_deriv μ hμ x hx_mem).sub hflux_x).div_const ε)
    have hgt_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        gt μ = (ft t x μ - (1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, ft t x ν)) / ε := fun μ hμ ↦
      (hg_deriv μ hμ).1.unique (((hft_deriv μ hμ t ht_mem).sub hflux_t).div_const ε)
    have hht_eq : ht = ((1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, ft t x ν) - B' (T t x) * Tt) /
        ε ^ 2 := hht.unique ((hflux_t.sub (hB.comp t hTt)).div_const (ε ^ 2))
    have hhx_eq : hx = ((1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, fx t x ν) - B' (T t x) * Tx) /
        ε ^ 2 := hhx.unique ((hflux_x.sub (hB.comp x hTx)).div_const (ε ^ 2))
    have hJ_eq : ∫ ν in (-1 : ℝ)..1, ν * gx ν = Iμx := by
      have heqOn : Set.EqOn (fun ν ↦ ν * gx ν)
          (fun ν ↦ ν * ((fx t x ν - (1 / 2 : ℝ) * (∫ η in (-1 : ℝ)..1, fx t x η)) / ε))
          (Set.uIcc (-1) 1) := by
        intro ν hν; rw [Set.uIcc_of_le (by norm_num)] at hν
        dsimp only; rw [hgx_eq ν hν]
      rw [intervalIntegral.integral_congr heqOn,
        integral_mul_sub_const_div hμfx_int ((1 / 2 : ℝ) * (∫ η in (-1 : ℝ)..1, fx t x η)) ε,
        ← hIμx_eq]
    refine ⟨ft t x, fx t x, Tt, fun μ hμ ↦ ?_, hTt, ?_⟩
    · refine ⟨hft_deriv μ hμ t ht_mem, hfx_deriv μ hμ x hx_mem, ?_⟩
      have hmicμ := hmic μ hμ
      rw [hTx_eq, hJ_eq] at hmicμ
      have hft_exp : ft t x μ = B' (T t x) * Tt + ε * gt μ + ε ^ 2 * ht := by
        rw [hgt_eq μ hμ, hht_eq]; field_simp [hε]; ring
      have hfx_exp : fx t x μ = B' (T t x) * Tx + ε * gx μ + ε ^ 2 * hx := by
        rw [hgx_eq μ hμ, hhx_eq]; field_simp [hε]; ring
      have hBTt_sub : B' (T t x) * Tt =
          kappaConst c_ν * σa x * B' (T t x) * mesoDecomp ε B f T t x := by rw [hmac]; ring
      have hc_id : (ε ^ 2 / c) * ft t x μ + ε * μ * fx t x μ =
          ε ^ 2 * ((ε ^ 2 / c) * ht + (kappaConst c_ν / c) * σa x * B' (T t x) *
              mesoDecomp ε B f T t x + (1 / 2 : ℝ) * Iμx) +
            ε * ((ε ^ 2 / c) * gt μ + ε * (μ * gx μ - (1 / 2 : ℝ) * Iμx) +
              B' (T t x) * μ * Tx + ε ^ 2 * μ * hx) := by
        rw [hft_exp, hfx_exp, hBTt_sub]; ring
      rw [hc_id, hmes, hmicμ]
      calc ε ^ 2 * (-σa x * mesoDecomp ε B f T t x) + ε * (-σa x * microDecomp ε f t x μ)
          = σa x * (B (T t x) - (B (T t x) + ε * microDecomp ε f t x μ +
              ε ^ 2 * mesoDecomp ε B f T t x)) := by ring
        _ = σa x * (B (T t x) - f t x μ) := by rw [macroMicro_decomp_identity hε]
    · have heqOn : Set.EqOn (fun μ ↦ σa x * (f t x μ - B (T t x)))
          (fun μ ↦ σa x * (ε * microDecomp ε f t x μ) +
            σa x * (ε ^ 2 * mesoDecomp ε B f T t x)) (Set.uIcc (-1) 1) := by
        intro μ _; dsimp only; rw [← macroMicro_decomp_identity hε B f T t x μ]; ring
      have hμ_int : IntervalIntegrable (fun μ ↦ σa x * (ε * microDecomp ε f t x μ))
          MeasureTheory.volume (-1) 1 := by
        have h2 : (fun μ ↦ σa x * (ε * microDecomp ε f t x μ)) =
            fun μ ↦ (σa x * ε * ε⁻¹) * (f t x μ - scalarFlux (f t x)) := by
          ext μ; rw [microDecomp_apply]; ring
        rw [h2]; exact (hf_int.sub intervalIntegrable_const).const_mul _
      rw [intervalIntegral.integral_congr heqOn,
        intervalIntegral.integral_add hμ_int intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_microDecomp_eq_zero hf_int, intervalIntegral.integral_const, smul_eq_mul,
        hmac, kappaConst_apply]
      field_simp [hcν]; ring
  · rintro ⟨ft₀, fx₀, Tt, hkin, hTt, htemp⟩
    have hft_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, ft₀ μ = ft t x μ := fun μ hμ ↦
      (hkin μ hμ).1.unique (hft_deriv μ hμ t ht_mem)
    have hfx_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, fx₀ μ = fx t x μ := fun μ hμ ↦
      (hkin μ hμ).2.1.unique (hfx_deriv μ hμ x hx_mem)
    let gt : ℝ → ℝ := fun μ ↦ (ft t x μ - (1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, ft t x ν)) / ε
    let gx : ℝ → ℝ := fun μ ↦ (fx t x μ - (1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, fx t x ν)) / ε
    let ht : ℝ := ((1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, ft t x ν) - B' (T t x) * Tt) / ε ^ 2
    let hx : ℝ := ((1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, fx t x ν) - B' (T t x) * Tx) / ε ^ 2
    let Iμx : ℝ := ε⁻¹ * ∫ μ in (-1 : ℝ)..1, μ * fx t x μ
    have htemp_simpl : ε ^ 2 * c_ν * Tt = 2 * ε ^ 2 * σa x * mesoDecomp ε B f T t x := by
      have heqOn : Set.EqOn (fun μ ↦ σa x * (f t x μ - B (T t x)))
          (fun μ ↦ σa x * f t x μ - σa x * B (T t x)) (Set.uIcc (-1) 1) := fun μ _ ↦ by ring
      rw [htemp, intervalIntegral.integral_congr heqOn,
        intervalIntegral.integral_sub (hf_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        mesoDecomp_apply, scalarFlux_apply]
      field_simp [hε]; ring
    have hmac : Tt = kappaConst c_ν * σa x * mesoDecomp ε B f T t x := by
      rw [kappaConst_apply]
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hε) hcν)
      rw [htemp_simpl]; field_simp [hcν]
    have hkin_avg :
        (ε ^ 2 / c) * ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, ft t x μ)) +
          ε * ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, μ * fx t x μ)) =
          -ε ^ 2 * σa x * mesoDecomp ε B f T t x := by
      have heqOn : Set.EqOn (fun μ ↦ (ε ^ 2 / c) * ft t x μ + ε * (μ * fx t x μ))
          (fun μ ↦ σa x * B (T t x) - σa x * f t x μ) (Set.uIcc (-1) 1) := by
        intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ
        have hk := (hkin μ hμ).2.2; rw [hft_eq μ hμ, hfx_eq μ hμ] at hk; linarith
      have hint := intervalIntegral.integral_congr (μ := MeasureTheory.volume) heqOn
      rw [intervalIntegral.integral_add (hft_int.const_mul _) (hμfx_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (hf_int.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint
      have hmes_id : σa x * (mesoDecomp ε B f T t x * ε ^ 2) =
          σa x * ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, f t x μ) - B (T t x)) := by
        rw [mesoDecomp_apply, scalarFlux_apply]; field_simp [hε]
      linarith [hint, hmes_id]
    have hmes : (ε ^ 2 / c) * ht +
        (kappaConst c_ν / c) * σa x * B' (T t x) * mesoDecomp ε B f T t x +
        (1 / 2 : ℝ) * Iμx = -σa x * mesoDecomp ε B f T t x := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hε)
      have h1 : ε ^ 2 * ((ε ^ 2 / c) * ht +
          (kappaConst c_ν / c) * σa x * B' (T t x) * mesoDecomp ε B f T t x +
          (1 / 2 : ℝ) * Iμx) =
          (ε ^ 2 / c) * ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, ft t x μ)) +
            ε * ((1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, μ * fx t x μ)) +
            (ε ^ 2 / c) * B' (T t x) * (kappaConst c_ν * σa x * mesoDecomp ε B f T t x - Tt) := by
        dsimp only [ht, Iμx]; field_simp [hε, hc]; ring
      rw [h1, hmac, sub_self, mul_zero, add_zero, hkin_avg]; ring
    have hJ_eq : ∫ ν in (-1 : ℝ)..1, ν * gx ν = Iμx :=
      integral_mul_sub_const_div hμfx_int ((1 / 2 : ℝ) * (∫ η in (-1 : ℝ)..1, fx t x η)) ε
    refine ⟨ht, hx, Tt, Tx, Iμx, gt, gx,
      (hflux_t.sub (hB.comp t hTt)).div_const (ε ^ 2),
      (hflux_x.sub (hB.comp x hTx)).div_const (ε ^ 2), hTt, hTx,
      fun μ hμ ↦ ⟨((hft_deriv μ hμ t ht_mem).sub hflux_t).div_const ε,
        ((hfx_deriv μ hμ x hx_mem).sub hflux_x).div_const ε⟩,
      hInt_μg_x, hmes, fun μ hμ ↦ ?_, hmac, integral_microDecomp_eq_zero hf_int⟩
    rw [hJ_eq]
    have hk := (hkin μ hμ).2.2; rw [hft_eq μ hμ, hfx_eq μ hμ] at hk
    apply mul_left_cancel₀ hε
    have hL : ε * ((ε ^ 2 / c) * gt μ + ε * (μ * gx μ - (1 / 2 : ℝ) * Iμx) +
        B' (T t x) * μ * Tx + ε ^ 2 * μ * hx) =
        ((ε ^ 2 / c) * ft t x μ + ε * μ * fx t x μ) -
          ((ε ^ 2 / c) * ((1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, ft t x ν)) +
            ε * ((1 / 2 : ℝ) * (∫ ν in (-1 : ℝ)..1, ν * fx t x ν))) := by
      dsimp only [gt, gx, hx, Iμx]; field_simp [hε, hc]; ring
    rw [hL, hk, hkin_avg, microDecomp_apply, scalarFlux_apply, mesoDecomp_apply, scalarFlux_apply]
    field_simp [hε]; ring

/-- **Rosseland limit from the `O(ε⁰)` balance of `eq:MacMicSys`** (`main.tex:161`):
evaluating `IsMacMicSolutionAt` at `ε = 0` together with the local `O(ε⁰)` microscopic
closure `B'(T) μ ∂_x T = -σ^a g` near `x` recovers `eq:RosselandApprox`. -/
theorem rosseland_of_macMic_orderZero {c c_ν : ℝ} (hc : c ≠ 0) (hcν : c_ν ≠ 0) {σa B' : ℝ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ} {h T : ℝ → ℝ → ℝ} {Tx q : ℝ → ℝ} {t x δ Tt qx : ℝ}
    (hδ : 0 < δ)
    (hσa : ∀ y ∈ Set.Ioo (x - δ) (x + δ), σa y ≠ 0)
    (hmm : IsMacMicSolutionAt c 0 c_ν σa B' g h T t x)
    (hTt : HasDerivAt (fun τ ↦ T τ x) Tt t)
    (hq_eq : ∀ y ∈ Set.Ioo (x - δ) (x + δ), q y = (1 / σa y) * B' (T t y) * Tx y)
    (hq : HasDerivAt q qx x)
    (hO0_mic : ∀ y ∈ Set.Ioo (x - δ) (x + δ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      B' (T t y) * μ * Tx y = -σa y * g t y μ) :
    c_ν * Tt = (2 / 3 : ℝ) * qx - (2 / c) * B' (T t x) * Tt := by
  rcases hmm with ⟨_, _, Tt₀, _, Iμx, _, _, _, _, hTt₀, _, _, hIμx, hmes, _, hmac, -⟩
  rw [hTt₀.unique hTt] at hmac
  have hIoo : Set.Ioo (x - δ) (x + δ) ∈ nhds x := Ioo_mem_nhds (by linarith) (by linarith)
  have hint_ev : (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * g t y μ) =ᶠ[nhds x]
      fun y ↦ -(2 / 3 : ℝ) * q y := by
    refine Filter.eventually_of_mem hIoo fun y hy ↦ ?_
    have hσy := hσa y hy
    have heqOn : Set.EqOn (fun μ ↦ μ * g t y μ) (fun μ ↦ -(μ ^ 2 * q y)) (Set.uIcc (-1) 1) := by
      intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ
      have hm := hO0_mic y hy μ hμ; rw [hq_eq y hy]
      calc μ * g t y μ = -((-σa y * g t y μ) * μ / σa y) := by field_simp [hσy]
        _ = -(B' (T t y) * μ * Tx y * μ / σa y) := by rw [← hm]
        _ = -(μ ^ 2 * ((1 / σa y) * B' (T t y) * Tx y)) := by ring
    dsimp only
    rw [intervalIntegral.integral_congr heqOn, intervalIntegral.integral_neg,
      intervalIntegral.integral_mul_const, integral_sq_Icc]
    ring
  have hIμx_eq : Iμx = -(2 / 3 : ℝ) * qx :=
    hIμx.unique ((hq.const_mul (-(2 / 3 : ℝ))).congr_of_eventuallyEq hint_ev)
  rw [hIμx_eq, zero_pow two_ne_zero, zero_div, zero_mul, zero_add] at hmes
  rw [kappaConst_apply] at hmac hmes
  have hσh : σa x * h t x = (c_ν / 2) * Tt := by rw [hmac]; field_simp [hcν]
  have hmes2 : (1 / c) * B' (T t x) * Tt + (1 / 2 : ℝ) * (-(2 / 3 : ℝ) * qx) =
      -((c_ν / 2) * Tt) := by
    rw [show (2 / c_ν / c) * σa x * B' (T t x) * h t x =
        (2 / c_ν / c) * B' (T t x) * (σa x * h t x) by ring, hσh] at hmes
    rw [show (2 / c_ν / c) * B' (T t x) * ((c_ν / 2) * Tt) = (1 / c) * B' (T t x) * Tt by
      field_simp [hcν, hc]] at hmes
    linarith [hmes]
  rw [show (2 / c) * B' (T t x) * Tt = 2 * ((1 / c) * B' (T t x) * Tt) by ring]
  linarith [hmes2]

/-! ### 3. Angular `P_N` Moment Projection -/

/-- The `k`-th orthonormal Legendre moment `g_k = ∫_{-1}^1 f(μ) P_k(μ) dμ`
(`main.tex:185`). -/
noncomputable def pnMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, f μ * (orthonormalLegendre k).eval μ

/-- Definitional expansion of `pnMoment`. -/
theorem pnMoment_def :
    pnMoment = fun f k ↦ ∫ μ in (-1 : ℝ)..1, f μ * (orthonormalLegendre k).eval μ := (rfl)

/-- Applied form of `pnMoment`. -/
theorem pnMoment_apply (f : ℝ → ℝ) (k : ℕ) :
    pnMoment f k = ∫ μ in (-1 : ℝ)..1, f μ * (orthonormalLegendre k).eval μ := (rfl)

/-- Truncated angular `P_N` Legendre expansion `∑_{k=0}^N u_k P_k(μ)` (`main.tex:183`). -/
noncomputable def pnExpansion (N : ℕ) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), u k * (orthonormalLegendre k).eval μ

/-- Definitional expansion of `pnExpansion`. -/
theorem pnExpansion_def :
    pnExpansion = fun N u μ ↦ ∑ k ∈ Finset.range (N + 1), u k * (orthonormalLegendre k).eval μ :=
  (rfl)

/-- Applied form of `pnExpansion`. -/
theorem pnExpansion_apply (N : ℕ) (u : ℕ → ℝ) (μ : ℝ) :
    pnExpansion N u μ = ∑ k ∈ Finset.range (N + 1), u k * (orthonormalLegendre k).eval μ := (rfl)

/-- Zero-mean property `∫_{-1}^1 g dμ = 0 → g_0 = 0` (`main.tex:189`). -/
theorem pnMoment_zero_eq_zero {g : ℝ → ℝ} (hg : ∫ μ in (-1 : ℝ)..1, g μ = 0) :
    pnMoment g 0 = 0 := by
  rw [pnMoment_apply]
  simp only [orthonormalLegendre_zero_eval]
  rw [intervalIntegral.integral_mul_const, hg, zero_mul]

/-- Exact moment recovery `pnMoment (pnExpansion N u) k = u k` for `k ≤ N` (`main.tex:185`). -/
theorem pnMoment_pnExpansion {N k : ℕ} (hk : k ≤ N) (u : ℕ → ℝ) :
    pnMoment (pnExpansion N u) k = u k := by
  rw [pnMoment_apply]
  have hfun : (fun μ ↦ pnExpansion N u μ * (orthonormalLegendre k).eval μ) =
      fun μ ↦ ∑ j ∈ Finset.range (N + 1),
        u j * ((orthonormalLegendre j).eval μ * (orthonormalLegendre k).eval μ) := by
    ext μ; rw [pnExpansion_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun μ ↦
      u j * ((orthonormalLegendre j).eval μ * (orthonormalLegendre k).eval μ)).intervalIntegrable
      _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk_not; exact False.elim (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Legendre moments of a constant function `α` vanish for `k ≠ 0` (`main.tex:187`). -/
theorem pnMoment_const (α : ℝ) (k : ℕ) :
    pnMoment (fun _ ↦ α) k = if k = 0 then α * Real.sqrt 2 else 0 := by
  rw [pnMoment_apply]
  have hfun : (fun μ : ℝ ↦ α * (orthonormalLegendre k).eval μ) =
      fun μ : ℝ ↦ (α * Real.sqrt 2) *
        ((orthonormalLegendre 0).eval μ * (orthonormalLegendre k).eval μ) := by
    ext μ; rw [orthonormalLegendre_zero_eval]
    have h2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
    calc α * (orthonormalLegendre k).eval μ
        = α * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (orthonormalLegendre k).eval μ := by
          rw [h2, mul_one]
      _ = α * Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (orthonormalLegendre k).eval μ) := by ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-- Legendre moment of `μ ↦ α * μ` at degree `k + 1`: equals `α * γ₁` for `k = 0` and `0`
otherwise (`main.tex:187`). -/
theorem pnMoment_mul_X_const (α : ℝ) (k : ℕ) :
    pnMoment (fun μ ↦ α * μ) (k + 1) = if k = 0 then α * legendreNorm 1 else 0 := by
  rw [pnMoment_apply]
  have hnorm1 : legendreNorm 1 * Real.sqrt (3 / 2) = 1 := by
    rw [legendreNorm_def, legendreNormSq_one, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hfun : (fun μ : ℝ ↦ α * μ * (orthonormalLegendre (k + 1)).eval μ) =
      fun μ : ℝ ↦ (α * legendreNorm 1) *
        ((orthonormalLegendre 1).eval μ * (orthonormalLegendre (k + 1)).eval μ) := by
    ext μ; rw [orthonormalLegendre_one_eval]
    calc α * μ * (orthonormalLegendre (k + 1)).eval μ
        = α * ((legendreNorm 1 * Real.sqrt (3 / 2)) * μ) *
            (orthonormalLegendre (k + 1)).eval μ := by rw [hnorm1, one_mul]
      _ = (α * legendreNorm 1) *
            ((Real.sqrt (3 / 2) * μ) * (orthonormalLegendre (k + 1)).eval μ) := by ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

/-- Indexed form `pnMoment (fun μ ↦ α * μ) (k.1 + 1) = α * momentCouplingVec N k` for
`k : Fin N` (`main.tex:198`, `eq:ModalMacMicSysmic`). -/
theorem pnMoment_mul_X_const_fin (N : ℕ) (α : ℝ) (k : Fin N) :
    pnMoment (fun μ ↦ α * μ) (k.1 + 1) = α * momentCouplingVec N k := by
  rw [pnMoment_mul_X_const, momentCouplingVec_apply]; split_ifs <;> simp

/-- Three-term moment recurrence `pnMoment (μ ↦ μ * g μ) k = a_k g_{k+1} + a_{k-1} g_{k-1}`
(`main.tex:187`). -/
theorem pnMoment_mul_X {g : ℝ → ℝ} (hg : IntervalIntegrable g MeasureTheory.volume (-1) 1)
    (k : ℕ) :
    pnMoment (fun μ ↦ μ * g μ) k =
      legendreRecA k * pnMoment g (k + 1) +
        if k = 0 then 0 else legendreRecA (k - 1) * pnMoment g (k - 1) := by
  rw [pnMoment_apply, pnMoment_apply]
  have hfun : (fun μ ↦ μ * g μ * (orthonormalLegendre k).eval μ) =
      fun μ ↦ legendreRecA k * (g μ * (orthonormalLegendre (k + 1)).eval μ) +
        if k = 0 then 0
        else legendreRecA (k - 1) * (g μ * (orthonormalLegendre (k - 1)).eval μ) := by
    ext μ
    have hrec := congrArg (eval μ) (X_mul_orthonormalLegendre k)
    simp only [eval_mul, eval_X, eval_C, eval_add] at hrec
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, eval_zero, add_zero] at hrec ⊢
      calc μ * g μ * (orthonormalLegendre 0).eval μ
          = g μ * (μ * (orthonormalLegendre 0).eval μ) := by ring
        _ = legendreRecA 0 * (g μ * (orthonormalLegendre 1).eval μ) := by rw [hrec]; ring
    · simp only [hk, ↓reduceIte, eval_mul, eval_C] at hrec ⊢
      calc μ * g μ * (orthonormalLegendre k).eval μ
          = g μ * (μ * (orthonormalLegendre k).eval μ) := by ring
        _ = legendreRecA k * (g μ * (orthonormalLegendre (k + 1)).eval μ) +
              legendreRecA (k - 1) * (g μ * (orthonormalLegendre (k - 1)).eval μ) := by
          rw [hrec]; ring
  rw [hfun]
  have hi1 : IntervalIntegrable
      (fun μ ↦ legendreRecA k * (g μ * (orthonormalLegendre (k + 1)).eval μ))
      MeasureTheory.volume (-1) 1 :=
    (hg.mul_continuousOn (Polynomial.continuous _).continuousOn).const_mul _
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, add_zero]; rw [intervalIntegral.integral_const_mul]
  · simp only [hk, ↓reduceIte]
    have hi2 : IntervalIntegrable
        (fun μ ↦ legendreRecA (k - 1) * (g μ * (orthonormalLegendre (k - 1)).eval μ))
        MeasureTheory.volume (-1) 1 :=
      (hg.mul_continuousOn (Polynomial.continuous _).continuousOn).const_mul _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, pnMoment_apply]

/-- Projection of the advection term `μ * ∑ j, gv_j P_{j+1}(μ)` onto `P_{k+1}` equals
`(fluxMatrix N *ᵥ gv) k` (`main.tex:198`). -/
theorem pnMoment_advection_eq_fluxMatrix (N : ℕ) (gv : Fin N → ℝ) (k : Fin N) :
    pnMoment (fun μ ↦ μ * ∑ j : Fin N, gv j * (orthonormalLegendre (j.1 + 1)).eval μ)
        (k.1 + 1) = (fluxMatrix N *ᵥ gv) k := by
  rw [pnMoment_apply]
  have hfun : (fun μ ↦ μ * (∑ j : Fin N, gv j * (orthonormalLegendre (j.1 + 1)).eval μ) *
        (orthonormalLegendre (k.1 + 1)).eval μ) =
      fun μ ↦ ∑ j : Fin N, gv j * (μ * (orthonormalLegendre (k.1 + 1)).eval μ *
        (orthonormalLegendre (j.1 + 1)).eval μ) := by
    ext μ; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun μ ↦ gv j * (μ * (orthonormalLegendre (k.1 + 1)).eval μ *
      (orthonormalLegendre (j.1 + 1)).eval μ)).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fluxMatrix_apply_eq_full, fullFluxMatrix_apply_eq_integral]; simp only [Fin.val_succ]; ring

/-- Microscopic `P_N` Galerkin residual at `(t, x)` for `eq:MacMicSysmic` (`main.tex:155`). -/
noncomputable def macMicMicroResidual (c ε : ℝ) (σa : ℝ → ℝ) (B'T Tx hx : ℝ)
    (g gx gt : ℝ → ℝ) (x μ : ℝ) : ℝ :=
  (ε ^ 2 / c) * gt μ + ε * (μ * gx μ - (1 / 2 : ℝ) * ∫ ν in (-1 : ℝ)..1, ν * gx ν) +
    B'T * μ * Tx + ε ^ 2 * μ * hx + σa x * g μ

/-- Applied form of `macMicMicroResidual`. -/
theorem macMicMicroResidual_apply (c ε : ℝ) (σa : ℝ → ℝ) (B'T Tx hx : ℝ)
    (g gx gt : ℝ → ℝ) (x μ : ℝ) :
    macMicMicroResidual c ε σa B'T Tx hx g gx gt x μ =
      (ε ^ 2 / c) * gt μ + ε * (μ * gx μ - (1 / 2 : ℝ) * ∫ ν in (-1 : ℝ)..1, ν * gx ν) +
        B'T * μ * Tx + ε ^ 2 * μ * hx + σa x * g μ := (rfl)

/-- Pointwise solution predicate for the modal macro-micro `P_N` system `eq:ModalMacMicSys`
(`main.tex:193-203`) at `(t, x)`. -/
def IsModalMacMicSolutionAt (N : ℕ) (c ε c_ν : ℝ) (σa B' : ℝ → ℝ)
    (gv : ℝ → ℝ → Fin N → ℝ) (h T : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ (ht hx Tt Tx : ℝ) (gvt gvx : Fin N → ℝ),
    HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (fun y ↦ h t y) hx x ∧
    HasDerivAt (fun τ ↦ T τ x) Tt t ∧ HasDerivAt (fun y ↦ T t y) Tx x ∧
    (∀ k : Fin N,
      HasDerivAt (fun τ ↦ gv τ x k) (gvt k) t ∧ HasDerivAt (fun y ↦ gv t y k) (gvx k) x) ∧
    (ε ^ 2 / c) * ht + (kappaConst c_ν / c) * σa x * B' (T t x) * h t x +
        (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ gvx) = -σa x * h t x ∧
    (ε ^ 2 / c) • gvt + ε • (fluxMatrix N *ᵥ gvx) +
        (B' (T t x) * Tx + ε ^ 2 * hx) • momentCouplingVec N = (-σa x) • gv t x ∧
    Tt = kappaConst c_ν * σa x * h t x

/-- Definitional expansion of `IsModalMacMicSolutionAt`. -/
theorem isModalMacMicSolutionAt_def (N : ℕ) (c ε c_ν : ℝ) (σa B' : ℝ → ℝ)
    (gv : ℝ → ℝ → Fin N → ℝ) (h T : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsModalMacMicSolutionAt N c ε c_ν σa B' gv h T t x ↔
      ∃ (ht hx Tt Tx : ℝ) (gvt gvx : Fin N → ℝ),
        HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (fun y ↦ h t y) hx x ∧
        HasDerivAt (fun τ ↦ T τ x) Tt t ∧ HasDerivAt (fun y ↦ T t y) Tx x ∧
        (∀ k : Fin N,
          HasDerivAt (fun τ ↦ gv τ x k) (gvt k) t ∧ HasDerivAt (fun y ↦ gv t y k) (gvx k) x) ∧
        (ε ^ 2 / c) * ht + (kappaConst c_ν / c) * σa x * B' (T t x) * h t x +
            (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ gvx) = -σa x * h t x ∧
        (ε ^ 2 / c) • gvt + ε • (fluxMatrix N *ᵥ gvx) +
            (B' (T t x) * Tx + ε ^ 2 * hx) • momentCouplingVec N = (-σa x) • gv t x ∧
        Tt = kappaConst c_ν * σa x * h t x :=
  Iff.rfl

private lemma pnMoment_pnAnsatz (N : ℕ) (u : Fin N → ℝ) (k : Fin N) :
    pnMoment (fun μ ↦ ∑ j : Fin N, u j * (orthonormalLegendre (j.1 + 1)).eval μ) (k.1 + 1) =
      u k := by
  rw [pnMoment_apply]
  have hfun : (fun μ ↦ (∑ j : Fin N, u j * (orthonormalLegendre (j.1 + 1)).eval μ) *
        (orthonormalLegendre (k.1 + 1)).eval μ) =
      fun μ ↦ ∑ j : Fin N, u j * ((orthonormalLegendre (j.1 + 1)).eval μ *
        (orthonormalLegendre (k.1 + 1)).eval μ) := by
    ext μ; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun μ ↦ u j * ((orthonormalLegendre (j.1 + 1)).eval μ *
      (orthonormalLegendre (k.1 + 1)).eval μ)).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_orthonormalLegendre_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Fin.val_inj.ne.mpr hjk]
  · intro hk_not; exact False.elim (hk_not (Finset.mem_univ k))

/-- **Modal macro-micro projection identity** (`main.tex:183-199`): projecting
`macMicMicroResidual` for the `P_N` ansatz against `P_{k+1}` (`k : Fin N`) produces the `k`-th
component of `eq:ModalMacMicSysmic`. -/
theorem pnMoment_macMicMicroResidual_pnAnsatz (N : ℕ) (c ε : ℝ) (σa : ℝ → ℝ) (B'T Tx hx : ℝ)
    (gv gvx gvt : Fin N → ℝ) (x : ℝ) (k : Fin N) :
    pnMoment (macMicMicroResidual c ε σa B'T Tx hx
        (fun μ ↦ ∑ j : Fin N, gv j * (orthonormalLegendre (j.1 + 1)).eval μ)
        (fun μ ↦ ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval μ)
        (fun μ ↦ ∑ j : Fin N, gvt j * (orthonormalLegendre (j.1 + 1)).eval μ) x) (k.1 + 1) =
      (ε ^ 2 / c) * gvt k + ε * (fluxMatrix N *ᵥ gvx) k +
        (B'T * Tx + ε ^ 2 * hx) * momentCouplingVec N k + σa x * gv k := by
  let gfn := fun μ ↦ ∑ j : Fin N, gv j * (orthonormalLegendre (j.1 + 1)).eval μ
  let gxfn := fun μ ↦ ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval μ
  let gtfn := fun μ ↦ ∑ j : Fin N, gvt j * (orthonormalLegendre (j.1 + 1)).eval μ
  let C : ℝ := ε * ((1 / 2 : ℝ) * ∫ ν in (-1 : ℝ)..1, ν * gxfn ν)
  have hfun : (fun μ ↦ macMicMicroResidual c ε σa B'T Tx hx gfn gxfn gtfn x μ *
        (orthonormalLegendre (k.1 + 1)).eval μ) =
      fun μ ↦ (ε ^ 2 / c) * (gtfn μ * (orthonormalLegendre (k.1 + 1)).eval μ) +
        (ε * ((μ * gxfn μ) * (orthonormalLegendre (k.1 + 1)).eval μ) +
        (((B'T * Tx + ε ^ 2 * hx) * μ * (orthonormalLegendre (k.1 + 1)).eval μ) +
        (σa x * (gfn μ * (orthonormalLegendre (k.1 + 1)).eval μ) -
        C * (orthonormalLegendre (k.1 + 1)).eval μ))) := by
    ext μ; rw [macMicMicroResidual_apply]; dsimp only [C]; ring
  have hpoly : ∀ u : Fin N → ℝ,
      Continuous (fun μ ↦ ∑ j : Fin N, u j * (orthonormalLegendre (j.1 + 1)).eval μ) := fun u ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (Polynomial.continuous _)
  have hi_gt : IntervalIntegrable
      (fun μ ↦ (ε ^ 2 / c) * (gtfn μ * (orthonormalLegendre (k.1 + 1)).eval μ))
      MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul ((hpoly gvt).mul (Polynomial.continuous _))).intervalIntegrable _ _
  have hi_gx : IntervalIntegrable
      (fun μ ↦ ε * ((μ * gxfn μ) * (orthonormalLegendre (k.1 + 1)).eval μ))
      MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul ((continuous_id.mul (hpoly gvx)).mul
      (Polynomial.continuous _))).intervalIntegrable _ _
  have hi_src : IntervalIntegrable
      (fun μ ↦ (B'T * Tx + ε ^ 2 * hx) * μ * (orthonormalLegendre (k.1 + 1)).eval μ)
      MeasureTheory.volume (-1) 1 :=
    ((continuous_const.mul continuous_id).mul (Polynomial.continuous _)).intervalIntegrable _ _
  have hi_g : IntervalIntegrable
      (fun μ ↦ σa x * (gfn μ * (orthonormalLegendre (k.1 + 1)).eval μ))
      MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul ((hpoly gv).mul (Polynomial.continuous _))).intervalIntegrable _ _
  have hi_C : IntervalIntegrable (fun μ ↦ C * (orthonormalLegendre (k.1 + 1)).eval μ)
      MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (Polynomial.continuous _)).intervalIntegrable _ _
  rw [pnMoment_apply, hfun,
    intervalIntegral.integral_add hi_gt (hi_gx.add (hi_src.add (hi_g.sub hi_C))),
    intervalIntegral.integral_add hi_gx (hi_src.add (hi_g.sub hi_C)),
    intervalIntegral.integral_add hi_src (hi_g.sub hi_C), intervalIntegral.integral_sub hi_g hi_C,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  dsimp only [gfn, gxfn, gtfn]
  simp_rw [← pnMoment_apply]
  rw [pnMoment_pnAnsatz N gvt k, pnMoment_advection_eq_fluxMatrix N gvx k,
    pnMoment_mul_X_const_fin N (B'T * Tx + ε ^ 2 * hx) k, pnMoment_pnAnsatz N gv k,
    pnMoment_const C (k.1 + 1),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.add_one_ne_zero _ h)), sub_zero]
  ring

/-- **Derivation of `eq:ModalMacMicSys` from the `P_N` ansatz** (`main.tex:183-203`):
substituting `g(τ, y, μ) = ∑ j, gv_j(τ, y) P_{j+1}(μ)` into `eq:MacMicSysmes`, `eq:MacMicSysmac`,
and the `P_N`-projected `eq:MacMicSysmic` yields `IsModalMacMicSolutionAt`. -/
theorem modalMacMic_of_pnAnsatz (N : ℕ) {c ε c_ν : ℝ} {σa B' : ℝ → ℝ}
    {gv : ℝ → ℝ → Fin N → ℝ} {h T : ℝ → ℝ → ℝ} {t x ht hx Tt Tx : ℝ} {gvt gvx : Fin N → ℝ}
    (hht : HasDerivAt (fun τ ↦ h τ x) ht t) (hhx : HasDerivAt (fun y ↦ h t y) hx x)
    (hTt : HasDerivAt (fun τ ↦ T τ x) Tt t) (hTx : HasDerivAt (fun y ↦ T t y) Tx x)
    (hgv : ∀ k : Fin N,
      HasDerivAt (fun τ ↦ gv τ x k) (gvt k) t ∧ HasDerivAt (fun y ↦ gv t y k) (gvx k) x)
    (hmes : (ε ^ 2 / c) * ht + (kappaConst c_ν / c) * σa x * B' (T t x) * h t x +
        (1 / 2 : ℝ) * (∑ j : Fin N, gvx j * ∫ μ in (-1 : ℝ)..1,
          μ * (orthonormalLegendre (j.1 + 1)).eval μ) = -σa x * h t x)
    (hmic : ∀ k : Fin N, pnMoment (macMicMicroResidual c ε σa (B' (T t x)) Tx hx
        (fun μ ↦ ∑ j : Fin N, gv t x j * (orthonormalLegendre (j.1 + 1)).eval μ)
        (fun μ ↦ ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval μ)
        (fun μ ↦ ∑ j : Fin N, gvt j * (orthonormalLegendre (j.1 + 1)).eval μ) x) (k.1 + 1) = 0)
    (hmac : Tt = kappaConst c_ν * σa x * h t x) :
    IsModalMacMicSolutionAt N c ε c_ν σa B' gv h T t x := by
  refine ⟨ht, hx, Tt, Tx, gvt, gvx, hht, hhx, hTt, hTx, hgv, ?_, ?_, hmac⟩
  · have hdot : momentCouplingVec N ⬝ᵥ gvx =
        ∑ j : Fin N, gvx j * ∫ μ in (-1 : ℝ)..1, μ * (orthonormalLegendre (j.1 + 1)).eval μ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := pnMoment_mul_X_const_fin N 1 j
      simp only [pnMoment_apply, one_mul] at h1; rw [← h1, mul_comm]
    rwa [hdot]
  · ext k; have hk := hmic k; rw [pnMoment_macMicMicroResidual_pnAnsatz] at hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- Corollary of `modalMacMic_of_pnAnsatz` when a `P_N` ansatz satisfies `IsMacMicSolutionAt`
pointwise at `(t, x)`. -/
theorem modalMacMic_of_isMacMicSolutionAt (N : ℕ) {c ε c_ν : ℝ} {σa B' : ℝ → ℝ}
    {gv : ℝ → ℝ → Fin N → ℝ} {h T : ℝ → ℝ → ℝ} {t x ht hx Tt Tx : ℝ} {gvt gvx : Fin N → ℝ}
    (hht : HasDerivAt (fun τ ↦ h τ x) ht t) (hhx : HasDerivAt (fun y ↦ h t y) hx x)
    (hTt : HasDerivAt (fun τ ↦ T τ x) Tt t) (hTx : HasDerivAt (fun y ↦ T t y) Tx x)
    (hgv : ∀ k : Fin N,
      HasDerivAt (fun τ ↦ gv τ x k) (gvt k) t ∧ HasDerivAt (fun y ↦ gv t y k) (gvx k) x)
    (hmm : IsMacMicSolutionAt c ε c_ν σa B'
      (fun τ y μ ↦ ∑ j : Fin N, gv τ y j * (orthonormalLegendre (j.1 + 1)).eval μ) h T t x) :
    IsModalMacMicSolutionAt N c ε c_ν σa B' gv h T t x := by
  let gfn : ℝ → ℝ → ℝ → ℝ :=
    fun τ y μ ↦ ∑ j : Fin N, gv τ y j * (orthonormalLegendre (j.1 + 1)).eval μ
  rcases hmm with ⟨ht₀, hx₀, Tt₀, Tx₀, Iμx, gt₀, gx₀, hht₀, hhx₀, hTt₀, hTx₀,
    hg_deriv, hIμx, hmes, hmic, hmac, -⟩
  have hgt_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      gt₀ μ = ∑ j : Fin N, gvt j * (orthonormalLegendre (j.1 + 1)).eval μ := fun μ hμ ↦
    (hg_deriv μ hμ).1.unique <| by
      simpa [gfn] using HasDerivAt.fun_sum fun j _ ↦
        ((hgv j).1).mul_const ((orthonormalLegendre (j.1 + 1)).eval μ)
  have hgx_eq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      gx₀ μ = ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval μ := fun μ hμ ↦
    (hg_deriv μ hμ).2.unique <| by
      simpa [gfn] using HasDerivAt.fun_sum fun j _ ↦
        ((hgv j).2).mul_const ((orthonormalLegendre (j.1 + 1)).eval μ)
  have hIμx_eq : Iμx = ∑ j : Fin N,
      gvx j * ∫ μ in (-1 : ℝ)..1, μ * (orthonormalLegendre (j.1 + 1)).eval μ := by
    have hfun : (fun y ↦ ∫ μ in (-1 : ℝ)..1, μ * gfn t y μ) =
        fun y ↦ ∑ j : Fin N, gv t y j *
          ∫ μ in (-1 : ℝ)..1, μ * (orthonormalLegendre (j.1 + 1)).eval μ := by
      ext y
      have hf_eq : (fun μ ↦ μ * gfn t y μ) =
          fun μ ↦ ∑ j : Fin N, gv t y j * (μ * (orthonormalLegendre (j.1 + 1)).eval μ) := by
        ext μ; simp only [gfn, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hf_eq, intervalIntegral.integral_finsetSum fun j _ ↦
        (by fun_prop : Continuous fun μ ↦
          gv t y j * (μ * (orthonormalLegendre (j.1 + 1)).eval μ)).intervalIntegrable _ _]
      simp_rw [intervalIntegral.integral_const_mul]
    refine hIμx.unique ?_; rw [hfun]
    exact HasDerivAt.fun_sum fun j _ ↦
      ((hgv j).2).mul_const (∫ μ in (-1 : ℝ)..1, μ * (orthonormalLegendre (j.1 + 1)).eval μ)
  rw [hht₀.unique hht, hIμx_eq] at hmes
  rw [hTt₀.unique hTt] at hmac
  refine modalMacMic_of_pnAnsatz N hht hhx hTt hTx hgv hmes (fun k ↦ ?_) hmac
  rw [pnMoment_apply]
  have heqOn : Set.EqOn
      (fun μ ↦ macMicMicroResidual c ε σa (B' (T t x)) Tx hx (gfn t x)
        (fun μ ↦ ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval μ)
        (fun μ ↦ ∑ j : Fin N, gvt j * (orthonormalLegendre (j.1 + 1)).eval μ) x μ *
        (orthonormalLegendre (k.1 + 1)).eval μ)
      (fun _ ↦ 0) (Set.uIcc (-1) 1) := by
    intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ
    have hmicμ := hmic μ hμ
    rw [hTx₀.unique hTx, hhx₀.unique hhx, hgt_eq μ hμ, hgx_eq μ hμ] at hmicμ
    have hJ : ∫ ν in (-1 : ℝ)..1, ν * gx₀ ν =
        ∫ ν in (-1 : ℝ)..1,
          ν * ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval ν :=
      intervalIntegral.integral_congr fun ν hν ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hν; rw [hgx_eq ν hν]
    rw [hJ] at hmicμ
    dsimp only
    rw [macMicMicroResidual_apply, show (ε ^ 2 / c) *
        (∑ j : Fin N, gvt j * (orthonormalLegendre (j.1 + 1)).eval μ) +
        ε * (μ * (∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval μ) -
          (1 / 2 : ℝ) * ∫ ν in (-1 : ℝ)..1,
            ν * ∑ j : Fin N, gvx j * (orthonormalLegendre (j.1 + 1)).eval ν) +
        B' (T t x) * μ * Tx + ε ^ 2 * μ * hx + σa x * gfn t x μ = 0 from by linarith, zero_mul]
  rw [intervalIntegral.integral_congr heqOn, intervalIntegral.integral_zero]

/-! ### 4. DLRA Tangent Space, Koch-Lubich Equations, and BUG Integrators -/

section DLRA

private lemma colProj_eq_mul_transpose_of_range_eq {m n r : Type*}
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {A : Matrix m n ℝ} {X : Matrix m r ℝ} (hX : X.IsOrthonormalCols)
    (hrange : LinearMap.range A.toEuclideanLin = LinearMap.range X.toEuclideanLin) :
    Matrix.colProj A = X * Xᵀ := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_colProj]
  refine LinearMap.ext fun y ↦ ?_
  change ((LinearMap.range A.toEuclideanLin).starProjection : _ →ₗ[ℝ] _) y =
    (X * Xᵀ).toEuclideanLin y
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hrange, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) X Xᵀ, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  · intro w hw
    rw [hrange] at hw
    rcases hw with ⟨u, rfl⟩
    rw [inner_sub_left, sub_eq_zero]
    symm
    have hadj : X.toEuclideanLin = LinearMap.adjoint Xᵀ.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial X,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]
    have h1u : (1 : Matrix r r ℝ).toEuclideanLin u = u := by
      ext i; simp [Matrix.toEuclideanLin]
    calc ⟪(X * Xᵀ).toEuclideanLin y, X.toEuclideanLin u⟫_ℝ
        = ⟪X.toEuclideanLin (Xᵀ.toEuclideanLin y), X.toEuclideanLin u⟫_ℝ := by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) X Xᵀ,
            LinearMap.comp_apply]
      _ = ⟪Xᵀ.toEuclideanLin y, LinearMap.adjoint X.toEuclideanLin (X.toEuclideanLin u)⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪Xᵀ.toEuclideanLin y, (Xᵀ * X).toEuclideanLin u⟫_ℝ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial X,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial X, Matrix.toEuclideanLin,
            Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Xᵀ X, LinearMap.comp_apply]
      _ = ⟪Xᵀ.toEuclideanLin y, u⟫_ℝ := by rw [Matrix.isOrthonormalCols_iff.mp hX, h1u]
      _ = ⟪y, X.toEuclideanLin u⟫_ℝ := by rw [hadj, LinearMap.adjoint_inner_right]

/-- Column projector of a matrix with orthonormal columns: `colProj X = X * Xᵀ`. -/
theorem colProj_of_isOrthonormalCols {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {X : Matrix m r ℝ} (hX : X.IsOrthonormalCols) :
    Matrix.colProj X = X * Xᵀ :=
  colProj_eq_mul_transpose_of_range_eq hX rfl

/-- **Factorized column projector** (`main.tex:239`): for `X.IsOrthonormalCols`,
`V.IsOrthonormalCols`, and `IsUnit S`, `colProj (X * S * Vᵀ) = X * Xᵀ`. -/
theorem colProj_mul_factorized {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hX : X.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) :
    Matrix.colProj (X * S * Vᵀ) = X * Xᵀ := by
  refine colProj_eq_mul_transpose_of_range_eq hX (le_antisymm ?_ ?_)
  · rintro _ ⟨z, rfl⟩
    rw [Matrix.mul_assoc, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) X (S * Vᵀ), LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  · rintro _ ⟨u, rfl⟩
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hprod : (X * S * Vᵀ) * (V * S⁻¹) = X := by
      calc (X * S * Vᵀ) * (V * S⁻¹) = X * (S * ((Vᵀ * V) * S⁻¹)) := by
            simp only [Matrix.mul_assoc]
        _ = X := by
            rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul,
              Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
    refine ⟨(V * S⁻¹).toEuclideanLin u, ?_⟩
    rw [← LinearMap.comp_apply (f := (X * S * Vᵀ).toEuclideanLin),
      ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (X * S * Vᵀ) (V * S⁻¹), hprod]

/-- **Factorized row projector** (`main.tex:239`): for `X.IsOrthonormalCols`,
`V.IsOrthonormalCols`, and `IsUnit S`, `rowProj (X * S * Vᵀ) = V * Vᵀ`. -/
theorem rowProj_mul_factorized {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hX : X.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) :
    Matrix.rowProj (X * S * Vᵀ) = V * Vᵀ := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hST : IsUnit Sᵀ := (Matrix.isUnit_iff_isUnit_det Sᵀ).mpr (by rwa [Matrix.det_transpose])
  have htr : (X * S * Vᵀ)ᴴ = V * Sᵀ * Xᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.rowProj_def, htr]
  exact colProj_mul_factorized hV hX hST

/-- **Explicit factorized tangent-space projection** (`main.tex:239`):
`lowRankTangentProj (X * S * Vᵀ) Z = X * Xᵀ * Z - X * Xᵀ * Z * V * Vᵀ + Z * V * Vᵀ`. -/
theorem lowRankTangentProj_factorized {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    (hX : X.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) (Z : Matrix m n ℝ) :
    Matrix.lowRankTangentProj (X * S * Vᵀ) Z =
      X * Xᵀ * Z - X * Xᵀ * Z * V * Vᵀ + Z * V * Vᵀ := by
  rw [Matrix.lowRankTangentProj_def, colProj_mul_factorized hX hV hS,
    rowProj_mul_factorized hX hV hS]
  simp only [Matrix.mul_assoc]
  abel

/-- Gauge invariance of `lowRankTangentProj` under orthogonal transformations `P, Q`
(`P * Pᵀ = 1`, `Q * Qᵀ = 1`): `(X * P) * (Pᵀ * S * Q) * (V * Q)ᵀ = X * S * Vᵀ`. -/
theorem lowRankTangentProj_gauge_invariant {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ} {P Q : Matrix r r ℝ}
    (hP : P * Pᵀ = 1) (hQ : Q * Qᵀ = 1) (Z : Matrix m n ℝ) :
    Matrix.lowRankTangentProj ((X * P) * (Pᵀ * S * Q) * (V * Q)ᵀ) Z =
      Matrix.lowRankTangentProj (X * S * Vᵀ) Z := by
  have hfac : (X * P) * (Pᵀ * S * Q) * (V * Q)ᵀ = X * S * Vᵀ := by
    calc (X * P) * (Pᵀ * S * Q) * (V * Q)ᵀ
        = X * (P * Pᵀ) * S * (Q * Qᵀ) * Vᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = X * S * Vᵀ := by rw [hP, hQ, Matrix.mul_one, Matrix.mul_one]
  rw [hfac]

/-- **Frobenius best-approximation property of the tangent projection** (`main.tex:231-235`):
`lowRankTangentProj (X * S * Vᵀ) Z` minimizes `matrixFrobNorm (Z - W)` over all
`W ∈ lowRankTangentSubspace (X * S * Vᵀ)`. -/
theorem lowRankTangentProj_best_frob_approx {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n]
    (X : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ) (Z : Matrix m n ℝ) :
    ∀ W ∈ Matrix.lowRankTangentSubspace (X * S * Vᵀ),
      Matrix.matrixFrobNorm (Z - Matrix.lowRankTangentProj (X * S * Vᵀ) Z) ≤
        Matrix.matrixFrobNorm (Z - W) := by
  intro W hW
  let L := X * S * Vᵀ
  let P := Matrix.lowRankTangentProj L Z
  have hP_orth := ((Matrix.eq_lowRankTangentProj_iff_mem_and_trace_orthogonal
    (L := L) (H := Z) (P := P)).mp rfl).2
  have hPW_mem : P - W ∈ Matrix.lowRankTangentSubspace L :=
    (Matrix.lowRankTangentSubspace L).sub_mem
      (Matrix.lowRankTangentProj_mem_lowRankTangentSubspace L Z) hW
  have horth1 : ((Z - P)ᴴ * (P - W)).trace = 0 := hP_orth (P - W) hPW_mem
  have horth2 : ((P - W)ᴴ * (Z - P)).trace = 0 := by
    have hstar := congrArg star horth1
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] using hstar
  have hsq : Matrix.matrixFrobNorm (Z - W) ^ 2 =
      Matrix.matrixFrobNorm (Z - P) ^ 2 + Matrix.matrixFrobNorm (P - W) ^ 2 := by
    conv_lhs => rw [show Z - W = (Z - P) + (P - W) by abel]
    simp only [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, horth1, horth2, add_zero, zero_add,
      map_add]
  refine (sq_le_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [hsq]
  linarith [sq_nonneg (Matrix.matrixFrobNorm (P - W))]

/-- **Koch–Lubich differential equations for factorized DLRA** (`main.tex:245-254`):
from orthonormal columns `Xᵀ * X = 1`, `Vᵀ * V = 1`, invertible `S`, gauge conditions
`Xᵀ * dX = 0`, `Vᵀ * dV = 0`, and tangent-space projection
`dX * S * Vᵀ + X * dS * Vᵀ + X * S * dVᵀ = lowRankTangentProj (X * S * Vᵀ) F`,
deduce the explicit factor equations for `dS`, `dX`, and `dV`. -/
theorem kochLubich_equations {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X dX : Matrix m r ℝ} {S dS : Matrix r r ℝ} {V dV : Matrix n r ℝ} {F : Matrix m n ℝ}
    (hX : X.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S)
    (hgX : Xᵀ * dX = 0) (hgV : Vᵀ * dV = 0)
    (heq : dX * S * Vᵀ + X * dS * Vᵀ + X * S * dVᵀ =
      Matrix.lowRankTangentProj (X * S * Vᵀ) F) :
    dS = Xᵀ * F * V ∧ dX * S = (1 - X * Xᵀ) * F * V ∧ dX = (1 - X * Xᵀ) * F * V * S⁻¹ ∧
    dV * Sᵀ = (1 - V * Vᵀ) * Fᵀ * X ∧ dV = (1 - V * Vᵀ) * Fᵀ * X * (S⁻¹)ᵀ := by
  have hX1 : Xᵀ * X = 1 := Matrix.isOrthonormalCols_iff.mp hX
  have hV1 : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hgXt : dXᵀ * X = 0 := by
    rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hgX, Matrix.transpose_zero]
  have hgVt : dVᵀ * V = 0 := by
    rw [← Matrix.transpose_transpose V, ← Matrix.transpose_mul, hgV, Matrix.transpose_zero]
  have hproj : dX * S * Vᵀ + X * dS * Vᵀ + X * S * dVᵀ =
      X * Xᵀ * F - X * Xᵀ * F * V * Vᵀ + F * V * Vᵀ := by
    rwa [lowRankTangentProj_factorized hX hV hS] at heq
  have hdS : dS = Xᵀ * F * V := by
    have hmul := congrArg (fun M ↦ Xᵀ * M * V) hproj
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc] at hmul
    have t1 : Xᵀ * (dX * (S * (Vᵀ * V))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hgX, Matrix.zero_mul, Matrix.zero_mul]
    have t2 : Xᵀ * (X * (dS * (Vᵀ * V))) = dS := by
      rw [← Matrix.mul_assoc, hX1, Matrix.one_mul, hV1, Matrix.mul_one]
    have t3 : Xᵀ * (X * (S * (dVᵀ * V))) = 0 := by
      rw [hgVt, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have r1 : Xᵀ * (X * (Xᵀ * (F * V))) = Xᵀ * (F * V) := by
      rw [← Matrix.mul_assoc Xᵀ X, hX1, Matrix.one_mul]
    have r2 : Xᵀ * (X * (Xᵀ * (F * (V * (Vᵀ * V))))) = Xᵀ * (F * V) := by
      rw [hV1, Matrix.mul_one, ← Matrix.mul_assoc Xᵀ X, hX1, Matrix.one_mul]
    have r3 : Xᵀ * (F * (V * (Vᵀ * V))) = Xᵀ * (F * V) := by rw [hV1, Matrix.mul_one]
    rw [t1, t2, t3, r1, r2, r3, zero_add, add_zero, sub_self, zero_add] at hmul
    simpa only [Matrix.mul_assoc] using hmul
  have hdXS : dX * S = (1 - X * Xᵀ) * F * V := by
    have hmul := congrArg (fun M ↦ M * V) hproj
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hV1, Matrix.mul_one, hgVt,
      Matrix.mul_zero, add_zero, hdS, sub_self, zero_add] at hmul
    have hsub : dX * S = F * V - X * (Xᵀ * (F * V)) := eq_sub_of_add_eq hmul
    rw [hsub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hdX : dX = (1 - X * Xᵀ) * F * V * S⁻¹ := by
    calc dX = (dX * S) * S⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
      _ = (1 - X * Xᵀ) * F * V * S⁻¹ := by rw [hdXS]
  have hdVS : dV * Sᵀ = (1 - V * Vᵀ) * Fᵀ * X := by
    have hmul := congrArg (fun M ↦ Mᵀ * X) hproj
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hgXt,
      Matrix.mul_zero, zero_add, hX1, Matrix.mul_one, hdS] at hmul
    rw [sub_add_cancel] at hmul
    calc dV * Sᵀ = Fᵀ * X - V * (Vᵀ * (Fᵀ * X)) := eq_sub_of_add_eq' hmul
      _ = (1 - V * Vᵀ) * Fᵀ * X := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hdV : dV = (1 - V * Vᵀ) * Fᵀ * X * (S⁻¹)ᵀ := by
    have hSTinv : Sᵀ * (S⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul S hSdet, Matrix.transpose_one]
    calc dV = (dV * Sᵀ) * (S⁻¹)ᵀ := by rw [Matrix.mul_assoc, hSTinv, Matrix.mul_one]
      _ = (1 - V * Vᵀ) * Fᵀ * X * (S⁻¹)ᵀ := by rw [hdVS]
  exact ⟨hdS, hdXS, hdX, hdVS, hdV⟩

/-- Fixed-rank BUG K-step right-hand side `F (K * V₀ᵀ) * V₀` (`main.tex:261`). -/
def fixedRankBugKStepRhs {m n r : Type*} [Fintype n] [Fintype r]
    (F : Matrix m n ℝ → Matrix m n ℝ) (V₀ : Matrix n r ℝ) (K : Matrix m r ℝ) : Matrix m r ℝ :=
  F (K * V₀ᵀ) * V₀

/-- Definitional expansion of `fixedRankBugKStepRhs`. -/
theorem fixedRankBugKStepRhs_def {m n r : Type*} [Fintype n] [Fintype r] :
    fixedRankBugKStepRhs (m := m) (n := n) (r := r) = fun F V₀ K ↦ F (K * V₀ᵀ) * V₀ := (rfl)

/-- `@[simp]` evaluation of `fixedRankBugKStepRhs`. -/
@[simp] theorem fixedRankBugKStepRhs_apply {m n r : Type*} [Fintype n] [Fintype r]
    (F : Matrix m n ℝ → Matrix m n ℝ) (V₀ : Matrix n r ℝ) (K : Matrix m r ℝ) :
    fixedRankBugKStepRhs F V₀ K = F (K * V₀ᵀ) * V₀ := (rfl)

/-- Fixed-rank BUG L-step right-hand side `X₀ᵀ * F (X₀ * L)` (`main.tex:267`). -/
def fixedRankBugLStepRhs {m n r : Type*} [Fintype m] [Fintype r]
    (F : Matrix m n ℝ → Matrix m n ℝ) (X₀ : Matrix m r ℝ) (L : Matrix r n ℝ) : Matrix r n ℝ :=
  X₀ᵀ * F (X₀ * L)

/-- Definitional expansion of `fixedRankBugLStepRhs`. -/
theorem fixedRankBugLStepRhs_def {m n r : Type*} [Fintype m] [Fintype r] :
    fixedRankBugLStepRhs (m := m) (n := n) (r := r) = fun F X₀ L ↦ X₀ᵀ * F (X₀ * L) := (rfl)

/-- `@[simp]` evaluation of `fixedRankBugLStepRhs`. -/
@[simp] theorem fixedRankBugLStepRhs_apply {m n r : Type*} [Fintype m] [Fintype r]
    (F : Matrix m n ℝ → Matrix m n ℝ) (X₀ : Matrix m r ℝ) (L : Matrix r n ℝ) :
    fixedRankBugLStepRhs F X₀ L = X₀ᵀ * F (X₀ * L) := (rfl)

/-- Fixed-rank BUG S-step right-hand side `X₁ᵀ * F (X₁ * S * V₁ᵀ) * V₁` (`main.tex:272`). -/
def fixedRankBugSStepRhs {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (F : Matrix m n ℝ → Matrix m n ℝ) (X₁ : Matrix m r ℝ) (V₁ : Matrix n r ℝ)
    (S : Matrix r r ℝ) : Matrix r r ℝ :=
  X₁ᵀ * F (X₁ * S * V₁ᵀ) * V₁

/-- Definitional expansion of `fixedRankBugSStepRhs`. -/
theorem fixedRankBugSStepRhs_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] :
    fixedRankBugSStepRhs (m := m) (n := n) (r := r) =
      fun F X₁ V₁ S ↦ X₁ᵀ * F (X₁ * S * V₁ᵀ) * V₁ := (rfl)

/-- `@[simp]` evaluation of `fixedRankBugSStepRhs`. -/
@[simp] theorem fixedRankBugSStepRhs_apply {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (F : Matrix m n ℝ → Matrix m n ℝ) (X₁ : Matrix m r ℝ) (V₁ : Matrix n r ℝ)
    (S : Matrix r r ℝ) :
    fixedRankBugSStepRhs F X₁ V₁ S = X₁ᵀ * F (X₁ * S * V₁ᵀ) * V₁ := (rfl)

/-- **Augmented BUG initial-condition invariance** (`main.tex:289-301`): if the expanded bases
`X̂, V̂` contain the columns of `X₀, V₀` (`X̂ * X̂ᵀ * X₀ = X₀`, `V̂ * V̂ᵀ * V₀ = V₀`), then
`M̂ = X̂ᵀ * X₀` and `N̂ = V̂ᵀ * V₀` reproduce `X̂ * (M̂ * S₀ * N̂ᵀ) * V̂ᵀ = X₀ * S₀ * V₀ᵀ`. -/
theorem augmentedBug_init_invariant {m n r rHat : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype rHat]
    {X₀ : Matrix m r ℝ} {V₀ : Matrix n r ℝ} (S₀ : Matrix r r ℝ)
    {Xhat : Matrix m rHat ℝ} {Vhat : Matrix n rHat ℝ}
    (hX_sub : Xhat * Xhatᵀ * X₀ = X₀) (hV_sub : Vhat * Vhatᵀ * V₀ = V₀) :
    Xhat * ((Xhatᵀ * X₀) * S₀ * (Vhatᵀ * V₀)ᵀ) * Vhatᵀ = X₀ * S₀ * V₀ᵀ := by
  have hXM : Xhat * (Xhatᵀ * X₀) = X₀ := by simpa only [Matrix.mul_assoc] using hX_sub
  have hNV : (Vhatᵀ * V₀)ᵀ * Vhatᵀ = V₀ᵀ := by
    have h := congrArg Matrix.transpose hV_sub
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h
  calc Xhat * ((Xhatᵀ * X₀) * S₀ * (Vhatᵀ * V₀)ᵀ) * Vhatᵀ
      = (Xhat * (Xhatᵀ * X₀)) * S₀ * ((Vhatᵀ * V₀)ᵀ * Vhatᵀ) := by simp only [Matrix.mul_assoc]
    _ = X₀ * S₀ * V₀ᵀ := by rw [hXM, hNV]

/-- **Augmented BUG Galerkin projection fixes `lowRankTangentProj`** (`main.tex:285-303`):
if `X̂, V̂` contain `X₀, V₀` as well as the K-step image `Z * V₀` and L-step image `Zᵀ * X₀`,
then the expanded subspace projection `X̂ * X̂ᵀ * (·) * V̂ * V̂ᵀ` leaves
`lowRankTangentProj (X₀ * S₀ * V₀ᵀ) Z` invariant. -/
theorem augmentedBug_galerkin_fixes_tangentProj {m n r rHat : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype rHat]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X₀ : Matrix m r ℝ} {S₀ : Matrix r r ℝ} {V₀ : Matrix n r ℝ}
    {Xhat : Matrix m rHat ℝ} {Vhat : Matrix n rHat ℝ} (Z : Matrix m n ℝ)
    (hX₀ : X₀.IsOrthonormalCols) (hV₀ : V₀.IsOrthonormalCols) (hS₀ : IsUnit S₀)
    (hX_sub : Xhat * Xhatᵀ * X₀ = X₀) (hV_sub : Vhat * Vhatᵀ * V₀ = V₀)
    (hK_sub : Xhat * Xhatᵀ * (Z * V₀) = Z * V₀)
    (hL_sub : Vhat * Vhatᵀ * (Zᵀ * X₀) = Zᵀ * X₀) :
    Xhat * Xhatᵀ * (Matrix.lowRankTangentProj (X₀ * S₀ * V₀ᵀ) Z) * (Vhat * Vhatᵀ) =
      Matrix.lowRankTangentProj (X₀ * S₀ * V₀ᵀ) Z := by
  have hX₀_sub : Xhat * (Xhatᵀ * X₀) = X₀ := by simpa only [Matrix.mul_assoc] using hX_sub
  have hK_sub' : Xhat * (Xhatᵀ * (Z * V₀)) = Z * V₀ := by
    simpa only [Matrix.mul_assoc] using hK_sub
  have hX₀_Vhat : X₀ᵀ * Z * (Vhat * Vhatᵀ) = X₀ᵀ * Z := by
    have h := congrArg Matrix.transpose hL_sub
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h
  have hV₀_Vhat : V₀ᵀ * (Vhat * Vhatᵀ) = V₀ᵀ := by
    have h := congrArg Matrix.transpose hV_sub
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h
  rw [lowRankTangentProj_factorized hX₀ hV₀ hS₀]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  have t1 : Xhat * (Xhatᵀ * (X₀ * (X₀ᵀ * (Z * (Vhat * Vhatᵀ))))) = X₀ * (X₀ᵀ * Z) := by
    rw [← Matrix.mul_assoc X₀ᵀ Z, hX₀_Vhat, ← Matrix.mul_assoc Xhatᵀ X₀,
      ← Matrix.mul_assoc Xhat, hX₀_sub]
  have t2 : Xhat * (Xhatᵀ * (X₀ * (X₀ᵀ * (Z * (V₀ * (V₀ᵀ * (Vhat * Vhatᵀ))))))) =
      X₀ * (X₀ᵀ * (Z * (V₀ * V₀ᵀ))) := by
    rw [hV₀_Vhat, ← Matrix.mul_assoc Xhatᵀ X₀, ← Matrix.mul_assoc Xhat, hX₀_sub]
  have t3 : Xhat * (Xhatᵀ * (Z * (V₀ * (V₀ᵀ * (Vhat * Vhatᵀ))))) = Z * (V₀ * V₀ᵀ) := by
    rw [hV₀_Vhat, ← Matrix.mul_assoc Z V₀ V₀ᵀ, ← Matrix.mul_assoc Xhatᵀ (Z * V₀),
      ← Matrix.mul_assoc Xhat, hK_sub', Matrix.mul_assoc]
  rw [t1, t2, t3]

/-- **Augmented BUG tangent-space invariance** (`main.tex:285-303`): every tangent vector
`Z ∈ lowRankTangentSubspace (X₀ * S₀ * V₀ᵀ)` satisfying the K/L-step range inclusions is
reproduced exactly by `X̂ * (X̂ᵀ * Z * V̂) * V̂ᵀ`. -/
theorem augmentedBug_galerkin_tangent_invariance {m n r rHat : Type*}
    [Fintype m] [Fintype n] [Fintype r] [Fintype rHat]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    {X₀ : Matrix m r ℝ} {S₀ : Matrix r r ℝ} {V₀ : Matrix n r ℝ}
    {Xhat : Matrix m rHat ℝ} {Vhat : Matrix n rHat ℝ} {Z : Matrix m n ℝ}
    (hX₀ : X₀.IsOrthonormalCols) (hV₀ : V₀.IsOrthonormalCols) (hS₀ : IsUnit S₀)
    (hZ : Z ∈ Matrix.lowRankTangentSubspace (X₀ * S₀ * V₀ᵀ))
    (hX_sub : Xhat * Xhatᵀ * X₀ = X₀) (hV_sub : Vhat * Vhatᵀ * V₀ = V₀)
    (hK_sub : Xhat * Xhatᵀ * (Z * V₀) = Z * V₀)
    (hL_sub : Vhat * Vhatᵀ * (Zᵀ * X₀) = Zᵀ * X₀) :
    Xhat * (Xhatᵀ * Z * Vhat) * Vhatᵀ = Z := by
  have hfix := augmentedBug_galerkin_fixes_tangentProj Z hX₀ hV₀ hS₀ hX_sub hV_sub hK_sub hL_sub
  rw [Matrix.mem_lowRankTangentSubspace_iff.mp hZ] at hfix
  simpa only [Matrix.mul_assoc] using hfix

/-- **Orthonormal-truncation preservation** (`main.tex:305-314`): if `X̂, V̂` and the truncated
SVD factor columns `P₁, Q₁` have orthonormal columns, then `X₁ = X̂ * P₁` and `V₁ = V̂ * Q₁`
have orthonormal columns. -/
theorem augmentedBug_truncated_factors_isOrthonormalCols {m n rHat r₁ : Type*}
    [Fintype m] [Fintype n] [Fintype rHat] [DecidableEq rHat] [DecidableEq r₁]
    {Xhat : Matrix m rHat ℝ} {Vhat : Matrix n rHat ℝ} {P₁ Q₁ : Matrix rHat r₁ ℝ}
    (hXhat : Xhat.IsOrthonormalCols) (hVhat : Vhat.IsOrthonormalCols)
    (hP₁ : P₁.IsOrthonormalCols) (hQ₁ : Q₁.IsOrthonormalCols) :
    (Xhat * P₁).IsOrthonormalCols ∧ (Vhat * Q₁).IsOrthonormalCols :=
  ⟨hXhat.mul hP₁, hVhat.mul hQ₁⟩

/-- **Continuous modal macro-micro BUG K-step right-hand side** (`main.tex:468`):
`-ε (V₀ᵀ A V₀) ∂_x K - (a c Ψ ∂_x T + ε² ∂_x h) (V₀ᵀ b) - σ^a K`. -/
noncomputable def modalBugKStepRhs (N r : ℕ) (a c ε : ℝ) (V₀ : Matrix (Fin N) (Fin r) ℝ)
    (σaVal psi Tx hx : ℝ) (K Kx : Fin r → ℝ) : Fin r → ℝ :=
  (-ε) • ((V₀ᵀ * fluxMatrix N * V₀) *ᵥ Kx) -
    (a * c * psi * Tx + ε ^ 2 * hx) • (V₀ᵀ *ᵥ momentCouplingVec N) - σaVal • K

/-- Definitional expansion of `modalBugKStepRhs`. -/
theorem modalBugKStepRhs_def (N r : ℕ) :
    modalBugKStepRhs N r = fun a c ε V₀ σaVal psi Tx hx K Kx ↦
      (-ε) • ((V₀ᵀ * fluxMatrix N * V₀) *ᵥ Kx) -
        (a * c * psi * Tx + ε ^ 2 * hx) • (V₀ᵀ *ᵥ momentCouplingVec N) - σaVal • K := (rfl)

/-- `@[simp]` evaluation of `modalBugKStepRhs`. -/
@[simp] theorem modalBugKStepRhs_apply (N r : ℕ) (a c ε : ℝ) (V₀ : Matrix (Fin N) (Fin r) ℝ)
    (σaVal psi Tx hx : ℝ) (K Kx : Fin r → ℝ) :
    modalBugKStepRhs N r a c ε V₀ σaVal psi Tx hx K Kx =
      (-ε) • ((V₀ᵀ * fluxMatrix N * V₀) *ᵥ Kx) -
        (a * c * psi * Tx + ε ^ 2 * hx) • (V₀ᵀ *ᵥ momentCouplingVec N) - σaVal • K := (rfl)

/-- **Continuous modal macro-micro BUG L-step right-hand side** (`main.tex:474`, `L519`):
`-ε Aᵀ L G_x - b (sourceProj)ᵀ - L G_σ` where `G_x = ⟨∂_x Xⁿ, X^{n,ᵀ}⟩_x`,
`sourceProj = ⟨a c Ψ ∂_x T + ε² ∂_x h, Xⁿ⟩_x`, and `G_σ = ⟨σ^a Xⁿ, X^{n,ᵀ}⟩_x`
(note: `L474` omits the `-L G_σ` absorption term restored in `L519`). -/
noncomputable def modalBugLStepRhs (N r : ℕ) (ε : ℝ) (L : Matrix (Fin N) (Fin r) ℝ)
    (Gx Gσ : Matrix (Fin r) (Fin r) ℝ) (sourceProj : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  (-ε) • ((fluxMatrix N)ᵀ * L * Gx) -
    Matrix.of (fun i j ↦ momentCouplingVec N i * sourceProj j) - L * Gσ

/-- Definitional expansion of `modalBugLStepRhs`. -/
theorem modalBugLStepRhs_def (N r : ℕ) :
    modalBugLStepRhs N r = fun ε L Gx Gσ sourceProj ↦
      (-ε) • ((fluxMatrix N)ᵀ * L * Gx) -
        Matrix.of (fun i j ↦ momentCouplingVec N i * sourceProj j) - L * Gσ := (rfl)

/-- `@[simp]` evaluation of `modalBugLStepRhs`. -/
@[simp] theorem modalBugLStepRhs_apply (N r : ℕ) (ε : ℝ) (L : Matrix (Fin N) (Fin r) ℝ)
    (Gx Gσ : Matrix (Fin r) (Fin r) ℝ) (sourceProj : Fin r → ℝ) :
    modalBugLStepRhs N r ε L Gx Gσ sourceProj =
      (-ε) • ((fluxMatrix N)ᵀ * L * Gx) -
        Matrix.of (fun i j ↦ momentCouplingVec N i * sourceProj j) - L * Gσ := (rfl)

/-- **Continuous modal macro-micro BUG S-step right-hand side** (`main.tex:481-482`):
`-ε G_x¹ S (V₁ᵀ A V₁) - sourceProj¹ (bᵀ V₁) - G_σ¹ S`. -/
noncomputable def modalBugSStepRhs (N r : ℕ) (ε : ℝ) (V₁ : Matrix (Fin N) (Fin r) ℝ)
    (Gx₁ Gσ₁ S : Matrix (Fin r) (Fin r) ℝ) (sourceProj₁ : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (-ε) • (Gx₁ * S * (V₁ᵀ * fluxMatrix N * V₁)) -
    Matrix.of (fun p q ↦ sourceProj₁ p * (V₁ᵀ *ᵥ momentCouplingVec N) q) - Gσ₁ * S

/-- Definitional expansion of `modalBugSStepRhs`. -/
theorem modalBugSStepRhs_def (N r : ℕ) :
    modalBugSStepRhs N r = fun ε V₁ Gx₁ Gσ₁ S sourceProj₁ ↦
      (-ε) • (Gx₁ * S * (V₁ᵀ * fluxMatrix N * V₁)) -
        Matrix.of (fun p q ↦ sourceProj₁ p * (V₁ᵀ *ᵥ momentCouplingVec N) q) - Gσ₁ * S := (rfl)

/-- `@[simp]` evaluation of `modalBugSStepRhs`. -/
@[simp] theorem modalBugSStepRhs_apply (N r : ℕ) (ε : ℝ) (V₁ : Matrix (Fin N) (Fin r) ℝ)
    (Gx₁ Gσ₁ S : Matrix (Fin r) (Fin r) ℝ) (sourceProj₁ : Fin r → ℝ) :
    modalBugSStepRhs N r ε V₁ Gx₁ Gσ₁ S sourceProj₁ =
      (-ε) • (Gx₁ * S * (V₁ᵀ * fluxMatrix N * V₁)) -
        Matrix.of (fun p q ↦ sourceProj₁ p * (V₁ᵀ *ᵥ momentCouplingVec N) q) - Gσ₁ * S := (rfl)

/-- **K-step Galerkin reduction** (`main.tex:466-468`): projecting the modal macro-micro
microscopic equation for `gv = V₀ *ᵥ K` onto `V₀` (`V₀ᵀ * V₀ = 1`) yields `modalBugKStepRhs`. -/
theorem modalBugKStep_of_orthonormalCols {N r : ℕ} (a c ε : ℝ) {V₀ : Matrix (Fin N) (Fin r) ℝ}
    (hV₀ : V₀.IsOrthonormalCols) (σaVal psi Tx hx : ℝ) (K Kx : Fin r → ℝ) :
    V₀ᵀ *ᵥ ((-ε) • (fluxMatrix N *ᵥ (V₀ *ᵥ Kx)) -
        (a * c * psi * Tx + ε ^ 2 * hx) • momentCouplingVec N - σaVal • (V₀ *ᵥ K)) =
      modalBugKStepRhs N r a c ε V₀ σaVal psi Tx hx K Kx := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.isOrthonormalCols_iff.mp hV₀, Matrix.one_mulVec, modalBugKStepRhs_apply,
    Matrix.mul_assoc]

/-- **Semi-discrete BUG K/L/S correspondence** (`main.tex:259-275`, `L466-485`):
for the semi-discrete modal MM operator `F(G) = -ε * (D * G * A) - s ⊗ b - diag(σa) * G`
associated to spatial difference matrix `D`, `fixedRankBugKStepRhs`, `fixedRankBugLStepRhs`, and
`fixedRankBugSStepRhs` recover the exact spatially discrete modal K-, L-, and S-step equations. -/
theorem fixedRankBug_modal_correspondence {Nx N r : ℕ} (ε : ℝ)
    (D : Matrix (Fin Nx) (Fin Nx) ℝ) (s σa : Fin Nx → ℝ)
    (X₀ X₁ : Matrix (Fin Nx) (Fin r) ℝ) {V₀ : Matrix (Fin N) (Fin r) ℝ}
    (hV₀ : V₀.IsOrthonormalCols) {V₁ : Matrix (Fin N) (Fin r) ℝ}
    (hV₁ : V₁.IsOrthonormalCols) (K : Matrix (Fin Nx) (Fin r) ℝ)
    (L : Matrix (Fin r) (Fin N) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    let F : Matrix (Fin Nx) (Fin N) ℝ → Matrix (Fin Nx) (Fin N) ℝ := fun G ↦
      (-ε) • (D * G * fluxMatrix N) -
        Matrix.of (fun i j ↦ s i * momentCouplingVec N j) - Matrix.diagonal σa * G
    fixedRankBugKStepRhs F V₀ K =
      (-ε) • (D * K * (V₀ᵀ * fluxMatrix N * V₀)) -
        Matrix.of (fun i q ↦ s i * (V₀ᵀ *ᵥ momentCouplingVec N) q) -
        Matrix.diagonal σa * K ∧
    (fixedRankBugLStepRhs F X₀ L)ᵀ =
      modalBugLStepRhs N r ε Lᵀ (X₀ᵀ * D * X₀)ᵀ (X₀ᵀ * Matrix.diagonal σa * X₀) (X₀ᵀ *ᵥ s) ∧
    fixedRankBugSStepRhs F X₁ V₁ S =
      modalBugSStepRhs N r ε V₁ (X₁ᵀ * D * X₁) (X₁ᵀ * Matrix.diagonal σa * X₁) S (X₁ᵀ *ᵥ s) := by
  intro F
  have houter : ∀ (U : Matrix (Fin Nx) (Fin r) ℝ) (W : Matrix (Fin N) (Fin r) ℝ),
      Uᵀ * (Matrix.of (fun i j ↦ s i * momentCouplingVec N j)) * W =
        Matrix.of (fun p q ↦ (Uᵀ *ᵥ s) p * (Wᵀ *ᵥ momentCouplingVec N) q) := by
    intro U W; ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    calc ∑ k : Fin N, (∑ i : Fin Nx, U i p * (s i * momentCouplingVec N k)) * W k q
        = ∑ k : Fin N, (∑ i : Fin Nx, U i p * s i) * (W k q * momentCouplingVec N k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin Nx, U i p * s i) * (∑ k : Fin N, W k q * momentCouplingVec N k) :=
          (Finset.mul_sum _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · ext i q
    have hK_src : ((Matrix.of (fun i j ↦ s i * momentCouplingVec N j)) * V₀) i q =
        s i * (V₀ᵀ *ᵥ momentCouplingVec N) q := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [fixedRankBugKStepRhs_apply, F, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.isOrthonormalCols_iff.mp hV₀, Matrix.mul_one]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hK_src]
  · ext j p
    have hL_src : (X₀ᵀ * (Matrix.of (fun i j ↦ s i * momentCouplingVec N j)))ᵀ j p =
        momentCouplingVec N j * (X₀ᵀ *ᵥ s) p := by
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hσ_symm : (X₀ᵀ * Matrix.diagonal σa * X₀)ᵀ = X₀ᵀ * Matrix.diagonal σa * X₀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    simp only [fixedRankBugLStepRhs_apply, modalBugLStepRhs_apply, F, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.transpose_sub, Matrix.transpose_smul]
    have ht1 : (X₀ᵀ * (D * (X₀ * L) * fluxMatrix N))ᵀ =
        (fluxMatrix N)ᵀ * Lᵀ * (X₀ᵀ * D * X₀)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have ht3 : (X₀ᵀ * (Matrix.diagonal σa * (X₀ * L)))ᵀ =
        Lᵀ * (X₀ᵀ * Matrix.diagonal σa * X₀) := by
      rw [← hσ_symm]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [ht1, ht3]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hL_src]
  · simp only [fixedRankBugSStepRhs_apply, modalBugSStepRhs_apply, F, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [houter X₁ V₁]
    simp only [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hV₁, Matrix.mul_one]

end DLRA

end Papers.arxiv_2402_16746
