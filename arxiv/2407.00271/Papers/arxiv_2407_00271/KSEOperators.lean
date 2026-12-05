module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Chen and Honghu Liu,
   "Minimum Reduced-Order Models via Causal Inference", arXiv:2407.00271 (v2),
   https://arxiv.org/abs/2407.00271v2.
   Original paper copyright (c) 2024 Nan Chen and Honghu Liu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear and Bilinear Operators and Fourier Eigenbasis of the 1D KSE

This module formalizes the differential operators, periodic conservation laws, and Fourier
eigenbasis of the one-dimensional periodic Kuramoto--Sivashinsky equation (KSE):

1. Physical parameter bundle `Dynamics.KSE.KSEParams` and benchmark chaotic regime
   `Dynamics.KSE.paperKSEParams` (`(ν, D, L, γ) = (8, 1, 20π, 1)`).
2. The linear fourth-order differential operator `Dynamics.KSE.kseLinearOp`, the quadratic
   advection bilinear operator `Dynamics.KSE.kseQuadB`, and its symmetrization
   `Dynamics.KSE.kseQuadBSym`.
3. Spatial-average conservation `Dynamics.KSE.kse_mean_zero_conserved` for `C^4` periodic profiles
   and quadratic kinetic energy conservation `Dynamics.KSE.kseQuadB_energy_conserved` for `C^1`
   periodic profiles.
4. Normalized `L²([0, L])` Fourier modes `Dynamics.KSE.kseMode`, eigenvalues
   `Dynamics.KSE.kseEigenvalue`, periodicity, smoothness, mean-zero property, orthonormality
   `Dynamics.KSE.kseMode_orthonormal`, eigenfunction equation `Dynamics.KSE.kseMode_eigenfunction`,
   and characterization of the six unstable wavenumbers (`n ∈ {1, 2, 3}`, `ℓ ∈ Fin 2`) and
   nonvanishing spectrum in the benchmark regime.

## Main declarations

- `Dynamics.KSE.KSEParams`, `Dynamics.KSE.paperKSEParams`.
- `Dynamics.KSE.kseLinearOp`, `Dynamics.KSE.kseQuadB`, `Dynamics.KSE.kseQuadBSym`.
- `Dynamics.KSE.kse_mean_zero_conserved`, `Dynamics.KSE.kseQuadB_energy_conserved`.
- `Dynamics.KSE.kseEigenvalue`, `Dynamics.KSE.kseMode`, `Dynamics.KSE.kseMode_periodic`,
  `Dynamics.KSE.contDiff_kseMode`, `Dynamics.KSE.kseMode_mean_zero`,
  `Dynamics.KSE.kseMode_orthonormal`, `Dynamics.KSE.kseMode_eigenfunction`,
  `Dynamics.KSE.kseEigenvalue_paperKSEParams_pos_iff`,
  `Dynamics.KSE.kseEigenvalue_paperKSEParams_ne_zero`.

## Source correspondence

Formalizes Section 3.1 (`Sec:KSE`, `Sec_Galerkin_eigen`, `Sec_numerical_setup`) of Nan Chen and
Honghu Liu, "Minimum Reduced-Order Models via Causal Inference", `arXiv:2407.00271v2`: equations
`Eq_KSE`, `Eq_meanzero`, `Eig_KSE`, `Modes_KSE`, and `Table_Regime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Dynamics.KSE

/-! ### Parameters, differential operators, and PDE conservation laws -/

/-- Positive physical parameters `(ν, D, L, γ)` for the 1D periodic Kuramoto--Sivashinsky
equation `∂_t u = -ν u_{xxxx} - D u_{xx} - γ u u_x` on `[0, L]`. -/
@[ext]
structure KSEParams where
  /-- Fourth-order hyper-diffusion coefficient `ν > 0`. -/
  ν : ℝ
  /-- Second-order anti-diffusion coefficient `D > 0`. -/
  D : ℝ
  /-- Spatial period length `L > 0`. -/
  L : ℝ
  /-- Nonlinear advection coupling coefficient `γ > 0`. -/
  γ : ℝ
  /-- Positivity of `ν`. -/
  hν : 0 < ν
  /-- Positivity of `D`. -/
  hD : 0 < D
  /-- Positivity of `L`. -/
  hL : 0 < L
  /-- Positivity of `γ`. -/
  hγ : 0 < γ

/-- Benchmark KSE parameter regime `(ν, D, L, γ) = (8, 1, 20π, 1)`. -/
noncomputable def paperKSEParams : KSEParams where
  ν := 8
  D := 1
  L := 20 * Real.pi
  γ := 1
  hν := by norm_num
  hD := by norm_num
  hL := by positivity
  hγ := by norm_num

@[simp, grind =]
theorem paperKSEParams_ν : paperKSEParams.ν = 8 := rfl

@[simp, grind =]
theorem paperKSEParams_D : paperKSEParams.D = 1 := rfl

@[simp, grind =]
theorem paperKSEParams_L : paperKSEParams.L = 20 * Real.pi := rfl

@[simp, grind =]
theorem paperKSEParams_γ : paperKSEParams.γ = 1 := rfl

/-- Linear differential operator `A u = -ν u_{xxxx} - D u_{xx}` of the 1D KSE. -/
noncomputable def kseLinearOp (p : KSEParams) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -p.ν * deriv^[4] u x - p.D * deriv^[2] u x

/-- Definitional unfolding of `kseLinearOp`. -/
theorem kseLinearOp_def (p : KSEParams) (u : ℝ → ℝ) (x : ℝ) :
    kseLinearOp p u x = -p.ν * deriv^[4] u x - p.D * deriv^[2] u x := rfl

/-- Quadratic advection bilinear operator `B(u, v) = -γ u v_x` of the 1D KSE. -/
noncomputable def kseQuadB (γ : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -γ * u x * deriv v x

/-- Definitional unfolding of `kseQuadB`. -/
theorem kseQuadB_def (γ : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    kseQuadB γ u v x = -γ * u x * deriv v x := rfl

/-- Symmetrized quadratic bilinear operator `B_sym(u, v) = (B(u, v) + B(v, u)) / 2`. -/
noncomputable def kseQuadBSym (γ : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (kseQuadB γ u v x + kseQuadB γ v u x) / 2

/-- Definitional unfolding of `kseQuadBSym`. -/
theorem kseQuadBSym_def (γ : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    kseQuadBSym γ u v x = (kseQuadB γ u v x + kseQuadB γ v u x) / 2 := rfl

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have h1 : deriv (fun y ↦ f (y + T)) x = deriv f (x + T) := by
    simpa using deriv_comp_add_const f T x
  rw [← h1]
  congr 1
  ext y
  exact hper y

private lemma periodic_iterate_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    ∀ k : ℕ, Function.Periodic (deriv^[k] f) T
  | 0 => hper
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact periodic_deriv (periodic_iterate_deriv hper k)

private lemma hasDerivAt_iterate_deriv {u : ℝ → ℝ} {n k : ℕ} (hu : ContDiff ℝ n u)
    (hk : k + 1 ≤ n) (x : ℝ) :
    HasDerivAt (deriv^[k] u) (deriv^[k + 1] u x) x := by
  rw [Function.iterate_succ_apply']
  have hcd : ContDiff ℝ (1 : ℕ) (deriv^[k] u) := by
    apply hu.of_le (by exact_mod_cast (by omega : 1 + k ≤ n)) |>.iterate_deriv' 1 k
  exact (hcd.differentiable (by decide) x).hasDerivAt

private lemma continuous_iterate_deriv {u : ℝ → ℝ} {n k : ℕ} (hu : ContDiff ℝ n u)
    (hk : k ≤ n) : Continuous (deriv^[k] u) := by
  have hcd : ContDiff ℝ (0 : ℕ) (deriv^[k] u) := by
    apply hu.of_le (by exact_mod_cast (by omega : 0 + k ≤ n)) |>.iterate_deriv' 0 k
  exact hcd.continuous

/-- Mean-zero conservation for the 1D periodic KSE: for any `L`-periodic `C^4` profile `u`,
the spatial integral of `A u + B(u, u)` over `[0, L]` vanishes identically. -/
theorem kse_mean_zero_conserved (p : KSEParams) {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u)
    (hper : Function.Periodic u p.L) :
    ∫ x in (0 : ℝ)..p.L, (kseLinearOp p u x + kseQuadB p.γ u u x) = 0 := by
  have hu4 : ContDiff ℝ (4 : ℕ) u := hu
  let F : ℝ → ℝ := fun x ↦ -p.ν * deriv^[3] u x - p.D * deriv u x - p.γ / 2 * (u x) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) p.L,
      HasDerivAt F (kseLinearOp p u x + kseQuadB p.γ u u x) x := by
    intro x _
    have h3 : HasDerivAt (deriv^[3] u) (deriv^[4] u x) x :=
      hasDerivAt_iterate_deriv hu4 (by omega) x
    have h1 : HasDerivAt (deriv u) (deriv^[2] u x) x := by
      simpa using hasDerivAt_iterate_deriv hu4 (k := 1) (by omega) x
    have h0 : HasDerivAt u (deriv u x) x := by
      simpa using hasDerivAt_iterate_deriv hu4 (k := 0) (by omega) x
    have hsq : HasDerivAt (fun y ↦ (u y) ^ 2) (2 * u x * deriv u x) x := by
      convert h0.pow 2 using 1
      ring
    have hF := ((h3.const_mul (-p.ν)).sub (h1.const_mul p.D)).sub (hsq.const_mul (p.γ / 2))
    convert hF using 1
    simp only [kseLinearOp_def, kseQuadB_def]
    ring
  have hcont : Continuous (fun x ↦ kseLinearOp p u x + kseQuadB p.γ u u x) := by
    have hc4 : Continuous (deriv^[4] u) := continuous_iterate_deriv hu4 (by omega)
    have hc2 : Continuous (deriv^[2] u) := continuous_iterate_deriv hu4 (by omega)
    have hc1 : Continuous (deriv u) := by
      simpa using continuous_iterate_deriv hu4 (k := 1) (by omega)
    have hc0 : Continuous u := hu.continuous
    simp only [kseLinearOp_def, kseQuadB_def]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hp3 : deriv^[3] u p.L = deriv^[3] u 0 := by
    simpa using periodic_iterate_deriv hper 3 0
  have hp1 : deriv u p.L = deriv u 0 := by
    simpa using periodic_deriv hper 0
  have hp0 : u p.L = u 0 := by
    simpa using hper 0
  dsimp only [F]
  rw [hp3, hp1, hp0]
  ring

/-- Quadratic kinetic energy conservation for the 1D periodic KSE nonlinearity: for any
`L`-periodic `C^1` profile `u`, the `L²([0, L])` inner product `⟨B(u, u), u⟩` vanishes. -/
theorem kseQuadB_energy_conserved (p : KSEParams) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hper : Function.Periodic u p.L) :
    ∫ x in (0 : ℝ)..p.L, kseQuadB p.γ u u x * u x = 0 := by
  have hu1 : ContDiff ℝ (1 : ℕ) u := hu
  let G : ℝ → ℝ := fun x ↦ -(p.γ / 3) * (u x) ^ 3
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) p.L, HasDerivAt G (kseQuadB p.γ u u x * u x) x := by
    intro x _
    have h0 : HasDerivAt u (deriv u x) x := (hu.differentiable (by decide) x).hasDerivAt
    have hcube : HasDerivAt (fun y ↦ (u y) ^ 3) (3 * (u x) ^ 2 * deriv u x) x :=
      h0.fun_pow 3
    convert hcube.const_mul (-(p.γ / 3)) using 1
    simp only [kseQuadB_def]
    ring
  have hcont : Continuous (fun x ↦ kseQuadB p.γ u u x * u x) := by
    have hc0 : Continuous u := hu.continuous
    have hc1 : Continuous (deriv u) := by
      simpa using continuous_iterate_deriv hu1 (k := 1) le_rfl
    simp only [kseQuadB_def]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hp0 : u p.L = u 0 := by simpa using hper 0
  dsimp only [G]
  rw [hp0]
  ring

/-! ### Fourier eigenbasis and spectrum -/

/-- Eigenvalue `β_n = -16 ν π⁴ n⁴ / L⁴ + 4 D π² n² / L²` of `A` on wavenumber `n`. -/
noncomputable def kseEigenvalue (p : KSEParams) (n : ℕ) : ℝ :=
  -(16 * p.ν * Real.pi ^ 4 * (n : ℝ) ^ 4) / p.L ^ 4 +
    4 * p.D * Real.pi ^ 2 * (n : ℝ) ^ 2 / p.L ^ 2

/-- Definitional unfolding of `kseEigenvalue`. -/
theorem kseEigenvalue_def (p : KSEParams) (n : ℕ) :
    kseEigenvalue p n =
      -(16 * p.ν * Real.pi ^ 4 * (n : ℝ) ^ 4) / p.L ^ 4 +
        4 * p.D * Real.pi ^ 2 * (n : ℝ) ^ 2 / p.L ^ 2 := rfl

/-- Normalized `L²([0, L])` Fourier basis mode `e_n^ℓ(x)`: cosine for `ℓ = 0`, sine for `ℓ = 1`. -/
noncomputable def kseMode (L : ℝ) (n : ℕ) (ℓ : Fin 2) (x : ℝ) : ℝ :=
  if ℓ = 0 then Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L)
  else Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L)

/-- Definitional unfolding of `kseMode`. -/
theorem kseMode_def (L : ℝ) (n : ℕ) (ℓ : Fin 2) (x : ℝ) :
    kseMode L n ℓ x =
      if ℓ = 0 then Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L)
      else Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L) := rfl

@[simp, grind =]
theorem kseMode_zero_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    kseMode L n 0 x = Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L) := by
  simp [kseMode_def]

@[simp, grind =]
theorem kseMode_one_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    kseMode L n 1 x = Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L) := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [kseMode_def, h]

/-- Every Fourier mode `e_n^ℓ` is `L`-periodic for `L ≠ 0`. -/
theorem kseMode_periodic {L : ℝ} (hL : L ≠ 0) (n : ℕ) (ℓ : Fin 2) :
    Function.Periodic (kseMode L n ℓ) L := by
  intro x
  have harg : 2 * Real.pi * n * (x + L) / L = 2 * Real.pi * n * x / L + n * (2 * Real.pi) := by
    field_simp
  simp only [kseMode_def]
  split_ifs
  · rw [harg, Real.cos_add_nat_mul_two_pi]
  · rw [harg, Real.sin_add_nat_mul_two_pi]

/-- Every Fourier mode `e_n^ℓ` is smooth (`C^∞`). -/
theorem contDiff_kseMode (L : ℝ) (n : ℕ) (ℓ : Fin 2) :
    ContDiff ℝ ⊤ (kseMode L n ℓ) := by
  unfold kseMode
  split_ifs <;> fun_prop

/-- Integral of `cos(2 π k x / L)` over `[0, L]` for integer wavenumber `k : ℤ`. -/
theorem integral_cos_two_pi_int {L : ℝ} (hL : L ≠ 0) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * (k : ℝ) * x / L) = if k = 0 then L else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    set ω : ℝ := 2 * Real.pi * (k : ℝ) / L
    have hω : ω ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hk)) hL
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun y ↦ Real.sin (ω * y) / ω)
          (Real.cos (2 * Real.pi * (k : ℝ) * x / L)) x := by
      intro x _
      have h1 : HasDerivAt (fun y ↦ ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have h2 := ((Real.hasDerivAt_sin (ω * x)).comp x h1).div_const ω
      have hfun : (fun y ↦ Real.sin (ω * y) / ω) = (fun x ↦ (Real.sin ∘ (ω * ·)) x / ω) := rfl
      rw [hfun]
      convert h2 using 1
      have harg : ω * x = 2 * Real.pi * (k : ℝ) * x / L := by simp only [ω]; ring
      rw [harg, mul_div_cancel_right₀ _ hω]
    have hcont : Continuous (fun x ↦ Real.cos (2 * Real.pi * (k : ℝ) * x / L)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hωL : ω * L = (2 * k : ℤ) * Real.pi := by
      simp only [ω]
      push_cast
      field_simp
    rw [hωL, Real.sin_int_mul_pi, mul_zero, Real.sin_zero]
    ring

/-- Integral of `sin(2 π k x / L)` over `[0, L]` vanishes for every integer wavenumber `k : ℤ`. -/
theorem integral_sin_two_pi_int {L : ℝ} (hL : L ≠ 0) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.sin (2 * Real.pi * (k : ℝ) * x / L) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · set ω : ℝ := 2 * Real.pi * (k : ℝ) / L
    have hω : ω ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hk)) hL
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun y ↦ -Real.cos (ω * y) / ω)
          (Real.sin (2 * Real.pi * (k : ℝ) * x / L)) x := by
      intro x _
      have h1 : HasDerivAt (fun y ↦ ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have h2 := (((Real.hasDerivAt_cos (ω * x)).comp x h1).neg).div_const ω
      have hfun : (fun y ↦ -Real.cos (ω * y) / ω) = (fun x ↦ -(Real.cos ∘ (ω * ·)) x / ω) := rfl
      rw [hfun]
      convert h2 using 1
      have harg : ω * x = 2 * Real.pi * (k : ℝ) * x / L := by simp only [ω]; ring
      rw [harg, neg_mul, neg_neg, mul_div_cancel_right₀ _ hω]
    have hcont : Continuous (fun x ↦ Real.sin (2 * Real.pi * (k : ℝ) * x / L)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hωL : ω * L = 0 + k * (2 * Real.pi) := by
      simp only [ω]
      field_simp
      ring
    rw [hωL, Real.cos_add_int_mul_two_pi, mul_zero]
    ring

/-- Every non-constant Fourier mode `e_n^ℓ` (`n ≠ 0`) has zero mean on `[0, L]`. -/
theorem kseMode_mean_zero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : n ≠ 0) (ℓ : Fin 2) :
    ∫ x in (0 : ℝ)..L, kseMode L n ℓ x = 0 := by
  have hL0 : L ≠ 0 := hL.ne'
  unfold kseMode
  split_ifs
  · rw [intervalIntegral.integral_const_mul]
    have h := integral_cos_two_pi_int hL0 (n : ℤ)
    have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
    simp only [Int.cast_natCast, hn', ↓reduceIte] at h
    rw [h, mul_zero]
  · rw [intervalIntegral.integral_const_mul]
    have h := integral_sin_two_pi_int hL0 (n : ℤ)
    simp only [Int.cast_natCast] at h
    rw [h, mul_zero]

/-- Orthonormality of the Fourier modes `{e_n^ℓ : n ≥ 1, ℓ ∈ Fin 2}` in `L²([0, L])`
(holds for every `m : ℕ` whenever `n ≠ 0`). -/
theorem kseMode_orthonormal {L : ℝ} (hL : 0 < L) {m n : ℕ} (hn : n ≠ 0)
    (ℓ₁ ℓ₂ : Fin 2) :
    ∫ x in (0 : ℝ)..L, kseMode L m ℓ₁ x * kseMode L n ℓ₂ x =
      if m = n ∧ ℓ₁ = ℓ₂ then 1 else 0 := by
  have hL0 : L ≠ 0 := hL.ne'
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
    Real.mul_self_sqrt (by positivity)
  have hadd_ne : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  have hsub_iff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  fin_cases ℓ₁ <;> fin_cases ℓ₂
  · -- (0, 0)
    change ∫ x in (0 : ℝ)..L, kseMode L m 0 x * kseMode L n 0 x =
      if m = n ∧ (0 : Fin 2) = 0 then 1 else 0
    simp only [kseMode_zero_apply, and_true]
    have hrew : (fun x ↦ Real.sqrt (2 / L) * Real.cos (2 * Real.pi * m * x / L) *
        (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L))) =
        fun x ↦ (1 / L) * (Real.cos (2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L) +
          Real.cos (2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L)) := by
      ext x
      have h1 : 2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L =
          2 * Real.pi * m * x / L - 2 * Real.pi * n * x / L := by push_cast; ring
      have h2 : 2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L =
          2 * Real.pi * m * x / L + 2 * Real.pi * n * x / L := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      calc Real.sqrt (2 / L) * Real.cos (2 * Real.pi * m * x / L) *
            (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
              (Real.cos (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * n * x / L)) := by ring
        _ = (2 / L) * (Real.cos (2 * Real.pi * m * x / L) *
              Real.cos (2 * Real.pi * n * x / L)) := by rw [hsq]
        _ = _ := by ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      integral_cos_two_pi_int hL0, integral_cos_two_pi_int hL0]
    simp only [hadd_ne, ↓reduceIte, add_zero, hsub_iff]
    split_ifs
    · field_simp
    · ring
  · -- (0, 1)
    change ∫ x in (0 : ℝ)..L, kseMode L m 0 x * kseMode L n 1 x =
      if m = n ∧ (0 : Fin 2) = 1 then 1 else 0
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [kseMode_zero_apply, kseMode_one_apply, h01, and_false, ↓reduceIte]
    have hrew : (fun x ↦ Real.sqrt (2 / L) * Real.cos (2 * Real.pi * m * x / L) *
        (Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L))) =
        fun x ↦ (1 / L) * (Real.sin (2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L) -
          Real.sin (2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L)) := by
      ext x
      have h1 : 2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L =
          2 * Real.pi * m * x / L - 2 * Real.pi * n * x / L := by push_cast; ring
      have h2 : 2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L =
          2 * Real.pi * m * x / L + 2 * Real.pi * n * x / L := by push_cast; ring
      rw [h1, h2, Real.sin_sub, Real.sin_add]
      calc Real.sqrt (2 / L) * Real.cos (2 * Real.pi * m * x / L) *
            (Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
              (Real.cos (2 * Real.pi * m * x / L) * Real.sin (2 * Real.pi * n * x / L)) := by ring
        _ = (2 / L) * (Real.cos (2 * Real.pi * m * x / L) *
              Real.sin (2 * Real.pi * n * x / L)) := by rw [hsq]
        _ = _ := by ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      integral_sin_two_pi_int hL0, integral_sin_two_pi_int hL0]
    ring
  · -- (1, 0)
    change ∫ x in (0 : ℝ)..L, kseMode L m 1 x * kseMode L n 0 x =
      if m = n ∧ (1 : Fin 2) = 0 then 1 else 0
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [kseMode_zero_apply, kseMode_one_apply, h10, and_false, ↓reduceIte]
    have hrew : (fun x ↦ Real.sqrt (2 / L) * Real.sin (2 * Real.pi * m * x / L) *
        (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L))) =
        fun x ↦ (1 / L) * (Real.sin (2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L) +
          Real.sin (2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L)) := by
      ext x
      have h1 : 2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L =
          2 * Real.pi * m * x / L - 2 * Real.pi * n * x / L := by push_cast; ring
      have h2 : 2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L =
          2 * Real.pi * m * x / L + 2 * Real.pi * n * x / L := by push_cast; ring
      rw [h1, h2, Real.sin_sub, Real.sin_add]
      calc Real.sqrt (2 / L) * Real.sin (2 * Real.pi * m * x / L) *
            (Real.sqrt (2 / L) * Real.cos (2 * Real.pi * n * x / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
              (Real.sin (2 * Real.pi * m * x / L) * Real.cos (2 * Real.pi * n * x / L)) := by ring
        _ = (2 / L) * (Real.sin (2 * Real.pi * m * x / L) *
              Real.cos (2 * Real.pi * n * x / L)) := by rw [hsq]
        _ = _ := by ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      integral_sin_two_pi_int hL0, integral_sin_two_pi_int hL0]
    ring
  · -- (1, 1)
    change ∫ x in (0 : ℝ)..L, kseMode L m 1 x * kseMode L n 1 x =
      if m = n ∧ (1 : Fin 2) = 1 then 1 else 0
    simp only [kseMode_one_apply, and_true]
    have hrew : (fun x ↦ Real.sqrt (2 / L) * Real.sin (2 * Real.pi * m * x / L) *
        (Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L))) =
        fun x ↦ (1 / L) * (Real.cos (2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L) -
          Real.cos (2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L)) := by
      ext x
      have h1 : 2 * Real.pi * ((m : ℤ) - n : ℤ) * x / L =
          2 * Real.pi * m * x / L - 2 * Real.pi * n * x / L := by push_cast; ring
      have h2 : 2 * Real.pi * ((m : ℤ) + n : ℤ) * x / L =
          2 * Real.pi * m * x / L + 2 * Real.pi * n * x / L := by push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      calc Real.sqrt (2 / L) * Real.sin (2 * Real.pi * m * x / L) *
            (Real.sqrt (2 / L) * Real.sin (2 * Real.pi * n * x / L))
          = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
              (Real.sin (2 * Real.pi * m * x / L) * Real.sin (2 * Real.pi * n * x / L)) := by ring
        _ = (2 / L) * (Real.sin (2 * Real.pi * m * x / L) *
              Real.sin (2 * Real.pi * n * x / L)) := by rw [hsq]
        _ = _ := by ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      integral_cos_two_pi_int hL0, integral_cos_two_pi_int hL0]
    simp only [hadd_ne, ↓reduceIte, sub_zero, hsub_iff]
    split_ifs
    · field_simp
    · ring

private lemma hasDerivAt_kseMode_zero (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (kseMode L n 0) (-(2 * Real.pi * n / L) * kseMode L n 1 x) x := by
  have h1 : HasDerivAt (fun y ↦ 2 * Real.pi * n * y / L) (2 * Real.pi * n / L) x := by
    have h := ((hasDerivAt_id x).const_mul (2 * Real.pi * n)).div_const L
    simpa [mul_div_assoc] using h
  have h2 := ((Real.hasDerivAt_cos _).comp x h1).const_mul (Real.sqrt (2 / L))
  have hfun : kseMode L n 0 =
      fun y ↦ Real.sqrt (2 / L) * (Real.cos ∘ fun z ↦ 2 * Real.pi * n * z / L) y := by
    ext y; exact kseMode_zero_apply L n y
  rw [hfun]
  convert h2 using 1
  rw [kseMode_one_apply]
  ring

private lemma hasDerivAt_kseMode_one (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (kseMode L n 1) ((2 * Real.pi * n / L) * kseMode L n 0 x) x := by
  have h1 : HasDerivAt (fun y ↦ 2 * Real.pi * n * y / L) (2 * Real.pi * n / L) x := by
    have h := ((hasDerivAt_id x).const_mul (2 * Real.pi * n)).div_const L
    simpa [mul_div_assoc] using h
  have h2 := ((Real.hasDerivAt_sin _).comp x h1).const_mul (Real.sqrt (2 / L))
  have hfun : kseMode L n 1 =
      fun y ↦ Real.sqrt (2 / L) * (Real.sin ∘ fun z ↦ 2 * Real.pi * n * z / L) y := by
    ext y; exact kseMode_one_apply L n y
  rw [hfun]
  convert h2 using 1
  rw [kseMode_zero_apply]
  ring

/-- Spatial derivative of the cosine mode `e_n^0`. -/
theorem deriv_kseMode_zero (L : ℝ) (n : ℕ) :
    deriv (kseMode L n 0) = fun x ↦ -(2 * Real.pi * n / L) * kseMode L n 1 x :=
  funext fun x ↦ (hasDerivAt_kseMode_zero L n x).deriv

/-- Spatial derivative of the sine mode `e_n^1`. -/
theorem deriv_kseMode_one (L : ℝ) (n : ℕ) :
    deriv (kseMode L n 1) = fun x ↦ (2 * Real.pi * n / L) * kseMode L n 0 x :=
  funext fun x ↦ (hasDerivAt_kseMode_one L n x).deriv

private lemma deriv_iterate2_kseMode (L : ℝ) (n : ℕ) (ℓ : Fin 2) :
    deriv^[2] (kseMode L n ℓ) = fun x ↦ -((2 * Real.pi * n / L) ^ 2) * kseMode L n ℓ x := by
  fin_cases ℓ
  · ext x
    change deriv (deriv (kseMode L n 0)) x = -((2 * Real.pi * n / L) ^ 2) * kseMode L n 0 x
    rw [deriv_kseMode_zero, deriv_const_mul _ ((hasDerivAt_kseMode_one L n x).differentiableAt),
      (hasDerivAt_kseMode_one L n x).deriv]
    ring
  · ext x
    change deriv (deriv (kseMode L n 1)) x = -((2 * Real.pi * n / L) ^ 2) * kseMode L n 1 x
    rw [deriv_kseMode_one, deriv_const_mul _ ((hasDerivAt_kseMode_zero L n x).differentiableAt),
      (hasDerivAt_kseMode_zero L n x).deriv]
    ring

private lemma deriv_iterate4_kseMode (L : ℝ) (n : ℕ) (ℓ : Fin 2) :
    deriv^[4] (kseMode L n ℓ) = fun x ↦ ((2 * Real.pi * n / L) ^ 4) * kseMode L n ℓ x := by
  have h4 : deriv^[4] (kseMode L n ℓ) = deriv^[2] (deriv^[2] (kseMode L n ℓ)) := by
    rw [← Function.iterate_add_apply]
  rw [h4, deriv_iterate2_kseMode]
  ext x
  have hcd : Differentiable ℝ (kseMode L n ℓ) :=
    (contDiff_kseMode L n ℓ).differentiable (by simp)
  have hcd1 : Differentiable ℝ (deriv (kseMode L n ℓ)) :=
    ((contDiff_kseMode L n ℓ).of_le le_top |>.iterate_deriv' 1 1).differentiable (by decide)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hd1 : deriv (fun y ↦ -((2 * Real.pi * n / L) ^ 2) * kseMode L n ℓ y) =
      fun y ↦ -((2 * Real.pi * n / L) ^ 2) * deriv (kseMode L n ℓ) y := by
    ext y
    exact deriv_const_mul _ (hcd y)
  rw [hd1, deriv_const_mul _ (hcd1 x)]
  have h2x : deriv (deriv (kseMode L n ℓ)) x =
      -((2 * Real.pi * n / L) ^ 2) * kseMode L n ℓ x := by
    simpa [Function.iterate_succ] using congr_fun (deriv_iterate2_kseMode L n ℓ) x
  rw [h2x]
  ring

/-- Each Fourier mode `e_n^ℓ` is an eigenfunction of `A` with eigenvalue `β_n`. -/
theorem kseMode_eigenfunction (p : KSEParams) (n : ℕ) (ℓ : Fin 2) (x : ℝ) :
    kseLinearOp p (kseMode p.L n ℓ) x = kseEigenvalue p n * kseMode p.L n ℓ x := by
  rw [kseLinearOp_def, kseEigenvalue_def, deriv_iterate4_kseMode, deriv_iterate2_kseMode]
  ring

private lemma kseEigenvalue_paperKSEParams (n : ℕ) :
    kseEigenvalue paperKSEParams n =
      ((n : ℝ) ^ 2 / 10000) * (100 - 8 * (n : ℝ) ^ 2) := by
  simp only [kseEigenvalue_def, paperKSEParams_ν, paperKSEParams_D, paperKSEParams_L]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- In the benchmark regime `(ν, D, L, γ) = (8, 1, 20π, 1)`, the positive eigenvalues occur
precisely for `n ∈ {1, 2, 3}` (giving six unstable eigendirections `(n, ℓ)`). -/
theorem kseEigenvalue_paperKSEParams_pos_iff {n : ℕ} (hn : 1 ≤ n) :
    0 < kseEigenvalue paperKSEParams n ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
  rw [kseEigenvalue_paperKSEParams]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 10000 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [mul_pos_iff_of_pos_left hn_pos]
  constructor
  · intro h
    have hlt : 8 * n ^ 2 < 100 := by
      have : (8 * (n : ℝ) ^ 2) < 100 := by linarith
      exact_mod_cast this
    have hn4 : n < 4 := by nlinarith
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- In the benchmark regime `(ν, D, L, γ) = (8, 1, 20π, 1)`, every non-constant wavenumber
`n ≥ 1` has nonzero eigenvalue `β_n ≠ 0`. -/
theorem kseEigenvalue_paperKSEParams_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    kseEigenvalue paperKSEParams n ≠ 0 := by
  rw [kseEigenvalue_paperKSEParams]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 10000 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  refine mul_ne_zero hn_pos.ne' ?_
  intro h
  have h1 : (8 * n ^ 2 : ℕ) = 100 := by
    have : (8 * (n : ℝ) ^ 2) = 100 := by linarith
    exact_mod_cast this
  omega

end Dynamics.KSE

end
