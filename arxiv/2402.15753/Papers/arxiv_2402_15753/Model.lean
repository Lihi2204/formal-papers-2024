module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci, Glen
   Wheeler, Valentina-Mira Wheeler, "A simple but effective bushfire model: analysis and
   real-time simulations", arXiv:2402.15753 (v2), https://arxiv.org/abs/2402.15753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bushfire PDE Model, Fuel Memory, and Analytical Properties

Formalization of Section 1 of Serena Dipierro, Enrico Valdinoci, Glen Wheeler, and
Valentina-Mira Wheeler, *A simple but effective bushfire model: analysis and real-time
simulations* (`arXiv:2402.15753v2`), defining the nonlocal advection-reaction-diffusion PDE,
the burned-fuel memory ignition threshold, the zero-wind pyrogenic flow simplification, and the
pointwise heat-equation supersolution inequality.

## Main declarations
- `Papers.arxiv_2402_15753.posPart_eq_max_zero`,
  `Papers.arxiv_2402_15753.negPart_eq_max_zero_neg`: equivalence between Mathlib's `a⁺`, `a⁻`
  and `max 0 a`, `max 0 (-a)`.
- `Papers.arxiv_2402_15753.ignitionExcess`, `Papers.arxiv_2402_15753.combustionTerm`,
  `Papers.arxiv_2402_15753.pyrogenicWind`, `Papers.arxiv_2402_15753.windConvectionTerm`,
  `Papers.arxiv_2402_15753.IsBushfireSolutionAt`, `Papers.arxiv_2402_15753.IsBushfireSolution`:
  the scalar bushfire evolution equation.
- `Papers.arxiv_2402_15753.burnedFuel`, `Papers.arxiv_2402_15753.memoryIgnitionTemp`,
  `Papers.arxiv_2402_15753.combustionTerm_memoryIgnitionTemp_eq_zero_of_all_ge`: burned fuel
  accumulation, effective ignition threshold, and extinction of combustion above the fuel capacity.
- `Papers.arxiv_2402_15753.windConvectionTerm_zero_wind`,
  `Papers.arxiv_2402_15753.windConvectionTerm_zero_wind_eq_zero_of_nonpos`: zero-wind pyrogenic
  convection reduction.
- `Papers.arxiv_2402_15753.IsBushfireSolutionAt.sub_laplacian_nonneg`: every solution of the
  bushfire equation is a pointwise supersolution of the heat equation.

## Source correspondence
- `paper1b.tex` (`arXiv:2402.15753v2`, Section 1):
  - `\label{ponep}`: `posPart_eq_max_zero`, `negPart_eq_max_zero_neg`.
  - `\label{MAIN:EQ}`: `ignitionExcess`, `combustionTerm`, `pyrogenicWind`, `windConvectionTerm`,
    `IsBushfireSolutionAt`, `IsBushfireSolution`.
  - `\label{TE:d1}`, `\label{TE:d2}`: `burnedFuel`, `memoryIgnitionTemp`,
    `memoryIgnitionTemp_eq_tan`, `memoryIgnitionTemp_eq_top_of_ge`,
    `ignitionExcess_memoryIgnitionTemp_eq_zero_of_ge`,
    `combustionTerm_memoryIgnitionTemp_eq_zero_of_all_ge`.
  - Section 1, Footnote 1: `windConvectionTerm_zero_wind`, `windConvectionTerm_zero_wind_div`,
    `windConvectionTerm_zero_wind_eq_zero_of_nonpos`.
  - Section 1, heat supersolution remark: `IsBushfireSolutionAt.sub_laplacian_nonneg`.

## Formalization Notes
None for Section 1 (see `README.md#formalization-notes` for the missing `1 / |\nabla u|`
factor in the wind term of `\eqref{KS-ev}` in Section 3).
-/

public section

open InnerProductSpace Laplacian MeasureTheory intervalIntegral
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2402_15753

/-! ### Positive and negative parts -/

/-- Mathlib's positive part `a⁺ = a ⊔ 0` agrees with `max 0 a`. -/
theorem posPart_eq_max_zero (a : ℝ) : a⁺ = max 0 a := max_comm a 0

/-- Mathlib's negative part `a⁻ = (-a) ⊔ 0` agrees with `max 0 (-a)`. -/
theorem negPart_eq_max_zero_neg (a : ℝ) : a⁻ = max 0 (-a) := max_comm (-a) 0

/-! ### Bushfire evolution equation -/

/-- Excess `(r - θ)⁺` of temperature `r : ℝ` above an effective ignition threshold
`θ : WithTop ℝ`, evaluating to `0` when the fuel is extinguished (`θ = ⊤`). -/
@[expose] def ignitionExcess (r : ℝ) (θ : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe 0 (fun θ₀ : ℝ ↦ (r - θ₀)⁺) θ

/-- Unfolding identity for `ignitionExcess`. -/
theorem ignitionExcess_def (r : ℝ) (θ : WithTop ℝ) :
    ignitionExcess r θ = WithTop.recTopCoe 0 (fun θ₀ : ℝ ↦ (r - θ₀)⁺) θ := rfl

/-- At a finite effective ignition temperature `(θ₀ : WithTop ℝ)`, `ignitionExcess` equals
`(r - θ₀)⁺`. -/
@[simp, grind =]
theorem ignitionExcess_coe (r θ₀ : ℝ) :
    ignitionExcess r (θ₀ : WithTop ℝ) = (r - θ₀)⁺ := rfl

/-- At an extinguished effective ignition temperature `⊤`, `ignitionExcess` vanishes. -/
@[simp, grind =]
theorem ignitionExcess_top (r : ℝ) :
    ignitionExcess r ⊤ = 0 := rfl

/-- `ignitionExcess` is always nonnegative. -/
theorem ignitionExcess_nonneg (r : ℝ) (θ : WithTop ℝ) :
    0 ≤ ignitionExcess r θ := by
  cases θ with
  | top => simp
  | coe θ₀ => exact posPart_nonneg _

section EquationTerms

variable {n : ℕ}

/-- Nonlocal combustion integral `∫ y, (u y t - Θ y t)₊ * K x y` in the bushfire PDE. -/
@[expose] noncomputable def combustionTerm
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), ignitionExcess (u y t) (Θ y t) * K x y

/-- Unfolding identity for `combustionTerm`. -/
theorem combustionTerm_def
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    combustionTerm u Θ K x t =
      ∫ y : EuclideanSpace ℝ (Fin n), ignitionExcess (u y t) (Θ y t) * K x y := rfl

/-- Pyrogenic convective wind vector `(β(u(x,t)) / ‖∇ u(x,t)‖^α) • ∇ u(x,t)`. -/
@[expose] noncomputable def pyrogenicWind
    (β : ℝ → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (β (u x t) / ‖∇ (fun z ↦ u z t) x‖ ^ α) • ∇ (fun z ↦ u z t) x

/-- Unfolding identity for `pyrogenicWind`. -/
theorem pyrogenicWind_def
    (β : ℝ → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pyrogenicWind β α u x t =
      (β (u x t) / ‖∇ (fun z ↦ u z t) x‖ ^ α) • ∇ (fun z ↦ u z t) x := rfl

/-- Combined environmental wind and pyrogenic convection term
`⟪ω(x,t) - pyrogenicWind β α u x t, ∇ u(x,t)⟫⁻`. -/
@[expose] noncomputable def windConvectionTerm
    (ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (⟪ω x t - pyrogenicWind β α u x t, ∇ (fun z ↦ u z t) x⟫_ℝ)⁻

/-- Unfolding identity for `windConvectionTerm`. -/
theorem windConvectionTerm_def
    (ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    windConvectionTerm ω β α u x t =
      (⟪ω x t - pyrogenicWind β α u x t, ∇ (fun z ↦ u z t) x⟫_ℝ)⁻ := rfl

/-- Pointwise satisfaction at `(x, t)` of the bushfire partial differential equation
`∂_t u = c Δ u + combustionTerm u Θ K + windConvectionTerm ω β α u`. -/
@[expose] def IsBushfireSolutionAt
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t =
    c x t * Δ (fun z ↦ u z t) x +
      combustionTerm u Θ K x t +
      windConvectionTerm ω β α u x t

/-- Unfolding identity for `IsBushfireSolutionAt`. -/
theorem isBushfireSolutionAt_iff
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    IsBushfireSolutionAt u c Θ K ω β α x t ↔
      deriv (fun s ↦ u x s) t =
        c x t * Δ (fun z ↦ u z t) x +
          combustionTerm u Θ K x t +
          windConvectionTerm ω β α u x t := Iff.rfl

/-- Satisfaction of the bushfire PDE on a space-time set `S`. -/
@[expose] def IsBushfireSolution
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (β : ℝ → ℝ) (α : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)) : Prop :=
  ∀ p ∈ S, IsBushfireSolutionAt u c Θ K ω β α p.1 p.2

/-- Unfolding identity for `IsBushfireSolution`. -/
theorem isBushfireSolution_iff
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} :
    IsBushfireSolution u c Θ K ω β α S ↔
      ∀ p ∈ S, IsBushfireSolutionAt u c Θ K ω β α p.1 p.2 := Iff.rfl

end EquationTerms

/-! ### Burned fuel and memory-dependent effective ignition temperature -/

section FuelMemory

variable {n : ℕ}

/-- Cumulative amount of burned fuel `B(x, t) = ∫ τ in 0..t, (u(x, τ) - θBar(x))₊` above the
constitutional ignition temperature `θBar(x)`. -/
@[expose] noncomputable def burnedFuel
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (θBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (u x τ - θBar x)⁺

/-- Unfolding identity for `burnedFuel`. -/
theorem burnedFuel_def
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (θBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    burnedFuel u θBar x t = ∫ τ in (0 : ℝ)..t, (u x τ - θBar x)⁺ := rfl

/-- Cumulative burned fuel is nonnegative for `0 ≤ t`. -/
theorem burnedFuel_nonneg
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ burnedFuel u θBar x t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ posPart_nonneg _

/-- Cumulative burned fuel is monotone nondecreasing in time for `0 ≤ t₁ ≤ t₂`. -/
theorem burnedFuel_mono
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hint : IntervalIntegrable (fun τ ↦ (u x τ - θBar x)⁺) volume 0 t₂) :
    burnedFuel u θBar x t₁ ≤ burnedFuel u θBar x t₂ := by
  have h1 : IntervalIntegrable (fun τ ↦ (u x τ - θBar x)⁺) volume 0 t₁ :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht₁ ht₁₂))
  have h2 : IntervalIntegrable (fun τ ↦ (u x τ - θBar x)⁺) volume t₁ t₂ :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht₁ ht₁₂))
  rw [burnedFuel_def, burnedFuel_def, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  linarith [intervalIntegral.integral_nonneg (μ := volume) ht₁₂ (f := fun τ ↦ (u x τ - θBar x)⁺)
    fun _ _ ↦ posPart_nonneg _]

/-- Effective ignition temperature `Θ(x, t)` with fuel memory capacity `F(x, t)`: equals
`tan (π * B(x, t) / (2 * F(x, t)))` while `B(x, t) < F(x, t)`, and `⊤` (`+∞`) once the fuel
capacity is reached. -/
@[expose] noncomputable def memoryIgnitionTemp
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (θBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : WithTop ℝ :=
  if burnedFuel u θBar x t < F x t then
    (Real.tan (Real.pi * burnedFuel u θBar x t / (2 * F x t)) : WithTop ℝ)
  else
    ⊤

/-- Unfolding identity for `memoryIgnitionTemp`. -/
theorem memoryIgnitionTemp_def
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (θBar : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    memoryIgnitionTemp u θBar F x t =
      if burnedFuel u θBar x t < F x t then
        (Real.tan (Real.pi * burnedFuel u θBar x t / (2 * F x t)) : WithTop ℝ)
      else
        ⊤ := rfl

/-- Before fuel depletion (`B(x, t) < F(x, t)`), `memoryIgnitionTemp` equals
`tan (π * B(x, t) / (2 * F(x, t)))`. -/
theorem memoryIgnitionTemp_eq_tan
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hB : burnedFuel u θBar x t < F x t) :
    memoryIgnitionTemp u θBar F x t =
      (Real.tan (Real.pi * burnedFuel u θBar x t / (2 * F x t)) : WithTop ℝ) := by
  simp [memoryIgnitionTemp_def, hB]

/-- Before fuel depletion (`0 ≤ B(x, t) < F(x, t)`), the tangent effective ignition temperature is
nonnegative. -/
theorem tan_memoryIgnitionTemp_nonneg
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (h0 : 0 ≤ burnedFuel u θBar x t) (hB : burnedFuel u θBar x t < F x t) :
    0 ≤ Real.tan (Real.pi * burnedFuel u θBar x t / (2 * F x t)) := by
  have hF : 0 < F x t := lt_of_le_of_lt h0 hB
  refine Real.tan_nonneg_of_nonneg_of_le_pi_div_two ?_ ?_
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]

/-- Once burned fuel reaches or exceeds capacity (`F(x, t) ≤ B(x, t)`), the effective ignition
temperature diverges to `⊤` (`+∞`). -/
theorem memoryIgnitionTemp_eq_top_of_ge
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hB : F x t ≤ burnedFuel u θBar x t) :
    memoryIgnitionTemp u θBar F x t = ⊤ := by
  simp [memoryIgnitionTemp_def, not_lt_of_ge hB]

/-- Once fuel at `(y, t)` is exhausted (`F(y, t) ≤ B(y, t)`), the ignition excess vanishes. -/
theorem ignitionExcess_memoryIgnitionTemp_eq_zero_of_ge
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hB : F y t ≤ burnedFuel u θBar y t) :
    ignitionExcess (u y t) (memoryIgnitionTemp u θBar F y t) = 0 := by
  rw [memoryIgnitionTemp_eq_top_of_ge hB, ignitionExcess_top]

/-- When fuel is exhausted everywhere at time `t`, the nonlocal combustion integral vanishes. -/
theorem combustionTerm_memoryIgnitionTemp_eq_zero_of_all_ge
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {θBar : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hB : ∀ y : EuclideanSpace ℝ (Fin n), F y t ≤ burnedFuel u θBar y t) :
    combustionTerm u (memoryIgnitionTemp u θBar F) K x t = 0 := by
  simp only [combustionTerm_def, ignitionExcess_memoryIgnitionTemp_eq_zero_of_ge (hB _), zero_mul,
    MeasureTheory.integral_zero]

end FuelMemory

/-! ### Zero-wind pyrogenic flow and heat supersolution property -/

section QualitativeProperties

variable {n : ℕ}

/-- In the absence of environmental wind (`ω(x, t) = 0`) and away from critical points
(`∇ u(x, t) ≠ 0`), the pyrogenic flow term reduces to `β(u(x, t))⁺ * ‖∇ u(x, t)‖ ^ (2 - α)`. -/
theorem windConvectionTerm_zero_wind
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hω : ω x t = 0) (hgrad : ∇ (fun z ↦ u z t) x ≠ 0) :
    windConvectionTerm ω β α u x t =
      (β (u x t))⁺ * ‖∇ (fun z ↦ u z t) x‖ ^ (2 - α) := by
  set g := ∇ (fun z ↦ u z t) x
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  have hinner : ⟪ω x t - pyrogenicWind β α u x t, g⟫_ℝ =
      -(β (u x t) * ‖g‖ ^ (2 - α)) := by
    rw [hω, zero_sub, pyrogenicWind_def, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    have hrpow : ‖g‖ ^ (2 : ℝ) / ‖g‖ ^ α = ‖g‖ ^ (2 - α) := by
      rw [← Real.rpow_sub hg_pos]
    calc
      -(β (u x t) / ‖g‖ ^ α * ‖g‖ ^ (2 : ℕ))
        = -(β (u x t) * (‖g‖ ^ (2 : ℝ) / ‖g‖ ^ α)) := by
          rw [Real.rpow_two]; ring
      _ = -(β (u x t) * ‖g‖ ^ (2 - α)) := by rw [hrpow]
  rw [windConvectionTerm_def, hinner]
  have hpow_nonneg : 0 ≤ ‖g‖ ^ (2 - α) := Real.rpow_nonneg hg_pos.le _
  change (-(β (u x t) * ‖g‖ ^ (2 - α)))⁻ = (β (u x t))⁺ * ‖g‖ ^ (2 - α)
  rw [negPart_def, neg_neg, posPart_def]
  by_cases hβ : 0 ≤ β (u x t)
  · have hprod : 0 ≤ β (u x t) * ‖g‖ ^ (2 - α) := mul_nonneg hβ hpow_nonneg
    rw [sup_eq_left.mpr hprod, sup_eq_left.mpr hβ]
  · push Not at hβ
    have hprod : β (u x t) * ‖g‖ ^ (2 - α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hβ.le hpow_nonneg
    rw [sup_eq_right.mpr hprod, sup_eq_right.mpr hβ.le, zero_mul]

/-- Quotient form `(β(u(x, t))⁺) / ‖∇ u(x, t)‖ ^ (α - 2)` of the zero-wind pyrogenic flow
term away from critical points. -/
theorem windConvectionTerm_zero_wind_div
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hω : ω x t = 0) (hgrad : ∇ (fun z ↦ u z t) x ≠ 0) :
    windConvectionTerm ω β α u x t =
      (β (u x t))⁺ / ‖∇ (fun z ↦ u z t) x‖ ^ (α - 2) := by
  have hg_pos : 0 < ‖∇ (fun z ↦ u z t) x‖ := norm_pos_iff.mpr hgrad
  rw [windConvectionTerm_zero_wind hω hgrad, div_eq_mul_inv,
    ← Real.rpow_neg hg_pos.le, neg_sub]

/-- In the absence of environmental wind (`ω(x, t) = 0`), the pyrogenic flow term vanishes
whenever `β(u(x, t)) ≤ 0`. -/
theorem windConvectionTerm_zero_wind_eq_zero_of_nonpos
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hω : ω x t = 0) (hβ : β (u x t) ≤ 0) :
    windConvectionTerm ω β α u x t = 0 := by
  by_cases hgrad : ∇ (fun z ↦ u z t) x = 0
  · simp [windConvectionTerm_def, hgrad]
  · rw [windConvectionTerm_zero_wind hω hgrad, posPart_eq_zero.mpr hβ, zero_mul]

/-- **Heat-equation supersolution inequality**: for a nonnegative interaction kernel `K(x, ·) ≥ 0`,
every solution `u` of the bushfire PDE satisfies `0 ≤ ∂_t u(x, t) - c(x, t) Δ u(x, t)`. -/
theorem IsBushfireSolutionAt.sub_laplacian_nonneg
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Θ : EuclideanSpace ℝ (Fin n) → ℝ → WithTop ℝ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {β : ℝ → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hsol : IsBushfireSolutionAt u c Θ K ω β α x t)
    (hK : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ K x y) :
    0 ≤ deriv (fun s ↦ u x s) t - c x t * Δ (fun z ↦ u z t) x := by
  rw [isBushfireSolutionAt_iff] at hsol
  rw [hsol]
  have hcomb : 0 ≤ combustionTerm u Θ K x t := by
    rw [combustionTerm_def]
    exact MeasureTheory.integral_nonneg fun y ↦
      mul_nonneg (ignitionExcess_nonneg (u y t) (Θ y t)) (hK y)
  have hwind : 0 ≤ windConvectionTerm ω β α u x t := negPart_nonneg _
  linarith

end QualitativeProperties

end Papers.arxiv_2402_15753
