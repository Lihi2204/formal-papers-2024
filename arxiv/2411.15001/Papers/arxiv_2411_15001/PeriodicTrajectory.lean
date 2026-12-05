module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Yongle Liu, Rémi Abgrall,
   "A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions",
   arXiv:2411.15001, https://arxiv.org/abs/2411.15001, DOI: https://doi.org/10.1137/24m1712412.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.15001/README.md.
-/

public import Papers.arxiv_2411_15001.CombinedScheme

/-!
# Periodic Multi-Step Vectorial LBM Evolution with Automatic Wave-Speed Selection

Formalizes unconditional periodic multi-step invariant-domain preservation, density bounds, and
2D finite-volume conservation for the combined flux-limited D2Q5 vectorial lattice Boltzmann scheme
of Wissocq, Liu, and Abgrall (*A positive- and bound-preserving vectorial lattice Boltzmann method
in two dimensions*, Sections 3–4):

1. **Periodic lattice domain and spatial periodicity**:
   `d2q5PeriodicDomain`, `d2q5PeriodicDomain_nonempty`, `IsPeriodicGrid`, modulo reduction
   `IsPeriodicGrid.add_mod` / `IsPeriodicGrid.mem_periodicDomain_eq`, local characteristic speed
   `d2q5LocalWaveSpeed`, periodic grid maximum `d2q5PeriodicMaxWaveSpeed`, and periodicity
   propagation through star states, second-order delta fluxes, LMP bounds, limiters, and
   `d2q5BlendedStep`.
2. **Dynamic wave-speed periodic evolution**:
   `d2q5BlendedPeriodicTraj` updating $a^n = 2\beta^n\lambda^n / (1 - \alpha)$ from the step-$n$
   grid maximum $\lambda^n$ (`main.tex` line 710).
3. **Unconditional periodic multi-step theorems and equilibrium-initialized corollaries**:
   `d2q5BlendedPeriodicTraj_combined_pp`, `d2q5BlendedPeriodicTraj_combined_lmp`,
   `d2q5BlendedPeriodicTraj_combined_rlmp`, `d2q5BlendedPeriodicTraj_init_eq_combined_pp`,
   `d2q5BlendedPeriodicTraj_init_eq_combined_lmp`,
   `d2q5BlendedPeriodicTraj_init_eq_combined_rlmp`, and exact periodic total mass/momentum/energy
   conservation `sum_Icc_d2q5BlendedPeriodicTraj_succ`.

## Main declarations

- `Papers.«arxiv-2411.15001».d2q5PeriodicDomain`
- `Papers.«arxiv-2411.15001».IsPeriodicGrid`
- `Papers.«arxiv-2411.15001».d2q5LocalWaveSpeed`
- `Papers.«arxiv-2411.15001».d2q5PeriodicMaxWaveSpeed`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj_combined_pp`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj_combined_lmp`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj_combined_rlmp`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj_init_eq_combined_pp`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj_init_eq_combined_lmp`
- `Papers.«arxiv-2411.15001».d2q5BlendedPeriodicTraj_init_eq_combined_rlmp`
- `Papers.«arxiv-2411.15001».sum_Icc_d2q5BlendedPeriodicTraj_succ`

## Source correspondence

Corresponds to `main.tex` Section 3 (`\label{sec:positive and BP}`)
and Section 4 lines 708–712 (automatic wave speed
$\lambda^n = \max_{i,j}(\|\mathbf{v}\|_2 + \sqrt{\gamma p / \rho})_{i,j}^n$,
equilibrium initialization $\mathbf{u}^0 = \mathbf{M}(\mathbf{u}_0)$). See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators CompressibleEuler

noncomputable section

namespace Papers.arxiv_2411_15001

open PaperLib VectorialLBM

/-! ### 1. Periodic Lattice Domain, Wave Speeds, and Unconditional Multi-Step Theorems -/

section PeriodicMultiStep

/-- Nonempty cell box `Finset.Icc 0 (Nx - 1) ×ˢ Finset.Icc 0 (Ny - 1)` for a `(Nx, Ny)` periodic
2D mesh with `0 < Nx` and `0 < Ny`. -/
def d2q5PeriodicDomain (Nx Ny : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 (Nx - 1) ×ˢ Finset.Icc 0 (Ny - 1)

theorem d2q5PeriodicDomain_def (Nx Ny : ℤ) :
    d2q5PeriodicDomain Nx Ny = Finset.Icc 0 (Nx - 1) ×ˢ Finset.Icc 0 (Ny - 1) := rfl

theorem d2q5PeriodicDomain_nonempty {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    (d2q5PeriodicDomain Nx Ny).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  simp only [d2q5PeriodicDomain_def, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩

/-- `(Nx, Ny)`-spatial periodicity predicate on a field `u : ℤ × ℤ → E`. -/
def IsPeriodicGrid {E : Type*} (Nx Ny : ℤ) (u : ℤ × ℤ → E) : Prop :=
  ∀ i j : ℤ, u (i + Nx, j) = u (i, j) ∧ u (i, j + Ny) = u (i, j)

theorem isPeriodicGrid_def {E : Type*} (Nx Ny : ℤ) (u : ℤ × ℤ → E) :
    IsPeriodicGrid Nx Ny u =
      (∀ i j : ℤ, u (i + Nx, j) = u (i, j) ∧ u (i, j + Ny) = u (i, j)) := rfl

theorem IsPeriodicGrid.add_mod {E : Type*} {Nx Ny : ℤ} {u : ℤ × ℤ → E}
    (h : IsPeriodicGrid Nx Ny u) (_hNx : 0 < Nx) (_hNy : 0 < Ny) (i j : ℤ) :
    u (i, j) = u (i % Nx, j % Ny) := by
  have hx : ∀ k a b : ℤ, u (a + k * Nx, b) = u (a, b) := by
    intro k a b
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, ← add_assoc, (h (a + k * Nx) b).1, ih]
    | pred k ih =>
      have hs := (h (a - k * Nx - Nx) b).1
      have hsub : a - k * Nx - Nx + Nx = a - k * Nx := by ring
      have harg : a + (-↑k - 1) * Nx = a - k * Nx - Nx := by ring
      rw [harg, ← hs, hsub, show a - ↑k * Nx = a + -(k : ℤ) * Nx by ring, ih]
  have hy : ∀ k a b : ℤ, u (a, b + k * Ny) = u (a, b) := by
    intro k a b
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, ← add_assoc, (h a (b + k * Ny)).2, ih]
    | pred k ih =>
      have hs := (h a (b - k * Ny - Ny)).2
      have hsub : b - k * Ny - Ny + Ny = b - k * Ny := by ring
      have harg : b + (-↑k - 1) * Ny = b - k * Ny - Ny := by ring
      rw [harg, ← hs, hsub, show b - ↑k * Ny = b + -(k : ℤ) * Ny by ring, ih]
  have h1 := hx (i / Nx) (i % Nx) j
  have h2 := hy (j / Ny) (i % Nx) (j % Ny)
  rw [show i % Nx + i / Nx * Nx = i % Nx + Nx * (i / Nx) by ring, Int.emod_add_mul_ediv] at h1
  rw [show j % Ny + j / Ny * Ny = j % Ny + Ny * (j / Ny) by ring, Int.emod_add_mul_ediv] at h2
  exact h1.trans h2

theorem IsPeriodicGrid.mem_periodicDomain_eq {E : Type*} {Nx Ny : ℤ} {u : ℤ × ℤ → E}
    (h : IsPeriodicGrid Nx Ny u) (hNx : 0 < Nx) (hNy : 0 < Ny) (i j : ℤ) :
    ∃ q ∈ d2q5PeriodicDomain Nx Ny, u (i, j) = u q := by
  refine ⟨(i % Nx, j % Ny), ?_, h.add_mod hNx hNy i j⟩
  rw [d2q5PeriodicDomain_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hix0 : 0 ≤ i % Nx := Int.emod_nonneg i hNx.ne'
  have hix1 : i % Nx < Nx := Int.emod_lt_of_pos i hNx
  have hjy0 : 0 ≤ j % Ny := Int.emod_nonneg j hNy.ne'
  have hjy1 : j % Ny < Ny := Int.emod_lt_of_pos j hNy
  exact ⟨⟨hix0, by omega⟩, ⟨hjy0, by omega⟩⟩

/-- Local isotropic compressible Euler characteristic wave speed
`‖v‖₂ + √(γ p / ρ)` at conservative state `U` (`main.tex`, line 710). -/
def d2q5LocalWaveSpeed (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  ‖CompressibleEuler.velocityOfCons U‖ +
    Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ U.1
      (CompressibleEuler.eulerPressureOfCons γ U))

theorem d2q5LocalWaveSpeed_def (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5LocalWaveSpeed γ U = ‖CompressibleEuler.velocityOfCons U‖ +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ U.1
        (CompressibleEuler.eulerPressureOfCons γ U)) := rfl

theorem d2q5LocalWaveSpeed_nonneg (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    0 ≤ d2q5LocalWaveSpeed γ U := by
  rw [d2q5LocalWaveSpeed_def]
  exact add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem abs_velocity_add_soundSpeed_le_d2q5LocalWaveSpeed (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (d : Fin 2) :
    |CompressibleEuler.velocityOfCons U d| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ U.1
        (CompressibleEuler.eulerPressureOfCons γ U)) ≤
      d2q5LocalWaveSpeed γ U := by
  rw [d2q5LocalWaveSpeed_def]
  have hv : |CompressibleEuler.velocityOfCons U d| ≤ ‖CompressibleEuler.velocityOfCons U‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (CompressibleEuler.velocityOfCons U) d
  linarith

/-- Maximum characteristic wave speed $\lambda = \max_{0 \le i < N_x, 0 \le j < N_y}
(\|\mathbf{v}\|_2 + \sqrt{\gamma p / \rho})_{i,j}$ over a periodic `(Nx, Ny)` grid
(`main.tex`, line 710). -/
def d2q5PeriodicMaxWaveSpeed (γ : ℝ) (Nx Ny : ℤ)
    (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (hNx : 0 < Nx) (hNy : 0 < Ny) : ℝ :=
  (d2q5PeriodicDomain Nx Ny).sup' (d2q5PeriodicDomain_nonempty hNx hNy)
    (fun p ↦ d2q5LocalWaveSpeed γ (u p))

theorem d2q5PeriodicMaxWaveSpeed_def (γ : ℝ) (Nx Ny : ℤ)
    (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (hNx : 0 < Nx) (hNy : 0 < Ny) :
    d2q5PeriodicMaxWaveSpeed γ Nx Ny u hNx hNy =
      (d2q5PeriodicDomain Nx Ny).sup' (d2q5PeriodicDomain_nonempty hNx hNy)
        (fun p ↦ d2q5LocalWaveSpeed γ (u p)) := rfl

theorem le_d2q5PeriodicMaxWaveSpeed {γ : ℝ} {Nx Ny : ℤ}
    {u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : IsPeriodicGrid Nx Ny u) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (p : ℤ × ℤ) (d : Fin 2) :
    |CompressibleEuler.velocityOfCons (u p) d| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
        (CompressibleEuler.eulerPressureOfCons γ (u p))) ≤
      d2q5PeriodicMaxWaveSpeed γ Nx Ny u hNx hNy := by
  obtain ⟨q, hq, heq⟩ := hu.mem_periodicDomain_eq hNx hNy p.1 p.2
  rw [heq, d2q5PeriodicMaxWaveSpeed_def]
  exact (abs_velocity_add_soundSpeed_le_d2q5LocalWaveSpeed γ (u q) d).trans
    (Finset.le_sup' (fun r ↦ d2q5LocalWaveSpeed γ (u r)) hq)

private theorem isPeriodicGrid_macroOfDist {E : Type*} [AddCommMonoid E] {Nx Ny : ℤ}
    {uDist : Fin 5 → ℤ × ℤ → E} (h : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (d2q5MacroOfDist uDist) := by
  intro i j
  rw [d2q5MacroOfDist_def, d2q5MacroOfDist_def, d2q5MacroOfDist_def]
  exact ⟨Finset.sum_congr rfl fun k _ ↦ (h k i j).1, Finset.sum_congr rfl fun k _ ↦ (h k i j).2⟩

private theorem isPeriodicGrid_starX {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) {Nx Ny : ℤ} {u : ℤ × ℤ → E} (hu : IsPeriodicGrid Nx Ny u) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5StarStateX f α a u p.1 p.2) := by
  intro i j
  simp only [d2q5StarStateX_def, show i + Nx + 1 = (i + 1) + Nx by ring,
    (hu i j).1, (hu (i + 1) j).1, (hu i j).2, (hu (i + 1) j).2, true_and]

private theorem isPeriodicGrid_starY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α a : ℝ) {Nx Ny : ℤ} {u : ℤ × ℤ → E} (hu : IsPeriodicGrid Nx Ny u) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5StarStateY g α a u p.1 p.2) := by
  intro i j
  simp only [d2q5StarStateY_def, show j + Ny + 1 = (j + 1) + Ny by ring,
    (hu i j).1, (hu i (j + 1)).1, (hu i j).2, (hu i (j + 1)).2, true_and]

private theorem isPeriodicGrid_deltaFluxX {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → E}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5SecondOrderDeltaFluxX f α a uDist p.1 p.2) := by
  have hm := isPeriodicGrid_macroOfDist hu
  intro i j
  simp only [d2q5SecondOrderDeltaFluxX_def, show i + Nx + 1 = (i + 1) + Nx by ring,
    (hm i j).1, (hm (i + 1) j).1, (hm i j).2, (hm (i + 1) j).2,
    (hu 0 i j).1, (hu 0 i j).2, (hu 1 (i + 1) j).1, (hu 1 (i + 1) j).2, true_and]

private theorem isPeriodicGrid_deltaFluxY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α a : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → E}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5SecondOrderDeltaFluxY g α a uDist p.1 p.2) := by
  have hm := isPeriodicGrid_macroOfDist hu
  intro i j
  simp only [d2q5SecondOrderDeltaFluxY_def, show j + Ny + 1 = (j + 1) + Ny by ring,
    (hm i j).1, (hm i (j + 1)).1, (hm i j).2, (hm i (j + 1)).2,
    (hu 2 i j).1, (hu 2 i j).2, (hu 3 i (j + 1)).1, (hu 3 i (j + 1)).2, true_and]

private theorem isPeriodicGrid_lmpBounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : ℝ × E → ℝ × E) (α a : ℝ) {Nx Ny : ℤ} {u : ℤ × ℤ → ℝ × E}
    (hu : IsPeriodicGrid Nx Ny u) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5LmpLower f g α a u p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5LmpUpper f g α a u p.1 p.2) := by
  have hsx := isPeriodicGrid_starX f α a hu
  have hsy := isPeriodicGrid_starY g α a hu
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [d2q5LmpLower_def, show i + Nx - 1 = (i - 1) + Nx by ring,
      show j + Ny - 1 = (j - 1) + Ny by ring,
      (hu i j).1, (hu i j).2, (hsx (i - 1) j).1, (hsx (i - 1) j).2,
      (hsx i j).1, (hsx i j).2, (hsy i (j - 1)).1, (hsy i (j - 1)).2,
      (hsy i j).1, (hsy i j).2, true_and]
  · simp only [d2q5LmpUpper_def, show i + Nx - 1 = (i - 1) + Nx by ring,
      show j + Ny - 1 = (j - 1) + Ny by ring,
      (hu i j).1, (hu i j).2, (hsx (i - 1) j).1, (hsx (i - 1) j).2,
      (hsx i j).1, (hsx i j).2, (hsy i (j - 1)).1, (hsy i (j - 1)).2,
      (hsy i j).1, (hsy i j).2, true_and]

private theorem isPeriodicGrid_blendedStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) {Nx Ny : ℤ} {θx θy : ℤ × ℤ → ℝ} {uDist : Fin 5 → ℤ × ℤ → E}
    (hθx : IsPeriodicGrid Nx Ny θx) (hθy : IsPeriodicGrid Nx Ny θy)
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    ∀ k : Fin 5, IsPeriodicGrid Nx Ny (fun p ↦ d2q5BlendedStep f g α a θx θy uDist k p.1 p.2) := by
  have hm := isPeriodicGrid_macroOfDist hu
  intro k i j
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, d2q5BlendedStep_zero,
      show i + Nx - 1 = (i - 1) + Nx by ring, (hθx (i - 1) j).1, (hθx (i - 1) j).2,
      (hm (i - 1) j).1, (hm (i - 1) j).2, (hu 0 (i - 1) j).1, (hu 0 (i - 1) j).2, true_and]
  · simp only [Fin.mk_one, Fin.isValue, d2q5BlendedStep_one,
      show i + Nx + 1 = (i + 1) + Nx by ring, (hθx i j).1, (hθx i j).2,
      (hm (i + 1) j).1, (hm (i + 1) j).2, (hu 1 (i + 1) j).1, (hu 1 (i + 1) j).2, true_and]
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5BlendedStep_two,
      show j + Ny - 1 = (j - 1) + Ny by ring, (hθy i (j - 1)).1, (hθy i (j - 1)).2,
      (hm i (j - 1)).1, (hm i (j - 1)).2, (hu 2 i (j - 1)).1, (hu 2 i (j - 1)).2, true_and]
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5BlendedStep_three,
      show j + Ny + 1 = (j + 1) + Ny by ring, (hθy i j).1, (hθy i j).2,
      (hm i (j + 1)).1, (hm i (j + 1)).2, (hu 3 i (j + 1)).1, (hu 3 i (j + 1)).2, true_and]
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5BlendedStep_four,
      show i + Nx - 1 = (i - 1) + Nx by ring, show j + Ny - 1 = (j - 1) + Ny by ring,
      (hθx (i - 1) j).1, (hθx (i - 1) j).2, (hθx i j).1, (hθx i j).2,
      (hθy i (j - 1)).1, (hθy i (j - 1)).2, (hθy i j).1, (hθy i j).2,
      (hm i j).1, (hm i j).2, (hu 0 i j).1, (hu 0 i j).2,
      (hu 1 i j).1, (hu 1 i j).2, (hu 2 i j).1, (hu 2 i j).2,
      (hu 3 i j).1, (hu 3 i j).2, true_and]

private theorem isPeriodicGrid_pressureLimiters
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5PressureLimiterX f α a eps uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5PressureLimiterY g α a eps uDist p.1 p.2) := by
  have hsx := isPeriodicGrid_starX f α a (isPeriodicGrid_macroOfDist hu)
  have hsy := isPeriodicGrid_starY g α a (isPeriodicGrid_macroOfDist hu)
  have hdx := isPeriodicGrid_deltaFluxX f α a hu
  have hdy := isPeriodicGrid_deltaFluxY g α a hu
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [d2q5PressureLimiterX_def, (hsx i j).1, (hsx i j).2, (hdx i j).1, (hdx i j).2,
      true_and]
  · simp only [d2q5PressureLimiterY_def, (hsy i j).1, (hsy i j).2, (hdy i j).1, (hdy i j).2,
      true_and]

private theorem isPeriodicGrid_densityLimiters
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5PpDensityLimiterX f α a eps uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5PpDensityLimiterY g α a eps uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5LmpDensityLimiterX f g α a uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5LmpDensityLimiterY f g α a uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5RlmpDensityLimiterX f g α a uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5RlmpDensityLimiterY f g α a uDist p.1 p.2) := by
  have hsx := isPeriodicGrid_starX f α a (isPeriodicGrid_macroOfDist hu)
  have hsy := isPeriodicGrid_starY g α a (isPeriodicGrid_macroOfDist hu)
  have hdx := isPeriodicGrid_deltaFluxX f α a hu
  have hdy := isPeriodicGrid_deltaFluxY g α a hu
  obtain ⟨hl, hu'⟩ := isPeriodicGrid_lmpBounds f g α a (isPeriodicGrid_macroOfDist hu)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [d2q5PpDensityLimiterX_def, (hsx i j).1, (hsx i j).2, (hdx i j).1, (hdx i j).2,
      true_and]
  · simp only [d2q5PpDensityLimiterY_def, (hsy i j).1, (hsy i j).2, (hdy i j).1, (hdy i j).2,
      true_and]
  · simp only [d2q5LmpDensityLimiterX_def, d2q5BoundDensityLimiterX_def,
      show i + Nx + 1 = (i + 1) + Nx by ring, (hsx i j).1, (hsx i j).2,
      (hdx i j).1, (hdx i j).2, (hl i j).1, (hl i j).2, (hl (i + 1) j).1, (hl (i + 1) j).2,
      (hu' i j).1, (hu' i j).2, (hu' (i + 1) j).1, (hu' (i + 1) j).2, true_and]
  · simp only [d2q5LmpDensityLimiterY_def, d2q5BoundDensityLimiterY_def,
      show j + Ny + 1 = (j + 1) + Ny by ring, (hsy i j).1, (hsy i j).2,
      (hdy i j).1, (hdy i j).2, (hl i j).1, (hl i j).2, (hl i (j + 1)).1, (hl i (j + 1)).2,
      (hu' i j).1, (hu' i j).2, (hu' i (j + 1)).1, (hu' i (j + 1)).2, true_and]
  · simp only [d2q5RlmpDensityLimiterX_def, d2q5BoundDensityLimiterX_def, d2q5RlmpLower_def,
      d2q5RlmpUpper_def, show i + Nx + 1 = (i + 1) + Nx by ring, (hsx i j).1, (hsx i j).2,
      (hdx i j).1, (hdx i j).2, (hl i j).1, (hl i j).2, (hl (i + 1) j).1, (hl (i + 1) j).2,
      (hu' i j).1, (hu' i j).2, (hu' (i + 1) j).1, (hu' (i + 1) j).2, true_and]
  · simp only [d2q5RlmpDensityLimiterY_def, d2q5BoundDensityLimiterY_def, d2q5RlmpLower_def,
      d2q5RlmpUpper_def, show j + Ny + 1 = (j + 1) + Ny by ring, (hsy i j).1, (hsy i j).2,
      (hdy i j).1, (hdy i j).2, (hl i j).1, (hl i j).2, (hl i (j + 1)).1, (hl i (j + 1)).2,
      (hu' i j).1, (hu' i j).2, (hu' i (j + 1)).1, (hu' i (j + 1)).2, true_and]

private theorem isPeriodicGrid_combinedPpLimiters
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5CombinedPpLimiterX f α a eps uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5CombinedPpLimiterY g α a eps uDist p.1 p.2) := by
  obtain ⟨hpx, hpy⟩ := isPeriodicGrid_pressureLimiters f g α a eps hu
  obtain ⟨hdx, hdy, _⟩ := isPeriodicGrid_densityLimiters f g α a eps hu
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [d2q5CombinedPpLimiterX_def, (hdx i j).1, (hdx i j).2, (hpx i j).1, (hpx i j).2,
      true_and]
  · simp only [d2q5CombinedPpLimiterY_def, (hdy i j).1, (hdy i j).2, (hpy i j).1, (hpy i j).2,
      true_and]

private theorem isPeriodicGrid_combinedLmpLimiters
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5CombinedLmpLimiterX f g α a eps uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5CombinedLmpLimiterY f g α a eps uDist p.1 p.2) := by
  obtain ⟨hpx, hpy⟩ := isPeriodicGrid_pressureLimiters f g α a eps hu
  obtain ⟨_, _, hlx, hly, _⟩ := isPeriodicGrid_densityLimiters f g α a eps hu
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [d2q5CombinedLmpLimiterX_def, (hlx i j).1, (hlx i j).2, (hpx i j).1, (hpx i j).2,
      true_and]
  · simp only [d2q5CombinedLmpLimiterY_def, (hly i j).1, (hly i j).2, (hpy i j).1, (hpy i j).2,
      true_and]

private theorem isPeriodicGrid_combinedRlmpLimiters
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) {Nx Ny : ℤ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : ∀ k, IsPeriodicGrid Nx Ny (uDist k)) :
    IsPeriodicGrid Nx Ny (fun p ↦ d2q5CombinedRlmpLimiterX f g α a eps uDist p.1 p.2) ∧
      IsPeriodicGrid Nx Ny (fun p ↦ d2q5CombinedRlmpLimiterY f g α a eps uDist p.1 p.2) := by
  obtain ⟨hpx, hpy⟩ := isPeriodicGrid_pressureLimiters f g α a eps hu
  obtain ⟨_, _, _, _, hrx, hry⟩ := isPeriodicGrid_densityLimiters f g α a eps hu
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [d2q5CombinedRlmpLimiterX_def, (hrx i j).1, (hrx i j).2, (hpx i j).1, (hpx i j).2,
      true_and]
  · simp only [d2q5CombinedRlmpLimiterY_def, (hry i j).1, (hry i j).2, (hpy i j).1, (hpy i j).2,
      true_and]

/-- Recursive `ℕ`-indexed periodic time evolution with dynamic step-by-step Bouchut speed
$a^n = 2\beta^n \lambda^n / (1 - \alpha)$ where $\lambda^n$ is the exact maximum wave speed over
the `(Nx, Ny)` periodic grid. -/
noncomputable def d2q5BlendedPeriodicTraj (γ α : ℝ) (Nx Ny : ℤ) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (β : ℕ → ℝ) (aFun : ℝ → ℝ)
    (θx θy : ℝ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℕ → Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ
  | 0 => uDist0
  | n + 1 =>
      let prev := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β aFun θx θy uDist0 n
      let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist prev) hNx hNy
      let a := aFun (2 * β n * lam / (1 - α))
      fun k ⟨i, j⟩ ↦
        d2q5BlendedStep (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1) α a
          (θx a prev) (θy a prev) prev k i j

theorem d2q5BlendedPeriodicTraj_zero (γ α : ℝ) (Nx Ny : ℤ) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (β : ℕ → ℝ) (aFun : ℝ → ℝ)
    (θx θy : ℝ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β aFun θx θy uDist0 0 = uDist0 := rfl

theorem d2q5BlendedPeriodicTraj_succ (γ α : ℝ) (Nx Ny : ℤ) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (β : ℕ → ℝ) (aFun : ℝ → ℝ)
    (θx θy : ℝ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (n : ℕ) (k : Fin 5) (i j : ℤ) :
    let prev := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β aFun θx θy uDist0 n
    let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist prev) hNx hNy
    let a := aFun (2 * β n * lam / (1 - α))
    d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β aFun θx θy uDist0 (n + 1) k (i, j) =
      d2q5BlendedStep (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1) α a
        (θx a prev) (θy a prev) prev k i j := rfl

@[simp] theorem d2q5MacroOfDist_d2q5BlendedPeriodicTraj_succ
    (γ α : ℝ) (Nx Ny : ℤ) (hNx : 0 < Nx) (hNy : 0 < Ny) (β : ℕ → ℝ) (aFun : ℝ → ℝ)
    (θx θy : ℝ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    (uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (n : ℕ) (i j : ℤ) :
    let prev := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β aFun θx θy uDist0 n
    let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist prev) hNx hNy
    let a := aFun (2 * β n * lam / (1 - α))
    d2q5MacroOfDist
        (d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β aFun θx θy uDist0 (n + 1)) (i, j) =
      d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α a (θx a prev) (θy a prev) prev i j := by
  dsimp only
  rw [d2q5MacroOfDist_def, d2q5BlendedMacroStep_def]
  exact Finset.sum_congr rfl fun k _ ↦
    d2q5BlendedPeriodicTraj_succ γ α Nx Ny hNx hNy β aFun θx θy uDist0 n k i j

private theorem d2q5BlendedPeriodicTraj_ind {γ α : ℝ} {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (β : ℕ → ℝ)
    (θx θy : ℝ → (Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℤ × ℤ → ℝ)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hper : ∀ k : Fin 5, IsPeriodicGrid Nx Ny (uDist0 k))
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny,
      d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hstep : ∀ (m : ℕ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ),
      (∀ k : Fin 5, IsPeriodicGrid Nx Ny (uDist k)) →
      (∀ q : ℤ × ℤ, d2q5MacroOfDist uDist q ∈ CompressibleEuler.eulerAdmissibleSet 2) →
      let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist uDist) hNx hNy
      let a := 2 * β m * lam / (1 - α)
      (∀ k : Fin 5, IsPeriodicGrid Nx Ny
          (fun p ↦ d2q5BlendedStep (CompressibleEuler.eulerFlux γ 0)
            (CompressibleEuler.eulerFlux γ 1) α a (θx a uDist) (θy a uDist) uDist k p.1 p.2)) ∧
        ∀ i j : ℤ, d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0)
          (CompressibleEuler.eulerFlux γ 1) α a (θx a uDist) (θy a uDist) uDist i j ∈
          CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ m : ℕ,
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      (∀ k : Fin 5, IsPeriodicGrid Nx Ny (traj m k)) ∧
        (∀ q : ℤ × ℤ, d2q5MacroOfDist (traj m) q ∈ CompressibleEuler.eulerAdmissibleSet 2) := by
  intro m traj
  induction m with
  | zero =>
    refine ⟨hper, fun q ↦ ?_⟩
    obtain ⟨r, hr, heq⟩ := (isPeriodicGrid_macroOfDist hper).mem_periodicDomain_eq hNx hNy q.1 q.2
    dsimp only [traj]
    rw [d2q5BlendedPeriodicTraj_zero, heq]
    exact hinit r hr
  | succ m ih =>
    rcases ih with ⟨ihper, ihadm⟩
    obtain ⟨h1, h2⟩ := hstep m (traj m) ihper ihadm
    refine ⟨h1, ?_⟩
    rintro ⟨i, j⟩
    rw [d2q5MacroOfDist_d2q5BlendedPeriodicTraj_succ]
    exact h2 i j

/-- **Unconditional periodic multi-step combined PP theorem**: on any `(Nx, Ny)`-periodic mesh
whose initial macroscopic state lies in `CompressibleEuler.eulerAdmissibleSet 2`, automatic
wave-speed selection $a^n = 2\beta^n \lambda^n / (1 - \alpha)$ ensures global periodicity,
admissibility $\mathbf{u}_{i,j}^n \in \mathcal{G}_2$, positive density, and positive pressure for
every $n \in \mathbb{N}$. -/
theorem d2q5BlendedPeriodicTraj_combined_pp {γ α : ℝ} {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {β : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hper : ∀ k : Fin 5, IsPeriodicGrid Nx Ny (uDist0 k))
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny,
      d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterX F0 α a eps uDist q.1 q.2
      let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterY F1 α a eps uDist q.1 q.2
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      (∀ k : Fin 5, IsPeriodicGrid Nx Ny (traj n k)) ∧
        d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) := by
  intro n
  let F0 := CompressibleEuler.eulerFlux γ (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux γ (1 : Fin 2)
  let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterX F0 α a eps uDist q.1 q.2
  let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterY F1 α a eps uDist q.1 q.2
  have hind := d2q5BlendedPeriodicTraj_ind (γ := γ) hNx hNy β θx θy hper hinit
    (fun m uDist ihper ihadm ↦ by
      let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist uDist) hNx hNy
      let a := 2 * β m * lam / (1 - α)
      obtain ⟨hpx, hpy⟩ := isPeriodicGrid_combinedPpLimiters F0 F1 α a eps ihper
      refine ⟨fun k ↦ isPeriodicGrid_blendedStep F0 F1 α a hpx hpy ihper k, fun i j ↦ ?_⟩
      have hm := isPeriodicGrid_macroOfDist ihper
      have hw := le_d2q5PeriodicMaxWaveSpeed (γ := γ) hm hNx hNy
      exact (d2q5BlendedMacroStep_combined_pp hγ hαlo hαhi (hβ m) heps (ihadm (i, j))
        (ihadm (i - 1, j)) (ihadm (i + 1, j)) (ihadm (i, j - 1)) (ihadm (i, j + 1)) (hw (i, j) 0)
        (hw (i, j) 1) (hw (i - 1, j) 0) (hw (i + 1, j) 0) (hw (i, j - 1) 1) (hw (i, j + 1) 1)).1)
    n
  intro p
  obtain ⟨hpn, han⟩ := hind
  exact ⟨hpn, han p, (han p).1, CompressibleEuler.eulerPressureOfCons_pos hγ (han p)⟩

/-- **Unconditional periodic multi-step combined LMP theorem**: on any `(Nx, Ny)`-periodic
mesh with admissible initial macroscopic state, automatic wave-speed selection ensures global
periodicity, admissibility in $\mathcal{G}_2$, and local maximum principle bounds at every time
step $n$. -/
theorem d2q5BlendedPeriodicTraj_combined_lmp {γ α : ℝ} {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {β : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hper : ∀ k : Fin 5, IsPeriodicGrid Nx Ny (uDist0 k))
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny,
      d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist q.1 q.2
      let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist q.1 q.2
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      let a_n := 2 * β n *
        d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α)
      (∀ k : Fin 5, IsPeriodicGrid Nx Ny (traj n k)) ∧
        d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5LmpLower F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5LmpUpper F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 := by
  intro n
  let F0 := CompressibleEuler.eulerFlux γ (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux γ (1 : Fin 2)
  let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist q.1 q.2
  let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist q.1 q.2
  let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
  have hind := d2q5BlendedPeriodicTraj_ind (γ := γ) hNx hNy β θx θy hper hinit
    (fun m uDist ihper ihadm ↦ by
      let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist uDist) hNx hNy
      let a := 2 * β m * lam / (1 - α)
      obtain ⟨hpx, hpy⟩ := isPeriodicGrid_combinedLmpLimiters F0 F1 α a eps ihper
      refine ⟨fun k ↦ isPeriodicGrid_blendedStep F0 F1 α a hpx hpy ihper k, fun i j ↦ ?_⟩
      have hm := isPeriodicGrid_macroOfDist ihper
      have hw := le_d2q5PeriodicMaxWaveSpeed (γ := γ) hm hNx hNy
      exact (d2q5BlendedMacroStep_combined_lmp hγ hαlo hαhi (hβ m) heps (ihadm (i, j))
        (ihadm (i - 1, j)) (ihadm (i + 1, j)) (ihadm (i, j - 1)) (ihadm (i, j + 1)) (hw (i, j) 0)
        (hw (i, j) 1) (hw (i - 1, j) 0) (hw (i + 1, j) 0) (hw (i, j - 1) 1) (hw (i, j + 1) 1)).1)
    n
  intro p
  obtain ⟨hpn, han⟩ := hind
  have hm := isPeriodicGrid_macroOfDist hpn
  have hw := le_d2q5PeriodicMaxWaveSpeed (γ := γ) hm hNx hNy
  have hstep : d2q5MacroOfDist (traj (n + 1)) p =
      d2q5BlendedMacroStep F0 F1 α
        (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α))
        (θx (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy /
            (1 - α))
          (traj n))
        (θy (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy /
            (1 - α))
          (traj n))
        (traj n) p.1 p.2 :=
    d2q5MacroOfDist_d2q5BlendedPeriodicTraj_succ γ α Nx Ny hNx hNy β id θx θy uDist0 n p.1 p.2
  have hlmp := d2q5BlendedMacroStep_combined_lmp hγ hαlo hαhi (hβ n) heps
    (han (p.1, p.2)) (han (p.1 - 1, p.2)) (han (p.1 + 1, p.2))
    (han (p.1, p.2 - 1)) (han (p.1, p.2 + 1))
    (hw (p.1, p.2) 0) (hw (p.1, p.2) 1) (hw (p.1 - 1, p.2) 0)
    (hw (p.1 + 1, p.2) 0) (hw (p.1, p.2 - 1) 1) (hw (p.1, p.2 + 1) 1)
  refine ⟨hpn, han p, (han p).1, CompressibleEuler.eulerPressureOfCons_pos hγ (han p), ?_⟩
  change d2q5LmpLower F0 F1 α _ (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
      (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
    (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
      d2q5LmpUpper F0 F1 α _ (d2q5MacroOfDist (traj n)) p.1 p.2
  rw [hstep]
  exact hlmp.2.2.2

/-- **Unconditional periodic multi-step combined RLMP theorem**: on any `(Nx, Ny)`-periodic
mesh with admissible initial macroscopic state, automatic wave-speed selection ensures global
periodicity, admissibility in $\mathcal{G}_2$, and relaxed local maximum principle bounds at every
step $n$. -/
theorem d2q5BlendedPeriodicTraj_combined_rlmp {γ α : ℝ} {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {β : ℕ → ℝ} {eps : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {uDist0 : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hper : ∀ k : Fin 5, IsPeriodicGrid Nx Ny (uDist0 k))
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny,
      d2q5MacroOfDist uDist0 p ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist q.1 q.2
      let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist q.1 q.2
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      let a_n := 2 * β n *
        d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α)
      (∀ k : Fin 5, IsPeriodicGrid Nx Ny (traj n k)) ∧
        d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5RlmpLower F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5RlmpUpper F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 := by
  intro n
  let F0 := CompressibleEuler.eulerFlux γ (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux γ (1 : Fin 2)
  let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist q.1 q.2
  let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist q.1 q.2
  let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
  have hind := d2q5BlendedPeriodicTraj_ind (γ := γ) hNx hNy β θx θy hper hinit
    (fun m uDist ihper ihadm ↦ by
      let lam := d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist uDist) hNx hNy
      let a := 2 * β m * lam / (1 - α)
      obtain ⟨hpx, hpy⟩ := isPeriodicGrid_combinedRlmpLimiters F0 F1 α a eps ihper
      refine ⟨fun k ↦ isPeriodicGrid_blendedStep F0 F1 α a hpx hpy ihper k, fun i j ↦ ?_⟩
      have hm := isPeriodicGrid_macroOfDist ihper
      have hw := le_d2q5PeriodicMaxWaveSpeed (γ := γ) hm hNx hNy
      have hlmp : ∀ r s : ℤ,
          0 ≤ d2q5LmpLower F0 F1 α a (d2q5MacroOfDist uDist) r s := fun r s ↦
        (d2q5StarStates_mem_eulerAdmissibleSet hγ hαlo hαhi (hβ m) (ihadm (r, s))
          (ihadm (r - 1, s)) (ihadm (r + 1, s)) (ihadm (r, s - 1)) (ihadm (r, s + 1))
          (hw (r, s) 0) (hw (r, s) 1) (hw (r - 1, s) 0) (hw (r + 1, s) 0)
          (hw (r, s - 1) 1) (hw (r, s + 1) 1)).2.2.2.2.1.le
      exact (d2q5BlendedMacroStep_combined_rlmp hγ hαlo hαhi (hβ m) heps (ihadm (i, j))
        (ihadm (i - 1, j)) (ihadm (i + 1, j)) (ihadm (i, j - 1)) (ihadm (i, j + 1)) (hw (i, j) 0)
        (hw (i, j) 1) (hw (i - 1, j) 0) (hw (i + 1, j) 0) (hw (i, j - 1) 1) (hw (i, j + 1) 1)
        (hlmp (i - 1) j) (hlmp (i + 1) j) (hlmp i (j - 1)) (hlmp i (j + 1))).1) n
  intro p
  obtain ⟨hpn, han⟩ := hind
  have hm := isPeriodicGrid_macroOfDist hpn
  have hw := le_d2q5PeriodicMaxWaveSpeed (γ := γ) hm hNx hNy
  have hstep : d2q5MacroOfDist (traj (n + 1)) p =
      d2q5BlendedMacroStep F0 F1 α
        (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α))
        (θx (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy /
            (1 - α))
          (traj n))
        (θy (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy /
            (1 - α))
          (traj n))
        (traj n) p.1 p.2 :=
    d2q5MacroOfDist_d2q5BlendedPeriodicTraj_succ γ α Nx Ny hNx hNy β id θx θy uDist0 n p.1 p.2
  have hlmp : ∀ r s : ℤ,
      0 ≤ d2q5LmpLower F0 F1 α
        (2 * β n * d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α))
        (d2q5MacroOfDist (traj n)) r s := fun r s ↦
    (d2q5StarStates_mem_eulerAdmissibleSet hγ hαlo hαhi (hβ n)
      (han (r, s)) (han (r - 1, s)) (han (r + 1, s)) (han (r, s - 1)) (han (r, s + 1))
      (hw (r, s) 0) (hw (r, s) 1) (hw (r - 1, s) 0)
      (hw (r + 1, s) 0) (hw (r, s - 1) 1) (hw (r, s + 1) 1)).2.2.2.2.1.le
  have hrlmp := d2q5BlendedMacroStep_combined_rlmp hγ hαlo hαhi (hβ n) heps
    (han (p.1, p.2)) (han (p.1 - 1, p.2)) (han (p.1 + 1, p.2))
    (han (p.1, p.2 - 1)) (han (p.1, p.2 + 1))
    (hw (p.1, p.2) 0) (hw (p.1, p.2) 1) (hw (p.1 - 1, p.2) 0)
    (hw (p.1 + 1, p.2) 0) (hw (p.1, p.2 - 1) 1) (hw (p.1, p.2 + 1) 1)
    (hlmp (p.1 - 1) p.2) (hlmp (p.1 + 1) p.2) (hlmp p.1 (p.2 - 1)) (hlmp p.1 (p.2 + 1))
  refine ⟨hpn, han p, (han p).1, CompressibleEuler.eulerPressureOfCons_pos hγ (han p), ?_⟩
  change d2q5RlmpLower F0 F1 α _ (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
      (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
    (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
      d2q5RlmpUpper F0 F1 α _ (d2q5MacroOfDist (traj n)) p.1 p.2
  rw [hstep]
  exact hrlmp.2.2.2

private lemma isPeriodicGrid_initEq {γ α : ℝ} {Nx Ny : ℤ}
    {u0 : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hper : IsPeriodicGrid Nx Ny u0)
    (a0 : ℝ) (k : Fin 5) :
    IsPeriodicGrid Nx Ny
      (fun q ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α a0 k (u0 q)) := fun i j ↦
  ⟨congrArg _ (hper i j).1, congrArg _ (hper i j).2⟩

private lemma macro_initEq {γ α : ℝ} {u0 : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (a0 : ℝ) (p : ℤ × ℤ) :
    d2q5MacroOfDist
      (fun k q ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) α a0 k (u0 q)) p = u0 p := by
  rw [d2q5MacroOfDist_maxwellian]

/-- **Equilibrium-initialized periodic combined PP corollary**: initializing $\mathbf{u}_{k}^0 =
\mathbf{M}_k(\mathbf{u}_0)$ (`main.tex` line 712) preserves $\mathcal{G}_2$, positive density,
and positive pressure unconditionally for every step $n \in \mathbb{N}$. -/
theorem d2q5BlendedPeriodicTraj_init_eq_combined_pp {γ α : ℝ} {Nx Ny : ℤ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) {β : ℕ → ℝ} {eps a0 : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {u0 : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hper : IsPeriodicGrid Nx Ny u0)
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny, u0 p ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (u0 q)
      let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterX F0 α a eps uDist q.1 q.2
      let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterY F1 α a eps uDist q.1 q.2
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) := by
  intro n p
  have h := d2q5BlendedPeriodicTraj_combined_pp hNx hNy hγ hαlo hαhi hβ heps
    (isPeriodicGrid_initEq hper a0)
    (fun q hq ↦ by rw [macro_initEq (γ := γ) (α := α) (u0 := u0) a0 q]; exact hinit q hq)
    n p
  exact h.2

/-- **Equilibrium-initialized periodic combined LMP corollary**. -/
theorem d2q5BlendedPeriodicTraj_init_eq_combined_lmp {γ α : ℝ} {Nx Ny : ℤ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) {β : ℕ → ℝ} {eps a0 : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {u0 : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hper : IsPeriodicGrid Nx Ny u0)
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny, u0 p ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (u0 q)
      let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist q.1 q.2
      let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist q.1 q.2
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      let a_n := 2 * β n *
        d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α)
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5LmpLower F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5LmpUpper F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 := by
  intro n p
  have h := d2q5BlendedPeriodicTraj_combined_lmp hNx hNy hγ hαlo hαhi hβ heps
    (isPeriodicGrid_initEq hper a0)
    (fun q hq ↦ by rw [macro_initEq (γ := γ) (α := α) (u0 := u0) a0 q]; exact hinit q hq)
    n p
  exact h.2

/-- **Equilibrium-initialized periodic combined RLMP corollary**. -/
theorem d2q5BlendedPeriodicTraj_init_eq_combined_rlmp {γ α : ℝ} {Nx Ny : ℤ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) {β : ℕ → ℝ} {eps a0 : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : ∀ n, 1 ≤ β n) (heps : 0 < eps)
    {u0 : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hper : IsPeriodicGrid Nx Ny u0)
    (hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny, u0 p ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    ∀ (n : ℕ) (p : ℤ × ℤ),
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (u0 q)
      let θx := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist q.1 q.2
      let θy := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist q.1 q.2
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β id θx θy uDist0
      let a_n := 2 * β n *
        d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α)
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5RlmpLower F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5RlmpUpper F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 := by
  intro n p
  have h := d2q5BlendedPeriodicTraj_combined_rlmp hNx hNy hγ hαlo hαhi hβ heps
    (isPeriodicGrid_initEq hper a0)
    (fun q hq ↦ by rw [macro_initEq (γ := γ) (α := α) (u0 := u0) a0 q]; exact hinit q hq)
    n p
  exact h.2

/-- **Total mass, momentum, and energy conservation on a periodic domain**: when all five kinetic
distributions at step `n` are `(Nx, Ny)`-periodic and the step kinetic speed `a` is nonzero, the
discrete sum over `d2q5PeriodicDomain Nx Ny` is preserved identically from step `n` to `n + 1`. -/
theorem sum_Icc_d2q5BlendedPeriodicTraj_succ {γ α : ℝ} {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (a : ℝ) (ha : a ≠ 0) (θx θy : ℤ × ℤ → ℝ) (hθx : IsPeriodicGrid Nx Ny θx)
    (hθy : IsPeriodicGrid Nx Ny θy)
    (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (hu : ∀ k : Fin 5, IsPeriodicGrid Nx Ny (uDist k)) :
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    ∑ i ∈ Finset.Icc 0 (Nx - 1), ∑ j ∈ Finset.Icc 0 (Ny - 1),
        d2q5BlendedMacroStep F0 F1 α a θx θy uDist i j =
      ∑ i ∈ Finset.Icc 0 (Nx - 1), ∑ j ∈ Finset.Icc 0 (Ny - 1),
        d2q5MacroOfDist uDist (i, j) := by
  have hm := isPeriodicGrid_macroOfDist hu
  have hdx := isPeriodicGrid_deltaFluxX (CompressibleEuler.eulerFlux γ 0) α a hu
  have hdy := isPeriodicGrid_deltaFluxY (CompressibleEuler.eulerFlux γ 1) α a hu
  have hcons := sum_Icc_d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0)
    (CompressibleEuler.eulerFlux γ 1) α (dt := 1) (dx := a) ha ha (one_mul a) θx θy uDist
    (iMin := 0) (iMax := Nx - 1) (jMin := 0) (jMax := Ny - 1) (by omega) (by omega)
  have hfx : ∀ j, d2q5BlendedFluxX (CompressibleEuler.eulerFlux γ 0) α a θx uDist (Nx - 1) j =
      d2q5BlendedFluxX (CompressibleEuler.eulerFlux γ 0) α a θx uDist (0 - 1) j := fun j ↦ by
    simp only [d2q5BlendedFluxX_def, d2q5FirstOrderFlux_def]
    have h0 : 0 - 1 + Nx = Nx - 1 := by ring
    have h1 : 0 - 1 + 1 + Nx = Nx - 1 + 1 := by ring
    have hm1 := (hm (0 - 1) j).1; rw [h0] at hm1
    have hm2 := (hm (0 - 1 + 1) j).1; rw [h1] at hm2
    have htx := (hθx (0 - 1) j).1; rw [h0] at htx
    have hfd : d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux γ 0) α a uDist (Nx - 1) j =
        d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux γ 0) α a uDist (0 - 1) j := by
      have hh : d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux γ 0) α a uDist
          (0 - 1 + Nx) j =
          d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux γ 0) α a uDist (0 - 1) j :=
        (hdx (0 - 1) j).1
      rw [h0] at hh
      exact hh
    rw [hm1, hm2, htx, hfd]
  have hfy : ∀ i, d2q5BlendedFluxY (CompressibleEuler.eulerFlux γ 1) α a θy uDist i (Ny - 1) =
      d2q5BlendedFluxY (CompressibleEuler.eulerFlux γ 1) α a θy uDist i (0 - 1) := fun i ↦ by
    simp only [d2q5BlendedFluxY_def, d2q5FirstOrderFlux_def]
    have h0 : 0 - 1 + Ny = Ny - 1 := by ring
    have h1 : 0 - 1 + 1 + Ny = Ny - 1 + 1 := by ring
    have hm1 := (hm i (0 - 1)).2; rw [h0] at hm1
    have hm2 := (hm i (0 - 1 + 1)).2; rw [h1] at hm2
    have hty := (hθy i (0 - 1)).2; rw [h0] at hty
    have hgd : d2q5SecondOrderDeltaFluxY (CompressibleEuler.eulerFlux γ 1) α a uDist i (Ny - 1) =
        d2q5SecondOrderDeltaFluxY (CompressibleEuler.eulerFlux γ 1) α a uDist i (0 - 1) := by
      have hh : d2q5SecondOrderDeltaFluxY (CompressibleEuler.eulerFlux γ 1) α a uDist i
          (0 - 1 + Ny) =
          d2q5SecondOrderDeltaFluxY (CompressibleEuler.eulerFlux γ 1) α a uDist i (0 - 1) :=
        (hdy i (0 - 1)).2
      rw [h0] at hh
      exact hh
    rw [hm1, hm2, hty, hgd]
  simp only [hfx, hfy, sub_self, Finset.sum_const_zero, add_zero, smul_zero, sub_zero] at hcons
  exact hcons

end PeriodicMultiStep

end Papers.arxiv_2411_15001
