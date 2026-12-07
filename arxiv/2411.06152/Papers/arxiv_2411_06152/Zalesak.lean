module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Deng, Zhen-hua Jiang, Omar K. Matar,
   Chao Yan, "On the convection boundedness of numerical schemes across discontinuities",
   arXiv:2411.06152, https://arxiv.org/abs/2411.06152v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06152.THINC

import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Zalesak Slotted-Disk Rotation and Dimensional-Split Advection

Formalization of the 2D Zalesak slotted-disk rotation benchmark in Section 4 of Xi Deng,
Zhen-hua Jiang, Omar K. Matar, and Chao Yan,
*"On the convection boundedness of numerical schemes across discontinuities"*
(`arXiv:2411.06152v1`), building on `Papers.arxiv_2411_06152.THINC`:

1. **Zalesak geometry and velocity field**: solid-body rotation field `zalesakVelocity`, exact
   divergence-free property `zalesakVelocity_div_free`, slotted-disk indicator
   `zalesakSlottedDisk`, and `[0, 1]` range `zalesakSlottedDisk_mem_Icc`.
2. **Constant-CFL 2D dimensional-split advection**: `advectionStep2DSplit`, directional sweep
   boundedness (`advectionStep2DSplit_xSweep_bounded`, `advectionStep2DSplit_ySweep_bounded`),
   full 2D split range preservation `advectionStep2DSplit_newThinc_bounded`, and concrete comparison
   `advectionStep2DSplit_thinc_undershoot`.
3. **Zalesak-velocity-coupled 2D dimensional-split advection**: `advectionStep2DSplitZalesak`,
   finite-window directional boundedness and global range preservation
   `advectionStep2DSplitZalesak_newThinc_bounded`, explicit varying-velocity non-vacuity witness
   `advectionStep2DSplitZalesak_newThinc_bounded_witness`, and comparison
   `advectionStep2DSplitZalesak_thinc_undershoot`.
4. **Cell-averaged Zalesak slotted-disk advection**: 2D uniform cell average `cellAverage2D`,
   global `[0, 1]` bounds `cellAverage2D_zalesakSlottedDisk_mem_Icc`, exact zero support outside the
   disk (`cellAverage2D_zalesakSlottedDisk_zero_of_row_out`,
   `cellAverage2D_zalesakSlottedDisk_zero_of_col_out`), and end-to-end 2D advection comparison
   `zalesakSlottedDisk_advectionStep2DSplitZalesak_thinc_vs_newThinc`.

## Main declarations

- `Papers.arxiv_2411_06152`: `zalesakVelocity`, `zalesakVelocity_def`, `zalesakVelocity_div_free`,
  `zalesakSlottedDisk`, `zalesakSlottedDisk_def`, `zalesakSlottedDisk_mem_Icc`,
  `advectionStep2DSplit`, `advectionStep2DSplit_def`, `advectionStep2DSplit_xSweep_bounded`,
  `advectionStep2DSplit_ySweep_bounded`, `advectionStep2DSplit_newThinc_bounded`,
  `advectionStep2DSplit_thinc_undershoot`, `advectionStep2DSplitZalesak`,
  `advectionStep2DSplitZalesak_def`, `advectionStep2DSplitZalesak_newThinc_bounded`,
  `advectionStep2DSplitZalesak_newThinc_bounded_witness`,
  `advectionStep2DSplitZalesak_thinc_undershoot`, `cellAverage2D`, `cellAverage2D_def`,
  `cellAverage2D_zalesakSlottedDisk_mem_Icc`, `cellAverage2D_zalesakSlottedDisk_zero_of_row_out`,
  `cellAverage2D_zalesakSlottedDisk_zero_of_col_out`,
  `zalesakSlottedDisk_advectionStep2DSplitZalesak_thinc_vs_newThinc`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Section 4 (2D Zalesak slotted-disk rotation
test).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

section ZalesakBenchmark

/-- Solid-body rotation velocity field $(u, v) = (-\omega(y - y_0), \omega(x - x_0))$ for the 2D
Zalesak slotted-disk rotation test. -/
@[expose] def zalesakVelocity (ω x₀ y₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-ω * (p.2 - y₀), ω * (p.1 - x₀))

theorem zalesakVelocity_def (ω x₀ y₀ : ℝ) (p : ℝ × ℝ) :
    zalesakVelocity ω x₀ y₀ p = (-ω * (p.2 - y₀), ω * (p.1 - x₀)) := rfl

/-- Exact divergence-free property $\partial_x u + \partial_y v = 0$ of `zalesakVelocity`. -/
theorem zalesakVelocity_div_free (ω x₀ y₀ x y : ℝ) :
    deriv (fun x' ↦ (zalesakVelocity ω x₀ y₀ (x', y)).1) x +
      deriv (fun y' ↦ (zalesakVelocity ω x₀ y₀ (x, y')).2) y = 0 := by
  simp [zalesakVelocity_def]

/-- Initial indicator profile of Zalesak's slotted disk centered at `(x₀, y₀)` of radius `R` with
vertical slot of half-width `slotHalfWidth` extending up to `slotTop`. -/
@[expose]
noncomputable def zalesakSlottedDisk (x₀ y₀ R slotHalfWidth slotTop : ℝ) (p : ℝ × ℝ) : ℝ :=
  if (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 ≤ R ^ 2 ∧
      ¬ (|p.1 - x₀| ≤ slotHalfWidth ∧ p.2 ≤ slotTop) then
    1
  else 0

theorem zalesakSlottedDisk_def (x₀ y₀ R slotHalfWidth slotTop : ℝ) (p : ℝ × ℝ) :
    zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop p =
      if (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 ≤ R ^ 2 ∧
          ¬ (|p.1 - x₀| ≤ slotHalfWidth ∧ p.2 ≤ slotTop) then
        1
      else 0 := rfl

/-- Zalesak's slotted-disk initial indicator takes values in `[0, 1]` everywhere. -/
theorem zalesakSlottedDisk_mem_Icc (x₀ y₀ R slotHalfWidth slotTop : ℝ) (p : ℝ × ℝ) :
    zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [zalesakSlottedDisk_def]
  split_ifs <;> norm_num

/-- Dimensionally split 2D finite-volume advection step (`x`-sweep at Courant number `cx` with
reconstruction `Rx`, followed by `y`-sweep at Courant number `cy` with reconstruction `Ry`). -/
@[expose] def advectionStep2DSplit (cx cy : ℝ) (Rx Ry : (ℤ → ℝ) → ℤ → ℝ)
    (φ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  advectionSchemeStep cy Ry (fun j ↦ advectionSchemeStep cx Rx (fun i ↦ φ (i, j)) p.1) p.2

theorem advectionStep2DSplit_def (cx cy : ℝ) (Rx Ry : (ℤ → ℝ) → ℤ → ℝ)
    (φ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    advectionStep2DSplit cx cy Rx Ry φ p =
      advectionSchemeStep cy Ry (fun j ↦ advectionSchemeStep cx Rx (fun i ↦ φ (i, j)) p.1) p.2 :=
  rfl

/-- Directional `x`-sweep boundedness preservation for `newThincRecon 2` at Courant number
`cx = 2 / 5`: along any row `j` containing a perfect isolated discontinuity at `i₀`, the `x`-sweep
satisfies `SatisfiesConvectionBoundedness` and keeps every cell in `[φ (i₀ - 1, j), φ (i₀ + 1, j)]`.
-/
theorem advectionStep2DSplit_xSweep_bounded {φ : ℤ × ℤ → ℝ} {i₀ j : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity (fun i ↦ φ (i, j)) i₀) :
    SatisfiesConvectionBoundedness (fun i ↦ φ (i, j))
      (fun i ↦ advectionSchemeStep (2 / 5) (newThincRecon 2) (fun k ↦ φ (k, j)) i) i₀ :=
  newThinc_satisfiesConvectionBoundedness (by norm_num) (by norm_num) le_rfl hφ

/-- Directional `y`-sweep boundedness preservation for `advectionStep2DSplit` with `Ry =
newThincRecon 2` at Courant number `cy = 2 / 5`: whenever the intermediate `x`-sweep column `i₀`
has a perfect isolated discontinuity at `j₀`, the full 2D split update satisfies
`SatisfiesConvectionBoundedness` along column `i₀`. -/
theorem advectionStep2DSplit_ySweep_bounded (cx : ℝ) (Rx : (ℤ → ℝ) → ℤ → ℝ)
    {φ : ℤ × ℤ → ℝ} {i₀ j₀ : ℤ}
    (hX : IsPerfectIsolatedDiscontinuity
      (fun j ↦ advectionSchemeStep cx Rx (fun i ↦ φ (i, j)) i₀) j₀) :
    SatisfiesConvectionBoundedness
      (fun j ↦ advectionSchemeStep cx Rx (fun i ↦ φ (i, j)) i₀)
      (fun j ↦ advectionStep2DSplit cx (2 / 5) Rx (newThincRecon 2) φ (i₀, j)) j₀ := by
  have hEq : (fun j ↦ advectionStep2DSplit cx (2 / 5) Rx (newThincRecon 2) φ (i₀, j)) =
      advectionSchemeStep (2 / 5) (newThincRecon 2)
        (fun j ↦ advectionSchemeStep cx Rx (fun i ↦ φ (i, j)) i₀) := rfl
  rw [hEq]
  exact newThinc_satisfiesConvectionBoundedness (by norm_num) (by norm_num) le_rfl hX

/-- Full 2D split directional boundedness and global range preservation for `newThincRecon 2` at
`cx = 2 / 5` and `cy = 2 / 5`: if every row `j` has an isolated discontinuity at `i₀` within
`[m, M]` and column `i₀` of the `x`-sweep has an isolated discontinuity at `j₀`, then both sweeps
satisfy `SatisfiesConvectionBoundedness` and every updated cell `(i₀, j)` stays in `[m, M]`. -/
theorem advectionStep2DSplit_newThinc_bounded {φ : ℤ × ℤ → ℝ} {i₀ j₀ : ℤ} {m M : ℝ}
    (hx : ∀ j, IsPerfectIsolatedDiscontinuity (fun i ↦ φ (i, j)) i₀)
    (hbounds : ∀ j, φ (i₀ - 1, j) ∈ Set.Icc m M ∧ φ (i₀ + 1, j) ∈ Set.Icc m M)
    (hy : IsPerfectIsolatedDiscontinuity
      (fun j ↦ advectionSchemeStep (2 / 5) (newThincRecon 2) (fun i ↦ φ (i, j)) i₀) j₀) :
    (∀ j, SatisfiesConvectionBoundedness (fun i ↦ φ (i, j))
      (fun i ↦ advectionSchemeStep (2 / 5) (newThincRecon 2) (fun k ↦ φ (k, j)) i) i₀) ∧
      SatisfiesConvectionBoundedness
        (fun j ↦ advectionSchemeStep (2 / 5) (newThincRecon 2) (fun i ↦ φ (i, j)) i₀)
        (fun j ↦ advectionStep2DSplit (2 / 5) (2 / 5)
          (newThincRecon 2) (newThincRecon 2) φ (i₀, j)) j₀ ∧
      (∀ j, advectionStep2DSplit (2 / 5) (2 / 5)
        (newThincRecon 2) (newThincRecon 2) φ (i₀, j) ∈ Set.Icc m M) := by
  have hx_cb : ∀ j, SatisfiesConvectionBoundedness (fun i ↦ φ (i, j))
      (fun i ↦ advectionSchemeStep (2 / 5) (newThincRecon 2) (fun k ↦ φ (k, j)) i) i₀ :=
    fun j ↦ advectionStep2DSplit_xSweep_bounded (hx j)
  have hy_cb := advectionStep2DSplit_ySweep_bounded (2 / 5) (newThincRecon 2) hy
  refine ⟨hx_cb, hy_cb, fun j ↦ ?_⟩
  have h_no := hy_cb.no_overshoot_undershoot hy j
  have h_jm1 := (hx_cb (j₀ - 1)).no_overshoot_undershoot (hx (j₀ - 1)) i₀
  have h_jp1 := (hx_cb (j₀ + 1)).no_overshoot_undershoot (hx (j₀ + 1)) i₀
  exact ⟨(hbounds (j₀ - 1)).1.1.trans (h_jm1.1.trans h_no.1),
    h_no.2.trans (h_jp1.2.trans (hbounds (j₀ + 1)).2.2)⟩

/-- Concrete 2D constant-CFL split comparison at `cx = 2 / 5, cy = 2 / 5` and $\beta = 2.0$ on an
extruded 1D isolated step profile taking values in `[0, 1]`: `newThincRecon 2` preserves `[0, 1]`
everywhere, while `thincRecon 2` produces a strict negative undershoot at `(0, 0)`. -/
theorem advectionStep2DSplit_thinc_undershoot :
    let φ : ℤ × ℤ → ℝ := fun p ↦ isolatedDiscontinuityProfile 0 (1 / 10) 1 0 p.1
    (∀ p, φ p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, advectionStep2DSplit (2 / 5) (2 / 5)
        (newThincRecon 2) (newThincRecon 2) φ p ∈ Set.Icc (0 : ℝ) 1) ∧
      advectionStep2DSplit (2 / 5) (2 / 5) (thincRecon 2) (thincRecon 2) φ (0, 0) < 0 := by
  intro φ
  have hφ_row : ∀ j, IsPerfectIsolatedDiscontinuity (fun i ↦ φ (i, j)) 0 :=
    fun _ ↦ isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile
      (by norm_num) (by norm_num) 0
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · exact (hφ_row p.2).mem_Icc p.1
  · have hX_const : ∀ i j,
        advectionSchemeStep (2 / 5) (newThincRecon 2) (fun k ↦ φ (k, j)) i =
        advectionSchemeStep (2 / 5) (newThincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) i := fun _ _ ↦ rfl
    have hy_step : advectionStep2DSplit (2 / 5) (2 / 5)
        (newThincRecon 2) (newThincRecon 2) φ p =
        advectionSchemeStep (2 / 5) (newThincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) p.1 := by
      rw [advectionStep2DSplit_def]
      simp only [hX_const]
      rw [advectionSchemeStep_def, advectionStep_def,
        isConstantConsistent_newThincRecon 2 _ p.2,
        isConstantConsistent_newThincRecon 2 _ (p.2 - 1), sub_self, mul_zero, sub_zero]
    rw [hy_step]
    have hcb := advectionStep2DSplit_xSweep_bounded (hφ_row p.2)
    have hno := hcb.no_overshoot_undershoot (hφ_row p.2) p.1
    simpa [φ] using hno
  · have hX_const : ∀ j,
        advectionSchemeStep (2 / 5) (thincRecon 2) (fun i ↦ φ (i, j)) 0 =
        advectionSchemeStep (2 / 5) (thincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 := fun _ ↦ rfl
    have hy_step : advectionStep2DSplit (2 / 5) (2 / 5) (thincRecon 2) (thincRecon 2) φ (0, 0) =
        advectionSchemeStep (2 / 5) (thincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 := by
      rw [advectionStep2DSplit_def]
      simp only [hX_const]
      rw [advectionSchemeStep_def, advectionStep_def,
        isConstantConsistent_thincRecon 2 _ (0 : ℤ),
        isConstantConsistent_thincRecon 2 _ ((0 : ℤ) - 1), sub_self, mul_zero, sub_zero]
    rw [hy_step]
    exact thinc_beta20_cfl04_overshoot.2

/-- Spatially varying dimensionally split 2D finite-volume advection step driven by the solid-body
rotation velocity field `zalesakVelocity ω x₀ y₀` on grid spacing `h` and time step `dt`: along
each row `j`, `(zalesakVelocity ω x₀ y₀ (x, j * h)).1` is constant in `x`, and along each column
`i`, `(zalesakVelocity ω x₀ y₀ (i * h, y)).2` is constant in `y`. -/
@[expose] noncomputable def advectionStep2DSplitZalesak (ω x₀ y₀ h dt : ℝ)
    (Rx Ry : (ℤ → ℝ) → ℤ → ℝ) (φ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  let cx : ℤ → ℝ := fun j ↦ (zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h
  let cy : ℤ → ℝ := fun i ↦ (zalesakVelocity ω x₀ y₀ ((i : ℝ) * h, 0)).2 * dt / h
  advectionSchemeStep (cy p.1) Ry
    (fun j ↦ advectionSchemeStep (cx j) Rx (fun i ↦ φ (i, j)) p.1) p.2

theorem advectionStep2DSplitZalesak_def (ω x₀ y₀ h dt : ℝ) (Rx Ry : (ℤ → ℝ) → ℤ → ℝ)
    (φ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    advectionStep2DSplitZalesak ω x₀ y₀ h dt Rx Ry φ p =
      advectionSchemeStep ((zalesakVelocity ω x₀ y₀ ((p.1 : ℝ) * h, 0)).2 * dt / h) Ry
        (fun j ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h) Rx
          (fun i ↦ φ (i, j)) p.1) p.2 :=
  rfl

/-- Full 2D split directional boundedness and range preservation for `newThincRecon 2` under
`advectionStep2DSplitZalesak` on a finite row window `j ∈ Set.Icc jMin jMax`: whenever every row
`j ∈ Set.Icc jMin jMax` has positive `x`-CFL `≤ 2 / 5` with an isolated discontinuity at `i₀` in
`[m, M]`, rows outside `Set.Icc jMin jMax` are constant along `x` in `[m, M]`, and column `i₀` has
positive `y`-CFL `≤ 2 / 5` with an intermediate `x`-sweep isolated discontinuity at `j₀`, both
sweeps satisfy `SatisfiesConvectionBoundedness` and every updated cell `(i₀, j)` stays in
`[m, M]`. -/
theorem advectionStep2DSplitZalesak_newThinc_bounded {ω x₀ y₀ h dt : ℝ}
    {φ : ℤ × ℤ → ℝ} {i₀ j₀ jMin jMax : ℤ} {m M : ℝ}
    (hcx : ∀ j ∈ Set.Icc jMin jMax,
      0 < (zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h ∧
      (zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h ≤ 2 / 5)
    (hcy : 0 < (zalesakVelocity ω x₀ y₀ ((i₀ : ℝ) * h, 0)).2 * dt / h ∧
      (zalesakVelocity ω x₀ y₀ ((i₀ : ℝ) * h, 0)).2 * dt / h ≤ 2 / 5)
    (hx : ∀ j ∈ Set.Icc jMin jMax, IsPerfectIsolatedDiscontinuity (fun i ↦ φ (i, j)) i₀)
    (hx_const : ∀ j, j ∉ Set.Icc jMin jMax →
      (∀ i, φ (i, j) = φ (i₀, j)) ∧ φ (i₀, j) ∈ Set.Icc m M)
    (hbounds : ∀ j ∈ Set.Icc jMin jMax,
      φ (i₀ - 1, j) ∈ Set.Icc m M ∧ φ (i₀ + 1, j) ∈ Set.Icc m M)
    (hy : IsPerfectIsolatedDiscontinuity
      (fun j ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h)
        (newThincRecon 2) (fun i ↦ φ (i, j)) i₀) j₀) :
    (∀ j ∈ Set.Icc jMin jMax, SatisfiesConvectionBoundedness (fun i ↦ φ (i, j))
      (fun i ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h)
        (newThincRecon 2) (fun k ↦ φ (k, j)) i) i₀) ∧
      SatisfiesConvectionBoundedness
        (fun j ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h)
          (newThincRecon 2) (fun i ↦ φ (i, j)) i₀)
        (fun j ↦ advectionStep2DSplitZalesak ω x₀ y₀ h dt
          (newThincRecon 2) (newThincRecon 2) φ (i₀, j)) j₀ ∧
      (∀ j, advectionStep2DSplitZalesak ω x₀ y₀ h dt
        (newThincRecon 2) (newThincRecon 2) φ (i₀, j) ∈ Set.Icc m M) := by
  have hx_cb : ∀ j ∈ Set.Icc jMin jMax, SatisfiesConvectionBoundedness (fun i ↦ φ (i, j))
      (fun i ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h)
        (newThincRecon 2) (fun k ↦ φ (k, j)) i) i₀ := fun j hj ↦
    newThinc_satisfiesConvectionBoundedness (by norm_num) (hcx j hj).1 (hcx j hj).2 (hx j hj)
  have hy_cb : SatisfiesConvectionBoundedness
      (fun j ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h)
        (newThincRecon 2) (fun i ↦ φ (i, j)) i₀)
      (fun j ↦ advectionStep2DSplitZalesak ω x₀ y₀ h dt
        (newThincRecon 2) (newThincRecon 2) φ (i₀, j)) j₀ := by
    have hEq :
        (fun j ↦ advectionStep2DSplitZalesak ω x₀ y₀ h dt
          (newThincRecon 2) (newThincRecon 2) φ (i₀, j)) =
        advectionSchemeStep ((zalesakVelocity ω x₀ y₀ ((i₀ : ℝ) * h, 0)).2 * dt / h)
          (newThincRecon 2)
          (fun j ↦ advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (j : ℝ) * h)).1 * dt / h)
            (newThincRecon 2) (fun i ↦ φ (i, j)) i₀) := rfl
    rw [hEq]
    exact newThinc_satisfiesConvectionBoundedness (by norm_num) hcy.1 hcy.2 hy
  have hX_mem : ∀ k : ℤ,
      advectionSchemeStep ((zalesakVelocity ω x₀ y₀ (0, (k : ℝ) * h)).1 * dt / h)
        (newThincRecon 2) (fun i ↦ φ (i, k)) i₀ ∈ Set.Icc m M := by
    intro k
    by_cases hk : k ∈ Set.Icc jMin jMax
    · have hno := (hx_cb k hk).no_overshoot_undershoot (hx k hk) i₀
      exact ⟨(hbounds k hk).1.1.trans hno.1, hno.2.trans (hbounds k hk).2.2⟩
    · have hrow : (fun i ↦ φ (i, k)) = fun _ ↦ φ (i₀, k) := funext (hx_const k hk).1
      rw [hrow, advectionSchemeStep_def, advectionStep_def,
        isConstantConsistent_newThincRecon 2 _ i₀,
        isConstantConsistent_newThincRecon 2 _ (i₀ - 1), sub_self, mul_zero, sub_zero]
      exact (hx_const k hk).2
  refine ⟨hx_cb, hy_cb, fun j ↦ ?_⟩
  have h_no := hy_cb.no_overshoot_undershoot hy j
  exact ⟨(hX_mem (j₀ - 1)).1.trans h_no.1, h_no.2.trans (hX_mem (j₀ + 1)).2⟩

private lemma newThincNVD_two_tenth_eq : newThincNVD 2 (1 / 10) = 1 / 4 := by
  rw [newThincNVD_def]
  have hgt : (5 / 2 : ℝ) * (1 / 10) < thincNVD 2 (1 / 10) := by
    linarith [thincNVD_two_tenth_gt]
  rw [min_eq_right hgt.le]
  norm_num

/-- Non-vacuity witness for `advectionStep2DSplitZalesak_newThinc_bounded` with strictly varying
Zalesak velocity `(ω, x₀, y₀, h, dt) = (1, -1, 2, 1, 1 / 5)` across two non-constant rows
`j ∈ Set.Icc 0 1` (`cx 0 = 2 / 5 ≠ 1 / 5 = cx 1`) and column `i₀ = 0` (`cy 0 = 1 / 5`). -/
theorem advectionStep2DSplitZalesak_newThinc_bounded_witness :
    let φ : ℤ × ℤ → ℝ := fun p ↦
      if p.2 ≤ -1 then 0
      else if p.2 = 0 then isolatedDiscontinuityProfile 0 (1 / 10) 1 0 p.1
      else if p.2 = 1 then isolatedDiscontinuityProfile 0 (1 / 2) 1 0 p.1
      else 1
    (∀ j ∈ Set.Icc (0 : ℤ) 1, SatisfiesConvectionBoundedness (fun i ↦ φ (i, j))
      (fun i ↦ advectionSchemeStep ((zalesakVelocity 1 (-1) 2 (0, (j : ℝ) * 1)).1 * (1 / 5) / 1)
        (newThincRecon 2) (fun k ↦ φ (k, j)) i) 0) ∧
      SatisfiesConvectionBoundedness
        (fun j ↦ advectionSchemeStep ((zalesakVelocity 1 (-1) 2 (0, (j : ℝ) * 1)).1 * (1 / 5) / 1)
          (newThincRecon 2) (fun i ↦ φ (i, j)) 0)
        (fun j ↦ advectionStep2DSplitZalesak 1 (-1) 2 1 (1 / 5)
          (newThincRecon 2) (newThincRecon 2) φ (0, j)) 1 ∧
      (∀ j, advectionStep2DSplitZalesak 1 (-1) 2 1 (1 / 5)
        (newThincRecon 2) (newThincRecon 2) φ (0, j) ∈ Set.Icc (0 : ℝ) 1) := by
  intro φ
  have hiso0 : IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 :=
    isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0
  have hiso1 : IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile 0 (1 / 2) 1 0) 0 :=
    isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0
  have hcx0 : (zalesakVelocity 1 (-1) 2 (0, ((0 : ℤ) : ℝ) * 1)).1 * (1 / 5) / 1 = 2 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  have hcx1 : (zalesakVelocity 1 (-1) 2 (0, ((1 : ℤ) : ℝ) * 1)).1 * (1 / 5) / 1 = 1 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  have hcx : ∀ j ∈ Set.Icc (0 : ℤ) 1,
      0 < (zalesakVelocity 1 (-1) 2 (0, (j : ℝ) * 1)).1 * (1 / 5) / 1 ∧
      (zalesakVelocity 1 (-1) 2 (0, (j : ℝ) * 1)).1 * (1 / 5) / 1 ≤ 2 / 5 := by
    intro j hj
    have hj01 : j = 0 ∨ j = 1 := by rw [Set.mem_Icc] at hj; omega
    rcases hj01 with rfl | rfl
    · rw [hcx0]; norm_num
    · rw [hcx1]; norm_num
  have hcy : 0 < (zalesakVelocity 1 (-1) 2 (((0 : ℤ) : ℝ) * 1, 0)).2 * (1 / 5) / 1 ∧
      (zalesakVelocity 1 (-1) 2 (((0 : ℤ) : ℝ) * 1, 0)).2 * (1 / 5) / 1 ≤ 2 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  have hrow0 : (fun i ↦ φ (i, 0)) = isolatedDiscontinuityProfile 0 (1 / 10) 1 0 := by
    ext i; dsimp only [φ]; simp
  have hrow1 : (fun i ↦ φ (i, 1)) = isolatedDiscontinuityProfile 0 (1 / 2) 1 0 := by
    ext i; dsimp only [φ]; simp
  have hx : ∀ j ∈ Set.Icc (0 : ℤ) 1, IsPerfectIsolatedDiscontinuity (fun i ↦ φ (i, j)) 0 := by
    intro j hj
    have hj01 : j = 0 ∨ j = 1 := by rw [Set.mem_Icc] at hj; omega
    rcases hj01 with rfl | rfl
    · simpa [hrow0] using hiso0
    · simpa [hrow1] using hiso1
  have hx_const : ∀ j, j ∉ Set.Icc (0 : ℤ) 1 →
      (∀ i, φ (i, j) = φ (0, j)) ∧ φ (0, j) ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    rw [Set.mem_Icc] at hj
    by_cases hj_le : j ≤ -1
    · refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [φ]; simp [hj_le]
      · dsimp only [φ]; simp [hj_le]
    · have hj_ge : 2 ≤ j := by omega
      have h1 : ¬ (j ≤ -1) := by omega
      have h2 : j ≠ 0 := by omega
      have h3 : j ≠ 1 := by omega
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [φ]; simp [h1, h2, h3]
      · dsimp only [φ]; simp [h1, h2, h3]
  have hbounds : ∀ j ∈ Set.Icc (0 : ℤ) 1,
      φ (0 - 1, j) ∈ Set.Icc (0 : ℝ) 1 ∧ φ (0 + 1, j) ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    have hj01 : j = 0 ∨ j = 1 := by rw [Set.mem_Icc] at hj; omega
    rcases hj01 with rfl | rfl
    · have hm1 : φ (0 - 1, 0) = 0 := by
        simpa using congrArg (fun f : ℤ → ℝ ↦ f (0 - 1)) hrow0
      have hp1 : φ (0 + 1, 0) = 1 := by
        simpa using congrArg (fun f : ℤ → ℝ ↦ f (0 + 1)) hrow0
      rw [hm1, hp1]; norm_num
    · have hm1 : φ (0 - 1, 1) = 0 := by
        simpa using congrArg (fun f : ℤ → ℝ ↦ f (0 - 1)) hrow1
      have hp1 : φ (0 + 1, 1) = 1 := by
        simpa using congrArg (fun f : ℤ → ℝ ↦ f (0 + 1)) hrow1
      rw [hm1, hp1]; norm_num
  set X : ℤ → ℝ := fun j ↦
    advectionSchemeStep ((zalesakVelocity 1 (-1) 2 (0, (j : ℝ) * 1)).1 * (1 / 5) / 1)
      (newThincRecon 2) (fun i ↦ φ (i, j)) 0
  have hX_neg : ∀ j ≤ (-1 : ℤ), X j = 0 := by
    intro j hj
    have hrow : (fun i ↦ φ (i, j)) = fun _ ↦ (0 : ℝ) := by
      ext i; dsimp only [φ]; simp [hj]
    dsimp only [X]
    rw [hrow, advectionSchemeStep_def, advectionStep_def,
      isConstantConsistent_newThincRecon 2 _ (0 : ℤ),
      isConstantConsistent_newThincRecon 2 _ ((0 : ℤ) - 1), sub_self, mul_zero, sub_zero]
  have hX_pos : ∀ j ≥ (2 : ℤ), X j = 1 := by
    intro j hj
    have h1 : ¬ (j ≤ -1) := by omega
    have h2 : j ≠ 0 := by omega
    have h3 : j ≠ 1 := by omega
    have hrow : (fun i ↦ φ (i, j)) = fun _ ↦ (1 : ℝ) := by
      ext i; dsimp only [φ]; simp [h1, h2, h3]
    dsimp only [X]
    rw [hrow, advectionSchemeStep_def, advectionStep_def,
      isConstantConsistent_newThincRecon 2 _ (0 : ℤ),
      isConstantConsistent_newThincRecon 2 _ ((0 : ℤ) - 1), sub_self, mul_zero, sub_zero]
  have hX0 : X 0 = 0 := by
    dsimp only [X]
    rw [hcx0, hrow0, advectionSchemeStep_def, advectionStep_def]
    obtain ⟨hHalfL, _, hNVD⟩ := newThincRecon_isolatedDiscontinuity (β := 2) (by norm_num) hiso0
    have hm1 : isolatedDiscontinuityProfile 0 (1 / 10) 1 0 (0 - 1) = 0 :=
      isolatedDiscontinuityProfile_of_le 0 (1 / 10) 1 le_rfl
    have hp1 : isolatedDiscontinuityProfile 0 (1 / 10) 1 0 (0 + 1) = 1 :=
      isolatedDiscontinuityProfile_of_ge 0 (1 / 10) 1 le_rfl
    have havg : normalisedCellAvg (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 = 1 / 10 := by
      rw [normalisedCellAvg_isolatedDiscontinuityProfile]; ring
    have hR0 : newThincRecon 2 (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 = 1 / 4 := by
      have hval := interfaceVal_eq_of_normalised hiso0.left_lt_right.ne
        (φHalf := newThincRecon 2 (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0)
      rw [hNVD, havg, newThincNVD_two_tenth_eq, hm1, hp1] at hval
      linarith
    have hRm1 : newThincRecon 2 (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) (0 - 1) = 0 := by
      rw [hHalfL (0 - 1) le_rfl, hm1]
    rw [isolatedDiscontinuityProfile_self, hR0, hRm1]
    norm_num
  have hX1_cb : SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 2) 1 0)
      (advectionSchemeStep (1 / 5) (newThincRecon 2)
        (isolatedDiscontinuityProfile 0 (1 / 2) 1 0)) 0 :=
    newThinc_satisfiesConvectionBoundedness (by norm_num) (by norm_num) (by norm_num) hiso1
  have hX1_ge0 : 0 ≤ X 1 := by
    dsimp only [X]; rw [hcx1, hrow1]
    simpa using (hX1_cb.no_overshoot_undershoot hiso1 0).1
  have hX1_lt1 : X 1 < 1 := by
    dsimp only [X]; rw [hcx1, hrow1]
    have hlt : advectionSchemeStep (1 / 5) (newThincRecon 2)
        (isolatedDiscontinuityProfile 0 (1 / 2) 1 0) 0 <
        advectionSchemeStep (1 / 5) (newThincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 2) 1 0) 1 := by
      simpa using hX1_cb.2.2.1
    have hle1 : advectionSchemeStep (1 / 5) (newThincRecon 2)
        (isolatedDiscontinuityProfile 0 (1 / 2) 1 0) 1 ≤ 1 := by
      simpa using (hX1_cb.no_overshoot_undershoot hiso1 1).2
    exact lt_of_lt_of_le hlt hle1
  have hy : IsPerfectIsolatedDiscontinuity X 1 := by
    have h1m1 : (1 : ℤ) - 1 = 0 := by omega
    have h1p1 : (1 : ℤ) + 1 = 2 := by omega
    rw [isPerfectIsolatedDiscontinuity_iff]
    refine ⟨fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [h1m1, hX0]
      rcases eq_or_lt_of_le hj with hj0 | hj_lt
      · rw [hj0, h1m1, hX0]
      · exact hX_neg j (by omega)
    · rw [h1m1, hX0]; exact hX1_ge0
    · rw [h1p1, hX_pos 2 le_rfl]; exact hX1_lt1
    · rw [h1p1, hX_pos j hj, hX_pos 2 le_rfl]
  exact advectionStep2DSplitZalesak_newThinc_bounded hcx hcy hx hx_const hbounds hy

/-- Concrete Zalesak-velocity-coupled 2D split comparison at `(ω, x₀, y₀, h, dt) = (1, -1, 2, 1,
1 / 5)` (with positive local CFLs `cx 0 = 2 / 5`, `cx 1 = 1 / 5`, `cy 0 = 1 / 5` on every
non-constant row and column) and $\beta = 2.0$ on a non-separable 2D profile in `[0, 1]`:
`newThincRecon 2` keeps every cell `(0, j)` in `[0, 1]`, while `thincRecon 2` produces a strict
negative undershoot at `(0, 0)`. -/
theorem advectionStep2DSplitZalesak_thinc_undershoot :
    let φ : ℤ × ℤ → ℝ := fun p ↦
      if p.2 ≤ -1 then 0
      else if p.2 = 0 then isolatedDiscontinuityProfile 0 (1 / 10) 1 0 p.1
      else if p.2 = 1 then isolatedDiscontinuityProfile 0 (1 / 2) 1 0 p.1
      else 1
    (∀ p, φ p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, advectionStep2DSplitZalesak 1 (-1) 2 1 (1 / 5)
        (newThincRecon 2) (newThincRecon 2) φ (0, j) ∈ Set.Icc (0 : ℝ) 1) ∧
      advectionStep2DSplitZalesak 1 (-1) 2 1 (1 / 5)
        (thincRecon 2) (thincRecon 2) φ (0, 0) < 0 := by
  intro φ
  have hiso0 : IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 :=
    isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0
  have hiso1 : IsPerfectIsolatedDiscontinuity (isolatedDiscontinuityProfile 0 (1 / 2) 1 0) 0 :=
    isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0
  have hmem : ∀ p, φ p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    dsimp only [φ]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hiso0.mem_Icc p.1
    · exact hiso1.mem_Icc p.1
    · exact ⟨zero_le_one, le_rfl⟩
  have hnew_mem : ∀ j, advectionStep2DSplitZalesak 1 (-1) 2 1 (1 / 5)
      (newThincRecon 2) (newThincRecon 2) φ (0, j) ∈ Set.Icc (0 : ℝ) 1 :=
    advectionStep2DSplitZalesak_newThinc_bounded_witness.2.2
  have hcx0 : (zalesakVelocity 1 (-1) 2 (0, ((0 : ℤ) : ℝ) * 1)).1 * (1 / 5) / 1 = 2 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  have hcx1 : (zalesakVelocity 1 (-1) 2 (0, ((1 : ℤ) : ℝ) * 1)).1 * (1 / 5) / 1 = 1 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  have hcy0 : (zalesakVelocity 1 (-1) 2 (((0 : ℤ) : ℝ) * 1, 0)).2 * (1 / 5) / 1 = 1 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  set Y : ℤ → ℝ := fun j ↦
    advectionSchemeStep ((zalesakVelocity 1 (-1) 2 (0, (j : ℝ) * 1)).1 * (1 / 5) / 1)
      (thincRecon 2) (fun i ↦ φ (i, j)) 0
  have hY_neg : ∀ j ≤ (-1 : ℤ), Y j = 0 := by
    intro j hj
    have hrow : (fun i ↦ φ (i, j)) = fun _ ↦ (0 : ℝ) := by
      ext i; dsimp only [φ]; simp [hj]
    dsimp only [Y]
    rw [hrow, advectionSchemeStep_def, advectionStep_def,
      isConstantConsistent_thincRecon 2 _ (0 : ℤ),
      isConstantConsistent_thincRecon 2 _ ((0 : ℤ) - 1), sub_self, mul_zero, sub_zero]
  have hY0_row : (fun i ↦ φ (i, 0)) = isolatedDiscontinuityProfile 0 (1 / 10) 1 0 := by
    ext i; dsimp only [φ]; simp
  have hY1_row : (fun i ↦ φ (i, 1)) = isolatedDiscontinuityProfile 0 (1 / 2) 1 0 := by
    ext i; dsimp only [φ]; simp
  have hY0_lt : Y 0 < 0 := by
    dsimp only [Y]; rw [hcx0, hY0_row]
    exact thinc_beta20_cfl04_overshoot.2
  have hY1_ge0 : 0 ≤ Y 1 := by
    dsimp only [Y]; rw [hcx1, hY1_row]
    exact (thinc_beta20_cfl02_bounded hiso1).no_overshoot_undershoot hiso1 0 |>.1
  have hYm2 : Y (-2) = 0 := hY_neg (-2) (by decide)
  have hYm1 : Y (-1) = 0 := hY_neg (-1) le_rfl
  have hRm1 : thincRecon 2 Y (-1) = 0 := by
    rw [thincRecon_def]
    split_ifs with hmon
    · exfalso
      have hidx1 : (-1 : ℤ) - 1 = -2 := by omega
      have hidx2 : (-1 : ℤ) + 1 = 0 := by omega
      rw [hidx1, hidx2, hYm2, hYm1] at hmon
      rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hY0_lt]
    · exact hYm1
  have hR0 : thincRecon 2 Y 0 = Y 0 := by
    rw [thincRecon_def]
    split_ifs with hmon
    · exfalso
      have hidx1 : (0 : ℤ) - 1 = -1 := by omega
      have hidx2 : (0 : ℤ) + 1 = 1 := by omega
      rw [hidx1, hidx2, hYm1] at hmon
      rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hY0_lt, hY1_ge0]
    · rfl
  have hcol_old_lt :
      advectionStep2DSplitZalesak 1 (-1) 2 1 (1 / 5)
        (thincRecon 2) (thincRecon 2) φ (0, 0) < 0 := by
    rw [advectionStep2DSplitZalesak_def]; dsimp only; rw [hcy0]
    change advectionSchemeStep (1 / 5) (thincRecon 2) Y 0 < 0
    have h0m1 : (0 : ℤ) - 1 = -1 := by omega
    rw [advectionSchemeStep_def, advectionStep_def, h0m1, hR0, hRm1]
    linarith [hY0_lt]
  exact ⟨hmem, hnew_mem, hcol_old_lt⟩

/-- Uniform 2D finite-volume cell average over `[x_{i-1/2}, x_{i+1/2}] × [y_{j-1/2}, y_{j+1/2}]`
of grid spacing `h`. -/
@[expose] noncomputable def cellAverage2D (h : ℝ) (f : ℝ × ℝ → ℝ) (p : ℤ × ℤ) : ℝ :=
  cellAverageInt h (fun x ↦ cellAverageInt h (fun y ↦ f (x, y)) p.2) p.1

theorem cellAverage2D_def (h : ℝ) (f : ℝ × ℝ → ℝ) (p : ℤ × ℤ) :
    cellAverage2D h f p =
      cellAverageInt h (fun x ↦ cellAverageInt h (fun y ↦ f (x, y)) p.2) p.1 := rfl

private lemma measurable_zalesakSlottedDisk (x₀ y₀ R slotHalfWidth slotTop : ℝ) :
    Measurable (zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop) := by
  have hdisk : MeasurableSet {p : ℝ × ℝ | (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 ≤ R ^ 2} :=
    measurableSet_le
      (((measurable_fst.sub measurable_const).pow_const 2).add
        ((measurable_snd.sub measurable_const).pow_const 2))
      measurable_const
  have hslot : MeasurableSet {p : ℝ × ℝ | |p.1 - x₀| ≤ slotHalfWidth ∧ p.2 ≤ slotTop} :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_const))
      measurable_const).inter (measurableSet_le measurable_snd measurable_const)
  have hset : MeasurableSet {p : ℝ × ℝ | (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 ≤ R ^ 2 ∧
      ¬ (|p.1 - x₀| ≤ slotHalfWidth ∧ p.2 ≤ slotTop)} :=
    hdisk.inter hslot.compl
  have hfn : zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop =
      fun p ↦ if p ∈ {p : ℝ × ℝ | (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2 ≤ R ^ 2 ∧
          ¬ (|p.1 - x₀| ≤ slotHalfWidth ∧ p.2 ≤ slotTop)} then (1 : ℝ) else 0 := by
    ext p; rfl
  rw [hfn]
  exact measurable_const.ite hset measurable_const

private lemma intervalIntegrable_zalesakSlice {x₀ y₀ R slotHalfWidth slotTop : ℝ}
    (x a b : ℝ) :
    IntervalIntegrable (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y))
      MeasureTheory.volume a b := by
  have hm : Measurable (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) :=
    (measurable_zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop).comp
      (measurable_const.prodMk measurable_id)
  have hc := intervalIntegrable_const (μ := MeasureTheory.volume) (a := a) (b := b) (c := (1 : ℝ))
  have hbd : ∀ y : ℝ, ‖zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)‖ ≤ (1 : ℝ) := by
    intro y
    have hmem := zalesakSlottedDisk_mem_Icc x₀ y₀ R slotHalfWidth slotTop (x, y)
    rw [Real.norm_of_nonneg hmem.1]
    exact hmem.2
  exact ⟨hc.1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd),
    hc.2.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbd)⟩

private lemma intervalIntegrable_zalesakCellAvgY {h x₀ y₀ R slotHalfWidth slotTop : ℝ}
    (hh : 0 < h) (j : ℤ) (a b : ℝ) :
    IntervalIntegrable
      (fun x ↦ cellAverageInt h
        (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) j)
      MeasureTheory.volume a b := by
  have hsm : MeasureTheory.StronglyMeasurable
      (fun q : ℝ × ℝ ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (q.2, q.1)) :=
    (measurable_zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop).stronglyMeasurable.comp_measurable
      measurable_swap
  have hint_sm : MeasureTheory.StronglyMeasurable
      (fun x ↦ ∫ y in Set.Ioc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) :=
    MeasureTheory.StronglyMeasurable.integral_prod_left' hsm
  have hle : cellLeftEdge h j ≤ cellRightEdge h j := (cellLeftEdge_lt_cellRightEdge hh j).le
  have hEq : (fun x ↦ cellAverageInt h
        (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) j) =
      fun x ↦ h⁻¹ • ∫ y in Set.Ioc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) := by
    ext x
    rw [cellAverageInt_def, intervalIntegral.integral_of_le hle]
  rw [hEq]
  have hc := intervalIntegrable_const (μ := MeasureTheory.volume) (a := a) (b := b) (c := (1 : ℝ))
  have hbd : ∀ x : ℝ,
      ‖h⁻¹ • ∫ y in Set.Ioc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)‖ ≤ (1 : ℝ) := by
    intro x
    have hnonneg : 0 ≤ ∫ y in Set.Ioc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) := by
      rw [← intervalIntegral.integral_of_le hle]
      exact intervalIntegral.integral_nonneg hle fun y _ ↦
        (zalesakSlottedDisk_mem_Icc x₀ y₀ R slotHalfWidth slotTop (x, y)).1
    have hupper : ∫ y in Set.Ioc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) ≤ h := by
      rw [← intervalIntegral.integral_of_le hle]
      calc ∫ y in cellLeftEdge h j..cellRightEdge h j,
            zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)
          ≤ ∫ _ in cellLeftEdge h j..cellRightEdge h j, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hle (intervalIntegrable_zalesakSlice x _ _)
              intervalIntegrable_const fun y _ ↦
                (zalesakSlottedDisk_mem_Icc x₀ y₀ R slotHalfWidth slotTop (x, y)).2
        _ = h := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
            cellRightEdge_sub_cellLeftEdge]
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) hnonneg)]
    calc h⁻¹ * ∫ y in Set.Ioc (cellLeftEdge h j) (cellRightEdge h j),
          zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)
        ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hh.le)
      _ = 1 := inv_mul_cancel₀ hh.ne'
  exact ⟨hc.1.mono' (hint_sm.const_smul h⁻¹).aestronglyMeasurable (Filter.Eventually.of_forall hbd),
    hc.2.mono' (hint_sm.const_smul h⁻¹).aestronglyMeasurable (Filter.Eventually.of_forall hbd)⟩

/-- Every 2D cell average of `zalesakSlottedDisk` on a uniform grid of spacing `h > 0` lies in
`[0, 1]`. -/
theorem cellAverage2D_zalesakSlottedDisk_mem_Icc {h : ℝ} (hh : 0 < h)
    (x₀ y₀ R slotHalfWidth slotTop : ℝ) (p : ℤ × ℤ) :
    cellAverage2D h (zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop) p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cellAverage2D_def, cellAverageInt_def, smul_eq_mul]
  have hle_x : cellLeftEdge h p.1 ≤ cellRightEdge h p.1 := (cellLeftEdge_lt_cellRightEdge hh p.1).le
  have hle_y : cellLeftEdge h p.2 ≤ cellRightEdge h p.2 := (cellLeftEdge_lt_cellRightEdge hh p.2).le
  have hy_mem : ∀ x, cellAverageInt h
      (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) p.2 ∈
        Set.Icc (0 : ℝ) 1 := by
    intro x
    rw [cellAverageInt_def, smul_eq_mul]
    have h0 : 0 ≤ ∫ y in cellLeftEdge h p.2..cellRightEdge h p.2,
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) :=
      intervalIntegral.integral_nonneg hle_y fun y _ ↦
        (zalesakSlottedDisk_mem_Icc x₀ y₀ R slotHalfWidth slotTop (x, y)).1
    have h1 : ∫ y in cellLeftEdge h p.2..cellRightEdge h p.2,
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) ≤ h := by
      calc ∫ y in cellLeftEdge h p.2..cellRightEdge h p.2,
            zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)
          ≤ ∫ _ in cellLeftEdge h p.2..cellRightEdge h p.2, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hle_y (intervalIntegrable_zalesakSlice x _ _)
              intervalIntegrable_const fun y _ ↦
                (zalesakSlottedDisk_mem_Icc x₀ y₀ R slotHalfWidth slotTop (x, y)).2
        _ = h := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
            cellRightEdge_sub_cellLeftEdge]
    exact ⟨mul_nonneg (inv_nonneg.mpr hh.le) h0,
      by calc h⁻¹ * ∫ y in cellLeftEdge h p.2..cellRightEdge h p.2,
            zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)
          ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
        _ = 1 := inv_mul_cancel₀ hh.ne'⟩
  have h0 : 0 ≤ ∫ x in cellLeftEdge h p.1..cellRightEdge h p.1,
      cellAverageInt h (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) p.2 :=
    intervalIntegral.integral_nonneg hle_x fun x _ ↦ (hy_mem x).1
  have h1 : ∫ x in cellLeftEdge h p.1..cellRightEdge h p.1,
      cellAverageInt h
        (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) p.2 ≤ h := by
    calc ∫ x in cellLeftEdge h p.1..cellRightEdge h p.1,
          cellAverageInt h (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) p.2
        ≤ ∫ _ in cellLeftEdge h p.1..cellRightEdge h p.1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hle_x
            (intervalIntegrable_zalesakCellAvgY hh p.2 _ _) intervalIntegrable_const
            fun x _ ↦ (hy_mem x).2
      _ = h := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
          cellRightEdge_sub_cellLeftEdge]
  exact ⟨mul_nonneg (inv_nonneg.mpr hh.le) h0,
    by calc h⁻¹ * ∫ x in cellLeftEdge h p.1..cellRightEdge h p.1,
          cellAverageInt h (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) p.2
        ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
      _ = 1 := inv_mul_cancel₀ hh.ne'⟩

/-- Outside the disk's vertical support (`y < y₀ - R` or `y₀ + R < y`), every 2D cell average of
`zalesakSlottedDisk` vanishes identically. -/
theorem cellAverage2D_zalesakSlottedDisk_zero_of_row_out {h : ℝ} (hh : 0 < h)
    {x₀ y₀ R slotHalfWidth slotTop : ℝ} (_hR : 0 ≤ R) {j : ℤ}
    (hout : cellRightEdge h j < y₀ - R ∨ y₀ + R < cellLeftEdge h j) (i : ℤ) :
    cellAverage2D h (zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop) (i, j) = 0 := by
  have hy_zero : ∀ x, cellAverageInt h
      (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) j = 0 := by
    intro x
    have hle : cellLeftEdge h j ≤ cellRightEdge h j := (cellLeftEdge_lt_cellRightEdge hh j).le
    have hfn : ∀ y ∈ Set.uIcc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) = 0 := by
      intro y hy
      rw [Set.uIcc_of_le hle] at hy
      have hy_out : R ^ 2 < (x - x₀) ^ 2 + (y - y₀) ^ 2 := by
        rcases hout with hlt | hgt
        · have hdist : R < y₀ - y := by linarith [hy.2]
          nlinarith [sq_nonneg (x - x₀)]
        · have hdist : R < y - y₀ := by linarith [hy.1]
          nlinarith [sq_nonneg (x - x₀)]
      rw [zalesakSlottedDisk_def]
      split_ifs with hcond
      · linarith [hcond.1]
      · rfl
    have hint : ∫ y in cellLeftEdge h j..cellRightEdge h j,
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) = 0 :=
      (intervalIntegral.integral_congr hfn).trans intervalIntegral.integral_zero
    rw [cellAverageInt_def, smul_eq_mul, hint, mul_zero]
  rw [cellAverage2D_def]
  simp_rw [hy_zero]
  rw [cellAverageInt_zero]

/-- Outside the disk's horizontal support (`x < x₀ - R` or `x₀ + R < x`), every 2D cell average of
`zalesakSlottedDisk` vanishes identically. -/
theorem cellAverage2D_zalesakSlottedDisk_zero_of_col_out {h : ℝ} (hh : 0 < h)
    {x₀ y₀ R slotHalfWidth slotTop : ℝ} (_hR : 0 ≤ R) {i : ℤ}
    (hout : cellRightEdge h i < x₀ - R ∨ x₀ + R < cellLeftEdge h i) (j : ℤ) :
    cellAverage2D h (zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop) (i, j) = 0 := by
  have hle_x : cellLeftEdge h i ≤ cellRightEdge h i := (cellLeftEdge_lt_cellRightEdge hh i).le
  have hfn : ∀ x ∈ Set.uIcc (cellLeftEdge h i) (cellRightEdge h i),
      cellAverageInt h (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) j = 0 := by
    intro x hx
    rw [Set.uIcc_of_le hle_x] at hx
    have hfy : ∀ y ∈ Set.uIcc (cellLeftEdge h j) (cellRightEdge h j),
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) = 0 := by
      intro y _
      have hx_out : R ^ 2 < (x - x₀) ^ 2 + (y - y₀) ^ 2 := by
        rcases hout with hlt | hgt
        · have hdist : R < x₀ - x := by linarith [hx.2]
          nlinarith [sq_nonneg (y - y₀)]
        · have hdist : R < x - x₀ := by linarith [hx.1]
          nlinarith [sq_nonneg (y - y₀)]
      rw [zalesakSlottedDisk_def]
      split_ifs with hcond
      · linarith [hcond.1]
      · rfl
    have hint : ∫ y in cellLeftEdge h j..cellRightEdge h j,
        zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y) = 0 :=
      (intervalIntegral.integral_congr hfy).trans intervalIntegral.integral_zero
    rw [cellAverageInt_def, smul_eq_mul, hint, mul_zero]
  rw [cellAverage2D_def]
  dsimp only
  have hint : ∫ x in cellLeftEdge h i..cellRightEdge h i,
      cellAverageInt h (fun y ↦ zalesakSlottedDisk x₀ y₀ R slotHalfWidth slotTop (x, y)) j = 0 :=
    (intervalIntegral.integral_congr hfn).trans intervalIntegral.integral_zero
  rw [cellAverageInt_def, smul_eq_mul, hint, mul_zero]

private lemma thincNVD_two_gt_twenty_seventh {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) :
    (20 / 7 : ℝ) * t < thincNVD 2 t := by
  rw [thincNVD_eq_one_sub_exp (by norm_num)]
  have hexp4 : Real.exp (-2 * (2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.exp (-2 * (2 : ℝ)) := by linarith
  have hden_lt : 1 - Real.exp (-2 * (2 : ℝ)) < 1 := by
    linarith [Real.exp_pos (-2 * (2 : ℝ))]
  have hexp : 1 + 4 * t ≤ Real.exp (4 * t) := by linarith [Real.add_one_le_exp (4 * t)]
  have hpos1 : 0 < 1 + 4 * t := by linarith
  have hinv : Real.exp (-2 * (2 : ℝ) * t) ≤ 1 / (1 + 4 * t) := by
    have heq : -2 * (2 : ℝ) * t = -(4 * t) := by ring
    rw [heq, Real.exp_neg, one_div]
    exact inv_anti₀ hpos1 hexp
  have hnum : (4 * t) / (1 + 4 * t) ≤ 1 - Real.exp (-2 * (2 : ℝ) * t) := by
    have heq : 1 - 1 / (1 + 4 * t) = (4 * t) / (1 + 4 * t) := by
      field_simp [hpos1.ne']; ring
    linarith
  have hnum_ge : (20 / 7 : ℝ) * t ≤ (4 * t) / (1 + 4 * t) := by
    rw [le_div_iff₀ hpos1]
    nlinarith
  have h4t : 0 < (4 * t) / (1 + 4 * t) := div_pos (by linarith) hpos1
  have hnum_pos : 0 < 1 - Real.exp (-2 * (2 : ℝ) * t) := lt_of_lt_of_le h4t hnum
  calc (20 / 7 : ℝ) * t
      ≤ 1 - Real.exp (-2 * (2 : ℝ) * t) := hnum_ge.trans hnum
    _ = (1 - Real.exp (-2 * (2 : ℝ) * t)) / 1 := (div_one _).symm
    _ < (1 - Real.exp (-2 * (2 : ℝ) * t)) / (1 - Real.exp (-2 * (2 : ℝ))) :=
        div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

/-- End-to-end 2D Zalesak slotted-disk advection theorem directly on the cell-averaged
`zalesakSlottedDisk` initial data `φ = cellAverage2D 1 (zalesakSlottedDisk (493 / 100) 0 (9 / 20)
(1 / 10) (-1 / 4))` driven by `zalesakVelocity 1 0 10` (`h = 1, dt = 1 / 25`):
1. Globally `φ p ∈ [0, 1]`, and every cell `(i, j)` in the disk's support has positive local CFLs
   `cx 0 = 2 / 5` and `cy i ∈ (0, 2 / 5]`;
2. Every row `j ≠ 0` vanishes identically and remains `0` under `advectionSchemeStep`;
3. `newThincRecon 2` keeps every cell `(i, j)` in `[0, 1]` after `advectionStep2DSplitZalesak`,
   whereas `thincRecon 2` produces a strict negative undershoot at the leading boundary cell
   `(4, 0)`. -/
theorem zalesakSlottedDisk_advectionStep2DSplitZalesak_thinc_vs_newThinc :
    let φ : ℤ × ℤ → ℝ :=
      cellAverage2D 1 (zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4))
    (∀ p, φ p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ∈ Set.Icc (4 : ℤ) 5,
        0 < (zalesakVelocity 1 0 10 ((i : ℝ) * 1, 0)).2 * (1 / 25) / 1 ∧
        (zalesakVelocity 1 0 10 ((i : ℝ) * 1, 0)).2 * (1 / 25) / 1 ≤ 2 / 5) ∧
      (zalesakVelocity 1 0 10 (0, ((0 : ℤ) : ℝ) * 1)).1 * (1 / 25) / 1 = 2 / 5 ∧
      (∀ p, advectionStep2DSplitZalesak 1 0 10 1 (1 / 25)
        (newThincRecon 2) (newThincRecon 2) φ p ∈ Set.Icc (0 : ℝ) 1) ∧
      advectionStep2DSplitZalesak 1 0 10 1 (1 / 25)
        (thincRecon 2) (thincRecon 2) φ (4, 0) < 0 := by
  intro φ
  have hmem : ∀ p, φ p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦
    cellAverage2D_zalesakSlottedDisk_mem_Icc zero_lt_one (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) p
  have hcy_bounds : ∀ i ∈ Set.Icc (4 : ℤ) 5,
      0 < (zalesakVelocity 1 0 10 ((i : ℝ) * 1, 0)).2 * (1 / 25) / 1 ∧
      (zalesakVelocity 1 0 10 ((i : ℝ) * 1, 0)).2 * (1 / 25) / 1 ≤ 2 / 5 := by
    intro i hi
    rw [zalesakVelocity_def]
    have hi45 : i = 4 ∨ i = 5 := by rw [Set.mem_Icc] at hi; omega
    rcases hi45 with rfl | rfl <;> norm_num
  have hcx0 : (zalesakVelocity 1 0 10 (0, ((0 : ℤ) : ℝ) * 1)).1 * (1 / 25) / 1 = 2 / 5 := by
    rw [zalesakVelocity_def]; norm_num
  have hrow_out : ∀ {j : ℤ}, j ≠ 0 → ∀ i, φ (i, j) = 0 := by
    intro j hj i
    refine cellAverage2D_zalesakSlottedDisk_zero_of_row_out zero_lt_one (by norm_num) ?_ i
    rcases lt_or_gt_of_ne hj with hj_lt | hj_gt
    · left
      have hj_le : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      rw [cellRightEdge_def]; linarith
    · right
      have hj_ge : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      rw [cellLeftEdge_def]; linarith
  have hcol_out : ∀ {i : ℤ}, i ≤ 3 ∨ 6 ≤ i → ∀ j, φ (i, j) = 0 := by
    intro i hi j
    refine cellAverage2D_zalesakSlottedDisk_zero_of_col_out zero_lt_one (by norm_num) ?_ j
    rcases hi with hi3 | hi6
    · left
      have hi_le : (i : ℝ) ≤ 3 := by exact_mod_cast hi3
      rw [cellRightEdge_def]; linarith
    · right
      have hi_ge : (6 : ℝ) ≤ i := by exact_mod_cast hi6
      rw [cellLeftEdge_def]; linarith
  have hφ4_pos : 0 < φ (4, 0) := by
    have hle_x : cellLeftEdge 1 4 ≤ cellRightEdge 1 4 :=
      (cellLeftEdge_lt_cellRightEdge zero_lt_one 4).le
    have hle_y : cellLeftEdge 1 0 ≤ cellRightEdge 1 0 :=
      (cellLeftEdge_lt_cellRightEdge zero_lt_one 0).le
    have hxL : cellLeftEdge 1 4 = 7 / 2 := by rw [cellLeftEdge_def]; norm_num
    have hxR : cellRightEdge 1 4 = 9 / 2 := by rw [cellRightEdge_def]; norm_num
    have hyL : cellLeftEdge 1 0 = -1 / 2 := by rw [cellLeftEdge_def]; norm_num
    have hyR : cellRightEdge 1 0 = 1 / 2 := by rw [cellRightEdge_def]; norm_num
    have hy_lower : ∀ x ∈ Set.Icc (449 / 100 : ℝ) (9 / 2),
        (1 / 10 : ℝ) ≤ cellAverageInt 1
          (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 := by
      intro x hx
      rw [cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hyL, hyR]
      have hsplit1 : IntervalIntegrable
          (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y))
          MeasureTheory.volume (-1 / 2) (-1 / 20) := intervalIntegrable_zalesakSlice x _ _
      have hsplit2 : IntervalIntegrable
          (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y))
          MeasureTheory.volume (-1 / 20) (1 / 20) := intervalIntegrable_zalesakSlice x _ _
      have hsplit3 : IntervalIntegrable
          (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y))
          MeasureTheory.volume (1 / 20) (1 / 2) := intervalIntegrable_zalesakSlice x _ _
      have hint_mid : (1 / 10 : ℝ) ≤ ∫ y in (-1 / 20 : ℝ)..(1 / 20),
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) := by
        have hbox : ∀ y ∈ Set.Icc (-1 / 20 : ℝ) (1 / 20),
            zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) = 1 := by
          intro y hy
          rw [zalesakSlottedDisk_def]
          split_ifs with hcond
          · rfl
          · exfalso; apply hcond
            have h1 : (x - 493 / 100) ^ 2 ≤ (44 / 100 : ℝ) ^ 2 := by
              nlinarith [hx.1, hx.2]
            have h2 : (y - 0) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
              nlinarith [hy.1, hy.2]
            refine ⟨by linarith [show (44 / 100 : ℝ) ^ 2 + (1 / 20) ^ 2 ≤ (9 / 20) ^ 2 by norm_num],
              fun hslot ↦ ?_⟩
            have habs : 43 / 100 ≤ |x - 493 / 100| := by
              rw [le_abs]; right; linarith [hx.2]
            linarith [hslot.1]
        have heq1 : ∫ y in (-1 / 20 : ℝ)..(1 / 20),
            zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) =
            ∫ _ in (-1 / 20 : ℝ)..(1 / 20), (1 : ℝ) :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [Set.uIcc_of_le (by norm_num)] at hy; exact hbox y hy
        rw [heq1, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      have h0a : 0 ≤ ∫ y in (-1 / 2 : ℝ)..(-1 / 20),
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
          (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).1
      have h0b : 0 ≤ ∫ y in (1 / 20 : ℝ)..(1 / 2),
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
          (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hsplit1.trans hsplit2) hsplit3
      rw [← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2] at hadd
      linarith
    have hsplit_x1 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (7 / 2) (449 / 100) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hsplit_x2 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (449 / 100) (9 / 2) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hx_nonneg : ∀ x : ℝ, 0 ≤ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 := by
      intro x
      rw [cellAverageInt_def, smul_eq_mul, inv_one, one_mul]
      exact intervalIntegral.integral_nonneg hle_y fun y _ ↦
        (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).1
    have hI2 : (1 / 1000 : ℝ) ≤ ∫ x in (449 / 100 : ℝ)..(9 / 2), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 := by
      calc (1 / 1000 : ℝ) = ∫ _ in (449 / 100 : ℝ)..(9 / 2), (1 / 10 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        _ ≤ ∫ x in (449 / 100 : ℝ)..(9 / 2), cellAverageInt 1
            (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 :=
            intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hsplit_x2
              hy_lower
    have hI1 : 0 ≤ ∫ x in (7 / 2 : ℝ)..(449 / 100), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ hx_nonneg x
    dsimp only [φ]
    rw [cellAverage2D_def, cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hxL, hxR,
      ← intervalIntegral.integral_add_adjacent_intervals hsplit_x1 hsplit_x2]
    linarith
  have hφ4_le : φ (4, 0) ≤ 1 / 40 := by
    have hxL : cellLeftEdge 1 4 = 7 / 2 := by rw [cellLeftEdge_def]; norm_num
    have hxR : cellRightEdge 1 4 = 9 / 2 := by rw [cellRightEdge_def]; norm_num
    have hyL : cellLeftEdge 1 0 = -1 / 2 := by rw [cellLeftEdge_def]; norm_num
    have hyR : cellRightEdge 1 0 = 1 / 2 := by rw [cellRightEdge_def]; norm_num
    have hsplit_x1 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (7 / 2) (4475 / 1000) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hsplit_x2 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (4475 / 1000) (9 / 2) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hzero_x1 : ∫ x in (7 / 2 : ℝ)..(4475 / 1000), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hin : ∫ y in cellLeftEdge 1 0..cellRightEdge 1 0,
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) = 0 := by
        refine (intervalIntegral.integral_congr fun y _ ↦ ?_).trans intervalIntegral.integral_zero
        rw [zalesakSlottedDisk_def]
        split_ifs with hcond
        · exfalso
          dsimp only at hcond
          have hlt : x ≤ 4475 / 1000 := hx.2
          nlinarith [hcond.1, sq_nonneg (y - 0)]
        · rfl
      rw [cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hin]
    have hle_x2 : ∫ x in (4475 / 1000 : ℝ)..(9 / 2), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y))
        0 ≤ 1 / 40 := by
      calc ∫ x in (4475 / 1000 : ℝ)..(9 / 2), cellAverageInt 1
            (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0
          ≤ ∫ _ in (4475 / 1000 : ℝ)..(9 / 2), (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hsplit_x2
              intervalIntegrable_const fun x _ ↦ ?_
            rw [cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hyL, hyR]
            calc ∫ y in (-1 / 2 : ℝ)..(1 / 2),
                  zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)
                ≤ ∫ _ in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) :=
                  intervalIntegral.integral_mono_on (by norm_num)
                    (intervalIntegrable_zalesakSlice x _ _) intervalIntegrable_const
                    fun y _ ↦ (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).2
              _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        _ = 1 / 40 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    dsimp only [φ]
    rw [cellAverage2D_def, cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hxL, hxR,
      ← intervalIntegral.integral_add_adjacent_intervals hsplit_x1 hsplit_x2, hzero_x1, zero_add]
    exact hle_x2
  have hφ5_ge : (26 / 100 : ℝ) ≤ φ (5, 0) := by
    have hxL : cellLeftEdge 1 5 = 9 / 2 := by rw [cellLeftEdge_def]; norm_num
    have hxR : cellRightEdge 1 5 = 11 / 2 := by rw [cellRightEdge_def]; norm_num
    have hyL : cellLeftEdge 1 0 = -1 / 2 := by rw [cellLeftEdge_def]; norm_num
    have hyR : cellRightEdge 1 0 = 1 / 2 := by rw [cellRightEdge_def]; norm_num
    have hsplit_x1 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (9 / 2) (46 / 10) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hsplit_x2 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (46 / 10) (525 / 100) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hsplit_x3 : IntervalIntegrable (fun x ↦ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0)
        MeasureTheory.volume (525 / 100) (11 / 2) :=
      intervalIntegrable_zalesakCellAvgY zero_lt_one 0 _ _
    have hx_nonneg : ∀ x : ℝ, 0 ≤ cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 := by
      intro x
      rw [cellAverageInt_def, smul_eq_mul, inv_one, one_mul]
      exact intervalIntegral.integral_nonneg (cellLeftEdge_lt_cellRightEdge zero_lt_one 0).le
        fun y _ ↦ (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).1
    have hy_lower : ∀ x ∈ Set.Icc (46 / 10 : ℝ) (525 / 100),
        (2 / 5 : ℝ) ≤ cellAverageInt 1
          (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 := by
      intro x hx
      rw [cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hyL, hyR]
      have h1 : IntervalIntegrable
          (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y))
          MeasureTheory.volume (-1 / 5) (1 / 5) := intervalIntegrable_zalesakSlice x _ _
      have h0a : 0 ≤ ∫ y in (-1 / 2 : ℝ)..(-1 / 5),
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
          (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).1
      have h0b : 0 ≤ ∫ y in (1 / 5 : ℝ)..(1 / 2),
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
          (zalesakSlottedDisk_mem_Icc _ _ _ _ _ (x, y)).1
      have hbox : ∫ y in (-1 / 5 : ℝ)..(1 / 5),
          zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) = 2 / 5 := by
        have hcongr : ∫ y in (-1 / 5 : ℝ)..(1 / 5),
            zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y) =
            ∫ _ in (-1 / 5 : ℝ)..(1 / 5), (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [Set.uIcc_of_le (by norm_num)] at hy
          rw [zalesakSlottedDisk_def]
          split_ifs with hcond
          · rfl
          · exfalso; apply hcond
            have h1x : (x - 493 / 100) ^ 2 ≤ (33 / 100 : ℝ) ^ 2 := by
              nlinarith [hx.1, hx.2]
            have h2y : (y - 0) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
              nlinarith [hy.1, hy.2]
            refine ⟨by linarith [show (33 / 100 : ℝ) ^ 2 + (1 / 5) ^ 2 ≤ (9 / 20) ^ 2 by norm_num],
              fun hslot ↦ by linarith [hslot.2, hy.1]⟩
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      have hs1 := intervalIntegrable_zalesakSlice (x₀ := 493 / 100) (y₀ := 0) (R := 9 / 20)
        (slotHalfWidth := 1 / 10) (slotTop := -1 / 4) x (-1 / 2) (-1 / 5)
      have hs3 := intervalIntegrable_zalesakSlice (x₀ := 493 / 100) (y₀ := 0) (R := 9 / 20)
        (slotHalfWidth := 1 / 10) (slotTop := -1 / 4) x (1 / 5) (1 / 2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hs1.trans h1) hs3
      rw [← intervalIntegral.integral_add_adjacent_intervals hs1 h1] at hadd
      linarith
    have hI2 : (26 / 100 : ℝ) ≤ ∫ x in (46 / 10 : ℝ)..(525 / 100), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 := by
      calc (26 / 100 : ℝ) = ∫ _ in (46 / 10 : ℝ)..(525 / 100), (2 / 5 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        _ ≤ ∫ x in (46 / 10 : ℝ)..(525 / 100), cellAverageInt 1
            (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 :=
            intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hsplit_x2
              hy_lower
    have hI1 : 0 ≤ ∫ x in (9 / 2 : ℝ)..(46 / 10), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ hx_nonneg x
    have hI3 : 0 ≤ ∫ x in (525 / 100 : ℝ)..(11 / 2), cellAverageInt 1
        (fun y ↦ zalesakSlottedDisk (493 / 100) 0 (9 / 20) (1 / 10) (-1 / 4) (x, y)) 0 :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ hx_nonneg x
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hsplit_x1.trans hsplit_x2) hsplit_x3
    rw [← intervalIntegral.integral_add_adjacent_intervals hsplit_x1 hsplit_x2] at hadd
    dsimp only [φ]
    rw [cellAverage2D_def, cellAverageInt_def, smul_eq_mul, inv_one, one_mul, hxL, hxR]
    linarith
  have hφ4_lt_5 : φ (4, 0) < φ (5, 0) := by linarith
  have hφ5_le1 : φ (5, 0) ≤ 1 := (hmem (5, 0)).2
  have hφ3_eq : φ (3, 0) = 0 := hcol_out (by omega) 0
  have hφ2_eq : φ (2, 0) = 0 := hcol_out (by omega) 0
  have hnew_mem_all : ∀ p, advectionStep2DSplitZalesak 1 0 10 1 (1 / 25)
      (newThincRecon 2) (newThincRecon 2) φ p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    rw [advectionStep2DSplitZalesak_def]
    set cx : ℤ → ℝ := fun j ↦ (zalesakVelocity 1 0 10 (0, (j : ℝ) * 1)).1 * (1 / 25) / 1
    set cy : ℝ := (zalesakVelocity 1 0 10 ((p.1 : ℝ) * 1, 0)).2 * (1 / 25) / 1
    set X : ℤ → ℝ := fun j ↦ advectionSchemeStep (cx j) (newThincRecon 2) (fun i ↦ φ (i, j)) p.1
    have hX_out : ∀ j, j ≠ 0 → X j = 0 := by
      intro j hj
      have hrow : (fun i ↦ φ (i, j)) = fun _ ↦ (0 : ℝ) := funext (hrow_out hj)
      dsimp only [X]
      rw [hrow, advectionSchemeStep_def, advectionStep_def,
        isConstantConsistent_newThincRecon 2 _ p.1,
        isConstantConsistent_newThincRecon 2 _ (p.1 - 1), sub_self, mul_zero, sub_zero]
    have hX0_mem : X 0 ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [X, cx]
      rw [hcx0]
      rcases lt_trichotomy p.1 4 with hi_lt | hp1_eq | hi_gt
      · have hpi : p.1 ≤ 3 := by omega
        have h1 : φ (p.1, 0) = 0 := hcol_out (Or.inl hpi) 0
        have h2 : φ (p.1 - 1, 0) = 0 := hcol_out (Or.inl (by omega)) 0
        have hRm1 : newThincRecon 2 (fun i ↦ φ (i, 0)) (p.1 - 1) = 0 := by
          have hm2 : φ (p.1 - 1 - 1, 0) = 0 := hcol_out (Or.inl (by omega)) 0
          rw [newThincRecon_def]
          split_ifs with hmon
          · exfalso; rw [hm2, h2] at hmon
            rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
          · exact h2
        have hR0 : newThincRecon 2 (fun i ↦ φ (i, 0)) p.1 = 0 := by
          rw [newThincRecon_def]
          split_ifs with hmon
          · exfalso; rw [h2, h1] at hmon
            rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
          · exact h1
        rw [advectionSchemeStep_def, advectionStep_def, h1, hR0, hRm1]
        norm_num
      · rw [hp1_eq]
        have hRm1 : newThincRecon 2 (fun i ↦ φ (i, 0)) (4 - 1) = 0 := by
          have h31 : (4 : ℤ) - 1 = 3 := by omega
          rw [h31, newThincRecon_def]
          split_ifs with hmon
          · exfalso; have h23 : (3 : ℤ) - 1 = 2 := by omega
            have h34 : (3 : ℤ) + 1 = 4 := by omega
            rw [h23, h34, hφ2_eq, hφ3_eq] at hmon
            rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
          · exact hφ3_eq
        have hR4 : newThincRecon 2 (fun i ↦ φ (i, 0)) 4 =
            φ (5, 0) * newThincNVD 2 (φ (4, 0) / φ (5, 0)) := by
          rw [newThincRecon_def]
          have h4m1 : (4 : ℤ) - 1 = 3 := by omega
          have h4p1 : (4 : ℤ) + 1 = 5 := by omega
          have hmon : (φ (3, 0) < φ (4, 0) ∧ φ (4, 0) < φ (5, 0)) ∨
              (φ (5, 0) < φ (4, 0) ∧ φ (4, 0) < φ (3, 0)) :=
            Or.inl ⟨by linarith, hφ4_lt_5⟩
          rw [h4m1, h4p1, ite_eq_left_iff.mpr (fun h ↦ absurd hmon h), hφ3_eq, zero_add, sub_zero,
            normalisedCellAvg_def, h4m1, h4p1, hφ3_eq, sub_zero, sub_zero]
        have ht0 : 0 ≤ φ (4, 0) / φ (5, 0) := div_nonneg hφ4_pos.le (by linarith)
        have ht1 : φ (4, 0) / φ (5, 0) ≤ 1 := (div_le_one (by linarith)).mpr hφ4_lt_5.le
        have hlo := self_le_newThincNVD (β := 2) (by norm_num) ht0 ht1
        have hhi := newThincNVD_le_inv_mul (β := 2) ht0 (by norm_num : (0 : ℝ) < 2 / 5) le_rfl
        have h1 := newThincNVD_le_one (β := 2) (by norm_num) ht1
        rw [advectionSchemeStep_def, advectionStep_def, hRm1, hR4, sub_zero]
        have hprod_le :
            (2 / 5 : ℝ) * (φ (5, 0) * newThincNVD 2 (φ (4, 0) / φ (5, 0))) ≤ φ (4, 0) := by
          calc (2 / 5 : ℝ) * (φ (5, 0) * newThincNVD 2 (φ (4, 0) / φ (5, 0)))
              ≤ (2 / 5 : ℝ) * (φ (5, 0) * ((1 / (2 / 5 : ℝ)) * (φ (4, 0) / φ (5, 0)))) := by
                gcongr
            _ = φ (4, 0) := by field_simp [(by linarith : φ (5, 0) ≠ 0)]
        have hprod_ge : (2 / 5 : ℝ) * φ (4, 0) ≤
            (2 / 5 : ℝ) * (φ (5, 0) * newThincNVD 2 (φ (4, 0) / φ (5, 0))) := by
          have : φ (4, 0) ≤ φ (5, 0) * newThincNVD 2 (φ (4, 0) / φ (5, 0)) := by
            calc φ (4, 0) = φ (5, 0) * (φ (4, 0) / φ (5, 0)) := by
                  field_simp [(by linarith : φ (5, 0) ≠ 0)]
              _ ≤ φ (5, 0) * newThincNVD 2 (φ (4, 0) / φ (5, 0)) := by gcongr
          linarith
        exact ⟨by linarith, by linarith⟩
      · rcases eq_or_lt_of_le (by omega : (5 : ℤ) ≤ p.1) with hp1_eq5 | hi6
        · have hp1_5 : p.1 = 5 := by omega
          rw [hp1_5]
          have hφ6_eq : φ (6, 0) = 0 := hcol_out (Or.inr (by omega)) 0
          have hR4_le : newThincRecon 2 (fun i ↦ φ (i, 0)) (5 - 1) ≤ φ (5, 0) := by
            have h5m1 : (5 : ℤ) - 1 = 4 := by omega
            have h4m1 : (4 : ℤ) - 1 = 3 := by omega
            have h4p1 : (4 : ℤ) + 1 = 5 := by omega
            rw [h5m1, newThincRecon_def, h4m1, h4p1]
            split_ifs
            · have ht1 : normalisedCellAvg (fun i ↦ φ (i, 0)) 4 ≤ 1 := by
                rw [normalisedCellAvg_def, h4m1, h4p1, hφ3_eq, sub_zero, sub_zero]
                exact (div_le_one (by linarith)).mpr hφ4_lt_5.le
              have hle1 := newThincNVD_le_one (β := 2) (by norm_num) ht1
              rw [hφ3_eq, zero_add, sub_zero]
              nlinarith
            · exact hφ4_lt_5.le
          have hR4_ge0 : 0 ≤ newThincRecon 2 (fun i ↦ φ (i, 0)) (5 - 1) := by
            have h5m1 : (5 : ℤ) - 1 = 4 := by omega
            have h4m1 : (4 : ℤ) - 1 = 3 := by omega
            have h4p1 : (4 : ℤ) + 1 = 5 := by omega
            rw [h5m1, newThincRecon_def, h4m1, h4p1]
            split_ifs
            · have ht0 : 0 ≤ normalisedCellAvg (fun i ↦ φ (i, 0)) 4 := by
                rw [normalisedCellAvg_def, h4m1, h4p1, hφ3_eq, sub_zero, sub_zero]
                exact div_nonneg hφ4_pos.le (by linarith)
              have ht1 : normalisedCellAvg (fun i ↦ φ (i, 0)) 4 ≤ 1 := by
                rw [normalisedCellAvg_def, h4m1, h4p1, hφ3_eq, sub_zero, sub_zero]
                exact (div_le_one (by linarith)).mpr hφ4_lt_5.le
              have hge0 := (ht0.trans (self_le_newThincNVD (β := 2) (by norm_num) ht0 ht1))
              rw [hφ3_eq, zero_add, sub_zero]
              exact mul_nonneg (by linarith) hge0
            · exact hφ4_pos.le
          have hR5_eq : newThincRecon 2 (fun i ↦ φ (i, 0)) 5 = φ (5, 0) := by
            have h5m1 : (5 : ℤ) - 1 = 4 := by omega
            have h5p1 : (5 : ℤ) + 1 = 6 := by omega
            rw [newThincRecon_def, h5m1, h5p1]
            split_ifs with hmon
            · exfalso; rw [hφ6_eq] at hmon
              rcases hmon with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
            · rfl
          have h5m1_4 : (5 : ℤ) - 1 = 4 := by omega
          rw [h5m1_4] at hR4_le hR4_ge0
          rw [advectionSchemeStep_def, advectionStep_def, h5m1_4, hR5_eq]
          exact ⟨by linarith [hφ5_ge, hR4_ge0], by linarith [hφ5_le1, hR4_le]⟩
        · have hi6' : 6 ≤ p.1 := by omega
          have hpi : φ (p.1, 0) = 0 := hcol_out (Or.inr hi6') 0
          have hpip1 : φ (p.1 + 1, 0) = 0 := hcol_out (Or.inr (by omega)) 0
          have hR0 : newThincRecon 2 (fun i ↦ φ (i, 0)) p.1 = 0 := by
            rw [newThincRecon_def]
            split_ifs with hmon
            · exfalso; rw [hpi, hpip1] at hmon
              rcases hmon with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
            · exact hpi
          rcases eq_or_lt_of_le hi6' with hp1_6 | hi7
          · rw [← hp1_6]
            have h60 : φ (6, 0) = 0 := hcol_out (Or.inr le_rfl) 0
            have hRm1 : newThincRecon 2 (fun i ↦ φ (i, 0)) (6 - 1) = φ (5, 0) := by
              have h5 : (6 : ℤ) - 1 = 5 := by omega
              have h5m1 : (5 : ℤ) - 1 = 4 := by omega
              have h5p1 : (5 : ℤ) + 1 = 6 := by omega
              rw [h5, newThincRecon_def, h5m1, h5p1]
              split_ifs with hmon
              · exfalso; rw [h60] at hmon
                rcases hmon with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
              · rfl
            have hR6 : newThincRecon 2 (fun i ↦ φ (i, 0)) 6 = 0 := hp1_6 ▸ hR0
            rw [advectionSchemeStep_def, advectionStep_def, h60, hR6, hRm1]
            exact ⟨by linarith, by linarith⟩
          · have hpm1 : φ (p.1 - 1, 0) = 0 := hcol_out (Or.inr (by omega)) 0
            have hRm1 : newThincRecon 2 (fun i ↦ φ (i, 0)) (p.1 - 1) = 0 := by
              rw [newThincRecon_def]
              split_ifs with hmon
              · exfalso
                rw [sub_add_cancel] at hmon
                rw [hpm1, hpi] at hmon
                rcases hmon with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
              · exact hpm1
            rw [advectionSchemeStep_def, advectionStep_def, hpi, hR0, hRm1]
            norm_num
    have hcy_eq : cy = (p.1 : ℝ) / 25 := by dsimp only [cy]; rw [zalesakVelocity_def]; ring
    have hR_m1 : newThincRecon 2 X (-1) = 0 := by
      rw [newThincRecon_def]
      split_ifs with hmon
      · exfalso
        have h1 : (-1 : ℤ) - 1 = -2 := by omega
        have h2 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h1, h2, hX_out (-2) (by decide), hX_out (-1) (by decide)] at hmon
        rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hX0_mem.1]
      · exact hX_out (-1) (by decide)
    have hR_0 : newThincRecon 2 X 0 = X 0 := by
      rw [newThincRecon_def]
      split_ifs with hmon
      · exfalso
        have h1 : (0 : ℤ) - 1 = -1 := by omega
        have h2 : (0 : ℤ) + 1 = 1 := by omega
        rw [h1, h2, hX_out (-1) (by decide), hX_out 1 (by decide)] at hmon
        rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · rfl
    have hR_1 : newThincRecon 2 X 1 = 0 := by
      rw [newThincRecon_def]
      split_ifs with hmon
      · exfalso
        have h1 : (1 : ℤ) - 1 = 0 := by omega
        have h2 : (1 : ℤ) + 1 = 2 := by omega
        rw [h1, h2, hX_out 1 (by decide), hX_out 2 (by decide)] at hmon
        rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hX0_mem.1]
      · exact hX_out 1 (by decide)
    have hR_out : ∀ k : ℤ, k ≤ -2 ∨ 2 ≤ k → newThincRecon 2 X k = 0 := by
      intro k hk
      rw [newThincRecon_def]
      have hk0 : k ≠ 0 := by omega
      split_ifs with hmon
      · exfalso
        rcases hk with hk2 | hk2
        · rw [hX_out (k - 1) (by omega), hX_out k hk0, hX_out (k + 1) (by omega)] at hmon
          rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
        · rw [hX_out (k - 1) (by omega), hX_out k hk0, hX_out (k + 1) (by omega)] at hmon
          rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      · exact hX_out k hk0
    have hR_ne0 : ∀ k : ℤ, k ≠ 0 → newThincRecon 2 X k = 0 := by
      intro k hk
      rcases eq_or_ne k (-1) with rfl | hk1
      · exact hR_m1
      · rcases eq_or_ne k 1 with rfl | hk2
        · exact hR_1
        · exact hR_out k (by omega)
    have hX0_zero_of_out : p.1 ≤ 3 ∨ 7 ≤ p.1 → X 0 = 0 := by
      intro hp_out
      dsimp only [X, cx]
      rw [hcx0]
      have h0 : φ (p.1, 0) = 0 := hcol_out (hp_out.imp id (fun h ↦ by omega)) 0
      have hm1 : φ (p.1 - 1, 0) = 0 := by
        rcases hp_out with h3 | h7
        · exact hcol_out (Or.inl (by omega)) 0
        · exact hcol_out (Or.inr (by omega)) 0
      have hRm1 : newThincRecon 2 (fun i ↦ φ (i, 0)) (p.1 - 1) = 0 := by
        rw [newThincRecon_def]
        split_ifs with hmon
        · exfalso
          rw [sub_add_cancel] at hmon
          rw [hm1, h0] at hmon
          rcases hmon with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
        · exact hm1
      have hR0' : newThincRecon 2 (fun i ↦ φ (i, 0)) p.1 = 0 := by
        rcases hp_out with h3 | h7
        · rw [newThincRecon_def]
          split_ifs with hmon
          · exfalso
            rw [hm1, h0] at hmon
            rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
          · exact h0
        · have hp1 : φ (p.1 + 1, 0) = 0 := hcol_out (Or.inr (by omega)) 0
          rw [newThincRecon_def]
          split_ifs with hmon
          · exfalso
            rw [h0, hp1] at hmon
            rcases hmon with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
          · exact h0
      rw [advectionSchemeStep_def, advectionStep_def, h0, hR0', hRm1]
      norm_num
    by_cases hp_in : 4 ≤ p.1 ∧ p.1 ≤ 6
    · have hcy0 : 0 ≤ cy := by
        rw [hcy_eq]
        have : (4 : ℝ) ≤ p.1 := by exact_mod_cast hp_in.1
        linarith
      have hcy1 : cy ≤ 1 := by
        rw [hcy_eq]
        have : (p.1 : ℝ) ≤ 6 := by exact_mod_cast hp_in.2
        linarith
      rcases eq_or_ne p.2 0 with hp2 | hp2_ne0
      · rw [hp2]
        have hm1 : (0 : ℤ) - 1 = -1 := by omega
        rw [advectionSchemeStep_def, advectionStep_def, hm1, hR_0, hR_m1, sub_zero]
        exact ⟨by nlinarith [hX0_mem.1, hX0_mem.2], by nlinarith [hX0_mem.1, hX0_mem.2]⟩
      · rcases eq_or_ne p.2 1 with hp2_1 | hp2_ne1
        · rw [hp2_1]
          have hm1 : (1 : ℤ) - 1 = 0 := by omega
          rw [advectionSchemeStep_def, advectionStep_def, hm1, hX_out 1 (by decide), hR_1, hR_0]
          exact ⟨by nlinarith [hX0_mem.1, hX0_mem.2], by nlinarith [hX0_mem.1, hX0_mem.2]⟩
        · have hXp2 : X p.2 = 0 := hX_out p.2 hp2_ne0
          have hRp2 : newThincRecon 2 X p.2 = 0 := hR_ne0 p.2 hp2_ne0
          have hRp2m1 : newThincRecon 2 X (p.2 - 1) = 0 := hR_ne0 (p.2 - 1) (by omega)
          rw [advectionSchemeStep_def, advectionStep_def, hXp2, hRp2, hRp2m1]
          norm_num
    · have hp_out : p.1 ≤ 3 ∨ 7 ≤ p.1 := by omega
      have hX0_zero : X 0 = 0 := hX0_zero_of_out hp_out
      have hX_all_zero : X = fun _ ↦ (0 : ℝ) := funext fun j ↦ by
        rcases eq_or_ne j 0 with rfl | hj
        · exact hX0_zero
        · exact hX_out j hj
      rw [hX_all_zero, advectionSchemeStep_def, advectionStep_def,
        isConstantConsistent_newThincRecon 2 _ p.2,
        isConstantConsistent_newThincRecon 2 _ (p.2 - 1)]
      norm_num
  have hcol_old_lt :
      advectionStep2DSplitZalesak 1 0 10 1 (1 / 25)
        (thincRecon 2) (thincRecon 2) φ (4, 0) < 0 := by
    rw [advectionStep2DSplitZalesak_def]
    dsimp only
    have hcy4 : (zalesakVelocity 1 0 10 (((4 : ℤ) : ℝ) * 1, 0)).2 * (1 / 25) / 1 = 4 / 25 := by
      rw [zalesakVelocity_def]; norm_num
    rw [hcy4]
    set Y : ℤ → ℝ := fun j ↦
      advectionSchemeStep ((zalesakVelocity 1 0 10 (0, (j : ℝ) * 1)).1 * (1 / 25) / 1)
        (thincRecon 2) (fun i ↦ φ (i, j)) 4
    have hY_out : ∀ j, j ≠ 0 → Y j = 0 := by
      intro j hj
      have hrow : (fun i ↦ φ (i, j)) = fun _ ↦ (0 : ℝ) := funext (hrow_out hj)
      dsimp only [Y]
      rw [hrow, advectionSchemeStep_def, advectionStep_def,
        isConstantConsistent_thincRecon 2 _ (4 : ℤ),
        isConstantConsistent_thincRecon 2 _ ((4 : ℤ) - 1), sub_self, mul_zero, sub_zero]
    have hY0_lt : Y 0 < 0 := by
      dsimp only [Y]
      rw [hcx0]
      have hRm1 : thincRecon 2 (fun i ↦ φ (i, 0)) (4 - 1) = 0 := by
        have h31 : (4 : ℤ) - 1 = 3 := by omega
        rw [h31, thincRecon_def]
        split_ifs with hmon
        · exfalso
          have h23 : (3 : ℤ) - 1 = 2 := by omega
          have h34 : (3 : ℤ) + 1 = 4 := by omega
          rw [h23, h34, hφ2_eq, hφ3_eq] at hmon
          rcases hmon with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
        · exact hφ3_eq
      have hR4 : thincRecon 2 (fun i ↦ φ (i, 0)) 4 =
          φ (5, 0) * thincNVD 2 (φ (4, 0) / φ (5, 0)) := by
        have h4m1 : (4 : ℤ) - 1 = 3 := by omega
        have h4p1 : (4 : ℤ) + 1 = 5 := by omega
        have hmon : (φ (3, 0) < φ (4, 0) ∧ φ (4, 0) < φ (5, 0)) ∨
            (φ (5, 0) < φ (4, 0) ∧ φ (4, 0) < φ (3, 0)) :=
          Or.inl ⟨by linarith, hφ4_lt_5⟩
        rw [thincRecon_def, h4m1, h4p1, ite_eq_left_iff.mpr (fun h ↦ absurd hmon h),
          hφ3_eq, zero_add, sub_zero, normalisedCellAvg_def, h4m1, h4p1, hφ3_eq,
          sub_zero, sub_zero]
      have ht_pos : 0 < φ (4, 0) / φ (5, 0) := div_pos hφ4_pos (by linarith)
      have ht_le : φ (4, 0) / φ (5, 0) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hNVD_gt := thincNVD_two_gt_twenty_seventh ht_pos ht_le
      have hprod_gt : (8 / 7 : ℝ) * φ (4, 0) <
          (2 / 5 : ℝ) * (φ (5, 0) * thincNVD 2 (φ (4, 0) / φ (5, 0))) := by
        calc (8 / 7 : ℝ) * φ (4, 0)
            = (2 / 5 : ℝ) * (φ (5, 0) * ((20 / 7 : ℝ) * (φ (4, 0) / φ (5, 0)))) := by
              field_simp [(by linarith : φ (5, 0) ≠ 0)]; ring
          _ < (2 / 5 : ℝ) * (φ (5, 0) * thincNVD 2 (φ (4, 0) / φ (5, 0))) := by gcongr
      rw [advectionSchemeStep_def, advectionStep_def, hR4, hRm1, sub_zero]
      linarith
    have hYm2 : Y (-2) = 0 := hY_out (-2) (by decide)
    have hYm1 : Y (-1) = 0 := hY_out (-1) (by decide)
    have hY1 : Y 1 = 0 := hY_out 1 (by decide)
    have hRm1 : thincRecon 2 Y (-1) = 0 := by
      rw [thincRecon_def]
      split_ifs with hmon
      · exfalso
        have h1 : (-1 : ℤ) - 1 = -2 := by omega
        have h2 : (-1 : ℤ) + 1 = 0 := by omega
        rw [h1, h2, hYm2, hYm1] at hmon
        rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hY0_lt]
      · exact hYm1
    have hR0 : thincRecon 2 Y 0 = Y 0 := by
      rw [thincRecon_def]
      split_ifs with hmon
      · exfalso
        have h1 : (0 : ℤ) - 1 = -1 := by omega
        have h2 : (0 : ℤ) + 1 = 1 := by omega
        rw [h1, h2, hYm1, hY1] at hmon
        rcases hmon with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hY0_lt]
      · rfl
    have hm1 : (0 : ℤ) - 1 = -1 := by omega
    rw [advectionSchemeStep_def, advectionStep_def, hm1, hR0, hRm1]
    linarith [hY0_lt]
  exact ⟨hmem, hcy_bounds, hcx0, hnew_mem_all, hcol_old_lt⟩

end ZalesakBenchmark

end Papers.arxiv_2411_06152
