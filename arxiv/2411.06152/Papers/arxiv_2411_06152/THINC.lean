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

public import Papers.arxiv_2411_06152.Criterion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convection Boundedness and Improvement of THINC Schemes

Formalization of Section 3.1 (evaluation of the THINC scheme) and Section 4 (improvement of
convection boundedness of THINC schemes) of Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan,
*"On the convection boundedness of numerical schemes across discontinuities"*
(`arXiv:2411.06152v1`):

1. **Original THINC NVD and reconstruction**: the hyperbolic-tangent interface reconstruction
   `thincRecon` and its normalised variable diagram curve `thincNVD`, finite-stencil (`{-1, 0, 1}`)
   and constant-consistency properties, exact reduction on isolated discontinuities
   (`thincRecon_isolatedDiscontinuity`), exponential representation `thincNVD_eq_one_sub_exp`, and
   NVD bounds `thincNVD_nonneg`, `thincNVD_lt_one`, `thincNVD_le_one`, and `self_le_thincNVD`.
2. **Exact sharp CFL condition and parameter monotonicity**: the critical Courant number
   `thincMaxCFL β = sinh β / (β * exp β)`, positivity and sub-unit bounds, the exact NVD slope
   equivalence `thincNVD_le_inv_mul_iff`, strict anti-monotonicity `thincMaxCFL_strictAnti` on
   `(0, ∞)`, and the complete discrete boundedness equivalence
   `thinc_satisfiesConvectionBoundedness_iff`.
3. **Concrete parameter evaluations ($\beta = 1.1$ and $\beta = 2.0$)**: sharp rational brackets
   `thincMaxCFL_one_point_one_bounds` ($0.4 < c_{\max}(1.1) < 0.5$) and `thincMaxCFL_two_bounds`
   ($0.2 < c_{\max}(2.0) < 0.3$), convection boundedness at $(\beta = 1.1, c = 0.4)$ and
   $(\beta = 2.0, c = 0.2)$, and explicit NVD violations with cell-`0` undershoots at
   $(\beta = 1.1, c = 0.5)$ and $(\beta = 2.0, c = 0.3)$.
4. **Improved THINC scheme**: the slope-capped NVD curve `newThincNVD β t = min (thincNVD β t)
   (2.5 * t)` and reconstruction `newThincRecon`, unconditional convection boundedness
   `newThinc_satisfiesConvectionBoundedness` for all $\beta > 0$ and $0 < c \le 0.4$, the exact
   maximum CFL equivalence `newThinc_two_maxCFL_iff` ($c \le 0.4$ at $\beta = 2.0$), and direct
   comparison `newThinc_vs_thinc_beta20_cfl04` at $(\beta = 2.0, c = 0.4)$.
5. **1D square-wave and 2D Zalesak slotted-disk tests**: initial data `squareWaveInitial`, cell
   averages across the left discontinuity (`squareWave_leftJump_isolatedDiscontinuity`),
   divergence-free solid-body rotation field `zalesakVelocity` (`zalesakVelocity_div_free`),
   slotted-disk initial profile `zalesakSlottedDisk`, and dimensional-split 2D advection
   `advectionStep2DSplit` with directional boundedness preservation for `newThincRecon 2` vs
   undershoot for `thincRecon 2` at CFL $0.4$.

## Main declarations

- `Papers.arxiv_2411_06152`: `thincNVD`, `thincNVD_def`, `thincNVD_eq_one_sub_exp`,
  `thincNVD_zero`, `thincNVD_one`, `thincNVD_nonneg`, `thincNVD_lt_one`, `thincNVD_le_one`,
  `self_le_thincNVD`, `thincRecon`, `thincRecon_def`, `hasFiniteStencil_thincRecon`,
  `isConstantConsistent_thincRecon`, `thincRecon_isolatedDiscontinuity`, `thincMaxCFL`,
  `thincMaxCFL_def`, `thincMaxCFL_eq_one_sub_exp`, `thincMaxCFL_pos`, `thincMaxCFL_lt_one`,
  `thincNVD_le_inv_mul_iff`, `thincMaxCFL_strictAnti`,
  `thinc_satisfiesConvectionBoundedness_iff`, `thincMaxCFL_one_point_one_bounds`,
  `thincMaxCFL_two_bounds`, `thinc_beta11_cfl04_bounded`, `thinc_beta11_cfl05_overshoot`,
  `thinc_beta20_cfl02_bounded`, `thinc_beta20_cfl03_overshoot`, `newThincNVD`,
  `newThincNVD_def`, `newThincRecon`, `newThincRecon_def`, `hasFiniteStencil_newThincRecon`,
  `isConstantConsistent_newThincRecon`, `newThincRecon_isolatedDiscontinuity`,
  `newThincNVD_le_one`, `newThincNVD_le_inv_mul`, `self_le_newThincNVD`,
  `newThinc_satisfiesConvectionBoundedness`, `newThinc_two_maxCFL_iff`,
  `newThinc_vs_thinc_beta20_cfl04`, `squareWaveInitial`, `squareWaveInitial_def`,
  `squareWaveInitial_mem_Icc`, `cellAverageInt_squareWaveLeft_eq`,
  `squareWave_leftJump_isolatedDiscontinuity`, `squareWave_leftJump_newThinc_vs_thinc`,
  `zalesakVelocity`, `zalesakVelocity_def`, `zalesakVelocity_div_free`, `zalesakSlottedDisk`,
  `zalesakSlottedDisk_def`, `zalesakSlottedDisk_mem_Icc`, `advectionStep2DSplit`,
  `advectionStep2DSplit_def`, `advectionStep2DSplit_xSweep_bounded`,
  `advectionStep2DSplit_ySweep_bounded`, `advectionStep2DSplit_newThinc_bounded`,
  `advectionStep2DSplit_thinc_undershoot`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Sections 3.1
and 4:
- Section 3.1: `thincNVD`, `thincRecon`,
  `thincRecon_isolatedDiscontinuity`, `thincMaxCFL`, `thincNVD_le_inv_mul_iff`,
  `thincMaxCFL_strictAnti`, `thinc_satisfiesConvectionBoundedness_iff`.
- Section 3.1:
  `thincMaxCFL_one_point_one_bounds`, `thincMaxCFL_two_bounds`, `thinc_beta11_cfl04_bounded`,
  `thinc_beta11_cfl05_overshoot`, `thinc_beta20_cfl02_bounded`, `thinc_beta20_cfl03_overshoot`,
  `squareWaveInitial`, `squareWave_leftJump_isolatedDiscontinuity`.
- Section 4: `newThincNVD`,
  `newThincRecon`, `newThinc_satisfiesConvectionBoundedness`, `newThinc_two_maxCFL_iff`,
  `newThinc_vs_thinc_beta20_cfl04`, `zalesakVelocity`, `zalesakVelocity_div_free`,
  `zalesakSlottedDisk`, `advectionStep2DSplit`, `advectionStep2DSplit_newThinc_bounded`,
  `advectionStep2DSplit_thinc_undershoot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

/-! ### 1. Original THINC NVD and Reconstruction -/

section OriginalTHINC

/-- Normalised variable diagram (NVD) curve of the THINC reconstruction scheme across an isolated
discontinuity with steepness parameter `β`:
$$\tilde{\phi}_{i+1/2} = \frac{\sinh\beta + \cosh\beta - \exp(\beta(-2\tilde{\phi}_i + 1))}
{2\sinh\beta}.$$ -/
noncomputable def thincNVD (β t : ℝ) : ℝ :=
  (Real.sinh β + Real.cosh β - Real.exp (β * (-2 * t + 1))) / (2 * Real.sinh β)

theorem thincNVD_def (β t : ℝ) :
    thincNVD β t =
      (Real.sinh β + Real.cosh β - Real.exp (β * (-2 * t + 1))) / (2 * Real.sinh β) := rfl

/-- Equivalent exponential ratio form of `thincNVD β t` for `β ≠ 0`:
$$\frac{1 - \exp(-2\beta t)}{1 - \exp(-2\beta)}.$$ -/
theorem thincNVD_eq_one_sub_exp {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    thincNVD β t = (1 - Real.exp (-2 * β * t)) / (1 - Real.exp (-2 * β)) := by
  rw [thincNVD_def, Real.sinh_add_cosh, Real.sinh_eq]
  have hexp1 : Real.exp (β * (-2 * t + 1)) = Real.exp β * Real.exp (-2 * β * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp2 : Real.exp (-β) = Real.exp β * Real.exp (-2 * β) := by
    rw [← Real.exp_add]
    ring_nf
  have hne : 1 - Real.exp (-2 * β) ≠ 0 := by
    intro h
    have hexp : Real.exp (-2 * β) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at hexp
    exact hβ (by linarith)
  rw [hexp1, hexp2]
  field_simp [Real.exp_ne_zero β, hne]

/-- Endpoint normalization `thincNVD β 0 = 0` for `β ≠ 0`. -/
@[simp]
theorem thincNVD_zero {β : ℝ} (hβ : β ≠ 0) : thincNVD β 0 = 0 := by
  rw [thincNVD_eq_one_sub_exp hβ 0]
  simp

/-- Endpoint normalization `thincNVD β 1 = 1` for `β ≠ 0`. -/
@[simp]
theorem thincNVD_one {β : ℝ} (hβ : β ≠ 0) : thincNVD β 1 = 1 := by
  rw [thincNVD_eq_one_sub_exp hβ 1, mul_one]
  have hne : 1 - Real.exp (-2 * β) ≠ 0 := by
    intro h
    have hexp : Real.exp (-2 * β) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at hexp
    exact hβ (by linarith)
  exact div_self hne

private lemma one_sub_exp_neg_two_mul_pos {β : ℝ} (hβ : 0 < β) :
    0 < 1 - Real.exp (-2 * β) := by
  have hexp : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Nonnegativity of `thincNVD β t` for `0 < β` and `0 ≤ t`. -/
theorem thincNVD_nonneg {β t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t) : 0 ≤ thincNVD β t := by
  rw [thincNVD_eq_one_sub_exp hβ.ne' t]
  have hexp : Real.exp (-2 * β * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact div_nonneg (by linarith) (one_sub_exp_neg_two_mul_pos hβ).le

/-- Strict upper bound `thincNVD β t < 1` for `0 < β` and `t < 1`. -/
theorem thincNVD_lt_one {β t : ℝ} (hβ : 0 < β) (ht : t < 1) : thincNVD β t < 1 := by
  rw [thincNVD_eq_one_sub_exp hβ.ne' t, div_lt_one (one_sub_exp_neg_two_mul_pos hβ)]
  have hexp : Real.exp (-2 * β) < Real.exp (-2 * β * t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- Closed upper bound `thincNVD β t ≤ 1` for `0 < β` and `t ≤ 1`. -/
theorem thincNVD_le_one {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 1) : thincNVD β t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact (thincNVD_one hβ.ne').le
  · exact (thincNVD_lt_one hβ hlt).le

/-- Anti-diffusive lower bound `t ≤ thincNVD β t` for `0 < β` and `0 ≤ t ≤ 1`, proved via
convexity of `Real.exp`. -/
theorem self_le_thincNVD {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ thincNVD β t := by
  rw [thincNVD_eq_one_sub_exp hβ.ne' t]
  have hD : 0 < 1 - Real.exp (-2 * β) := one_sub_exp_neg_two_mul_pos hβ
  rw [le_div_iff₀ hD]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 * β))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hmul : t * (-2 * β) = -2 * β * t := by ring
  rw [hmul] at hconv
  linarith

private noncomputable def nvdRecon (f : ℝ → ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  if (φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨ (φ (i + 1) < φ i ∧ φ i < φ (i - 1)) then
    φ (i - 1) + (φ (i + 1) - φ (i - 1)) * f (normalisedCellAvg φ i)
  else φ i

private lemma hasFiniteStencil_nvdRecon (f : ℝ → ℝ) :
    HasFiniteStencil ({(-1 : ℤ), 0, 1} : Finset ℤ) (nvdRecon f) := by
  intro φ ψ j h
  have hm1 : φ (j - 1) = ψ (j - 1) := by simpa [sub_eq_add_neg] using h (-1) (by decide)
  have h0 : φ j = ψ j := by simpa using h 0 (by decide)
  have hp1 : φ (j + 1) = ψ (j + 1) := h 1 (by decide)
  have havg : normalisedCellAvg φ j = normalisedCellAvg ψ j := by
    rw [normalisedCellAvg_def, normalisedCellAvg_def, hm1, h0, hp1]
  simp only [nvdRecon, hm1, h0, hp1, havg]

private lemma isConstantConsistent_nvdRecon (f : ℝ → ℝ) :
    IsConstantConsistent (nvdRecon f) := by
  intro v j
  simp [nvdRecon]

private lemma nvdRecon_isolatedDiscontinuity {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {φ : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    (∀ k ≤ i - 1, nvdRecon f φ k = φ (i - 1)) ∧
      (∀ k ≥ i + 1, nvdRecon f φ k = φ (i + 1)) ∧
      normalisedInterfaceVal φ (nvdRecon f φ i) i = f (normalisedCellAvg φ i) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have hkm1 : φ (k - 1) = φ (i - 1) := hφ.left_const (by omega)
    have hk0 : φ k = φ (i - 1) := hφ.left_const hk
    simp [nvdRecon, hkm1, hk0]
  · have hk0 : φ k = φ (i + 1) := hφ.right_const hk
    have hkp1 : φ (k + 1) = φ (i + 1) := hφ.right_const (by omega)
    simp [nvdRecon, hk0, hkp1]
  · rcases eq_or_lt_of_le hφ.left_le with heq | hlt
    · have hcond : ¬ ((φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨
          (φ (i + 1) < φ i ∧ φ i < φ (i - 1))) := by
        intro h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      have hrec : nvdRecon f φ i = φ (i - 1) := by
        rw [nvdRecon]
        split_ifs
        exact heq.symm
      have havg : normalisedCellAvg φ i = 0 := by
        rw [normalisedCellAvg_def, heq, sub_self, zero_div]
      rw [hrec, normalisedInterfaceVal_def, sub_self, zero_div, havg, hf0]
    · have hcond : (φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨
          (φ (i + 1) < φ i ∧ φ i < φ (i - 1)) := Or.inl ⟨hlt, hφ.lt_right⟩
      have hrec : nvdRecon f φ i =
          φ (i - 1) + (φ (i + 1) - φ (i - 1)) * f (normalisedCellAvg φ i) := by
        rw [nvdRecon]
        split_ifs
        rfl
      rw [hrec, normalisedInterfaceVal_def, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hφ.sub_ne_zero]

/-- THINC cell-interface reconstruction operator with steepness parameter `β`: applies the
hyperbolic-tangent NVD curve across strictly monotone transitions and reverts to the cell average
otherwise. -/
noncomputable def thincRecon (β : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  if (φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨ (φ (i + 1) < φ i ∧ φ i < φ (i - 1)) then
    φ (i - 1) + (φ (i + 1) - φ (i - 1)) * thincNVD β (normalisedCellAvg φ i)
  else φ i

theorem thincRecon_def (β : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    thincRecon β φ i =
      if (φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨ (φ (i + 1) < φ i ∧ φ i < φ (i - 1)) then
        φ (i - 1) + (φ (i + 1) - φ (i - 1)) * thincNVD β (normalisedCellAvg φ i)
      else φ i := rfl

/-- `thincRecon β` uses the three-cell stencil `{-1, 0, 1}`. -/
theorem hasFiniteStencil_thincRecon (β : ℝ) :
    HasFiniteStencil ({(-1 : ℤ), 0, 1} : Finset ℤ) (thincRecon β) :=
  hasFiniteStencil_nvdRecon (thincNVD β)

/-- `thincRecon β` is constant-consistent for every `β : ℝ`. -/
theorem isConstantConsistent_thincRecon (β : ℝ) :
    IsConstantConsistent (thincRecon β) :=
  isConstantConsistent_nvdRecon (thincNVD β)

/-- Action of `thincRecon β` (`β ≠ 0`) across a perfect isolated discontinuity at cell `i`:
plateau interfaces remain undisturbed and the normalised interface value at `i + 1/2` equals
`thincNVD β (normalisedCellAvg φ i)`. -/
theorem thincRecon_isolatedDiscontinuity {β : ℝ} (hβ : β ≠ 0)
    {φ : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    (∀ k ≤ i - 1, thincRecon β φ k = φ (i - 1)) ∧
      (∀ k ≥ i + 1, thincRecon β φ k = φ (i + 1)) ∧
      normalisedInterfaceVal φ (thincRecon β φ i) i = thincNVD β (normalisedCellAvg φ i) :=
  nvdRecon_isolatedDiscontinuity (thincNVD_zero hβ) hφ

end OriginalTHINC

/-! ### 2. Exact Sharp CFL Condition and Parameter Monotonicity for THINC -/

section SharpCFL

/-- Sharp maximum Courant number $c_{\max}(\beta) = \frac{\sinh\beta}{\beta e^\beta}$ for the
THINC scheme with steepness parameter `β`. -/
noncomputable def thincMaxCFL (β : ℝ) : ℝ :=
  Real.sinh β / (β * Real.exp β)

theorem thincMaxCFL_def (β : ℝ) :
    thincMaxCFL β = Real.sinh β / (β * Real.exp β) := rfl

/-- Exponential ratio representation `thincMaxCFL β = (1 - exp (-2 * β)) / (2 * β)` for
`β ≠ 0`. -/
theorem thincMaxCFL_eq_one_sub_exp {β : ℝ} (hβ : β ≠ 0) :
    thincMaxCFL β = (1 - Real.exp (-2 * β)) / (2 * β) := by
  rw [thincMaxCFL_def, Real.sinh_eq]
  have hexp : Real.exp (-β) = Real.exp β * Real.exp (-2 * β) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  field_simp [hβ, Real.exp_ne_zero β]

/-- Strict positivity of `thincMaxCFL β` for `0 < β`. -/
theorem thincMaxCFL_pos {β : ℝ} (hβ : 0 < β) : 0 < thincMaxCFL β := by
  rw [thincMaxCFL_eq_one_sub_exp hβ.ne']
  exact div_pos (one_sub_exp_neg_two_mul_pos hβ) (by positivity)

/-- Strict upper bound `thincMaxCFL β < 1` for `0 < β`. -/
theorem thincMaxCFL_lt_one {β : ℝ} (hβ : 0 < β) : thincMaxCFL β < 1 := by
  rw [thincMaxCFL_eq_one_sub_exp hβ.ne', div_lt_one (by positivity)]
  have hexp : -2 * β + 1 < Real.exp (-2 * β) := Real.add_one_lt_exp (by linarith)
  linarith

/-- Exact NVD slope characterization for THINC: for `0 < β` and `0 < c`, the NVD curve satisfies
$\tilde{\phi}_{i+1/2} \le \frac{1}{c}\tilde{\phi}_i$ on $(0, 1)$ if and only if
$c \le c_{\max}(\beta)$. -/
theorem thincNVD_le_inv_mul_iff {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, thincNVD β t ≤ (1 / c) * t) ↔ c ≤ thincMaxCFL β := by
  have hD : 0 < 1 - Real.exp (-2 * β) := one_sub_exp_neg_two_mul_pos hβ
  rw [thincMaxCFL_eq_one_sub_exp hβ.ne']
  constructor
  · intro h
    have h_line : HasDerivAt (fun t : ℝ ↦ -2 * β * t) (-2 * β) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * β)
    have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * β * t)) (Real.exp 0 * (-2 * β)) 0 := by
      simpa using h_line.exp
    have h_num : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-2 * β * t)) (2 * β) 0 := by
      simpa using h_exp.const_sub 1
    have h_div : HasDerivAt (thincNVD β) ((2 * β) / (1 - Real.exp (-2 * β))) 0 := by
      have hfn : thincNVD β = fun t : ℝ ↦ (1 - Real.exp (-2 * β * t)) / (1 - Real.exp (-2 * β)) :=
        funext (thincNVD_eq_one_sub_exp hβ.ne')
      rw [hfn]
      exact h_num.div_const (1 - Real.exp (-2 * β))
    have h_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        t⁻¹ * (thincNVD β (0 + t) - thincNVD β 0) ≤ 1 / c := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [zero_add, thincNVD_zero hβ.ne', sub_zero]
      have ht0 : 0 < t := ht.1
      calc t⁻¹ * thincNVD β t
          ≤ t⁻¹ * ((1 / c) * t) := mul_le_mul_of_nonneg_left (h t ht) (inv_nonneg.mpr ht0.le)
        _ = 1 / c := by field_simp [ht0.ne']
    have h_slope : (2 * β) / (1 - Real.exp (-2 * β)) ≤ 1 / c :=
      le_of_tendsto h_div.tendsto_slope_zero_right h_ev
    have h1 : 2 * β ≤ (1 / c) * (1 - Real.exp (-2 * β)) := (div_le_iff₀ hD).mp h_slope
    have h2 : c * (2 * β) ≤ 1 - Real.exp (-2 * β) := by
      calc c * (2 * β) ≤ c * ((1 / c) * (1 - Real.exp (-2 * β))) :=
            mul_le_mul_of_nonneg_left h1 hc.le
        _ = 1 - Real.exp (-2 * β) := by field_simp [hc.ne']
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * β)).mpr h2
  · intro hc_le t ht
    rw [thincNVD_eq_one_sub_exp hβ.ne' t]
    have hmul : c * (2 * β) ≤ 1 - Real.exp (-2 * β) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * β)).mp hc_le
    have hexp : -2 * β * t + 1 ≤ Real.exp (-2 * β * t) := Real.add_one_le_exp (-2 * β * t)
    have hnum : 1 - Real.exp (-2 * β * t) ≤ 2 * β * t := by linarith
    have hprod : 1 - Real.exp (-2 * β * t) ≤ (1 / c) * t * (1 - Real.exp (-2 * β)) := by
      calc 1 - Real.exp (-2 * β * t)
          ≤ 2 * β * t := hnum
        _ = (1 / c) * t * (c * (2 * β)) := by field_simp [hc.ne']
        _ ≤ (1 / c) * t * (1 - Real.exp (-2 * β)) := by
            refine mul_le_mul_of_nonneg_left hmul ?_
            exact mul_nonneg (one_div_nonneg.mpr hc.le) ht.1.le
    exact (div_le_iff₀ hD).mpr hprod

/-- Strict anti-monotonicity of `thincMaxCFL` on `(0, ∞)`: larger steepness `β` strictly reduces
the maximum allowable Courant number. -/
theorem thincMaxCFL_strictAnti {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    thincMaxCFL β₂ < thincMaxCFL β₁ := by
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  rw [thincMaxCFL_eq_one_sub_exp hβ₁.ne', thincMaxCFL_eq_one_sub_exp hβ₂.ne']
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (Set.Ioi 0) :=
    ContinuousOn.div
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      continuous_id.continuousOn fun x hx ↦ ne_of_gt hx
  have hderiv : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
      deriv (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) x < 0 := by
    intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    have hu : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_id x).neg.exp
      simpa using h1.const_sub 1
    have hg : HasDerivAt (fun y : ℝ ↦ (1 - Real.exp (-y)) / y)
        ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
      hu.div (hasDerivAt_id x) hx0.ne'
    rw [hg.deriv]
    have hexp_inv : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hnum_eq : Real.exp (-x) * x - (1 - Real.exp (-x)) * 1 =
        Real.exp (-x) * (x + 1 - Real.exp x) := by
      rw [mul_sub, mul_add, mul_one, hexp_inv]
      ring
    rw [hnum_eq]
    have hlt : x + 1 < Real.exp x := Real.add_one_lt_exp hx0.ne'
    have hnum_neg : Real.exp (-x) * (x + 1 - Real.exp x) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos (-x)) (by linarith)
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hx0)
  have hanti : StrictAntiOn (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont hderiv
  have hres := hanti (by positivity : (0 : ℝ) < 2 * β₁)
    (by positivity : (0 : ℝ) < 2 * β₂) (by linarith)
  simpa only [neg_mul] using hres

/-- Exact discrete convection boundedness characterization for THINC: for `0 < β` and `0 < c < 1`,
`thincRecon β` preserves `SatisfiesConvectionBoundedness` across every isolated discontinuity if
and only if `c ≤ thincMaxCFL β`. -/
theorem thinc_satisfiesConvectionBoundedness_iff {β c : ℝ} (hβ : 0 < β)
    (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ φ i, IsPerfectIsolatedDiscontinuity φ i →
      SatisfiesConvectionBoundedness φ (advectionSchemeStep c (thincRecon β) φ) i) ↔
    c ≤ thincMaxCFL β := by
  constructor
  · intro hAll
    rw [← thincNVD_le_inv_mul_iff hβ hc0]
    intro t ht
    let φ := isolatedDiscontinuityProfile 0 t 1 0
    have hφ : IsPerfectIsolatedDiscontinuity φ 0 :=
      isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile ht.1.le ht.2 0
    have hnec := convectionBoundedness_necessary_of_finiteStencil hc0
      (hasFiniteStencil_thincRecon β) (isConstantConsistent_thincRecon β) hφ (hAll φ 0 hφ)
    have havg : normalisedCellAvg φ 0 = t := by
      rw [normalisedCellAvg_isolatedDiscontinuityProfile]
      ring
    have hnvd : normalisedInterfaceVal φ (thincRecon β φ 0) 0 = thincNVD β t := by
      rw [(thincRecon_isolatedDiscontinuity hβ.ne' hφ).2.2, havg]
    have hle := hnec.1
    rwa [hnvd, havg] at hle
  · intro hc_max φ i hφ
    change SatisfiesConvectionBoundedness φ (advectionStep c φ (thincRecon β φ)) i
    obtain ⟨hHalfL, hHalfR, hNVD⟩ := thincRecon_isolatedDiscontinuity hβ.ne' hφ
    set t := normalisedCellAvg φ i
    have ht0 : 0 ≤ t := normalisedCellAvg_nonneg hφ
    have ht1 : t < 1 := normalisedCellAvg_lt_one hφ
    refine satisfiesConvectionBoundedness_of_nvd hc0 hc1 hφ hHalfL hHalfR ?_ ?_ ?_
    · rw [hNVD]
      exact self_le_thincNVD hβ ht0 ht1.le
    · rw [hNVD]
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have h0 : t = 0 := ht_zero.symm
        change thincNVD β t ≤ (1 / c) * t
        rw [h0, thincNVD_zero hβ.ne', mul_zero]
      · exact (thincNVD_le_inv_mul_iff hβ hc0).mpr hc_max t ⟨ht_pos, ht1⟩
    · rw [hNVD]
      exact thincNVD_le_one hβ ht1.le

end SharpCFL

/-! ### 3. Concrete Parameter Evaluations ($\beta = 1.1$ and $\beta = 2.0$) -/

section ConcreteEvaluations

private lemma exp_neg_lt_of_sum_gt {x B : ℝ} (hx : 0 ≤ x) (n : ℕ) (hB : 0 < B)
    (hsum : B < ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ)) :
    Real.exp (-x) < 1 / B := by
  have hle : B < Real.exp x := lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg hx n)
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ hB hle

private lemma exp_neg_gt_of_nat_add {m : ℕ} (hm : 0 < m) {r : ℝ} (hr1 : r < 1) :
    (1 - r) / (2.7182818286 : ℝ) ^ m < Real.exp (-((m : ℝ) + r)) := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_inv : (2.7182818286 : ℝ)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos 1) he1
  have hr : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  have hexp_eq : Real.exp (-((m : ℝ) + r)) = Real.exp (-1) ^ m * Real.exp (-r) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [hexp_eq, div_eq_mul_inv, ← inv_pow, mul_comm (1 - r)]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hr1.le) with hr0 | hrpos
  · rw [← hr0, mul_zero]
    exact mul_pos (pow_pos (Real.exp_pos (-1)) m) (Real.exp_pos (-r))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity))
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ he1_inv (by positivity) hm.ne')
        (Real.exp_pos (-r)))

/-- Sharp rational bracket `2 / 5 < thincMaxCFL (11 / 10) < 1 / 2` for $\beta = 1.1$. -/
theorem thincMaxCFL_one_point_one_bounds :
    2 / 5 < thincMaxCFL (11 / 10) ∧ thincMaxCFL (11 / 10) < 1 / 2 := by
  rw [thincMaxCFL_eq_one_sub_exp (by norm_num)]
  have hexp_lt : Real.exp (-2 * (11 / 10 : ℝ)) < 3 / 25 := by
    have h := exp_neg_lt_of_sum_gt (x := (11 / 5 : ℝ)) (B := 25 / 3) (by norm_num) 6
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have heq : (-2 * (11 / 10 : ℝ)) = -(11 / 5 : ℝ) := by ring
    rw [heq]
    linarith
  have hexp_pos : 0 < Real.exp (-2 * (11 / 10 : ℝ)) := Real.exp_pos _
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- Sharp rational bracket `1 / 5 < thincMaxCFL 2 < 3 / 10` for $\beta = 2.0$. -/
theorem thincMaxCFL_two_bounds :
    1 / 5 < thincMaxCFL 2 ∧ thincMaxCFL 2 < 3 / 10 := by
  rw [thincMaxCFL_eq_one_sub_exp (by norm_num)]
  have hexp_lt : Real.exp (-2 * (2 : ℝ)) < 1 / 5 := by
    have h := exp_neg_lt_of_sum_gt (x := (4 : ℝ)) (B := 5) (by norm_num) 6
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have heq : (-2 * (2 : ℝ)) = -(4 : ℝ) := by ring
    rwa [heq]
  have hexp_pos : 0 < Real.exp (-2 * (2 : ℝ)) := Real.exp_pos _
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    calc 1 - Real.exp (-2 * (2 : ℝ))
        < 1 := by linarith
      _ < (3 / 10 : ℝ) * (2 * 2) := by norm_num

/-- At $\beta = 1.1$ and $c = 0.4$, `thincRecon` satisfies `SatisfiesConvectionBoundedness` across
every isolated discontinuity. -/
theorem thinc_beta11_cfl04_bounded {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    SatisfiesConvectionBoundedness φ (advectionSchemeStep (2 / 5) (thincRecon (11 / 10)) φ) i :=
  (thinc_satisfiesConvectionBoundedness_iff (by norm_num) (by norm_num) (by norm_num)).mpr
    thincMaxCFL_one_point_one_bounds.1.le φ i hφ

private lemma thinc_overshoot_of_nvd_gt {β c : ℝ} (hβ : 0 < β) (hc0 : 0 < c)
    (hgt : (1 / c) * (1 / 10) < thincNVD β (1 / 10)) :
    ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)
        (advectionSchemeStep c (thincRecon β)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)) 0 ∧
      advectionSchemeStep c (thincRecon β)
        (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 < 0 := by
  let φ := isolatedDiscontinuityProfile 0 (1 / 10) 1 0
  have hφ : IsPerfectIsolatedDiscontinuity φ 0 :=
    isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0
  obtain ⟨hHalfL, _, hNVD⟩ := thincRecon_isolatedDiscontinuity hβ.ne' hφ
  have havg : normalisedCellAvg φ 0 = 1 / 10 := by
    rw [normalisedCellAvg_isolatedDiscontinuityProfile]
    ring
  have hm1 : φ (0 - 1) = 0 :=
    isolatedDiscontinuityProfile_of_le 0 (1 / 10) 1 (by omega : (0 : ℤ) - 1 ≤ 0 - 1)
  have hp1 : φ (0 + 1) = 1 :=
    isolatedDiscontinuityProfile_of_ge 0 (1 / 10) 1 (by omega : 0 + 1 ≤ (0 : ℤ) + 1)
  have hrec0 : thincRecon β φ 0 = thincNVD β (1 / 10) := by
    have hval := interfaceVal_eq_of_normalised hφ.left_lt_right.ne (φHalf := thincRecon β φ 0)
    rw [hNVD, havg, hm1, hp1] at hval
    linarith
  have hrecm1 : thincRecon β φ (0 - 1) = 0 := by
    rw [hHalfL (0 - 1) le_rfl, hm1]
  refine ⟨?_, ?_⟩
  · intro hcb
    have hnec := convectionBoundedness_necessary_of_finiteStencil hc0
      (hasFiniteStencil_thincRecon β) (isConstantConsistent_thincRecon β) hφ hcb
    have hle := hnec.1
    rw [hNVD, havg] at hle
    linarith
  · rw [advectionSchemeStep_def, advectionStep_def,
      isolatedDiscontinuityProfile_self 0 (1 / 10) 1 0, hrec0, hrecm1, sub_zero]
    have hmul : 1 / 10 < c * thincNVD β (1 / 10) := by
      calc 1 / 10 = c * ((1 / c) * (1 / 10)) := by field_simp [hc0.ne']
        _ < c * thincNVD β (1 / 10) := mul_lt_mul_of_pos_left hgt hc0
    linarith

private lemma thincNVD_one_point_one_tenth_gt :
    (1 / (1 / 2 : ℝ)) * (1 / 10) < thincNVD (11 / 10) (1 / 10) := by
  rw [thincNVD_eq_one_sub_exp (by norm_num)]
  have hnum_exp : Real.exp (-2 * (11 / 10 : ℝ) * (1 / 10)) < 10000 / 12441 := by
    have h := exp_neg_lt_of_sum_gt (x := (11 / 50 : ℝ)) (B := 12441 / 10000) (by norm_num) 3
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have heq : (-2 * (11 / 10 : ℝ) * (1 / 10)) = -(11 / 50 : ℝ) := by ring
    rw [heq]
    linarith
  have hden_exp : (1 - (1 / 5 : ℝ)) / (2.7182818286 : ℝ) ^ 2 <
      Real.exp (-2 * (11 / 10 : ℝ)) := by
    have h := exp_neg_gt_of_nat_add (by omega : 0 < 2) (r := (1 / 5 : ℝ)) (by norm_num)
    have heq : -((2 : ℕ) + (1 / 5 : ℝ)) = -2 * (11 / 10 : ℝ) := by norm_num
    rwa [heq] at h
  have hden_pos : 0 < 1 - Real.exp (-2 * (11 / 10 : ℝ)) :=
    one_sub_exp_neg_two_mul_pos (by norm_num)
  rw [lt_div_iff₀ hden_pos]
  have hden_bound : (1 : ℝ) / 10 < (1 - (1 / 5 : ℝ)) / (2.7182818286 : ℝ) ^ 2 := by norm_num
  have hrhs : (1 / (1 / 2 : ℝ)) * (1 / 10) * (1 - Real.exp (-2 * (11 / 10 : ℝ))) <
      (1 / 5 : ℝ) * (1 - 1 / 10) := by
    have h1 : (1 / (1 / 2 : ℝ)) * (1 / 10) = 1 / 5 := by norm_num
    rw [h1]
    nlinarith
  linarith

private lemma thincNVD_two_tenth_gt :
    (1 / 3 : ℝ) < thincNVD 2 (1 / 10) := by
  rw [thincNVD_eq_one_sub_exp (by norm_num)]
  have hnum_exp : Real.exp (-2 * (2 : ℝ) * (1 / 10)) < 5000 / 7459 := by
    have h := exp_neg_lt_of_sum_gt (x := (2 / 5 : ℝ)) (B := 7459 / 5000) (by norm_num) 6
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have heq : (-2 * (2 : ℝ) * (1 / 10)) = -(2 / 5 : ℝ) := by ring
    rw [heq]
    linarith
  have hden_exp : (1 - (0 : ℝ)) / (2.7182818286 : ℝ) ^ 4 < Real.exp (-2 * (2 : ℝ)) := by
    have h := exp_neg_gt_of_nat_add (by omega : 0 < 4) (r := (0 : ℝ)) (by norm_num)
    have heq : -((4 : ℕ) + (0 : ℝ)) = -2 * (2 : ℝ) := by norm_num
    rwa [heq] at h
  have hden_pos : 0 < 1 - Real.exp (-2 * (2 : ℝ)) := one_sub_exp_neg_two_mul_pos (by norm_num)
  rw [lt_div_iff₀ hden_pos]
  calc (1 / 3 : ℝ) * (1 - Real.exp (-2 * (2 : ℝ)))
      < (1 / 3 : ℝ) * (1 - (1 - (0 : ℝ)) / (2.7182818286 : ℝ) ^ 4) := by gcongr
    _ < 1 - 5000 / 7459 := by norm_num
    _ < 1 - Real.exp (-2 * (2 : ℝ) * (1 / 10)) := by linarith

/-- At $\beta = 1.1$ and $c = 0.5$, on the isolated discontinuity `(0, 1/10, 1)` (where
$\tilde{\phi}_0 = 0.1 < 0.5$), `thincNVD` violates the CFL slope condition,
`SatisfiesConvectionBoundedness` fails, and cell `0` develops a negative undershoot. -/
theorem thinc_beta11_cfl05_overshoot :
    (1 / (1 / 2 : ℝ)) * (1 / 10) < thincNVD (11 / 10) (1 / 10) ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)
        (advectionSchemeStep (1 / 2) (thincRecon (11 / 10))
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)) 0 ∧
      advectionSchemeStep (1 / 2) (thincRecon (11 / 10))
        (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 < 0 :=
  ⟨thincNVD_one_point_one_tenth_gt,
    thinc_overshoot_of_nvd_gt (by norm_num) (by norm_num) thincNVD_one_point_one_tenth_gt⟩

/-- At $\beta = 2.0$ and $c = 0.2$, `thincRecon` satisfies `SatisfiesConvectionBoundedness` across
every isolated discontinuity. -/
theorem thinc_beta20_cfl02_bounded {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    SatisfiesConvectionBoundedness φ (advectionSchemeStep (1 / 5) (thincRecon 2) φ) i :=
  (thinc_satisfiesConvectionBoundedness_iff (by norm_num) (by norm_num) (by norm_num)).mpr
    thincMaxCFL_two_bounds.1.le φ i hφ

/-- At $\beta = 2.0$ and $c = 0.3$, on the isolated discontinuity `(0, 1/10, 1)`, `thincNVD`
violates $\tilde{\phi}_{1/2} \le \frac{1}{c}\tilde{\phi}_0$, `SatisfiesConvectionBoundedness` fails,
and cell `0` develops a negative undershoot. -/
theorem thinc_beta20_cfl03_overshoot :
    (1 / (3 / 10 : ℝ)) * (1 / 10) < thincNVD 2 (1 / 10) ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)
        (advectionSchemeStep (3 / 10) (thincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)) 0 ∧
      advectionSchemeStep (3 / 10) (thincRecon 2)
        (isolatedDiscontinuityProfile 0 (1 / 10) 1 0) 0 < 0 := by
  have hgt : (1 / (3 / 10 : ℝ)) * (1 / 10) < thincNVD 2 (1 / 10) := by
    have heq : (1 / (3 / 10 : ℝ)) * (1 / 10) = 1 / 3 := by norm_num
    rw [heq]
    exact thincNVD_two_tenth_gt
  exact ⟨hgt, thinc_overshoot_of_nvd_gt (by norm_num) (by norm_num) hgt⟩

end ConcreteEvaluations

/-! ### 4. Improved THINC Scheme -/

section ImprovedTHINC

/-- Improved THINC NVD curve with upper linear slope cap $2.5\,\tilde{\phi}_i$:
$$\tilde{\phi}_{i+1/2} = \min\!\left(
  \frac{\sinh\beta + \cosh\beta - \exp(\beta(-2\tilde{\phi}_i + 1))}{2\sinh\beta},\;
  \frac{5}{2}\tilde{\phi}_i
\right).$$ -/
noncomputable def newThincNVD (β t : ℝ) : ℝ :=
  min (thincNVD β t) ((5 / 2 : ℝ) * t)

theorem newThincNVD_def (β t : ℝ) :
    newThincNVD β t = min (thincNVD β t) ((5 / 2 : ℝ) * t) := rfl

/-- Improved THINC cell-interface reconstruction operator using `newThincNVD β`. -/
noncomputable def newThincRecon (β : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  if (φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨ (φ (i + 1) < φ i ∧ φ i < φ (i - 1)) then
    φ (i - 1) + (φ (i + 1) - φ (i - 1)) * newThincNVD β (normalisedCellAvg φ i)
  else φ i

theorem newThincRecon_def (β : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    newThincRecon β φ i =
      if (φ (i - 1) < φ i ∧ φ i < φ (i + 1)) ∨ (φ (i + 1) < φ i ∧ φ i < φ (i - 1)) then
        φ (i - 1) + (φ (i + 1) - φ (i - 1)) * newThincNVD β (normalisedCellAvg φ i)
      else φ i := rfl

/-- `newThincRecon β` uses the three-cell stencil `{-1, 0, 1}`. -/
theorem hasFiniteStencil_newThincRecon (β : ℝ) :
    HasFiniteStencil ({(-1 : ℤ), 0, 1} : Finset ℤ) (newThincRecon β) :=
  hasFiniteStencil_nvdRecon (newThincNVD β)

/-- `newThincRecon β` is constant-consistent for every `β : ℝ`. -/
theorem isConstantConsistent_newThincRecon (β : ℝ) :
    IsConstantConsistent (newThincRecon β) :=
  isConstantConsistent_nvdRecon (newThincNVD β)

@[simp]
private lemma newThincNVD_zero {β : ℝ} (hβ : β ≠ 0) : newThincNVD β 0 = 0 := by
  simp [newThincNVD, thincNVD_zero hβ]

/-- Action of `newThincRecon β` (`β ≠ 0`) across a perfect isolated discontinuity at cell `i`. -/
theorem newThincRecon_isolatedDiscontinuity {β : ℝ} (hβ : β ≠ 0)
    {φ : ℤ → ℝ} {i : ℤ} (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    (∀ k ≤ i - 1, newThincRecon β φ k = φ (i - 1)) ∧
      (∀ k ≥ i + 1, newThincRecon β φ k = φ (i + 1)) ∧
      normalisedInterfaceVal φ (newThincRecon β φ i) i =
        newThincNVD β (normalisedCellAvg φ i) :=
  nvdRecon_isolatedDiscontinuity (newThincNVD_zero hβ) hφ

/-- Upper bound `newThincNVD β t ≤ 1` for `0 < β` and `t ≤ 1`. -/
theorem newThincNVD_le_one {β t : ℝ} (hβ : 0 < β) (ht : t ≤ 1) :
    newThincNVD β t ≤ 1 :=
  (min_le_left _ _).trans (thincNVD_le_one hβ ht)

/-- CFL slope bound `newThincNVD β t ≤ (1 / c) * t` for all `β`, `0 ≤ t`, and `0 < c ≤ 2 / 5`. -/
theorem newThincNVD_le_inv_mul {β t c : ℝ} (ht : 0 ≤ t)
    (hc0 : 0 < c) (hc : c ≤ 2 / 5) :
    newThincNVD β t ≤ (1 / c) * t := by
  refine (min_le_right _ _).trans ?_
  have hslope : (5 / 2 : ℝ) ≤ 1 / c := by
    rw [le_div_iff₀ hc0]
    linarith
  exact mul_le_mul_of_nonneg_right hslope ht

/-- Anti-diffusive lower bound `t ≤ newThincNVD β t` for `0 < β` and `0 ≤ t ≤ 1`. -/
theorem self_le_newThincNVD {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ newThincNVD β t := by
  rw [newThincNVD_def, le_min_iff]
  exact ⟨self_le_thincNVD hβ ht0 ht1, by linarith⟩

/-- Unconditional convection boundedness of the improved THINC scheme: for ALL `β > 0` and ALL
Courant numbers `0 < c ≤ 2 / 5`, `newThincRecon β` preserves `SatisfiesConvectionBoundedness`
across every perfect isolated discontinuity. -/
theorem newThinc_satisfiesConvectionBoundedness {β c : ℝ} (hβ : 0 < β)
    (hc0 : 0 < c) (hc : c ≤ 2 / 5) {φ : ℤ → ℝ} {i : ℤ}
    (hφ : IsPerfectIsolatedDiscontinuity φ i) :
    SatisfiesConvectionBoundedness φ (advectionSchemeStep c (newThincRecon β) φ) i := by
  have hc1 : c < 1 := by linarith
  change SatisfiesConvectionBoundedness φ (advectionStep c φ (newThincRecon β φ)) i
  obtain ⟨hHalfL, hHalfR, hNVD⟩ := newThincRecon_isolatedDiscontinuity hβ.ne' hφ
  set t := normalisedCellAvg φ i
  have ht0 : 0 ≤ t := normalisedCellAvg_nonneg hφ
  have ht1 : t < 1 := normalisedCellAvg_lt_one hφ
  refine satisfiesConvectionBoundedness_of_nvd hc0 hc1 hφ hHalfL hHalfR ?_ ?_ ?_
  · rw [hNVD]
    exact self_le_newThincNVD hβ ht0 ht1.le
  · rw [hNVD]
    exact newThincNVD_le_inv_mul ht0 hc0 hc
  · rw [hNVD]
    exact newThincNVD_le_one hβ ht1.le

/-- Exact maximum CFL number $c_{\max} = 0.4$ for the improved THINC scheme at $\beta = 2.0$:
for `0 < c`, `newThincRecon 2` satisfies `SatisfiesConvectionBoundedness` across every
isolated discontinuity if and only if `c ≤ 2 / 5`. -/
theorem newThinc_two_maxCFL_iff {c : ℝ} (hc0 : 0 < c) :
    (∀ φ i, IsPerfectIsolatedDiscontinuity φ i →
      SatisfiesConvectionBoundedness φ (advectionSchemeStep c (newThincRecon 2) φ) i) ↔
    c ≤ 2 / 5 := by
  constructor
  · intro hAll
    let φ := isolatedDiscontinuityProfile 0 (1 / 10) 1 0
    have hφ : IsPerfectIsolatedDiscontinuity φ 0 :=
      isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) 0
    have hnec := convectionBoundedness_necessary_of_finiteStencil hc0
      (hasFiniteStencil_newThincRecon 2) (isConstantConsistent_newThincRecon 2) hφ (hAll φ 0 hφ)
    have havg : normalisedCellAvg φ 0 = 1 / 10 := by
      rw [normalisedCellAvg_isolatedDiscontinuityProfile]
      ring
    have hmin : newThincNVD 2 (1 / 10) = 1 / 4 := by
      rw [newThincNVD_def]
      have hgt : (5 / 2 : ℝ) * (1 / 10) < thincNVD 2 (1 / 10) := by
        linarith [thincNVD_two_tenth_gt]
      rw [min_eq_right hgt.le]
      norm_num
    have hle := hnec.1
    rw [(newThincRecon_isolatedDiscontinuity (by norm_num) hφ).2.2, havg, hmin] at hle
    have hmul : 10 * c ≤ 4 := by
      calc 10 * c = 4 * (10 * c * (1 / 4)) := by ring
        _ ≤ 4 * (10 * c * ((1 / c) * (1 / 10))) := by
            gcongr
        _ = 4 := by field_simp [hc0.ne']
    linarith
  · intro hc φ i hφ
    exact newThinc_satisfiesConvectionBoundedness (by norm_num) hc0 hc hφ

/-- Direct comparison at $\beta = 2.0$ and $c = 0.4$: `newThincRecon 2` satisfies
`SatisfiesConvectionBoundedness` across every isolated discontinuity, whereas `thincRecon 2`
violates it on `isolatedDiscontinuityProfile 0 (1 / 10) 1 0`. -/
theorem newThinc_vs_thinc_beta20_cfl04 :
    (∀ φ i, IsPerfectIsolatedDiscontinuity φ i →
      SatisfiesConvectionBoundedness φ (advectionSchemeStep (2 / 5) (newThincRecon 2) φ) i) ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)
        (advectionSchemeStep (2 / 5) (thincRecon 2)
          (isolatedDiscontinuityProfile 0 (1 / 10) 1 0)) 0 := by
  refine ⟨fun φ i hφ ↦ newThinc_satisfiesConvectionBoundedness (by norm_num) (by norm_num)
    le_rfl hφ, ?_⟩
  have hgt : (1 / (2 / 5 : ℝ)) * (1 / 10) < thincNVD 2 (1 / 10) := by
    linarith [thincNVD_two_tenth_gt]
  exact (thinc_overshoot_of_nvd_gt (by norm_num) (by norm_num) hgt).1

end ImprovedTHINC

/-! ### 5. 1D Square-Wave Advection and 2D Zalesak Slotted-Disk Rotation -/

section BenchmarkTests

/-- Initial profile $\phi(x, 0)$ for the 1D square-wave advection benchmark on $[-1, 1]$:
$1$ on $[-0.4, 0.4]$ and $0$ otherwise. -/
noncomputable def squareWaveInitial (x : ℝ) : ℝ :=
  if -2 / 5 ≤ x ∧ x ≤ 2 / 5 then 1 else 0

theorem squareWaveInitial_def (x : ℝ) :
    squareWaveInitial x = if -2 / 5 ≤ x ∧ x ≤ 2 / 5 then 1 else 0 := rfl

/-- The 1D square-wave initial profile takes values in `[0, 1]` everywhere. -/
theorem squareWaveInitial_mem_Icc (x : ℝ) :
    squareWaveInitial x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [squareWaveInitial_def]
  split_ifs <;> norm_num

private lemma squareWaveInitial_min_zero_eq (x : ℝ) :
    squareWaveInitial (min x 0) = if -2 / 5 ≤ x then 1 else 0 := by
  rw [squareWaveInitial_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (le_trans h1.1 (min_le_left x 0)) h2
  · exact absurd ⟨le_min h2 (by norm_num), (min_le_right x 0).trans (by norm_num)⟩ h1
  · rfl

private lemma intervalIntegral_eq_const_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, f x = c) :
    ∫ x in a..b, f x = (b - a) * c := by
  have hae : f =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] fun _ ↦ c := by
    rw [Set.uIoc_of_le hab, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hf
  rw [intervalIntegral.integral_congr_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp hae),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma intervalIntegrable_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, f x = c) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := c)).congr_uIoo fun x hx ↦ ?_
  rw [Set.uIoo_of_le hab] at hx
  exact (hf x hx).symm

/-- Exact cell averages of the left-jump extension `x ↦ squareWaveInitial (min x 0)` on any
uniform grid of width `h > 0` where cell `i` straddles $x = -0.4$: the cell averages equal
`isolatedDiscontinuityProfile 0 ((cellRightEdge h i + 2 / 5) / h) 1 i`. -/
theorem cellAverageInt_squareWaveLeft_eq {h : ℝ} (hh : 0 < h) {i : ℤ}
    (hL : cellLeftEdge h i < -2 / 5) (hR : -2 / 5 < cellRightEdge h i) :
    cellAverageInt h (fun x ↦ squareWaveInitial (min x 0)) =
      isolatedDiscontinuityProfile 0 ((cellRightEdge h i + 2 / 5) / h) 1 i := by
  ext k
  have hfn : (fun x ↦ squareWaveInitial (min x 0)) = fun x ↦ if -2 / 5 ≤ x then 1 else 0 :=
    funext squareWaveInitial_min_zero_eq
  rw [cellAverageInt_def, hfn, smul_eq_mul]
  rcases lt_trichotomy k i with hk | hki | hk
  · rw [isolatedDiscontinuityProfile_of_le _ _ _ (by omega : k ≤ i - 1)]
    have hle : cellLeftEdge h k ≤ cellRightEdge h k := (cellLeftEdge_lt_cellRightEdge hh k).le
    have hR_le : cellRightEdge h k ≤ -2 / 5 := by
      have hk_cast : (k : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ i - 1)
      have hL' : ((i : ℝ) - 1 / 2) * h < -2 / 5 := by rwa [← cellLeftEdge_def]
      rw [cellRightEdge_def]
      nlinarith
    have hint : ∫ x in cellLeftEdge h k..cellRightEdge h k,
        (if (-2 / 5 : ℝ) ≤ x then (1 : ℝ) else 0) = 0 := by
      have h0 := intervalIntegral_eq_const_of_eqOn_Ioo hle
        (f := fun x : ℝ ↦ if (-2 / 5 : ℝ) ≤ x then (1 : ℝ) else 0) (c := 0) fun x hx ↦ by
        have hlt : ¬ (-2 / 5 ≤ x) := by linarith [hx.2]
        simp [hlt]
      simpa using h0
    rw [hint, mul_zero]
  · rw [hki, isolatedDiscontinuityProfile_self]
    have hf1 : ∀ x ∈ Set.Ioo (cellLeftEdge h i) (-2 / 5),
        (if (-2 / 5 : ℝ) ≤ x then (1 : ℝ) else 0) = 0 := by
      intro x hx
      have hlt : ¬ (-2 / 5 ≤ x) := by linarith [hx.2]
      simp [hlt]
    have hf2 : ∀ x ∈ Set.Ioo (-2 / 5) (cellRightEdge h i),
        (if (-2 / 5 : ℝ) ≤ x then (1 : ℝ) else 0) = 1 := by
      intro x hx
      have hge : -2 / 5 ≤ x := hx.1.le
      simp [hge]
    have hi1 := intervalIntegrable_of_eqOn_Ioo hL.le hf1
    have hi2 := intervalIntegrable_of_eqOn_Ioo hR.le hf2
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_eq_const_of_eqOn_Ioo hL.le hf1,
      intervalIntegral_eq_const_of_eqOn_Ioo hR.le hf2]
    ring
  · rw [isolatedDiscontinuityProfile_of_ge _ _ _ (by omega : i + 1 ≤ k)]
    have hle : cellLeftEdge h k ≤ cellRightEdge h k := (cellLeftEdge_lt_cellRightEdge hh k).le
    have hL_gt : -2 / 5 < cellLeftEdge h k := by
      have hk_cast : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ k)
      have hR' : -2 / 5 < ((i : ℝ) + 1 / 2) * h := by rwa [← cellRightEdge_def]
      rw [cellLeftEdge_def]
      nlinarith
    have hint : ∫ x in cellLeftEdge h k..cellRightEdge h k,
        (if (-2 / 5 : ℝ) ≤ x then (1 : ℝ) else 0) =
        (cellRightEdge h k - cellLeftEdge h k) * 1 :=
      intervalIntegral_eq_const_of_eqOn_Ioo hle fun x hx ↦ by
        have hge : -2 / 5 ≤ x := by linarith [hx.1]
        simp [hge]
    rw [hint, mul_one, cellRightEdge_sub_cellLeftEdge, inv_mul_cancel₀ hh.ne']

/-- Across the left jump $x = -0.4$ of `squareWaveInitial`, the uniform cell averages form a
perfect isolated discontinuity at any straddling cell `i`. -/
theorem squareWave_leftJump_isolatedDiscontinuity {h : ℝ} (hh : 0 < h) {i : ℤ}
    (hL : cellLeftEdge h i < -2 / 5) (hR : -2 / 5 < cellRightEdge h i) :
    IsPerfectIsolatedDiscontinuity
      (cellAverageInt h (fun x ↦ squareWaveInitial (min x 0))) i := by
  rw [cellAverageInt_squareWaveLeft_eq hh hL hR]
  have hsub : cellRightEdge h i - cellLeftEdge h i = h := cellRightEdge_sub_cellLeftEdge h i
  have hm0 : 0 ≤ (cellRightEdge h i + 2 / 5) / h := div_nonneg (by linarith) hh.le
  have hm1 : (cellRightEdge h i + 2 / 5) / h < 1 := (div_lt_one hh).mpr (by linarith)
  exact isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile hm0 hm1 i

/-- Concrete 1D square-wave benchmark witness at mesh width $h = 1/24$ across the left jump at cell
$i = -10$ (where cell average $\tilde{\phi}_{-10} = 1/10$) and CFL $c = 0.4$: `newThincRecon 2`
satisfies `SatisfiesConvectionBoundedness` whereas `thincRecon 2` violates it. -/
theorem squareWave_leftJump_newThinc_vs_thinc :
    let φ := cellAverageInt (1 / 24) (fun x ↦ squareWaveInitial (min x 0))
    SatisfiesConvectionBoundedness φ (advectionSchemeStep (2 / 5) (newThincRecon 2) φ) (-10) ∧
      ¬ SatisfiesConvectionBoundedness φ (advectionSchemeStep (2 / 5) (thincRecon 2) φ) (-10) := by
  intro φ
  have hL : cellLeftEdge (1 / 24) (-10) < -2 / 5 := by
    rw [cellLeftEdge_def]; norm_num
  have hR : -2 / 5 < cellRightEdge (1 / 24) (-10) := by
    rw [cellRightEdge_def]; norm_num
  have hφ : IsPerfectIsolatedDiscontinuity φ (-10) :=
    squareWave_leftJump_isolatedDiscontinuity (by norm_num) hL hR
  refine ⟨newThinc_satisfiesConvectionBoundedness (by norm_num) (by norm_num) le_rfl hφ, ?_⟩
  have hφ_eq : φ = isolatedDiscontinuityProfile 0 (1 / 10) 1 (-10) := by
    have h := cellAverageInt_squareWaveLeft_eq (by norm_num : (0 : ℝ) < 1 / 24) hL hR
    have hval : (cellRightEdge (1 / 24) (-10) + 2 / 5) / (1 / 24 : ℝ) = 1 / 10 := by
      rw [cellRightEdge_def]; norm_num
    rwa [hval] at h
  intro hcb
  have hnec := convectionBoundedness_necessary_of_finiteStencil (by norm_num)
    (hasFiniteStencil_thincRecon 2) (isConstantConsistent_thincRecon 2) hφ hcb
  have havg : normalisedCellAvg φ (-10) = 1 / 10 := by
    rw [hφ_eq, normalisedCellAvg_isolatedDiscontinuityProfile]
    ring
  have hle := hnec.1
  rw [(thincRecon_isolatedDiscontinuity (by norm_num) hφ).2.2, havg] at hle
  linarith [thincNVD_two_tenth_gt]

/-- Solid-body rotation velocity field $(u, v) = (-\omega(y - y_0), \omega(x - x_0))$ for the 2D
Zalesak slotted-disk rotation test. -/
def zalesakVelocity (ω x₀ y₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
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
def advectionStep2DSplit (cx cy : ℝ) (Rx Ry : (ℤ → ℝ) → ℤ → ℝ)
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

/-- Concrete 2D split comparison at `cx = 2 / 5, cy = 2 / 5` and $\beta = 2.0$ on a 2D isolated
step profile taking values in `[0, 1]`: `newThincRecon 2` preserves `[0, 1]` everywhere and
directional convection boundedness on every row, while `thincRecon 2` produces a strict negative
undershoot at `(0, 0)`. -/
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
    have hgt : (1 / (2 / 5 : ℝ)) * (1 / 10) < thincNVD 2 (1 / 10) := by
      linarith [thincNVD_two_tenth_gt]
    exact (thinc_overshoot_of_nvd_gt (by norm_num) (by norm_num) hgt).2

end BenchmarkTests

end Papers.arxiv_2411_06152
