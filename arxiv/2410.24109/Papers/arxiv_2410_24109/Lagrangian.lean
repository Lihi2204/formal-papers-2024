module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Complex $\phi^4$ and Complex Sine-Gordon Lagrangians, Action, and Residuals

Lagrangian densities, proximity bounds, 1+1-dimensional rectangular action stationarity,
rectangular integration-by-parts and double-integral variational tools, and Euler-Lagrange PDE
residuals for the universal renormalization-group $Q$-ball equation and the integrable complex
sine-Gordon ($\mathbb{C}$sG) approximation in `arXiv:2410.24109v1`.

## Main declarations

* `rgLagrangian`, `csgLagrangian`: the complex $\phi^4$ Lagrangian density
  $\mathcal{L} = |\partial\Psi|^2 - |\Psi|^2 + |\Psi|^4$ and the $\mathbb{C}$sG Lagrangian
  $\mathcal{L}_{\mathbb{C}\mathrm{sG}} = \mathcal{L} / (1 - |\Psi|^2)$.
* `csgLagrangian_eq_div_sub`, `csgLagrangian_eq_one_add_mul_rgLagrangian`,
  `abs_csgLagrangian_sub_rgLagrangian_le`, `csgLagrangian_factor_sub_one_isBigO`,
  `csgLagrangian_sub_rgLagrangian_isBigO`: algebraic proximity and $\mathcal{O}(|\Psi|^2)$
  factor asymptotic between the two Lagrangians.
* `rectAction`, `IsStationaryRect`: the (1+1)-dimensional rectangular action functional and
  vanishing first variation against $C^2$ variations compactly supported inside
  $(t_1, t_2) \times (x_1, x_2)$.
* `exists_rect_bump`, `hasDerivAt_rectAction_of_contDiffOn`, `ibp_partialFst_re`,
  `ibp_partialSnd_re`, `doubleIntegral_pos_of_continuousOn`, `doubleIntegral_add`,
  `doubleIntegral_sub`, `doubleIntegral_const_mul`: rectangular variational calculus toolkit.
* `rgResidual`, `csgResidual`: PDE residuals for the universal RG $Q$-ball equation and the
  complex sine-Gordon equation (their Euler-Lagrange equivalences are proved in `EulerLagrange`).

## Source correspondence

* `RG_oscillon_short_v8.tex` Sections III and IV (lines 316-320,
  353-360): complex $\phi^4$ Lagrangian (Eq. (16)), complex sine-Gordon equation (Eq. (19)), and
  complex sine-Gordon Lagrangian (Eq. (20)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval RealInnerProductSpace

/-! ### 1. Lagrangian Densities and Proximity -/

section Lagrangians

/-- Universal complex $\phi^4$ Lagrangian density
`minkowskiNormGradSq ψ p - ‖ψ p‖ ^ 2 + ‖ψ p‖ ^ 4` on `ℝ × ℝ → ℂ`. -/
def rgLagrangian (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  minkowskiNormGradSq ψ p - ‖ψ p‖ ^ 2 + ‖ψ p‖ ^ 4

/-- Definitional unfolding of `rgLagrangian`. -/
theorem rgLagrangian_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgLagrangian ψ p = minkowskiNormGradSq ψ p - ‖ψ p‖ ^ 2 + ‖ψ p‖ ^ 4 := by rfl

/-- Pointwise evaluation formula for `rgLagrangian`. -/
@[simp]
theorem rgLagrangian_apply (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgLagrangian ψ p = minkowskiNormGradSq ψ p - ‖ψ p‖ ^ 2 + ‖ψ p‖ ^ 4 := by rfl

/-- Complex sine-Gordon Lagrangian density `rgLagrangian ψ p / (1 - ‖ψ p‖ ^ 2)`. -/
def csgLagrangian (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  rgLagrangian ψ p / (1 - ‖ψ p‖ ^ 2)

/-- Definitional unfolding of `csgLagrangian`. -/
theorem csgLagrangian_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csgLagrangian ψ p = rgLagrangian ψ p / (1 - ‖ψ p‖ ^ 2) := by rfl

/-- Pointwise evaluation formula for `csgLagrangian`. -/
@[simp]
theorem csgLagrangian_apply (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csgLagrangian ψ p =
      (minkowskiNormGradSq ψ p - ‖ψ p‖ ^ 2 + ‖ψ p‖ ^ 4) / (1 - ‖ψ p‖ ^ 2) := by
  rw [csgLagrangian_def, rgLagrangian_def]

private lemma one_sub_norm_sq_ne_zero {z : ℂ} (hz : ‖z‖ ≠ 1) : 1 - ‖z‖ ^ 2 ≠ 0 := by
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have hsub : 1 - ‖z‖ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
  rw [hfac]
  exact mul_ne_zero hsub hpos.ne'

/-- Positivity of `1 - ‖z‖ ^ 2` inside the open unit disk `‖z‖ < 1`. -/
theorem one_sub_norm_sq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have hsub : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
  rw [hfac]
  exact mul_pos hsub hpos

/-- Away from unit amplitude `‖ψ p‖ = 1`, the complex sine-Gordon Lagrangian splits into
`minkowskiNormGradSq ψ p / (1 - ‖ψ p‖ ^ 2) - ‖ψ p‖ ^ 2`. -/
theorem csgLagrangian_eq_div_sub {ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (h : ‖ψ p‖ ≠ 1) :
    csgLagrangian ψ p = minkowskiNormGradSq ψ p / (1 - ‖ψ p‖ ^ 2) - ‖ψ p‖ ^ 2 := by
  have hne : 1 - ‖ψ p‖ ^ 2 ≠ 0 := one_sub_norm_sq_ne_zero h
  rw [csgLagrangian_apply]
  field_simp [hne]
  ring

/-- Inside the unit disk `‖ψ p‖ < 1`, the complex sine-Gordon Lagrangian differs from the
complex $\phi^4$ Lagrangian by the multiplicative factor `1 + ‖ψ p‖ ^ 2 / (1 - ‖ψ p‖ ^ 2)`. -/
theorem csgLagrangian_eq_one_add_mul_rgLagrangian {ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (h : ‖ψ p‖ < 1) :
    csgLagrangian ψ p = (1 + ‖ψ p‖ ^ 2 / (1 - ‖ψ p‖ ^ 2)) * rgLagrangian ψ p := by
  have hne : 1 - ‖ψ p‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos h).ne'
  rw [csgLagrangian_def]
  field_simp [hne]
  ring

/-- Uniform quadratic proximity bound between the two Lagrangians when `‖ψ p‖ ^ 2 ≤ 1 / 2`. -/
theorem abs_csgLagrangian_sub_rgLagrangian_le {ψ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (h : ‖ψ p‖ ^ 2 ≤ 1 / 2) :
    |csgLagrangian ψ p - rgLagrangian ψ p| ≤ 2 * ‖ψ p‖ ^ 2 * |rgLagrangian ψ p| := by
  have hden : 1 / 2 ≤ 1 - ‖ψ p‖ ^ 2 := by linarith
  have hpos : 0 < 1 - ‖ψ p‖ ^ 2 := by linarith
  have hdiff :
      csgLagrangian ψ p - rgLagrangian ψ p =
        (‖ψ p‖ ^ 2 / (1 - ‖ψ p‖ ^ 2)) * rgLagrangian ψ p := by
    rw [csgLagrangian_def]
    field_simp [hpos.ne']
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
  have hinv : (1 - ‖ψ p‖ ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hfac : ‖ψ p‖ ^ 2 / (1 - ‖ψ p‖ ^ 2) ≤ 2 * ‖ψ p‖ ^ 2 := by
    rw [div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)

/-- Asymptotic expansion of the complex sine-Gordon prefactor: as `Ψ ε p → 0`,
`(1 - ‖Ψ ε p‖ ^ 2)⁻¹ - 1 =O[𝓝 0] (fun ε ↦ ‖Ψ ε p‖ ^ 2)`. -/
theorem csgLagrangian_factor_sub_one_isBigO {Ψ : ℝ → ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hΨ : Tendsto (fun ε ↦ Ψ ε p) (𝓝 0) (𝓝 0)) :
    (fun ε ↦ (1 - ‖Ψ ε p‖ ^ 2)⁻¹ - 1) =O[𝓝 0] (fun ε ↦ ‖Ψ ε p‖ ^ 2) := by
  have hnorm : Tendsto (fun ε ↦ ‖Ψ ε p‖) (𝓝 0) (𝓝 0) := by
    simpa using hΨ.norm
  have hsq : Tendsto (fun ε ↦ ‖Ψ ε p‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using hnorm.pow 2
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖Ψ ε p‖ ^ 2 ≤ 1 / 2 :=
    hsq.eventually (Iic_mem_nhds (by norm_num))
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [hev] with ε hε
  have hpos : 0 < 1 - ‖Ψ ε p‖ ^ 2 := by linarith
  have hdiff : (1 - ‖Ψ ε p‖ ^ 2)⁻¹ - 1 = ‖Ψ ε p‖ ^ 2 / (1 - ‖Ψ ε p‖ ^ 2) := by
    field_simp [hpos.ne']
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le),
    abs_of_nonneg (sq_nonneg _), div_eq_mul_inv, mul_comm (2 : ℝ)]
  have hinv : (1 - ‖Ψ ε p‖ ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)

/-- Asymptotic difference between the complex sine-Gordon and complex $\phi^4$ Lagrangians
as `Ψ ε p → 0`. -/
theorem csgLagrangian_sub_rgLagrangian_isBigO {Ψ : ℝ → ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hΨ : Tendsto (fun ε ↦ Ψ ε p) (𝓝 0) (𝓝 0)) :
    (fun ε ↦ csgLagrangian (Ψ ε) p - rgLagrangian (Ψ ε) p) =O[𝓝 0]
      (fun ε ↦ ‖Ψ ε p‖ ^ 2 * rgLagrangian (Ψ ε) p) := by
  have hnorm : Tendsto (fun ε ↦ ‖Ψ ε p‖) (𝓝 0) (𝓝 0) := by
    simpa using hΨ.norm
  have hsq : Tendsto (fun ε ↦ ‖Ψ ε p‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using hnorm.pow 2
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖Ψ ε p‖ ^ 2 ≤ 1 / 2 :=
    hsq.eventually (Iic_mem_nhds (by norm_num))
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [hev] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖Ψ ε p‖), ← mul_assoc]
  exact abs_csgLagrangian_sub_rgLagrangian_le hε

end Lagrangians

/-! ### 2. 1+1D Rectangular Action and Variational Tools -/

section RectangularAction

/-- The (1+1)-dimensional field action on the rectangle `[t₁, t₂] × [x₁, x₂]` for a Lagrangian
density `L`. -/
def rectAction (L : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) (ψ : ℝ × ℝ → ℂ) : ℝ :=
  ∫ t in t₁..t₂, ∫ x in x₁..x₂, L ψ (t, x)

/-- Definitional unfolding of `rectAction`. -/
theorem rectAction_def (L : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) (ψ : ℝ × ℝ → ℂ) :
    rectAction L t₁ t₂ x₁ x₂ ψ = ∫ t in t₁..t₂, ∫ x in x₁..x₂, L ψ (t, x) := by rfl

/-- Pointwise evaluation formula for `rectAction`. -/
@[simp]
theorem rectAction_apply (L : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) (ψ : ℝ × ℝ → ℂ) :
    rectAction L t₁ t₂ x₁ x₂ ψ = ∫ t in t₁..t₂, ∫ x in x₁..x₂, L ψ (t, x) := by rfl

/-- Stationarity of the rectangular action `rectAction L t₁ t₂ x₁ x₂` at `ψ` against all `C²`
variations `η` compactly supported in `(t₁, t₂) × (x₁, x₂)`. -/
def IsStationaryRect (L : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) (ψ : ℝ × ℝ → ℂ) :
    Prop :=
  ∀ η : ℝ × ℝ → ℂ, ContDiff ℝ 2 η → tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂ →
    HasDerivAt (fun s : ℝ ↦ rectAction L t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q)) 0 0

/-- Definitional unfolding of `IsStationaryRect`. -/
theorem isStationaryRect_def (L : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) (ψ : ℝ × ℝ → ℂ) :
    IsStationaryRect L t₁ t₂ x₁ x₂ ψ ↔
      ∀ η : ℝ × ℝ → ℂ, ContDiff ℝ 2 η → tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂ →
        HasDerivAt (fun s : ℝ ↦ rectAction L t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q)) 0 0 :=
  Iff.rfl

/-- Characterization of `IsStationaryRect`. -/
theorem isStationaryRect_iff (L : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℝ) (t₁ t₂ x₁ x₂ : ℝ) (ψ : ℝ × ℝ → ℂ) :
    IsStationaryRect L t₁ t₂ x₁ x₂ ψ ↔
      ∀ η : ℝ × ℝ → ℂ, ContDiff ℝ 2 η → tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂ →
        HasDerivAt (fun s : ℝ ↦ rectAction L t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q)) 0 0 :=
  Iff.rfl

/-- Existence of a smooth non-negative bump function equal to `1` at `p₀` with topological support
contained in the open neighborhood `W`. -/
theorem exists_rect_bump {W : Set (ℝ × ℝ)} (hW : IsOpen W) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ W) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ q, 0 ≤ χ q) ∧ χ p₀ = 1 ∧ tsupport χ ⊆ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW p₀ hp₀
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let b₁ : ContDiffBump p₀.1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let b₂ : ContDiffBump p₀.2 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : ℝ × ℝ → ℝ := fun q ↦ b₁ q.1 * b₂ q.2
  refine ⟨χ, (b₁.contDiff.comp contDiff_fst).mul (b₂.contDiff.comp contDiff_snd),
    fun q ↦ mul_nonneg b₁.nonneg b₂.nonneg, ?_, ?_⟩
  · have h1 : b₁ p₀.1 = 1 :=
      b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    have h2 : b₂ p₀.2 = 1 :=
      b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    simp [χ, h1, h2]
  · have hsub : support χ ⊆ Metric.closedBall p₀.1 r ×ˢ Metric.closedBall p₀.2 r := by
      intro q hq
      have h1 : q.1 ∈ support b₁ := by
        intro hz; apply hq; simp [χ, hz]
      have h2 : q.2 ∈ support b₂ := by
        intro hz; apply hq; simp [χ, hz]
      rw [b₁.support_eq] at h1
      rw [b₂.support_eq] at h2
      exact ⟨Metric.ball_subset_closedBall h1, Metric.ball_subset_closedBall h2⟩
    have hclosed : IsClosed (Metric.closedBall p₀.1 r ×ˢ Metric.closedBall p₀.2 r) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    refine (closure_minimal hsub hclosed).trans fun q hq ↦ hball ?_
    have hq1 : dist q.1 p₀.1 ≤ r := Metric.mem_closedBall.mp hq.1
    have hq2 : dist q.2 p₀.2 ≤ r := Metric.mem_closedBall.mp hq.2
    rw [Metric.mem_ball, Prod.dist_eq]
    exact (max_le hq1 hq2).trans_lt (half_lt_self hε)

/-- Vanishing of a variation `η` outside `(t₁, t₂) × (x₁, x₂)` when its topological support lies
inside `(t₁, t₂) × (x₁, x₂)`. -/
theorem eta_eq_zero_of_notMem_Ioo {t₁ t₂ x₁ x₂ : ℝ} {η : ℝ × ℝ → ℂ}
    (htsupp : tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) {q : ℝ × ℝ}
    (hq : q ∉ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) : η q = 0 := by
  apply Function.notMem_support.mp
  intro hsup
  exact hq (htsupp (subset_tsupport η hsup))

/-- Differentiation under the rectangular integral `∫ t in t₁..t₂, ∫ x in x₁..x₂, G s (t, x)`
for `C¹` parametric integrands on `(-δ, δ) ×ˢ W`. -/
theorem hasDerivAt_rectAction_of_contDiffOn {t₁ t₂ x₁ x₂ δ : ℝ} (hδ : 0 < δ)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W)
    (ht : t₁ ≤ t₂) (hx : x₁ ≤ x₂) {G : ℝ → ℝ × ℝ → ℝ} {G' : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2) (Set.Ioo (-δ) δ ×ˢ W))
    (hG' : ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun s ↦ G s (t, x)) (G' (t, x)) 0) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in t₁..t₂, ∫ x in x₁..x₂, G s (t, x))
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, G' (t, x)) 0 := by
  obtain ⟨T, X, hT, hX, hTsub, hXsub, hTX⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hW hsub
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x ↦ G p.1 (p.2, x)
  have hF_open : ContDiffOn ℝ 1 F.uncurry ((Set.Ioo (-δ) δ ×ˢ T) ×ˢ X) := by
    have hmap : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, (p.1.2, p.2))) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    refine hG.comp hmap.contDiffOn ?_
    rintro ⟨⟨s, t⟩, x⟩ ⟨⟨hs, ht'⟩, hx'⟩
    exact ⟨hs, hTX ⟨ht', hx'⟩⟩
  have hF_uIcc : ContDiffOn ℝ (1 : ℕ∞) F.uncurry ((Set.Ioo (-δ) δ ×ˢ T) ×ˢ [[x₁, x₂]]) := by
    refine hF_open.mono (Set.prod_mono_right ?_)
    rw [Set.uIcc_of_le hx]
    exact hXsub
  let H : ℝ × ℝ → ℝ := fun p ↦ ∫ x in x₁..x₂, F p x
  have hH : ContDiffOn ℝ 1 H (Set.Ioo (-δ) δ ×ˢ T) :=
    hF_uIcc.parametric_intervalIntegral (isOpen_Ioo.prod hT)
  have hsub_t : {(0 : ℝ)} ×ˢ [[t₁, t₂]] ⊆ Set.Ioo (-δ) δ ×ˢ T := by
    rintro ⟨s, t⟩ ⟨hs, ht'⟩
    rw [Set.mem_singleton_iff] at hs
    rw [Set.uIcc_of_le ht] at ht'
    exact ⟨hs ▸ ⟨neg_lt_zero.mpr hδ, hδ⟩, hTsub ht'⟩
  have hmain := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_Ioo.prod hT) hH
    hsub_t).2
  have hcongr : ∀ t ∈ [[t₁, t₂]],
      fderiv ℝ H (0, t) (1, 0) = ∫ x in x₁..x₂, G' (t, x) := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    have h0t : (0, t) ∈ Set.Ioo (-δ) δ ×ˢ T := ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hTsub ht'⟩
    have hH_fst : HasDerivAt (fun s ↦ H (s, t)) (fderiv ℝ H (0, t) (1, 0)) 0 :=
      (((hH.contDiffAt ((isOpen_Ioo.prod hT).mem_nhds h0t)).differentiableAt
        one_ne_zero).hasFDerivAt).hasDerivAt_fst
    let Kt : ℝ × ℝ → ℝ := fun p ↦ G p.1 (t, p.2)
    have hKt : ContDiffOn ℝ 1 Kt (Set.Ioo (-δ) δ ×ˢ X) := by
      have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, (t, p.2))) :=
        contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
      refine hG.comp hmap.contDiffOn ?_
      rintro ⟨s, x⟩ ⟨hs, hx'⟩
      exact ⟨hs, hTX ⟨hTsub ht', hx'⟩⟩
    have hsub_x : {(0 : ℝ)} ×ˢ [[x₁, x₂]] ⊆ Set.Ioo (-δ) δ ×ˢ X := by
      rintro ⟨s, x⟩ ⟨hs, hx'⟩
      rw [Set.mem_singleton_iff] at hs
      rw [Set.uIcc_of_le hx] at hx'
      exact ⟨hs ▸ ⟨neg_lt_zero.mpr hδ, hδ⟩, hXsub hx'⟩
    have hKt_int := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (isOpen_Ioo.prod hX) hKt
      hsub_x).2
    have hKt_congr : ∀ x ∈ [[x₁, x₂]],
        fderiv ℝ Kt (0, x) (1, 0) = G' (t, x) := by
      intro x hx'
      rw [Set.uIcc_of_le hx] at hx'
      have h0x : (0, x) ∈ Set.Ioo (-δ) δ ×ˢ X := ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hXsub hx'⟩
      have h1 : HasDerivAt (fun s ↦ Kt (s, x)) (fderiv ℝ Kt (0, x) (1, 0)) 0 :=
        (((hKt.contDiffAt ((isOpen_Ioo.prod hX).mem_nhds h0x)).differentiableAt
          one_ne_zero).hasFDerivAt).hasDerivAt_fst
      exact h1.unique (hG' t ht' x hx')
    rw [intervalIntegral.integral_congr hKt_congr] at hKt_int
    exact hH_fst.unique hKt_int
  rwa [intervalIntegral.integral_congr hcongr] at hmain

/-- Continuity of `partialFst F` on an open set `U` when `F` is `C¹` on `U`. -/
theorem continuousOn_partialFst {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℂ}
    (hF : ContDiffOn ℝ 1 F U) : ContinuousOn (partialFst F) U := by
  have h1 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  exact contDiffOn_zero.mp ((h1 ▸ hF).partialFst hU)

/-- Continuity of `partialSnd F` on an open set `U` when `F` is `C¹` on `U`. -/
theorem continuousOn_partialSnd {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℂ}
    (hF : ContDiffOn ℝ 1 F U) : ContinuousOn (partialSnd F) U := by
  have h1 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  exact contDiffOn_zero.mp ((h1 ▸ hF).partialSnd hU)

private lemma continuousOn_conj_mul_re {U : Set (ℝ × ℝ)} {F η : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F U) (hη : Continuous η) :
    ContinuousOn (fun q ↦ (starRingEnd ℂ (F q) * η q).re) U :=
  Complex.continuous_re.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn hF).mul hη.continuousOn)

/-- Rectangular integration by parts in the first (`t`) coordinate for the real inner product
`Re (conj F * ∂_t η)` when `η` is compactly supported inside `(t₁, t₂) × (x₁, x₂)`. -/
theorem ibp_partialFst_re {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≤ t₂) (hx : x₁ ≤ x₂)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ U)
    {F η : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ 1 F U) (hη : ContDiff ℝ 1 η)
    (htsupp : tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) :
    (∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (F (t, x)) * partialFst η (t, x)).re) =
      - ∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (partialFst F (t, x)) * η (t, x)).re := by
  have hF_cd := continuousOn_partialFst hU hF
  have hη_cd : Continuous (partialFst η) :=
    continuousOn_univ.mp (continuousOn_partialFst isOpen_univ hη.contDiffOn)
  let A : ℝ × ℝ → ℝ := fun q ↦ (starRingEnd ℂ (F q) * partialFst η q).re
  let B : ℝ × ℝ → ℝ := fun q ↦ (starRingEnd ℂ (partialFst F q) * η q).re
  have hA_cont : ContinuousOn A (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :=
    (continuousOn_conj_mul_re hF.continuousOn hη_cd).mono hsub
  have hB_cont : ContinuousOn B (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :=
    (continuousOn_conj_mul_re hF_cd hη.continuous).mono hsub
  have h_uIoc_sub : Set.uIoc t₁ t₂ ×ˢ Set.uIoc x₁ x₂ ⊆ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ := by
    rw [Set.uIoc_of_le ht, Set.uIoc_of_le hx]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hA_int : IntegrableOn A (Set.uIoc t₁ t₂ ×ˢ Set.uIoc x₁ x₂) :=
    (hA_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set h_uIoc_sub
  have hB_int : IntegrableOn B (Set.uIoc t₁ t₂ ×ˢ Set.uIoc x₁ x₂) :=
    (hB_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set h_uIoc_sub
  have hswap1 :
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, A (t, x)) =
        ∫ x in x₁..x₂, ∫ t in t₁..t₂, A (t, x) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun t x ↦ A (t, x)) hA_int
  have hswap2 :
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, B (t, x)) =
        ∫ x in x₁..x₂, ∫ t in t₁..t₂, B (t, x) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun t x ↦ B (t, x)) hB_int
  have h_ibp_x : ∀ x ∈ [[x₁, x₂]],
      (∫ t in t₁..t₂, A (t, x)) = - ∫ t in t₁..t₂, B (t, x) := by
    intro x hx'
    rw [Set.uIcc_of_le hx] at hx'
    let g : ℝ → ℝ := fun t ↦ (starRingEnd ℂ (F (t, x)) * η (t, x)).re
    have hg_deriv : ∀ t ∈ [[t₁, t₂]], HasDerivAt g (B (t, x) + A (t, x)) t := by
      intro t ht'
      rw [Set.uIcc_of_le ht] at ht'
      have htx : (t, x) ∈ U := hsub ⟨ht', hx'⟩
      have dF : HasDerivAt (fun s ↦ F (s, x)) (partialFst F (t, x)) t :=
        (hF.differentiableAt_fst hU le_rfl htx).hasDerivAt
      have dFc : HasDerivAt (fun s ↦ starRingEnd ℂ (F (s, x)))
          (starRingEnd ℂ (partialFst F (t, x))) t :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dF
      have dη : HasDerivAt (fun s ↦ η (s, x)) (partialFst η (t, x)) t :=
        (hη.contDiffOn.differentiableAt_fst isOpen_univ le_rfl (Set.mem_univ (t, x))).hasDerivAt
      have dre : HasDerivAt g
          ((starRingEnd ℂ (partialFst F (t, x)) * η (t, x) +
            starRingEnd ℂ (F (t, x)) * partialFst η (t, x)).re) t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (dFc.mul dη)
      simpa [A, B, Complex.add_re] using dre
    have hB_int_t : IntervalIntegrable (fun t ↦ B (t, x)) volume t₁ t₂ :=
      ((Set.uIcc_of_le ht).symm ▸ (hB_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht' ↦ ⟨ht', hx'⟩)).intervalIntegrable
    have hA_int_t : IntervalIntegrable (fun t ↦ A (t, x)) volume t₁ t₂ :=
      ((Set.uIcc_of_le ht).symm ▸ (hA_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht' ↦ ⟨ht', hx'⟩)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hB_int_t.add hA_int_t)
    have hg1 : g t₁ = 0 := by
      have h0 : η (t₁, x) = 0 :=
        eta_eq_zero_of_notMem_Ioo htsupp fun h ↦ lt_irrefl t₁ h.1.1
      simp [g, h0]
    have hg2 : g t₂ = 0 := by
      have h0 : η (t₂, x) = 0 :=
        eta_eq_zero_of_notMem_Ioo htsupp fun h ↦ lt_irrefl t₂ h.1.2
      simp [g, h0]
    rw [hg1, hg2, sub_zero, intervalIntegral.integral_add hB_int_t hA_int_t] at hftc
    linarith
  change (∫ t in t₁..t₂, ∫ x in x₁..x₂, A (t, x)) =
    - ∫ t in t₁..t₂, ∫ x in x₁..x₂, B (t, x)
  rw [hswap1, hswap2, intervalIntegral.integral_congr h_ibp_x, intervalIntegral.integral_neg]

/-- Rectangular integration by parts in the second (`x`) coordinate for the real inner product
`Re (conj F * ∂_x η)` when `η` is compactly supported inside `(t₁, t₂) × (x₁, x₂)`. -/
theorem ibp_partialSnd_re {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≤ t₂) (hx : x₁ ≤ x₂)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ U)
    {F η : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ 1 F U) (hη : ContDiff ℝ 1 η)
    (htsupp : tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) :
    (∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (F (t, x)) * partialSnd η (t, x)).re) =
      - ∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (partialSnd F (t, x)) * η (t, x)).re := by
  have hF_cd := continuousOn_partialSnd hU hF
  have hη_cd : Continuous (partialSnd η) :=
    continuousOn_univ.mp (continuousOn_partialSnd isOpen_univ hη.contDiffOn)
  let A : ℝ × ℝ → ℝ := fun q ↦ (starRingEnd ℂ (F q) * partialSnd η q).re
  let B : ℝ × ℝ → ℝ := fun q ↦ (starRingEnd ℂ (partialSnd F q) * η q).re
  have hA_cont : ContinuousOn A (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :=
    (continuousOn_conj_mul_re hF.continuousOn hη_cd).mono hsub
  have hB_cont : ContinuousOn B (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :=
    (continuousOn_conj_mul_re hF_cd hη.continuous).mono hsub
  have h_ibp_t : ∀ t ∈ [[t₁, t₂]],
      (∫ x in x₁..x₂, A (t, x)) = - ∫ x in x₁..x₂, B (t, x) := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    let g : ℝ → ℝ := fun x ↦ (starRingEnd ℂ (F (t, x)) * η (t, x)).re
    have hg_deriv : ∀ x ∈ [[x₁, x₂]], HasDerivAt g (B (t, x) + A (t, x)) x := by
      intro x hx'
      rw [Set.uIcc_of_le hx] at hx'
      have htx : (t, x) ∈ U := hsub ⟨ht', hx'⟩
      have dF : HasDerivAt (fun y ↦ F (t, y)) (partialSnd F (t, x)) x :=
        (hF.differentiableAt_snd hU le_rfl htx).hasDerivAt
      have dFc : HasDerivAt (fun y ↦ starRingEnd ℂ (F (t, y)))
          (starRingEnd ℂ (partialSnd F (t, x))) x :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x dF
      have dη : HasDerivAt (fun y ↦ η (t, y)) (partialSnd η (t, x)) x :=
        (hη.contDiffOn.differentiableAt_snd isOpen_univ le_rfl (Set.mem_univ (t, x))).hasDerivAt
      have dre : HasDerivAt g
          ((starRingEnd ℂ (partialSnd F (t, x)) * η (t, x) +
            starRingEnd ℂ (F (t, x)) * partialSnd η (t, x)).re) x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (dFc.mul dη)
      simpa [A, B, Complex.add_re] using dre
    have hB_int_x : IntervalIntegrable (fun x ↦ B (t, x)) volume x₁ x₂ :=
      ((Set.uIcc_of_le hx).symm ▸ (hB_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ ⟨ht', hx'⟩)).intervalIntegrable
    have hA_int_x : IntervalIntegrable (fun x ↦ A (t, x)) volume x₁ x₂ :=
      ((Set.uIcc_of_le hx).symm ▸ (hA_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ ⟨ht', hx'⟩)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hB_int_x.add hA_int_x)
    have hg1 : g x₁ = 0 := by
      have h0 : η (t, x₁) = 0 :=
        eta_eq_zero_of_notMem_Ioo htsupp fun h ↦ lt_irrefl x₁ h.2.1
      simp [g, h0]
    have hg2 : g x₂ = 0 := by
      have h0 : η (t, x₂) = 0 :=
        eta_eq_zero_of_notMem_Ioo htsupp fun h ↦ lt_irrefl x₂ h.2.2
      simp [g, h0]
    rw [hg1, hg2, sub_zero, intervalIntegral.integral_add hB_int_x hA_int_x] at hftc
    linarith
  change (∫ t in t₁..t₂, ∫ x in x₁..x₂, A (t, x)) =
    - ∫ t in t₁..t₂, ∫ x in x₁..x₂, B (t, x)
  rw [intervalIntegral.integral_congr h_ibp_t, intervalIntegral.integral_neg]

/-- Positivity of the double rectangular integral of a continuous non-negative function that is
strictly positive at an interior point `p₀ ∈ (t₁, t₂) × (x₁, x₂)`. -/
theorem doubleIntegral_pos_of_continuousOn {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ < t₂) (hx : x₁ < x₂)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g W)
    (hnn : ∀ p ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, 0 ≤ g p)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) (hpos : 0 < g p₀) :
    0 < ∫ t in t₁..t₂, ∫ x in x₁..x₂, g (t, x) := by
  obtain ⟨T, X, hT, hX, hTsub, hXsub, hTX⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hW hsub
  have hgTX : ContDiffOn ℝ (0 : ℕ∞) g (T ×ˢ [[x₁, x₂]]) := by
    rw [WithTop.coe_zero, contDiffOn_zero]
    refine hg.mono ?_
    rintro ⟨t, x⟩ ⟨ht', hx'⟩
    rw [Set.uIcc_of_le hx.le] at hx'
    exact hTX ⟨ht', hXsub hx'⟩
  let G : ℝ → ℝ := fun t ↦ ∫ x in x₁..x₂, g (t, x)
  have hG_cont : ContinuousOn G (Set.Icc t₁ t₂) := by
    have hcd : ContDiffOn ℝ (0 : ℕ∞) G T := hgTX.parametric_intervalIntegral hT
    rw [WithTop.coe_zero, contDiffOn_zero] at hcd
    exact hcd.mono hTsub
  have hG_nn : ∀ t ∈ Set.Ioc t₁ t₂, 0 ≤ G t := by
    intro t ht'
    refine intervalIntegral.integral_nonneg hx.le fun x hx' ↦ ?_
    exact hnn (t, x) ⟨Set.Ioc_subset_Icc_self ht', hx'⟩
  have hG_pos : 0 < G p₀.1 := by
    refine intervalIntegral.integral_pos hx ?_ ?_ ⟨p₀.2, Set.Ioo_subset_Icc_self hp₀.2, hpos⟩
    · exact hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ hsub ⟨Set.Ioo_subset_Icc_self hp₀.1, hx'⟩
    · intro x hx'
      exact hnn (p₀.1, x) ⟨Set.Ioo_subset_Icc_self hp₀.1, Set.Ioc_subset_Icc_self hx'⟩
  exact intervalIntegral.integral_pos ht hG_cont hG_nn ⟨p₀.1, Set.Ioo_subset_Icc_self hp₀.1, hG_pos⟩

/-- Continuity of the inner spatial integral `t ↦ ∫ x in x₁..x₂, f (t, x)` on `[t₁, t₂]`
when `f` is continuous on an open neighborhood `W` of `[t₁, t₂] × [x₁, x₂]`. -/
theorem continuousOn_rectInnerIntegral {t₁ t₂ x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f W) :
    ContinuousOn (fun t ↦ ∫ x in x₁..x₂, f (t, x)) (Set.Icc t₁ t₂) := by
  obtain ⟨T, X, hT, hX, hTsub, hXsub, hTX⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hW hsub
  have hfTX : ContDiffOn ℝ (0 : ℕ∞) f (T ×ˢ [[x₁, x₂]]) := by
    rw [WithTop.coe_zero, contDiffOn_zero]
    refine hf.mono ?_
    rintro ⟨t, x⟩ ⟨ht', hx'⟩
    rw [Set.uIcc_of_le hx] at hx'
    exact hTX ⟨ht', hXsub hx'⟩
  have hcd : ContDiffOn ℝ (0 : ℕ∞) (fun t ↦ ∫ x in x₁..x₂, f (t, x)) T :=
    hfTX.parametric_intervalIntegral hT
  rw [WithTop.coe_zero, contDiffOn_zero] at hcd
  exact hcd.mono hTsub

/-- Interval integrability of the inner spatial integral `t ↦ ∫ x in x₁..x₂, f (t, x)` on
`[t₁, t₂]`. -/
theorem intervalIntegrable_rectInnerIntegral {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≤ t₂) (hx : x₁ ≤ x₂)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f W) :
    IntervalIntegrable (fun t ↦ ∫ x in x₁..x₂, f (t, x)) volume t₁ t₂ :=
  ((Set.uIcc_of_le ht).symm ▸ continuousOn_rectInnerIntegral hx hW hsub hf).intervalIntegrable

/-- Additivity of the rectangular double integral for continuous-on integrands. -/
theorem doubleIntegral_add {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≤ t₂) (hx : x₁ ≤ x₂)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
    (∫ t in t₁..t₂, ∫ x in x₁..x₂, f (t, x) + g (t, x)) =
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, f (t, x)) +
        ∫ t in t₁..t₂, ∫ x in x₁..x₂, g (t, x) := by
  have h_in : ∀ t ∈ [[t₁, t₂]],
      (∫ x in x₁..x₂, f (t, x) + g (t, x)) =
        (∫ x in x₁..x₂, f (t, x)) + ∫ x in x₁..x₂, g (t, x) := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    have hf_x : IntervalIntegrable (fun x ↦ f (t, x)) volume x₁ x₂ :=
      ((Set.uIcc_of_le hx).symm ▸ (hf.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ hsub ⟨ht', hx'⟩)).intervalIntegrable
    have hg_x : IntervalIntegrable (fun x ↦ g (t, x)) volume x₁ x₂ :=
      ((Set.uIcc_of_le hx).symm ▸ (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ hsub ⟨ht', hx'⟩)).intervalIntegrable
    exact intervalIntegral.integral_add hf_x hg_x
  rw [intervalIntegral.integral_congr h_in]
  exact intervalIntegral.integral_add
    (intervalIntegrable_rectInnerIntegral ht hx hW hsub hf)
    (intervalIntegrable_rectInnerIntegral ht hx hW hsub hg)

/-- Subtraction law for the rectangular double integral of continuous-on integrands. -/
theorem doubleIntegral_sub {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ ≤ t₂) (hx : x₁ ≤ x₂)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
    (∫ t in t₁..t₂, ∫ x in x₁..x₂, f (t, x) - g (t, x)) =
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, f (t, x)) -
        ∫ t in t₁..t₂, ∫ x in x₁..x₂, g (t, x) := by
  have h_in : ∀ t ∈ [[t₁, t₂]],
      (∫ x in x₁..x₂, f (t, x) - g (t, x)) =
        (∫ x in x₁..x₂, f (t, x)) - ∫ x in x₁..x₂, g (t, x) := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    have hf_x : IntervalIntegrable (fun x ↦ f (t, x)) volume x₁ x₂ :=
      ((Set.uIcc_of_le hx).symm ▸ (hf.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ hsub ⟨ht', hx'⟩)).intervalIntegrable
    have hg_x : IntervalIntegrable (fun x ↦ g (t, x)) volume x₁ x₂ :=
      ((Set.uIcc_of_le hx).symm ▸ (hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx' ↦ hsub ⟨ht', hx'⟩)).intervalIntegrable
    exact intervalIntegral.integral_sub hf_x hg_x
  rw [intervalIntegral.integral_congr h_in]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_rectInnerIntegral ht hx hW hsub hf)
    (intervalIntegrable_rectInnerIntegral ht hx hW hsub hg)

/-- Scalar multiplication law for the rectangular double integral. -/
theorem doubleIntegral_const_mul {t₁ t₂ x₁ x₂ : ℝ} (c : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ t in t₁..t₂, ∫ x in x₁..x₂, c * f (t, x)) =
      c * ∫ t in t₁..t₂, ∫ x in x₁..x₂, f (t, x) := by
  simp_rw [intervalIntegral.integral_const_mul]

end RectangularAction

/-! ### 3. Euler-Lagrange Residuals and Differentiation Helpers -/

section Residuals

/-- Euler-Lagrange residual of the universal complex $\phi^4$ equation:
`kleinGordonOp ψ p - 2 * ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ)`. -/
def rgResidual (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  kleinGordonOp ψ p - 2 * ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `rgResidual`. -/
theorem rgResidual_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgResidual ψ p = kleinGordonOp ψ p - 2 * ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation formula for `rgResidual`. -/
@[simp]
theorem rgResidual_apply (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rgResidual ψ p = kleinGordonOp ψ p - 2 * ψ p * (‖ψ p‖ : ℂ) ^ 2 := by
  simp [rgResidual_def]

/-- Euler-Lagrange residual of the complex sine-Gordon equation:
`kleinGordonOp ψ p - ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ) +
  starRingEnd ℂ (ψ p) * minkowskiGradSq ψ p / (1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ))`. -/
def csgResidual (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  kleinGordonOp ψ p - ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ) +
    starRingEnd ℂ (ψ p) * minkowskiGradSq ψ p / (1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `csgResidual`. -/
theorem csgResidual_def (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csgResidual ψ p =
      kleinGordonOp ψ p - ψ p * ((‖ψ p‖ ^ 2 : ℝ) : ℂ) +
        starRingEnd ℂ (ψ p) * minkowskiGradSq ψ p / (1 - ((‖ψ p‖ ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `csgResidual`. -/
@[simp]
theorem csgResidual_apply (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    csgResidual ψ p =
      kleinGordonOp ψ p - ψ p * (‖ψ p‖ : ℂ) ^ 2 +
        starRingEnd ℂ (ψ p) * minkowskiGradSq ψ p / (1 - (‖ψ p‖ : ℂ) ^ 2) := by
  simp [csgResidual_def]

/-- First-order `ContDiffOn` regularity of `partialFst ψ` on an open set `U` for `C²` `ψ`. -/
theorem contDiffOn_partialFst_one {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) : ContDiffOn ℝ 1 (partialFst ψ) U := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  exact (h2 ▸ hψ).partialFst hU

/-- First-order `ContDiffOn` regularity of `partialSnd ψ` on an open set `U` for `C²` `ψ`. -/
theorem contDiffOn_partialSnd_one {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) : ContDiffOn ℝ 1 (partialSnd ψ) U := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  exact (h2 ▸ hψ).partialSnd hU

/-- Global `C¹` regularity of `partialFst η` for `C²` `η`. -/
theorem contDiff_partialFst_one {η : ℝ × ℝ → ℂ} (hη : ContDiff ℝ 2 η) :
    ContDiff ℝ 1 (partialFst η) :=
  contDiffOn_univ.mp (contDiffOn_partialFst_one isOpen_univ hη.contDiffOn)

/-- Global `C¹` regularity of `partialSnd η` for `C²` `η`. -/
theorem contDiff_partialSnd_one {η : ℝ × ℝ → ℂ} (hη : ContDiff ℝ 2 η) :
    ContDiff ℝ 1 (partialSnd η) :=
  contDiffOn_univ.mp (contDiffOn_partialSnd_one isOpen_univ hη.contDiffOn)

/-- Linearity of `partialFst` along `ψ + (s : ℂ) * η` at points of `U`. -/
theorem partialFst_add_const_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ η : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) (hη : ContDiff ℝ 2 η) (s : ℝ) {q : ℝ × ℝ} (hq : q ∈ U) :
    partialFst (fun r ↦ ψ r + (s : ℂ) * η r) q = partialFst ψ q + (s : ℂ) * partialFst η q := by
  have d1 := hψ.differentiableAt_fst hU (by norm_num) hq
  have dη : DifferentiableAt ℝ (fun t ↦ η (t, q.2)) q.1 :=
    hη.contDiffOn.differentiableAt_fst isOpen_univ (by norm_num) (Set.mem_univ q)
  rw [partialFst_add d1 (dη.const_mul _), partialFst_def, partialFst_def]
  rw [deriv_const_mul (s : ℂ) dη, partialFst_def]

/-- Linearity of `partialSnd` along `ψ + (s : ℂ) * η` at points of `U`. -/
theorem partialSnd_add_const_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ η : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) (hη : ContDiff ℝ 2 η) (s : ℝ) {q : ℝ × ℝ} (hq : q ∈ U) :
    partialSnd (fun r ↦ ψ r + (s : ℂ) * η r) q = partialSnd ψ q + (s : ℂ) * partialSnd η q := by
  have d1 := hψ.differentiableAt_snd hU (by norm_num) hq
  have dη : DifferentiableAt ℝ (fun x ↦ η (q.1, x)) q.2 :=
    hη.contDiffOn.differentiableAt_snd isOpen_univ (by norm_num) (Set.mem_univ q)
  rw [partialSnd_add d1 (dη.const_mul _), partialSnd_def, partialSnd_def]
  rw [deriv_const_mul (s : ℂ) dη, partialSnd_def]

/-- Exact derivative of `s ↦ ‖a + (s : ℂ) * b‖ ^ 2` at `s₀ : ℝ`. -/
theorem hasDerivAt_normSq_linear (a b : ℂ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖a + (s : ℂ) * b‖ ^ 2)
      (2 * (starRingEnd ℂ (a + (s₀ : ℂ) * b) * b).re) s₀ := by
  have d1 : HasDerivAt (fun s : ℝ ↦ a + (s : ℂ) * b) b s₀ := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s₀ := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using (hasDerivAt_const s₀ a).fun_add (hs.mul_const b)
  simpa [Complex.inner, mul_comm] using d1.norm_sq

end Residuals

end Papers.arxiv_2410_24109
