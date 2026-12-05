module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_15330.ODEStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Population Complex Contagion up to Four-Body Interactions

Formalization in Lean under standard Lean axioms of Section 3.2 ("Complex contagion up to four-body
interactions") of Kiss, Bick, and Simon (`arXiv:2410.15330v1`), analyzing the quartic mean-field
SIS vector field
$$\dot{y} = (C_2 - \gamma) y + (C_3 - C_2) y^2 + (C_4 - C_3) y^3 - C_4 y^4.$$

## Main declarations

- `quarticField`, `quarticField_def`, `quarticField_apply`, `quarticField_zero`, `quarticField_one`,
  `contDiff_quarticField`, `contDiff_quarticField_prod`, `hasDerivAt_quarticField`,
  `deriv_quarticField`, `deriv_deriv_quarticField`: the quartic mean-field vector field and its
  smoothness and spatial derivatives.
- `quarticBranchParam`, `quarticBranchParam_def`, `quarticBranchParam_apply`,
  `quarticField_eq_zero_iff_of_ne_one`, `hasDerivAt_quarticBranchParam`, `deriv_quarticBranchParam`,
  `hasDerivAt_deriv_quarticBranchParam`, `deriv_deriv_quarticBranchParam`,
  `deriv_quarticField_along_branch`: the nontrivial equilibrium branch
  $C_2(y) = \gamma / (1 - y) - C_3 y - C_4 y^2$ and stability-slope identity.
- `prop_three_simplices_transcritical`: local transcritical bifurcation at $C_2 = \gamma$ for
  $C_3 \neq \gamma$ with stability exchange.
- `quarticInflectionPoint`, `quarticInflectionPoint_def`, `quarticInflectionPoint_apply`,
  `quarticInflectionPoint_mem_Ioo`, `deriv_deriv_quarticBranchParam_inflection`,
  `deriv_quarticBranchParam_sub_inflection`: characterization of the inflection point
  $y_{\mathrm{inf}} = 1 - (\gamma / C_4)^{1/3}$ when $0 < \gamma < C_4$ and strict convexity on
  $(0, 1)$ when $C_4 \le \gamma$.
- `prop_three_simplices_backward`: backward bifurcation regime ($0 < \gamma < C_3$)
  with a unique fold point $y_* \in (0, 1)$, bistability between $y = 0$ and an upper endemic
  state for $C_2 \in (C_2(y_*), \gamma)$, and $y_{\mathrm{inf}} \in (0, y_*)$ on the unstable
  lower branch when $C_4 > \gamma$.
- `prop_three_simplices_forward_monotone`: forward monotone regime ($0 < \gamma$, $C_3 < \gamma$,
  $C_4 \le \gamma$) with $C_2'(y) > 0$ on $[0, 1)$ and a unique linearly stable positive steady
  state for $C_2 > \gamma$.
- `deriv_quarticBranchParam_inflection_lt_zero_iff`, `prop_three_simplices_four_body_monotone`,
  `prop_three_simplices_two_folds_bistability`, `quarticField_posInv`,
  `prop_three_simplices_ode_stability`: sharp threshold
  $C_3 + 2 C_4 > 0 \wedge (C_3 + 2 C_4)^3 > 27 \gamma C_4^2$ separating monotone branches from
  two-fold endemic bistability in the four-body regime $C_3 < \gamma < C_4$, together with $[0, 1]$
  positive invariance and full ODE asymptotic stability / Lyapunov instability across all regimes.
- `diagonalSquareLattice_regime`, `triangleLattice_regime`, `cubicLattice_monotone_of_paper_range`,
  `cubicLattice_two_folds_iff`, `cubicLattice_bistable_regime`: network instantiations for the
  toroidal square lattice with diagonals, triangular lattice, and 3D cubic lattice with squares.

## Source correspondence

Formalizes Section 3.2 (`\label{sec:HomogeneousMultistab}`, `\eqref{eq:QuarticModel}`,
`Proposition \ref{lemma:3_simplices}`, and the network parameter applications) of Kiss, Bick, and
Simon (`arXiv:2410.15330v1`).

## Formalization Notes

In `arXiv:2410.15330v1`, Proposition `lemma:3_simplices` states that $C_3 < \gamma$ and
$C_4 > \gamma$ suffice for two fold points and two stable endemic branches, and applies this to
the 3D cubic lattice ($d = 6, r = 0, q = 12, \gamma = 1$) on $1/12 < \delta < 1/4$
($C_3 = 0, C_4 = 12\delta \in (1, 3)$). In fact, $C_4 > \gamma$ only guarantees an inflection point
$y_{\mathrm{inf}} \in (0, 1)$, while $C_2'(y_{\mathrm{inf}}) < 0$ (and hence two fold points)
holds if and only if $C_3 + 2 C_4 > 0$ and $(C_3 + 2 C_4)^3 > 27 \gamma C_4^2$. For the cubic
lattice ($C_3 = 0, C_4 = 12\delta, \gamma = 1$), this sharp threshold is $\delta > 9/32$, so
$1/12 < \delta < 1/4$ yields a strictly increasing branch with zero fold points
(`cubicLattice_monotone_of_paper_range`), while endemic bistability holds for $\delta > 9/32$
(`cubicLattice_two_folds_iff`, `cubicLattice_bistable_regime`).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2410_15330

/-! ### 1. Quartic Mean-Field Vector Field and Equilibrium Branch -/

/-- The quartic mean-field vector field
`f(y) = (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 + (C₄ - C₃) * y ^ 3 - C₄ * y ^ 4` for single-population
SIS complex contagion up to four-body interactions. -/
@[expose] def quarticField (C₂ C₃ C₄ γ y : ℝ) : ℝ :=
  (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 + (C₄ - C₃) * y ^ 3 - C₄ * y ^ 4

/-- Definitional unfolding of `quarticField`. -/
theorem quarticField_def (C₂ C₃ C₄ γ y : ℝ) :
    quarticField C₂ C₃ C₄ γ y =
      (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 + (C₄ - C₃) * y ^ 3 - C₄ * y ^ 4 := rfl

/-- Evaluation of `quarticField`. -/
@[simp, grind =]
theorem quarticField_apply (C₂ C₃ C₄ γ y : ℝ) :
    quarticField C₂ C₃ C₄ γ y =
      (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 + (C₄ - C₃) * y ^ 3 - C₄ * y ^ 4 := rfl

/-- The disease-free state `y = 0` is always an equilibrium of `quarticField`. -/
theorem quarticField_zero (C₂ C₃ C₄ γ : ℝ) : quarticField C₂ C₃ C₄ γ 0 = 0 := by simp

/-- Value of `quarticField` at full infection `y = 1`. -/
theorem quarticField_one (C₂ C₃ C₄ γ : ℝ) : quarticField C₂ C₃ C₄ γ 1 = -γ := by
  simp only [quarticField_apply]
  ring

/-- Smoothness (`C^n`) of `quarticField C₂ C₃ C₄ γ` for every order `n`. -/
theorem contDiff_quarticField (C₂ C₃ C₄ γ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (quarticField C₂ C₃ C₄ γ) := by
  unfold quarticField
  fun_prop

/-- Joint smoothness (`C^n`) of `(C₂, y) ↦ quarticField C₂ C₃ C₄ γ y`. -/
theorem contDiff_quarticField_prod (C₃ C₄ γ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ quarticField p.1 C₃ C₄ γ p.2) := by
  simp only [quarticField_apply]
  fun_prop

/-- Exact derivative `HasDerivAt` of `quarticField C₂ C₃ C₄ γ` at `y`. -/
theorem hasDerivAt_quarticField (C₂ C₃ C₄ γ y : ℝ) :
    HasDerivAt (quarticField C₂ C₃ C₄ γ)
      ((C₂ - γ) + 2 * (C₃ - C₂) * y + 3 * (C₄ - C₃) * y ^ 2 - 4 * C₄ * y ^ 3) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (C₂ - γ) * z) ((C₂ - γ) * 1) y :=
    (hasDerivAt_id y).const_mul (C₂ - γ)
  have h2 : HasDerivAt (fun z : ℝ ↦ (C₃ - C₂) * z ^ 2)
      ((C₃ - C₂) * ((2 : ℕ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul (C₃ - C₂)
  have h3 : HasDerivAt (fun z : ℝ ↦ (C₄ - C₃) * z ^ 3)
      ((C₄ - C₃) * ((3 : ℕ) * y ^ (3 - 1))) y :=
    (hasDerivAt_pow 3 y).const_mul (C₄ - C₃)
  have h4 : HasDerivAt (fun z : ℝ ↦ C₄ * z ^ 4) (C₄ * ((4 : ℕ) * y ^ (4 - 1))) y :=
    (hasDerivAt_pow 4 y).const_mul C₄
  refine (((h1.fun_add h2).fun_add h3).fun_sub h4).congr_deriv ?_
  norm_num
  ring

/-- First spatial derivative of `quarticField C₂ C₃ C₄ γ` at `y`. -/
theorem deriv_quarticField (C₂ C₃ C₄ γ y : ℝ) :
    deriv (quarticField C₂ C₃ C₄ γ) y =
      (C₂ - γ) + 2 * (C₃ - C₂) * y + 3 * (C₄ - C₃) * y ^ 2 - 4 * C₄ * y ^ 3 :=
  (hasDerivAt_quarticField C₂ C₃ C₄ γ y).deriv

/-- Second spatial derivative of `quarticField C₂ C₃ C₄ γ` at `y`. -/
theorem deriv_deriv_quarticField (C₂ C₃ C₄ γ y : ℝ) :
    deriv (deriv (quarticField C₂ C₃ C₄ γ)) y =
      2 * (C₃ - C₂) + 6 * (C₄ - C₃) * y - 12 * C₄ * y ^ 2 := by
  have heq : deriv (quarticField C₂ C₃ C₄ γ) =
      fun z ↦ (C₂ - γ) + 2 * (C₃ - C₂) * z + 3 * (C₄ - C₃) * z ^ 2 - 4 * C₄ * z ^ 3 :=
    funext (deriv_quarticField C₂ C₃ C₄ γ)
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ ↦ (C₂ - γ) + 2 * (C₃ - C₂) * z)
      (0 + 2 * (C₃ - C₂) * 1) y :=
    (hasDerivAt_const y (C₂ - γ)).fun_add ((hasDerivAt_id y).const_mul (2 * (C₃ - C₂)))
  have h2 : HasDerivAt (fun z : ℝ ↦ 3 * (C₄ - C₃) * z ^ 2)
      (3 * (C₄ - C₃) * ((2 : ℕ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul (3 * (C₄ - C₃))
  have h3 : HasDerivAt (fun z : ℝ ↦ 4 * C₄ * z ^ 3)
      (4 * C₄ * ((3 : ℕ) * y ^ (3 - 1))) y :=
    (hasDerivAt_pow 3 y).const_mul (4 * C₄)
  refine ((h1.fun_add h2).fun_sub h3).deriv.trans ?_
  norm_num
  ring

/-- Parameterization `C₂(y) = γ / (1 - y) - C₃ * y - C₄ * y ^ 2` of the nontrivial steady-state
branch of `quarticField C₂ C₃ C₄ γ y = 0` for `y ≠ 1`. -/
@[expose] noncomputable def quarticBranchParam (C₃ C₄ γ y : ℝ) : ℝ :=
  γ / (1 - y) - C₃ * y - C₄ * y ^ 2

/-- Definitional unfolding of `quarticBranchParam`. -/
theorem quarticBranchParam_def (C₃ C₄ γ y : ℝ) :
    quarticBranchParam C₃ C₄ γ y = γ / (1 - y) - C₃ * y - C₄ * y ^ 2 := rfl

/-- Evaluation of `quarticBranchParam`. -/
@[simp, grind =]
theorem quarticBranchParam_apply (C₃ C₄ γ y : ℝ) :
    quarticBranchParam C₃ C₄ γ y = γ / (1 - y) - C₃ * y - C₄ * y ^ 2 := rfl

/-- Characterization of the zero locus of `quarticField` away from `y = 1`:
`quarticField C₂ C₃ C₄ γ y = 0` if and only if `y = 0` or `C₂ = quarticBranchParam C₃ C₄ γ y`. -/
theorem quarticField_eq_zero_iff_of_ne_one (C₂ C₃ C₄ γ y : ℝ) (hy : y ≠ 1) :
    quarticField C₂ C₃ C₄ γ y = 0 ↔ y = 0 ∨ C₂ = quarticBranchParam C₃ C₄ γ y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hfac : quarticField C₂ C₃ C₄ γ y =
      y * ((1 - y) * (C₂ + C₃ * y + C₄ * y ^ 2) - γ) := by
    simp only [quarticField_apply]
    ring
  rw [hfac, mul_eq_zero]
  refine or_congr_right ?_
  rw [sub_eq_zero, mul_comm, ← eq_div_iff h1y, quarticBranchParam_apply]
  constructor <;> intro h <;> linarith

/-- Exact derivative `HasDerivAt` of `quarticBranchParam C₃ C₄ γ` at `y ≠ 1`. -/
theorem hasDerivAt_quarticBranchParam (C₃ C₄ γ y : ℝ) (hy : y ≠ 1) :
    HasDerivAt (quarticBranchParam C₃ C₄ γ) (γ / (1 - y) ^ 2 - C₃ - 2 * C₄ * y) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y :=
    (hasDerivAt_id y).const_sub 1
  have hinv : HasDerivAt (fun z : ℝ ↦ (1 - z)⁻¹) (-(-1) / (1 - y) ^ 2) y :=
    hsub.inv h1y
  have hdiv : HasDerivAt (fun z : ℝ ↦ γ / (1 - z)) (γ * (-(-1) / (1 - y) ^ 2)) y := by
    simpa only [div_eq_mul_inv] using hinv.const_mul γ
  have hlin : HasDerivAt (fun z : ℝ ↦ C₃ * z) (C₃ * 1) y :=
    (hasDerivAt_id y).const_mul C₃
  have hsq : HasDerivAt (fun z : ℝ ↦ C₄ * z ^ 2) (C₄ * ((2 : ℕ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_mul C₄
  refine ((hdiv.fun_sub hlin).fun_sub hsq).congr_deriv ?_
  norm_num
  ring

/-- First derivative of `quarticBranchParam C₃ C₄ γ` at `y ≠ 1`. -/
theorem deriv_quarticBranchParam (C₃ C₄ γ y : ℝ) (hy : y ≠ 1) :
    deriv (quarticBranchParam C₃ C₄ γ) y = γ / (1 - y) ^ 2 - C₃ - 2 * C₄ * y :=
  (hasDerivAt_quarticBranchParam C₃ C₄ γ y hy).deriv

/-- Exact second derivative `HasDerivAt` of `deriv (quarticBranchParam C₃ C₄ γ)` at `y ≠ 1`. -/
theorem hasDerivAt_deriv_quarticBranchParam (C₃ C₄ γ y : ℝ) (hy : y ≠ 1) :
    HasDerivAt (deriv (quarticBranchParam C₃ C₄ γ)) (2 * γ / (1 - y) ^ 3 - 2 * C₄) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y :=
    (hasDerivAt_id y).const_sub 1
  have hsq : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 2)
      ((2 : ℕ) * (1 - y) ^ (2 - 1) * (-1)) y :=
    hsub.pow 2
  have hinv : HasDerivAt (fun z : ℝ ↦ ((1 - z) ^ 2)⁻¹)
      (-((2 : ℕ) * (1 - y) ^ (2 - 1) * (-1)) / ((1 - y) ^ 2) ^ 2) y :=
    hsq.inv (pow_ne_zero 2 h1y)
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * C₄ * z) (2 * C₄ * 1) y :=
    (hasDerivAt_id y).const_mul (2 * C₄)
  have hraw : HasDerivAt (fun z : ℝ ↦ γ / (1 - z) ^ 2 - C₃ - 2 * C₄ * z)
      (2 * γ / (1 - y) ^ 3 - 2 * C₄) y := by
    have hdiv : HasDerivAt (fun z : ℝ ↦ γ / (1 - z) ^ 2 - C₃ - 2 * C₄ * z)
        (γ * (-((2 : ℕ) * (1 - y) ^ (2 - 1) * (-1)) / ((1 - y) ^ 2) ^ 2) - 2 * C₄ * 1) y := by
      simpa only [div_eq_mul_inv] using ((hinv.const_mul γ).sub_const C₃).fun_sub hlin
    refine hdiv.congr_deriv ?_
    norm_num
    field_simp
  have hev : deriv (quarticBranchParam C₃ C₄ γ) =ᶠ[𝓝 y]
      fun z : ℝ ↦ γ / (1 - z) ^ 2 - C₃ - 2 * C₄ * z :=
    eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ deriv_quarticBranchParam C₃ C₄ γ z hz
  exact hraw.congr_of_eventuallyEq hev

/-- Second derivative of `quarticBranchParam C₃ C₄ γ` at `y ≠ 1`. -/
theorem deriv_deriv_quarticBranchParam (C₃ C₄ γ y : ℝ) (hy : y ≠ 1) :
    deriv (deriv (quarticBranchParam C₃ C₄ γ)) y = 2 * γ / (1 - y) ^ 3 - 2 * C₄ :=
  (hasDerivAt_deriv_quarticBranchParam C₃ C₄ γ y hy).deriv

/-- Along the nontrivial branch `C₂ = quarticBranchParam C₃ C₄ γ y` (`y ≠ 1`), the spatial
derivative of `quarticField` satisfies
`deriv (quarticField C₂ C₃ C₄ γ) y = -y * (1 - y) * C₂'(y)`. -/
theorem deriv_quarticField_along_branch (C₃ C₄ γ y : ℝ) (hy : y ≠ 1) :
    deriv (quarticField (quarticBranchParam C₃ C₄ γ y) C₃ C₄ γ) y =
      -y * (1 - y) * deriv (quarticBranchParam C₃ C₄ γ) y := by
  rw [deriv_quarticField, deriv_quarticBranchParam C₃ C₄ γ y hy, quarticBranchParam_apply]
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  field_simp
  ring

/-! ### 2. Transcritical Bifurcation and Branch Inflection Point -/

/-- For any `C₃ ≠ γ`, the quartic model `(C₂, y) ↦ quarticField C₂ C₃ C₄ γ y` undergoes a
transcritical bifurcation from the disease-free equilibrium `y = 0` at `C₂ = γ`, with a smooth
secondary branch `yBranch` satisfying `yBranch γ = 0`, `deriv yBranch γ = 1 / (γ - C₃)`
(forward when `C₃ < γ`, backward when `C₃ > γ`), and strict stability exchange. -/
theorem prop_three_simplices_transcritical (C₃ C₄ γ : ℝ) (hC : C₃ ≠ γ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ quarticField p.1 C₃ C₄ γ p.2
    Bifurcation.IsBifurcationPoint f γ ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ yBranch : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) yBranch (Ioo (γ - η) (γ + η)) ∧
        yBranch γ = 0 ∧
        (∀ μ ∈ Ioo (γ - η) (γ + η), yBranch μ ∈ Ioo (-ε) ε) ∧
        (∀ μ ∈ Ioo (γ - η) (γ + η), μ ≠ γ → yBranch μ ≠ 0) ∧
        (∀ μ ∈ Ioo (γ - η) (γ + η), f (μ, yBranch μ) = 0) ∧
        (∀ μ ∈ Ioo (γ - η) (γ + η), ∀ y ∈ Ioo (-ε) ε,
          f (μ, y) = 0 ↔ y = 0 ∨ y = yBranch μ) ∧
        deriv yBranch γ = 1 / (γ - C₃) ∧
        (∀ μ ∈ Ioo (γ - η) (γ + η), μ ≠ γ →
          deriv (quarticField μ C₃ C₄ γ) 0 * deriv (quarticField μ C₃ C₄ γ) (yBranch μ) < 0) := by
  intro f
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) f univ :=
    (contDiff_quarticField_prod C₃ C₄ γ _).contDiffOn
  have hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ univ → f (μ, 0) = 0 :=
    fun μ _ ↦ quarticField_zero μ C₃ C₄ γ
  have hdu0 : deriv (fun u ↦ f (γ, u)) 0 = 0 := by
    change deriv (quarticField γ C₃ C₄ γ) 0 = 0
    simp [deriv_quarticField]
  have htrans_fn : (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) = fun μ ↦ μ - γ := by
    ext μ
    change deriv (quarticField μ C₃ C₄ γ) 0 = μ - γ
    simp [deriv_quarticField]
  have htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ = 1 := by
    rw [htrans_fn]
    exact ((hasDerivAt_id γ).sub_const γ).deriv
  have htrans_ne : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ ≠ 0 :=
    htrans ▸ one_ne_zero
  have huu : deriv (deriv (fun u ↦ f (γ, u))) 0 = 2 * (C₃ - γ) := by
    change deriv (deriv (quarticField γ C₃ C₄ γ)) 0 = 2 * (C₃ - γ)
    simp [deriv_deriv_quarticField]
  have huu_ne : deriv (deriv (fun u ↦ f (γ, u))) 0 ≠ 0 :=
    huu ▸ mul_ne_zero two_ne_zero (sub_ne_zero.mpr hC)
  refine ⟨Bifurcation.isBifurcationPoint_of_dividedSlope isOpen_univ (mem_univ _)
    (by decide) hf hf0 hdu0 htrans_ne, ?_⟩
  obtain ⟨ε, hε, η, hη, -, yBranch, hyB, hyB0, hyB_mem, hyB_ne, hyB_zero, hyB_iff, hd_yB,
      -, -, -, hstab⟩ :=
    Bifurcation.exists_transcritical_branch isOpen_univ (mem_univ _) (by decide) hf hf0
      hdu0 htrans_ne huu_ne
  have hd_eq : deriv yBranch γ = 1 / (γ - C₃) := by
    rw [hd_yB, htrans, huu]
    have hne : C₃ - γ ≠ 0 := sub_ne_zero.mpr hC
    field_simp
    ring
  exact ⟨ε, hε, η, hη, yBranch, hyB, hyB0, hyB_mem, hyB_ne, hyB_zero, hyB_iff, hd_eq, hstab⟩

/-- Inflection point `y_inf = 1 - (γ / C₄) ^ (1 / 3)` of `quarticBranchParam C₃ C₄ γ` in the
regime `0 < γ < C₄`. -/
@[expose] noncomputable def quarticInflectionPoint (C₄ γ : ℝ) : ℝ :=
  1 - (γ / C₄) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `quarticInflectionPoint`. -/
theorem quarticInflectionPoint_def (C₄ γ : ℝ) :
    quarticInflectionPoint C₄ γ = 1 - (γ / C₄) ^ ((1 : ℝ) / 3) := rfl

/-- Evaluation of `quarticInflectionPoint`. -/
@[simp, grind =]
theorem quarticInflectionPoint_apply (C₄ γ : ℝ) :
    quarticInflectionPoint C₄ γ = 1 - (γ / C₄) ^ ((1 : ℝ) / 3) := rfl

/-- When `0 < γ` and `C₄ ≤ γ`, `quarticBranchParam C₃ C₄ γ` has strictly positive second
derivative throughout `(0, 1)` (no inflection point in `(0, 1)`). -/
theorem deriv_deriv_quarticBranchParam_pos_of_le (C₃ C₄ γ y : ℝ) (hγ : 0 < γ) (hC₄ : C₄ ≤ γ)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (deriv (quarticBranchParam C₃ C₄ γ)) y := by
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have h1y_lt : 1 - y < 1 := by linarith [hy.1]
  have hcube_pos : 0 < (1 - y) ^ 3 := pow_pos h1y_pos 3
  have hcube_lt : (1 - y) ^ 3 < 1 := pow_lt_one₀ h1y_pos.le h1y_lt (by decide)
  have hdiv_gt : γ < γ / (1 - y) ^ 3 := (lt_div_iff₀ hcube_pos).mpr (by nlinarith)
  rw [deriv_deriv_quarticBranchParam C₃ C₄ γ y hy.2.ne]
  have h2C₄ : 2 * C₄ ≤ 2 * γ := by linarith
  have h2div : 2 * γ < 2 * γ / (1 - y) ^ 3 := by
    rw [mul_div_assoc]
    linarith
  linarith

/-- For `0 < γ < C₄`, the inflection point `quarticInflectionPoint C₄ γ` lies in `(0, 1)`. -/
theorem quarticInflectionPoint_mem_Ioo (C₄ γ : ℝ) (hγ : 0 < γ) (hC₄ : γ < C₄) :
    quarticInflectionPoint C₄ γ ∈ Ioo (0 : ℝ) 1 := by
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hdiv_pos : 0 < γ / C₄ := div_pos hγ hC₄_pos
  have hdiv_lt : γ / C₄ < 1 := (div_lt_one hC₄_pos).mpr hC₄
  have hs_pos : 0 < (γ / C₄) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hdiv_pos _
  have hs_lt : (γ / C₄) ^ ((1 : ℝ) / 3) < 1 :=
    Real.rpow_lt_one hdiv_pos.le hdiv_lt (by norm_num)
  refine ⟨?_, ?_⟩ <;> simp only [quarticInflectionPoint_apply] <;> linarith

private lemma one_sub_quarticInflectionPoint_cube (C₄ γ : ℝ) (hγ : 0 < γ) (hC₄ : γ < C₄) :
    (1 - quarticInflectionPoint C₄ γ) ^ 3 = γ / C₄ := by
  have hdiv_nonneg : 0 ≤ γ / C₄ := div_nonneg hγ.le (hγ.trans hC₄).le
  have h1y : 1 - quarticInflectionPoint C₄ γ = (γ / C₄) ^ ((3 : ℝ)⁻¹) := by
    simp only [quarticInflectionPoint_apply, one_div]
    ring
  rw [h1y]
  exact Real.rpow_inv_natCast_pow hdiv_nonneg (by decide)

private lemma deriv_deriv_quarticBranchParam_eq_factor (C₃ C₄ γ y : ℝ) (hγ : 0 < γ) (hC₄ : γ < C₄)
    (hy : y ≠ 1) :
    let yInf := quarticInflectionPoint C₄ γ
    let s := 1 - yInf
    deriv (deriv (quarticBranchParam C₃ C₄ γ)) y =
      2 * C₄ * (y - yInf) * (s ^ 2 + s * (1 - y) + (1 - y) ^ 2) / (1 - y) ^ 3 := by
  intro yInf s
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hs_cube : s ^ 3 = γ / C₄ := one_sub_quarticInflectionPoint_cube C₄ γ hγ hC₄
  have hγ_eq : γ = C₄ * s ^ 3 := by
    rw [hs_cube, mul_div_cancel₀ _ hC₄_pos.ne']
  have h1y_ne : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hy_sub : y - yInf = s - (1 - y) := by
    dsimp only [s]
    ring
  rw [deriv_deriv_quarticBranchParam C₃ C₄ γ y hy, hγ_eq, hy_sub]
  field_simp
  ring

/-- For `0 < γ < C₄`, the second derivative of `quarticBranchParam C₃ C₄ γ` vanishes at
`quarticInflectionPoint C₄ γ`, is strictly negative on `[0, y_inf)`, and is strictly positive on
`(y_inf, 1)`. -/
theorem deriv_deriv_quarticBranchParam_inflection (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₄ : γ < C₄) :
    let yInf := quarticInflectionPoint C₄ γ
    deriv (deriv (quarticBranchParam C₃ C₄ γ)) yInf = 0 ∧
    (∀ y ∈ Ico (0 : ℝ) yInf, deriv (deriv (quarticBranchParam C₃ C₄ γ)) y < 0) ∧
    (∀ y ∈ Ioo yInf 1, 0 < deriv (deriv (quarticBranchParam C₃ C₄ γ)) y) := by
  intro yInf
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hC₄
  set s : ℝ := 1 - yInf
  have hs_pos : 0 < s := sub_pos.mpr hyInf_mem.2
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_deriv_quarticBranchParam_eq_factor C₃ C₄ γ yInf hγ hC₄ hyInf_mem.2.ne, sub_self]
    simp
  · intro y hy
    have hy_lt1 : y < 1 := hy.2.trans hyInf_mem.2
    rw [deriv_deriv_quarticBranchParam_eq_factor C₃ C₄ γ y hγ hC₄ hy_lt1.ne]
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy_lt1
    have hquad_pos : 0 < s ^ 2 + s * (1 - y) + (1 - y) ^ 2 := by nlinarith
    have hy_diff : y - yInf < 0 := sub_neg.mpr hy.2
    have hnum_neg : 2 * C₄ * (y - yInf) * (s ^ 2 + s * (1 - y) + (1 - y) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hy_diff) hquad_pos
    exact div_neg_of_neg_of_pos hnum_neg (pow_pos h1y_pos 3)
  · intro y hy
    rw [deriv_deriv_quarticBranchParam_eq_factor C₃ C₄ γ y hγ hC₄ hy.2.ne]
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
    have hquad_pos : 0 < s ^ 2 + s * (1 - y) + (1 - y) ^ 2 := by nlinarith
    have hy_diff : 0 < y - yInf := sub_pos.mpr hy.1
    have hnum_pos : 0 < 2 * C₄ * (y - yInf) * (s ^ 2 + s * (1 - y) + (1 - y) ^ 2) :=
      mul_pos (mul_pos (by linarith) hy_diff) hquad_pos
    exact div_pos hnum_pos (pow_pos h1y_pos 3)

/-- Global minimum identity for `deriv (quarticBranchParam C₃ C₄ γ)` at `y_inf` when
`0 < γ < C₄`: for `s = 1 - y_inf` and all `y < 1`,
`C₂'(y) - C₂'(y_inf) = C₄ * (1 - y - s) ^ 2 * (2 * (1 - y) + s) / (1 - y) ^ 2`. -/
theorem deriv_quarticBranchParam_sub_inflection (C₃ C₄ γ y : ℝ) (hγ : 0 < γ) (hC₄ : γ < C₄)
    (hy : y < 1) :
    let yInf := quarticInflectionPoint C₄ γ
    let s := 1 - yInf
    deriv (quarticBranchParam C₃ C₄ γ) y - deriv (quarticBranchParam C₃ C₄ γ) yInf =
      C₄ * (1 - y - s) ^ 2 * (2 * (1 - y) + s) / (1 - y) ^ 2 := by
  intro yInf s
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hC₄
  have hs_pos : 0 < s := sub_pos.mpr hyInf_mem.2
  have hs_cube : s ^ 3 = γ / C₄ := one_sub_quarticInflectionPoint_cube C₄ γ hγ hC₄
  have hγ_eq : γ = C₄ * s ^ 3 := by
    rw [hs_cube, mul_div_cancel₀ _ hC₄_pos.ne']
  have h1y_ne : 1 - y ≠ 0 := sub_ne_zero.mpr hy.ne'
  have hyInf_eq : yInf = 1 - s := by
    dsimp only [s]
    ring
  rw [deriv_quarticBranchParam C₃ C₄ γ y hy.ne,
    deriv_quarticBranchParam C₃ C₄ γ yInf hyInf_mem.2.ne, hγ_eq]
  change C₄ * s ^ 3 / (1 - y) ^ 2 - C₃ - 2 * C₄ * y -
      (C₄ * s ^ 3 / s ^ 2 - C₃ - 2 * C₄ * yInf) =
    C₄ * (1 - y - s) ^ 2 * (2 * (1 - y) + s) / (1 - y) ^ 2
  rw [hyInf_eq]
  field_simp
  ring

/-! ### 3. Global Bifurcation Regimes of Proposition `lemma:3_simplices` -/

private lemma continuousOn_quarticBranchParam_of_lt_one (C₃ C₄ γ : ℝ) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1) : ContinuousOn (quarticBranchParam C₃ C₄ γ) s := by
  rw [show quarticBranchParam C₃ C₄ γ = fun y ↦ γ / (1 - y) - C₃ * y - C₄ * y ^ 2 from rfl]
  refine ContinuousOn.sub (ContinuousOn.sub
    (continuousOn_const.div (by fun_prop) fun y hy ↦ sub_ne_zero.mpr (hs y hy).ne')
    (by fun_prop)) (by fun_prop)

private lemma continuousOn_deriv_quarticBranchParam_of_lt_one (C₃ C₄ γ : ℝ) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1) : ContinuousOn (deriv (quarticBranchParam C₃ C₄ γ)) s := by
  have hcont : ContinuousOn (fun y : ℝ ↦ γ / (1 - y) ^ 2 - C₃ - 2 * C₄ * y) s := by
    refine ContinuousOn.sub (ContinuousOn.sub
      (continuousOn_const.div (by fun_prop) fun y hy ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (hs y hy).ne'))
      continuousOn_const) (by fun_prop)
  exact hcont.congr fun y hy ↦ deriv_quarticBranchParam C₃ C₄ γ y (hs y hy).ne

private lemma exists_quarticBranchParam_gt (C₂ C₃ C₄ γ y₀ : ℝ) (hγ : 0 < γ) (hy₀ : y₀ < 1) :
    ∃ b ∈ Ioo y₀ 1, C₂ < quarticBranchParam C₃ C₄ γ b := by
  have h1y₀ : 0 < 1 - y₀ := sub_pos.mpr hy₀
  set K : ℝ := max (max (C₂ + |C₃| + |C₄| + 1) (2 * γ / (1 - y₀))) (2 * γ)
  have hK1 : C₂ + |C₃| + |C₄| + 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : 2 * γ / (1 - y₀) ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : 2 * γ ≤ K := le_max_right _ _
  have hK_pos : 0 < K := lt_of_lt_of_le (by linarith) hK3
  set b : ℝ := 1 - γ / K
  have hγK_le1 : γ / K ≤ (1 - y₀) / 2 := by
    rw [div_le_div_iff₀ hK_pos zero_lt_two]
    have hmul : 2 * γ ≤ K * (1 - y₀) := (div_le_iff₀ h1y₀).mp hK2
    linarith
  have hγK_le2 : γ / K ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hK_pos zero_lt_two]
    linarith
  have hb_gt : y₀ < b := by linarith
  have hb_lt : b < 1 := by linarith [div_pos hγ hK_pos]
  have hb_nonneg : 0 ≤ b := by linarith
  refine ⟨b, ⟨hb_gt, hb_lt⟩, ?_⟩
  have hdiv : γ / (1 - b) = K := by
    rw [show 1 - b = γ / K by ring, div_div_eq_mul_div, mul_div_cancel_left₀ K hγ.ne']
  rw [quarticBranchParam_apply, hdiv]
  have hCb : C₃ * b ≤ |C₃| := by
    calc
      C₃ * b ≤ |C₃| * b := mul_le_mul_of_nonneg_right (le_abs_self C₃) hb_nonneg
      _ ≤ |C₃| * 1 := mul_le_mul_of_nonneg_left hb_lt.le (abs_nonneg C₃)
      _ = |C₃| := mul_one _
  have hb_sq_le : b ^ 2 ≤ 1 := by nlinarith
  have hC4b : C₄ * b ^ 2 ≤ |C₄| := by
    calc
      C₄ * b ^ 2 ≤ |C₄| * b ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C₄) (sq_nonneg b)
      _ ≤ |C₄| * 1 := mul_le_mul_of_nonneg_left hb_sq_le (abs_nonneg C₄)
      _ = |C₄| := mul_one _
  linarith

private lemma exists_deriv_quarticBranchParam_pos (C₃ C₄ γ y₀ : ℝ) (hγ : 0 < γ)
    (hy₀ : y₀ < 1) :
    ∃ b ∈ Ioo y₀ 1, 0 < b ∧ 0 < deriv (quarticBranchParam C₃ C₄ γ) b := by
  set M : ℝ := |C₃| + 2 * |C₄| + 1
  have hM_pos : 0 < M := by positivity
  set u : ℝ := min (min ((1 - y₀) / 2) (1 / 2)) (γ / M)
  have h1y₀ : 0 < 1 - y₀ := sub_pos.mpr hy₀
  have hu_pos : 0 < u := lt_min (lt_min (half_pos h1y₀) (by norm_num)) (div_pos hγ hM_pos)
  have hu_le_y₀ : u ≤ (1 - y₀) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hu_le_half : u ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hu_le_div : u ≤ γ / M := min_le_right _ _
  set b : ℝ := 1 - u
  have hb_gt : y₀ < b := by linarith
  have hb_lt : b < 1 := by linarith
  have hb_pos : 0 < b := by linarith
  refine ⟨b, ⟨hb_gt, hb_lt⟩, hb_pos, ?_⟩
  rw [deriv_quarticBranchParam C₃ C₄ γ b hb_lt.ne]
  have h1b_eq : 1 - b = u := by ring
  have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
  have hu_sq_lt : u ^ 2 < γ / M := by
    calc
      u ^ 2 = u * u := sq u
      _ ≤ (1 / 2) * (γ / M) := mul_le_mul hu_le_half hu_le_div hu_pos.le (by norm_num)
      _ < 1 * (γ / M) := mul_lt_mul_of_pos_right (by norm_num) (div_pos hγ hM_pos)
      _ = γ / M := one_mul _
  have hdiv_gt : M < γ / u ^ 2 := (lt_div_iff₀ hu_sq_pos).mpr (by
    rw [mul_comm]
    exact (lt_div_iff₀ hM_pos).mp hu_sq_lt)
  have hC3_le : C₃ ≤ |C₃| := le_abs_self C₃
  have hC4_le : 2 * C₄ * b ≤ 2 * |C₄| := by
    calc
      2 * C₄ * b ≤ 2 * |C₄| * b :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₄]) hb_pos.le
      _ ≤ 2 * |C₄| * 1 := mul_le_mul_of_nonneg_left hb_lt.le (by positivity)
      _ = 2 * |C₄| := mul_one _
  rw [h1b_eq]
  linarith

private lemma exists_unique_fold_of_backward (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    ∃ yStar ∈ Ioo (0 : ℝ) 1,
      deriv (quarticBranchParam C₃ C₄ γ) yStar = 0 ∧
      (∀ y ∈ Ico (0 : ℝ) yStar, deriv (quarticBranchParam C₃ C₄ γ) y < 0) ∧
      (∀ y ∈ Ioo yStar 1, 0 < deriv (quarticBranchParam C₃ C₄ γ) y) ∧
      (γ < C₄ → quarticInflectionPoint C₄ γ ∈ Ioo 0 yStar) := by
  set d : ℝ → ℝ := deriv (quarticBranchParam C₃ C₄ γ)
  have hd0 : d 0 < 0 := by
    simp only [d, deriv_quarticBranchParam C₃ C₄ γ 0 zero_ne_one]
    linarith
  obtain ⟨b, hb_mem, -, hdb_pos⟩ := exists_deriv_quarticBranchParam_pos C₃ C₄ γ 0 hγ zero_lt_one
  have hcont_d : ContinuousOn d (Ico 0 1) :=
    continuousOn_deriv_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ hy.2
  have hIcc_sub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
  obtain ⟨yStar, hyStar_Icc, hyStar_zero⟩ := intermediate_value_Icc hb_mem.1.le
    (hcont_d.mono hIcc_sub) ⟨hd0.le, hdb_pos.le⟩
  have hyStar_pos : 0 < yStar := lt_of_le_of_ne hyStar_Icc.1 fun h ↦ by
    rw [← h] at hyStar_zero
    exact hd0.ne hyStar_zero
  have hyStar_lt : yStar < 1 := lt_of_le_of_lt hyStar_Icc.2 hb_mem.2
  have hyStar_mem : yStar ∈ Ioo (0 : ℝ) 1 := ⟨hyStar_pos, hyStar_lt⟩
  rcases le_or_gt C₄ γ with hle | hlt
  · have hmono : StrictMonoOn d (Ico 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont_d fun y hy ↦ by
        rw [interior_Ico] at hy
        exact deriv_deriv_quarticBranchParam_pos_of_le C₃ C₄ γ y hγ hle hy
    refine ⟨yStar, hyStar_mem, hyStar_zero, ?_, ?_, fun hgt ↦ absurd hle (not_le.mpr hgt)⟩
    · intro y hy
      have hlt' := hmono ⟨hy.1, hy.2.trans hyStar_lt⟩ ⟨hyStar_pos.le, hyStar_lt⟩ hy.2
      linarith
    · intro y hy
      have hlt' := hmono ⟨hyStar_pos.le, hyStar_lt⟩ ⟨hyStar_pos.le.trans hy.1.le, hy.2⟩ hy.1
      linarith
  · set yInf : ℝ := quarticInflectionPoint C₄ γ
    have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hlt
    obtain ⟨_, hdd_neg, hdd_pos⟩ := deriv_deriv_quarticBranchParam_inflection C₃ C₄ γ hγ hlt
    have hIccL_sub : Icc (0 : ℝ) yInf ⊆ Ico 0 1 :=
      fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hyInf_mem.2⟩
    have hIcoR_sub : Ico yInf 1 ⊆ Ico 0 1 :=
      fun z hz ↦ ⟨hyInf_mem.1.le.trans hz.1, hz.2⟩
    have hantiL : StrictAntiOn d (Icc 0 yInf) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 yInf) (hcont_d.mono hIccL_sub) fun y hy ↦ by
        rw [interior_Icc] at hy
        exact hdd_neg y ⟨hy.1.le, hy.2⟩
    have hmonoR : StrictMonoOn d (Ico yInf 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico yInf 1) (hcont_d.mono hIcoR_sub) fun y hy ↦ by
        rw [interior_Ico] at hy
        exact hdd_pos y hy
    have hd_le_yInf : ∀ y ∈ Icc (0 : ℝ) yInf, d y < 0 := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · exact hd0
      · exact (hantiL ⟨le_rfl, hyInf_mem.1.le⟩ hy hy_pos).trans hd0
    have hyInf_lt_yStar : yInf < yStar := by
      by_contra hnot
      have hle' : yStar ≤ yInf := not_lt.mp hnot
      exact (hd_le_yInf yStar ⟨hyStar_pos.le, hle'⟩).ne hyStar_zero
    refine ⟨yStar, hyStar_mem, hyStar_zero, ?_, ?_, fun _ ↦ ⟨hyInf_mem.1, hyInf_lt_yStar⟩⟩
    · intro y hy
      rcases le_or_gt y yInf with hy_le | hy_gt
      · exact hd_le_yInf y ⟨hy.1, hy_le⟩
      · have hlt' := hmonoR ⟨hy_gt.le, hy.2.trans hyStar_lt⟩ ⟨hyInf_lt_yStar.le, hyStar_lt⟩ hy.2
        linarith
    · intro y hy
      have hlt' := hmonoR ⟨hyInf_lt_yStar.le, hyStar_lt⟩
        ⟨hyInf_lt_yStar.le.trans hy.1.le, hy.2⟩ hy.1
      linarith

/-- Backward bifurcation and bistability regime (`0 < γ < C₃`):
1. There is a unique fold point `y_* ∈ (0, 1)` where `C₂'(y_*) = 0`, with `C₂' < 0` on `[0, y_*)`,
   `C₂' > 0` on `(y_*, 1)`, and `C₂(y_*) < γ`.
2. When `C₄ > γ`, the inflection point `quarticInflectionPoint C₄ γ` lies in `(0, y_*)` on the
   unstable lower branch (`deriv (quarticField (C₂(y_inf)) C₃ C₄ γ) y_inf > 0`).
3. For every `C₂ ∈ (C₂(y_*), γ)`, there exist `0 < y₁ < y_* < y₂ < 1` such that `{0, y₁, y₂}` is
   the exact zero set of `quarticField C₂ C₃ C₄ γ` in `[0, 1)`, `y = 0` and `y₂` are linearly
   stable (`deriv < 0`), and `y₁` is linearly unstable (`deriv > 0`). -/
theorem prop_three_simplices_backward (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    ∃ yStar ∈ Ioo (0 : ℝ) 1,
      deriv (quarticBranchParam C₃ C₄ γ) yStar = 0 ∧
      (∀ y ∈ Ico (0 : ℝ) yStar, deriv (quarticBranchParam C₃ C₄ γ) y < 0) ∧
      (∀ y ∈ Ioo yStar 1, 0 < deriv (quarticBranchParam C₃ C₄ γ) y) ∧
      quarticBranchParam C₃ C₄ γ yStar < γ ∧
      (γ < C₄ → quarticInflectionPoint C₄ γ ∈ Ioo 0 yStar ∧
        0 < deriv (quarticField (quarticBranchParam C₃ C₄ γ (quarticInflectionPoint C₄ γ))
          C₃ C₄ γ) (quarticInflectionPoint C₄ γ)) ∧
      ∀ C₂ ∈ Ioo (quarticBranchParam C₃ C₄ γ yStar) γ,
        ∃ y₁ ∈ Ioo 0 yStar, ∃ y₂ ∈ Ioo yStar 1,
          {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ C₃ C₄ γ y = 0} = {0, y₁, y₂} ∧
          deriv (quarticField C₂ C₃ C₄ γ) 0 < 0 ∧
          0 < deriv (quarticField C₂ C₃ C₄ γ) y₁ ∧
          deriv (quarticField C₂ C₃ C₄ γ) y₂ < 0 := by
  obtain ⟨yStar, hyStar_mem, hd_yStar, hd_neg, hd_pos, hyInf_sub⟩ :=
    exists_unique_fold_of_backward C₃ C₄ γ hγ hC₃
  have hcontL : ContinuousOn (quarticBranchParam C₃ C₄ γ) (Icc 0 yStar) :=
    continuousOn_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ lt_of_le_of_lt hy.2 hyStar_mem.2
  have hcontR : ContinuousOn (quarticBranchParam C₃ C₄ γ) (Ico yStar 1) :=
    continuousOn_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ hy.2
  have hantiL : StrictAntiOn (quarticBranchParam C₃ C₄ γ) (Icc 0 yStar) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 yStar) hcontL fun y hy ↦ by
      rw [interior_Icc] at hy
      exact hd_neg y ⟨hy.1.le, hy.2⟩
  have hmonoR : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico yStar 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico yStar 1) hcontR fun y hy ↦ by
      rw [interior_Ico] at hy
      exact hd_pos y hy
  have hφ0 : quarticBranchParam C₃ C₄ γ 0 = γ := by simp
  have hval_lt : quarticBranchParam C₃ C₄ γ yStar < γ := by
    simpa [hφ0] using hantiL ⟨le_rfl, hyStar_mem.1.le⟩ ⟨hyStar_mem.1.le, le_rfl⟩ hyStar_mem.1
  refine ⟨yStar, hyStar_mem, hd_yStar, hd_neg, hd_pos, hval_lt, fun hgt ↦ ?_, fun C₂ hC₂ ↦ ?_⟩
  · have hyInf_in := hyInf_sub hgt
    have hyInf_lt1 : quarticInflectionPoint C₄ γ < 1 := hyInf_in.2.trans hyStar_mem.2
    refine ⟨hyInf_in, ?_⟩
    rw [deriv_quarticField_along_branch C₃ C₄ γ _ hyInf_lt1.ne]
    have hd_inf : deriv (quarticBranchParam C₃ C₄ γ) (quarticInflectionPoint C₄ γ) < 0 :=
      hd_neg _ ⟨hyInf_in.1.le, hyInf_in.2⟩
    have h1y_pos : 0 < 1 - quarticInflectionPoint C₄ γ := sub_pos.mpr hyInf_lt1
    have hprod : 0 < quarticInflectionPoint C₄ γ * (1 - quarticInflectionPoint C₄ γ) *
        (-deriv (quarticBranchParam C₃ C₄ γ) (quarticInflectionPoint C₄ γ)) :=
      mul_pos (mul_pos hyInf_in.1 h1y_pos) (neg_pos.mpr hd_inf)
    linarith
  · obtain ⟨y₁, hy₁_Icc, hy₁_eq⟩ := intermediate_value_Icc' hyStar_mem.1.le hcontL
      ⟨hC₂.1.le, show C₂ ≤ quarticBranchParam C₃ C₄ γ 0 by rw [hφ0]; exact hC₂.2.le⟩
    have hy₁_pos : 0 < y₁ := lt_of_le_of_ne hy₁_Icc.1 fun h ↦ by
      rw [← h, hφ0] at hy₁_eq
      exact hC₂.2.ne hy₁_eq.symm
    have hy₁_lt : y₁ < yStar := lt_of_le_of_ne hy₁_Icc.2 fun h ↦ by
      rw [h] at hy₁_eq
      exact hC₂.1.ne' hy₁_eq.symm
    have hy₁_Ioo : y₁ ∈ Ioo 0 yStar := ⟨hy₁_pos, hy₁_lt⟩
    obtain ⟨b, hb_mem, hb_gt⟩ := exists_quarticBranchParam_gt C₂ C₃ C₄ γ yStar hγ hyStar_mem.2
    have hIccR_sub : Icc yStar b ⊆ Ico yStar 1 :=
      fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
    obtain ⟨y₂, hy₂_Icc, hy₂_eq⟩ := intermediate_value_Icc hb_mem.1.le
      (hcontR.mono hIccR_sub) ⟨hC₂.1.le, hb_gt.le⟩
    have hy₂_gt : yStar < y₂ := lt_of_le_of_ne hy₂_Icc.1 fun h ↦ by
      rw [← h] at hy₂_eq
      exact hC₂.1.ne' hy₂_eq.symm
    have hy₂_lt : y₂ < 1 := lt_of_le_of_lt hy₂_Icc.2 hb_mem.2
    have hy₂_Ioo : y₂ ∈ Ioo yStar 1 := ⟨hy₂_gt, hy₂_lt⟩
    have hy₁_lt1 : y₁ < 1 := hy₁_lt.trans hyStar_mem.2
    have hy₂_pos : 0 < y₂ := hyStar_mem.1.trans hy₂_gt
    refine ⟨y₁, hy₁_Ioo, y₂, hy₂_Ioo, ?_, ?_, ?_, ?_⟩
    · ext y
      simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨hy_Ico, hy_zero⟩ ↦ ?_, ?_⟩
      · rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y hy_Ico.2.ne).mp hy_zero with
          rfl | hy_eq
        · exact Or.inl rfl
        · rcases lt_trichotomy y yStar with hlt | rfl | hgt
          · exact Or.inr (Or.inl (hantiL.injOn ⟨hy_Ico.1, hlt.le⟩ hy₁_Icc
              (hy_eq.symm.trans hy₁_eq.symm)))
          · exact absurd hy_eq.symm hC₂.1.ne
          · exact Or.inr (Or.inr (hmonoR.injOn ⟨hgt.le, hy_Ico.2⟩ ⟨hy₂_gt.le, hy₂_lt⟩
              (hy_eq.symm.trans hy₂_eq.symm)))
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨le_rfl, zero_lt_one⟩, quarticField_zero C₂ C₃ C₄ γ⟩
        · exact ⟨⟨hy₁_pos.le, hy₁_lt1⟩,
            (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ _ hy₁_lt1.ne).mpr (Or.inr hy₁_eq.symm)⟩
        · exact ⟨⟨hy₂_pos.le, hy₂_lt⟩,
            (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ _ hy₂_lt.ne).mpr (Or.inr hy₂_eq.symm)⟩
    · simp only [deriv_quarticField]
      linarith [hC₂.2]
    · rw [← hy₁_eq, deriv_quarticField_along_branch C₃ C₄ γ y₁ hy₁_lt1.ne]
      have hd_y₁ : deriv (quarticBranchParam C₃ C₄ γ) y₁ < 0 := hd_neg y₁ ⟨hy₁_pos.le, hy₁_lt⟩
      have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁_lt1
      have hprod : 0 < y₁ * (1 - y₁) * (-deriv (quarticBranchParam C₃ C₄ γ) y₁) :=
        mul_pos (mul_pos hy₁_pos h1y₁) (neg_pos.mpr hd_y₁)
      linarith
    · rw [← hy₂_eq, deriv_quarticField_along_branch C₃ C₄ γ y₂ hy₂_lt.ne]
      have hd_y₂ : 0 < deriv (quarticBranchParam C₃ C₄ γ) y₂ := hd_pos y₂ hy₂_Ioo
      have h1y₂ : 0 < 1 - y₂ := sub_pos.mpr hy₂_lt
      have hprod : 0 < y₂ * (1 - y₂) * deriv (quarticBranchParam C₃ C₄ γ) y₂ :=
        mul_pos (mul_pos hy₂_pos h1y₂) hd_y₂
      linarith

/-- In the forward monotone regime (`0 < γ`, `C₃ < γ`, `C₄ ≤ γ`),
`deriv (quarticBranchParam C₃ C₄ γ)` is strictly positive throughout `[0, 1)`. -/
theorem deriv_quarticBranchParam_pos_of_le (C₃ C₄ γ y : ℝ) (hγ : 0 < γ) (hC₃ : C₃ < γ)
    (hC₄ : C₄ ≤ γ) (hy : y ∈ Ico (0 : ℝ) 1) :
    0 < deriv (quarticBranchParam C₃ C₄ γ) y := by
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hsq_pos : 0 < (1 - y) ^ 2 := sq_pos_of_pos h1y_pos
  rw [deriv_quarticBranchParam C₃ C₄ γ y hy.2.ne]
  have hid : (1 - y) ^ 2 * (γ / (1 - y) ^ 2 - C₃ - 2 * C₄ * y) =
      (γ - C₃) * (1 - y) ^ 2 + 2 * (γ - C₄) * y * (1 - y) ^ 2 + γ * y ^ 2 * (3 - 2 * y) := by
    field_simp
    ring
  have ht1 : 0 < (γ - C₃) * (1 - y) ^ 2 := mul_pos (sub_pos.mpr hC₃) hsq_pos
  have ht2 : 0 ≤ 2 * (γ - C₄) * y * (1 - y) ^ 2 := by
    have hsub : 0 ≤ γ - C₄ := sub_nonneg.mpr hC₄
    have hy0 : 0 ≤ y := hy.1
    positivity
  have ht3 : 0 ≤ γ * y ^ 2 * (3 - 2 * y) := by
    have h32 : 0 ≤ 3 - 2 * y := by linarith [hy.2]
    positivity
  have hprod : 0 < (1 - y) ^ 2 * (γ / (1 - y) ^ 2 - C₃ - 2 * C₄ * y) := by linarith
  exact (mul_pos_iff_of_pos_left hsq_pos).mp hprod

/-- Forward monotone bifurcation regime (`0 < γ`, `C₃ < γ`, `C₄ ≤ γ`):
1. `quarticBranchParam C₃ C₄ γ` has strictly positive derivative on `[0, 1)` (zero fold points)
   and is strictly increasing on `[0, 1)`.
2. For `C₂ ≤ γ`, there are no steady states in `(0, 1)`, and for `C₂ < γ`, `y = 0` is linearly
   stable.
3. For `C₂ > γ`, `y = 0` is linearly unstable and there is a unique steady state `y ∈ (0, 1)`,
   which is linearly stable (`deriv (quarticField C₂ C₃ C₄ γ) y < 0`). -/
theorem prop_three_simplices_forward_monotone (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₃ : C₃ < γ)
    (hC₄ : C₄ ≤ γ) :
    (∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (quarticBranchParam C₃ C₄ γ) y) ∧
    StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) ∧
    (∀ C₂ ≤ γ, ∀ y ∈ Ioo (0 : ℝ) 1, quarticField C₂ C₃ C₄ γ y ≠ 0) ∧
    (∀ C₂ < γ, deriv (quarticField C₂ C₃ C₄ γ) 0 < 0) ∧
    (∀ C₂ > γ,
      0 < deriv (quarticField C₂ C₃ C₄ γ) 0 ∧
      ∃! y ∈ Ioo (0 : ℝ) 1,
        quarticField C₂ C₃ C₄ γ y = 0 ∧ deriv (quarticField C₂ C₃ C₄ γ) y < 0) := by
  have hd_pos : ∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (quarticBranchParam C₃ C₄ γ) y :=
    fun y hy ↦ deriv_quarticBranchParam_pos_of_le C₃ C₄ γ y hγ hC₃ hC₄ hy
  have hcont : ContinuousOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) :=
    continuousOn_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ hy.2
  have hmono : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun y hy ↦ by
      rw [interior_Ico] at hy
      exact hd_pos y ⟨hy.1.le, hy.2⟩
  have hφ0 : quarticBranchParam C₃ C₄ γ 0 = γ := by simp
  refine ⟨hd_pos, hmono, ?_, ?_, ?_⟩
  · intro C₂ hC₂ y hy hzero
    rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y hy.2.ne).mp hzero with rfl | hC₂_eq
    · exact hy.1.ne' rfl
    · have hlt : quarticBranchParam C₃ C₄ γ 0 < quarticBranchParam C₃ C₄ γ y :=
        hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2⟩ hy.1
      linarith [hφ0, hC₂_eq]
  · intro C₂ hC₂
    simp only [deriv_quarticField]
    linarith
  · intro C₂ hC₂
    refine ⟨by simp only [deriv_quarticField]; linarith, ?_⟩
    obtain ⟨b, hb_mem, hb_gt⟩ := exists_quarticBranchParam_gt C₂ C₃ C₄ γ 0 hγ zero_lt_one
    have hIcc_sub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
    obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc hb_mem.1.le (hcont.mono hIcc_sub)
      ⟨show quarticBranchParam C₃ C₄ γ 0 ≤ C₂ by rw [hφ0]; exact hC₂.le, hb_gt.le⟩
    have hy_pos : 0 < y := lt_of_le_of_ne hy_Icc.1 fun h ↦ by
      rw [← h, hφ0] at hy_eq
      exact hC₂.ne hy_eq
    have hy_lt : y < 1 := lt_of_le_of_lt hy_Icc.2 hb_mem.2
    have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy_pos, hy_lt⟩
    have hy_zero : quarticField C₂ C₃ C₄ γ y = 0 :=
      (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y hy_lt.ne).mpr (Or.inr hy_eq.symm)
    have hy_stab : deriv (quarticField C₂ C₃ C₄ γ) y < 0 := by
      rw [← hy_eq, deriv_quarticField_along_branch C₃ C₄ γ y hy_lt.ne]
      have hd_y : 0 < deriv (quarticBranchParam C₃ C₄ γ) y := hd_pos y ⟨hy_pos.le, hy_lt⟩
      have h1y : 0 < 1 - y := sub_pos.mpr hy_lt
      have hprod : 0 < y * (1 - y) * deriv (quarticBranchParam C₃ C₄ γ) y :=
        mul_pos (mul_pos hy_pos h1y) hd_y
      linarith
    refine ⟨y, ⟨hy_Ioo, hy_zero, hy_stab⟩, fun y' ⟨hy'_Ioo, hy'_zero, _⟩ ↦ ?_⟩
    rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y' hy'_Ioo.2.ne).mp hy'_zero with
      rfl | hy'_eq
    · exact absurd rfl hy'_Ioo.1.ne'
    · exact hmono.injOn ⟨hy'_Ioo.1.le, hy'_Ioo.2⟩ ⟨hy_pos.le, hy_lt⟩
        (hy'_eq.symm.trans hy_eq.symm)

private lemma deriv_quarticBranchParam_inflection_eq (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₄ : γ < C₄) :
    let yInf := quarticInflectionPoint C₄ γ
    let s := 1 - yInf
    deriv (quarticBranchParam C₃ C₄ γ) yInf = 3 * C₄ * s - (C₃ + 2 * C₄) := by
  intro yInf s
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hC₄
  have hs_pos : 0 < s := sub_pos.mpr hyInf_mem.2
  have hs_cube : s ^ 3 = γ / C₄ := one_sub_quarticInflectionPoint_cube C₄ γ hγ hC₄
  have hγ_eq : γ = C₄ * s ^ 3 := by
    rw [hs_cube, mul_div_cancel₀ _ hC₄_pos.ne']
  have hyInf_eq : yInf = 1 - s := by
    dsimp only [s]
    ring
  rw [deriv_quarticBranchParam C₃ C₄ γ yInf hyInf_mem.2.ne, hγ_eq]
  change C₄ * s ^ 3 / s ^ 2 - C₃ - 2 * C₄ * yInf = 3 * C₄ * s - (C₃ + 2 * C₄)
  rw [hyInf_eq]
  field_simp
  ring

/-- Sharp algebraic threshold for negative slope at the inflection point in the four-body regime
`0 < γ < C₄`:
`deriv (quarticBranchParam C₃ C₄ γ) (quarticInflectionPoint C₄ γ) < 0 ↔
  C₃ + 2 * C₄ > 0 ∧ (C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2`. -/
theorem deriv_quarticBranchParam_inflection_lt_zero_iff (C₃ C₄ γ : ℝ) (hγ : 0 < γ)
    (hC₄ : γ < C₄) :
    deriv (quarticBranchParam C₃ C₄ γ) (quarticInflectionPoint C₄ γ) < 0 ↔
      C₃ + 2 * C₄ > 0 ∧ (C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2 := by
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hC₄
  set s : ℝ := 1 - quarticInflectionPoint C₄ γ
  have hs_pos : 0 < s := sub_pos.mpr hyInf_mem.2
  have hs_cube : s ^ 3 = γ / C₄ := one_sub_quarticInflectionPoint_cube C₄ γ hγ hC₄
  have h3s_pos : 0 < 3 * C₄ * s := by positivity
  have h3s_cube : (3 * C₄ * s) ^ 3 = 27 * γ * C₄ ^ 2 := by
    calc
      (3 * C₄ * s) ^ 3 = 27 * C₄ ^ 3 * s ^ 3 := by ring
      _ = 27 * C₄ ^ 3 * (γ / C₄) := by rw [hs_cube]
      _ = 27 * γ * C₄ ^ 2 := by
        field_simp
  rw [deriv_quarticBranchParam_inflection_eq C₃ C₄ γ hγ hC₄]
  constructor
  · intro hlt
    have hlt' : 3 * C₄ * s < C₃ + 2 * C₄ := by linarith
    have hpos : 0 < C₃ + 2 * C₄ := h3s_pos.trans hlt'
    have hpow : (3 * C₄ * s) ^ 3 < (C₃ + 2 * C₄) ^ 3 :=
      pow_lt_pow_left₀ hlt' h3s_pos.le (by decide)
    exact ⟨hpos, by linarith⟩
  · rintro ⟨hpos, hcub⟩
    have hpow : (3 * C₄ * s) ^ 3 < (C₃ + 2 * C₄) ^ 3 := by linarith
    have hlt' : 3 * C₄ * s < C₃ + 2 * C₄ := lt_of_pow_lt_pow_left₀ 3 hpos.le hpow
    linarith

/-- Subcritical four-body regime (`0 < γ`, `C₃ < γ < C₄`, and
`¬ (C₃ + 2 * C₄ > 0 ∧ (C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2)`):
1. `C₂'(y_inf) ≥ 0`, so `C₂'(y) > 0` for all `y ∈ [0, 1) \ {y_inf}` and `C₂` is strictly
   increasing on `[0, 1)`.
2. There are zero nondegenerate fold points in `(0, 1)`.
3. There is no positive steady state for `C₂ ≤ γ`, and at most one positive steady state in
   `(0, 1)` for any `C₂ : ℝ`. -/
theorem prop_three_simplices_four_body_monotone (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₃ : C₃ < γ)
    (hC₄ : γ < C₄) (hthresh : ¬ (C₃ + 2 * C₄ > 0 ∧ (C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2)) :
    0 < deriv (quarticBranchParam C₃ C₄ γ) 0 ∧
    0 ≤ deriv (quarticBranchParam C₃ C₄ γ) (quarticInflectionPoint C₄ γ) ∧
    (∀ y ∈ Ico (0 : ℝ) 1 \ {quarticInflectionPoint C₄ γ},
      0 < deriv (quarticBranchParam C₃ C₄ γ) y) ∧
    StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) ∧
    (¬ ∃ y ∈ Ioo (0 : ℝ) 1,
      deriv (quarticBranchParam C₃ C₄ γ) y = 0 ∧
      deriv (deriv (quarticBranchParam C₃ C₄ γ)) y ≠ 0) ∧
    (∀ C₂ ≤ γ, ∀ y ∈ Ioo (0 : ℝ) 1, quarticField C₂ C₃ C₄ γ y ≠ 0) ∧
    (∀ C₂ : ℝ, ∀ y₁ ∈ Ioo (0 : ℝ) 1, ∀ y₂ ∈ Ioo (0 : ℝ) 1,
      quarticField C₂ C₃ C₄ γ y₁ = 0 → quarticField C₂ C₃ C₄ γ y₂ = 0 → y₁ = y₂) := by
  set yInf : ℝ := quarticInflectionPoint C₄ γ
  have hC₄_pos : 0 < C₄ := hγ.trans hC₄
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hC₄
  have hd0 : 0 < deriv (quarticBranchParam C₃ C₄ γ) 0 := by
    rw [deriv_quarticBranchParam C₃ C₄ γ 0 zero_ne_one]
    linarith
  have hd_inf_nonneg : 0 ≤ deriv (quarticBranchParam C₃ C₄ γ) yInf :=
    not_lt.mp ((deriv_quarticBranchParam_inflection_lt_zero_iff C₃ C₄ γ hγ hC₄).not.mpr hthresh)
  have hd_pos_ne : ∀ y ∈ Ico (0 : ℝ) 1 \ {yInf},
      0 < deriv (quarticBranchParam C₃ C₄ γ) y := by
    rintro y ⟨hy, hy_ne⟩
    have hdiff_eq := deriv_quarticBranchParam_sub_inflection C₃ C₄ γ y hγ hC₄ hy.2
    set s : ℝ := 1 - yInf
    have hs_pos : 0 < s := sub_pos.mpr hyInf_mem.2
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
    have hsub_ne : 1 - y - s ≠ 0 := by
      intro h0
      exact hy_ne (show y = yInf by dsimp only [s] at h0; linarith)
    have hsq_pos : 0 < (1 - y - s) ^ 2 := sq_pos_of_ne_zero hsub_ne
    have hlin_pos : 0 < 2 * (1 - y) + s := by linarith
    have hden_pos : 0 < (1 - y) ^ 2 := sq_pos_of_pos h1y_pos
    have hrhs_pos : 0 < C₄ * (1 - y - s) ^ 2 * (2 * (1 - y) + s) / (1 - y) ^ 2 :=
      div_pos (mul_pos (mul_pos hC₄_pos hsq_pos) hlin_pos) hden_pos
    linarith
  have hcont : ContinuousOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) :=
    continuousOn_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ hy.2
  have hIccL_sub : Icc (0 : ℝ) yInf ⊆ Ico 0 1 :=
    fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hyInf_mem.2⟩
  have hIcoR_sub : Ico yInf 1 ⊆ Ico 0 1 :=
    fun z hz ↦ ⟨hyInf_mem.1.le.trans hz.1, hz.2⟩
  have hmonoL : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Icc 0 yInf) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 yInf) (hcont.mono hIccL_sub) fun y hy ↦ by
      rw [interior_Icc] at hy
      exact hd_pos_ne y ⟨⟨hy.1.le, hy.2.trans hyInf_mem.2⟩, hy.2.ne⟩
  have hmonoR : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico yInf 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico yInf 1) (hcont.mono hIcoR_sub) fun y hy ↦ by
      rw [interior_Ico] at hy
      exact hd_pos_ne y ⟨⟨hyInf_mem.1.le.trans hy.1.le, hy.2⟩, hy.1.ne'⟩
  have hmono : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) := by
    intro a ha b hb hab
    rcases le_total b yInf with hby | hyb
    · exact hmonoL ⟨ha.1, hab.le.trans hby⟩ ⟨hb.1, hby⟩ hab
    · rcases le_total yInf a with hya | hay
      · exact hmonoR ⟨hya, ha.2⟩ ⟨hya.trans hab.le, hb.2⟩ hab
      · rcases eq_or_lt_of_le hay with rfl | hay'
        · exact hmonoR ⟨le_rfl, ha.2⟩ ⟨hab.le, hb.2⟩ hab
        · exact (hmonoL ⟨ha.1, hay'.le⟩ ⟨hyInf_mem.1.le, le_rfl⟩ hay').trans_le
            (hmonoR.monotoneOn ⟨le_rfl, hyInf_mem.2⟩ ⟨hyb, hb.2⟩ hyb)
  have hφ0 : quarticBranchParam C₃ C₄ γ 0 = γ := by simp
  obtain ⟨hdd_zero, _, _⟩ := deriv_deriv_quarticBranchParam_inflection C₃ C₄ γ hγ hC₄
  refine ⟨hd0, hd_inf_nonneg, hd_pos_ne, hmono, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, hd_zero, hdd_ne⟩
    rcases eq_or_ne y yInf with rfl | hy_ne
    · exact hdd_ne hdd_zero
    · exact (hd_pos_ne y ⟨⟨hy.1.le, hy.2⟩, hy_ne⟩).ne' hd_zero
  · intro C₂ hC₂ y hy hzero
    rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y hy.2.ne).mp hzero with rfl | hC₂_eq
    · exact hy.1.ne' rfl
    · have hlt : quarticBranchParam C₃ C₄ γ 0 < quarticBranchParam C₃ C₄ γ y :=
        hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2⟩ hy.1
      linarith [hφ0, hC₂_eq]
  · intro C₂ y₁ hy₁ y₂ hy₂ hz₁ hz₂
    rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y₁ hy₁.2.ne).mp hz₁ with rfl | h1
    · exact absurd rfl hy₁.1.ne'
    · rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y₂ hy₂.2.ne).mp hz₂ with rfl | h2
      · exact absurd rfl hy₂.1.ne'
      · exact hmono.injOn ⟨hy₁.1.le, hy₁.2⟩ ⟨hy₂.1.le, hy₂.2⟩ (h1.symm.trans h2)

/-- Two-fold endemic bistability regime (`0 < γ`, `C₃ < γ < C₄`, `C₃ + 2 * C₄ > 0`, and
`(C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2`):
1. There exist two fold points `0 < y_fold₁ < y_inf < y_fold₂ < 1` with `C₂'(y_fold₁) = 0`,
   `C₂'(y_fold₂) = 0`, `C₂(y_fold₂) < C₂(y_fold₁)`, and `γ < C₂(y_fold₁)`.
2. For every `C₂ ∈ (max γ (C₂(y_fold₂)), C₂(y_fold₁))`, there exist three positive steady states
   `0 < y₁ < y_fold₁ < y₂ < y_fold₂ < y₃ < 1` such that `{0, y₁, y₂, y₃}` is the exact zero set
   of `quarticField C₂ C₃ C₄ γ` in `[0, 1)`, `y = 0` and `y₂` are linearly unstable (`deriv > 0`),
   and `y₁` and `y₃` are linearly stable (`deriv < 0`). -/
theorem prop_three_simplices_two_folds_bistability (C₃ C₄ γ : ℝ) (hγ : 0 < γ) (hC₃ : C₃ < γ)
    (hC₄ : γ < C₄) (hpos : C₃ + 2 * C₄ > 0) (hcub : (C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2) :
    ∃ yFold₁ ∈ Ioo 0 (quarticInflectionPoint C₄ γ),
      ∃ yFold₂ ∈ Ioo (quarticInflectionPoint C₄ γ) 1,
        deriv (quarticBranchParam C₃ C₄ γ) yFold₁ = 0 ∧
        deriv (quarticBranchParam C₃ C₄ γ) yFold₂ = 0 ∧
        (∀ y ∈ Ico (0 : ℝ) 1,
          deriv (quarticBranchParam C₃ C₄ γ) y = 0 ↔ y = yFold₁ ∨ y = yFold₂) ∧
        quarticBranchParam C₃ C₄ γ yFold₂ < quarticBranchParam C₃ C₄ γ yFold₁ ∧
        γ < quarticBranchParam C₃ C₄ γ yFold₁ ∧
        ∀ C₂ ∈ Ioo (max γ (quarticBranchParam C₃ C₄ γ yFold₂))
            (quarticBranchParam C₃ C₄ γ yFold₁),
          ∃ y₁ ∈ Ioo 0 yFold₁, ∃ y₂ ∈ Ioo yFold₁ yFold₂, ∃ y₃ ∈ Ioo yFold₂ 1,
            {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ C₃ C₄ γ y = 0} = {0, y₁, y₂, y₃} ∧
            0 < deriv (quarticField C₂ C₃ C₄ γ) 0 ∧
            deriv (quarticField C₂ C₃ C₄ γ) y₁ < 0 ∧
            0 < deriv (quarticField C₂ C₃ C₄ γ) y₂ ∧
            deriv (quarticField C₂ C₃ C₄ γ) y₃ < 0 := by
  set yInf : ℝ := quarticInflectionPoint C₄ γ
  set d : ℝ → ℝ := deriv (quarticBranchParam C₃ C₄ γ)
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ γ hγ hC₄
  have hd0 : 0 < d 0 := by
    simp only [d, deriv_quarticBranchParam C₃ C₄ γ 0 zero_ne_one]
    linarith
  have hd_inf : d yInf < 0 :=
    (deriv_quarticBranchParam_inflection_lt_zero_iff C₃ C₄ γ hγ hC₄).mpr ⟨hpos, hcub⟩
  obtain ⟨b, hb_mem, -, hdb_pos⟩ :=
    exists_deriv_quarticBranchParam_pos C₃ C₄ γ yInf hγ hyInf_mem.2
  have hcont_d : ContinuousOn d (Ico 0 1) :=
    continuousOn_deriv_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ hy.2
  obtain ⟨_, hdd_neg, hdd_pos⟩ := deriv_deriv_quarticBranchParam_inflection C₃ C₄ γ hγ hC₄
  have hIccL_sub : Icc (0 : ℝ) yInf ⊆ Ico 0 1 :=
    fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hyInf_mem.2⟩
  have hIcoR_sub : Ico yInf 1 ⊆ Ico 0 1 :=
    fun z hz ↦ ⟨hyInf_mem.1.le.trans hz.1, hz.2⟩
  have hd_antiL : StrictAntiOn d (Icc 0 yInf) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 yInf) (hcont_d.mono hIccL_sub) fun y hy ↦ by
      rw [interior_Icc] at hy
      exact hdd_neg y ⟨hy.1.le, hy.2⟩
  have hd_monoR : StrictMonoOn d (Ico yInf 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico yInf 1) (hcont_d.mono hIcoR_sub) fun y hy ↦ by
      rw [interior_Ico] at hy
      exact hdd_pos y hy
  obtain ⟨yFold₁, hyF₁_Icc, hyF₁_zero⟩ := intermediate_value_Icc' hyInf_mem.1.le
    (hcont_d.mono hIccL_sub) ⟨hd_inf.le, hd0.le⟩
  have hyF₁_pos : 0 < yFold₁ := lt_of_le_of_ne hyF₁_Icc.1 fun h ↦ by
    rw [← h] at hyF₁_zero
    exact hd0.ne' hyF₁_zero
  have hyF₁_lt : yFold₁ < yInf := lt_of_le_of_ne hyF₁_Icc.2 fun h ↦ by
    rw [h] at hyF₁_zero
    exact hd_inf.ne hyF₁_zero
  have hyF₁_Ioo : yFold₁ ∈ Ioo 0 yInf := ⟨hyF₁_pos, hyF₁_lt⟩
  have hIcc_b_sub : Icc yInf b ⊆ Ico yInf 1 :=
    fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
  obtain ⟨yFold₂, hyF₂_Icc, hyF₂_zero⟩ := intermediate_value_Icc hb_mem.1.le
    ((hcont_d.mono hIcoR_sub).mono hIcc_b_sub) ⟨hd_inf.le, hdb_pos.le⟩
  have hyF₂_gt : yInf < yFold₂ := lt_of_le_of_ne hyF₂_Icc.1 fun h ↦ by
    rw [← h] at hyF₂_zero
    exact hd_inf.ne hyF₂_zero
  have hyF₂_lt : yFold₂ < 1 := lt_of_le_of_lt hyF₂_Icc.2 hb_mem.2
  have hyF₂_Ioo : yFold₂ ∈ Ioo yInf 1 := ⟨hyF₂_gt, hyF₂_lt⟩
  have hyF₁_lt1 : yFold₁ < 1 := hyF₁_lt.trans hyInf_mem.2
  have hyF₂_pos : 0 < yFold₂ := hyInf_mem.1.trans hyF₂_gt
  have hd_pos1 : ∀ y ∈ Ico (0 : ℝ) yFold₁, 0 < d y := fun y hy ↦ by
    have hlt := hd_antiL ⟨hy.1, hy.2.le.trans hyF₁_lt.le⟩ hyF₁_Icc hy.2
    linarith
  have hd_neg12 : ∀ y ∈ Ioo yFold₁ yFold₂, d y < 0 := fun y hy ↦ by
    rcases le_or_gt y yInf with hy_le | hy_gt
    · have hlt := hd_antiL hyF₁_Icc ⟨hyF₁_pos.le.trans hy.1.le, hy_le⟩ hy.1
      linarith
    · have hlt := hd_monoR ⟨hy_gt.le, hy.2.trans hyF₂_lt⟩ ⟨hyF₂_gt.le, hyF₂_lt⟩ hy.2
      linarith
  have hd_pos2 : ∀ y ∈ Ioo yFold₂ 1, 0 < d y := fun y hy ↦ by
    have hlt := hd_monoR ⟨hyF₂_gt.le, hyF₂_lt⟩ ⟨hyF₂_gt.le.trans hy.1.le, hy.2⟩ hy.1
    linarith
  have hd_zero_iff : ∀ y ∈ Ico (0 : ℝ) 1, d y = 0 ↔ y = yFold₁ ∨ y = yFold₂ := by
    intro y hy
    constructor
    · intro hdy
      rcases lt_trichotomy y yFold₁ with h1 | rfl | h1
      · exact absurd hdy (hd_pos1 y ⟨hy.1, h1⟩).ne'
      · exact Or.inl rfl
      · rcases lt_trichotomy y yFold₂ with h2 | rfl | h2
        · exact absurd hdy (hd_neg12 y ⟨h1, h2⟩).ne
        · exact Or.inr rfl
        · exact absurd hdy (hd_pos2 y ⟨h2, hy.2⟩).ne'
    · rintro (rfl | rfl)
      · exact hyF₁_zero
      · exact hyF₂_zero
  have hcont_φ : ContinuousOn (quarticBranchParam C₃ C₄ γ) (Ico 0 1) :=
    continuousOn_quarticBranchParam_of_lt_one C₃ C₄ γ fun _ hy ↦ hy.2
  have hIcc1_sub : Icc (0 : ℝ) yFold₁ ⊆ Ico 0 1 := fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hyF₁_lt1⟩
  have hIcc12_sub : Icc yFold₁ yFold₂ ⊆ Ico 0 1 :=
    fun z hz ↦ ⟨hyF₁_pos.le.trans hz.1, lt_of_le_of_lt hz.2 hyF₂_lt⟩
  have hIco2_sub : Ico yFold₂ 1 ⊆ Ico 0 1 := fun z hz ↦ ⟨hyF₂_pos.le.trans hz.1, hz.2⟩
  have hmono1 : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Icc 0 yFold₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 yFold₁) (hcont_φ.mono hIcc1_sub) fun y hy ↦ by
      rw [interior_Icc] at hy
      exact hd_pos1 y ⟨hy.1.le, hy.2⟩
  have hanti12 : StrictAntiOn (quarticBranchParam C₃ C₄ γ) (Icc yFold₁ yFold₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc yFold₁ yFold₂) (hcont_φ.mono hIcc12_sub) fun y hy ↦ by
      rw [interior_Icc] at hy
      exact hd_neg12 y hy
  have hmono2 : StrictMonoOn (quarticBranchParam C₃ C₄ γ) (Ico yFold₂ 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico yFold₂ 1) (hcont_φ.mono hIco2_sub) fun y hy ↦ by
      rw [interior_Ico] at hy
      exact hd_pos2 y hy
  have hφ0 : quarticBranchParam C₃ C₄ γ 0 = γ := by simp
  have hγ_lt_F₁ : γ < quarticBranchParam C₃ C₄ γ yFold₁ := by
    simpa [hφ0] using hmono1 ⟨le_rfl, hyF₁_pos.le⟩ ⟨hyF₁_pos.le, le_rfl⟩ hyF₁_pos
  have hF₂_lt_F₁ : quarticBranchParam C₃ C₄ γ yFold₂ < quarticBranchParam C₃ C₄ γ yFold₁ :=
    hanti12 ⟨le_rfl, hyF₁_lt.le.trans hyF₂_gt.le⟩ ⟨hyF₁_lt.le.trans hyF₂_gt.le, le_rfl⟩
      (hyF₁_lt.trans hyF₂_gt)
  refine ⟨yFold₁, hyF₁_Ioo, yFold₂, hyF₂_Ioo, hyF₁_zero, hyF₂_zero, hd_zero_iff,
    hF₂_lt_F₁, hγ_lt_F₁, fun C₂ hC₂ ↦ ?_⟩
  have hγ_lt_C₂ : γ < C₂ := lt_of_le_of_lt (le_max_left _ _) hC₂.1
  have hF₂_lt_C₂ : quarticBranchParam C₃ C₄ γ yFold₂ < C₂ :=
    lt_of_le_of_lt (le_max_right _ _) hC₂.1
  have hC₂_lt_F₁ : C₂ < quarticBranchParam C₃ C₄ γ yFold₁ := hC₂.2
  obtain ⟨y₁, hy₁_Icc, hy₁_eq⟩ := intermediate_value_Icc hyF₁_pos.le
    (hcont_φ.mono hIcc1_sub) ⟨by rw [hφ0]; exact hγ_lt_C₂.le, hC₂_lt_F₁.le⟩
  have hy₁_pos : 0 < y₁ := lt_of_le_of_ne hy₁_Icc.1 fun h ↦ by
    rw [← h, hφ0] at hy₁_eq
    exact hγ_lt_C₂.ne hy₁_eq
  have hy₁_lt : y₁ < yFold₁ := lt_of_le_of_ne hy₁_Icc.2 fun h ↦ by
    rw [h] at hy₁_eq
    exact hC₂_lt_F₁.ne' hy₁_eq
  have hy₁_Ioo : y₁ ∈ Ioo 0 yFold₁ := ⟨hy₁_pos, hy₁_lt⟩
  obtain ⟨y₂, hy₂_Icc, hy₂_eq⟩ := intermediate_value_Icc' (hyF₁_lt.le.trans hyF₂_gt.le)
    (hcont_φ.mono hIcc12_sub) ⟨hF₂_lt_C₂.le, hC₂_lt_F₁.le⟩
  have hy₂_gt : yFold₁ < y₂ := lt_of_le_of_ne hy₂_Icc.1 fun h ↦ by
    rw [← h] at hy₂_eq
    exact hC₂_lt_F₁.ne' hy₂_eq
  have hy₂_lt : y₂ < yFold₂ := lt_of_le_of_ne hy₂_Icc.2 fun h ↦ by
    rw [h] at hy₂_eq
    exact hF₂_lt_C₂.ne hy₂_eq
  have hy₂_Ioo : y₂ ∈ Ioo yFold₁ yFold₂ := ⟨hy₂_gt, hy₂_lt⟩
  obtain ⟨b₂, hb₂_mem, hb₂_gt⟩ := exists_quarticBranchParam_gt C₂ C₃ C₄ γ yFold₂ hγ hyF₂_lt
  have hIcc_b₂_sub : Icc yFold₂ b₂ ⊆ Ico yFold₂ 1 :=
    fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb₂_mem.2⟩
  obtain ⟨y₃, hy₃_Icc, hy₃_eq⟩ := intermediate_value_Icc hb₂_mem.1.le
    ((hcont_φ.mono hIco2_sub).mono hIcc_b₂_sub) ⟨hF₂_lt_C₂.le, hb₂_gt.le⟩
  have hy₃_gt : yFold₂ < y₃ := lt_of_le_of_ne hy₃_Icc.1 fun h ↦ by
    rw [← h] at hy₃_eq
    exact hF₂_lt_C₂.ne hy₃_eq
  have hy₃_lt : y₃ < 1 := lt_of_le_of_lt hy₃_Icc.2 hb₂_mem.2
  have hy₃_Ioo : y₃ ∈ Ioo yFold₂ 1 := ⟨hy₃_gt, hy₃_lt⟩
  have hy₁_lt1 : y₁ < 1 := hy₁_lt.trans hyF₁_lt1
  have hy₂_pos : 0 < y₂ := hyF₁_pos.trans hy₂_gt
  have hy₂_lt1 : y₂ < 1 := hy₂_lt.trans hyF₂_lt
  have hy₃_pos : 0 < y₃ := hyF₂_pos.trans hy₃_gt
  refine ⟨y₁, hy₁_Ioo, y₂, hy₂_Ioo, y₃, hy₃_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy_Ico, hy_zero⟩ ↦ ?_, ?_⟩
    · rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y hy_Ico.2.ne).mp hy_zero with
        rfl | hy_eq
      · exact Or.inl rfl
      · rcases lt_trichotomy y yFold₁ with hlt1 | rfl | hgt1
        · exact Or.inr (Or.inl (hmono1.injOn ⟨hy_Ico.1, hlt1.le⟩ hy₁_Icc
            (hy_eq.symm.trans hy₁_eq.symm)))
        · exact absurd hy_eq.symm hC₂_lt_F₁.ne'
        · rcases lt_trichotomy y yFold₂ with hlt2 | rfl | hgt2
          · exact Or.inr (Or.inr (Or.inl (hanti12.injOn ⟨hgt1.le, hlt2.le⟩ hy₂_Icc
              (hy_eq.symm.trans hy₂_eq.symm))))
          · exact absurd hy_eq.symm hF₂_lt_C₂.ne
          · exact Or.inr (Or.inr (Or.inr (hmono2.injOn ⟨hgt2.le, hy_Ico.2⟩ ⟨hy₃_gt.le, hy₃_lt⟩
              (hy_eq.symm.trans hy₃_eq.symm))))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, zero_lt_one⟩, quarticField_zero C₂ C₃ C₄ γ⟩
      · exact ⟨⟨hy₁_pos.le, hy₁_lt1⟩,
          (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ _ hy₁_lt1.ne).mpr (Or.inr hy₁_eq.symm)⟩
      · exact ⟨⟨hy₂_pos.le, hy₂_lt1⟩,
          (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ _ hy₂_lt1.ne).mpr (Or.inr hy₂_eq.symm)⟩
      · exact ⟨⟨hy₃_pos.le, hy₃_lt⟩,
          (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ _ hy₃_lt.ne).mpr (Or.inr hy₃_eq.symm)⟩
  · simp only [deriv_quarticField]
    linarith
  · rw [← hy₁_eq, deriv_quarticField_along_branch C₃ C₄ γ y₁ hy₁_lt1.ne]
    have hd_y₁ : 0 < d y₁ := hd_pos1 y₁ ⟨hy₁_pos.le, hy₁_lt⟩
    have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁_lt1
    have hprod : 0 < y₁ * (1 - y₁) * d y₁ := mul_pos (mul_pos hy₁_pos h1y₁) hd_y₁
    linarith
  · rw [← hy₂_eq, deriv_quarticField_along_branch C₃ C₄ γ y₂ hy₂_lt1.ne]
    have hd_y₂ : d y₂ < 0 := hd_neg12 y₂ hy₂_Ioo
    have h1y₂ : 0 < 1 - y₂ := sub_pos.mpr hy₂_lt1
    have hprod : 0 < y₂ * (1 - y₂) * (-d y₂) := mul_pos (mul_pos hy₂_pos h1y₂) (neg_pos.mpr hd_y₂)
    linarith
  · rw [← hy₃_eq, deriv_quarticField_along_branch C₃ C₄ γ y₃ hy₃_lt.ne]
    have hd_y₃ : 0 < d y₃ := hd_pos2 y₃ hy₃_Ioo
    have h1y₃ : 0 < 1 - y₃ := sub_pos.mpr hy₃_lt
    have hprod : 0 < y₃ * (1 - y₃) * d y₃ := mul_pos (mul_pos hy₃_pos h1y₃) hd_y₃
    linarith

/-- Positive invariance of `[0, 1]` under `quarticField C₂ C₃ C₄ γ` whenever `0 ≤ γ`. -/
theorem quarticField_posInv (C₂ C₃ C₄ γ : ℝ) (hγ : 0 ≤ γ) :
    ODE.IsPositivelyInvariant (quarticField C₂ C₃ C₄ γ) (Icc 0 1) :=
  isPositivelyInvariant_Icc_of_locallyLipschitzOn
    ((contDiff_quarticField C₂ C₃ C₄ γ 1).contDiffOn.locallyLipschitzOn convex_univ)
    (by simp) (by simp [hγ])

private lemma quarticField_stable {C₂ C₃ C₄ γ y : ℝ} (h0 : quarticField C₂ C₃ C₄ γ y = 0)
    (hd : deriv (quarticField C₂ C₃ C₄ γ) y < 0) :
    ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) y :=
  scalar_isLocallyAsymptoticallyStable_of_hasDerivAt_neg h0
    (deriv_quarticField C₂ C₃ C₄ γ y ▸ hasDerivAt_quarticField C₂ C₃ C₄ γ y) hd

private lemma quarticField_unstable {C₂ C₃ C₄ γ y : ℝ} (h0 : quarticField C₂ C₃ C₄ γ y = 0)
    (hd : 0 < deriv (quarticField C₂ C₃ C₄ γ) y) :
    ¬ ODE.IsLyapunovStable (quarticField C₂ C₃ C₄ γ) y :=
  scalar_not_isLyapunovStable_of_hasDerivAt_pos h0 (contDiff_quarticField C₂ C₃ C₄ γ 1).contDiffAt
    (deriv_quarticField C₂ C₃ C₄ γ y ▸ hasDerivAt_quarticField C₂ C₃ C₄ γ y) hd

/-- ODE asymptotic stability and Lyapunov instability for all regimes of `quarticField`:
1. Backward bistability (`0 < γ < C₃`): for `C₂ ∈ (C₂(y_*), γ)`, `0` and `y₂` are locally
   asymptotically stable and `y₁` is not Lyapunov stable.
2. Forward monotone regime (`0 < γ`, `C₃ < γ`, `C₄ ≤ γ`): `0` is locally asymptotically stable for
   `C₂ < γ`, and for `C₂ > γ` the origin is not Lyapunov stable while the unique endemic state in
   `(0, 1)` is locally asymptotically stable.
3. Two-fold endemic bistability (`0 < γ`, `C₃ < γ < C₄`, `C₃ + 2 C₄ > 0`,
   `(C₃ + 2 C₄)^3 > 27 γ C₄^2`): for `C₂ ∈ (max γ (C₂(y_fold₂)), C₂(y_fold₁))`, `0` and `y₂` are
   not Lyapunov stable while both endemic states `y₁` and `y₃` are locally asymptotically stable. -/
theorem prop_three_simplices_ode_stability (C₃ C₄ γ : ℝ) (hγ : 0 < γ) :
    (γ < C₃ →
      ∃ yStar ∈ Ioo (0 : ℝ) 1,
        quarticBranchParam C₃ C₄ γ yStar < γ ∧
        ∀ C₂ ∈ Ioo (quarticBranchParam C₃ C₄ γ yStar) γ,
          ∃ y₁ ∈ Ioo 0 yStar, ∃ y₂ ∈ Ioo yStar 1,
            {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ C₃ C₄ γ y = 0} = {0, y₁, y₂} ∧
            ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) 0 ∧
            ¬ ODE.IsLyapunovStable (quarticField C₂ C₃ C₄ γ) y₁ ∧
            ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) y₂) ∧
    (C₃ < γ → C₄ ≤ γ →
      (∀ C₂ < γ, ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) 0) ∧
      (∀ C₂ > γ, ¬ ODE.IsLyapunovStable (quarticField C₂ C₃ C₄ γ) 0 ∧
        ∃! y ∈ Ioo (0 : ℝ) 1, quarticField C₂ C₃ C₄ γ y = 0 ∧
          ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) y)) ∧
    (C₃ < γ → γ < C₄ → C₃ + 2 * C₄ > 0 → (C₃ + 2 * C₄) ^ 3 > 27 * γ * C₄ ^ 2 →
      ∃ yFold₁ ∈ Ioo 0 (quarticInflectionPoint C₄ γ),
        ∃ yFold₂ ∈ Ioo (quarticInflectionPoint C₄ γ) 1,
          ∀ C₂ ∈ Ioo (max γ (quarticBranchParam C₃ C₄ γ yFold₂))
              (quarticBranchParam C₃ C₄ γ yFold₁),
            ∃ y₁ ∈ Ioo 0 yFold₁, ∃ y₂ ∈ Ioo yFold₁ yFold₂, ∃ y₃ ∈ Ioo yFold₂ 1,
              {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ C₃ C₄ γ y = 0} = {0, y₁, y₂, y₃} ∧
              ¬ ODE.IsLyapunovStable (quarticField C₂ C₃ C₄ γ) 0 ∧
              ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) y₁ ∧
              ¬ ODE.IsLyapunovStable (quarticField C₂ C₃ C₄ γ) y₂ ∧
              ODE.IsLocallyAsymptoticallyStable (quarticField C₂ C₃ C₄ γ) y₃) := by
  refine ⟨fun hC₃ ↦ ?_, fun hC₃ hC₄ ↦ ?_, fun hC₃ hC₄ hpos hcub ↦ ?_⟩
  · obtain ⟨yStar, hyStar, _, _, _, hlt, _, hbi⟩ := prop_three_simplices_backward C₃ C₄ γ hγ hC₃
    refine ⟨yStar, hyStar, hlt, fun C₂ hC₂ ↦ ?_⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, hset, hd0, hd1, hd2⟩ := hbi C₂ hC₂
    exact ⟨y₁, hy₁, y₂, hy₂, hset,
      quarticField_stable (quarticField_zero ..) hd0,
      quarticField_unstable ((Set.ext_iff.mp hset y₁).mpr (Or.inr (Or.inl rfl))).2 hd1,
      quarticField_stable ((Set.ext_iff.mp hset y₂).mpr (Or.inr (Or.inr rfl))).2 hd2⟩
  · obtain ⟨hd_pos, _, _, hd0_lt, hgt⟩ := prop_three_simplices_forward_monotone C₃ C₄ γ hγ hC₃ hC₄
    refine ⟨fun C₂ hC₂ ↦ quarticField_stable (quarticField_zero ..) (hd0_lt C₂ hC₂),
      fun C₂ hC₂ ↦ ?_⟩
    obtain ⟨hd0, y, ⟨hy_mem, hy_eq, hy_stab⟩, hy_uniq⟩ := hgt C₂ hC₂
    refine ⟨quarticField_unstable (quarticField_zero ..) hd0,
      y, ⟨hy_mem, hy_eq, quarticField_stable hy_eq hy_stab⟩, fun y' ⟨hy'_mem, hy'_eq, _⟩ ↦ ?_⟩
    refine hy_uniq y' ⟨hy'_mem, hy'_eq, ?_⟩
    rcases (quarticField_eq_zero_iff_of_ne_one C₂ C₃ C₄ γ y' hy'_mem.2.ne).mp hy'_eq with rfl | hb
    · exact absurd rfl hy'_mem.1.ne'
    · rw [hb, deriv_quarticField_along_branch C₃ C₄ γ y' hy'_mem.2.ne]
      linarith [mul_pos (mul_pos hy'_mem.1 (sub_pos.mpr hy'_mem.2))
        (hd_pos y' ⟨hy'_mem.1.le, hy'_mem.2⟩)]
  · obtain ⟨yF₁, hyF₁, yF₂, hyF₂, _, _, _, _, _, htri⟩ :=
      prop_three_simplices_two_folds_bistability C₃ C₄ γ hγ hC₃ hC₄ hpos hcub
    refine ⟨yF₁, hyF₁, yF₂, hyF₂, fun C₂ hC₂ ↦ ?_⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hset, hd0, hd1, hd2, hd3⟩ := htri C₂ hC₂
    exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hset,
      quarticField_unstable (quarticField_zero ..) hd0,
      quarticField_stable ((Set.ext_iff.mp hset y₁).mpr (Or.inr (Or.inl rfl))).2 hd1,
      quarticField_unstable ((Set.ext_iff.mp hset y₂).mpr (Or.inr (Or.inr (Or.inl rfl)))).2 hd2,
      quarticField_stable ((Set.ext_iff.mp hset y₃).mpr (Or.inr (Or.inr (Or.inr rfl)))).2 hd3⟩

/-! ### 4. Network Instantiations (Toroidal Lattices and 3D Cubic Lattice) -/

/-- Toroidal square lattice with diagonals (`d = 8, r = 12, q = 4`, `γ = 1`): for `1 / 12 < β` and
`δ < 1 / 4`, we have `C₃ = 12 * β > 1` and `C₄ = 4 * δ < 1`, placing the system in the backward
bifurcation regime with bistability between the disease-free state and an endemic steady state. -/
theorem diagonalSquareLattice_regime (β δ : ℝ)
    (hβ : (1 : ℝ) / 12 < β) (hδ : δ < (1 : ℝ) / 4) :
    let C₃ : ℝ := β * 12
    let C₄ : ℝ := δ * 4
    (1 : ℝ) < C₃ ∧ C₄ < (1 : ℝ) ∧
      ∃ yStar ∈ Ioo (0 : ℝ) 1,
        deriv (quarticBranchParam C₃ C₄ 1) yStar = 0 ∧
        quarticBranchParam C₃ C₄ 1 yStar < 1 ∧
        ∀ C₂ ∈ Ioo (quarticBranchParam C₃ C₄ 1 yStar) 1,
          ∃ y₁ ∈ Ioo 0 yStar, ∃ y₂ ∈ Ioo yStar 1,
            {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ C₃ C₄ 1 y = 0} = {0, y₁, y₂} ∧
            deriv (quarticField C₂ C₃ C₄ 1) 0 < 0 ∧
            0 < deriv (quarticField C₂ C₃ C₄ 1) y₁ ∧
            deriv (quarticField C₂ C₃ C₄ 1) y₂ < 0 := by
  intro C₃ C₄
  have hC₃ : (1 : ℝ) < C₃ := by dsimp only [C₃]; linarith
  have hC₄_lt : C₄ < (1 : ℝ) := by dsimp only [C₄]; linarith
  obtain ⟨yStar, hyStar_mem, hd_yStar, _, _, hval_lt, _, hbi⟩ :=
    prop_three_simplices_backward C₃ C₄ 1 zero_lt_one hC₃
  exact ⟨hC₃, hC₄_lt, yStar, hyStar_mem, hd_yStar, hval_lt, hbi⟩

/-- Toroidal triangular lattice (`d = 6, r = 6, q = 0`, `γ = 1`): for `β < 1 / 6`, we have
`C₃ = 6 * β < 1` and `C₄ = 0 < 1`, placing the system in the forward monotone regime with zero fold
points and no bistability. -/
theorem triangleLattice_regime (β : ℝ) (hβ : β < (1 : ℝ) / 6) :
    let C₃ : ℝ := β * 6
    let C₄ : ℝ := 0
    C₃ < (1 : ℝ) ∧ C₄ < (1 : ℝ) ∧
      (∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (quarticBranchParam C₃ C₄ 1) y) ∧
      (∀ C₂ ≤ (1 : ℝ), ∀ y ∈ Ioo (0 : ℝ) 1, quarticField C₂ C₃ C₄ 1 y ≠ 0) ∧
      (∀ C₂ > (1 : ℝ),
        0 < deriv (quarticField C₂ C₃ C₄ 1) 0 ∧
        ∃! y ∈ Ioo (0 : ℝ) 1,
          quarticField C₂ C₃ C₄ 1 y = 0 ∧ deriv (quarticField C₂ C₃ C₄ 1) y < 0) := by
  intro C₃ C₄
  have hC₃ : C₃ < (1 : ℝ) := by dsimp only [C₃]; linarith
  have hC₄_lt : C₄ < (1 : ℝ) := by dsimp only [C₄]; norm_num
  obtain ⟨hd_pos, _, hno, _, huniq⟩ :=
    prop_three_simplices_forward_monotone C₃ C₄ 1 zero_lt_one hC₃ hC₄_lt.le
  exact ⟨hC₃, hC₄_lt, hd_pos, hno, huniq⟩

/-- Three-dimensional cubic lattice with square 4-hyperedges (`d = 6, r = 0, q = 12`, `γ = 1`) for
`1 / 12 < δ < 1 / 4`: although `C₃ = 0 < 1 < C₄ = 12 * δ`, we have `C₄ < 3 < 27 / 8`, so
`C₂'(y_inf) > 0`, `C₂'(y) > 0` for all `y ∈ [0, 1)`, there are zero fold points, and for any `C₂`
there is at most one positive steady state in `(0, 1)`. -/
theorem cubicLattice_monotone_of_paper_range (δ : ℝ)
    (hδ₁ : (1 : ℝ) / 12 < δ) (hδ₂ : δ < (1 : ℝ) / 4) :
    let C₃ : ℝ := 0
    let C₄ : ℝ := δ * 12
    C₃ < (1 : ℝ) ∧ (1 : ℝ) < C₄ ∧ C₄ < 27 / 8 ∧
      (∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (quarticBranchParam C₃ C₄ 1) y) ∧
      StrictMonoOn (quarticBranchParam C₃ C₄ 1) (Ico 0 1) ∧
      (∀ C₂ : ℝ, ∀ y₁ ∈ Ioo (0 : ℝ) 1, ∀ y₂ ∈ Ioo (0 : ℝ) 1,
        quarticField C₂ C₃ C₄ 1 y₁ = 0 → quarticField C₂ C₃ C₄ 1 y₂ = 0 → y₁ = y₂) := by
  intro C₃ C₄
  have hC₃ : C₃ < (1 : ℝ) := by
    dsimp only [C₃]
    norm_num
  have hC₄_gt : (1 : ℝ) < C₄ := by
    dsimp only [C₄]
    linarith
  have hC₄_lt : C₄ < 27 / 8 := by
    dsimp only [C₄]
    linarith
  have hnot : ¬ (C₃ + 2 * C₄ > 0 ∧ (C₃ + 2 * C₄) ^ 3 > 27 * 1 * C₄ ^ 2) := by
    rintro ⟨_, hcub⟩
    have hcub' : 8 * C₄ ^ 3 > 27 * C₄ ^ 2 := by
      have hid : (C₃ + 2 * C₄) ^ 3 = 8 * C₄ ^ 3 := by
        dsimp only [C₃]
        ring
      linarith
    have hC₄_sq : 0 < C₄ ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  obtain ⟨_, _, hd_pos_ne, hmono, _, _, hatmost⟩ :=
    prop_three_simplices_four_body_monotone C₃ C₄ 1 zero_lt_one hC₃ hC₄_gt hnot
  set yInf : ℝ := quarticInflectionPoint C₄ 1
  have hyInf_mem := quarticInflectionPoint_mem_Ioo C₄ 1 zero_lt_one hC₄_gt
  have hd_inf_pos : 0 < deriv (quarticBranchParam C₃ C₄ 1) yInf := by
    rw [deriv_quarticBranchParam_inflection_eq C₃ C₄ 1 zero_lt_one hC₄_gt]
    set s : ℝ := 1 - yInf
    have hs_pos : 0 < s := sub_pos.mpr hyInf_mem.2
    have hs_cube : s ^ 3 = 1 / C₄ := one_sub_quarticInflectionPoint_cube C₄ 1 zero_lt_one hC₄_gt
    have h3s_cube : (3 * C₄ * s) ^ 3 = 27 * C₄ ^ 2 := by
      calc
        (3 * C₄ * s) ^ 3 = 27 * C₄ ^ 3 * s ^ 3 := by ring
        _ = 27 * C₄ ^ 3 * (1 / C₄) := by rw [hs_cube]
        _ = 27 * C₄ ^ 2 := by
          have hC₄_ne : C₄ ≠ 0 := by linarith
          field_simp
    have hpow : (C₃ + 2 * C₄) ^ 3 < (3 * C₄ * s) ^ 3 := by
      have hid : (C₃ + 2 * C₄) ^ 3 = 8 * C₄ ^ 3 := by
        dsimp only [C₃]
        ring
      have hC₄_sq : 0 < C₄ ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    have h3s_pos : 0 ≤ 3 * C₄ * s := by positivity
    have hlt' : C₃ + 2 * C₄ < 3 * C₄ * s := lt_of_pow_lt_pow_left₀ 3 h3s_pos hpow
    linarith
  refine ⟨hC₃, hC₄_gt, hC₄_lt, fun y hy ↦ ?_, hmono, hatmost⟩
  rcases eq_or_ne y yInf with rfl | hy_ne
  · exact hd_inf_pos
  · exact hd_pos_ne y ⟨hy, hy_ne⟩

/-- Sharp two-fold threshold for the 3D cubic lattice (`d = 6, r = 0, q = 12`, `γ = 1`):
for `1 / 12 < δ`, `C₂'(y_inf) < 0` (and hence two fold points exist) if and only if
`9 / 32 < δ`. -/
theorem cubicLattice_two_folds_iff (δ : ℝ) (hδ : (1 : ℝ) / 12 < δ) :
    let C₃ : ℝ := 0
    let C₄ : ℝ := δ * 12
    (1 : ℝ) < C₄ ∧
      (deriv (quarticBranchParam C₃ C₄ 1) (quarticInflectionPoint C₄ 1) < 0 ↔
        (9 : ℝ) / 32 < δ) := by
  intro C₃ C₄
  have hC₄_gt : (1 : ℝ) < C₄ := by
    dsimp only [C₄]
    linarith
  refine ⟨hC₄_gt, ?_⟩
  rw [deriv_quarticBranchParam_inflection_lt_zero_iff C₃ C₄ 1 zero_lt_one hC₄_gt]
  have hpos : C₃ + 2 * C₄ > 0 := by
    dsimp only [C₃, C₄]
    linarith
  have hcub_eq : (C₃ + 2 * C₄) ^ 3 - 27 * 1 * C₄ ^ 2 = 432 * δ ^ 2 * (32 * δ - 9) := by
    dsimp only [C₃, C₄]
    ring
  have hδ_sq : 0 < 432 * δ ^ 2 := by positivity
  constructor
  · intro hcub
    have hmul : 0 < 432 * δ ^ 2 * (32 * δ - 9) := by linarith
    have hsub : 0 < 32 * δ - 9 := (mul_pos_iff_of_pos_left hδ_sq).mp hmul
    linarith
  · intro hδ_gt
    have hsub : 0 < 32 * δ - 9 := by linarith
    have hmul : 0 < 432 * δ ^ 2 * (32 * δ - 9) := mul_pos hδ_sq hsub
    exact ⟨hpos, by linarith⟩

/-- Endemic bistability regime for the 3D cubic lattice (`d = 6, r = 0, q = 12`, `γ = 1`):
whenever `9 / 32 < δ` (for instance `δ = 1 / 3`), there exist two fold points
`0 < y_fold₁ < y_inf < y_fold₂ < 1` and three positive equilibria
`0 < y₁ < y_fold₁ < y₂ < y_fold₂ < y₃ < 1` for every
`C₂ ∈ (max 1 (C₂(y_fold₂)), C₂(y_fold₁))`, with `y₁` and `y₃` linearly stable. -/
theorem cubicLattice_bistable_regime (δ : ℝ) (hδ : (9 : ℝ) / 32 < δ) :
    let C₃ : ℝ := 0
    let C₄ : ℝ := δ * 12
    ∃ yFold₁ ∈ Ioo 0 (quarticInflectionPoint C₄ 1),
      ∃ yFold₂ ∈ Ioo (quarticInflectionPoint C₄ 1) 1,
        deriv (quarticBranchParam C₃ C₄ 1) yFold₁ = 0 ∧
        deriv (quarticBranchParam C₃ C₄ 1) yFold₂ = 0 ∧
        quarticBranchParam C₃ C₄ 1 yFold₂ < quarticBranchParam C₃ C₄ 1 yFold₁ ∧
        (1 : ℝ) < quarticBranchParam C₃ C₄ 1 yFold₁ ∧
        ∀ C₂ ∈ Ioo (max 1 (quarticBranchParam C₃ C₄ 1 yFold₂))
            (quarticBranchParam C₃ C₄ 1 yFold₁),
          ∃ y₁ ∈ Ioo 0 yFold₁, ∃ y₂ ∈ Ioo yFold₁ yFold₂, ∃ y₃ ∈ Ioo yFold₂ 1,
            {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ C₃ C₄ 1 y = 0} = {0, y₁, y₂, y₃} ∧
            0 < deriv (quarticField C₂ C₃ C₄ 1) 0 ∧
            deriv (quarticField C₂ C₃ C₄ 1) y₁ < 0 ∧
            0 < deriv (quarticField C₂ C₃ C₄ 1) y₂ ∧
            deriv (quarticField C₂ C₃ C₄ 1) y₃ < 0 := by
  intro C₃ C₄
  have hC₃ : C₃ < (1 : ℝ) := by
    dsimp only [C₃]
    norm_num
  have hC₄ : (1 : ℝ) < C₄ := by
    dsimp only [C₄]
    linarith
  have hpos : C₃ + 2 * C₄ > 0 := by
    dsimp only [C₃, C₄]
    linarith
  have hcub : (C₃ + 2 * C₄) ^ 3 > 27 * 1 * C₄ ^ 2 := by
    have hcub_eq : (C₃ + 2 * C₄) ^ 3 - 27 * 1 * C₄ ^ 2 = 432 * δ ^ 2 * (32 * δ - 9) := by
      dsimp only [C₃, C₄]
      ring
    have hδ_sq : 0 < 432 * δ ^ 2 := by positivity
    have hsub : 0 < 32 * δ - 9 := by linarith
    have hmul : 0 < 432 * δ ^ 2 * (32 * δ - 9) := mul_pos hδ_sq hsub
    linarith
  obtain ⟨yFold₁, hyF₁, yFold₂, hyF₂, hd1, hd2, _, hlt, hgt, htri⟩ :=
    prop_three_simplices_two_folds_bistability C₃ C₄ 1 zero_lt_one hC₃ hC₄ hpos hcub
  exact ⟨yFold₁, hyF₁, yFold₂, hyF₂, hd1, hd2, hlt, hgt, htri⟩

/-- Explicit counterexample at `δ = 1 / 6 ∈ (1 / 12, 1 / 4)` (`C₃ = 0 < 1 < C₄ = 2`) showing
that `C₃ < γ < C₄` alone does not produce fold points or endemic bistability. -/
theorem cubicLattice_paper_range_counterexample :
    (1 : ℝ) / 12 < (1 : ℝ) / 6 ∧ (1 : ℝ) / 6 < (1 : ℝ) / 4 ∧
      (∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (quarticBranchParam 0 2 1) y) ∧
      (∀ C₂ : ℝ, ∀ y₁ ∈ Ioo (0 : ℝ) 1, ∀ y₂ ∈ Ioo (0 : ℝ) 1,
        quarticField C₂ 0 2 1 y₁ = 0 → quarticField C₂ 0 2 1 y₂ = 0 → y₁ = y₂) := by
  obtain ⟨_, _, _, hd_pos, _, hatmost⟩ :=
    cubicLattice_monotone_of_paper_range (1 / 6) (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) / 6) * 12 = 2 := by norm_num
  rw [h2] at hd_pos hatmost
  exact ⟨by norm_num, by norm_num, hd_pos, hatmost⟩

/-- Explicit non-vacuous benchmark witness at `δ = 1 / 3 > 9 / 32` (`C₃ = 0, C₄ = 4, γ = 1`)
exhibiting two fold points and three positive equilibria with two linearly stable endemic
branches. -/
theorem cubicLattice_bistable_at_one_third :
    ∃ yFold₁ ∈ Ioo 0 (quarticInflectionPoint 4 1),
      ∃ yFold₂ ∈ Ioo (quarticInflectionPoint 4 1) 1,
        deriv (quarticBranchParam 0 4 1) yFold₁ = 0 ∧
        deriv (quarticBranchParam 0 4 1) yFold₂ = 0 ∧
        quarticBranchParam 0 4 1 yFold₂ < quarticBranchParam 0 4 1 yFold₁ ∧
        (1 : ℝ) < quarticBranchParam 0 4 1 yFold₁ ∧
        ∀ C₂ ∈ Ioo (max 1 (quarticBranchParam 0 4 1 yFold₂))
            (quarticBranchParam 0 4 1 yFold₁),
          ∃ y₁ ∈ Ioo 0 yFold₁, ∃ y₂ ∈ Ioo yFold₁ yFold₂, ∃ y₃ ∈ Ioo yFold₂ 1,
            {y ∈ Ico (0 : ℝ) 1 | quarticField C₂ 0 4 1 y = 0} = {0, y₁, y₂, y₃} ∧
            0 < deriv (quarticField C₂ 0 4 1) 0 ∧
            deriv (quarticField C₂ 0 4 1) y₁ < 0 ∧
            0 < deriv (quarticField C₂ 0 4 1) y₂ ∧
            deriv (quarticField C₂ 0 4 1) y₃ < 0 := by
  have h := cubicLattice_bistable_regime (1 / 3) (by norm_num)
  have h4 : ((1 : ℝ) / 3) * 12 = 4 := by norm_num
  simpa only [h4] using h

end Papers.arxiv_2410_15330

end

