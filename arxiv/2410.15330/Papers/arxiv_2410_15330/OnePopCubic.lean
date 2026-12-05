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
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2410_15330.ODEStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Population Complex Contagion up to Three-Body Interactions

Formalization in Lean under standard Lean axioms of the cubic mean-field SIS contagion model with
two- and three-body interactions:
$$\dot{y} = (C_2 - \gamma) y + (C_3 - C_2) y^2 - C_3 y^3,$$
covering its local transcritical bifurcation at $C_2 = \gamma$, global forward ($C_3 < \gamma$) and
backward/bistable ($C_3 > \gamma$) bifurcation branches with $[0,1]$ positive invariance and ODE
stability, supercritical pitchfork bifurcation under $y \mapsto -y$ symmetry when $C_2 = C_3$, and
ring-lattice / Model C bistability thresholds.

## Main declarations

- `cubicField`, `cubicField_def`, `cubicField_apply`, `cubicField_zero`, `cubicField_one`,
  `contDiff_cubicField`, `hasDerivAt_cubicField`, `deriv_cubicField`, `deriv_deriv_cubicField`:
  the cubic mean-field vector field and its smoothness and derivatives.
- `cubicBranchParam`, `cubicBranchParam_def`, `cubicBranchParam_apply`,
  `cubicField_eq_zero_iff_of_ne_one`, `hasDerivAt_cubicBranchParam`, `deriv_cubicBranchParam`,
  `hasDerivAt_deriv_cubicBranchParam`, `deriv_deriv_cubicBranchParam`,
  `deriv_cubicField_along_branch`: the nontrivial equilibrium branch $C_2(y) = \gamma/(1-y) - C_3 y$
  and stability-slope identity along the branch.
- `prop_two_simplices_transcritical`: transcritical bifurcation of the disease-free state $y = 0$
  at $C_2 = \gamma$ for $C_3 \neq \gamma$ with stability exchange.
- `prop_two_simplices_forward`, `prop_two_simplices_forward_ode_stability`: global forward
  bifurcation regime ($0 < \gamma$, $C_3 < \gamma$) with strictly increasing branch on $[0, 1)$ and
  ODE asymptotic stability / instability classification.
- `cubicFoldPoint`, `cubicFoldParam`, `prop_two_simplices_backward_bistability`,
  `prop_two_simplices_backward_global_regimes`: backward bifurcation and bistability regime
  ($0 < \gamma < C_3$), $[0,1]$ positive invariance, fold point $y_* = 1 - \sqrt{\gamma/C_3}$,
  fold parameter $C_{2,*} = 2\sqrt{\gamma C_3} - C_3 < \gamma$, and global 3-regime ODE stability
  across $C_2 < C_{2,*}$, $C_2 \in (C_{2,*}, \gamma)$, and $C_2 > \gamma$.
- `cubicField_odd_of_eq`, `prop_two_simplices_pitchfork_of_eq`: odd symmetry and supercritical
  pitchfork bifurcation at $C_3 = \gamma$ when $C_2 = C_3$.
- `ringLattice_paper_bistability_iff`, `ringLattice_clique_bistability_iff`,
  `modelC_two_simplices_bistability_iff`: algebraic equivalences and bistability classifications for
  ring lattices and Model C ($M = 2$).

## Source correspondence

Formalizes Section "Complex contagion up to three-body interactions" of Kiss, Bick, and Simon
(`arXiv:2410.15330v1`):
- Cubic vector field: `cubicField`, `cubicBranchParam`, `cubicField_eq_zero_iff_of_ne_one`.
- Transcritical bifurcation and forward/backward classification: `prop_two_simplices_transcritical`,
  `prop_two_simplices_forward`, `prop_two_simplices_forward_ode_stability`,
  `prop_two_simplices_backward_bistability`, `prop_two_simplices_backward_global_regimes`.
- Pitchfork symmetry remark: `cubicField_odd_of_eq`, `prop_two_simplices_pitchfork_of_eq`.
- Ring-lattice and Model C bistability thresholds: `ringLattice_paper_bistability_iff`,
  `ringLattice_clique_bistability_iff`, `modelC_two_simplices_bistability_iff`.

## Formalization Notes

- In `arXiv:2410.15330v1`, the displayed ring-lattice ODE prints `n(n+1)+1` instead of `n(n-1)+1`
  in the cubic coefficient, and the paper's triangle-per-node count `n(n-1)+1` differs from the
  exact 3-clique count `3 * n * (n - 1) / 2` (`ringLattice_paper_bistability_iff` vs.
  `ringLattice_clique_bistability_iff`).
- In Section 3.1, the Model C bistability condition `C₃ > γ` is printed as `μ / 2 < γ` instead
  of `μ / 2 > γ` (`modelC_two_simplices_bistability_iff`).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2410_15330

/-! ### 1. Cubic Mean-Field Vector Field and Equilibrium Branch -/

/-- The cubic mean-field vector field
`f(y) = (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 - C₃ * y ^ 3` for single-population SIS complex
contagion with pairwise parameter `C₂`, three-body parameter `C₃`, and recovery rate `γ`. -/
@[expose] def cubicField (C₂ C₃ γ y : ℝ) : ℝ :=
  (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 - C₃ * y ^ 3

/-- Definitional unfolding of `cubicField`. -/
theorem cubicField_def (C₂ C₃ γ y : ℝ) :
    cubicField C₂ C₃ γ y = (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 - C₃ * y ^ 3 := rfl

/-- Evaluation of `cubicField`. -/
@[simp, grind =]
theorem cubicField_apply (C₂ C₃ γ y : ℝ) :
    cubicField C₂ C₃ γ y = (C₂ - γ) * y + (C₃ - C₂) * y ^ 2 - C₃ * y ^ 3 := rfl

/-- The disease-free state `y = 0` is always an equilibrium of `cubicField`. -/
theorem cubicField_zero (C₂ C₃ γ : ℝ) : cubicField C₂ C₃ γ 0 = 0 := by simp

/-- Value of `cubicField` at full infection `y = 1`. -/
theorem cubicField_one (C₂ C₃ γ : ℝ) : cubicField C₂ C₃ γ 1 = -γ := by
  simp only [cubicField_apply]; ring

/-- Smoothness (`C^n`) of `cubicField C₂ C₃ γ` for every order `n`. -/
theorem contDiff_cubicField (C₂ C₃ γ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cubicField C₂ C₃ γ) := by
  unfold cubicField
  fun_prop

/-- Joint smoothness (`C^n`) of `(C₂, y) ↦ cubicField C₂ C₃ γ y`. -/
theorem contDiff_cubicField_prod (C₃ γ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ cubicField p.1 C₃ γ p.2) := by
  simp only [cubicField_apply]
  fun_prop

/-- Exact derivative `HasDerivAt` of `cubicField C₂ C₃ γ` at `y`. -/
theorem hasDerivAt_cubicField (C₂ C₃ γ y : ℝ) :
    HasDerivAt (cubicField C₂ C₃ γ)
      ((C₂ - γ) + 2 * (C₃ - C₂) * y - 3 * C₃ * y ^ 2) y := by
  have h := (((hasDerivAt_id y).const_mul (C₂ - γ)).fun_add
    ((hasDerivAt_pow 2 y).const_mul (C₃ - C₂))).fun_sub ((hasDerivAt_pow 3 y).const_mul C₃)
  refine h.congr_deriv ?_; norm_num; ring

/-- First spatial derivative of `cubicField C₂ C₃ γ` at `y`. -/
theorem deriv_cubicField (C₂ C₃ γ y : ℝ) :
    deriv (cubicField C₂ C₃ γ) y = (C₂ - γ) + 2 * (C₃ - C₂) * y - 3 * C₃ * y ^ 2 :=
  (hasDerivAt_cubicField C₂ C₃ γ y).deriv

/-- Second spatial derivative of `cubicField C₂ C₃ γ` at `y`. -/
theorem deriv_deriv_cubicField (C₂ C₃ γ y : ℝ) :
    deriv (deriv (cubicField C₂ C₃ γ)) y = 2 * (C₃ - C₂) - 6 * C₃ * y := by
  rw [show deriv (cubicField C₂ C₃ γ) =
      fun z ↦ (C₂ - γ) + 2 * (C₃ - C₂) * z - 3 * C₃ * z ^ 2 from
    funext (deriv_cubicField C₂ C₃ γ)]
  have h := ((hasDerivAt_const y (C₂ - γ)).fun_add
    ((hasDerivAt_id y).const_mul (2 * (C₃ - C₂)))).fun_sub ((hasDerivAt_pow 2 y).const_mul (3 * C₃))
  refine h.deriv.trans ?_; norm_num; ring

/-- Third spatial derivative of `cubicField C₂ C₃ γ` at `y`. -/
theorem iteratedDeriv_three_cubicField (C₂ C₃ γ y : ℝ) :
    iteratedDeriv 3 (cubicField C₂ C₃ γ) y = -6 * C₃ := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (deriv (cubicField C₂ C₃ γ)) = fun z ↦ 2 * (C₃ - C₂) - 6 * C₃ * z from
      funext (deriv_deriv_cubicField C₂ C₃ γ)]
  exact ((hasDerivAt_const y (2 * (C₃ - C₂))).fun_sub
    ((hasDerivAt_id y).const_mul (6 * C₃))).deriv.trans (by ring)

/-- Parameterization `C₂(y) = γ / (1 - y) - C₃ * y` of the nontrivial steady-state branch of
`cubicField C₂ C₃ γ y = 0` for `y ≠ 1`. -/
@[expose] noncomputable def cubicBranchParam (C₃ γ y : ℝ) : ℝ :=
  γ / (1 - y) - C₃ * y

/-- Definitional unfolding of `cubicBranchParam`. -/
theorem cubicBranchParam_def (C₃ γ y : ℝ) :
    cubicBranchParam C₃ γ y = γ / (1 - y) - C₃ * y := rfl

/-- Evaluation of `cubicBranchParam`. -/
@[simp, grind =]
theorem cubicBranchParam_apply (C₃ γ y : ℝ) :
    cubicBranchParam C₃ γ y = γ / (1 - y) - C₃ * y := rfl

/-- Characterization of the zero locus of `cubicField` away from `y = 1`:
`cubicField C₂ C₃ γ y = 0` if and only if `y = 0` or `C₂ = cubicBranchParam C₃ γ y`. -/
theorem cubicField_eq_zero_iff_of_ne_one (C₂ C₃ γ y : ℝ) (hy : y ≠ 1) :
    cubicField C₂ C₃ γ y = 0 ↔ y = 0 ∨ C₂ = cubicBranchParam C₃ γ y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hfac : cubicField C₂ C₃ γ y = y * ((1 - y) * (C₂ + C₃ * y) - γ) := by
    simp only [cubicField_apply]; ring
  rw [hfac, mul_eq_zero]
  refine or_congr_right ?_
  rw [sub_eq_zero, mul_comm, ← eq_div_iff h1y, cubicBranchParam_apply]
  constructor <;> intro h <;> linarith

/-- Exact derivative `HasDerivAt` of `cubicBranchParam C₃ γ` at `y ≠ 1`. -/
theorem hasDerivAt_cubicBranchParam (C₃ γ y : ℝ) (hy : y ≠ 1) :
    HasDerivAt (cubicBranchParam C₃ γ) (γ / (1 - y) ^ 2 - C₃) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := (hasDerivAt_id y).const_sub 1
  have hinv : HasDerivAt (fun z : ℝ ↦ (1 - z)⁻¹) (-(-1) / (1 - y) ^ 2) y := hsub.inv h1y
  have hdiv : HasDerivAt (fun z : ℝ ↦ γ / (1 - z)) (γ * (-(-1) / (1 - y) ^ 2)) y := by
    simpa only [div_eq_mul_inv] using hinv.const_mul γ
  refine (hdiv.fun_sub ((hasDerivAt_id y).const_mul C₃)).congr_deriv ?_; ring

/-- First derivative of `cubicBranchParam C₃ γ` at `y ≠ 1`. -/
theorem deriv_cubicBranchParam (C₃ γ y : ℝ) (hy : y ≠ 1) :
    deriv (cubicBranchParam C₃ γ) y = γ / (1 - y) ^ 2 - C₃ :=
  (hasDerivAt_cubicBranchParam C₃ γ y hy).deriv

/-- Exact second derivative `HasDerivAt` of `deriv (cubicBranchParam C₃ γ)` at `y ≠ 1`. -/
theorem hasDerivAt_deriv_cubicBranchParam (C₃ γ y : ℝ) (hy : y ≠ 1) :
    HasDerivAt (deriv (cubicBranchParam C₃ γ)) (2 * γ / (1 - y) ^ 3) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hsub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := (hasDerivAt_id y).const_sub 1
  have hsq : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ 2) ((2 : ℕ) * (1 - y) ^ (2 - 1) * (-1)) y :=
    hsub.pow 2
  have hinv : HasDerivAt (fun z : ℝ ↦ ((1 - z) ^ 2)⁻¹)
      (-((2 : ℕ) * (1 - y) ^ (2 - 1) * (-1)) / ((1 - y) ^ 2) ^ 2) y :=
    hsq.inv (pow_ne_zero 2 h1y)
  have hdiv : HasDerivAt (fun z : ℝ ↦ γ / (1 - z) ^ 2 - C₃)
      (γ * (-((2 : ℕ) * (1 - y) ^ (2 - 1) * (-1)) / ((1 - y) ^ 2) ^ 2)) y := by
    simpa only [div_eq_mul_inv] using (hinv.const_mul γ).sub_const C₃
  have hraw : HasDerivAt (fun z : ℝ ↦ γ / (1 - z) ^ 2 - C₃) (2 * γ / (1 - y) ^ 3) y := by
    refine hdiv.congr_deriv ?_; norm_num; field_simp
  exact hraw.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ deriv_cubicBranchParam C₃ γ z hz)

/-- Second derivative of `cubicBranchParam C₃ γ` at `y ≠ 1`. -/
theorem deriv_deriv_cubicBranchParam (C₃ γ y : ℝ) (hy : y ≠ 1) :
    deriv (deriv (cubicBranchParam C₃ γ)) y = 2 * γ / (1 - y) ^ 3 :=
  (hasDerivAt_deriv_cubicBranchParam C₃ γ y hy).deriv

/-- Along the nontrivial branch `C₂ = cubicBranchParam C₃ γ y` (`y ≠ 1`), the spatial derivative
of `cubicField` satisfies `deriv (cubicField C₂ C₃ γ) y = -y * (1 - y) * C₂'(y)`. -/
theorem deriv_cubicField_along_branch (C₃ γ y : ℝ) (hy : y ≠ 1) :
    deriv (cubicField (cubicBranchParam C₃ γ y) C₃ γ) y =
      -y * (1 - y) * deriv (cubicBranchParam C₃ γ) y := by
  rw [deriv_cubicField, deriv_cubicBranchParam C₃ γ y hy, cubicBranchParam_apply]
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  field_simp
  ring

/-! ### 2. Transcritical Bifurcation and Forward Regime -/

/-- For any `C₃ ≠ γ`, the cubic model `(C₂, y) ↦ cubicField C₂ C₃ γ y` undergoes a transcritical
bifurcation from the disease-free equilibrium `y = 0` at `C₂ = γ`, with a smooth secondary branch
`yBranch` satisfying `yBranch γ = 0`, `deriv yBranch γ = 1 / (γ - C₃)`, and strict stability
exchange between `0` and `yBranch μ` for `μ ≠ γ` near `γ`. -/
theorem prop_two_simplices_transcritical (C₃ γ : ℝ) (hC : C₃ ≠ γ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ cubicField p.1 C₃ γ p.2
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
          deriv (cubicField μ C₃ γ) 0 * deriv (cubicField μ C₃ γ) (yBranch μ) < 0) := by
  intro f
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) f univ :=
    (contDiff_cubicField_prod C₃ γ _).contDiffOn
  have hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ univ → f (μ, 0) = 0 :=
    fun μ _ ↦ cubicField_zero μ C₃ γ
  have hdu0 : deriv (fun u ↦ f (γ, u)) 0 = 0 := by
    change deriv (cubicField γ C₃ γ) 0 = 0
    simp [deriv_cubicField]
  have htrans_fn : (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) = fun μ ↦ μ - γ := by
    ext μ
    change deriv (cubicField μ C₃ γ) 0 = μ - γ
    simp [deriv_cubicField]
  have htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ = 1 := by
    rw [htrans_fn]
    exact ((hasDerivAt_id γ).sub_const γ).deriv
  have htrans_ne : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ ≠ 0 :=
    htrans ▸ one_ne_zero
  have huu : deriv (deriv (fun u ↦ f (γ, u))) 0 = 2 * (C₃ - γ) := by
    change deriv (deriv (cubicField γ C₃ γ)) 0 = 2 * (C₃ - γ)
    simp [deriv_deriv_cubicField]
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

private lemma continuousOn_cubicBranchParam_of_lt_one (C₃ γ : ℝ) {s : Set ℝ}
    (hs : ∀ y ∈ s, y < 1) : ContinuousOn (cubicBranchParam C₃ γ) s := by
  rw [show cubicBranchParam C₃ γ = fun y ↦ γ / (1 - y) - C₃ * y from rfl]
  refine ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun y hy ↦ ?_) (by fun_prop)
  exact sub_ne_zero.mpr (hs y hy).ne.symm

private lemma exists_cubicBranchParam_gt (C₂ C₃ γ y₀ : ℝ) (hγ : 0 < γ) (hy₀ : y₀ < 1) :
    ∃ b ∈ Ioo y₀ 1, C₂ < cubicBranchParam C₃ γ b := by
  have h1y₀ : 0 < 1 - y₀ := sub_pos.mpr hy₀
  set K : ℝ := max (max (C₂ + |C₃| + 1) (2 * γ / (1 - y₀))) (2 * γ)
  have hK1 : C₂ + |C₃| + 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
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
  rw [cubicBranchParam_apply, hdiv]
  have hCb : C₃ * b ≤ |C₃| := by
    calc
      C₃ * b ≤ |C₃| * b := mul_le_mul_of_nonneg_right (le_abs_self C₃) hb_nonneg
      _ ≤ |C₃| * 1 := mul_le_mul_of_nonneg_left hb_lt.le (abs_nonneg C₃)
      _ = |C₃| := mul_one _
  linarith

/-- Forward bifurcation regime (`0 < γ` and `C₃ < γ`):
1. `cubicBranchParam C₃ γ` has strictly positive derivative on `[0, 1)` (no fold point).
2. For `C₂ < γ`, there are no steady states in `(0, 1)` and `y = 0` is linearly stable.
3. For `C₂ > γ`, `y = 0` is linearly unstable and there is a unique steady state `y ∈ (0, 1)`,
   which is linearly stable (`deriv (cubicField C₂ C₃ γ) y < 0`). -/
theorem prop_two_simplices_forward (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : C₃ < γ) :
    (∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (cubicBranchParam C₃ γ) y) ∧
    (∀ C₂ < γ,
      (∀ y ∈ Ioo (0 : ℝ) 1, cubicField C₂ C₃ γ y ≠ 0) ∧
      deriv (cubicField C₂ C₃ γ) 0 < 0) ∧
    (∀ C₂ > γ,
      0 < deriv (cubicField C₂ C₃ γ) 0 ∧
      ∃! y ∈ Ioo (0 : ℝ) 1,
        cubicField C₂ C₃ γ y = 0 ∧ deriv (cubicField C₂ C₃ γ) y < 0) := by
  have hd_pos : ∀ y ∈ Ico (0 : ℝ) 1, 0 < deriv (cubicBranchParam C₃ γ) y := by
    intro y hy
    have h1y_pos : 0 < 1 - y := sub_pos.mpr hy.2
    have h1y_le : 1 - y ≤ 1 := sub_le_self 1 hy.1
    have hsq_pos : 0 < (1 - y) ^ 2 := sq_pos_of_pos h1y_pos
    have hsq_le : (1 - y) ^ 2 ≤ 1 := by nlinarith
    have hdiv_ge : γ ≤ γ / (1 - y) ^ 2 := (le_div_iff₀ hsq_pos).mpr (by nlinarith)
    rw [deriv_cubicBranchParam C₃ γ y hy.2.ne]
    linarith
  have hcont : ContinuousOn (cubicBranchParam C₃ γ) (Ico 0 1) :=
    continuousOn_cubicBranchParam_of_lt_one C₃ γ fun _ hy ↦ hy.2
  have hmono : StrictMonoOn (cubicBranchParam C₃ γ) (Ico 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun y hy ↦ by
      rw [interior_Ico] at hy
      exact hd_pos y ⟨hy.1.le, hy.2⟩
  have hφ0 : cubicBranchParam C₃ γ 0 = γ := by simp
  refine ⟨hd_pos, ?_, ?_⟩
  · intro C₂ hC₂
    refine ⟨fun y hy hzero ↦ ?_, ?_⟩
    · rcases (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y hy.2.ne).mp hzero with rfl | hC₂_eq
      · exact hy.1.ne' rfl
      · have hlt : cubicBranchParam C₃ γ 0 < cubicBranchParam C₃ γ y :=
          hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2⟩ hy.1
        linarith [hφ0, hC₂_eq]
    · simp only [deriv_cubicField]; linarith
  · intro C₂ hC₂
    refine ⟨by simp only [deriv_cubicField]; linarith, ?_⟩
    obtain ⟨b, hb_mem, hb_gt⟩ := exists_cubicBranchParam_gt C₂ C₃ γ 0 hγ zero_lt_one
    have hIcc_sub : Icc (0 : ℝ) b ⊆ Ico 0 1 := fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
    obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc hb_mem.1.le (hcont.mono hIcc_sub)
      ⟨show cubicBranchParam C₃ γ 0 ≤ C₂ by rw [hφ0]; exact hC₂.le, hb_gt.le⟩
    have hy_pos : 0 < y := lt_of_le_of_ne hy_Icc.1 fun h ↦ by
      rw [← h, hφ0] at hy_eq
      exact hC₂.ne hy_eq
    have hy_lt : y < 1 := lt_of_le_of_lt hy_Icc.2 hb_mem.2
    have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy_pos, hy_lt⟩
    have hy_zero : cubicField C₂ C₃ γ y = 0 :=
      (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y hy_lt.ne).mpr (Or.inr hy_eq.symm)
    have hy_stab : deriv (cubicField C₂ C₃ γ) y < 0 := by
      rw [← hy_eq, deriv_cubicField_along_branch C₃ γ y hy_lt.ne]
      have hd_y : 0 < deriv (cubicBranchParam C₃ γ) y := hd_pos y ⟨hy_pos.le, hy_lt⟩
      have h1y : 0 < 1 - y := sub_pos.mpr hy_lt
      have hprod : 0 < y * (1 - y) * deriv (cubicBranchParam C₃ γ) y :=
        mul_pos (mul_pos hy_pos h1y) hd_y
      linarith
    refine ⟨y, ⟨hy_Ioo, hy_zero, hy_stab⟩, fun y' ⟨hy'_Ioo, hy'_zero, _⟩ ↦ ?_⟩
    rcases (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y' hy'_Ioo.2.ne).mp hy'_zero with
      rfl | hy'_eq
    · exact absurd rfl hy'_Ioo.1.ne'
    · exact hmono.injOn ⟨hy'_Ioo.1.le, hy'_Ioo.2⟩ ⟨hy_pos.le, hy_lt⟩
        (hy'_eq.symm.trans hy_eq.symm)

private lemma cubicField_posInv (C₂ C₃ γ : ℝ) (hγ : 0 ≤ γ) :
    ODE.IsPositivelyInvariant (cubicField C₂ C₃ γ) (Icc 0 1) :=
  isPositivelyInvariant_Icc_of_locallyLipschitzOn
    ((contDiff_cubicField C₂ C₃ γ 1).contDiffOn.locallyLipschitzOn convex_univ)
    (by simp) (by simp [hγ])

private lemma cubicField_stable {C₂ C₃ γ y : ℝ} (h0 : cubicField C₂ C₃ γ y = 0)
    (hd : deriv (cubicField C₂ C₃ γ) y < 0) :
    ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) y :=
  scalar_isLocallyAsymptoticallyStable_of_hasDerivAt_neg h0
    (deriv_cubicField C₂ C₃ γ y ▸ hasDerivAt_cubicField C₂ C₃ γ y) hd

private lemma cubicField_unstable {C₂ C₃ γ y : ℝ} (h0 : cubicField C₂ C₃ γ y = 0)
    (hd : 0 < deriv (cubicField C₂ C₃ γ) y) :
    ¬ ODE.IsLyapunovStable (cubicField C₂ C₃ γ) y :=
  scalar_not_isLyapunovStable_of_hasDerivAt_pos h0 (contDiff_cubicField C₂ C₃ γ 1).contDiffAt
    (deriv_cubicField C₂ C₃ γ y ▸ hasDerivAt_cubicField C₂ C₃ γ y) hd

/-- Forward-regime ODE stability (`0 < γ` and `C₃ < γ`): `[0, 1]` is positively invariant, `y = 0`
is locally asymptotically stable for `C₂ < γ`, and for `C₂ > γ` the disease-free state `0` is not
Lyapunov stable while the unique endemic equilibrium `y ∈ (0, 1)` is locally asymptotically
stable. -/
theorem prop_two_simplices_forward_ode_stability (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : C₃ < γ) :
    (∀ C₂ : ℝ, ODE.IsPositivelyInvariant (cubicField C₂ C₃ γ) (Icc 0 1)) ∧
    (∀ C₂ < γ,
      (∀ y ∈ Ioo (0 : ℝ) 1, cubicField C₂ C₃ γ y ≠ 0) ∧
      ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) 0) ∧
    (∀ C₂ > γ,
      ¬ ODE.IsLyapunovStable (cubicField C₂ C₃ γ) 0 ∧
      ∃! y ∈ Ioo (0 : ℝ) 1,
        cubicField C₂ C₃ γ y = 0 ∧ ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) y) := by
  obtain ⟨hd_pos, hlt, hgt⟩ := prop_two_simplices_forward C₃ γ hγ hC₃
  refine ⟨fun C₂ ↦ cubicField_posInv C₂ C₃ γ hγ.le,
    fun C₂ hC₂ ↦ ⟨(hlt C₂ hC₂).1, cubicField_stable (cubicField_zero ..) (hlt C₂ hC₂).2⟩,
    fun C₂ hC₂ ↦ ?_⟩
  obtain ⟨hd0, y, ⟨hy_mem, hy_eq, hy_stab⟩, hy_uniq⟩ := hgt C₂ hC₂
  refine ⟨cubicField_unstable (cubicField_zero ..) hd0,
    y, ⟨hy_mem, hy_eq, cubicField_stable hy_eq hy_stab⟩, fun y' ⟨hy'_mem, hy'_eq, _⟩ ↦ ?_⟩
  refine hy_uniq y' ⟨hy'_mem, hy'_eq, ?_⟩
  rcases (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y' hy'_mem.2.ne).mp hy'_eq with rfl | hb
  · exact absurd rfl hy'_mem.1.ne'
  · rw [hb, deriv_cubicField_along_branch C₃ γ y' hy'_mem.2.ne]
    linarith [mul_pos (mul_pos hy'_mem.1 (sub_pos.mpr hy'_mem.2))
      (hd_pos y' ⟨hy'_mem.1.le, hy'_mem.2⟩)]

/-! ### 3. Backward Bifurcation and Bistability Regime -/

/-- Endemic fold-point infection level `y_* = 1 - sqrt(γ / C₃)` in the backward bifurcation
regime (`0 < γ < C₃`). -/
@[expose] noncomputable def cubicFoldPoint (C₃ γ : ℝ) : ℝ :=
  1 - Real.sqrt (γ / C₃)

/-- Definitional unfolding of `cubicFoldPoint`. -/
theorem cubicFoldPoint_def (C₃ γ : ℝ) :
    cubicFoldPoint C₃ γ = 1 - Real.sqrt (γ / C₃) := rfl

/-- Evaluation of `cubicFoldPoint`. -/
@[simp, grind =]
theorem cubicFoldPoint_apply (C₃ γ : ℝ) :
    cubicFoldPoint C₃ γ = 1 - Real.sqrt (γ / C₃) := rfl

/-- Saddle-node (fold) bifurcation parameter value `C_{2,*} = 2 * sqrt(γ * C₃) - C₃` in the
backward bifurcation regime (`0 < γ < C₃`). -/
@[expose] noncomputable def cubicFoldParam (C₃ γ : ℝ) : ℝ :=
  2 * Real.sqrt (γ * C₃) - C₃

/-- Definitional unfolding of `cubicFoldParam`. -/
theorem cubicFoldParam_def (C₃ γ : ℝ) :
    cubicFoldParam C₃ γ = 2 * Real.sqrt (γ * C₃) - C₃ := rfl

/-- Evaluation of `cubicFoldParam`. -/
@[simp, grind =]
theorem cubicFoldParam_apply (C₃ γ : ℝ) :
    cubicFoldParam C₃ γ = 2 * Real.sqrt (γ * C₃) - C₃ := rfl

/-- For `0 < γ < C₃`, the fold point `cubicFoldPoint C₃ γ` lies in `(0, 1)`. -/
theorem cubicFoldPoint_mem_Ioo (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    cubicFoldPoint C₃ γ ∈ Ioo 0 1 := by
  have hC₃_pos : 0 < C₃ := hγ.trans hC₃
  have hdiv_pos : 0 < γ / C₃ := div_pos hγ hC₃_pos
  have hdiv_lt : γ / C₃ < 1 := (div_lt_one hC₃_pos).mpr hC₃
  have hsqrt_pos : 0 < Real.sqrt (γ / C₃) := Real.sqrt_pos.mpr hdiv_pos
  have hsqrt_lt : Real.sqrt (γ / C₃) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hdiv_lt)
  refine ⟨?_, ?_⟩ <;> simp only [cubicFoldPoint_apply] <;> linarith

/-- At `y = cubicFoldPoint C₃ γ`, the branch derivative `deriv (cubicBranchParam C₃ γ)` vanishes. -/
theorem deriv_cubicBranchParam_cubicFoldPoint (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    deriv (cubicBranchParam C₃ γ) (cubicFoldPoint C₃ γ) = 0 := by
  have hmem := cubicFoldPoint_mem_Ioo C₃ γ hγ hC₃
  rw [deriv_cubicBranchParam C₃ γ _ hmem.2.ne, cubicFoldPoint_apply]
  have h1y : 1 - (1 - Real.sqrt (γ / C₃)) = Real.sqrt (γ / C₃) := by ring
  have hsq : Real.sqrt (γ / C₃) ^ 2 = γ / C₃ :=
    Real.sq_sqrt (div_nonneg hγ.le (hγ.trans hC₃).le)
  rw [h1y, hsq, div_div_cancel₀ hγ.ne', sub_self]

/-- At `y = cubicFoldPoint C₃ γ`, the branch curvature `deriv (deriv (cubicBranchParam C₃ γ))` is
strictly positive. -/
theorem deriv_deriv_cubicBranchParam_cubicFoldPoint (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    0 < deriv (deriv (cubicBranchParam C₃ γ)) (cubicFoldPoint C₃ γ) := by
  have hmem := cubicFoldPoint_mem_Ioo C₃ γ hγ hC₃
  rw [deriv_deriv_cubicBranchParam C₃ γ _ hmem.2.ne, cubicFoldPoint_apply]
  have h1y : 1 - (1 - Real.sqrt (γ / C₃)) = Real.sqrt (γ / C₃) := by ring
  have hsqrt_pos : 0 < Real.sqrt (γ / C₃) := Real.sqrt_pos.mpr (div_pos hγ (hγ.trans hC₃))
  rw [h1y]
  exact div_pos (by linarith) (pow_pos hsqrt_pos 3)

/-- Evaluating `cubicBranchParam C₃ γ` at `cubicFoldPoint C₃ γ` yields `cubicFoldParam C₃ γ`. -/
theorem cubicBranchParam_cubicFoldPoint (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    cubicBranchParam C₃ γ (cubicFoldPoint C₃ γ) = cubicFoldParam C₃ γ := by
  have hC₃_pos : 0 < C₃ := hγ.trans hC₃
  set s : ℝ := Real.sqrt (γ / C₃)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hγ hC₃_pos)
  have hs_sq : s ^ 2 = γ / C₃ := Real.sq_sqrt (div_nonneg hγ.le hC₃_pos.le)
  have hprod_sqrt : Real.sqrt (γ * C₃) = C₃ * s := by
    refine (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hγ.le hC₃_pos.le)
      (mul_nonneg hC₃_pos.le hs_pos.le)).mpr ?_
    calc
      γ * C₃ = C₃ ^ 2 * (γ / C₃) := by field_simp
      _ = C₃ ^ 2 * s ^ 2 := by rw [hs_sq]
      _ = (C₃ * s) * (C₃ * s) := by ring
  rw [cubicBranchParam_apply, cubicFoldPoint_apply, cubicFoldParam_apply, hprod_sqrt]
  change γ / (1 - (1 - s)) - C₃ * (1 - s) = 2 * (C₃ * s) - C₃
  have h1s : 1 - (1 - s) = s := by ring
  have hγ_eq : γ = C₃ * s * s := by
    calc
      γ = C₃ * (γ / C₃) := by field_simp
      _ = C₃ * s ^ 2 := by rw [hs_sq]
      _ = C₃ * s * s := by ring
  rw [h1s, hγ_eq, mul_div_cancel_right₀ _ hs_pos.ne']
  ring

/-- In the backward bifurcation regime `0 < γ < C₃`, the fold parameter satisfies
`cubicFoldParam C₃ γ < γ`. -/
theorem cubicFoldParam_lt (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    cubicFoldParam C₃ γ < γ := by
  have hC₃_pos : 0 < C₃ := hγ.trans hC₃
  have hlt : Real.sqrt γ < Real.sqrt C₃ := (Real.sqrt_lt_sqrt_iff hγ.le).mpr hC₃
  have hdiff_sq : 0 < (Real.sqrt C₃ - Real.sqrt γ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
  have hmul : Real.sqrt γ * Real.sqrt C₃ = Real.sqrt (γ * C₃) :=
    (Real.sqrt_mul hγ.le C₃).symm
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsqC₃ : Real.sqrt C₃ ^ 2 = C₃ := Real.sq_sqrt hC₃_pos.le
  simp only [cubicFoldParam_apply]
  nlinarith

private lemma cubicBranchParam_backward_mono (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    let yStar := cubicFoldPoint C₃ γ
    (∀ y ∈ Ioo 0 yStar, deriv (cubicBranchParam C₃ γ) y < 0) ∧
    (∀ y ∈ Ioo yStar 1, 0 < deriv (cubicBranchParam C₃ γ) y) ∧
    StrictAntiOn (cubicBranchParam C₃ γ) (Icc 0 yStar) ∧
    StrictMonoOn (cubicBranchParam C₃ γ) (Ico yStar 1) := by
  set yStar : ℝ := cubicFoldPoint C₃ γ
  have hyStar_mem := cubicFoldPoint_mem_Ioo C₃ γ hγ hC₃
  have hd_yStar := deriv_cubicBranchParam_cubicFoldPoint C₃ γ hγ hC₃
  have hC₃_eq : C₃ = γ / (1 - yStar) ^ 2 := by
    have h := deriv_cubicBranchParam C₃ γ yStar hyStar_mem.2.ne
    linarith
  have hd_neg : ∀ y ∈ Ioo 0 yStar, deriv (cubicBranchParam C₃ γ) y < 0 := by
    intro y hy
    have hy_lt1 : y < 1 := hy.2.trans hyStar_mem.2
    rw [deriv_cubicBranchParam C₃ γ y hy_lt1.ne, hC₃_eq]
    have h1yStar : 0 < 1 - yStar := sub_pos.mpr hyStar_mem.2
    have hsq_pos : 0 < (1 - yStar) ^ 2 := sq_pos_of_pos h1yStar
    have hsq_lt : (1 - yStar) ^ 2 < (1 - y) ^ 2 := by nlinarith [hy.2]
    exact sub_neg.mpr (div_lt_div_of_pos_left hγ hsq_pos hsq_lt)
  have hd_pos : ∀ y ∈ Ioo yStar 1, 0 < deriv (cubicBranchParam C₃ γ) y := by
    intro y hy
    rw [deriv_cubicBranchParam C₃ γ y hy.2.ne, hC₃_eq]
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have hsq_pos : 0 < (1 - y) ^ 2 := sq_pos_of_pos h1y
    have hsq_lt : (1 - y) ^ 2 < (1 - yStar) ^ 2 := by nlinarith [hy.1]
    exact sub_pos.mpr (div_lt_div_of_pos_left hγ hsq_pos hsq_lt)
  have hcontL : ContinuousOn (cubicBranchParam C₃ γ) (Icc 0 yStar) :=
    continuousOn_cubicBranchParam_of_lt_one C₃ γ fun _ hy ↦ lt_of_le_of_lt hy.2 hyStar_mem.2
  have hcontR : ContinuousOn (cubicBranchParam C₃ γ) (Ico yStar 1) :=
    continuousOn_cubicBranchParam_of_lt_one C₃ γ fun _ hy ↦ hy.2
  exact ⟨hd_neg, hd_pos,
    strictAntiOn_of_deriv_neg (convex_Icc 0 yStar) hcontL fun y hy ↦
      hd_neg y (interior_Icc (a := (0 : ℝ)) (b := yStar) ▸ hy),
    strictMonoOn_of_deriv_pos (convex_Ico yStar 1) hcontR fun y hy ↦
      hd_pos y (interior_Ico (a := yStar) (b := (1 : ℝ)) ▸ hy)⟩

/-- Backward bifurcation and bistability regime (`0 < γ < C₃`):
1. `cubicFoldPoint C₃ γ ∈ (0, 1)` is a nondegenerate local minimum (`C₂'(y_*) = 0 < C₂''(y_*)`)
   of `cubicBranchParam C₃ γ` with critical value `cubicFoldParam C₃ γ < γ`.
2. For every `C₂ ∈ (cubicFoldParam C₃ γ, γ)`, there exist `y₁ ∈ (0, cubicFoldPoint C₃ γ)` and
   `y₂ ∈ (cubicFoldPoint C₃ γ, 1)` such that `{0, y₁, y₂}` is the exact zero set of
   `cubicField C₂ C₃ γ` in `[0, 1)`, `y = 0` and `y₂` are linearly stable (`deriv < 0`), and
   `y₁` is linearly unstable (`deriv > 0`). -/
theorem prop_two_simplices_backward_bistability (C₃ γ : ℝ) (hγ : 0 < γ) (hC₃ : γ < C₃) :
    cubicFoldPoint C₃ γ ∈ Ioo 0 1 ∧
    deriv (cubicBranchParam C₃ γ) (cubicFoldPoint C₃ γ) = 0 ∧
    0 < deriv (deriv (cubicBranchParam C₃ γ)) (cubicFoldPoint C₃ γ) ∧
    cubicBranchParam C₃ γ (cubicFoldPoint C₃ γ) = cubicFoldParam C₃ γ ∧
    cubicFoldParam C₃ γ < γ ∧
    ∀ C₂ ∈ Ioo (cubicFoldParam C₃ γ) γ,
      ∃ y₁ ∈ Ioo 0 (cubicFoldPoint C₃ γ), ∃ y₂ ∈ Ioo (cubicFoldPoint C₃ γ) 1,
        {y ∈ Ico (0 : ℝ) 1 | cubicField C₂ C₃ γ y = 0} = {0, y₁, y₂} ∧
        deriv (cubicField C₂ C₃ γ) 0 < 0 ∧
        0 < deriv (cubicField C₂ C₃ γ) y₁ ∧
        deriv (cubicField C₂ C₃ γ) y₂ < 0 := by
  set yStar : ℝ := cubicFoldPoint C₃ γ
  have hyStar_mem := cubicFoldPoint_mem_Ioo C₃ γ hγ hC₃
  have hval_yStar := cubicBranchParam_cubicFoldPoint C₃ γ hγ hC₃
  obtain ⟨hd_neg, hd_pos, hantiL, hmonoR⟩ := cubicBranchParam_backward_mono C₃ γ hγ hC₃
  have hcontL : ContinuousOn (cubicBranchParam C₃ γ) (Icc 0 yStar) :=
    continuousOn_cubicBranchParam_of_lt_one C₃ γ fun _ hy ↦ lt_of_le_of_lt hy.2 hyStar_mem.2
  have hcontR : ContinuousOn (cubicBranchParam C₃ γ) (Ico yStar 1) :=
    continuousOn_cubicBranchParam_of_lt_one C₃ γ fun _ hy ↦ hy.2
  have hφ0 : cubicBranchParam C₃ γ 0 = γ := by simp
  refine ⟨hyStar_mem, deriv_cubicBranchParam_cubicFoldPoint C₃ γ hγ hC₃,
    deriv_deriv_cubicBranchParam_cubicFoldPoint C₃ γ hγ hC₃, hval_yStar,
    cubicFoldParam_lt C₃ γ hγ hC₃, fun C₂ hC₂ ↦ ?_⟩
  obtain ⟨y₁, hy₁_Icc, hy₁_eq⟩ := intermediate_value_Icc' hyStar_mem.1.le hcontL
    ⟨show cubicBranchParam C₃ γ yStar ≤ C₂ by rw [hval_yStar]; exact hC₂.1.le,
     show C₂ ≤ cubicBranchParam C₃ γ 0 by rw [hφ0]; exact hC₂.2.le⟩
  have hy₁_pos : 0 < y₁ := lt_of_le_of_ne hy₁_Icc.1 fun h ↦ by
    rw [← h, hφ0] at hy₁_eq; exact hC₂.2.ne hy₁_eq.symm
  have hy₁_lt : y₁ < yStar := lt_of_le_of_ne hy₁_Icc.2 fun h ↦ by
    rw [h, hval_yStar] at hy₁_eq; exact hC₂.1.ne' hy₁_eq.symm
  have hy₁_Ioo : y₁ ∈ Ioo 0 yStar := ⟨hy₁_pos, hy₁_lt⟩
  obtain ⟨b, hb_mem, hb_gt⟩ := exists_cubicBranchParam_gt C₂ C₃ γ yStar hγ hyStar_mem.2
  obtain ⟨y₂, hy₂_Icc, hy₂_eq⟩ := intermediate_value_Icc hb_mem.1.le
    (hcontR.mono fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩)
    ⟨show cubicBranchParam C₃ γ yStar ≤ C₂ by rw [hval_yStar]; exact hC₂.1.le, hb_gt.le⟩
  have hy₂_gt : yStar < y₂ := lt_of_le_of_ne hy₂_Icc.1 fun h ↦ by
    rw [← h, hval_yStar] at hy₂_eq; exact hC₂.1.ne' hy₂_eq.symm
  have hy₂_lt : y₂ < 1 := lt_of_le_of_lt hy₂_Icc.2 hb_mem.2
  have hy₂_Ioo : y₂ ∈ Ioo yStar 1 := ⟨hy₂_gt, hy₂_lt⟩
  have hy₁_lt1 : y₁ < 1 := hy₁_lt.trans hyStar_mem.2
  have hy₂_pos : 0 < y₂ := hyStar_mem.1.trans hy₂_gt
  refine ⟨y₁, hy₁_Ioo, y₂, hy₂_Ioo, ?_, ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy_Ico, hy_zero⟩ ↦ ?_, ?_⟩
    · rcases (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y hy_Ico.2.ne).mp hy_zero with
        rfl | hy_eq
      · exact Or.inl rfl
      · rcases lt_trichotomy y yStar with hlt | rfl | hgt
        · exact Or.inr (Or.inl (hantiL.injOn ⟨hy_Ico.1, hlt.le⟩ hy₁_Icc
            (hy_eq.symm.trans hy₁_eq.symm)))
        · exact absurd (hy_eq.trans hval_yStar) hC₂.1.ne'
        · exact Or.inr (Or.inr (hmonoR.injOn ⟨hgt.le, hy_Ico.2⟩ ⟨hy₂_gt.le, hy₂_lt⟩
            (hy_eq.symm.trans hy₂_eq.symm)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨le_rfl, zero_lt_one⟩, cubicField_zero C₂ C₃ γ⟩
      · exact ⟨⟨hy₁_pos.le, hy₁_lt1⟩,
          (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ _ hy₁_lt1.ne).mpr (Or.inr hy₁_eq.symm)⟩
      · exact ⟨⟨hy₂_pos.le, hy₂_lt⟩,
          (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ _ hy₂_lt.ne).mpr (Or.inr hy₂_eq.symm)⟩
  · simp only [deriv_cubicField]; linarith [hC₂.2]
  · rw [← hy₁_eq, deriv_cubicField_along_branch C₃ γ y₁ hy₁_lt1.ne]
    have hprod : 0 < y₁ * (1 - y₁) * (-deriv (cubicBranchParam C₃ γ) y₁) :=
      mul_pos (mul_pos hy₁_pos (sub_pos.mpr hy₁_lt1)) (neg_pos.mpr (hd_neg y₁ hy₁_Ioo))
    linarith
  · rw [← hy₂_eq, deriv_cubicField_along_branch C₃ γ y₂ hy₂_lt.ne]
    have hprod : 0 < y₂ * (1 - y₂) * deriv (cubicBranchParam C₃ γ) y₂ :=
      mul_pos (mul_pos hy₂_pos (sub_pos.mpr hy₂_lt)) (hd_pos y₂ hy₂_Ioo)
    linarith

/-- Global ODE regimes in the backward bifurcation case (`0 < γ < C₃`):
1. `[0, 1]` is positively invariant under `cubicField C₂ C₃ γ` whenever `0 ≤ γ`.
2. For `C₂ < cubicFoldParam C₃ γ`, `{0}` is the sole equilibrium in `[0, 1)` and is locally
   asymptotically stable.
3. For `C₂ ∈ (cubicFoldParam C₃ γ, γ)`, the three equilibria `{0, y₁, y₂}` satisfy `0` and `y₂`
   locally asymptotically stable and `y₁` not Lyapunov stable.
4. For `γ < C₂`, `0` is not Lyapunov stable and there is a unique endemic equilibrium
   `y ∈ (0, 1)`, which lies in `(cubicFoldPoint C₃ γ, 1)` and is locally asymptotically stable. -/
theorem prop_two_simplices_backward_global_regimes :
    (∀ C₂ C₃ γ : ℝ, 0 ≤ γ → ODE.IsPositivelyInvariant (cubicField C₂ C₃ γ) (Icc 0 1)) ∧
    (∀ C₃ γ : ℝ, 0 < γ → γ < C₃ →
      (∀ C₂ < cubicFoldParam C₃ γ,
        {y ∈ Ico (0 : ℝ) 1 | cubicField C₂ C₃ γ y = 0} = {0} ∧
        ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) 0) ∧
      (∀ C₂ ∈ Ioo (cubicFoldParam C₃ γ) γ,
        ∃ y₁ ∈ Ioo 0 (cubicFoldPoint C₃ γ), ∃ y₂ ∈ Ioo (cubicFoldPoint C₃ γ) 1,
          {y ∈ Ico (0 : ℝ) 1 | cubicField C₂ C₃ γ y = 0} = {0, y₁, y₂} ∧
          ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) 0 ∧
          ¬ ODE.IsLyapunovStable (cubicField C₂ C₃ γ) y₁ ∧
          ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) y₂) ∧
      (∀ C₂ > γ,
        ¬ ODE.IsLyapunovStable (cubicField C₂ C₃ γ) 0 ∧
        ∃! y ∈ Ioo (0 : ℝ) 1, cubicField C₂ C₃ γ y = 0 ∧
          ODE.IsLocallyAsymptoticallyStable (cubicField C₂ C₃ γ) y)) := by
  refine ⟨cubicField_posInv, fun C₃ γ hγ hC₃ ↦ ?_⟩
  set yStar : ℝ := cubicFoldPoint C₃ γ
  have hyStar_mem := cubicFoldPoint_mem_Ioo C₃ γ hγ hC₃
  have hval_yStar := cubicBranchParam_cubicFoldPoint C₃ γ hγ hC₃
  have hcStar_lt := cubicFoldParam_lt C₃ γ hγ hC₃
  obtain ⟨-, hd_pos, hantiL, hmonoR⟩ := cubicBranchParam_backward_mono C₃ γ hγ hC₃
  have hbi := prop_two_simplices_backward_bistability C₃ γ hγ hC₃
  refine ⟨fun C₂ hC₂ ↦ ⟨?_, ?_⟩, fun C₂ hC₂ ↦ ?_, fun C₂ hC₂ ↦ ?_⟩
  · ext y
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hy_Ico, hy_zero⟩ ↦ ?_, fun hy ↦ by subst hy; exact ⟨⟨le_rfl, zero_lt_one⟩,
      cubicField_zero ..⟩⟩
    rcases (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y hy_Ico.2.ne).mp hy_zero with rfl | hy_eq
    · rfl
    · have hmin : cubicFoldParam C₃ γ ≤ cubicBranchParam C₃ γ y := by
        rcases le_or_gt y yStar with hle | hgt
        · rw [← hval_yStar]
          exact hantiL.antitoneOn ⟨hy_Ico.1, hle⟩ ⟨hyStar_mem.1.le, le_rfl⟩ hle
        · rw [← hval_yStar]
          exact hmonoR.monotoneOn ⟨le_rfl, hyStar_mem.2⟩ ⟨hgt.le, hy_Ico.2⟩ hgt.le
      linarith
  · exact cubicField_stable (cubicField_zero ..) (by rw [deriv_cubicField]; linarith)
  · obtain ⟨y₁, hy₁_mem, y₂, hy₂_mem, hset, hd0, hd1, hd2⟩ := hbi.2.2.2.2.2 C₂ hC₂
    exact ⟨y₁, hy₁_mem, y₂, hy₂_mem, hset,
      cubicField_stable (cubicField_zero ..) hd0,
      cubicField_unstable ((Set.ext_iff.mp hset y₁).mpr (Or.inr (Or.inl rfl))).2 hd1,
      cubicField_stable ((Set.ext_iff.mp hset y₂).mpr (Or.inr (Or.inr rfl))).2 hd2⟩
  · refine ⟨cubicField_unstable (cubicField_zero ..) (by rw [deriv_cubicField]; linarith), ?_⟩
    have hcontR : ContinuousOn (cubicBranchParam C₃ γ) (Ico yStar 1) :=
      continuousOn_cubicBranchParam_of_lt_one C₃ γ fun _ hy ↦ hy.2
    obtain ⟨b, hb_mem, hb_gt⟩ := exists_cubicBranchParam_gt C₂ C₃ γ yStar hγ hyStar_mem.2
    obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc hb_mem.1.le
      (hcontR.mono fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩)
      ⟨show cubicBranchParam C₃ γ yStar ≤ C₂ by rw [hval_yStar]; linarith, hb_gt.le⟩
    have hy_gt : yStar < y := lt_of_le_of_ne hy_Icc.1 fun h ↦ by
      rw [← h, hval_yStar] at hy_eq; linarith
    have hy_lt : y < 1 := lt_of_le_of_lt hy_Icc.2 hb_mem.2
    have hy_pos : 0 < y := hyStar_mem.1.trans hy_gt
    have hy_zero : cubicField C₂ C₃ γ y = 0 :=
      (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y hy_lt.ne).mpr (Or.inr hy_eq.symm)
    have hy_deriv : deriv (cubicField C₂ C₃ γ) y < 0 := by
      rw [← hy_eq, deriv_cubicField_along_branch C₃ γ y hy_lt.ne]
      have hprod : 0 < y * (1 - y) * deriv (cubicBranchParam C₃ γ) y :=
        mul_pos (mul_pos hy_pos (sub_pos.mpr hy_lt)) (hd_pos y ⟨hy_gt, hy_lt⟩)
      linarith
    refine ⟨y, ⟨⟨hy_pos, hy_lt⟩, hy_zero, cubicField_stable hy_zero hy_deriv⟩,
      fun y' ⟨hy'_mem, hy'_zero, _⟩ ↦ ?_⟩
    rcases (cubicField_eq_zero_iff_of_ne_one C₂ C₃ γ y' hy'_mem.2.ne).mp hy'_zero with
      rfl | hy'_eq
    · exact absurd rfl hy'_mem.1.ne'
    · rcases le_or_gt y' yStar with hle | hgt
      · have hle0 : cubicBranchParam C₃ γ y' ≤ cubicBranchParam C₃ γ 0 :=
          hantiL.antitoneOn ⟨le_rfl, hyStar_mem.1.le⟩ ⟨hy'_mem.1.le, hle⟩ hy'_mem.1.le
        have hφ0 : cubicBranchParam C₃ γ 0 = γ := by simp
        linarith
      · exact hmonoR.injOn ⟨hgt.le, hy'_mem.2⟩ ⟨hy_gt.le, hy_lt⟩ (hy'_eq.symm.trans hy_eq.symm)

/-! ### 4. Pitchfork Symmetry Remark and Ring-Lattice Bistability Thresholds -/

/-- When `C₂ = C₃`, the quadratic term of `cubicField` vanishes and `y ↦ cubicField C₃ C₃ γ y`
is an odd function. -/
theorem cubicField_odd_of_eq (C₃ γ y : ℝ) :
    cubicField C₃ C₃ γ (-y) = -cubicField C₃ C₃ γ y := by
  simp only [cubicField_apply]
  ring

/-- When `C₂ = C₃` and `0 < γ`, the symmetric family `(C₃, y) ↦ cubicField C₃ C₃ γ y` undergoes
a supercritical pitchfork bifurcation at `C₃ = γ`. -/
theorem prop_two_simplices_pitchfork_of_eq (γ : ℝ) (hγ : 0 < γ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ cubicField p.1 p.1 γ p.2
    Bifurcation.IsBifurcationPoint f γ ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ μCurve : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) μCurve (Ioo (-ε) ε) ∧
        μCurve 0 = γ ∧
        deriv μCurve 0 = 0 ∧
        deriv (deriv μCurve) 0 = 2 * γ ∧
        (∀ u ∈ Ioo (-ε) ε, u ≠ 0 → γ < μCurve u) ∧
        (∀ μ ∈ Ioc (γ - η) γ, {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0}) ∧
        (∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo γ (γ + η₀), ∃ u₁ ∈ Ioo (-ε) 0, ∃ u₂ ∈ Ioo 0 ε,
          u₁ = -u₂ ∧ {u ∈ Ioo (-ε) ε | f (μ, u) = 0} = {0, u₁, u₂}) := by
  intro f
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) f univ :=
    (by simp only [f, cubicField_apply]; fun_prop : ContDiff ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) f).contDiffOn
  have hf0 : ∀ μ, (μ, (0 : ℝ)) ∈ univ → f (μ, 0) = 0 := fun μ _ ↦ cubicField_zero μ μ γ
  have hdu0 : deriv (fun u ↦ f (γ, u)) 0 = 0 := by
    change deriv (cubicField γ γ γ) 0 = 0; simp [deriv_cubicField]
  have htrans_fn : (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) = fun μ ↦ μ - γ := by
    ext μ; change deriv (cubicField μ μ γ) 0 = μ - γ; simp [deriv_cubicField]
  have htrans : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ = 1 := by
    rw [htrans_fn]; exact ((hasDerivAt_id γ).sub_const γ).deriv
  have htrans_ne : deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ ≠ 0 := htrans ▸ one_ne_zero
  have huu0 : deriv (deriv (fun u ↦ f (γ, u))) 0 = 0 := by
    change deriv (deriv (cubicField γ γ γ)) 0 = 0; simp [deriv_deriv_cubicField]
  have huuu : iteratedDeriv 3 (fun u ↦ f (γ, u)) 0 = -6 * γ :=
    iteratedDeriv_three_cubicField γ γ γ 0
  have hpitch_eq : -iteratedDeriv 3 (fun u ↦ f (γ, u)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ) = 2 * γ := by
    rw [huuu, htrans]; ring
  have hpitch : 0 < -iteratedDeriv 3 (fun u ↦ f (γ, u)) 0 /
      (3 * deriv (fun μ ↦ deriv (fun u ↦ f (μ, u)) 0) γ) := by
    rw [hpitch_eq]; linarith
  refine ⟨Bifurcation.isBifurcationPoint_of_dividedSlope isOpen_univ (mem_univ _)
    (by decide) hf hf0 hdu0 htrans_ne, ?_⟩
  obtain ⟨ε, hε, η, hη, -, μCurve, hμC, hμC0, hd1, hd2, -, hgt, htriv, ⟨η₀, hη₀, htwo⟩⟩ :=
    Bifurcation.exists_pitchfork_supercritical isOpen_univ (mem_univ _) (by decide) hf hf0
      hdu0 htrans_ne huu0 hpitch
  rw [hpitch_eq] at hd2
  refine ⟨ε, hε, η, hη, μCurve, hμC, hμC0, hd1, hd2, hgt, htriv, ⟨η₀, hη₀, fun μ hμ ↦ ?_⟩⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hset⟩ := htwo μ hμ
  have hodd : ∀ u ∈ Ioo (-ε) ε, f (μ, -u) = -f (μ, u) := fun u _ ↦ cubicField_odd_of_eq μ γ u
  exact ⟨u₁, hu₁, u₂, hu₂, Bifurcation.pitchfork_roots_neg_eq_of_odd hodd hset, hset⟩

/-- Algebraic equivalence for the cubic threshold `β * (n * (n - 1) + 1) > γ`: for `0 < β`,
`β * (n * (n - 1) + 1) > γ` holds if and only if `n * (n - 1) > (γ - β) / β`. -/
theorem ringLattice_paper_bistability_iff (β γ : ℝ) (n : ℕ) (hβ : 0 < β) :
    β * ((n : ℝ) * ((n : ℝ) - 1) + 1) > γ ↔ (n : ℝ) * ((n : ℝ) - 1) > (γ - β) / β := by
  have h1 : β * ((n : ℝ) * ((n : ℝ) - 1) + 1) > γ ↔
      β * ((n : ℝ) * ((n : ℝ) - 1)) > γ - β := by constructor <;> intro h <;> linarith
  rw [h1, gt_iff_lt, gt_iff_lt, div_lt_iff₀' hβ]

/-- Algebraic equivalence for the exact 3-clique cubic threshold `β * ((3 / 2) * n * (n - 1)) > γ`:
for `0 < β`, `β * ((3 / 2) * n * (n - 1)) > γ` holds if and only if
`n * (n - 1) > (2 * γ) / (3 * β)`. -/
theorem ringLattice_clique_bistability_iff (β γ : ℝ) (n : ℕ) (hβ : 0 < β) :
    β * ((3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) > γ ↔
      (n : ℝ) * ((n : ℝ) - 1) > (2 * γ) / (3 * β) := by
  have h3β : 0 < 3 * β := by linarith
  have h1 : β * ((3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) > γ ↔
      (3 * β) * ((n : ℝ) * ((n : ℝ) - 1)) > 2 * γ := by constructor <;> intro h <;> linarith
  rw [h1, gt_iff_lt, gt_iff_lt, div_lt_iff₀' h3β]

/-- Bistability equivalence and subthreshold non-bistability for the factorial-normalized cubic
vector field `-γ * y + s₁ * (1 - y) * y + (s₂ / 2) * (1 - y) * y ^ 2`:
1. The vector field coincides with `cubicField s₁ (s₂ / 2) γ`.
2. `s₂ / 2 > γ` holds if and only if `s₂ > 2 * γ`.
3. When `0 < γ < s₂ / 2`, the system exhibits backward bifurcation and bistability for
   `C₂ ∈ (cubicFoldParam (s₂ / 2) γ, γ)`.
4. At `s₂ = 1`, `γ = 1` (`s₂ / 2 = 1 / 2 < 1`), no positive steady state exists in `(0, 1)` for
   any `C₂ < 1`. -/
theorem modelC_two_simplices_bistability_iff (s₁ s₂ γ : ℝ) :
    (∀ y : ℝ, -γ * y + s₁ * (1 - y) * y + (s₂ / 2) * (1 - y) * y ^ 2 =
      cubicField s₁ (s₂ / 2) γ y) ∧
    (s₂ / 2 > γ ↔ s₂ > 2 * γ) ∧
    (0 < γ → γ < s₂ / 2 →
      cubicFoldParam (s₂ / 2) γ < γ ∧
      ∀ C₂ ∈ Ioo (cubicFoldParam (s₂ / 2) γ) γ,
        ∃ y₁ ∈ Ioo 0 (cubicFoldPoint (s₂ / 2) γ),
        ∃ y₂ ∈ Ioo (cubicFoldPoint (s₂ / 2) γ) 1,
          {y ∈ Ico (0 : ℝ) 1 | cubicField C₂ (s₂ / 2) γ y = 0} = {0, y₁, y₂} ∧
          ODE.IsLocallyAsymptoticallyStable (cubicField C₂ (s₂ / 2) γ) 0 ∧
          ¬ ODE.IsLyapunovStable (cubicField C₂ (s₂ / 2) γ) y₁ ∧
          ODE.IsLocallyAsymptoticallyStable (cubicField C₂ (s₂ / 2) γ) y₂) ∧
    ((1 : ℝ) / 2 < 1 ∧
      ∀ C₂ < (1 : ℝ), ∀ y ∈ Ioo (0 : ℝ) 1, cubicField C₂ ((1 : ℝ) / 2) 1 y ≠ 0) := by
  refine ⟨fun y ↦ by simp only [cubicField_apply]; ring,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    fun hγ hs₂ ↦ ⟨cubicFoldParam_lt (s₂ / 2) γ hγ hs₂,
      (prop_two_simplices_backward_global_regimes.2 (s₂ / 2) γ hγ hs₂).2.1⟩,
    by norm_num,
    fun C₂ hC₂ ↦
      ((prop_two_simplices_forward ((1 : ℝ) / 2) 1 zero_lt_one (by norm_num)).2.1 C₂ hC₂).1⟩

end Papers.arxiv_2410_15330

end
