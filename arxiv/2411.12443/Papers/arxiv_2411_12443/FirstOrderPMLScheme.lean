module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12443.FirstOrderPML

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# First-Order PML Explicit Finite-Difference Scheme (`arXiv:2411.12443`)

Formalization of the explicit finite-difference discretization for the first-order perfectly
matched layer (PML) system from Section 3.1 (`\label{FDM1-1order}`–`\label{FDM2-1order}`,
lines 289–302) of `main.tex` (`arXiv:2411.12443`):

1. **Explicit updates**: `pml1VxStep` (eq. (290)), `pml1VyStep` (eq. (291)), `pml1PsiStep`
   (eqs. (295)–(296)), and `pml1UStep` (eqs. (300)–(301)), together with definitional unfolding
   lemmas.
2. **Undamped interior reduction**: `pml1_zero_damping_reduction` showing that when `λ_x = λ_y = 0`
   and `ψ = 0`, the scheme reduces to the standard staggered forward-difference acoustic scheme.
3. **Quantitative `O(τ + h)` local truncation consistency**: `pml1VxStep_truncation_bound`,
   `pml1VyStep_truncation_bound`, `pml1PsiStep_truncation_bound`, and
   `pml1UStep_truncation_bound` on smooth solutions of `IsFirstOrderPML`.

## Main declarations

* `Papers.arxiv_2411_12443.pml1VxStep`,
  `Papers.arxiv_2411_12443.pml1VyStep`,
  `Papers.arxiv_2411_12443.pml1PsiStep`,
  `Papers.arxiv_2411_12443.pml1UStep`,
  `Papers.arxiv_2411_12443.pml1VxStep_def`,
  `Papers.arxiv_2411_12443.pml1VyStep_def`,
  `Papers.arxiv_2411_12443.pml1PsiStep_def`,
  `Papers.arxiv_2411_12443.pml1UStep_def`,
  `Papers.arxiv_2411_12443.pml1_zero_damping_reduction`.
* `Papers.arxiv_2411_12443.pml1VxStep_truncation_bound`,
  `Papers.arxiv_2411_12443.pml1VyStep_truncation_bound`,
  `Papers.arxiv_2411_12443.pml1PsiStep_truncation_bound`,
  `Papers.arxiv_2411_12443.pml1UStep_truncation_bound`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 3.1
  (`\label{FDM1-1order}`–`\label{FDM2-1order}`, lines 289–302):
  `pml1VxStep`, `pml1VyStep`, `pml1PsiStep`, `pml1UStep`, `pml1_zero_damping_reduction`,
  `pml1VxStep_truncation_bound`, `pml1VyStep_truncation_bound`, `pml1PsiStep_truncation_bound`,
  `pml1UStep_truncation_bound`.

## Formalization Notes

None. (Note: on line 301, the auxiliary variable in the `u^{t+1}` update is printed as
`\phi_{i,j}^{t+1}` rather than `\psi_{i,j}^{t+1}`; `pml1UStep` takes the auxiliary grid field
`psiNext` matching eq. (295) and `\label{1orderpml}`.)
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open Filter InnerProductSpace MeasureTheory Real Set
open scoped Gradient Laplacian Topology

noncomputable section

section FirstOrderFDM

/-- Explicit forward-Euler / forward-difference `v_x` update from `\label{FDM1-1order}`
(eq. (290)). -/
def pml1VxStep (ρ h τ : ℝ) (lamX : ℝ → ℝ) (xGrid : ℤ → ℝ) (u vx : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  vx (i, j) + τ * (-lamX (xGrid i) * vx (i, j) + (u (i + 1, j) - u (i, j)) / (ρ * h))

/-- Explicit forward-Euler / forward-difference `v_y` update from `\label{FDM2-1order}`
(eq. (291)). -/
def pml1VyStep (ρ h τ : ℝ) (lamY : ℝ → ℝ) (yGrid : ℤ → ℝ) (u vy : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  vy (i, j) + τ * (-lamY (yGrid j) * vy (i, j) + (u (i, j + 1) - u (i, j)) / (ρ * h))

/-- Explicit `ψ` update for the first-order PML scheme (eqs. (295)–(296)), using the updated
velocities `vxNext`, `vyNext`. -/
def pml1PsiStep (μ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (u psi vxNext vyNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  psi (i, j) + τ * (μ * lamY (yGrid j) * ((vxNext (i + 1, j) - vxNext (i, j)) / h) +
    μ * lamX (xGrid i) * ((vyNext (i, j + 1) - vyNext (i, j)) / h) -
    lamX (xGrid i) * lamY (yGrid j) * u (i, j))

/-- Explicit `u` update for the first-order PML scheme (eqs. (300)–(301)), using the updated
velocities `vxNext`, `vyNext` and updated auxiliary field `psiNext`. -/
def pml1UStep (μ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (u vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  u (i, j) + τ * (μ * ((vxNext (i + 1, j) - vxNext (i, j)) / h) +
    μ * ((vyNext (i, j + 1) - vyNext (i, j)) / h) -
    (lamX (xGrid i) + lamY (yGrid j)) * u (i, j) + psiNext (i, j))

/-- Definitional unfolding of `pml1VxStep`. -/
theorem pml1VxStep_def (ρ h τ : ℝ) (lamX : ℝ → ℝ) (xGrid : ℤ → ℝ)
    (u vx : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml1VxStep ρ h τ lamX xGrid u vx i j =
      vx (i, j) + τ * (-lamX (xGrid i) * vx (i, j) + (u (i + 1, j) - u (i, j)) / (ρ * h)) := rfl

/-- Definitional unfolding of `pml1VyStep`. -/
theorem pml1VyStep_def (ρ h τ : ℝ) (lamY : ℝ → ℝ) (yGrid : ℤ → ℝ)
    (u vy : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml1VyStep ρ h τ lamY yGrid u vy i j =
      vy (i, j) + τ * (-lamY (yGrid j) * vy (i, j) + (u (i, j + 1) - u (i, j)) / (ρ * h)) := rfl

/-- Definitional unfolding of `pml1PsiStep`. -/
theorem pml1PsiStep_def (μ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (u psi vxNext vyNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml1PsiStep μ h τ lamX lamY xGrid yGrid u psi vxNext vyNext i j =
      psi (i, j) + τ * (μ * lamY (yGrid j) * ((vxNext (i + 1, j) - vxNext (i, j)) / h) +
        μ * lamX (xGrid i) * ((vyNext (i, j + 1) - vyNext (i, j)) / h) -
        lamX (xGrid i) * lamY (yGrid j) * u (i, j)) := rfl

/-- Definitional unfolding of `pml1UStep`. -/
theorem pml1UStep_def (μ h τ : ℝ) (lamX lamY : ℝ → ℝ) (xGrid yGrid : ℤ → ℝ)
    (u vxNext vyNext psiNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml1UStep μ h τ lamX lamY xGrid yGrid u vxNext vyNext psiNext i j =
      u (i, j) + τ * (μ * ((vxNext (i + 1, j) - vxNext (i, j)) / h) +
        μ * ((vyNext (i, j + 1) - vyNext (i, j)) / h) -
        (lamX (xGrid i) + lamY (yGrid j)) * u (i, j) + psiNext (i, j)) := rfl

/-- Undamped interior reduction of the first-order PML FDM (`lamX = lamY = 0`, `psi = 0`) to the
standard staggered forward-difference acoustic scheme. -/
theorem pml1_zero_damping_reduction (μ ρ h τ : ℝ) (xGrid yGrid : ℤ → ℝ)
    (u vx vy vxNext vyNext : ℤ × ℤ → ℝ) (i j : ℤ) :
    pml1VxStep ρ h τ (fun _ ↦ 0) xGrid u vx i j =
      vx (i, j) + τ * ((u (i + 1, j) - u (i, j)) / (ρ * h)) ∧
    pml1VyStep ρ h τ (fun _ ↦ 0) yGrid u vy i j =
      vy (i, j) + τ * ((u (i, j + 1) - u (i, j)) / (ρ * h)) ∧
    pml1PsiStep μ h τ (fun _ ↦ 0) (fun _ ↦ 0) xGrid yGrid u (fun _ ↦ 0) vxNext vyNext i j = 0 ∧
    pml1UStep μ h τ (fun _ ↦ 0) (fun _ ↦ 0) xGrid yGrid u vxNext vyNext (fun _ ↦ 0) i j =
      u (i, j) + τ * (μ * ((vxNext (i + 1, j) - vxNext (i, j)) / h) +
        μ * ((vyNext (i, j + 1) - vyNext (i, j)) / h)) := by
  simp [pml1VxStep_def, pml1VyStep_def, pml1PsiStep_def, pml1UStep_def]

private theorem forward_diff_error_1d {g : ℝ → ℝ} {s δ M : ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ 2 g) (hM : ∀ y ∈ Icc s (s + δ), |iteratedDeriv 2 g y| ≤ M) :
    |(g (s + δ) - g s) / δ - deriv g s| ≤ M / 2 * δ := by
  have hne : s ≠ s + δ := by linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    ((hg.of_le le_rfl).contDiffOn)
  have hu : UniqueDiffOn ℝ (uIcc s (s + δ)) := uniqueDiffOn_uIcc hne
  have hm_s : s ∈ uIcc s (s + δ) := left_mem_uIcc
  have htay : taylorWithinEval g 1 (uIcc s (s + δ)) s (s + δ) = g s + δ * deriv g s := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have hi1 : iteratedDerivWithin 1 g (uIcc s (s + δ)) s = iteratedDeriv 1 g s :=
      iteratedDerivWithin_eq_iteratedDeriv hu ((hg.of_le (by norm_num)).contDiffAt) hm_s
    rw [hi1, iteratedDeriv_one]
    simp only [add_sub_cancel_left, smul_eq_mul]
    ring
  rw [htay] at hξ_eq
  have hdiv : (g (s + δ) - g s) / δ - deriv g s =
      (g (s + δ) - (g s + δ * deriv g s)) / δ := by
    field_simp [hδ.ne']
    ring
  have hξ_icc : ξ ∈ Icc s (s + δ) := by
    rw [← uIcc_of_le (by linarith : s ≤ s + δ)]
    exact uIoo_subset_uIcc_self hξ_mem
  rw [hdiv, hξ_eq, add_sub_cancel_left, abs_div, abs_div, abs_mul, abs_pow, abs_of_pos hδ]
  have hfac : |((1 + 1 : ℕ).factorial : ℝ)| = 2 := by norm_num [Nat.factorial]
  rw [hfac]
  have hb : |iteratedDeriv (1 + 1) g ξ| * δ ^ (1 + 1) / 2 / δ =
      |iteratedDeriv 2 g ξ| / 2 * δ := by
    field_simp [hδ.ne']
  rw [hb]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM ξ hξ_icc) (by norm_num)) hδ.le

private theorem deriv_ray_eq_partial {f : Space2D → ℝ} {p v : Space2D}
    (hf : DifferentiableAt ℝ f p) :
    deriv (fun ξ : ℝ ↦ f (p + ξ • v)) 0 = fderiv ℝ f p v := by
  have hline : HasDerivAt (fun ξ : ℝ ↦ p + ξ • v) v 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p using 1
    ext ξ; simp
  have hfp : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hfp.comp_hasDerivAt 0 hline).deriv

/-- First-order `O(τ + h)` truncation bound for `pml1VxStep` (`\label{FDM1-1order}`, eq. (290)) on
smooth solutions of `IsFirstOrderPML`. -/
theorem pml1VxStep_truncation_bound {μ ρ h τ Mt Mx t : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsFirstOrderPML μ ρ lam u ψ v)
    {xGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D} (hx_i : xGrid i = p 0)
    {uGrid vxGrid : ℤ × ℤ → ℝ}
    (hu0 : uGrid (i, j) = u t p) (hu1 : uGrid (i + 1, j) = u t (p + h • eX))
    (hvx0 : vxGrid (i, j) = v t p 0)
    (hvt : ContDiff ℝ 2 (fun s ↦ v s p 0))
    (hv_diff : DifferentiableAt ℝ (fun s ↦ v s p) t)
    (hut_x : ContDiff ℝ 2 (u t))
    (hMt : ∀ s ∈ Icc t (t + τ), |iteratedDeriv 2 (fun r ↦ v r p 0) s| ≤ Mt)
    (hMx : ∀ ξ ∈ Icc 0 h, |iteratedDeriv 2 (fun r ↦ u t (p + r • eX)) ξ| ≤ Mx) :
    |(pml1VxStep ρ h τ lam.dampX xGrid uGrid vxGrid i j - v (t + τ) p 0) / τ| ≤
      Mt / 2 * τ + Mx / (2 * ρ) * h := by
  have hpde : deriv (fun s ↦ v s p 0) t =
      -lam.dampX (p 0) * v t p 0 + partialX (u t) p / ρ := by
    have h1 := congrArg (fun w : Space2D ↦ w 0) (hpml t p).1
    have hdc : deriv (fun s ↦ v s p 0) t = deriv (fun s ↦ v s p) t 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t
        hv_diff.hasDerivAt).deriv
    rw [hdc, h1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← partialX_eq_gradient,
      hadamardPML_def, pt2D_zero]
    ring
  have ht_err := forward_diff_error_1d hτ hvt hMt
  let gx : ℝ → ℝ := fun r ↦ u t (p + r • eX)
  have hgx_cd : ContDiff ℝ 2 gx :=
    hut_x.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgx_der : deriv gx 0 = partialX (u t) p :=
    deriv_ray_eq_partial (hut_x.differentiable (by norm_num) p)
  have hx_err := forward_diff_error_1d (s := 0) (M := Mx) hh hgx_cd
    (by simpa only [zero_add] using hMx)
  simp only [gx, zero_add, zero_smul, add_zero, hgx_der] at hx_err
  have hres : (pml1VxStep ρ h τ lam.dampX xGrid uGrid vxGrid i j - v (t + τ) p 0) / τ =
      ρ⁻¹ * ((u t (p + h • eX) - u t p) / h - partialX (u t) p) -
        ((v (t + τ) p 0 - v t p 0) / τ - deriv (fun s ↦ v s p 0) t) := by
    rw [pml1VxStep_def, hx_i, hu0, hu1, hvx0, hpde]
    field_simp [hτ.ne', hρ.ne', hh.ne']
    ring
  rw [hres]
  calc |_ - _| ≤ |ρ⁻¹ * ((u t (p + h • eX) - u t p) / h - partialX (u t) p)| +
        |(v (t + τ) p 0 - v t p 0) / τ - deriv (fun s ↦ v s p 0) t| := abs_sub _ _
    _ = ρ⁻¹ * |(u t (p + h • eX) - u t p) / h - partialX (u t) p| +
        |(v (t + τ) p 0 - v t p 0) / τ - deriv (fun s ↦ v s p 0) t| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hρ)]
    _ ≤ ρ⁻¹ * (Mx / 2 * h) + Mt / 2 * τ :=
        add_le_add (mul_le_mul_of_nonneg_left hx_err (inv_nonneg.mpr hρ.le)) ht_err
    _ = Mt / 2 * τ + Mx / (2 * ρ) * h := by field_simp [hρ.ne']; ring

/-- First-order `O(τ + h)` truncation bound for `pml1VyStep` (`\label{FDM2-1order}`, eq. (291)) on
smooth solutions of `IsFirstOrderPML`. -/
theorem pml1VyStep_truncation_bound {μ ρ h τ Mt My t : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsFirstOrderPML μ ρ lam u ψ v)
    {yGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D} (hy_j : yGrid j = p 1)
    {uGrid vyGrid : ℤ × ℤ → ℝ}
    (hu0 : uGrid (i, j) = u t p) (hu1 : uGrid (i, j + 1) = u t (p + h • eY))
    (hvy0 : vyGrid (i, j) = v t p 1)
    (hvt : ContDiff ℝ 2 (fun s ↦ v s p 1))
    (hv_diff : DifferentiableAt ℝ (fun s ↦ v s p) t)
    (hut_y : ContDiff ℝ 2 (u t))
    (hMt : ∀ s ∈ Icc t (t + τ), |iteratedDeriv 2 (fun r ↦ v r p 1) s| ≤ Mt)
    (hMy : ∀ ξ ∈ Icc 0 h, |iteratedDeriv 2 (fun r ↦ u t (p + r • eY)) ξ| ≤ My) :
    |(pml1VyStep ρ h τ lam.dampY yGrid uGrid vyGrid i j - v (t + τ) p 1) / τ| ≤
      Mt / 2 * τ + My / (2 * ρ) * h := by
  have hpde : deriv (fun s ↦ v s p 1) t =
      -lam.dampY (p 1) * v t p 1 + partialY (u t) p / ρ := by
    have h1 := congrArg (fun w : Space2D ↦ w 1) (hpml t p).1
    have hdc : deriv (fun s ↦ v s p 1) t = deriv (fun s ↦ v s p) t 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt t
        hv_diff.hasDerivAt).deriv
    rw [hdc, h1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← partialY_eq_gradient,
      hadamardPML_def, pt2D_one]
    ring
  have ht_err := forward_diff_error_1d hτ hvt hMt
  let gy : ℝ → ℝ := fun r ↦ u t (p + r • eY)
  have hgy_cd : ContDiff ℝ 2 gy :=
    hut_y.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgy_der : deriv gy 0 = partialY (u t) p :=
    deriv_ray_eq_partial (hut_y.differentiable (by norm_num) p)
  have hy_err := forward_diff_error_1d (s := 0) (M := My) hh hgy_cd
    (by simpa only [zero_add] using hMy)
  simp only [gy, zero_add, zero_smul, add_zero, hgy_der] at hy_err
  have hres : (pml1VyStep ρ h τ lam.dampY yGrid uGrid vyGrid i j - v (t + τ) p 1) / τ =
      ρ⁻¹ * ((u t (p + h • eY) - u t p) / h - partialY (u t) p) -
        ((v (t + τ) p 1 - v t p 1) / τ - deriv (fun s ↦ v s p 1) t) := by
    rw [pml1VyStep_def, hy_j, hu0, hu1, hvy0, hpde]
    field_simp [hτ.ne', hρ.ne', hh.ne']
    ring
  rw [hres]
  calc |_ - _| ≤ |ρ⁻¹ * ((u t (p + h • eY) - u t p) / h - partialY (u t) p)| +
        |(v (t + τ) p 1 - v t p 1) / τ - deriv (fun s ↦ v s p 1) t| := abs_sub _ _
    _ = ρ⁻¹ * |(u t (p + h • eY) - u t p) / h - partialY (u t) p| +
        |(v (t + τ) p 1 - v t p 1) / τ - deriv (fun s ↦ v s p 1) t| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hρ)]
    _ ≤ ρ⁻¹ * (My / 2 * h) + Mt / 2 * τ :=
        add_le_add (mul_le_mul_of_nonneg_left hy_err (inv_nonneg.mpr hρ.le)) ht_err
    _ = Mt / 2 * τ + My / (2 * ρ) * h := by field_simp [hρ.ne']; ring

/-- First-order `O(τ + h)` truncation bound for `pml1PsiStep` (eqs. (295)–(296)) on smooth
solutions of `IsFirstOrderPML`, accounting for both forward spatial differencing and the `t + τ`
velocity evaluation. -/
theorem pml1PsiStep_truncation_bound {μ ρ h τ Mt Mvx Mvy Mvxt Mvyt t : ℝ}
    (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsFirstOrderPML μ ρ lam u ψ v)
    {xGrid yGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D}
    (hx_i : xGrid i = p 0) (hy_j : yGrid j = p 1)
    {uGrid psiGrid vxNext vyNext : ℤ × ℤ → ℝ}
    (hu0 : uGrid (i, j) = u t p) (hpsi0 : psiGrid (i, j) = ψ t p)
    (hvx0 : vxNext (i, j) = v (t + τ) p 0) (hvx1 : vxNext (i + 1, j) = v (t + τ) (p + h • eX) 0)
    (hvy0 : vyNext (i, j) = v (t + τ) p 1) (hvy1 : vyNext (i, j + 1) = v (t + τ) (p + h • eY) 1)
    (hψt : ContDiff ℝ 2 (fun s ↦ ψ s p))
    (hvx_sp : ContDiff ℝ 2 (fun q ↦ v (t + τ) q 0))
    (hvy_sp : ContDiff ℝ 2 (fun q ↦ v (t + τ) q 1))
    (hvx_tm : ContDiff ℝ 1 (fun s ↦ partialX (fun q ↦ v s q 0) p))
    (hvy_tm : ContDiff ℝ 1 (fun s ↦ partialY (fun q ↦ v s q 1) p))
    (hMt : ∀ s ∈ Icc t (t + τ), |iteratedDeriv 2 (fun r ↦ ψ r p) s| ≤ Mt)
    (hMvx : ∀ ξ ∈ Icc 0 h, |iteratedDeriv 2 (fun r ↦ v (t + τ) (p + r • eX) 0) ξ| ≤ Mvx)
    (hMvy : ∀ ξ ∈ Icc 0 h, |iteratedDeriv 2 (fun r ↦ v (t + τ) (p + r • eY) 1) ξ| ≤ Mvy)
    (hMvxt : ∀ s ∈ Icc t (t + τ), |deriv (fun r ↦ partialX (fun q ↦ v r q 0) p) s| ≤ Mvxt)
    (hMvyt : ∀ s ∈ Icc t (t + τ), |deriv (fun r ↦ partialY (fun q ↦ v r q 1) p) s| ≤ Mvyt) :
    |(pml1PsiStep μ h τ lam.dampX lam.dampY xGrid yGrid uGrid psiGrid vxNext vyNext i j -
        ψ (t + τ) p) / τ| ≤
      (Mt / 2 + |μ * lam.dampY (p 1)| * Mvxt + |μ * lam.dampX (p 0)| * Mvyt) * τ +
        (|μ * lam.dampY (p 1)| * (Mvx / 2) + |μ * lam.dampX (p 0)| * (Mvy / 2)) * h := by
  have hpde := (hpml t p).2.1
  have ht_err := forward_diff_error_1d hτ hψt hMt
  let gvx : ℝ → ℝ := fun r ↦ v (t + τ) (p + r • eX) 0
  let gvy : ℝ → ℝ := fun r ↦ v (t + τ) (p + r • eY) 1
  have hgvx_cd : ContDiff ℝ 2 gvx :=
    hvx_sp.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgvy_cd : ContDiff ℝ 2 gvy :=
    hvy_sp.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hvx_err := forward_diff_error_1d (s := 0) (M := Mvx) hh hgvx_cd
    (by simpa only [zero_add] using hMvx)
  have hvy_err := forward_diff_error_1d (s := 0) (M := Mvy) hh hgvy_cd
    (by simpa only [zero_add] using hMvy)
  simp only [gvx, zero_add, zero_smul, add_zero,
    deriv_ray_eq_partial (hvx_sp.differentiable (by norm_num) p)] at hvx_err
  simp only [gvy, zero_add, zero_smul, add_zero,
    deriv_ray_eq_partial (hvy_sp.differentiable (by norm_num) p)] at hvy_err
  have hvxt_lip : |partialX (fun q ↦ v (t + τ) q 0) p - partialX (fun q ↦ v t q 0) p| ≤
      Mvxt * τ := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc t (t + τ))
      (fun s _ ↦ hvx_tm.differentiable one_ne_zero s)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hMvxt s hs)
      (convex_Icc t (t + τ)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hτ] using hmv
  have hvyt_lip : |partialY (fun q ↦ v (t + τ) q 1) p - partialY (fun q ↦ v t q 1) p| ≤
      Mvyt * τ := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc t (t + τ))
      (fun s _ ↦ hvy_tm.differentiable one_ne_zero s)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hMvyt s hs)
      (convex_Icc t (t + τ)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hτ] using hmv
  let ex := (v (t + τ) (p + h • eX) 0 - v (t + τ) p 0) / h - partialX (fun q ↦ v (t + τ) q 0) p
  let ey := (v (t + τ) (p + h • eY) 1 - v (t + τ) p 1) / h - partialY (fun q ↦ v (t + τ) q 1) p
  let sx := partialX (fun q ↦ v (t + τ) q 0) p - partialX (fun q ↦ v t q 0) p
  let sy := partialY (fun q ↦ v (t + τ) q 1) p - partialY (fun q ↦ v t q 1) p
  let et := (ψ (t + τ) p - ψ t p) / τ - deriv (fun s ↦ ψ s p) t
  have hres : (pml1PsiStep μ h τ lam.dampX lam.dampY xGrid yGrid uGrid psiGrid vxNext vyNext i j -
        ψ (t + τ) p) / τ =
      (μ * lam.dampY (p 1)) * (ex + sx) + (μ * lam.dampX (p 0)) * (ey + sy) - et := by
    rw [pml1PsiStep_def, hx_i, hy_j, hu0, hpsi0, hvx0, hvx1, hvy0, hvy1]
    dsimp only [ex, ey, sx, sy, et]
    rw [hpde]
    field_simp [hτ.ne']
    ring
  rw [hres]
  have hb1 : |(μ * lam.dampY (p 1)) * (ex + sx)| ≤
      |μ * lam.dampY (p 1)| * (Mvx / 2 * h + Mvxt * τ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hvx_err hvxt_lip))
      (abs_nonneg _)
  have hb2 : |(μ * lam.dampX (p 0)) * (ey + sy)| ≤
      |μ * lam.dampX (p 0)| * (Mvy / 2 * h + Mvyt * τ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hvy_err hvyt_lip))
      (abs_nonneg _)
  calc |(μ * lam.dampY (p 1)) * (ex + sx) + (μ * lam.dampX (p 0)) * (ey + sy) - et|
      ≤ |(μ * lam.dampY (p 1)) * (ex + sx) + (μ * lam.dampX (p 0)) * (ey + sy)| + |et| :=
        abs_sub _ _
    _ ≤ |(μ * lam.dampY (p 1)) * (ex + sx)| + |(μ * lam.dampX (p 0)) * (ey + sy)| + |et| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |μ * lam.dampY (p 1)| * (Mvx / 2 * h + Mvxt * τ) +
          |μ * lam.dampX (p 0)| * (Mvy / 2 * h + Mvyt * τ) + Mt / 2 * τ :=
        add_le_add (add_le_add hb1 hb2) ht_err
    _ = (Mt / 2 + |μ * lam.dampY (p 1)| * Mvxt + |μ * lam.dampX (p 0)| * Mvyt) * τ +
          (|μ * lam.dampY (p 1)| * (Mvx / 2) + |μ * lam.dampX (p 0)| * (Mvy / 2)) * h := by ring

/-- First-order `O(τ + h)` truncation bound for `pml1UStep` (eqs. (300)–(301)) on smooth solutions
of `IsFirstOrderPML`. -/
theorem pml1UStep_truncation_bound {μ ρ h τ Mt Mvx Mvy Mdiv Mpsi t : ℝ}
    (hh : 0 < h) (hτ : 0 < τ)
    {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsFirstOrderPML μ ρ lam u ψ v)
    {xGrid yGrid : ℤ → ℝ} {i j : ℤ} {p : Space2D}
    (hx_i : xGrid i = p 0) (hy_j : yGrid j = p 1)
    {uGrid vxNext vyNext psiNext : ℤ × ℤ → ℝ}
    (hu0 : uGrid (i, j) = u t p) (hpsi1 : psiNext (i, j) = ψ (t + τ) p)
    (hvx0 : vxNext (i, j) = v (t + τ) p 0) (hvx1 : vxNext (i + 1, j) = v (t + τ) (p + h • eX) 0)
    (hvy0 : vyNext (i, j) = v (t + τ) p 1) (hvy1 : vyNext (i, j + 1) = v (t + τ) (p + h • eY) 1)
    (hut : ContDiff ℝ 2 (fun s ↦ u s p))
    (hv_diff_t : DifferentiableAt ℝ (v t) p)
    (hv_diff_t1 : DifferentiableAt ℝ (v (t + τ)) p)
    (hvx_sp : ContDiff ℝ 2 (fun q ↦ v (t + τ) q 0))
    (hvy_sp : ContDiff ℝ 2 (fun q ↦ v (t + τ) q 1))
    (hdiv_tm : ContDiff ℝ 1 (fun s ↦ divergence2D (v s) p))
    (hpsi_tm : ContDiff ℝ 1 (fun s ↦ ψ s p))
    (hMt : ∀ s ∈ Icc t (t + τ), |iteratedDeriv 2 (fun r ↦ u r p) s| ≤ Mt)
    (hMvx : ∀ ξ ∈ Icc 0 h, |iteratedDeriv 2 (fun r ↦ v (t + τ) (p + r • eX) 0) ξ| ≤ Mvx)
    (hMvy : ∀ ξ ∈ Icc 0 h, |iteratedDeriv 2 (fun r ↦ v (t + τ) (p + r • eY) 1) ξ| ≤ Mvy)
    (hMdiv : ∀ s ∈ Icc t (t + τ), |deriv (fun r ↦ divergence2D (v r) p) s| ≤ Mdiv)
    (hMpsi : ∀ s ∈ Icc t (t + τ), |deriv (fun r ↦ ψ r p) s| ≤ Mpsi) :
    |(pml1UStep μ h τ lam.dampX lam.dampY xGrid yGrid uGrid vxNext vyNext psiNext i j -
        u (t + τ) p) / τ| ≤
      (Mt / 2 + |μ| * Mdiv + Mpsi) * τ + |μ| * ((Mvx + Mvy) / 2) * h := by
  have hpde := (hpml t p).2.2
  have ht_err := forward_diff_error_1d hτ hut hMt
  let gvx : ℝ → ℝ := fun r ↦ v (t + τ) (p + r • eX) 0
  let gvy : ℝ → ℝ := fun r ↦ v (t + τ) (p + r • eY) 1
  have hgvx_cd : ContDiff ℝ 2 gvx :=
    hvx_sp.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgvy_cd : ContDiff ℝ 2 gvy :=
    hvy_sp.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hvx_err := forward_diff_error_1d (s := 0) (M := Mvx) hh hgvx_cd
    (by simpa only [zero_add] using hMvx)
  have hvy_err := forward_diff_error_1d (s := 0) (M := Mvy) hh hgvy_cd
    (by simpa only [zero_add] using hMvy)
  simp only [gvx, zero_add, zero_smul, add_zero,
    deriv_ray_eq_partial (hvx_sp.differentiable (by norm_num) p)] at hvx_err
  simp only [gvy, zero_add, zero_smul, add_zero,
    deriv_ray_eq_partial (hvy_sp.differentiable (by norm_num) p)] at hvy_err
  have hdiv_lip : |divergence2D (v (t + τ)) p - divergence2D (v t) p| ≤ Mdiv * τ := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc t (t + τ))
      (fun s _ ↦ hdiv_tm.differentiable one_ne_zero s)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hMdiv s hs)
      (convex_Icc t (t + τ)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hτ] using hmv
  have hpsi_lip : |ψ (t + τ) p - ψ t p| ≤ Mpsi * τ := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc t (t + τ))
      (fun s _ ↦ hpsi_tm.differentiable one_ne_zero s)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hMpsi s hs)
      (convex_Icc t (t + τ)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hτ] using hmv
  let ex := (v (t + τ) (p + h • eX) 0 - v (t + τ) p 0) / h - partialX (fun q ↦ v (t + τ) q 0) p
  let ey := (v (t + τ) (p + h • eY) 1 - v (t + τ) p 1) / h - partialY (fun q ↦ v (t + τ) q 1) p
  let sdiv := divergence2D (v (t + τ)) p - divergence2D (v t) p
  let spsi := ψ (t + τ) p - ψ t p
  let et := (u (t + τ) p - u t p) / τ - deriv (fun s ↦ u s p) t
  have hres : (pml1UStep μ h τ lam.dampX lam.dampY xGrid yGrid uGrid vxNext vyNext psiNext i j -
        u (t + τ) p) / τ =
      μ * (ex + ey + sdiv) + spsi - et := by
    rw [pml1UStep_def, hx_i, hy_j, hu0, hpsi1, hvx0, hvx1, hvy0, hvy1]
    dsimp only [ex, ey, sdiv, spsi, et]
    rw [hpde, divergence2D_eq_add_partial hv_diff_t1, divergence2D_eq_add_partial hv_diff_t]
    field_simp [hτ.ne']
    ring
  rw [hres]
  have hb_u : |μ * (ex + ey + sdiv)| ≤ |μ| * (Mvx / 2 * h + Mvy / 2 * h + Mdiv * τ) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |ex + ey + sdiv| ≤ |ex + ey| + |sdiv| := abs_add_le _ _
      _ ≤ |ex| + |ey| + |sdiv| := by gcongr; exact abs_add_le _ _
      _ ≤ Mvx / 2 * h + Mvy / 2 * h + Mdiv * τ :=
          add_le_add (add_le_add hvx_err hvy_err) hdiv_lip
  calc |μ * (ex + ey + sdiv) + spsi - et|
      ≤ |μ * (ex + ey + sdiv) + spsi| + |et| := abs_sub _ _
    _ ≤ |μ * (ex + ey + sdiv)| + |spsi| + |et| := by gcongr; exact abs_add_le _ _
    _ ≤ |μ| * (Mvx / 2 * h + Mvy / 2 * h + Mdiv * τ) + Mpsi * τ + Mt / 2 * τ :=
        add_le_add (add_le_add hb_u hpsi_lip) ht_err
    _ = (Mt / 2 + |μ| * Mdiv + Mpsi) * τ + |μ| * ((Mvx + Mvy) / 2) * h := by ring

end FirstOrderFDM

end

end Papers.arxiv_2411_12443
