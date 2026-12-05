module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v1),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation
public import Papers.arxiv_2403_02785.ModelAssumptions
import PaperLib.NumericalAnalysis.Interpolation.TensorHat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Monotone

/-!
# Fully-Discrete Semi-Lagrangian Discretization for Price-Formation MFG

This module formalizes Section 4 of `arXiv:2403.02785v1`: the uniform space-time grid
$\mathcal{G}_{\rho, h}$, $\mathbb{P}_1$ hat basis $\beta_i$, $\mathbb{P}_1$ spatial grid
interpolator $I[v]$, discrete Semi-Lagrangian Hamilton-Jacobi-Bellman operator $S_{\rho, h}$,
optimal control minimizer set $\Lambda_{i,k}$ and canonical leftmost selector $\alpha^*_{i,k}$,
discrete Fokker-Planck transport scheme, implicit price balance update, iterative fixed-point
algorithm, and discrete MFG solution predicate `IsDiscreteMFGSolution`, proved in Lean with standard
axioms. The Lemma 5.1 operator properties and consistency theorem live in
`Papers.arxiv_2403_02785.OperatorProperties`.

## Main declarations

* `Papers.arxiv_2403_02785.gridX`, `Papers.arxiv_2403_02785.gridT`,
  `Papers.arxiv_2403_02785.charFoot`: uniform space-time grid $\mathcal{G}_{\rho, h}$ and foot
  $y_i(\alpha) = x_i + h \alpha$.
* `Papers.arxiv_2403_02785.p1Basis`, `Papers.arxiv_2403_02785.p1Interp`: $\mathbb{P}_1$ hat
  basis $\beta_i$, partition of unity (`tsum_p1Basis`, `tsum_p1Basis_gridX_add`), mass integral
  (`integral_p1Basis`), exponential moment bound (`tsum_exp_mul_p1Basis_le`), grid interpolator
  $I[v]$, global Lipschitz preservation (`abs_p1Interp_sub_le_of_gridLipschitz`), and $O(\rho)$ /
  $O(\rho^2)$ interpolation error bounds (`abs_p1Interp_sub_le_of_lipschitzWith`,
  `abs_p1Interp_sub_le_c2_cell`, `abs_p1Interp_sub_le_c2`).
* `Papers.arxiv_2403_02785.slObjective`, `Papers.arxiv_2403_02785.slStepOp`,
  `Papers.arxiv_2403_02785.slMinimizerSet`, `Papers.arxiv_2403_02785.slMinSelector`,
  `Papers.arxiv_2403_02785.slValueGrid`, `Papers.arxiv_2403_02785.slTransportStep`,
  `Papers.arxiv_2403_02785.slDensityGrid`, `Papers.arxiv_2403_02785.IsPriceUpdateStep`,
  `Papers.arxiv_2403_02785.IsPriceStoppingCriterion`,
  `Papers.arxiv_2403_02785.IsAlgorithmIterationStep`,
  `Papers.arxiv_2403_02785.IsDiscreteMFGSolution`: discrete HJB, FP, balance, and algorithm.

## Source correspondence

* Section `\label{sec:Discretization}`, `\eqref{eq:beta_i}`–`\eqref{eq:balance_discretization}`:
  `gridX`, `gridT`, `charFoot`, `p1Basis`, `p1Interp`, `slObjective`, `slStepOp`, `slMinimizerSet`,
  `slMinSelector`, `slValueGrid`, `slTransportStep`, `slDensityGrid`, `IsPriceUpdateStep`,
  `IsPriceStoppingCriterion`, `IsAlgorithmIterationStep`, `IsDiscreteMFGSolution`.

## Formalization Notes

None in this module (Section 5 Lemma 5.1(iii) erratum and counterexample are recorded in
`Papers.arxiv_2403_02785.OperatorProperties`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

/-! ### Section 1: Uniform Space-Time Grid and Characteristic Foot -/

/-- Spatial grid node $x_i = i \rho$ on $\mathbb{R}$ for mesh spacing `ρ` and index `i : ℤ`. -/
def gridX (ρ : ℝ) (i : ℤ) : ℝ := (i : ℝ) * ρ
theorem gridX_def (ρ : ℝ) : gridX ρ = fun i : ℤ ↦ (i : ℝ) * ρ := rfl
theorem gridX_apply (ρ : ℝ) (i : ℤ) : gridX ρ i = (i : ℝ) * ρ := rfl
theorem gridX_eq_uniformGridNode (ρ : ℝ) (i : ℤ) :
    gridX ρ i = NumericalAnalysis.uniformGridNode ρ i := rfl
@[simp, grind =] theorem gridX_zero (ρ : ℝ) : gridX ρ 0 = 0 := by simp [gridX_apply]
theorem gridX_add (ρ : ℝ) (i j : ℤ) : gridX ρ (i + j) = gridX ρ i + gridX ρ j := by
  simp only [gridX_apply, Int.cast_add]; ring
theorem gridX_sub (ρ : ℝ) (i j : ℤ) : gridX ρ (i - j) = gridX ρ i - gridX ρ j := by
  simp only [gridX_apply, Int.cast_sub]; ring
@[simp, grind =] theorem gridX_neg (ρ : ℝ) (i : ℤ) : gridX ρ (-i) = -gridX ρ i := by
  simp [gridX_apply]
theorem abs_gridX_sub (ρ : ℝ) (i j : ℤ) :
    |gridX ρ i - gridX ρ j| = |((i - j : ℤ) : ℝ)| * |ρ| := by
  rw [← gridX_sub, gridX_apply, abs_mul]
theorem abs_gridX_sub_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (i j : ℤ) :
    |gridX ρ i - gridX ρ j| = |((i - j : ℤ) : ℝ)| * ρ := by
  rw [abs_gridX_sub, abs_of_nonneg hρ]
theorem gridX_strictMono {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (gridX ρ) := fun _ _ hij ↦
  mul_lt_mul_of_pos_right (Int.cast_lt.mpr hij) hρ
theorem gridX_injective {ρ : ℝ} (hρ : ρ ≠ 0) : Function.Injective (gridX ρ) :=
  NumericalAnalysis.uniformGridNode_injective hρ

/-- Temporal grid node $t_k = k h$ for time step `h` and step index `k : ℕ`. -/
def gridT (h : ℝ) (k : ℕ) : ℝ := (k : ℝ) * h
theorem gridT_def (h : ℝ) : gridT h = fun k : ℕ ↦ (k : ℝ) * h := rfl
theorem gridT_apply (h : ℝ) (k : ℕ) : gridT h k = (k : ℝ) * h := rfl
@[simp, grind =] theorem gridT_zero (h : ℝ) : gridT h 0 = 0 := by simp [gridT_apply]
theorem gridT_succ (h : ℝ) (k : ℕ) : gridT h (k + 1) = gridT h k + h := by
  simp only [gridT_apply, Nat.cast_add, Nat.cast_one]; ring
theorem gridT_sub (h : ℝ) (k l : ℕ) : gridT h k - gridT h l = ((k : ℝ) - (l : ℝ)) * h := by
  simp only [gridT_apply]; ring
theorem gridT_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ gridT h k :=
  mul_nonneg (Nat.cast_nonneg k) hh
theorem gridT_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (gridT h) := fun _ _ hkl ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hh

/-- One-step forward characteristic foot $y_i(\alpha) = x_i + h \alpha$. -/
def charFoot (ρ h : ℝ) (i : ℤ) (α : ℝ) : ℝ := gridX ρ i + h * α
theorem charFoot_def (ρ h : ℝ) (i : ℤ) : charFoot ρ h i = fun α : ℝ ↦ gridX ρ i + h * α := rfl
theorem charFoot_apply (ρ h : ℝ) (i : ℤ) (α : ℝ) : charFoot ρ h i α = gridX ρ i + h * α := rfl
@[simp, grind =] theorem charFoot_zero (ρ h : ℝ) (i : ℤ) : charFoot ρ h i 0 = gridX ρ i := by
  simp [charFoot_apply]
@[simp, grind =] theorem charFoot_zero_step (ρ : ℝ) (i : ℤ) (α : ℝ) :
    charFoot ρ 0 i α = gridX ρ i := by simp [charFoot_apply]
theorem charFoot_sub_charFoot_same_control (ρ h : ℝ) (i j : ℤ) (α : ℝ) :
    charFoot ρ h i α - charFoot ρ h j α = gridX ρ i - gridX ρ j := by
  simp only [charFoot_apply]; ring
theorem abs_charFoot_sub_gridX (ρ h : ℝ) (i : ℤ) (α : ℝ) :
    |charFoot ρ h i α - gridX ρ i| = |h| * |α| := by
  rw [charFoot_apply, add_sub_cancel_left, abs_mul]

/-! ### Section 2: Piecewise Linear ($\mathbb{P}_1$) Hat Basis Functions -/

/-- Piecewise linear $\mathbb{P}_1$ hat basis $\beta_i(x) = \max(1 - |x - x_i| / \rho, 0)$. -/
noncomputable def p1Basis (ρ : ℝ) (i : ℤ) (x : ℝ) : ℝ := max (1 - |x - gridX ρ i| / ρ) 0
theorem p1Basis_def (ρ : ℝ) (i : ℤ) :
    p1Basis ρ i = fun x : ℝ ↦ max (1 - |x - gridX ρ i| / ρ) 0 := rfl
theorem p1Basis_apply (ρ : ℝ) (i : ℤ) (x : ℝ) :
    p1Basis ρ i x = max (1 - |x - gridX ρ i| / ρ) 0 := rfl

private lemma p1Basis_eq_hat1D {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) (x : ℝ) :
    p1Basis ρ i x = PaperLib.NumericalAnalysis.hat1D ((x - gridX ρ i) / ρ) := by
  rw [p1Basis_apply, PaperLib.NumericalAnalysis.hat1D_def, abs_div, abs_of_pos hρ]

theorem p1Basis_nonneg (ρ : ℝ) (i : ℤ) (x : ℝ) : 0 ≤ p1Basis ρ i x := le_max_right _ _

theorem p1Basis_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (i : ℤ) (x : ℝ) : p1Basis ρ i x ≤ 1 := by
  rw [p1Basis_apply]; exact max_le (sub_le_self 1 (div_nonneg (abs_nonneg _) hρ)) zero_le_one

theorem p1Basis_eq_zero_of_abs_ge {ρ : ℝ} (hρ : 0 < ρ) {i : ℤ} {x : ℝ}
    (hx : ρ ≤ |x - gridX ρ i|) : p1Basis ρ i x = 0 := by
  rw [p1Basis_eq_hat1D hρ]
  exact PaperLib.NumericalAnalysis.hat1D_eq_zero_of_one_le_abs
    (by rw [abs_div, abs_of_pos hρ, one_le_div hρ]; exact hx)

theorem p1Basis_pos_iff {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) (x : ℝ) :
    0 < p1Basis ρ i x ↔ |x - gridX ρ i| < ρ := by
  rw [p1Basis_eq_hat1D hρ, PaperLib.NumericalAnalysis.hat1D_pos_iff, abs_div, abs_of_pos hρ,
    div_lt_one hρ]

theorem support_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) :
    Function.support (p1Basis ρ i) = Set.Ioo (gridX ρ i - ρ) (gridX ρ i + ρ) := by
  ext x
  rw [Function.mem_support, ← (p1Basis_nonneg ρ i x).lt_iff_ne', p1Basis_pos_iff hρ, abs_lt,
    Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem tsupport_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) :
    tsupport (p1Basis ρ i) = Set.Icc (gridX ρ i - ρ) (gridX ρ i + ρ) := by
  rw [tsupport, support_p1Basis hρ, closure_Ioo (by linarith)]

theorem abs_p1Basis_sub_le {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) (x y : ℝ) :
    |p1Basis ρ i x - p1Basis ρ i y| ≤ |x - y| / ρ := by
  rw [p1Basis_eq_hat1D hρ, p1Basis_eq_hat1D hρ]
  exact (PaperLib.NumericalAnalysis.abs_hat1D_sub_le _ _).trans_eq
    (by rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hρ])

theorem lipschitzWith_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) :
    LipschitzWith (Real.toNNReal ρ⁻¹) (p1Basis ρ i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le), Real.dist_eq, Real.dist_eq, inv_mul_eq_div]
    exact abs_p1Basis_sub_le hρ i x y

theorem continuous_p1Basis (ρ : ℝ) (i : ℤ) : Continuous (p1Basis ρ i) := by
  rw [p1Basis_def]; fun_prop

@[simp, grind =] theorem p1Basis_gridX_self (ρ : ℝ) (i : ℤ) :
    p1Basis ρ i (gridX ρ i) = 1 := by simp [p1Basis_apply]

theorem p1Basis_gridX_of_ne {ρ : ℝ} (hρ : 0 < ρ) {i j : ℤ} (hij : i ≠ j) :
    p1Basis ρ i (gridX ρ j) = 0 := by
  refine p1Basis_eq_zero_of_abs_ge hρ ?_
  rw [abs_gridX_sub_of_nonneg hρ.le]
  have h1 : (1 : ℝ) ≤ |((j - i : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij.symm)
  nlinarith

theorem p1Basis_gridX {ρ : ℝ} (hρ : 0 < ρ) (i j : ℤ) :
    p1Basis ρ i (gridX ρ j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact p1Basis_gridX_self ρ i
  · exact p1Basis_gridX_of_ne hρ hij

theorem p1Basis_floor_eq {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    p1Basis ρ ⌊x / ρ⌋ x = 1 - (x / ρ - (⌊x / ρ⌋ : ℝ)) := by
  rw [p1Basis_eq_hat1D hρ, gridX_apply, sub_div, mul_div_cancel_right₀ _ hρ.ne']
  have hlo : (⌊x / ρ⌋ : ℝ) ≤ x / ρ := Int.floor_le _
  have hhi : x / ρ < (⌊x / ρ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have habs : |x / ρ - (⌊x / ρ⌋ : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [PaperLib.NumericalAnalysis.hat1D_eq_one_sub_abs_of_abs_le_one habs,
    abs_of_nonneg (by linarith)]

theorem p1Basis_floor_add_one_eq {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    p1Basis ρ (⌊x / ρ⌋ + 1) x = x / ρ - (⌊x / ρ⌋ : ℝ) := by
  rw [p1Basis_eq_hat1D hρ, gridX_apply, sub_div, mul_div_cancel_right₀ _ hρ.ne', Int.cast_add,
    Int.cast_one]
  have hlo : (⌊x / ρ⌋ : ℝ) ≤ x / ρ := Int.floor_le _
  have hhi : x / ρ < (⌊x / ρ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have habs : |x / ρ - ((⌊x / ρ⌋ : ℝ) + 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [PaperLib.NumericalAnalysis.hat1D_eq_one_sub_abs_of_abs_le_one habs,
    abs_of_neg (by linarith)]
  ring

theorem p1Basis_eq_zero_of_not_mem_pair {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ} {i : ℤ}
    (hi : i ∉ ({⌊x / ρ⌋, ⌊x / ρ⌋ + 1} : Finset ℤ)) : p1Basis ρ i x = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [p1Basis_eq_hat1D hρ, gridX_apply, sub_div, mul_div_cancel_right₀ _ hρ.ne']
  exact PaperLib.NumericalAnalysis.hat1D_sub_int_eq_zero_of_not_mem_pair hi.1 hi.2

theorem p1Basis_floor_add_p1Basis_floor_add_one {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    p1Basis ρ ⌊x / ρ⌋ x + p1Basis ρ (⌊x / ρ⌋ + 1) x = 1 := by
  rw [p1Basis_floor_eq hρ, p1Basis_floor_add_one_eq hρ]; ring

theorem hasSum_mul_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (g : ℤ → ℝ) (x : ℝ) :
    HasSum (fun i : ℤ ↦ g i * p1Basis ρ i x)
      (g ⌊x / ρ⌋ * p1Basis ρ ⌊x / ρ⌋ x + g (⌊x / ρ⌋ + 1) * p1Basis ρ (⌊x / ρ⌋ + 1) x) := by
  rw [← Finset.sum_pair (by omega : ⌊x / ρ⌋ ≠ ⌊x / ρ⌋ + 1) (f := fun i ↦ g i * p1Basis ρ i x)]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    rw [p1Basis_eq_zero_of_not_mem_pair hρ hi, mul_zero]

theorem summable_mul_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (g : ℤ → ℝ) (x : ℝ) :
    Summable (fun i : ℤ ↦ g i * p1Basis ρ i x) := (hasSum_mul_p1Basis hρ g x).summable

theorem tsum_mul_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (g : ℤ → ℝ) (x : ℝ) :
    ∑' i : ℤ, g i * p1Basis ρ i x =
      g ⌊x / ρ⌋ * p1Basis ρ ⌊x / ρ⌋ x + g (⌊x / ρ⌋ + 1) * p1Basis ρ (⌊x / ρ⌋ + 1) x :=
  (hasSum_mul_p1Basis hρ g x).tsum_eq

theorem hasSum_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : HasSum (fun i : ℤ ↦ p1Basis ρ i x) 1 := by
  simpa only [one_mul, p1Basis_floor_add_p1Basis_floor_add_one hρ x] using
    hasSum_mul_p1Basis hρ (fun _ ↦ 1) x

theorem summable_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    Summable (fun i : ℤ ↦ p1Basis ρ i x) := (hasSum_p1Basis hρ x).summable

/-- Partition of unity $\sum_{i \in \mathbb{Z}} \beta_i(x) = 1$ for `0 < ρ`. -/
theorem tsum_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : ∑' i : ℤ, p1Basis ρ i x = 1 :=
  (hasSum_p1Basis hρ x).tsum_eq

theorem p1Basis_gridX_add (ρ : ℝ) (i j : ℤ) (y : ℝ) :
    p1Basis ρ i (gridX ρ j + y) = p1Basis ρ (i - j) y := by
  rw [p1Basis_apply, p1Basis_apply, gridX_sub,
    show gridX ρ j + y - gridX ρ i = y - (gridX ρ i - gridX ρ j) by ring]

theorem summable_p1Basis_gridX_add {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) (y : ℝ) :
    Summable (fun j : ℤ ↦ p1Basis ρ i (gridX ρ j + y)) := by
  have heq : (fun j : ℤ ↦ p1Basis ρ i (gridX ρ j + y)) =
      (fun k : ℤ ↦ p1Basis ρ k y) ∘ (Equiv.subLeft i) := funext fun j ↦ p1Basis_gridX_add ρ i j y
  rw [heq]; exact (Equiv.summable_iff (Equiv.subLeft i)).mpr (summable_p1Basis hρ y)

/-- Dual shifted partition of unity $\sum_{j \in \mathbb{Z}} \beta_i(x_j + y) = 1$ for `0 < ρ`. -/
theorem tsum_p1Basis_gridX_add {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) (y : ℝ) :
    ∑' j : ℤ, p1Basis ρ i (gridX ρ j + y) = 1 := by
  simp_rw [p1Basis_gridX_add]
  simpa only [Equiv.subLeft_apply, tsum_p1Basis hρ y] using
    Equiv.tsum_eq (Equiv.subLeft i) (fun k : ℤ ↦ p1Basis ρ k y)

/-- Linear coordinate reproduction $\sum_{i \in \mathbb{Z}} x_i \beta_i(x) = x$ for `0 < ρ`. -/
theorem tsum_gridX_mul_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∑' i : ℤ, gridX ρ i * p1Basis ρ i x = x := by
  rw [tsum_mul_p1Basis hρ (gridX ρ) x, p1Basis_floor_eq hρ, p1Basis_floor_add_one_eq hρ,
    gridX_apply, gridX_apply, Int.cast_add, Int.cast_one]
  have hne := hρ.ne'; field_simp; ring

theorem integrable_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) :
    MeasureTheory.Integrable (p1Basis ρ i) := by
  have hsupp : Function.support (p1Basis ρ i) ⊆ Set.Ioc (gridX ρ i - ρ) (gridX ρ i + ρ) :=
    (support_p1Basis hρ i).subset.trans Set.Ioo_subset_Ioc_self
  exact (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((continuous_p1Basis ρ i).intervalIntegrable _ _))

/-- Exact basis mass integral $\int_{\mathbb{R}} \beta_i(x)\,dx = \rho$ for `0 < ρ`. -/
theorem integral_p1Basis {ρ : ℝ} (hρ : 0 < ρ) (i : ℤ) : ∫ x, p1Basis ρ i x = ρ := by
  set x₀ := gridX ρ i
  have hsupp : Function.support (p1Basis ρ i) ⊆ Set.Ioc (x₀ - ρ) (x₀ + ρ) :=
    (support_p1Basis hρ i).subset.trans Set.Ioo_subset_Ioc_self
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_p1Basis ρ i).intervalIntegrable (x₀ - ρ) x₀)
      ((continuous_p1Basis ρ i).intervalIntegrable x₀ (x₀ + ρ))]
  have hleft_congr : ∫ x in (x₀ - ρ)..x₀, p1Basis ρ i x =
      ∫ x in (x₀ - ρ)..x₀, (1 + (x - x₀) / ρ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [p1Basis_apply, show gridX ρ i = x₀ from rfl, abs_of_nonpos (by linarith [hx.2]),
      show -(x - x₀) / ρ = (x₀ - x) / ρ by ring,
      max_eq_left (by linarith [(div_le_one hρ).mpr (by linarith [hx.1] : x₀ - x ≤ ρ)])]
    ring
  have hright_congr : ∫ x in x₀..(x₀ + ρ), p1Basis ρ i x =
      ∫ x in x₀..(x₀ + ρ), (1 - (x - x₀) / ρ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [p1Basis_apply, show gridX ρ i = x₀ from rfl, abs_of_nonneg (by linarith [hx.1]),
      max_eq_left (by linarith [(div_le_one hρ).mpr (by linarith [hx.2] : x - x₀ ≤ ρ)])]
  let FL : ℝ → ℝ := fun x ↦ x + (x - x₀) ^ 2 / (2 * ρ)
  let FR : ℝ → ℝ := fun x ↦ x - (x - x₀) ^ 2 / (2 * ρ)
  have hFL : ∀ x ∈ Set.uIcc (x₀ - ρ) x₀, HasDerivAt FL (1 + (x - x₀) / ρ) x := fun x _ ↦
    ((hasDerivAt_id' x).add
      ((((hasDerivAt_id' x).sub_const x₀).pow 2).div_const (2 * ρ))).congr_deriv
      (by have hne := hρ.ne'; field_simp; ring)
  have hFR : ∀ x ∈ Set.uIcc x₀ (x₀ + ρ), HasDerivAt FR (1 - (x - x₀) / ρ) x := fun x _ ↦
    ((hasDerivAt_id' x).sub
      ((((hasDerivAt_id' x).sub_const x₀).pow 2).div_const (2 * ρ))).congr_deriv
      (by have hne := hρ.ne'; field_simp; ring)
  rw [hleft_congr, hright_congr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFL
      ((by fun_prop : Continuous fun x ↦ 1 + (x - x₀) / ρ).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFR
      ((by fun_prop : Continuous fun x ↦ 1 - (x - x₀) / ρ).intervalIntegrable _ _)]
  dsimp only [FL, FR]; have hne := hρ.ne'; field_simp; ring

private lemma avg_exp_le_exp_sq_div_two (s : ℝ) :
    (Real.exp s + Real.exp (-s)) / 2 ≤ Real.exp (s ^ 2 / 2) := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 s with hs | hs
    · exact hpos s hs
    · simpa only [neg_neg, neg_sq, add_comm (Real.exp (-s))] using hpos (-s) (neg_nonneg.mpr hs)
  intro t ht
  let sh : ℝ → ℝ := fun u ↦ (Real.exp u - Real.exp (-u)) / 2
  let ch : ℝ → ℝ := fun u ↦ (Real.exp u + Real.exp (-u)) / 2
  have hsh_deriv : ∀ u : ℝ, HasDerivAt sh (ch u) u := fun u ↦
    (((Real.hasDerivAt_exp u).sub ((Real.hasDerivAt_exp (-u)).comp u
      (hasDerivAt_id' u).neg)).div_const 2).congr_deriv (by dsimp only [ch]; ring)
  have hch_deriv : ∀ u : ℝ, HasDerivAt ch (sh u) u := fun u ↦
    (((Real.hasDerivAt_exp u).add ((Real.hasDerivAt_exp (-u)).comp u
      (hasDerivAt_id' u).neg)).div_const 2).congr_deriv (by dsimp only [sh]; ring)
  let φ : ℝ → ℝ := fun u ↦ sh u - u * ch u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (-u * sh u) u := fun u ↦
    ((hsh_deriv u).sub ((hasDerivAt_id' u).mul (hch_deriv u))).congr_deriv (by ring)
  have hφ_diff : Differentiable ℝ φ := fun u ↦ (hφ_deriv u).differentiableAt
  have hφ_anti : AntitoneOn φ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ_diff.continuous.continuousOn
      hφ_diff.differentiableOn fun u hu ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hu; rw [(hφ_deriv u).deriv]
        have hsh_pos : 0 ≤ sh u := by
          dsimp only [sh]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
        nlinarith
  have hφ_le : ∀ u : ℝ, 0 ≤ u → φ u ≤ 0 := fun u hu ↦ by
    simpa [φ, sh, ch] using hφ_anti (Set.mem_Ici.mpr le_rfl) hu hu
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 2)) * ch u
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (Real.exp (-(u ^ 2 / 2)) * φ u) u := fun u ↦ by
    have hp : HasDerivAt (fun v : ℝ ↦ -(v ^ 2 / 2)) (-u) u :=
      (((hasDerivAt_pow 2 u).div_const 2).neg).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp u hp).mul (hch_deriv u)).congr_deriv (by dsimp [φ]; ring)
  have hψ_diff : Differentiable ℝ ψ := fun u ↦ (hψ_deriv u).differentiableAt
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_diff.continuous.continuousOn
      hψ_diff.differentiableOn fun u hu ↦ by
        rw [interior_Ici] at hu; rw [(hψ_deriv u).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hφ_le u hu.le)
  have hle1 : ψ t ≤ 1 := by
    simpa [show ψ 0 = 1 by simp [ψ, ch]] using hψ_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg (t ^ 2 / 2))
  dsimp only [ψ, ch] at hmul
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul

private lemma hoeffding_two_point_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s : ℝ) :
    (1 - θ) * Real.exp (-θ * s) + θ * Real.exp ((1 - θ) * s) ≤ Real.exp (s ^ 2 / 2) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · set a : ℝ := |s|
    have ha : 0 < a := abs_pos.mpr hs
    have hsec : ∀ z : ℝ, |z| ≤ a →
        Real.exp z ≤ ((a - z) / (2 * a)) * Real.exp (-a) +
          ((a + z) / (2 * a)) * Real.exp a := fun z hz ↦ by
      have hz_lu := abs_le.mp hz
      have hw1 : 0 ≤ (a - z) / (2 * a) := div_nonneg (by linarith [hz_lu.2]) (by positivity)
      have hw2 : 0 ≤ (a + z) / (2 * a) := div_nonneg (by linarith [hz_lu.1]) (by positivity)
      have hsum : (a - z) / (2 * a) + (a + z) / (2 * a) = 1 := by
        have hne := ha.ne'; field_simp; ring
      have hcomb : ((a - z) / (2 * a)) * (-a) + ((a + z) / (2 * a)) * a = z := by
        have hne := ha.ne'; field_simp; ring
      have hconv := convexOn_exp.2 (x := -a) trivial (y := a) trivial hw1 hw2 hsum
      rwa [smul_eq_mul, smul_eq_mul, hcomb] at hconv
    have hz1 : |-θ * s| ≤ a := by
      rw [abs_mul, abs_neg, abs_of_nonneg hθ0]; exact mul_le_of_le_one_left ha.le hθ1
    have hz2 : |(1 - θ) * s| ≤ a := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_of_le_one_left ha.le (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (hsec (-θ * s) hz1) (sub_nonneg.mpr hθ1)
    have h2 := mul_le_mul_of_nonneg_left (hsec ((1 - θ) * s) hz2) hθ0
    have hsum_rhs : (1 - θ) * (((a - -θ * s) / (2 * a)) * Real.exp (-a) +
          ((a + -θ * s) / (2 * a)) * Real.exp a) +
        θ * (((a - (1 - θ) * s) / (2 * a)) * Real.exp (-a) +
          ((a + (1 - θ) * s) / (2 * a)) * Real.exp a) = (Real.exp a + Real.exp (-a)) / 2 := by
      have hne := ha.ne'; field_simp; ring
    exact (by linarith : (1 - θ) * Real.exp (-θ * s) + θ * Real.exp ((1 - θ) * s) ≤
      (Real.exp a + Real.exp (-a)) / 2).trans
      ((avg_exp_le_exp_sq_div_two a).trans_eq (by rw [sq_abs]))

/-- Exponential moment inequality $\sum_{i \in \mathbb{Z}} e^{\lambda x_i} \beta_i(y) \le
e^{\lambda y + \lambda^2 \rho^2 / 2}$ for `0 < ρ`. -/
theorem tsum_exp_mul_p1Basis_le {ρ : ℝ} (hρ : 0 < ρ) (lam y : ℝ) :
    ∑' i : ℤ, Real.exp (lam * gridX ρ i) * p1Basis ρ i y ≤
      Real.exp (lam * y + lam ^ 2 * ρ ^ 2 / 2) := by
  rw [tsum_mul_p1Basis hρ (fun i ↦ Real.exp (lam * gridX ρ i)) y]
  set m : ℤ := ⌊y / ρ⌋
  set θ : ℝ := y / ρ - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le (y / ρ))
  have hθ1 : θ ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y / ρ))).le
  have hy_decomp : y = gridX ρ m + θ * ρ := by
    simp only [θ, gridX_apply]; have hne := hρ.ne'; field_simp; ring
  have hexp0 : Real.exp (lam * gridX ρ m) = Real.exp (lam * y) * Real.exp (-θ * (lam * ρ)) := by
    rw [← Real.exp_add]; congr 1; rw [hy_decomp]; ring
  have hexp1 : Real.exp (lam * gridX ρ (m + 1)) =
      Real.exp (lam * y) * Real.exp ((1 - θ) * (lam * ρ)) := by
    rw [← Real.exp_add]; congr 1
    rw [hy_decomp, gridX_apply, gridX_apply, Int.cast_add, Int.cast_one]; ring
  rw [p1Basis_floor_eq hρ y, p1Basis_floor_add_one_eq hρ y, hexp0, hexp1,
    show Real.exp (lam * y) * Real.exp (-θ * (lam * ρ)) * (1 - θ) +
      Real.exp (lam * y) * Real.exp ((1 - θ) * (lam * ρ)) * θ =
      Real.exp (lam * y) * ((1 - θ) * Real.exp (-θ * (lam * ρ)) +
        θ * Real.exp ((1 - θ) * (lam * ρ))) by ring,
    Real.exp_add, show lam ^ 2 * ρ ^ 2 / 2 = (lam * ρ) ^ 2 / 2 by ring]
  exact mul_le_mul_of_nonneg_left (hoeffding_two_point_bound hθ0 hθ1 (lam * ρ))
    (Real.exp_nonneg (lam * y))

/-! ### Section 3: Piecewise Linear ($\mathbb{P}_1$) Spatial Grid Interpolator -/

/-- Piecewise linear $\mathbb{P}_1$ grid interpolator
$I[v](x) = \sum_{i \in \mathbb{Z}} v_i \beta_i(x)$. -/
noncomputable def p1Interp (ρ : ℝ) (v : ℤ → ℝ) (x : ℝ) : ℝ := ∑' i : ℤ, v i * p1Basis ρ i x
theorem p1Interp_def (ρ : ℝ) (v : ℤ → ℝ) :
    p1Interp ρ v = fun x : ℝ ↦ ∑' i : ℤ, v i * p1Basis ρ i x := rfl
theorem p1Interp_apply (ρ : ℝ) (v : ℤ → ℝ) (x : ℝ) :
    p1Interp ρ v x = ∑' i : ℤ, v i * p1Basis ρ i x := rfl

theorem p1Interp_eq_cell {ρ : ℝ} (hρ : 0 < ρ) (v : ℤ → ℝ) (x : ℝ) :
    p1Interp ρ v x =
      v ⌊x / ρ⌋ * p1Basis ρ ⌊x / ρ⌋ x + v (⌊x / ρ⌋ + 1) * p1Basis ρ (⌊x / ρ⌋ + 1) x :=
  tsum_mul_p1Basis hρ v x

/-- Bridge identifying `p1Interp ρ v x` with `NumericalAnalysis.linearGridInterp ρ v x` (`0 < ρ`).
-/
theorem p1Interp_eq_linearGridInterp {ρ : ℝ} (hρ : 0 < ρ) (v : ℤ → ℝ) (x : ℝ) :
    p1Interp ρ v x = NumericalAnalysis.linearGridInterp ρ v x := by
  rw [p1Interp_eq_cell hρ, p1Basis_floor_eq hρ, p1Basis_floor_add_one_eq hρ,
    NumericalAnalysis.linearGridInterp_apply, NumericalAnalysis.gridLocalCoord_apply,
    NumericalAnalysis.gridCellIndex_apply]; ring

theorem p1Interp_gridX {ρ : ℝ} (hρ : 0 < ρ) (v : ℤ → ℝ) (i : ℤ) :
    p1Interp ρ v (gridX ρ i) = v i := by
  rw [p1Interp_eq_linearGridInterp hρ, gridX_eq_uniformGridNode]
  exact NumericalAnalysis.isNodalGridInterpolator_linearGridInterp hρ.ne' v i

@[simp, grind =] theorem p1Interp_zero (ρ : ℝ) (x : ℝ) : p1Interp ρ (0 : ℤ → ℝ) x = 0 := by
  simp [p1Interp_apply]

theorem p1Interp_smul (ρ c : ℝ) (v : ℤ → ℝ) (x : ℝ) :
    p1Interp ρ (c • v) x = c * p1Interp ρ v x := by
  simp only [p1Interp_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact tsum_mul_left

theorem p1Interp_neg (ρ : ℝ) (v : ℤ → ℝ) (x : ℝ) : p1Interp ρ (-v) x = -p1Interp ρ v x := by
  simpa using p1Interp_smul ρ (-1) v x

theorem p1Interp_add {ρ : ℝ} (hρ : 0 < ρ) (u v : ℤ → ℝ) (x : ℝ) :
    p1Interp ρ (u + v) x = p1Interp ρ u x + p1Interp ρ v x := by
  rw [p1Interp_eq_linearGridInterp hρ, p1Interp_eq_linearGridInterp hρ,
    p1Interp_eq_linearGridInterp hρ]
  simpa using NumericalAnalysis.isLinearGridInterpolator_linearGridInterp ρ 1 1 u v x

theorem p1Interp_sub {ρ : ℝ} (hρ : 0 < ρ) (u v : ℤ → ℝ) (x : ℝ) :
    p1Interp ρ (u - v) x = p1Interp ρ u x - p1Interp ρ v x := by
  rw [p1Interp_eq_linearGridInterp hρ, p1Interp_eq_linearGridInterp hρ,
    p1Interp_eq_linearGridInterp hρ]
  exact (NumericalAnalysis.isLinearGridInterpolator_linearGridInterp ρ).sub u v x

theorem p1Interp_const {ρ : ℝ} (hρ : 0 < ρ) (K x : ℝ) : p1Interp ρ (fun _ ↦ K) x = K := by
  rw [p1Interp_eq_linearGridInterp hρ]
  exact NumericalAnalysis.isConstantPreservingInterpolator_linearGridInterp ρ K x

theorem p1Interp_add_const {ρ : ℝ} (hρ : 0 < ρ) (v : ℤ → ℝ) (K x : ℝ) :
    p1Interp ρ (fun i ↦ v i + K) x = p1Interp ρ v x + K := by
  change p1Interp ρ (v + fun _ ↦ K) x = p1Interp ρ v x + K
  rw [p1Interp_add hρ, p1Interp_const hρ]

theorem p1Interp_affine {ρ : ℝ} (hρ : 0 < ρ) (a b x : ℝ) :
    p1Interp ρ (fun i ↦ a * gridX ρ i + b) x = a * x + b := by
  have hsplit : (fun i : ℤ ↦ a * gridX ρ i + b) = a • gridX ρ + fun _ ↦ b := by ext i; simp
  rw [hsplit, p1Interp_add hρ, p1Interp_smul, p1Interp_const hρ, p1Interp_apply,
    tsum_gridX_mul_p1Basis hρ]

theorem p1Interp_mono {ρ : ℝ} (hρ : 0 < ρ) {u v : ℤ → ℝ} (huv : u ≤ v) (x : ℝ) :
    p1Interp ρ u x ≤ p1Interp ρ v x := by
  rw [p1Interp_eq_linearGridInterp hρ, p1Interp_eq_linearGridInterp hρ]
  exact NumericalAnalysis.isMonotoneGridInterpolator_linearGridInterp ρ huv x

theorem le_p1Interp_of_forall_le {ρ m : ℝ} (hρ : 0 < ρ) {v : ℤ → ℝ}
    (hv : ∀ j : ℤ, m ≤ v j) (x : ℝ) : m ≤ p1Interp ρ v x := by
  rw [← p1Interp_const hρ m x]; exact p1Interp_mono hρ hv x

theorem p1Interp_le_of_forall_le {ρ M : ℝ} (hρ : 0 < ρ) {v : ℤ → ℝ}
    (hv : ∀ j : ℤ, v j ≤ M) (x : ℝ) : p1Interp ρ v x ≤ M := by
  rw [← p1Interp_const hρ M x]; exact p1Interp_mono hρ hv x

theorem csInf_range_le_p1Interp {ρ : ℝ} (hρ : 0 < ρ) {v : ℤ → ℝ}
    (hbdd : BddBelow (Set.range v)) (x : ℝ) : sInf (Set.range v) ≤ p1Interp ρ v x :=
  le_p1Interp_of_forall_le hρ (fun j ↦ csInf_le hbdd ⟨j, rfl⟩) x

theorem abs_p1Interp_sub_le {ρ C : ℝ} (hρ : 0 < ρ) {u v : ℤ → ℝ}
    (huv : ∀ j : ℤ, |u j - v j| ≤ C) (x : ℝ) : |p1Interp ρ u x - p1Interp ρ v x| ≤ C := by
  rw [p1Interp_eq_linearGridInterp hρ, p1Interp_eq_linearGridInterp hρ]
  exact NumericalAnalysis.abs_linearGridInterp_sub_le ρ huv x

theorem continuous_p1Interp {ρ : ℝ} (hρ : 0 < ρ) (v : ℤ → ℝ) : Continuous (p1Interp ρ v) := by
  rw [funext (p1Interp_eq_linearGridInterp hρ v)]
  exact NumericalAnalysis.continuous_linearGridInterp hρ v

/-- Global Lipschitz preservation of `p1Interp ρ v` from a spatial grid Lipschitz bound. -/
theorem abs_p1Interp_sub_le_of_gridLipschitz {ρ L : ℝ} (hρ : 0 < ρ) {v : ℤ → ℝ}
    (hv : ∀ i j : ℤ, |v i - v j| ≤ L * |gridX ρ i - gridX ρ j|) (x y : ℝ) :
    |p1Interp ρ v x - p1Interp ρ v y| ≤ L * |x - y| := by
  suffices hord : ∀ a b : ℝ, a ≤ b → |p1Interp ρ v b - p1Interp ρ v a| ≤ L * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hord x y hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hord y x hyx
  have hcell_val : ∀ k : ℤ, ∀ z : ℝ, gridX ρ k ≤ z → z ≤ gridX ρ (k + 1) →
      p1Interp ρ v z = v k + ((z - gridX ρ k) / ρ) * (v (k + 1) - v k) := fun k z hlo hhi ↦ by
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · rw [p1Interp_gridX hρ]; simp only [gridX_apply, Int.cast_add, Int.cast_one]
      have hne := hρ.ne'; field_simp; ring
    · have hk : ⌊z / ρ⌋ = k := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hρ).mpr hlo, (div_lt_iff₀ hρ).mpr (by
          simpa only [gridX_apply, Int.cast_add, Int.cast_one, add_mul, one_mul] using hlt)⟩
      rw [p1Interp_eq_cell hρ, p1Basis_floor_eq hρ, p1Basis_floor_add_one_eq hρ, hk, gridX_apply]
      have hne := hρ.ne'; field_simp; ring
  have hcell_lip : ∀ k : ℤ, ∀ a b : ℝ, gridX ρ k ≤ a → a ≤ b → b ≤ gridX ρ (k + 1) →
      |p1Interp ρ v b - p1Interp ρ v a| ≤ L * (b - a) := fun k a b hka hab hbk ↦ by
    have hk := hv (k + 1) k
    rw [abs_gridX_sub_of_nonneg hρ.le, add_sub_cancel_left, Int.cast_one, abs_one, one_mul] at hk
    rw [hcell_val k a hka (hab.trans hbk), hcell_val k b (hka.trans hab) hbk,
      show (v k + (b - gridX ρ k) / ρ * (v (k + 1) - v k)) -
        (v k + (a - gridX ρ k) / ρ * (v (k + 1) - v k)) =
        ((b - a) / ρ) * (v (k + 1) - v k) by have hne := hρ.ne'; field_simp; ring,
      abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hρ.le)]
    exact (mul_le_mul_of_nonneg_left hk
      (div_nonneg (sub_nonneg.mpr hab) hρ.le)).trans_eq (by have hne := hρ.ne'; field_simp)
  intro a b hab
  set m : ℤ := ⌊a / ρ⌋
  set n : ℤ := ⌊b / ρ⌋
  have hma : gridX ρ m ≤ a := (le_div_iff₀ hρ).mp (Int.floor_le (a / ρ))
  have ham1 : a ≤ gridX ρ (m + 1) := by
    rw [gridX_apply, Int.cast_add, Int.cast_one]
    exact ((div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (a / ρ))).le
  have hnb : gridX ρ n ≤ b := (le_div_iff₀ hρ).mp (Int.floor_le (b / ρ))
  have hbn1 : b ≤ gridX ρ (n + 1) := by
    rw [gridX_apply, Int.cast_add, Int.cast_one]
    exact ((div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (b / ρ))).le
  rcases eq_or_lt_of_le (Int.floor_mono ((div_le_div_iff_of_pos_right hρ).mpr hab)) with heq | hlt
  · have hn_eq : n = m := heq.symm
    rw [hn_eq] at hbn1; exact hcell_lip m a b hma hab hbn1
  · set z₁ := gridX ρ (m + 1)
    set z₂ := gridX ρ n
    have hz₁₂ : z₁ ≤ z₂ := by
      rcases eq_or_lt_of_le (show m + 1 ≤ n from hlt) with h1 | h1
      · exact (congrArg (gridX ρ) h1).le
      · exact (gridX_strictMono hρ h1).le
    have h1 := hcell_lip m a z₁ hma ham1 le_rfl
    have h2 : |p1Interp ρ v z₂ - p1Interp ρ v z₁| ≤ L * (z₂ - z₁) := by
      rw [p1Interp_gridX hρ, p1Interp_gridX hρ]
      exact (hv n (m + 1)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hz₁₂)])
    have h3 := hcell_lip n z₂ b le_rfl hnb hbn1
    have ht1 := abs_add_le (p1Interp ρ v b - p1Interp ρ v z₂)
      ((p1Interp ρ v z₂ - p1Interp ρ v z₁) + (p1Interp ρ v z₁ - p1Interp ρ v a))
    have ht2 := abs_add_le (p1Interp ρ v z₂ - p1Interp ρ v z₁) (p1Interp ρ v z₁ - p1Interp ρ v a)
    rw [show p1Interp ρ v b - p1Interp ρ v a = (p1Interp ρ v b - p1Interp ρ v z₂) +
      ((p1Interp ρ v z₂ - p1Interp ρ v z₁) + (p1Interp ρ v z₁ - p1Interp ρ v a)) by ring]
    linarith

theorem lipschitzWith_p1Interp_of_gridLipschitz {ρ : ℝ} {L : NNReal} (hρ : 0 < ρ) {v : ℤ → ℝ}
    (hv : ∀ i j : ℤ, |v i - v j| ≤ (L : ℝ) * |gridX ρ i - gridX ρ j|) :
    LipschitzWith L (p1Interp ρ v) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq] using abs_p1Interp_sub_le_of_gridLipschitz hρ hv x y

/-- First-order $O(\rho)$ interpolation error for an `L`-Lipschitz function `f : ℝ → ℝ`. -/
theorem abs_p1Interp_sub_le_of_lip {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ∀ y z : ℝ, |f y - f z| ≤ L * |y - z|) (x : ℝ) :
    |p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x| ≤ L * ρ := by
  set m : ℤ := ⌊x / ρ⌋
  have hlo : gridX ρ m ≤ x := (le_div_iff₀ hρ).mp (Int.floor_le (x / ρ))
  have hhi : x < gridX ρ m + ρ := by
    simpa only [gridX_apply, add_mul, one_mul] using (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one _)
  have hstep : gridX ρ (m + 1) = gridX ρ m + ρ := by
    simp only [gridX_apply, Int.cast_add, Int.cast_one]; ring
  have hb0 := p1Basis_nonneg ρ m x
  have hb1 := p1Basis_nonneg ρ (m + 1) x
  have hsum := p1Basis_floor_add_p1Basis_floor_add_one hρ x
  have hid : p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x =
      (f (gridX ρ m) - f x) * p1Basis ρ m x +
        (f (gridX ρ (m + 1)) - f x) * p1Basis ρ (m + 1) x := by
    rw [p1Interp_eq_cell hρ]
    linarith [show f x = f x * (p1Basis ρ m x + p1Basis ρ (m + 1) x) by rw [hsum, mul_one],
      show f x * (p1Basis ρ m x + p1Basis ρ (m + 1) x) =
        f x * p1Basis ρ m x + f x * p1Basis ρ (m + 1) x by ring]
  have hd0 : |f (gridX ρ m) - f x| ≤ L * ρ :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith)]; linarith) hL)
  have hd1 : |f (gridX ρ (m + 1)) - f x| ≤ L * ρ :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [hstep, abs_of_pos (by linarith)]; linarith) hL)
  have htri := abs_add_le ((f (gridX ρ m) - f x) * p1Basis ρ m x)
    ((f (gridX ρ (m + 1)) - f x) * p1Basis ρ (m + 1) x)
  rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1] at htri
  rw [hid]
  calc |(f (gridX ρ m) - f x) * p1Basis ρ m x + (f (gridX ρ (m + 1)) - f x) * p1Basis ρ (m + 1) x|
      ≤ |f (gridX ρ m) - f x| * p1Basis ρ m x + |f (gridX ρ (m + 1)) - f x| * p1Basis ρ (m + 1) x :=
        htri
    _ ≤ (L * ρ) * p1Basis ρ m x + (L * ρ) * p1Basis ρ (m + 1) x := by
        linarith [mul_le_mul_of_nonneg_right hd0 hb0, mul_le_mul_of_nonneg_right hd1 hb1]
    _ = L * ρ := by rw [← mul_add, hsum, mul_one]

theorem abs_p1Interp_sub_le_of_lipschitzWith {ρ : ℝ} (hρ : 0 < ρ) {L : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzWith L f) (x : ℝ) :
    |p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x| ≤ (L : ℝ) * ρ :=
  abs_p1Interp_sub_le_of_lip hρ L.coe_nonneg
    (fun y z ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul y z) x

theorem abs_p1Interp_sub_le_c2_cell {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M) {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (x : ℝ)
    (hM : ∀ y ∈ Set.Icc (gridX ρ ⌊x / ρ⌋) (gridX ρ (⌊x / ρ⌋ + 1)), |deriv (deriv f) y| ≤ M) :
    |p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x| ≤ (1 / 4 : ℝ) * M * ρ ^ 2 := by
  set m : ℤ := ⌊x / ρ⌋
  set x₀ : ℝ := gridX ρ m
  set x₁ : ℝ := gridX ρ (m + 1)
  have hstep : x₁ = x₀ + ρ := by simp only [x₀, x₁, gridX_apply, Int.cast_add, Int.cast_one]; ring
  set θ : ℝ := x / ρ - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le (x / ρ))
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x / ρ))
  have hx_eq : x = x₀ + θ * ρ := by
    simp only [x₀, θ, gridX_apply]; have hne := hρ.ne'; field_simp; ring
  rcases eq_or_lt_of_le hθ0 with hθ_zero | hθ_pos
  · rw [show x = x₀ by rw [hx_eq, ← hθ_zero]; ring,
      p1Interp_gridX hρ (fun i ↦ f (gridX ρ i)) m, sub_self, abs_zero]; positivity
  · have hx₀_lt : x₀ < x := by rw [hx_eq]; linarith [mul_pos hθ_pos hρ]
    have hx_lt₁ : x < x₁ := by rw [hx_eq, hstep]; linarith [mul_lt_mul_of_pos_right hθ1 hρ]
    obtain ⟨c₁, hc₁, hdc₁⟩ :=
      exists_deriv_eq_slope f hx₀_lt hf1.continuous.continuousOn hf1.differentiableOn
    obtain ⟨c₂, hc₂, hdc₂⟩ :=
      exists_deriv_eq_slope f hx_lt₁ hf1.continuous.continuousOn hf1.differentiableOn
    have hs1 : f x - f x₀ = deriv f c₁ * (θ * ρ) := by
      have h := (eq_div_iff (sub_ne_zero.mpr hx₀_lt.ne')).mp hdc₁
      rw [show x - x₀ = θ * ρ by rw [hx_eq]; ring] at h; exact h.symm
    have hs2 : f x₁ - f x = deriv f c₂ * ((1 - θ) * ρ) := by
      have h := (eq_div_iff (sub_ne_zero.mpr hx_lt₁.ne')).mp hdc₂
      rw [show x₁ - x = (1 - θ) * ρ by rw [hx_eq, hstep]; ring] at h; exact h.symm
    have herr : p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x =
        (θ * (1 - θ) * ρ) * (deriv f c₂ - deriv f c₁) := by
      rw [p1Interp_eq_cell hρ, p1Basis_floor_eq hρ, p1Basis_floor_add_one_eq hρ]
      change f x₀ * (1 - θ) + f x₁ * θ - f x = (θ * (1 - θ) * ρ) * (deriv f c₂ - deriv f c₁)
      linear_combination -(1 - θ) * hs1 + θ * hs2
    have hc₁_mem : c₁ ∈ Set.Icc x₀ x₁ := ⟨hc₁.1.le, hc₁.2.le.trans hx_lt₁.le⟩
    have hc₂_mem : c₂ ∈ Set.Icc x₀ x₁ := ⟨hx₀_lt.le.trans hc₂.1.le, hc₂.2.le⟩
    have hd_lip : |deriv f c₂ - deriv f c₁| ≤ M * ρ := by
      have hmvt : |deriv f c₂ - deriv f c₁| ≤ M * |c₂ - c₁| := by
        simpa only [Real.norm_eq_abs] using
          (convex_Icc x₀ x₁).norm_image_sub_le_of_norm_deriv_le (f := deriv f)
            (fun y _ ↦ hf2 y)
            (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hM y hy) hc₁_mem hc₂_mem
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_pos (sub_pos.mpr (hc₁.2.trans hc₂.1))]; linarith [hc₁.1, hc₂.2, hstep]) hM0)
    have hθ_nn : 0 ≤ θ * (1 - θ) * ρ := by positivity
    have hθ_ub : θ * (1 - θ) * ρ ≤ (1 / 4 : ℝ) * ρ :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (θ - 1 / 2)]) hρ.le
    rw [herr, abs_mul, abs_of_nonneg hθ_nn]
    exact (mul_le_mul hθ_ub hd_lip (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Global second-order $O(\rho^2)$ $\mathbb{P}_1$ interpolation error: for `0 < ρ` and
`f ∈ C^2(ℝ)` with `|iteratedDeriv 2 f y| ≤ M` everywhere,
`|p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x| ≤ (1 / 8) * M * ρ ^ 2`. -/
theorem abs_p1Interp_sub_le_c2 {ρ M : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ y : ℝ, |iteratedDeriv 2 f y| ≤ M) (x : ℝ) :
    |p1Interp ρ (fun i ↦ f (gridX ρ i)) x - f x| ≤ (1 / 8 : ℝ) * M * ρ ^ 2 := by
  rw [p1Interp_eq_linearGridInterp hρ, abs_sub_comm]
  exact NumericalAnalysis.abs_sub_linearGridInterp_le hρ hf hM x

/-! ### Section 4: Discrete Hamilton-Jacobi, Transport, Price Update, and Algorithm -/

/-- One-step Semi-Lagrangian control objective
$g_{i,k}(\alpha) = I[u_{k+1}](y_i(\alpha)) + h (l_0(\alpha) + V(x_i) + \varpi_k \alpha)$. -/
noncomputable def slObjective (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ)
    (i : ℤ) (α : ℝ) : ℝ :=
  p1Interp ρ uNext (charFoot ρ h i α) + h * (l₀ α + V (gridX ρ i) + ϖk * α)
theorem slObjective_def (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    slObjective l₀ V ρ h ϖk uNext i =
      fun α : ℝ ↦ p1Interp ρ uNext (charFoot ρ h i α) + h * (l₀ α + V (gridX ρ i) + ϖk * α) := rfl
theorem slObjective_apply (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) (α : ℝ) :
    slObjective l₀ V ρ h ϖk uNext i α =
      p1Interp ρ uNext (charFoot ρ h i α) + h * (l₀ α + V (gridX ρ i) + ϖk * α) := rfl

/-- Identification of `slObjective` with the continuous `runningCost` evaluated at `(x_i, t_k)`. -/
theorem slObjective_eq_runningCost (l₀ V ϖ : ℝ → ℝ) (ρ h : ℝ) (uNext : ℤ → ℝ)
    (i : ℤ) (k : ℕ) (α : ℝ) :
    slObjective l₀ V ρ h (ϖ (gridT h k)) uNext i α =
      p1Interp ρ uNext (charFoot ρ h i α) + h * runningCost l₀ V ϖ (gridX ρ i) (gridT h k) α := by
  rw [slObjective_apply, runningCost_apply]

/-- Identification of `slObjective` with `runningCost` for a constant price scalar `ϖk`. -/
theorem slObjective_eq_runningCost_const (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ)
    (i : ℤ) (α : ℝ) :
    slObjective l₀ V ρ h ϖk uNext i α =
      p1Interp ρ uNext (charFoot ρ h i α) + h * runningCost l₀ V (fun _ ↦ ϖk) (gridX ρ i) 0 α := by
  rw [slObjective_apply, runningCost_apply]

/-- Evaluation of `slObjective` at zero control `α = 0` when `0 < ρ`. -/
theorem slObjective_zero {ρ : ℝ} (hρ : 0 < ρ) (l₀ V : ℝ → ℝ) (h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    slObjective l₀ V ρ h ϖk uNext i 0 = uNext i + h * (l₀ 0 + V (gridX ρ i)) := by
  rw [slObjective_apply, charFoot_zero, p1Interp_gridX hρ, mul_zero, add_zero]

/-- Constant translation of `uNext` shifts `slObjective` by `K` when `0 < ρ`. -/
theorem slObjective_add_const {ρ : ℝ} (hρ : 0 < ρ) (l₀ V : ℝ → ℝ) (h ϖk K : ℝ)
    (uNext : ℤ → ℝ) (i : ℤ) (α : ℝ) :
    slObjective l₀ V ρ h ϖk (fun j ↦ uNext j + K) i α =
      slObjective l₀ V ρ h ϖk uNext i α + K := by
  rw [slObjective_apply, slObjective_apply, p1Interp_add_const hρ]; ring

/-- Price-cancellation identity $g_{i,k}(\alpha; \varpi_1) - h \varpi_1 \alpha =
g_{i,k}(\alpha; \varpi_2) - h \varpi_2 \alpha$ for a shared continuation grid `uNext`. -/
theorem slObjective_sub_price_mul (l₀ V : ℝ → ℝ) (ρ h ϖ₁ ϖ₂ : ℝ) (uNext : ℤ → ℝ)
    (i : ℤ) (α : ℝ) :
    slObjective l₀ V ρ h ϖ₁ uNext i α - h * ϖ₁ * α =
      slObjective l₀ V ρ h ϖ₂ uNext i α - h * ϖ₂ * α := by
  simp only [slObjective_apply]; ring

/-- Continuity of `α ↦ slObjective l₀ V ρ h ϖk uNext i α` when `Continuous l₀` and `0 < ρ`. -/
theorem continuous_slObjective {l₀ : ℝ → ℝ} {ρ : ℝ} (hl₀ : Continuous l₀) (hρ : 0 < ρ)
    (V : ℝ → ℝ) (h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    Continuous (slObjective l₀ V ρ h ϖk uNext i) := by
  rw [slObjective_def]
  have hfoot : Continuous (charFoot ρ h i) := by rw [charFoot_def]; fun_prop
  exact ((continuous_p1Interp hρ uNext).comp hfoot).add
    (continuous_const.mul ((hl₀.add continuous_const).add (continuous_const.mul continuous_id)))

/-- Discrete Semi-Lagrangian dynamic programming operator
$S_{\rho,h}(u_{k+1}, i, k) = \inf_{\alpha \in \mathbb{R}} g_{i,k}(\alpha)$. -/
noncomputable def slStepOp (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) : ℝ :=
  sInf (Set.range (slObjective l₀ V ρ h ϖk uNext i))
theorem slStepOp_def (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) :
    slStepOp l₀ V ρ h ϖk uNext =
      fun i : ℤ ↦ sInf (Set.range (slObjective l₀ V ρ h ϖk uNext i)) := rfl
theorem slStepOp_apply (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    slStepOp l₀ V ρ h ϖk uNext i = sInf (Set.range (slObjective l₀ V ρ h ϖk uNext i)) := rfl

/-- Pointwise optimality bound `slStepOp ≤ slObjective ... α` when `slObjective` is bounded
below. -/
theorem slStepOp_le_slObjective {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ} {uNext : ℤ → ℝ} {i : ℤ}
    (hbdd : BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i))) (α : ℝ) :
    slStepOp l₀ V ρ h ϖk uNext i ≤ slObjective l₀ V ρ h ϖk uNext i α := by
  rw [slStepOp_apply]; exact csInf_le hbdd ⟨α, rfl⟩

/-- Zero-control upper bound `slStepOp ... i ≤ uNext i + h * (l₀ 0 + V (gridX ρ i))` for `0 < ρ`
when `slObjective` is bounded below. -/
theorem slStepOp_le_zero_control {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ} {uNext : ℤ → ℝ} {i : ℤ}
    (hρ : 0 < ρ) (hbdd : BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i))) :
    slStepOp l₀ V ρ h ϖk uNext i ≤ uNext i + h * (l₀ 0 + V (gridX ρ i)) :=
  (slStepOp_le_slObjective hbdd 0).trans_eq (slObjective_zero hρ l₀ V h ϖk uNext i)

/-- Set of discrete optimal controls $\Lambda_{i,k}$ minimizing `slObjective` over `ℝ`. -/
def slMinimizerSet (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) : Set ℝ :=
  {α : ℝ | ∀ β : ℝ, slObjective l₀ V ρ h ϖk uNext i α ≤ slObjective l₀ V ρ h ϖk uNext i β}
theorem slMinimizerSet_def (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    slMinimizerSet l₀ V ρ h ϖk uNext i =
      {α : ℝ | ∀ β : ℝ, slObjective l₀ V ρ h ϖk uNext i α ≤ slObjective l₀ V ρ h ϖk uNext i β} :=
  rfl
@[simp, grind =] theorem mem_slMinimizerSet_iff {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ}
    {uNext : ℤ → ℝ} {i : ℤ} {α : ℝ} :
    α ∈ slMinimizerSet l₀ V ρ h ϖk uNext i ↔
      ∀ β : ℝ, slObjective l₀ V ρ h ϖk uNext i α ≤ slObjective l₀ V ρ h ϖk uNext i β := Iff.rfl

/-- Characterization of `slMinimizerSet` via boundedness below and attainment of `slStepOp`. -/
theorem mem_slMinimizerSet_iff_eq_slStepOp {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ}
    {uNext : ℤ → ℝ} {i : ℤ} {α : ℝ} :
    α ∈ slMinimizerSet l₀ V ρ h ϖk uNext i ↔
      BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i)) ∧
        slObjective l₀ V ρ h ϖk uNext i α = slStepOp l₀ V ρ h ϖk uNext i := by
  rw [mem_slMinimizerSet_iff, slStepOp_apply]
  constructor
  · intro hmin
    have hbdd : BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i)) :=
      ⟨slObjective l₀ V ρ h ϖk uNext i α, by rintro _ ⟨β, rfl⟩; exact hmin β⟩
    exact ⟨hbdd, le_antisymm
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨β, rfl⟩; exact hmin β))
      (csInf_le hbdd ⟨α, rfl⟩)⟩
  · rintro ⟨hbdd, heq⟩ β
    rw [heq]; exact csInf_le hbdd ⟨β, rfl⟩

/-- Closedness of `slMinimizerSet` whenever `Continuous l₀` and `0 < ρ`. -/
theorem isClosed_slMinimizerSet {l₀ : ℝ → ℝ} {ρ : ℝ} (hl₀ : Continuous l₀) (hρ : 0 < ρ)
    (V : ℝ → ℝ) (h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    IsClosed (slMinimizerSet l₀ V ρ h ϖk uNext i) := by
  have heq : slMinimizerSet l₀ V ρ h ϖk uNext i =
      ⋂ β : ℝ, {α : ℝ | slObjective l₀ V ρ h ϖk uNext i α ≤ slObjective l₀ V ρ h ϖk uNext i β} := by
    ext α; simp
  rw [heq]
  exact isClosed_iInter fun _ ↦
    isClosed_le (continuous_slObjective hl₀ hρ V h ϖk uNext i) continuous_const

/-- Canonical leftmost optimal control selector $\alpha^*_{i,k} = \inf \Lambda_{i,k}$. -/
noncomputable def slMinSelector (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) : ℝ :=
  sInf (slMinimizerSet l₀ V ρ h ϖk uNext i)
theorem slMinSelector_def (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) :
    slMinSelector l₀ V ρ h ϖk uNext =
      fun i : ℤ ↦ sInf (slMinimizerSet l₀ V ρ h ϖk uNext i) := rfl
theorem slMinSelector_apply (l₀ V : ℝ → ℝ) (ρ h ϖk : ℝ) (uNext : ℤ → ℝ) (i : ℤ) :
    slMinSelector l₀ V ρ h ϖk uNext i = sInf (slMinimizerSet l₀ V ρ h ϖk uNext i) := rfl

/-- When `slMinimizerSet` is nonempty and bounded below (`Continuous l₀`, `0 < ρ`),
`slMinSelector` is its least element (`IsLeast`). -/
theorem isLeast_slMinSelector {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ} {uNext : ℤ → ℝ} {i : ℤ}
    (hl₀ : Continuous l₀) (hρ : 0 < ρ)
    (hbdd : BddBelow (slMinimizerSet l₀ V ρ h ϖk uNext i))
    (hne : (slMinimizerSet l₀ V ρ h ϖk uNext i).Nonempty) :
    IsLeast (slMinimizerSet l₀ V ρ h ϖk uNext i) (slMinSelector l₀ V ρ h ϖk uNext i) := by
  rw [slMinSelector_apply]
  exact (isClosed_slMinimizerSet hl₀ hρ V h ϖk uNext i).isLeast_csInf hne hbdd

/-- Backward discrete Hamilton-Jacobi value grid `u : ℕ → ℤ → ℝ` with terminal condition
`u N i = uBar (gridX ρ i)` and backward recursion `u k i = slStepOp ... (u (k + 1)) i` for `k < N`.
-/
noncomputable def slValueGrid (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (ϖ : ℕ → ℝ)
    (k : ℕ) (i : ℤ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℤ → ℝ) (fun j ↦ uBar (gridX ρ j))
    (fun m prev ↦ slStepOp l₀ V ρ h (ϖ (N - (m + 1))) prev) (N - k)) i
theorem slValueGrid_def (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (ϖ : ℕ → ℝ) :
    slValueGrid l₀ V uBar ρ h N ϖ = fun k i ↦
      (Nat.rec (motive := fun _ ↦ ℤ → ℝ) (fun j ↦ uBar (gridX ρ j))
        (fun m prev ↦ slStepOp l₀ V ρ h (ϖ (N - (m + 1))) prev) (N - k)) i := rfl

/-- Terminal boundary condition `slValueGrid l₀ V uBar ρ h N ϖ N i = uBar (gridX ρ i)`. -/
@[simp, grind =] theorem slValueGrid_terminal (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (ϖ : ℕ → ℝ) (i : ℤ) :
    slValueGrid l₀ V uBar ρ h N ϖ N i = uBar (gridX ρ i) := by simp [slValueGrid]

/-- For `N ≤ k`, `slValueGrid` coincides with the terminal grid data `uBar (gridX ρ i)`. -/
theorem slValueGrid_of_ge (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) {N k : ℕ} (hk : N ≤ k)
    (ϖ : ℕ → ℝ) (i : ℤ) :
    slValueGrid l₀ V uBar ρ h N ϖ k i = uBar (gridX ρ i) := by
  simp [slValueGrid, Nat.sub_eq_zero_of_le hk]

/-- Backward dynamic programming step
`slValueGrid ... k i = slStepOp ... (slValueGrid ... (k + 1)) i` for `k < N`. -/
theorem slValueGrid_step (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) {N k : ℕ} (hk : k < N)
    (ϖ : ℕ → ℝ) (i : ℤ) :
    slValueGrid l₀ V uBar ρ h N ϖ k i =
      slStepOp l₀ V ρ h (ϖ k) (slValueGrid l₀ V uBar ρ h N ϖ (k + 1)) i := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  have hidx : N - ((N - (k + 1)) + 1) = k := by omega
  dsimp only [slValueGrid]
  rw [hsub]; dsimp only []; rw [hidx]; rfl

/-- Forward discrete Fokker-Planck transport step
$m_{i,k+1} = \sum_{j \in \mathbb{Z}} \beta_i(y_j(\alpha_{j,k})) m_{j,k}$. -/
noncomputable def slTransportStep (ρ h : ℝ) (αk mk : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, p1Basis ρ i (charFoot ρ h j (αk j)) * mk j
theorem slTransportStep_def (ρ h : ℝ) (αk mk : ℤ → ℝ) :
    slTransportStep ρ h αk mk =
      fun i : ℤ ↦ ∑' j : ℤ, p1Basis ρ i (charFoot ρ h j (αk j)) * mk j := rfl
theorem slTransportStep_apply (ρ h : ℝ) (αk mk : ℤ → ℝ) (i : ℤ) :
    slTransportStep ρ h αk mk i = ∑' j : ℤ, p1Basis ρ i (charFoot ρ h j (αk j)) * mk j := rfl

/-- Absolute summability of the discrete transport series for every control `αk : ℤ → ℝ` whenever
`0 ≤ ρ` and `Summable (fun j : ℤ ↦ |mk j|)`. -/
theorem summable_abs_slTransportStep {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ℝ) (αk : ℤ → ℝ)
    {mk : ℤ → ℝ} (hmk : Summable (fun j : ℤ ↦ |mk j|)) (i : ℤ) :
    Summable (fun j : ℤ ↦ |p1Basis ρ i (charFoot ρ h j (αk j)) * mk j|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun j ↦ by
      rw [abs_mul, abs_of_nonneg (p1Basis_nonneg ρ i _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (p1Basis_le_one hρ i _))
    hmk

/-- Unconditional summability of the discrete transport series whenever `0 ≤ ρ` and
`Summable (fun j : ℤ ↦ |mk j|)`. -/
theorem summable_slTransportStep_of_summable_abs {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ℝ) (αk : ℤ → ℝ)
    {mk : ℤ → ℝ} (hmk : Summable (fun j : ℤ ↦ |mk j|)) (i : ℤ) :
    Summable (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (αk j)) * mk j) :=
  (summable_abs_slTransportStep hρ h αk hmk i).of_abs

/-- Unconditional summability of the discrete transport series for nonnegative summable `mk`. -/
theorem summable_slTransportStep_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ℝ) (αk : ℤ → ℝ)
    {mk : ℤ → ℝ} (hnn : ∀ j : ℤ, 0 ≤ mk j) (hmk : Summable mk) (i : ℤ) :
    Summable (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (αk j)) * mk j) :=
  summable_slTransportStep_of_summable_abs hρ h αk
    (by simpa only [abs_of_nonneg (hnn _)] using hmk) i

/-- Preservation of nonnegativity under `slTransportStep`. -/
theorem slTransportStep_nonneg (ρ h : ℝ) (αk : ℤ → ℝ) {mk : ℤ → ℝ}
    (hnn : ∀ j : ℤ, 0 ≤ mk j) (i : ℤ) : 0 ≤ slTransportStep ρ h αk mk i := by
  rw [slTransportStep_apply]
  exact tsum_nonneg fun j ↦ mul_nonneg (p1Basis_nonneg ρ i _) (hnn j)

/-- Forward discrete Fokker-Planck density evolution `m : ℕ → ℤ → ℝ` starting from
`m 0 i = mBar (gridX ρ i)`. -/
noncomputable def slDensityGrid (mBar : ℝ → ℝ) (ρ h : ℝ) (α : ℕ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fun i ↦ mBar (gridX ρ i)
  | k + 1 => slTransportStep ρ h (α k) (slDensityGrid mBar ρ h α k)
@[simp, grind =] theorem slDensityGrid_zero (mBar : ℝ → ℝ) (ρ h : ℝ) (α : ℕ → ℤ → ℝ) (i : ℤ) :
    slDensityGrid mBar ρ h α 0 i = mBar (gridX ρ i) := rfl
@[simp, grind =] theorem slDensityGrid_succ (mBar : ℝ → ℝ) (ρ h : ℝ) (α : ℕ → ℤ → ℝ)
    (k : ℕ) (i : ℤ) :
    slDensityGrid mBar ρ h α (k + 1) i =
      slTransportStep ρ h (α k) (slDensityGrid mBar ρ h α k) i := rfl

/-- Implicit price update equation at time step `k`:
$\sum_{i \in \mathbb{Z}} D_p H(x_i, \varpi^{q+1}_k - \varpi^q_k - l_0'(\alpha_{i,k})) m_{i,k} \rho
= -Q(t_k)$, guarded by series summability. -/
def IsPriceUpdateStep (H : ℝ → ℝ → ℝ) (l₀ Q : ℝ → ℝ) (ρ h : ℝ)
    (αk mk : ℤ → ℝ) (ϖPrev ϖNext : ℝ) (k : ℕ) : Prop :=
  Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖNext - ϖPrev - deriv l₀ (αk i)) * mk i * ρ) ∧
    ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖNext - ϖPrev - deriv l₀ (αk i)) * mk i * ρ =
      -Q (gridT h k)
theorem isPriceUpdateStep_def (H : ℝ → ℝ → ℝ) (l₀ Q : ℝ → ℝ) (ρ h : ℝ)
    (αk mk : ℤ → ℝ) (ϖPrev ϖNext : ℝ) (k : ℕ) :
    IsPriceUpdateStep H l₀ Q ρ h αk mk ϖPrev ϖNext k =
      (Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖNext - ϖPrev - deriv l₀ (αk i)) * mk i * ρ) ∧
        ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖNext - ϖPrev - deriv l₀ (αk i)) * mk i * ρ =
          -Q (gridT h k)) := rfl
@[simp, grind =] theorem isPriceUpdateStep_iff {H : ℝ → ℝ → ℝ} {l₀ Q : ℝ → ℝ} {ρ h : ℝ}
    {αk mk : ℤ → ℝ} {ϖPrev ϖNext : ℝ} {k : ℕ} :
    IsPriceUpdateStep H l₀ Q ρ h αk mk ϖPrev ϖNext k ↔
      Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖNext - ϖPrev - deriv l₀ (αk i)) * mk i * ρ) ∧
        ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖNext - ϖPrev - deriv l₀ (αk i)) * mk i * ρ =
          -Q (gridT h k) := Iff.rfl

/-- Equivalence between `IsPriceUpdateStep` (using `-deriv l₀ (αk i)`) and the inverse-feedback
form $\sum_i D_p H(x_i, \varpi^{q+1}_k - \varpi^q_k + p_i) m_{i,k} \rho = -Q_k$ whenever
$D_p H(x_i, p_i) = -\alpha_{i,k}$ under `IsLegendreMFGHamiltonian`. -/
theorem isPriceUpdateStep_iff_of_deriv_p_eq_neg {l₀ V Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ ρ h : ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) {αk mk p : ℤ → ℝ}
    (hp : ∀ i : ℤ, deriv (H (gridX ρ i)) (p i) = -αk i) (ϖPrev ϖNext : ℝ) (k : ℕ) :
    IsPriceUpdateStep H l₀ Q ρ h αk mk ϖPrev ϖNext k ↔
      Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖNext - ϖPrev + p i) * mk i * ρ) ∧
        ∑' i : ℤ, deriv (H (gridX ρ i)) (ϖNext - ϖPrev + p i) * mk i * ρ = -Q (gridT h k) := by
  have hp_eq : ∀ i : ℤ, p i = -deriv l₀ (αk i) := fun i ↦
    (hLeg.deriv_p_eq_neg_iff (gridX ρ i) (p i) (αk i)).mp (hp i)
  simp only [isPriceUpdateStep_iff, sub_eq_add_neg (ϖNext - ϖPrev), hp_eq]

/-- Fixed-point equivalence of `IsPriceUpdateStep` (`ϖNext = ϖPrev = ϖk`) with
$-\sum_{i \in \mathbb{Z}} \alpha_{i,k} m_{i,k} \rho = -Q(t_k)$ under `IsLegendreMFGHamiltonian`. -/
theorem isPriceUpdateStep_self_iff_neg {l₀ V Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ ρ h : ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (αk mk : ℤ → ℝ) (ϖk : ℝ) (k : ℕ) :
    IsPriceUpdateStep H l₀ Q ρ h αk mk ϖk ϖk k ↔
      Summable (fun i : ℤ ↦ αk i * mk i * ρ) ∧ -∑' i : ℤ, αk i * mk i * ρ = -Q (gridT h k) := by
  rw [isPriceUpdateStep_iff]
  have hfun : (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖk - ϖk - deriv l₀ (αk i)) * mk i * ρ) =
      fun i : ℤ ↦ -(αk i * mk i * ρ) := by
    ext i; rw [sub_self, zero_sub, hLeg.deriv_p_neg_deriv (gridX ρ i) (αk i)]; ring
  rw [hfun, summable_neg_iff, tsum_neg]

/-- Fixed-point market-clearing equivalence $\sum_{i \in \mathbb{Z}} \alpha_{i,k} m_{i,k} \rho =
Q(t_k)$ when `ϖNext = ϖPrev = ϖk` under `IsLegendreMFGHamiltonian`. -/
theorem isPriceUpdateStep_self_iff {l₀ V Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ ρ h : ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (αk mk : ℤ → ℝ) (ϖk : ℝ) (k : ℕ) :
    IsPriceUpdateStep H l₀ Q ρ h αk mk ϖk ϖk k ↔
      Summable (fun i : ℤ ↦ αk i * mk i * ρ) ∧ ∑' i : ℤ, αk i * mk i * ρ = Q (gridT h k) := by
  rw [isPriceUpdateStep_self_iff_neg hLeg, neg_inj]

/-- Iterative price stopping criterion $\|\varpi^{q+1} - \varpi^q\|_\infty < \varepsilon$ over
the active time steps `k = 0, ..., N - 1`. -/
def IsPriceStoppingCriterion (N : ℕ) (ε : ℝ) (ϖPrev ϖNext : ℕ → ℝ) : Prop :=
  0 < ε ∧ ∀ k < N, |ϖNext k - ϖPrev k| < ε
theorem isPriceStoppingCriterion_def (N : ℕ) (ε : ℝ) (ϖPrev ϖNext : ℕ → ℝ) :
    IsPriceStoppingCriterion N ε ϖPrev ϖNext = (0 < ε ∧ ∀ k < N, |ϖNext k - ϖPrev k| < ε) := rfl
@[simp, grind =] theorem isPriceStoppingCriterion_iff {N : ℕ} {ε : ℝ} {ϖPrev ϖNext : ℕ → ℝ} :
    IsPriceStoppingCriterion N ε ϖPrev ϖNext ↔
      0 < ε ∧ ∀ k < N, |ϖNext k - ϖPrev k| < ε := Iff.rfl

/-- One complete outer iteration `q → q + 1` of the discrete Semi-Lagrangian MFG algorithm:
backward HJ value computation, optimal control selection, forward FP density transport, and
implicit price update on `k = 0, ..., N - 1`. -/
def IsAlgorithmIterationStep (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (ϖPrev : ℕ → ℝ) (u α m : ℕ → ℤ → ℝ) (ϖNext : ℕ → ℝ) : Prop :=
  u = slValueGrid l₀ V uBar ρ h N ϖPrev ∧
    (∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖPrev k) (u (k + 1)) i) ∧
    m = slDensityGrid mBar ρ h α ∧
    ∀ k < N, IsPriceUpdateStep H l₀ Q ρ h (α k) (m k) (ϖPrev k) (ϖNext k) k
theorem isAlgorithmIterationStep_def (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (ϖPrev : ℕ → ℝ) (u α m : ℕ → ℤ → ℝ) (ϖNext : ℕ → ℝ) :
    IsAlgorithmIterationStep H l₀ V uBar mBar Q ρ h N ϖPrev u α m ϖNext =
      (u = slValueGrid l₀ V uBar ρ h N ϖPrev ∧
        (∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖPrev k) (u (k + 1)) i) ∧
        m = slDensityGrid mBar ρ h α ∧
        ∀ k < N, IsPriceUpdateStep H l₀ Q ρ h (α k) (m k) (ϖPrev k) (ϖNext k) k) := rfl
@[simp, grind =] theorem isAlgorithmIterationStep_iff {H : ℝ → ℝ → ℝ} {l₀ V uBar mBar Q : ℝ → ℝ}
    {ρ h : ℝ} {N : ℕ} {ϖPrev : ℕ → ℝ} {u α m : ℕ → ℤ → ℝ} {ϖNext : ℕ → ℝ} :
    IsAlgorithmIterationStep H l₀ V uBar mBar Q ρ h N ϖPrev u α m ϖNext ↔
      u = slValueGrid l₀ V uBar ρ h N ϖPrev ∧
        (∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖPrev k) (u (k + 1)) i) ∧
        m = slDensityGrid mBar ρ h α ∧
        ∀ k < N, IsPriceUpdateStep H l₀ Q ρ h (α k) (m k) (ϖPrev k) (ϖNext k) k := Iff.rfl

/-- Coupled deterministic solution predicate for the fully discrete Semi-Lagrangian price-formation
MFG system on $\mathcal{G}_{\rho, h}$ with `t_N = N * h = T`. -/
def IsDiscreteMFGSolution (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ) (T ρ h : ℝ) (N : ℕ)
    (m u α : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) : Prop :=
  0 < ρ ∧ 0 < h ∧ 0 < N ∧ (N : ℝ) * h = T ∧
    (∀ i : ℤ, u N i = uBar (gridX ρ i)) ∧
    (∀ k < N, ∀ i : ℤ, u k i = slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i) ∧
    (∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i) ∧
    (∀ i : ℤ, m 0 i = mBar (gridX ρ i)) ∧
    (∀ k < N, ∀ i : ℤ,
      Summable (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (α k j)) * m k j) ∧
        m (k + 1) i = slTransportStep ρ h (α k) (m k) i) ∧
    ∀ k < N, IsPriceUpdateStep H l₀ Q ρ h (α k) (m k) (ϖ k) (ϖ k) k
theorem isDiscreteMFGSolution_def (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ) (T ρ h : ℝ) (N : ℕ)
    (m u α : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ) :
    IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ =
      (0 < ρ ∧ 0 < h ∧ 0 < N ∧ (N : ℝ) * h = T ∧
        (∀ i : ℤ, u N i = uBar (gridX ρ i)) ∧
        (∀ k < N, ∀ i : ℤ, u k i = slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i) ∧
        (∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i) ∧
        (∀ i : ℤ, m 0 i = mBar (gridX ρ i)) ∧
        (∀ k < N, ∀ i : ℤ,
          Summable (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (α k j)) * m k j) ∧
            m (k + 1) i = slTransportStep ρ h (α k) (m k) i) ∧
        ∀ k < N, IsPriceUpdateStep H l₀ Q ρ h (α k) (m k) (ϖ k) (ϖ k) k) := rfl
@[simp, grind =] theorem isDiscreteMFGSolution_iff {H : ℝ → ℝ → ℝ} {l₀ V uBar mBar Q : ℝ → ℝ}
    {T ρ h : ℝ} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ} :
    IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ ↔
      0 < ρ ∧ 0 < h ∧ 0 < N ∧ (N : ℝ) * h = T ∧
        (∀ i : ℤ, u N i = uBar (gridX ρ i)) ∧
        (∀ k < N, ∀ i : ℤ, u k i = slStepOp l₀ V ρ h (ϖ k) (u (k + 1)) i) ∧
        (∀ k < N, ∀ i : ℤ, α k i ∈ slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i) ∧
        (∀ i : ℤ, m 0 i = mBar (gridX ρ i)) ∧
        (∀ k < N, ∀ i : ℤ,
          Summable (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (α k j)) * m k j) ∧
            m (k + 1) i = slTransportStep ρ h (α k) (m k) i) ∧
        ∀ k < N, IsPriceUpdateStep H l₀ Q ρ h (α k) (m k) (ϖ k) (ϖ k) k := Iff.rfl

/-- Every discrete MFG solution's value grid agrees with `slValueGrid` on `0 ≤ k ≤ N`. -/
theorem IsDiscreteMFGSolution.u_eq_slValueGrid {H : ℝ → ℝ → ℝ} {l₀ V uBar mBar Q : ℝ → ℝ}
    {T ρ h : ℝ} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    {k : ℕ} (hk : k ≤ N) (i : ℤ) :
    u k i = slValueGrid l₀ V uBar ρ h N ϖ k i := by
  rcases hsol with ⟨_, _, _, _, huN, hustep, _, _, _, _⟩
  suffices hback : ∀ d ≤ N, ∀ j : ℤ,
      u (N - d) j = slValueGrid l₀ V uBar ρ h N ϖ (N - d) j by
    have hd := hback (N - k) (Nat.sub_le N k) i
    rwa [show N - (N - k) = k by omega] at hd
  intro d hd
  induction d with
  | zero => intro j; simp [huN j]
  | succ d ih =>
    intro j
    have hlt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [hustep _ hlt j, slValueGrid_step _ _ _ _ _ hlt, hsucc,
      show u (N - d) = slValueGrid l₀ V uBar ρ h N ϖ (N - d) from funext (ih (by omega))]

/-- Every discrete MFG solution's density grid agrees with `slDensityGrid` on `0 ≤ k ≤ N`. -/
theorem IsDiscreteMFGSolution.m_eq_slDensityGrid {H : ℝ → ℝ → ℝ} {l₀ V uBar mBar Q : ℝ → ℝ}
    {T ρ h : ℝ} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ)
    {k : ℕ} (hk : k ≤ N) (i : ℤ) :
    m k i = slDensityGrid mBar ρ h α k i := by
  rcases hsol with ⟨_, _, _, _, _, _, _, hm0, hmstep, _⟩
  revert i
  induction k with
  | zero => exact hm0
  | succ k ih =>
    intro i
    rw [(hmstep k (Nat.lt_of_succ_le hk) i).2, slDensityGrid_succ,
      show m k = slDensityGrid mBar ρ h α k from funext (ih (Nat.le_of_succ_le hk))]

/-- Any fixed point (`ϖNext = ϖ`) of `IsAlgorithmIterationStep` with summable FP transport sums on
a valid space-time grid `(0 < ρ, 0 < h, 0 < N, N * h = T)` yields an `IsDiscreteMFGSolution`. -/
theorem IsDiscreteMFGSolution.of_fixedPoint_iteration {H : ℝ → ℝ → ℝ} {l₀ V uBar mBar Q : ℝ → ℝ}
    {T ρ h : ℝ} {N : ℕ} {m u α : ℕ → ℤ → ℝ} {ϖ : ℕ → ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hN : 0 < N) (hT : (N : ℝ) * h = T)
    (hiter : IsAlgorithmIterationStep H l₀ V uBar mBar Q ρ h N ϖ u α m ϖ)
    (hsumm : ∀ k < N, ∀ i : ℤ,
      Summable (fun j : ℤ ↦ p1Basis ρ i (charFoot ρ h j (α k j)) * m k j)) :
    IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ := by
  rcases hiter with ⟨rfl, hα, rfl, hbal⟩
  refine ⟨hρ, hh, hN, hT, fun i ↦ slValueGrid_terminal _ _ _ _ _ _ _ i,
    fun k hk i ↦ slValueGrid_step _ _ _ _ _ hk _ i, hα, fun _ ↦ rfl,
    fun k hk i ↦ ⟨hsumm k hk i, rfl⟩, hbal⟩

end Papers.arxiv_2403_02785
