module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v2,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_12343.GreenKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Uniform Partition and Piecewise Polynomial Approximation Space on `[0, 1]`

Formalizes Subsection 2.1 (partition, collocation nodes, nodal polynomials, and approximating
subspace $X_n$) of Rakshit, Shukla, and Rane (`arXiv:2406.12343v2`): the uniform partition of
`[0, 1]`, symmetric `(2r + 1)`-point collocation nodes, cellwise nodal polynomials and Lagrange
interpolants, the reference Lebesgue constant $\Lambda_r$, and the finite-dimensional piecewise
polynomial subspace $X_n \le L^\infty([0, 1])$ of dimension $n(2r + 1)$.

## Main declarations

* `Papers.arxiv_2406_12343.meshStep`, `Papers.arxiv_2406_12343.uniformGridNode`,
  `Papers.arxiv_2406_12343.uniformSubinterval`, `Papers.arxiv_2406_12343.uniformMidpoint`,
  `Papers.arxiv_2406_12343.collocationNode`: uniform partition and `(2r + 1)`-point collocation
  nodes.
* `Papers.arxiv_2406_12343.nodalPoly`,
  `Papers.arxiv_2406_12343.nodalPoly_two_mul_uniformMidpoint_sub`,
  `Papers.arxiv_2406_12343.intervalIntegral_nodalPoly_eq_zero`,
  `Papers.arxiv_2406_12343.intervalIntegral_sub_uniformMidpoint_cube_eq_zero`,
  `Papers.arxiv_2406_12343.abs_nodalPoly_le`: nodal polynomial $\Psi_j$, symmetry, and $h^{2r+1}$
  bound.
* `Papers.arxiv_2406_12343.cellInterpPoly`, `Papers.arxiv_2406_12343.refLebesgueConst`,
  `Papers.arxiv_2406_12343.piecewisePolySubspace`, `Papers.arxiv_2406_12343.piecewisePolyEquiv`,
  `Papers.arxiv_2406_12343.finrank_piecewisePolySubspace`: cellwise Lagrange interpolant, Lebesgue
  constant $\Lambda_r \ge 1$, subspace $X_n$, and dimension $n(2r + 1)$.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v2`), Subsection 2.1:
  lines 241–253 (uniform partition, $X_n$, collocation nodes $\tau_j^k$, dimension $n(2r+1)$),
  lines 266–272 (nodal polynomial $\Psi_j$), and line 636 ($\int_{t_{j-1}}^{t_j} \Psi_j = 0$).

## Formalization Notes

None. For $r = 0$, $t_{j-1} + kh/(2r)$ at $k = 0$ is the subinterval midpoint $(t_{j-1} + t_j)/2$
so that $\int_{t_{j-1}}^{t_j} \Psi_j(t)\,dt = 0$ (line 636) holds for all $r \ge 0$.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Polynomial Topology ENNReal

namespace Papers.arxiv_2406_12343

open Lagrange
/-- `L^∞([0, 1])` with respect to restricted Lebesgue measure. -/
abbrev LpIcc : Type := Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))

/-! ### 1. Uniform partition and symmetric `(2r + 1)`-point collocation nodes -/

section PartitionAndNodes
/-- The uniform mesh step `h = 1 / n` (totalized to `0` at `n = 0`). -/
noncomputable def meshStep (n : ℕ) : ℝ := (n : ℝ)⁻¹
theorem meshStep_def (n : ℕ) : meshStep n = (n : ℝ)⁻¹ := by rfl
@[simp, grind =] theorem meshStep_zero : meshStep 0 = 0 := by simp [meshStep_def]
@[simp, grind =] theorem meshStep_one : meshStep 1 = 1 := by simp [meshStep_def]
/-- For `0 < n`, `meshStep n` is strictly positive. -/
theorem meshStep_pos {n : ℕ} (hn : 0 < n) : 0 < meshStep n := by rw [meshStep_def]; positivity
/-- Nonnegativity of `meshStep n`. -/
theorem meshStep_nonneg (n : ℕ) : 0 ≤ meshStep n := by rw [meshStep_def]; positivity
/-- The uniform mesh step `meshStep n = 1 / n` tends to `0` as `n → ∞`. -/
theorem tendsto_meshStep_atTop : Tendsto meshStep atTop (𝓝 0) := by
  rw [show meshStep = fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) by ext n; simp [meshStep_def, one_div]]
  exact tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
/-- The `j`-th grid node `t_j = j / n` of the `n`-subinterval uniform partition of `[0, 1]`. -/
noncomputable def uniformGridNode (n j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)
theorem uniformGridNode_def (n j : ℕ) : uniformGridNode n j = (j : ℝ) / (n : ℝ) := by rfl
@[simp, grind =] theorem uniformGridNode_zero_right (n : ℕ) : uniformGridNode n 0 = 0 := by
  simp [uniformGridNode_def]
@[simp, grind =] theorem uniformGridNode_zero_left (j : ℕ) : uniformGridNode 0 j = 0 := by
  simp [uniformGridNode_def]
@[simp] theorem uniformGridNode_self {n : ℕ} (hn : 0 < n) : uniformGridNode n n = 1 := by
  rw [uniformGridNode_def, div_self (Nat.cast_ne_zero.mpr hn.ne')]
/-- Every uniform grid node is nonnegative. -/
theorem uniformGridNode_nonneg (n j : ℕ) : 0 ≤ uniformGridNode n j := by
  rw [uniformGridNode_def]; positivity
/-- For `j ≤ n`, `uniformGridNode n j ≤ 1`. -/
theorem uniformGridNode_le_one {n j : ℕ} (hj : j ≤ n) : uniformGridNode n j ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [uniformGridNode_def, div_le_one (by positivity)]; exact_mod_cast hj
/-- Monotonicity of `j ↦ uniformGridNode n j`. -/
theorem monotone_uniformGridNode (n : ℕ) : Monotone (uniformGridNode n) := fun _ _ hij ↦ by
  rw [uniformGridNode_def, uniformGridNode_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg n)
/-- Strict monotonicity of `j ↦ uniformGridNode n j` when `0 < n`. -/
theorem strictMono_uniformGridNode {n : ℕ} (hn : 0 < n) : StrictMono (uniformGridNode n) :=
  fun _ _ hij ↦ by
    rw [uniformGridNode_def, uniformGridNode_def]
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
/-- Adjacent grid nodes differ by `meshStep n` when `0 < n`. -/
theorem uniformGridNode_succ_sub {n : ℕ} (hn : 0 < n) (j : ℕ) :
    uniformGridNode n (j + 1) - uniformGridNode n j = meshStep n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [uniformGridNode_def, uniformGridNode_def, meshStep_def]; push_cast; field_simp [hn']; ring
/-- Strict ordering `uniformGridNode n j < uniformGridNode n (j + 1)` when `0 < n`. -/
theorem uniformGridNode_lt_succ {n : ℕ} (hn : 0 < n) (j : ℕ) :
    uniformGridNode n j < uniformGridNode n (j + 1) :=
  strictMono_uniformGridNode hn (Nat.lt_succ_self j)
/-- The `j`-th closed subinterval `Δ_j = [t_j, t_{j+1}]` (`j : Fin n`) of `[0, 1]`. -/
noncomputable def uniformSubinterval (n : ℕ) (j : Fin n) : Set ℝ :=
  Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1))
theorem uniformSubinterval_def (n : ℕ) (j : Fin n) : uniformSubinterval n j =
      Icc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) := by rfl
@[simp, grind =] theorem mem_uniformSubinterval_iff {n : ℕ} {j : Fin n} {t : ℝ} :
    t ∈ uniformSubinterval n j ↔
      uniformGridNode n j.val ≤ t ∧ t ≤ uniformGridNode n (j.val + 1) := by rfl
/-- Every subinterval `uniformSubinterval n j` is contained in `[0, 1]`. -/
theorem uniformSubinterval_subset_Icc (n : ℕ) (j : Fin n) :
    uniformSubinterval n j ⊆ Icc (0 : ℝ) 1 := fun _ ht ↦
  ⟨(uniformGridNode_nonneg n j.val).trans ht.1,
    ht.2.trans (uniformGridNode_le_one (Nat.succ_le_of_lt j.isLt))⟩
/-- For `0 < n`, the subintervals `uniformSubinterval n j` cover `[0, 1]`. -/
theorem iUnion_uniformSubinterval {n : ℕ} (hn : 0 < n) :
    (⋃ j : Fin n, uniformSubinterval n j) = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset (uniformSubinterval_subset_Icc n)) fun t ht ↦ ?_
  rw [mem_iUnion]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
    rw [mem_uniformSubinterval_iff, Nat.sub_add_cancel hn, uniformGridNode_self hn]
    exact ⟨uniformGridNode_le_one (Nat.sub_le n 1), le_rfl⟩
  · let m : ℕ := ⌊t * (n : ℝ)⌋₊
    have hm_lt : m < n := (Nat.floor_lt (mul_nonneg ht.1 hn_pos.le)).mpr
      (by simpa using mul_lt_mul_of_pos_right ht1 hn_pos)
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [mem_uniformSubinterval_iff, uniformGridNode_def, uniformGridNode_def,
      div_le_iff₀ hn_pos, le_div_iff₀ hn_pos]
    exact ⟨Nat.floor_le (mul_nonneg ht.1 hn_pos.le),
      (Nat.lt_floor_add_one (t * (n : ℝ))).le.trans (by push_cast; rfl)⟩
/-- Partition of the interval integral over `[0, 1]` across the uniform grid nodes for `0 < n`. -/
theorem intervalIntegral_eq_sum_uniformGridNode {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) : ∫ t in (0 : ℝ)..1, g t =
      ∑ j : Fin n, ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), g t := by
  have hint : ∀ k < n,
      IntervalIntegrable g volume (uniformGridNode n k) (uniformGridNode n (k + 1)) := fun k hk ↦ by
    refine hg.mono_set ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      uIcc_of_le (monotone_uniformGridNode n (Nat.le_succ k))]
    exact uniformSubinterval_subset_Icc n ⟨k, hk⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [uniformGridNode_zero_right, uniformGridNode_self hn] at hsum; rw [← hsum]
  exact (Fin.sum_univ_eq_sum_range
    (fun k ↦ ∫ t in (uniformGridNode n k)..(uniformGridNode n (k + 1)), g t) n).symm
/-- The midpoint `(t_j + t_{j+1}) / 2` of `uniformSubinterval n j`. -/
noncomputable def uniformMidpoint (n : ℕ) (j : Fin n) : ℝ :=
  (uniformGridNode n j.val + uniformGridNode n (j.val + 1)) / 2
theorem uniformMidpoint_def (n : ℕ) (j : Fin n) :
    uniformMidpoint n j = (uniformGridNode n j.val + uniformGridNode n (j.val + 1)) / 2 := by rfl
@[simp, grind =] theorem uniformMidpoint_one_zero : uniformMidpoint 1 0 = (2 : ℝ)⁻¹ := by
  norm_num [uniformMidpoint_def]
/-- Expression of `uniformMidpoint n j` as `uniformGridNode n j.val + meshStep n / 2`. -/
theorem uniformMidpoint_eq_add_half_meshStep (n : ℕ) (j : Fin n) :
    uniformMidpoint n j = uniformGridNode n j.val + meshStep n / 2 := by
  have hstep := uniformGridNode_succ_sub j.pos j.val
  rw [uniformMidpoint_def]; linarith
/-- The midpoint `uniformMidpoint n j` lies strictly inside `(t_j, t_{j+1})`. -/
theorem uniformMidpoint_mem_Ioo (n : ℕ) (j : Fin n) :
    uniformMidpoint n j ∈ Ioo (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) := by
  have hlt := uniformGridNode_lt_succ j.pos j.val
  rw [uniformMidpoint_def, mem_Ioo]; constructor <;> linarith
/-- The midpoint `uniformMidpoint n j` belongs to `uniformSubinterval n j`. -/
theorem uniformMidpoint_mem_uniformSubinterval (n : ℕ) (j : Fin n) :
    uniformMidpoint n j ∈ uniformSubinterval n j :=
  Ioo_subset_Icc_self (uniformMidpoint_mem_Ioo n j)
/-- The `k`-th collocation node `τ_j^k` (`k : Fin (2 * r + 1)`) in `uniformSubinterval n j`:
equal to `uniformMidpoint n j` when `r = 0`, and `t_j + k * h / (2 * r)` when `1 ≤ r`. -/
noncomputable def collocationNode (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) : ℝ :=
  if r = 0 then uniformMidpoint n j
  else uniformGridNode n j.val + (k.val : ℝ) * meshStep n / (2 * r : ℝ)
theorem collocationNode_def (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) : collocationNode n r j k =
      if r = 0 then uniformMidpoint n j
      else uniformGridNode n j.val + (k.val : ℝ) * meshStep n / (2 * r : ℝ) := by rfl
@[simp, grind =] theorem collocationNode_zero_degree (n : ℕ) (j : Fin n) (k : Fin (2 * 0 + 1)) :
    collocationNode n 0 j k = uniformMidpoint n j := by simp [collocationNode_def]
/-- Formula for `collocationNode n r j k` when `1 ≤ r`. -/
theorem collocationNode_of_one_le {n r : ℕ} (hr : 1 ≤ r) (j : Fin n) (k : Fin (2 * r + 1)) :
    collocationNode n r j k =
      uniformGridNode n j.val + (k.val : ℝ) * meshStep n / (2 * r : ℝ) := by
  simp [collocationNode_def, show r ≠ 0 by omega]
/-- Affine-scaling relation expressing `collocationNode n r j k` via `collocationNode 1 r 0`. -/
theorem collocationNode_eq_affine_ref (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    collocationNode n r j k = uniformGridNode n j.val + collocationNode 1 r 0 k * meshStep n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [collocationNode_zero_degree, collocationNode_zero_degree, uniformMidpoint_one_zero,
      uniformMidpoint_eq_add_half_meshStep]; ring
  · rw [collocationNode_of_one_le hr, collocationNode_of_one_le hr]
    simp only [Fin.val_zero, uniformGridNode_zero_right, zero_add, meshStep_one, mul_one]; ring
/-- Every collocation node `collocationNode n r j k` belongs to `uniformSubinterval n j`. -/
theorem collocationNode_mem_uniformSubinterval (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    collocationNode n r j k ∈ uniformSubinterval n j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using uniformMidpoint_mem_uniformSubinterval n j
  · rw [collocationNode_of_one_le hr, mem_uniformSubinterval_iff]
    have hh : 0 ≤ meshStep n := meshStep_nonneg n
    have hr_pos : (0 : ℝ) < (2 * r : ℝ) := by positivity
    have hk_le : (k.val : ℝ) ≤ (2 * r : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hstep := uniformGridNode_succ_sub j.pos j.val
    refine ⟨by linarith [show 0 ≤ (k.val : ℝ) * meshStep n / (2 * r : ℝ) by positivity], ?_⟩
    have hle_step : (k.val : ℝ) * meshStep n / (2 * r : ℝ) ≤ meshStep n := by
      rw [div_le_iff₀ hr_pos]; nlinarith
    linarith
/-- Every collocation node `collocationNode n r j k` belongs to `[0, 1]`. -/
theorem collocationNode_mem_Icc (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    collocationNode n r j k ∈ Icc (0 : ℝ) 1 :=
  uniformSubinterval_subset_Icc n j (collocationNode_mem_uniformSubinterval n r j k)
/-- For each cell `j : Fin n`, `k ↦ collocationNode n r j k` is strictly increasing. -/
theorem strictMono_collocationNode (n r : ℕ) (j : Fin n) :
    StrictMono (collocationNode n r j) := fun k₁ k₂ hk ↦ by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · omega
  · rw [collocationNode_of_one_le hr, collocationNode_of_one_le hr]
    have hmul : (k₁.val : ℝ) * meshStep n < (k₂.val : ℝ) * meshStep n :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hk) (meshStep_pos j.pos)
    linarith [div_lt_div_of_pos_right hmul (by positivity : (0 : ℝ) < (2 * r : ℝ))]
/-- For each cell `j : Fin n`, `k ↦ collocationNode n r j k` is injective. -/
theorem injective_collocationNode (n r : ℕ) (j : Fin n) :
    Function.Injective (collocationNode n r j) :=
  (strictMono_collocationNode n r j).injective
@[simp] theorem collocationNode_zero {n r : ℕ} (hr : 1 ≤ r) (j : Fin n) :
    collocationNode n r j 0 = uniformGridNode n j.val := by
  rw [collocationNode_of_one_le hr]; simp
@[simp] theorem collocationNode_last {n r : ℕ} (hr : 1 ≤ r) (j : Fin n) :
    collocationNode n r j ⟨2 * r, Nat.lt_succ_self (2 * r)⟩ = uniformGridNode n (j.val + 1) := by
  rw [collocationNode_of_one_le hr]
  have hr_ne : (2 * r : ℝ) ≠ 0 := by positivity
  have hstep := uniformGridNode_succ_sub j.pos j.val
  have hcancel : ((2 * r : ℕ) : ℝ) * meshStep n / (2 * r : ℝ) = meshStep n := by
    push_cast; field_simp [hr_ne]
  linarith
/-- Midpoint reflection symmetry of the collocation nodes for every `r : ℕ`. -/
theorem collocationNode_rev (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    collocationNode n r j (Fin.rev k) = 2 * uniformMidpoint n j - collocationNode n r j k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [collocationNode_zero_degree, collocationNode_zero_degree]; ring
  · rw [collocationNode_of_one_le hr, collocationNode_of_one_le hr,
      uniformMidpoint_eq_add_half_meshStep]
    have hk_le : k.val ≤ 2 * r := Nat.le_of_lt_succ k.isLt
    have hrev : ((Fin.rev k).val : ℝ) = (2 * r : ℝ) - (k.val : ℝ) := by
      rw [Fin.val_rev, show 2 * r + 1 - (k.val + 1) = 2 * r - k.val by omega, Nat.cast_sub hk_le]
      push_cast; rfl
    have hr_ne : (2 * r : ℝ) ≠ 0 := by positivity
    rw [hrev]; field_simp [hr_ne]; ring
/-- The central collocation node `k = r` equals `uniformMidpoint n j` for every `r : ℕ`. -/
theorem collocationNode_mid (n r : ℕ) (j : Fin n) :
    collocationNode n r j ⟨r, by omega⟩ = uniformMidpoint n j := by
  have hsym := collocationNode_rev n r j ⟨r, by omega⟩
  have hrev_mid : Fin.rev (⟨r, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev_mid] at hsym; linarith
/-- Exact difference between any two collocation nodes when `1 ≤ r`. -/
theorem collocationNode_sub_collocationNode {n r : ℕ} (hr : 1 ≤ r) (j : Fin n)
    (k₁ k₂ : Fin (2 * r + 1)) : collocationNode n r j k₁ - collocationNode n r j k₂ =
      ((k₁.val : ℝ) - (k₂.val : ℝ)) * meshStep n / (2 * r : ℝ) := by
  rw [collocationNode_of_one_le hr, collocationNode_of_one_le hr]; ring
/-- Exact distance between any two collocation nodes when `1 ≤ r`. -/
theorem abs_collocationNode_sub_collocationNode {n r : ℕ} (hr : 1 ≤ r) (j : Fin n)
    (k₁ k₂ : Fin (2 * r + 1)) :
    |collocationNode n r j k₁ - collocationNode n r j k₂| =
      |(k₁.val : ℝ) - (k₂.val : ℝ)| * meshStep n / (2 * r : ℝ) := by
  rw [collocationNode_sub_collocationNode hr, abs_div, abs_mul,
    abs_of_nonneg (meshStep_nonneg n), abs_of_pos (by positivity : (0 : ℝ) < (2 * r : ℝ))]
/-- Pairwise spacing lower bound `h / (2r) ≤ |τ_j^{k₁} - τ_j^{k₂}|` for `k₁ ≠ k₂` (`1 ≤ r`). -/
theorem div_le_abs_collocationNode_sub {n r : ℕ} (hr : 1 ≤ r) (j : Fin n)
    {k₁ k₂ : Fin (2 * r + 1)} (hne : k₁ ≠ k₂) :
    meshStep n / (2 * r : ℝ) ≤ |collocationNode n r j k₁ - collocationNode n r j k₂| := by
  rw [abs_collocationNode_sub_collocationNode hr]
  have hdiff : (1 : ℝ) ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have hle : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hle : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hh : 0 ≤ meshStep n / (2 * r : ℝ) := div_nonneg (meshStep_nonneg n) (by positivity)
  calc meshStep n / (2 * r : ℝ) = 1 * (meshStep n / (2 * r : ℝ)) := (one_mul _).symm
    _ ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| * (meshStep n / (2 * r : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiff hh
    _ = |(k₁.val : ℝ) - (k₂.val : ℝ)| * meshStep n / (2 * r : ℝ) := (mul_div_assoc _ _ _).symm

end PartitionAndNodes

/-! ### 2. Cellwise nodal polynomial `Ψ_j` and odd-symmetry vanishing integrals -/

section NodalPolynomial
/-- The cellwise monic nodal polynomial `Ψ_j(t) = ∏_{k=0}^{2r} (t - τ_j^k)` on `Δ_j`. -/
noncomputable def nodalPoly (n r : ℕ) (j : Fin n) (t : ℝ) : ℝ :=
  ∏ k : Fin (2 * r + 1), (t - collocationNode n r j k)
theorem nodalPoly_def (n r : ℕ) (j : Fin n) (t : ℝ) :
    nodalPoly n r j t = ∏ k : Fin (2 * r + 1), (t - collocationNode n r j k) := by rfl
/-- Identification of `nodalPoly` with evaluation of `Lagrange.nodal`. -/
theorem nodalPoly_eq_eval_nodal (n r : ℕ) (j : Fin n) (t : ℝ) :
    nodalPoly n r j t = (Lagrange.nodal Finset.univ (collocationNode n r j)).eval t := by
  rw [nodalPoly_def, Lagrange.eval_nodal]
@[simp, grind =] theorem nodalPoly_collocationNode (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) :
    nodalPoly n r j (collocationNode n r j k) = 0 := by
  rw [nodalPoly_eq_eval_nodal]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ k)
@[simp, grind =] theorem nodalPoly_uniformMidpoint (n r : ℕ) (j : Fin n) :
    nodalPoly n r j (uniformMidpoint n j) = 0 := by
  rw [← collocationNode_mid n r j]; exact nodalPoly_collocationNode n r j _
/-- Nonvanishing of `nodalPoly n r j` away from the cell's collocation nodes. -/
lemma nodalPoly_ne_zero_of_forall_ne {n r : ℕ} {j : Fin n} {t : ℝ}
    (ht : ∀ k : Fin (2 * r + 1), t ≠ collocationNode n r j k) : nodalPoly n r j t ≠ 0 := by
  rw [nodalPoly_def]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (ht k)
/-- Continuity of `t ↦ nodalPoly n r j t`. -/
theorem continuous_nodalPoly (n r : ℕ) (j : Fin n) : Continuous (nodalPoly n r j) := by
  rw [show nodalPoly n r j = fun t ↦ (Lagrange.nodal Finset.univ (collocationNode n r j)).eval t
    from funext (nodalPoly_eq_eval_nodal n r j)]
  exact (Lagrange.nodal Finset.univ (collocationNode n r j)).continuous
/-- Midpoint reflection antisymmetry `Ψ_j(2 m_j - t) = - Ψ_j(t)` for every `n, r : ℕ`. -/
theorem nodalPoly_two_mul_uniformMidpoint_sub (n r : ℕ) (j : Fin n) (t : ℝ) :
    nodalPoly n r j (2 * uniformMidpoint n j - t) = - nodalPoly n r j t := by
  rw [nodalPoly_def, nodalPoly_def,
    ← Equiv.prod_comp Fin.revPerm (fun k ↦ 2 * uniformMidpoint n j - t - collocationNode n r j k)]
  have hterm : ∀ k : Fin (2 * r + 1),
      2 * uniformMidpoint n j - t - collocationNode n r j (Fin.revPerm k) =
        (-1 : ℝ) * (t - collocationNode n r j k) := fun k ↦ by
    change 2 * uniformMidpoint n j - t - collocationNode n r j (Fin.rev k) = _
    rw [collocationNode_rev]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
private lemma intervalIntegral_eq_zero_of_midpoint_odd {a b : ℝ} {f : ℝ → ℝ}
    (hodd : ∀ t : ℝ, f (a + b - t) = - f t) : ∫ t in a..b, f t = 0 := by
  have hcomp : ∫ t in a..b, f (a + b - t) = ∫ t in a..b, f t := by
    have hsub := intervalIntegral.integral_comp_sub_left f (a + b) (a := a) (b := b)
    rwa [add_sub_cancel_right, add_sub_cancel_left] at hsub
  have hneg : ∫ t in a..b, f (a + b - t) = - ∫ t in a..b, f t := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith
/-- The integral of `nodalPoly n r j` over `uniformSubinterval n j` vanishes for all `n, r : ℕ`. -/
theorem intervalIntegral_nodalPoly_eq_zero (n r : ℕ) (j : Fin n) :
    ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)), nodalPoly n r j t = 0 := by
  refine intervalIntegral_eq_zero_of_midpoint_odd fun t ↦ ?_
  rw [show uniformGridNode n j.val + uniformGridNode n (j.val + 1) = 2 * uniformMidpoint n j by
    rw [uniformMidpoint_def]; ring]
  exact nodalPoly_two_mul_uniformMidpoint_sub n r j t
/-- Odd centered moments `(t - uniformMidpoint n j) ^ (2 * m + 1)` have integral `0` on `Δ_j`. -/
theorem intervalIntegral_sub_uniformMidpoint_pow_odd_eq_zero (n m : ℕ) (j : Fin n) :
    ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
      (t - uniformMidpoint n j) ^ (2 * m + 1) = 0 := by
  refine intervalIntegral_eq_zero_of_midpoint_odd fun t ↦ ?_
  have hbase : uniformGridNode n j.val + uniformGridNode n (j.val + 1) - t - uniformMidpoint n j =
      (-1 : ℝ) * (t - uniformMidpoint n j) := by rw [uniformMidpoint_def]; ring
  rw [hbase, mul_pow, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
/-- The cubic centered moment `(t - uniformMidpoint n j) ^ 3` integrates to `0` over `Δ_j`. -/
theorem intervalIntegral_sub_uniformMidpoint_cube_eq_zero (n : ℕ) (j : Fin n) :
    ∫ t in (uniformGridNode n j.val)..(uniformGridNode n (j.val + 1)),
      (t - uniformMidpoint n j) ^ 3 = 0 :=
  intervalIntegral_sub_uniformMidpoint_pow_odd_eq_zero n 1 j
/-- Uniform bound `|Ψ_j(t)| ≤ h^{2r + 1}` for every `t ∈ uniformSubinterval n j`. -/
theorem abs_nodalPoly_le (n r : ℕ) (j : Fin n) {t : ℝ} (ht : t ∈ uniformSubinterval n j) :
    |nodalPoly n r j t| ≤ (meshStep n) ^ (2 * r + 1) := by
  rw [nodalPoly_def, Finset.abs_prod]
  have hstep := uniformGridNode_succ_sub j.pos j.val
  calc ∏ k : Fin (2 * r + 1), |t - collocationNode n r j k|
      ≤ ∏ _k : Fin (2 * r + 1), meshStep n := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
        have hk := collocationNode_mem_uniformSubinterval n r j k
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hk.1, hk.2]
    _ = (meshStep n) ^ (2 * r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end NodalPolynomial

/-! ### 3. Cellwise Lagrange interpolant, Lebesgue constant, and subspace `X_n` -/

section CellInterpAndSubspace
/-- Convert a strict degree bound `< 2 * r + 1` into membership in `degreeLE ℝ (2 * r)`. -/
lemma mem_degreeLE_two_mul_of_lt {p : ℝ[X]} {r : ℕ}
    (h : p.degree < ((2 * r + 1 : ℕ) : WithBot ℕ)) : p ∈ degreeLE ℝ (2 * r) := by
  have hmem : p ∈ degreeLT ℝ (2 * r + 1) := mem_degreeLT.mpr h
  rw [degreeLT_succ_eq_degreeLE] at hmem; simpa using hmem
/-- The cellwise Lagrange interpolating polynomial of `x : ℝ → ℝ` at the `2 * r + 1` collocation
nodes of `uniformSubinterval n j`. -/
noncomputable def cellInterpPoly (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (collocationNode n r j) (fun k ↦ x (collocationNode n r j k))
/-- Definitional formula for `Papers.arxiv_2406_12343.cellInterpPoly`. -/
theorem cellInterpPoly_def (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) : cellInterpPoly n r j x =
      Lagrange.interpolate Finset.univ (collocationNode n r j)
        (fun k ↦ x (collocationNode n r j k)) := by rfl
/-- Expansion of `(cellInterpPoly n r j x).eval t` in the cellwise Lagrange cardinal basis. -/
theorem eval_cellInterpPoly (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) (t : ℝ) :
    (cellInterpPoly n r j x).eval t = ∑ k : Fin (2 * r + 1), x (collocationNode n r j k) *
        (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t := by
  simp [cellInterpPoly_def, Lagrange.interpolate_apply, eval_finsetSum]
@[simp, grind =] theorem eval_cellInterpPoly_collocationNode (n r : ℕ) (j : Fin n) (x : ℝ → ℝ)
    (k : Fin (2 * r + 1)) :
    (cellInterpPoly n r j x).eval (collocationNode n r j k) = x (collocationNode n r j k) := by
  rw [cellInterpPoly_def]
  exact Lagrange.eval_interpolate_at_node (fun i ↦ x (collocationNode n r j i))
    (injective_collocationNode n r j).injOn (Finset.mem_univ k)
@[simp, grind =] theorem cellInterpPoly_zero (n r : ℕ) (j : Fin n) :
    cellInterpPoly n r j (0 : ℝ → ℝ) = 0 := by simp [cellInterpPoly_def, map_zero]
@[simp, grind =] theorem cellInterpPoly_add (n r : ℕ) (j : Fin n) (x y : ℝ → ℝ) :
    cellInterpPoly n r j (x + y) = cellInterpPoly n r j x + cellInterpPoly n r j y := by
  rw [cellInterpPoly_def, cellInterpPoly_def, cellInterpPoly_def, ← map_add]; rfl
@[simp, grind =] theorem cellInterpPoly_sub (n r : ℕ) (j : Fin n) (x y : ℝ → ℝ) :
    cellInterpPoly n r j (x - y) = cellInterpPoly n r j x - cellInterpPoly n r j y := by
  rw [cellInterpPoly_def, cellInterpPoly_def, cellInterpPoly_def, ← map_sub]; rfl
@[simp, grind =] theorem cellInterpPoly_smul (n r : ℕ) (j : Fin n) (c : ℝ) (x : ℝ → ℝ) :
    cellInterpPoly n r j (c • x) = c • cellInterpPoly n r j x := by
  rw [cellInterpPoly_def, cellInterpPoly_def, ← map_smul]; rfl
/-- Membership `cellInterpPoly n r j x ∈ Polynomial.degreeLE ℝ (2 * r)`. -/
theorem cellInterpPoly_mem_degreeLE (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) :
    cellInterpPoly n r j x ∈ degreeLE ℝ (2 * r) := by
  have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ)
    (fun k ↦ x (collocationNode n r j k)) (injective_collocationNode n r j).injOn
  rw [Finset.card_univ, Fintype.card_fin] at hlt; exact mem_degreeLE_two_mul_of_lt hlt
/-- Degree bound `(cellInterpPoly n r j x).degree ≤ 2 * r`. -/
theorem degree_cellInterpPoly_le (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) :
    (cellInterpPoly n r j x).degree ≤ (2 * r : ℕ) := by
  simpa using mem_degreeLE.mp (cellInterpPoly_mem_degreeLE n r j x)
/-- Natural-degree bound `(cellInterpPoly n r j x).natDegree ≤ 2 * r`. -/
theorem natDegree_cellInterpPoly_le (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) :
    (cellInterpPoly n r j x).natDegree ≤ 2 * r :=
  natDegree_le_of_degree_le (degree_cellInterpPoly_le n r j x)
/-- Polynomial reproduction: `cellInterpPoly n r j` reproduces every polynomial in
`degreeLE ℝ (2 * r)`. -/
theorem cellInterpPoly_eval_eq_self (n r : ℕ) (j : Fin n) {p : ℝ[X]}
    (hp : p ∈ degreeLE ℝ (2 * r)) : cellInterpPoly n r j (fun t ↦ p.eval t) = p := by
  rw [cellInterpPoly_def]
  have hp' : p ∈ degreeLT ℝ (2 * r + 1) := by rw [degreeLT_succ_eq_degreeLE]; simpa using hp
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (2 * r + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]; exact mem_degreeLT.mp hp'
  exact (Lagrange.eq_interpolate (injective_collocationNode n r j).injOn hdeg).symm
@[simp] theorem cellInterpPoly_const (n r : ℕ) (j : Fin n) (c : ℝ) :
    cellInterpPoly n r j (fun _ ↦ c) = C c := by
  have hmem : C c ∈ degreeLE ℝ (2 * r) := mem_degreeLE.mpr (degree_C_le.trans (by simp))
  simpa only [eval_C] using cellInterpPoly_eval_eq_self n r j hmem
/-- Degree and leading `(2 * r + 1)`-st coefficient of `cellInterpPoly n r j x + C c * ω_j`. -/
lemma natDegree_and_coeff_cellInterpPoly_add_nodal (n r : ℕ) (j : Fin n) (x : ℝ → ℝ)
    (c : ℝ) : (cellInterpPoly n r j x +
        C c * Lagrange.nodal Finset.univ (collocationNode n r j)).natDegree ≤ 2 * r + 1 ∧
      (cellInterpPoly n r j x +
        C c * Lagrange.nodal Finset.univ (collocationNode n r j)).coeff (2 * r + 1) = c := by
  let N := Lagrange.nodal Finset.univ (collocationNode n r j)
  have hN_deg : N.natDegree = 2 * r + 1 := by simp [N, Finset.card_univ]
  have hP_coeff : (cellInterpPoly n r j x).coeff (2 * r + 1) = 0 := coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (natDegree_cellInterpPoly_le n r j x))
  have hN_top : N.coeff (2 * r + 1) = 1 := by
    rw [← hN_deg]; exact Lagrange.nodal_monic.leadingCoeff
  refine ⟨(natDegree_add_le _ _).trans
    (max_le ((natDegree_cellInterpPoly_le n r j x).trans (Nat.le_succ _))
      ((natDegree_C_mul_le c N).trans hN_deg.le)), ?_⟩
  simp [N, hP_coeff, hN_top]
/-- Divided-difference Newton remainder identity: at any point `t` distinct from the cell's
collocation nodes, `x t - (cellInterpPoly n r j x).eval t` equals `Ψ_j(t)` times
`Lagrange.dividedDiff (Fin.snoc (collocationNode n r j) t) x`. -/
theorem sub_eval_cellInterpPoly_eq_nodalPoly_mul_dividedDiff (n r : ℕ) (j : Fin n) (x : ℝ → ℝ)
    {t : ℝ} (ht : ∀ k : Fin (2 * r + 1), t ≠ collocationNode n r j k) :
    x t - (cellInterpPoly n r j x).eval t =
      nodalPoly n r j t * Lagrange.dividedDiff (Fin.snoc (collocationNode n r j) t) x := by
  classical
  let v : Fin (2 * r + 2) → ℝ := Fin.snoc (collocationNode n r j) t
  have hv_inj : Function.Injective v := by
    intro a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
      intro hab
    · rfl
    · exact absurd (by simpa [v] using hab) (ht b')
    · exact absurd (by simpa [v] using hab.symm) (ht a')
    · exact congrArg Fin.castSucc (injective_collocationNode n r j (by simpa [v] using hab))
  have hw_ne : nodalPoly n r j t ≠ 0 := nodalPoly_ne_zero_of_forall_ne ht
  let P := cellInterpPoly n r j x
  let c : ℝ := (x t - P.eval t) / nodalPoly n r j t
  let Q : ℝ[X] := P + C c * Lagrange.nodal Finset.univ (collocationNode n r j)
  obtain ⟨hQ_natDeg, hQ_coeff⟩ := natDegree_and_coeff_cellInterpPoly_add_nodal n r j x c
  have hQ_deg_lt : Q.degree < ((Finset.univ : Finset (Fin (2 * r + 2))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ_natDeg))
  have hQ_eq : Q = Lagrange.interpolate Finset.univ v (x ∘ v) := by
    refine Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (x ∘ v) hv_inj.injOn hQ_deg_lt
      fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [v, Fin.snoc_last, Function.comp_apply, Q, eval_add,
        eval_mul, eval_C, ← nodalPoly_eq_eval_nodal, c, div_mul_cancel₀ _ hw_ne]
      ring
    · simp [v, Q, P, eval_cellInterpPoly_collocationNode,
        Lagrange.eval_nodal_at_node (Finset.mem_univ k)]
  rw [show x t - P.eval t = nodalPoly n r j t * c by
    rw [mul_comm]; exact (div_mul_cancel₀ _ hw_ne).symm,
    Lagrange.dividedDiff_eq_coeff_interpolate hv_inj x,
    show 2 * r + 2 - 1 = 2 * r + 1 by omega, ← hQ_eq, hQ_coeff]
/-- The reference Lebesgue constant `Λ_r` of the `(2r + 1)`-point equidistant collocation nodes on
`[0, 1]`, independent of `n` and `j`. -/
noncomputable def refLebesgueConst (r : ℕ) : ℝ :=
  Lagrange.lebesgueConstant 0 1 (collocationNode 1 r 0)
theorem refLebesgueConst_def (r : ℕ) :
    refLebesgueConst r = Lagrange.lebesgueConstant 0 1 (collocationNode 1 r 0) := by rfl
/-- For every `r : ℕ`, `1 ≤ refLebesgueConst r`. -/
theorem one_le_refLebesgueConst (r : ℕ) : 1 ≤ refLebesgueConst r :=
  Lagrange.one_le_lebesgueConstant (collocationNode_mem_Icc 1 r 0)
    (injective_collocationNode 1 r 0)
/-- Nonnegativity of `refLebesgueConst r`. -/
theorem refLebesgueConst_nonneg (r : ℕ) : 0 ≤ refLebesgueConst r :=
  zero_le_one.trans (one_le_refLebesgueConst r)
@[simp, grind =] theorem refLebesgueConst_zero : refLebesgueConst 0 = 1 := by
  refine le_antisymm ?_ (one_le_refLebesgueConst 0)
  rw [refLebesgueConst_def, Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
    show (Finset.univ : Finset (Fin 1)) = {0} from rfl]
  simp [Lagrange.basis_singleton]
/-- Affine-scaling invariance of the cellwise Lagrange cardinal basis functions. -/
theorem eval_basis_collocationNode_eq_ref (n r : ℕ) (j : Fin n) (k : Fin (2 * r + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t =
      (Lagrange.basis Finset.univ (collocationNode 1 r 0) k).eval
        ((t - uniformGridNode n j.val) / meshStep n) := by
  have hh_ne : meshStep n ≠ 0 := (meshStep_pos j.pos).ne'
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [collocationNode_eq_affine_ref n r j k, collocationNode_eq_affine_ref n r j m]
  have hnum : t - (uniformGridNode n j.val + collocationNode 1 r 0 m * meshStep n) =
      ((t - uniformGridNode n j.val) / meshStep n - collocationNode 1 r 0 m) * meshStep n := by
    field_simp [hh_ne]; ring
  have hden : (uniformGridNode n j.val + collocationNode 1 r 0 k * meshStep n) -
      (uniformGridNode n j.val + collocationNode 1 r 0 m * meshStep n) =
      (collocationNode 1 r 0 k - collocationNode 1 r 0 m) * meshStep n := by ring
  rw [hnum, hden, ← div_eq_inv_mul, ← div_eq_inv_mul, mul_div_mul_right _ _ hh_ne]
/-- Uniform bound on the sum of absolute values of the cellwise Lagrange basis functions across
`uniformSubinterval n j`. -/
theorem sum_abs_eval_basis_collocationNode_le (n r : ℕ) (j : Fin n) {t : ℝ}
    (ht : t ∈ uniformSubinterval n j) : (∑ k : Fin (2 * r + 1),
        |(Lagrange.basis Finset.univ (collocationNode n r j) k).eval t|) ≤
      refLebesgueConst r := by
  let s : ℝ := (t - uniformGridNode n j.val) / meshStep n
  have hh_pos : 0 < meshStep n := meshStep_pos j.pos
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
    have hstep := uniformGridNode_succ_sub j.pos j.val
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le,
      (div_le_one hh_pos).mpr (by linarith [ht.2])⟩
  have hsum_eq : (∑ k : Fin (2 * r + 1),
          |(Lagrange.basis Finset.univ (collocationNode n r j) k).eval t|) =
        Lagrange.lebesgueFunction 0 1 (collocationNode 1 r 0) ⟨s, hs_mem⟩ := by
    rw [Lagrange.lebesgueFunction_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_basis_collocationNode_eq_ref]
  rw [hsum_eq, refLebesgueConst_def, Lagrange.lebesgueConstant_def]
  exact (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
        (Lagrange.lebesgueFunction 0 1 (collocationNode 1 r 0)) ⟨s, hs_mem⟩)
/-- Cellwise Lebesgue stability bound for `cellInterpPoly` on `uniformSubinterval n j`. -/
theorem abs_eval_cellInterpPoly_le (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ uniformSubinterval n j) :
    |(cellInterpPoly n r j x).eval t| ≤ refLebesgueConst r *
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x (collocationNode n r j k)|) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x (collocationNode n r j k)|)
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (fun k ↦ |x (collocationNode n r j k)|) (Finset.mem_univ 0))
  rw [eval_cellInterpPoly]
  have htri := Finset.abs_sum_le_sum_abs (fun k : Fin (2 * r + 1) ↦ x (collocationNode n r j k) *
        (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t) Finset.univ
  simp only [abs_mul] at htri
  calc |∑ k : Fin (2 * r + 1), x (collocationNode n r j k) *
            (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t|
      ≤ ∑ k : Fin (2 * r + 1),
          M * |(Lagrange.basis Finset.univ (collocationNode n r j) k).eval t| :=
        htri.trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun i ↦ |x (collocationNode n r j i)|) (Finset.mem_univ k))
          (abs_nonneg _))
    _ = (∑ k : Fin (2 * r + 1),
          |(Lagrange.basis Finset.univ (collocationNode n r j) k).eval t|) * M := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ refLebesgueConst r * M :=
        mul_le_mul_of_nonneg_right (sum_abs_eval_basis_collocationNode_le n r j ht) hM_nonneg
/-- Cellwise interpolation error bound via partition of unity `∑ k, ℓ_k(t) = 1`. -/
theorem abs_sub_eval_cellInterpPoly_le (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ uniformSubinterval n j) :
    |x t - (cellInterpPoly n r j x).eval t| ≤ refLebesgueConst r *
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |x t - x (collocationNode n r j k)|) := by
  have hsum_one : ∑ k : Fin (2 * r + 1),
      (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t = 1 := by
    rw [← eval_finsetSum,
      Lagrange.sum_basis (injective_collocationNode n r j).injOn Finset.univ_nonempty, eval_one]
  have hdiff : x t - (cellInterpPoly n r j x).eval t =
      (cellInterpPoly n r j (fun s ↦ x t - x s)).eval t := by
    calc x t - (cellInterpPoly n r j x).eval t = x t * (∑ k : Fin (2 * r + 1),
            (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t) -
          ∑ k : Fin (2 * r + 1), x (collocationNode n r j k) *
              (Lagrange.basis Finset.univ (collocationNode n r j) k).eval t := by
          rw [hsum_one, mul_one, eval_cellInterpPoly]
      _ = (cellInterpPoly n r j (fun s ↦ x t - x s)).eval t := by
          rw [eval_cellInterpPoly, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  rw [hdiff]; exact abs_eval_cellInterpPoly_le n r j (fun s ↦ x t - x s) ht
/-- Restrict an almost-everywhere predicate from a superset `t` to a subset `s ⊆ t`. -/
lemma ae_restrict_of_subset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t) {P : α → Prop} (h : ∀ᵐ x ∂(μ.restrict t), P x) :
    ∀ᵐ x ∂(μ.restrict s), P x :=
  h.filter_mono (ae_mono (Measure.restrict_mono hst le_rfl))
/-- Glue almost-everywhere cellwise properties on `uniformSubinterval n j` (`0 < n`) to `[0, 1]`. -/
lemma ae_restrict_Icc_of_forall_subinterval {n : ℕ} (hn : 0 < n) {P : ℝ → Prop}
    (h : ∀ j : Fin n, ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), P t) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), P t := by
  rw [← iUnion_uniformSubinterval hn, ae_restrict_iUnion_iff]; exact h
/-- The piecewise polynomial subspace `X_n ≤ L^∞[0, 1]` consisting of bounded measurable classes
whose restriction to each subinterval `uniformSubinterval n j` agrees almost everywhere with a
polynomial of degree at most `2 * r` (and `0` in the degenerate `n = 0` partition). -/
noncomputable def piecewisePolySubspace (n r : ℕ) :
    Submodule ℝ (Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) where
  carrier := {u | (n = 0 → u = 0) ∧ ∀ j : Fin n, ∃ p ∈ degreeLE ℝ (2 * r),
        ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = p.eval t}
  zero_mem' := by
    refine ⟨fun _ ↦ rfl, fun j ↦ ⟨0, zero_mem _, ?_⟩⟩
    filter_upwards [ae_restrict_of_subset (uniformSubinterval_subset_Icc n j)
      (Lp.coeFn_zero ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1)))] with t ht
    rw [ht, Pi.zero_apply, eval_zero]
  add_mem' {u₁ u₂} hu₁ hu₂ := by
    refine ⟨fun hn0 ↦ by rw [hu₁.1 hn0, hu₂.1 hn0, add_zero], fun j ↦ ?_⟩
    obtain ⟨p₁, hp₁, h₁⟩ := hu₁.2 j; obtain ⟨p₂, hp₂, h₂⟩ := hu₂.2 j
    refine ⟨p₁ + p₂, add_mem hp₁ hp₂, ?_⟩
    filter_upwards [ae_restrict_of_subset (uniformSubinterval_subset_Icc n j) (Lp.coeFn_add u₁ u₂),
      h₁, h₂] with t ht ht₁ ht₂
    rw [ht, Pi.add_apply, ht₁, ht₂, eval_add]
  smul_mem' c {u} hu := by
    refine ⟨fun hn0 ↦ by rw [hu.1 hn0, smul_zero], fun j ↦ ?_⟩
    obtain ⟨p, hp, h⟩ := hu.2 j
    refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
    filter_upwards [ae_restrict_of_subset (uniformSubinterval_subset_Icc n j) (Lp.coeFn_smul c u),
      h] with t ht htu
    rw [ht, Pi.smul_apply, htu, eval_smul, smul_eq_mul]
theorem mem_piecewisePolySubspace_def {n r : ℕ} {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} :
    u ∈ piecewisePolySubspace n r ↔ (n = 0 → u = 0) ∧ ∀ j : Fin n, ∃ p ∈ degreeLE ℝ (2 * r),
          ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = p.eval t := by rfl
@[simp, grind =] theorem mem_piecewisePolySubspace_iff {n r : ℕ} (hn : 0 < n)
    {u : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))} : u ∈ piecewisePolySubspace n r ↔
      ∀ j : Fin n, ∃ p ∈ degreeLE ℝ (2 * r),
        ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), u t = p.eval t := by
  simp [mem_piecewisePolySubspace_def, hn.ne']
@[simp, grind =]
theorem piecewisePolySubspace_zero_left (r : ℕ) : piecewisePolySubspace 0 r = ⊥ := by
  ext u; simp [mem_piecewisePolySubspace_def]
/-- Piecewise polynomial function assembled cell-by-cell on `(t_j, t_{j+1}]`. -/
noncomputable def cellPieceFun (n : ℕ) (p : Fin n → ℝ[X]) (t : ℝ) : ℝ :=
  ∑ j : Fin n, (Ioc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1))).indicator
      (fun s ↦ (p j).eval s) t
/-- Any cellwise polynomial assembly `cellPieceFun n p` belongs to `L^∞([0, 1])`. -/
theorem memLp_top_cellPieceFun (n : ℕ) (p : Fin n → ℝ[X]) :
    MemLp (cellPieceFun n p) ⊤ (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmeas : Measurable (cellPieceFun n p) := Finset.measurable_sum Finset.univ fun j _ ↦
      (p j).continuous.measurable.indicator measurableSet_Ioc
  refine memLp_top_of_bound hmeas.aestronglyMeasurable
    (∑ j : Fin n, ‖(p j).toContinuousMapOn (Icc (0 : ℝ) 1)‖) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine .of_forall fun t ht ↦ ?_
  rw [cellPieceFun, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hmem : t ∈ Ioc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1))
  · rw [indicator_of_mem hmem]
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm ((p j).toContinuousMapOn (Icc (0 : ℝ) 1)) ⟨t, ht⟩
  · rw [indicator_of_notMem hmem, abs_zero]; exact norm_nonneg _
private lemma cellPieceFun_eq_on_Ioc {n : ℕ} (p : Fin n → ℝ[X]) (j : Fin n) {t : ℝ}
    (ht : t ∈ Ioc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1))) :
    cellPieceFun n p t = (p j).eval t := by
  rw [cellPieceFun, Finset.sum_eq_single j]
  · exact indicator_of_mem ht _
  · intro i _ hij
    refine indicator_of_notMem (fun hti ↦ ?_) _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · linarith [monotone_uniformGridNode n (Nat.succ_le_of_lt hlt), hti.2, ht.1]
    · linarith [monotone_uniformGridNode n (Nat.succ_le_of_lt hgt), ht.2, hti.1]
  · exact fun h ↦ absurd (Finset.mem_univ j) h
private lemma ae_restrict_uniformSubinterval_cellPieceFun {n : ℕ} (p : Fin n → ℝ[X]) (j : Fin n) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), cellPieceFun n p t = (p j).eval t := by
  rw [uniformSubinterval_def, ae_restrict_iff' measurableSet_Icc]
  have hsing : ({uniformGridNode n j.val} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton _
  filter_upwards [hsing] with t ht_ne ht_mem
  exact cellPieceFun_eq_on_Ioc p j
    ⟨lt_of_le_of_ne ht_mem.1 (Ne.symm (by simpa using ht_ne)), ht_mem.2⟩
/-- Linear embedding assembling cellwise polynomials of degree `≤ 2 * r` into `LpIcc`. -/
noncomputable def piecewisePolyAssembleMap (n r : ℕ) : (Fin n → degreeLE ℝ (2 * r)) →ₗ[ℝ]
      LpIcc where
  toFun p := (memLp_top_cellPieceFun n (fun j ↦ (p j).1)).toLp (cellPieceFun n (fun j ↦ (p j).1))
  map_add' p₁ p₂ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_top_cellPieceFun n (fun j ↦ ((p₁ + p₂) j).1)),
      Lp.coeFn_add ((memLp_top_cellPieceFun n (fun j ↦ (p₁ j).1)).toLp _)
        ((memLp_top_cellPieceFun n (fun j ↦ (p₂ j).1)).toLp _),
      MemLp.coeFn_toLp (memLp_top_cellPieceFun n (fun j ↦ (p₁ j).1)),
      MemLp.coeFn_toLp (memLp_top_cellPieceFun n (fun j ↦ (p₂ j).1))] with t h12 ha h1 h2
    rw [h12, ha, Pi.add_apply, h1, h2]; simp only [cellPieceFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases ht : t ∈ Ioc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) <;>
      simp [ht]
  map_smul' c p := by
    rw [RingHom.id_apply]; refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_top_cellPieceFun n (fun j ↦ ((c • p) j).1)),
      Lp.coeFn_smul c ((memLp_top_cellPieceFun n (fun j ↦ (p j).1)).toLp _),
      MemLp.coeFn_toLp (memLp_top_cellPieceFun n (fun j ↦ (p j).1))] with t hcp hs hp
    rw [hcp, hs, Pi.smul_apply, hp, smul_eq_mul, cellPieceFun, cellPieceFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases ht : t ∈ Ioc (uniformGridNode n j.val) (uniformGridNode n (j.val + 1)) <;>
      simp [ht, eval_smul]
/-- Almost-everywhere evaluation of `piecewisePolyAssembleMap n r p` on subinterval `j`. -/
lemma ae_eq_piecewisePolyAssembleMap (n r : ℕ)
    (p : Fin n → degreeLE ℝ (2 * r)) (j : Fin n) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      piecewisePolyAssembleMap n r p t = (p j).1.eval t := by
  filter_upwards [ae_restrict_of_subset (uniformSubinterval_subset_Icc n j)
      (MemLp.coeFn_toLp (memLp_top_cellPieceFun n (fun i ↦ (p i).1))),
    ae_restrict_uniformSubinterval_cellPieceFun (fun i ↦ (p i).1) j] with t ht₁ ht₂
  exact ht₁.trans ht₂
/-- Every `piecewisePolyAssembleMap n r p` belongs to `piecewisePolySubspace n r`. -/
lemma piecewisePolyAssembleMap_mem (n r : ℕ) (p : Fin n → degreeLE ℝ (2 * r)) :
    piecewisePolyAssembleMap n r p ∈ piecewisePolySubspace n r := by
  refine ⟨fun hn0 ↦ ?_, fun j ↦ ⟨(p j).1, (p j).2, ae_eq_piecewisePolyAssembleMap n r p j⟩⟩
  subst hn0; refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_top_cellPieceFun 0 (fun j ↦ (p j).1)),
    Lp.coeFn_zero ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))] with t ht h0
  change (memLp_top_cellPieceFun 0 (fun j ↦ (p j).1)).toLp _ t = (0 : LpIcc) t
  rw [ht, h0, Pi.zero_apply]; simp [cellPieceFun]
/-- Canonical `ℝ`-linear equivalence assembling cellwise polynomials of degree at most `2 * r` into
elements of `piecewisePolySubspace n r`. -/
noncomputable def piecewisePolyEquiv (n r : ℕ) :
    (Fin n → degreeLE ℝ (2 * r)) ≃ₗ[ℝ] piecewisePolySubspace n r :=
  LinearEquiv.ofBijective ((piecewisePolyAssembleMap n r).codRestrict (piecewisePolySubspace n r)
      (piecewisePolyAssembleMap_mem n r))
    ⟨fun p₁ p₂ hp ↦ by
      have hsub : piecewisePolyAssembleMap n r p₁ = piecewisePolyAssembleMap n r p₂ :=
        congrArg Subtype.val hp
      funext j; ext1
      have hdiff_le : ∀ᵐ t ∂(volume.restrict (Icc (uniformGridNode n j.val)
          (uniformGridNode n (j.val + 1)))), |((p₁ j).1 - (p₂ j).1).eval t| ≤ 0 := by
        rw [← uniformSubinterval_def]
        filter_upwards [ae_eq_piecewisePolyAssembleMap n r p₁ j,
          ae_eq_piecewisePolyAssembleMap n r p₂ j] with t h1 h2
        rw [eval_sub, ← h1, ← h2, hsub, sub_self, abs_zero]
      have hall := continuous_le_of_ae_restrict_Icc (uniformGridNode_lt_succ j.pos j.val)
        (continuous_abs.comp ((p₁ j).1 - (p₂ j).1).continuous) hdiff_le
      have hroots : (fun k ↦ ((p₁ j).1 - (p₂ j).1).eval (collocationNode n r j k)) = 0 :=
        funext fun k ↦ abs_nonpos_iff.mp (hall _ (collocationNode_mem_uniformSubinterval n r j k))
      refine sub_eq_zero.mp ?_
      rw [← cellInterpPoly_eval_eq_self n r j (sub_mem (p₁ j).2 (p₂ j).2),
        cellInterpPoly_def, hroots, map_zero],
     fun ⟨u, hu⟩ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨fun j ↦ j.elim0, Subtype.ext ?_⟩
        change piecewisePolyAssembleMap 0 r (fun j ↦ j.elim0) = u
        rw [hu.1 rfl]; exact (piecewisePolyAssembleMap_mem 0 r _).1 rfl
      · classical
        choose p hp_deg hp_ae using hu.2
        refine ⟨fun j ↦ ⟨p j, hp_deg j⟩, Subtype.ext (Lp.ext ?_)⟩
        refine ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_
        filter_upwards [ae_eq_piecewisePolyAssembleMap n r (fun i ↦ ⟨p i, hp_deg i⟩) j,
          hp_ae j] with t ht₁ htu
        exact ht₁.trans htu.symm⟩
/-- Almost-everywhere evaluation of `piecewisePolyEquiv n r p` on subinterval `j`. -/
theorem ae_eq_piecewisePolyEquiv (n r : ℕ) (p : Fin n → degreeLE ℝ (2 * r)) (j : Fin n) :
    ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)),
      (piecewisePolyEquiv n r p : Lp ℝ ⊤ (volume.restrict (Icc (0 : ℝ) 1))) t = (p j).1.eval t :=
  ae_eq_piecewisePolyAssembleMap n r p j
private noncomputable def degreeLEEquivPi (m : ℕ) : degreeLE ℝ m ≃ₗ[ℝ] (Fin (m + 1) → ℝ) := by
  let v : Fin (m + 1) → ℝ := fun k ↦ (k.val : ℝ)
  have hv : InjOn v (Finset.univ : Finset (Fin (m + 1))) :=
    (Nat.cast_injective.comp Fin.val_injective).injOn
  have heq_sub : degreeLT ℝ (Finset.univ : Finset (Fin (m + 1))).card = degreeLE ℝ m := by
    rw [Finset.card_univ, Fintype.card_fin, degreeLT_succ_eq_degreeLE]
  exact (LinearEquiv.ofEq _ _ heq_sub.symm).trans ((Lagrange.funEquivDegreeLT hv).trans
      (LinearEquiv.funCongrLeft ℝ ℝ
        ⟨fun i : Fin (m + 1) ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩))
/-- Finite-dimensionality of `piecewisePolySubspace n r`. -/
instance instModuleFinitePiecewisePolySubspace (n r : ℕ) :
    Module.Finite ℝ (piecewisePolySubspace n r) := by
  have heq : (2 * (r : WithBot ℕ)) = ((2 * r : ℕ) : WithBot ℕ) := by push_cast; rfl
  have hdeg : Module.Finite ℝ (degreeLE ℝ (2 * r)) := by
    rw [heq]; exact Module.Finite.equiv (degreeLEEquivPi (2 * r)).symm
  exact Module.Finite.equiv (piecewisePolyEquiv n r)
/-- The dimension of `piecewisePolySubspace n r` over `ℝ` equals `n * (2 * r + 1)`. -/
@[simp] theorem finrank_piecewisePolySubspace (n r : ℕ) :
    Module.finrank ℝ (piecewisePolySubspace n r) = n * (2 * r + 1) := by
  have heq : (2 * (r : WithBot ℕ)) = ((2 * r : ℕ) : WithBot ℕ) := by push_cast; rfl
  have hdeg_fin : Module.Finite ℝ (degreeLE ℝ (2 * r)) := by
    rw [heq]; exact Module.Finite.equiv (degreeLEEquivPi (2 * r)).symm
  have hdeg_rank : Module.finrank ℝ (degreeLE ℝ (2 * r)) = 2 * r + 1 := by
    rw [heq, LinearEquiv.finrank_eq (degreeLEEquivPi (2 * r)), Module.finrank_pi, Fintype.card_fin]
  rw [← LinearEquiv.finrank_eq (piecewisePolyEquiv n r),
    Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hdeg_rank]

end CellInterpAndSubspace


end Papers.arxiv_2406_12343
