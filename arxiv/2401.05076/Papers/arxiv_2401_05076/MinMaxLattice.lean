module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniela Lupu and Ion Necoara, "Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks", arXiv:2401.05076 (v1),
https://arxiv.org/abs/2401.05076 (Systems and Control Letters, 2024). Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Optimization.PiecewiseLinear.MaxMinLattice

/-!
# HardTanh Activation and Min-Max Affine Lattice Functions

This module formalizes the parametric HardTanh activation function, scalar min-max affine
functions, Ovchinnikov's piecewise-affine to min-max representation (Lemma 1), lattice and
composition closure properties, and counterexamples to multiplication closure and unguarded
disjoint-interval HardTanh maximum bounds for Section 2.1, Section 2.2, and Section 3 of Lupu and
Necoara, *Exact representation and efficient approximations of linear model predictive control laws
via HardTanh type deep neural networks* (`arXiv:2401.05076v1`).

## Main declarations

- `Papers.arxiv_2401_05076.hardTanh`, `Papers.arxiv_2401_05076.hardTanh_def`,
  `Papers.arxiv_2401_05076.hardTanh_apply`, `Papers.arxiv_2401_05076.hardTanh_of_le`,
  `Papers.arxiv_2401_05076.hardTanh_of_mem`, `Papers.arxiv_2401_05076.hardTanh_of_ge`,
  `Papers.arxiv_2401_05076.hardTanh_mem_Icc`, `Papers.arxiv_2401_05076.hardTanh_eq_projIcc`,
  `Papers.arxiv_2401_05076.abs_hardTanh_sub_le`, `Papers.arxiv_2401_05076.monotone_hardTanh`,
  `Papers.arxiv_2401_05076.continuous_hardTanh`,
  `Papers.arxiv_2401_05076.max_eq_hardTanh_add_hardTanh`,
  `Papers.arxiv_2401_05076.max_eq_hardTanh_disjoint_intervals_counterexample`,
  `Papers.arxiv_2401_05076.max_eq_hardTanh_disjoint_intervals_affine_counterexample`,
  `Papers.arxiv_2401_05076.vecHardTanh`, `Papers.arxiv_2401_05076.vecHardTanh_def`,
  `Papers.arxiv_2401_05076.vecHardTanh_apply`, `Papers.arxiv_2401_05076.vecHardTanh_mem_box`,
  `Papers.arxiv_2401_05076.vecHardTanh_of_mem`,
  `Papers.arxiv_2401_05076.sum_sq_vecHardTanh_sub_le`.
- `Papers.arxiv_2401_05076.minMaxEval`, `Papers.arxiv_2401_05076.minMaxEval_def`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn`, `Papers.arxiv_2401_05076.isMinMaxAffineOn_def`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_iff`, `Papers.arxiv_2401_05076.IsMinMaxAffineOn.mono`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.congr`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_affine`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_const`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_coord`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.continuousOn`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.continuous`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.exists_finset_affine_cover`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_of_continuousOn_convex_pwa`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_univ_of_continuous_finset_cover`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.neg`, `Papers.arxiv_2401_05076.IsMinMaxAffineOn.smul`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.add`, `Papers.arxiv_2401_05076.isMinMaxAffineOn_sum`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.max`, `Papers.arxiv_2401_05076.IsMinMaxAffineOn.min`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.hardTanh`,
  `Papers.arxiv_2401_05076.IsMinMaxAffineOn.comp`,
  `Papers.arxiv_2401_05076.not_isMinMaxAffineOn_sq_Icc`,
  `Papers.arxiv_2401_05076.not_isMinMaxAffineOn_sq`.

## Source correspondence

Corresponds to `main_rev1.tex` (`arXiv:2401.05076v1`):

- Section 2.1, Lemma 1 (unlabeled, lines 319–324):
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_of_continuousOn_convex_pwa`.
- Section 3, Eq. (12) (lines 420–426):
  `Papers.arxiv_2401_05076.hardTanh`, `Papers.arxiv_2401_05076.vecHardTanh`,
  `Papers.arxiv_2401_05076.hardTanh_of_le`, `Papers.arxiv_2401_05076.hardTanh_of_mem`,
  `Papers.arxiv_2401_05076.hardTanh_of_ge`.
- Section 3, Lemma 3 two-argument maximum identity (lines 470–475):
  `Papers.arxiv_2401_05076.max_eq_hardTanh_add_hardTanh`.
-/

@[expose] public section

open Matrix Set Optimization
open scoped BigOperators

namespace Papers.arxiv_2401_05076

/-! ### 1. Parametric HardTanh activation function -/

section HardTanh

/-- Parametric HardTanh clamping activation `η(z, lo, hi) = min hi (max z lo)`. -/
def hardTanh (lo hi z : ℝ) : ℝ :=
  min hi (max z lo)

/-- Curried definitional formula for `Optimization.hardTanh`. -/
theorem hardTanh_def (lo hi : ℝ) :
    hardTanh lo hi = fun z ↦ min hi (max z lo) := rfl

/-- Pointwise evaluation formula for `Optimization.hardTanh`. -/
@[simp, grind =]
theorem hardTanh_apply (lo hi z : ℝ) :
    hardTanh lo hi z = min hi (max z lo) := rfl

/-- `hardTanh lo hi z` equals `lo` when `lo ≤ hi` and `z ≤ lo`. -/
theorem hardTanh_of_le {lo hi z : ℝ} (h : lo ≤ hi) (hz : z ≤ lo) :
    hardTanh lo hi z = lo := by
  rw [hardTanh_apply, max_eq_right hz, min_eq_right h]

/-- `hardTanh lo hi z` equals `z` when `z ∈ Icc lo hi`. -/
theorem hardTanh_of_mem {lo hi z : ℝ} (hz : z ∈ Icc lo hi) :
    hardTanh lo hi z = z := by
  rw [hardTanh_apply, max_eq_left hz.1, min_eq_right hz.2]

/-- `hardTanh lo hi z` equals `hi` when `hi ≤ z` and `lo ≤ hi`. -/
theorem hardTanh_of_ge {lo hi z : ℝ} (h : lo ≤ hi) (hz : hi ≤ z) :
    hardTanh lo hi z = hi := by
  rw [hardTanh_apply, max_eq_left (h.trans hz), min_eq_left hz]

/-- `hardTanh lo hi z` always lies in `Icc lo hi` when `lo ≤ hi`. -/
theorem hardTanh_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (z : ℝ) :
    hardTanh lo hi z ∈ Icc lo hi := by
  rw [hardTanh_apply]
  exact ⟨le_min h (le_max_right z lo), min_le_left hi _⟩

/-- Identification of `hardTanh lo hi z` with `Set.projIcc lo hi h z` when `lo ≤ hi`. -/
theorem hardTanh_eq_projIcc {lo hi : ℝ} (h : lo ≤ hi) (z : ℝ) :
    hardTanh lo hi z = (Set.projIcc lo hi h z : ℝ) := by
  rw [hardTanh_apply, Set.coe_projIcc]
  rcases le_total z lo with hzl | hlz
  · rw [max_eq_right hzl, min_eq_right h, min_eq_right (hzl.trans h), max_eq_left hzl]
  · rcases le_total z hi with hzh | hhz
    · rw [max_eq_left hlz, min_eq_right hzh, max_eq_right hlz]
    · rw [max_eq_left hlz, min_eq_left hhz, max_eq_right h]

/-- Non-expansiveness (`1`-Lipschitzness) of `hardTanh lo hi` when `lo ≤ hi`. -/
theorem abs_hardTanh_sub_le {lo hi : ℝ} (h : lo ≤ hi) (x y : ℝ) :
    |hardTanh lo hi x - hardTanh lo hi y| ≤ |x - y| := by
  have h1 : ∀ a b : ℝ, a ≤ b → hardTanh lo hi b - hardTanh lo hi a ≤ b - a := fun a b hab ↦ by
    rw [hardTanh_apply, hardTanh_apply]
    rcases le_total a lo with hal | hla
    · rw [max_eq_right hal, min_eq_right h]
      rcases le_total b lo with hbl | hlb
      · rw [max_eq_right hbl, min_eq_right h]; linarith
      · rcases le_total b hi with hbh | hhb
        · rw [max_eq_left hlb, min_eq_right hbh]; linarith
        · rw [max_eq_left hlb, min_eq_left hhb]; linarith
    · rcases le_total a hi with hah | hha
      · rw [max_eq_left hla, min_eq_right hah]
        rcases le_total b hi with hbh | hhb
        · rw [max_eq_left (hla.trans hab), min_eq_right hbh]
        · rw [max_eq_left (hla.trans hab), min_eq_left hhb]; linarith
      · rw [max_eq_left hla, min_eq_left hha, max_eq_left (hla.trans hab),
          min_eq_left (hha.trans hab)]
        linarith
  rcases le_total x y with hxy | hyx
  · have hmono : hardTanh lo hi x ≤ hardTanh lo hi y :=
      min_le_min_left hi (max_le_max_right lo hxy)
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1 x y hxy
  · have hmono : hardTanh lo hi y ≤ hardTanh lo hi x :=
      min_le_min_left hi (max_le_max_right lo hyx)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1 y x hyx

/-- Monotonicity of `hardTanh lo hi` in its input. -/
theorem monotone_hardTanh (lo hi : ℝ) : Monotone (hardTanh lo hi) := fun _ _ hxy ↦
  min_le_min_left hi (max_le_max_right lo hxy)

/-- Continuity of `hardTanh lo hi`. -/
theorem continuous_hardTanh (lo hi : ℝ) : Continuous (hardTanh lo hi) :=
  continuous_const.min (continuous_id.max continuous_const)

/-- Exact two-argument maximum identity using two HardTanh neurons: for `u₁ ∈ Icc lo₁ hi₁` and
`u₂ ∈ Icc lo₂ hi₂`,
`max u₁ u₂ = hardTanh 0 (max 0 (hi₂ - lo₁)) (u₂ - u₁) + hardTanh lo₁ hi₁ u₁`. -/
theorem max_eq_hardTanh_add_hardTanh {lo₁ hi₁ lo₂ hi₂ u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Icc lo₁ hi₁) (hu₂ : u₂ ∈ Icc lo₂ hi₂) :
    max u₁ u₂ = hardTanh 0 (max 0 (hi₂ - lo₁)) (u₂ - u₁) + hardTanh lo₁ hi₁ u₁ := by
  rw [hardTanh_of_mem hu₁, hardTanh_apply]
  have hdiff : u₂ - u₁ ≤ max 0 (hi₂ - lo₁) :=
    (sub_le_sub hu₂.2 hu₁.1).trans (le_max_right _ _)
  rcases le_total u₁ u₂ with h12 | h21
  · rw [max_eq_right h12, max_eq_left (sub_nonneg.mpr h12), min_eq_right hdiff]
    ring
  · rw [max_eq_left h21, max_eq_right (sub_nonpos.mpr h21), min_eq_right (le_max_left 0 _)]
    ring

/-- Counterexample showing that `hardTanh 0 (hi₂ - lo₁) (u₂ - u₁) + hardTanh lo₁ hi₁ u₁` fails to
equal `max u₁ u₂` when `hi₂ < lo₁`: for `u₁ = 2 ∈ Icc 2 3` and `u₂ = 1 ∈ Icc 0 1`,
`max 2 1 = 2` whereas `hardTanh 0 (1 - 2) (1 - 2) + hardTanh 2 3 2 = 1`. -/
theorem max_eq_hardTanh_disjoint_intervals_counterexample :
    (2 : ℝ) ∈ Icc (2 : ℝ) 3 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
    hardTanh 0 (1 - 2) (1 - 2) + hardTanh 2 3 2 = 1 ∧
    max (2 : ℝ) 1 = 2 ∧
    hardTanh 0 (1 - 2) (1 - 2) + hardTanh 2 3 2 ≠ max (2 : ℝ) 1 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩ <;>
    simp [hardTanh_apply] <;> norm_num

/-- Counterexample on a compact convex domain showing that the unguarded two-neuron expression
`hardTanh 0 (hi₂ - lo₁) (A₂ x - A₁ x) + hardTanh lo₁ hi₁ (A₁ x)` fails when the exact ranges of
two affine functions are disjoint: on `X = {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1}`, the affine
functions `A₁ x = x 0 + 2` and `A₂ x = x 0` attain their exact minimum and maximum values
`[2, 3]` and `[0, 1]` on `X`, yet at `x = (fun _ ↦ 1) ∈ X` (where `A₁ x = 3` and `A₂ x = 1`),
`hardTanh 0 (1 - 2) (1 - 3) + hardTanh 2 3 3 = 2 ≠ 3 = max 3 1`. -/
theorem max_eq_hardTanh_disjoint_intervals_affine_counterexample :
    let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    let A₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 + 2
    let A₂ : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    let x₁ : Fin 1 → ℝ := fun _ ↦ 1
    IsCompact X ∧ Convex ℝ X ∧ x₀ ∈ X ∧ x₁ ∈ X ∧
    IsMinOn A₁ X x₀ ∧ IsMaxOn A₁ X x₁ ∧ A₁ x₀ = 2 ∧ A₁ x₁ = 3 ∧
    IsMinOn A₂ X x₀ ∧ IsMaxOn A₂ X x₁ ∧ A₂ x₀ = 0 ∧ A₂ x₁ = 1 ∧
    hardTanh 0 (A₂ x₁ - A₁ x₀) (A₂ x₁ - A₁ x₁) + hardTanh (A₁ x₀) (A₁ x₁) (A₁ x₁) = 2 ∧
    max (A₁ x₁) (A₂ x₁) = 3 ∧
    hardTanh 0 (A₂ x₁ - A₁ x₀) (A₂ x₁ - A₁ x₁) + hardTanh (A₁ x₀) (A₁ x₁) (A₁ x₁) ≠
      max (A₁ x₁) (A₂ x₁) := by
  intro X A₁ A₂ x₀ x₁
  have hXeq : X = Icc x₀ x₁ := by
    ext x
    simp [X, x₀, x₁, Pi.le_def, Fin.forall_fin_one]
  have hXcomp : IsCompact X := hXeq ▸ isCompact_Icc
  have hXconv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    have h0 : a * x 0 + b * y 0 ∈ Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 hx hy ha hb hab
    simpa [X, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hx₀ : x₀ ∈ X := by simp [X, x₀]
  have hx₁ : x₁ ∈ X := by simp [X, x₁]
  have hmin₁ : IsMinOn A₁ X x₀ := fun x hx ↦ by
    change A₁ x₀ ≤ A₁ x
    simp only [A₁, x₀]
    linarith [hx.1]
  have hmax₁ : IsMaxOn A₁ X x₁ := fun x hx ↦ by
    change A₁ x ≤ A₁ x₁
    simp only [A₁, x₁]
    linarith [hx.2]
  have hmin₂ : IsMinOn A₂ X x₀ := fun x hx ↦ by
    change A₂ x₀ ≤ A₂ x
    simp only [A₂, x₀]
    exact hx.1
  have hmax₂ : IsMaxOn A₂ X x₁ := fun x hx ↦ by
    change A₂ x ≤ A₂ x₁
    simp only [A₂, x₁]
    exact hx.2
  have hA₁₀ : A₁ x₀ = 2 := by simp [A₁, x₀]
  have hA₁₁ : A₁ x₁ = 3 := by norm_num [A₁, x₁]
  have hA₂₀ : A₂ x₀ = 0 := by simp [A₂, x₀]
  have hA₂₁ : A₂ x₁ = 1 := by simp [A₂, x₁]
  refine ⟨hXcomp, hXconv, hx₀, hx₁, hmin₁, hmax₁, hA₁₀, hA₁₁, hmin₂, hmax₂, hA₂₀, hA₂₁, ?_, ?_,
    ?_⟩
  · rw [hA₁₀, hA₁₁, hA₂₁]
    simp [hardTanh_apply]
    norm_num
  · rw [hA₁₁, hA₂₁]
    norm_num
  · rw [hA₁₀, hA₁₁, hA₂₁]
    simp [hardTanh_apply]
    norm_num

/-- Vectorwise HardTanh activation applying per-coordinate bounds `(lo i, hi i)`. -/
def vecHardTanh {n : ℕ} (lo hi x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ hardTanh (lo i) (hi i) (x i)

/-- Curried definitional formula for `Optimization.vecHardTanh`. -/
theorem vecHardTanh_def {n : ℕ} (lo hi : Fin n → ℝ) :
    vecHardTanh lo hi = fun x i ↦ hardTanh (lo i) (hi i) (x i) := rfl

/-- Coordinatewise evaluation of `Optimization.vecHardTanh`. -/
@[simp, grind =]
theorem vecHardTanh_apply {n : ℕ} (lo hi x : Fin n → ℝ) (i : Fin n) :
    vecHardTanh lo hi x i = hardTanh (lo i) (hi i) (x i) := rfl

/-- `vecHardTanh lo hi` maps into the coordinate box `{y | ∀ i, y i ∈ Icc (lo i) (hi i)}`. -/
theorem vecHardTanh_mem_box {n : ℕ} {lo hi : Fin n → ℝ} (h : ∀ i, lo i ≤ hi i)
    (x : Fin n → ℝ) (i : Fin n) :
    vecHardTanh lo hi x i ∈ Icc (lo i) (hi i) :=
  hardTanh_mem_Icc (h i) (x i)

/-- `vecHardTanh lo hi` acts as the identity on vectors inside the box `[lo, hi]`. -/
theorem vecHardTanh_of_mem {n : ℕ} {lo hi x : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (lo i) (hi i)) :
    vecHardTanh lo hi x = x :=
  funext fun i ↦ hardTanh_of_mem (hx i)

/-- Euclidean `1`-Lipschitzness of `vecHardTanh lo hi` on `Fin n → ℝ` (measured via sum of
squares). -/
theorem sum_sq_vecHardTanh_sub_le {n : ℕ} {lo hi : Fin n → ℝ} (h : ∀ i, lo i ≤ hi i)
    (x y : Fin n → ℝ) :
    ∑ i : Fin n, (vecHardTanh lo hi x i - vecHardTanh lo hi y i) ^ 2 ≤
      ∑ i : Fin n, (x i - y i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [vecHardTanh_apply, vecHardTanh_apply, ← sq_abs (hardTanh (lo i) (hi i) (x i) - _),
    ← sq_abs (x i - y i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_hardTanh_sub_le (h i) (x i) (y i)) 2

end HardTanh

/-! ### 2. Min-max affine functions and lattice closure properties -/

section MinMaxAffine

/-- An explicit scalar min-max affine representation over `Fin n → ℝ`:
`f x = min_{i : Fin l} max_{j ∈ C i} (c j ⬝ᵥ x + d j)` with `0 < l` and each `C i` nonempty. -/
def minMaxEval {n m l : ℕ} (hl : 0 < l)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun i ↦
    (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j

/-- Defining formula for `Optimization.minMaxEval`. -/
theorem minMaxEval_def {n m l : ℕ} (hl : 0 < l)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty) (x : Fin n → ℝ) :
    minMaxEval hl c d C hC x =
      Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun i ↦
        (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j := rfl

/-- A scalar function `f : (Fin n → ℝ) → ℝ` is a *min-max affine function* on `X ⊆ ℝⁿ` if it
agrees on `X` with `min_{i : Fin l} max_{j ∈ C i} (c j ⬝ᵥ x + d j)` for some finite family of
affine functions `(c j, d j)` (`j : Fin m`) and nonempty index sets `C i ⊆ Fin m` (`i : Fin l`,
`0 < l`). -/
def IsMinMaxAffineOn {n : ℕ} (X : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (m l : ℕ) (hl : 0 < l) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty),
    ∀ x ∈ X, f x = minMaxEval hl c d C hC x

/-- Defining formula for `Optimization.IsMinMaxAffineOn`. -/
theorem isMinMaxAffineOn_def {n : ℕ} (X : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsMinMaxAffineOn X f =
      (∃ (m l : ℕ) (hl : 0 < l) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
        (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty),
        ∀ x ∈ X, f x = minMaxEval hl c d C hC x) := rfl

/-- Unfolding equivalence for `Optimization.IsMinMaxAffineOn`. -/
@[simp, grind =]
theorem isMinMaxAffineOn_iff {n : ℕ} (X : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    IsMinMaxAffineOn X f ↔
      ∃ (m l : ℕ) (hl : 0 < l) (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
        (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty),
        ∀ x ∈ X, f x = minMaxEval hl c d C hC x := Iff.rfl

private def mkAffineMap {n : ℕ} (c : Fin n → ℝ) (d : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun := fun x ↦ c ⬝ᵥ x + d
  linear :=
    { toFun := fun x ↦ c ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add c x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  map_vadd' := fun p v ↦ by simp [vadd_eq_add, dotProduct_add]; ring

private lemma affineMap_apply_eq {n : ℕ} (φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    φ x = φ.linear x + φ 0 := by
  have hv := φ.map_vadd (0 : Fin n → ℝ) x
  simpa [vadd_eq_add] using hv

private lemma affineMap_eq_dotProduct_add {n : ℕ} (φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    φ x = (fun k ↦ φ.linear (Pi.single k 1)) ⬝ᵥ x + φ 0 := by
  classical
  have hlin : (fun k ↦ φ.linear (Pi.single k 1)) ⬝ᵥ x = φ.linear x := by
    have hx : x = ∑ k : Fin n, x k • Pi.single (M := fun _ : Fin n ↦ ℝ) k 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hlin, affineMap_apply_eq]

private lemma isMinMaxAffineOn_iff_finset {n : ℕ} {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    IsMinMaxAffineOn X f ↔
      ∃ (𝒯 : Finset (Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ))) (h𝒯 : 𝒯.Nonempty),
        (∀ S ∈ 𝒯, S.Nonempty) ∧
        ∀ x ∈ X, f x = 𝒯.inf' h𝒯 fun S ↦
          if hS : S.Nonempty then S.sup' hS fun φ ↦ φ x else 0 := by
  classical
  constructor
  · rintro ⟨m, l, hl, c, d, C, hC, hrep⟩
    let toAff : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := fun j ↦ mkAffineMap (c j) (d j)
    let imgS : Fin l → Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := fun i ↦ (C i).image toAff
    let 𝒯 : Finset (Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) := Finset.univ.image imgS
    have hU : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
    have h𝒯 : 𝒯.Nonempty := hU.image imgS
    refine ⟨𝒯, h𝒯, ?_, fun x hx ↦ ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      exact (hC i).image toAff
    · rw [hrep x hx, minMaxEval_def]
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' h𝒯 _ fun S hS ↦ ?_
        rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
        have hne : (imgS i).Nonempty := (hC i).image toAff
        simp only [hne, ↓reduceDIte]
        refine (Finset.inf'_le (f := fun r ↦ (C r).sup' (hC r) fun j ↦ c j ⬝ᵥ x + d j)
          (Finset.mem_univ i)).trans ?_
        refine Finset.sup'_le (hC i) _ fun j hj ↦ ?_
        exact Finset.le_sup' (fun φ ↦ φ x) (Finset.mem_image_of_mem toAff hj)
      · refine Finset.le_inf' hU _ fun i _ ↦ ?_
        have hS : imgS i ∈ 𝒯 := Finset.mem_image_of_mem imgS (Finset.mem_univ i)
        have hne : (imgS i).Nonempty := (hC i).image toAff
        refine (Finset.inf'_le (f := fun S ↦ if hS : S.Nonempty then S.sup' hS fun φ ↦ φ x else 0)
          hS).trans ?_
        simp only [hne, ↓reduceDIte]
        refine Finset.sup'_le hne _ fun φ hφ ↦ ?_
        rcases Finset.mem_image.mp hφ with ⟨j, hj, rfl⟩
        exact Finset.le_sup' (fun k ↦ c k ⬝ᵥ x + d k) hj
  · rintro ⟨𝒯, h𝒯, hS_ne, hrep⟩
    let 𝒜 : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := 𝒯.biUnion id
    let e𝒜 := 𝒜.equivFin
    let e𝒯 := 𝒯.equivFin
    have hl : 0 < 𝒯.card := h𝒯.card_pos
    let c : Fin 𝒜.card → Fin n → ℝ := fun j k ↦ (e𝒜.symm j).1.linear (Pi.single k 1)
    let d : Fin 𝒜.card → ℝ := fun j ↦ (e𝒜.symm j).1 0
    have haff_eq : ∀ (j : Fin 𝒜.card) (x : Fin n → ℝ),
        c j ⬝ᵥ x + d j = (e𝒜.symm j).1 x := fun j x ↦
      (affineMap_eq_dotProduct_add (e𝒜.symm j).1 x).symm
    let C : Fin 𝒯.card → Finset (Fin 𝒜.card) := fun i ↦
      Finset.univ.filter fun j ↦ (e𝒜.symm j).1 ∈ (e𝒯.symm i).1
    have hC_ne : ∀ i : Fin 𝒯.card, (C i).Nonempty := fun i ↦ by
      obtain ⟨φ, hφ⟩ := hS_ne (e𝒯.symm i).1 (e𝒯.symm i).2
      have hφ𝒜 : φ ∈ 𝒜 := Finset.mem_biUnion.mpr ⟨(e𝒯.symm i).1, (e𝒯.symm i).2, hφ⟩
      refine ⟨e𝒜 ⟨φ, hφ𝒜⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hφ
    refine ⟨𝒜.card, 𝒯.card, hl, c, d, C, hC_ne, fun x hx ↦ ?_⟩
    rw [hrep x hx, minMaxEval_def]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      set S := (e𝒯.symm i).1
      have hS𝒯 : S ∈ 𝒯 := (e𝒯.symm i).2
      have hSne : S.Nonempty := hS_ne S hS𝒯
      refine (Finset.inf'_le (f := fun T ↦ if hT : T.Nonempty then T.sup' hT fun φ ↦ φ x else 0)
        hS𝒯).trans ?_
      simp only [hSne, ↓reduceDIte]
      refine Finset.sup'_le hSne _ fun φ hφ ↦ ?_
      have hφ𝒜 : φ ∈ 𝒜 := Finset.mem_biUnion.mpr ⟨S, hS𝒯, hφ⟩
      let j : Fin 𝒜.card := e𝒜 ⟨φ, hφ𝒜⟩
      have hjC : j ∈ C i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j, S] using hφ⟩
      have hval : c j ⬝ᵥ x + d j = φ x := by rw [haff_eq]; simp [j]
      rw [← hval]
      exact Finset.le_sup' (fun k ↦ c k ⬝ᵥ x + d k) hjC
    · refine Finset.le_inf' h𝒯 _ fun S hS𝒯 ↦ ?_
      have hSne : S.Nonempty := hS_ne S hS𝒯
      simp only [hSne, ↓reduceDIte]
      let i : Fin 𝒯.card := e𝒯 ⟨S, hS𝒯⟩
      refine (Finset.inf'_le (f := fun r ↦ (C r).sup' (hC_ne r) fun j ↦ c j ⬝ᵥ x + d j)
        (Finset.mem_univ i)).trans ?_
      refine Finset.sup'_le (hC_ne i) _ fun j hj ↦ ?_
      have hmemS : (e𝒜.symm j).1 ∈ S := by
        simpa [C, i] using (Finset.mem_filter.mp hj).2
      rw [haff_eq j x]
      exact Finset.le_sup' (fun φ ↦ φ x) hmemS

/-- Restriction of `IsMinMaxAffineOn` to a subset. -/
theorem IsMinMaxAffineOn.mono {n : ℕ} {X Y : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn X f) (hYX : Y ⊆ X) : IsMinMaxAffineOn Y f := by
  rcases hf with ⟨m, l, hl, c, d, C, hC, hrep⟩
  exact ⟨m, l, hl, c, d, C, hC, fun x hx ↦ hrep x (hYX hx)⟩

/-- Congruence of `IsMinMaxAffineOn` for functions agreeing on `X`. -/
theorem IsMinMaxAffineOn.congr {n : ℕ} {X : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn X f) (hfg : EqOn f g X) : IsMinMaxAffineOn X g := by
  rcases hf with ⟨m, l, hl, c, d, C, hC, hrep⟩
  exact ⟨m, l, hl, c, d, C, hC, fun x hx ↦ (hfg hx).symm.trans (hrep x hx)⟩

/-- Every affine function `x ↦ c ⬝ᵥ x + d` is a min-max affine function on any set `X`. -/
theorem isMinMaxAffineOn_affine {n : ℕ} (X : Set (Fin n → ℝ)) (c : Fin n → ℝ) (d : ℝ) :
    IsMinMaxAffineOn X (fun x ↦ c ⬝ᵥ x + d) := by
  let C : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
  have hC : ∀ i : Fin 1, (C i).Nonempty := fun _ ↦ Finset.singleton_nonempty 0
  refine ⟨1, 1, Nat.zero_lt_one, fun _ ↦ c, fun _ ↦ d, C, hC, fun x _ ↦ ?_⟩
  rw [minMaxEval_def]
  exact le_antisymm
    (Finset.le_inf' _ _ fun _ _ ↦
      Finset.le_sup' (fun _ : Fin 1 ↦ c ⬝ᵥ x + d) (Finset.mem_singleton_self 0))
    ((Finset.inf'_le (f := fun i : Fin 1 ↦ (C i).sup' (hC i) fun _ ↦ c ⬝ᵥ x + d)
      (Finset.mem_univ 0)).trans (Finset.sup'_le _ _ fun _ _ ↦ le_rfl))

/-- Every constant function is a min-max affine function on any set `X`. -/
theorem isMinMaxAffineOn_const {n : ℕ} (X : Set (Fin n → ℝ)) (d : ℝ) :
    IsMinMaxAffineOn X (fun _ ↦ d) := by
  simpa using isMinMaxAffineOn_affine X 0 d

/-- Every coordinate projection `x ↦ x i` is a min-max affine function on any set `X`. -/
theorem isMinMaxAffineOn_coord {n : ℕ} (X : Set (Fin n → ℝ)) (i : Fin n) :
    IsMinMaxAffineOn X (fun x ↦ x i) := by
  classical
  have h : (fun x : Fin n → ℝ ↦ x i) =
      fun x ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) ⬝ᵥ x + 0 := by
    funext x
    simp only [dotProduct, Pi.single_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h]
  exact isMinMaxAffineOn_affine X _ 0

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (F : β → α → ℝ) (hF : ∀ b ∈ s, Continuous (F b)) :
    Continuous (fun x ↦ s.sup' hs fun b ↦ F b x) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hfun : (fun x ↦ (Finset.cons a s ha).sup' hs fun b ↦ F b x) =
          fun x ↦ max (F a x) (s.sup' hs' fun b ↦ F b x) := by
        funext x; exact Finset.sup'_cons hs' _
      rw [hfun]
      exact (hF a (Finset.mem_cons_self a s)).max
        (ih hs' fun b hb ↦ hF b (Finset.mem_cons_of_mem hb))
    · have hfun : (fun x ↦ (Finset.cons a s ha).sup' hs fun b ↦ F b x) = F a := by
        funext x
        simp [Finset.not_nonempty_iff_eq_empty.mp hs']
      rw [hfun]
      exact hF a (Finset.mem_cons_self a s)

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (F : β → α → ℝ) (hF : ∀ b ∈ s, Continuous (F b)) :
    Continuous (fun x ↦ s.inf' hs fun b ↦ F b x) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hfun : (fun x ↦ (Finset.cons a s ha).inf' hs fun b ↦ F b x) =
          fun x ↦ min (F a x) (s.inf' hs' fun b ↦ F b x) := by
        funext x; exact Finset.inf'_cons hs' _
      rw [hfun]
      exact (hF a (Finset.mem_cons_self a s)).min
        (ih hs' fun b hb ↦ hF b (Finset.mem_cons_of_mem hb))
    · have hfun : (fun x ↦ (Finset.cons a s ha).inf' hs fun b ↦ F b x) = F a := by
        funext x
        simp [Finset.not_nonempty_iff_eq_empty.mp hs']
      rw [hfun]
      exact hF a (Finset.mem_cons_self a s)

/-- Every min-max affine function on `X` is continuous on `X`. -/
theorem IsMinMaxAffineOn.continuousOn {n : ℕ} {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn X f) : ContinuousOn f X := by
  rcases hf with ⟨m, l, hl, c, d, C, hC, hrep⟩
  have hcont_aff : ∀ j : Fin m, Continuous (fun x : Fin n → ℝ ↦ c j ⬝ᵥ x + d j) := fun j ↦
    (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (continuous_apply k)).add continuous_const
  have hcont_sup : ∀ i : Fin l,
      Continuous (fun x : Fin n → ℝ ↦ (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j) := fun i ↦
    continuous_finset_sup' (C i) (hC i) (fun j x ↦ c j ⬝ᵥ x + d j) fun j _ ↦ hcont_aff j
  have hcont_inf : Continuous (minMaxEval hl c d C hC) :=
    continuous_finset_inf' Finset.univ ⟨⟨0, hl⟩, Finset.mem_univ _⟩ _ fun i _ ↦ hcont_sup i
  exact hcont_inf.continuousOn.congr hrep

/-- Every global min-max affine function is continuous. -/
theorem IsMinMaxAffineOn.continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) : Continuous f :=
  continuousOn_univ.mp hf.continuousOn

/-- Every min-max affine function on `X` is covered on `X` by its finite family of affine
selection functions. -/
theorem IsMinMaxAffineOn.exists_finset_affine_cover {n : ℕ} {X : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsMinMaxAffineOn X f) :
    ∃ 𝒜 : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ), ∀ x ∈ X, ∃ φ ∈ 𝒜, f x = φ x := by
  classical
  rcases isMinMaxAffineOn_iff_finset.mp hf with ⟨𝒯, h𝒯, hS_ne, hrep⟩
  refine ⟨𝒯.biUnion id, fun x hx ↦ ?_⟩
  rcases Finset.exists_mem_eq_inf' h𝒯
      (fun S ↦ if hS : S.Nonempty then S.sup' hS fun φ ↦ φ x else 0) with ⟨S, hS𝒯, hSeq⟩
  have hSne : S.Nonempty := hS_ne S hS𝒯
  rcases Finset.exists_mem_eq_sup' hSne (fun φ ↦ φ x) with ⟨φ, hφS, hφeq⟩
  refine ⟨φ, Finset.mem_biUnion.mpr ⟨S, hS𝒯, hφS⟩, ?_⟩
  rw [hrep x hx, hSeq]
  simp [hSne, hφeq]

/-- Every continuous piecewise affine scalar function on a nonempty convex set `X ⊆ ℝⁿ` (with
affine selection functions `c j ⬝ᵥ x + d j`, `j : Fin m`) admits a finite min-max affine
representation `f x = min_{i : Fin l} max_{j ∈ C i} (c j ⬝ᵥ x + d j)` on `X`. -/
theorem isMinMaxAffineOn_of_continuousOn_convex_pwa {n m : ℕ}
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) (hXne : X.Nonempty)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f X)
    (c : Fin m → Fin n → ℝ) (d : Fin m → ℝ)
    (hcov : ∀ x ∈ X, ∃ j : Fin m, f x = c j ⬝ᵥ x + d j) :
    ∃ (l : ℕ) (hl : 0 < l) (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty),
      ∀ x ∈ X, f x = minMaxEval hl c d C hC x := by
  classical
  let toAff : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := fun j ↦ mkAffineMap (c j) (d j)
  let 𝒜 : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) := Finset.univ.image toAff
  have hcov𝒜 : ∀ x ∈ X, ∃ φ ∈ 𝒜, f x = φ x := fun x hx ↦ by
    obtain ⟨j, hj⟩ := hcov x hx
    exact ⟨toAff j, Finset.mem_image_of_mem toAff (Finset.mem_univ j), hj⟩
  obtain ⟨𝒯, h𝒯, hsub, hrep⟩ :=
    exists_min_max_affine_of_continuousOn_convex hX hXne hf hcov𝒜
  let e𝒯 := 𝒯.equivFin
  have hl : 0 < 𝒯.card := h𝒯.card_pos
  let C : Fin 𝒯.card → Finset (Fin m) := fun i ↦
    Finset.univ.filter fun j ↦ toAff j ∈ (e𝒯.symm i).1
  have hC_ne : ∀ i : Fin 𝒯.card, (C i).Nonempty := fun i ↦ by
    obtain ⟨hSsub, φ, hφS⟩ := hsub (e𝒯.symm i).1 (e𝒯.symm i).2
    rcases Finset.mem_image.mp (hSsub hφS) with ⟨j, _, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hφS⟩⟩
  refine ⟨𝒯.card, hl, C, hC_ne, fun x hx ↦ ?_⟩
  rw [hrep x hx, minMaxEval_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    set S := (e𝒯.symm i).1
    have hS𝒯 : S ∈ 𝒯 := (e𝒯.symm i).2
    have hSne : S.Nonempty := (hsub S hS𝒯).2
    refine (Finset.inf'_le (f := fun T ↦ if hT : T.Nonempty then T.sup' hT fun φ ↦ φ x else 0)
      hS𝒯).trans ?_
    simp only [hSne, ↓reduceDIte]
    refine Finset.sup'_le hSne _ fun φ hφS ↦ ?_
    rcases Finset.mem_image.mp ((hsub S hS𝒯).1 hφS) with ⟨j, _, rfl⟩
    have hjC : j ∈ C i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hφS⟩
    exact Finset.le_sup' (fun k ↦ c k ⬝ᵥ x + d k) hjC
  · refine Finset.le_inf' h𝒯 _ fun S hS𝒯 ↦ ?_
    have hSne : S.Nonempty := (hsub S hS𝒯).2
    simp only [hSne, ↓reduceDIte]
    let i : Fin 𝒯.card := e𝒯 ⟨S, hS𝒯⟩
    refine (Finset.inf'_le (f := fun r ↦ (C r).sup' (hC_ne r) fun j ↦ c j ⬝ᵥ x + d j)
      (Finset.mem_univ i)).trans ?_
    refine Finset.sup'_le (hC_ne i) _ fun j hjC ↦ ?_
    have hjS : toAff j ∈ S := by
      simpa [C, i] using (Finset.mem_filter.mp hjC).2
    exact Finset.le_sup' (fun φ ↦ φ x) hjS

/-- Any continuous function covered on `Set.univ` by finitely many affine functions is globally a
min-max affine function. -/
theorem isMinMaxAffineOn_univ_of_continuous_finset_cover {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) {𝒜 : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)}
    (hcov : ∀ x, ∃ φ ∈ 𝒜, f x = φ x) :
    IsMinMaxAffineOn Set.univ f := by
  obtain ⟨𝒯, h𝒯, hsub, hrep⟩ :=
    exists_min_max_affine_of_continuousOn_convex convex_univ Set.univ_nonempty hf.continuousOn
      fun x _ ↦ hcov x
  exact isMinMaxAffineOn_iff_finset.mpr ⟨𝒯, h𝒯, fun S hS ↦ (hsub S hS).2, hrep⟩

/-- Closure of global min-max affine functions under negation. -/
theorem IsMinMaxAffineOn.neg {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) :
    IsMinMaxAffineOn Set.univ (fun x ↦ -f x) := by
  classical
  obtain ⟨𝒜, hcov⟩ := hf.exists_finset_affine_cover
  refine isMinMaxAffineOn_univ_of_continuous_finset_cover hf.continuous.neg
    (𝒜 := 𝒜.image fun φ ↦ -φ) fun x ↦ ?_
  obtain ⟨φ, hφ, hfx⟩ := hcov x (Set.mem_univ x)
  exact ⟨-φ, Finset.mem_image_of_mem _ hφ, by simp [hfx]⟩

/-- Closure of global min-max affine functions under scalar multiplication. -/
theorem IsMinMaxAffineOn.smul {n : ℕ} (a : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) :
    IsMinMaxAffineOn Set.univ (fun x ↦ a * f x) := by
  classical
  obtain ⟨𝒜, hcov⟩ := hf.exists_finset_affine_cover
  refine isMinMaxAffineOn_univ_of_continuous_finset_cover (continuous_const.mul hf.continuous)
    (𝒜 := 𝒜.image fun φ ↦ a • φ) fun x ↦ ?_
  obtain ⟨φ, hφ, hfx⟩ := hcov x (Set.mem_univ x)
  exact ⟨a • φ, Finset.mem_image_of_mem _ hφ, by simp [hfx]⟩

/-- Closure of global min-max affine functions under pointwise addition. -/
theorem IsMinMaxAffineOn.add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) (hg : IsMinMaxAffineOn Set.univ g) :
    IsMinMaxAffineOn Set.univ (fun x ↦ f x + g x) := by
  classical
  obtain ⟨𝒜, hcovA⟩ := hf.exists_finset_affine_cover
  obtain ⟨ℬ, hcovB⟩ := hg.exists_finset_affine_cover
  refine isMinMaxAffineOn_univ_of_continuous_finset_cover (hf.continuous.add hg.continuous)
    (𝒜 := (𝒜 ×ˢ ℬ).image fun p ↦ p.1 + p.2) fun x ↦ ?_
  obtain ⟨φ, hφ, hfx⟩ := hcovA x (Set.mem_univ x)
  obtain ⟨ψ, hψ, hgx⟩ := hcovB x (Set.mem_univ x)
  exact ⟨φ + ψ, Finset.mem_image.mpr ⟨(φ, ψ), Finset.mem_product.mpr ⟨hφ, hψ⟩, rfl⟩,
    by simp [hfx, hgx]⟩

/-- Closure of global min-max affine functions under finite sums. -/
theorem isMinMaxAffineOn_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, IsMinMaxAffineOn Set.univ (f i)) :
    IsMinMaxAffineOn Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMinMaxAffineOn_const (n := n) Set.univ 0
  | insert a s ha ih =>
    have hfun : (fun x : Fin n → ℝ ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of global min-max affine functions under pointwise `max`. -/
theorem IsMinMaxAffineOn.max {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) (hg : IsMinMaxAffineOn Set.univ g) :
    IsMinMaxAffineOn Set.univ (fun x ↦ max (f x) (g x)) := by
  classical
  obtain ⟨𝒜, hcovA⟩ := hf.exists_finset_affine_cover
  obtain ⟨ℬ, hcovB⟩ := hg.exists_finset_affine_cover
  refine isMinMaxAffineOn_univ_of_continuous_finset_cover (hf.continuous.max hg.continuous)
    (𝒜 := 𝒜 ∪ ℬ) fun x ↦ ?_
  rcases le_total (f x) (g x) with hfg | hgf
  · obtain ⟨ψ, hψ, hgx⟩ := hcovB x (Set.mem_univ x)
    exact ⟨ψ, Finset.mem_union_right 𝒜 hψ, by rw [max_eq_right hfg, hgx]⟩
  · obtain ⟨φ, hφ, hfx⟩ := hcovA x (Set.mem_univ x)
    exact ⟨φ, Finset.mem_union_left ℬ hφ, by rw [max_eq_left hgf, hfx]⟩

/-- Closure of global min-max affine functions under pointwise `min`. -/
theorem IsMinMaxAffineOn.min {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) (hg : IsMinMaxAffineOn Set.univ g) :
    IsMinMaxAffineOn Set.univ (fun x ↦ min (f x) (g x)) := by
  classical
  obtain ⟨𝒜, hcovA⟩ := hf.exists_finset_affine_cover
  obtain ⟨ℬ, hcovB⟩ := hg.exists_finset_affine_cover
  refine isMinMaxAffineOn_univ_of_continuous_finset_cover (hf.continuous.min hg.continuous)
    (𝒜 := 𝒜 ∪ ℬ) fun x ↦ ?_
  rcases le_total (f x) (g x) with hfg | hgf
  · obtain ⟨φ, hφ, hfx⟩ := hcovA x (Set.mem_univ x)
    exact ⟨φ, Finset.mem_union_left ℬ hφ, by rw [min_eq_left hfg, hfx]⟩
  · obtain ⟨ψ, hψ, hgx⟩ := hcovB x (Set.mem_univ x)
    exact ⟨ψ, Finset.mem_union_right 𝒜 hψ, by rw [min_eq_right hgf, hgx]⟩

/-- Closure of global min-max affine functions under post-composition with `hardTanh lo hi`. -/
theorem IsMinMaxAffineOn.hardTanh {n : ℕ} (lo hi : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IsMinMaxAffineOn Set.univ f) :
    IsMinMaxAffineOn Set.univ (fun x ↦ hardTanh lo hi (f x)) :=
  (isMinMaxAffineOn_const Set.univ hi).min (hf.max (isMinMaxAffineOn_const Set.univ lo))

private def compAffineTuple {n p : ℕ} (φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ)
    (ψs : Fin p → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun := fun x ↦ φ (fun i ↦ ψs i x)
  linear :=
    { toFun := fun x ↦ φ.linear (fun i ↦ (ψs i).linear x)
      map_add' := fun x y ↦ by
        have hfun : (fun i ↦ (ψs i).linear (x + y)) =
            (fun i ↦ (ψs i).linear x) + fun i ↦ (ψs i).linear y := by
          ext i; simp
        rw [hfun, map_add]
      map_smul' := fun r x ↦ by
        have hfun : (fun i ↦ (ψs i).linear (r • x)) = r • fun i ↦ (ψs i).linear x := by
          ext i; simp
        rw [hfun, map_smul]; rfl }
  map_vadd' := fun q v ↦ by
    have hfun : (fun i ↦ ψs i (v +ᵥ q)) =
        (fun i ↦ (ψs i).linear v) +ᵥ fun i ↦ ψs i q := by
      ext i
      change ψs i (v +ᵥ q) = (ψs i).linear v +ᵥ ψs i q
      exact (ψs i).map_vadd q v
    change φ (fun i ↦ ψs i (v +ᵥ q)) = φ.linear (fun i ↦ (ψs i).linear v) +ᵥ φ (fun i ↦ ψs i q)
    rw [hfun, φ.map_vadd]

/-- Closure of global min-max affine functions under composition with a vector of global min-max
affine functions. -/
theorem IsMinMaxAffineOn.comp {n p : ℕ} {g : (Fin p → ℝ) → ℝ}
    {f : (Fin n → ℝ) → Fin p → ℝ}
    (hg : IsMinMaxAffineOn Set.univ g)
    (hf : ∀ i : Fin p, IsMinMaxAffineOn Set.univ (fun x ↦ f x i)) :
    IsMinMaxAffineOn Set.univ (fun x ↦ g (f x)) := by
  classical
  obtain ⟨𝒜, hcovA⟩ := hg.exists_finset_affine_cover
  have hfin : ∀ i : Fin p, ∃ ℬ : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ),
      ∀ x, ∃ ψ ∈ ℬ, f x i = ψ x := fun i ↦ by
    obtain ⟨ℬ, hcov⟩ := (hf i).exists_finset_affine_cover
    exact ⟨ℬ, fun x ↦ hcov x (Set.mem_univ x)⟩
  choose ℬ hcovB using hfin
  let 𝒞 : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ) :=
    (𝒜 ×ˢ Fintype.piFinset ℬ).image fun q ↦ compAffineTuple q.1 q.2
  have hcont_f : Continuous f := continuous_pi fun i ↦ (hf i).continuous
  refine isMinMaxAffineOn_univ_of_continuous_finset_cover (hg.continuous.comp hcont_f)
    (𝒜 := 𝒞) fun x ↦ ?_
  obtain ⟨φ, hφ, hgfx⟩ := hcovA (f x) (Set.mem_univ _)
  have hψx : ∀ i : Fin p, ∃ ψ ∈ ℬ i, f x i = ψ x := fun i ↦ hcovB i x
  choose ψs hψs_mem hψs_eq using hψx
  refine ⟨compAffineTuple φ ψs, Finset.mem_image.mpr
    ⟨(φ, ψs), Finset.mem_product.mpr ⟨hφ, Fintype.mem_piFinset.mpr hψs_mem⟩, rfl⟩, ?_⟩
  change g (f x) = φ (fun i ↦ ψs i x)
  rw [hgfx]
  congr 1
  funext i
  exact hψs_eq i

/-- Counterexample to closure under pointwise multiplication on a compact convex domain: the
product `x ↦ x 0 * x 0` of the coordinate affine function `x ↦ x 0` with itself is not a min-max
affine function on the compact convex set `{x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1}` (since any
min-max affine function agrees at each point with one of finitely many affine maps, whereas
`t ↦ t ^ 2` intersects any affine line in at most two points). -/
theorem not_isMinMaxAffineOn_sq_Icc :
    ¬ IsMinMaxAffineOn (n := 1) {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} (fun x ↦ x 0 * x 0) := by
  classical
  intro h
  obtain ⟨𝒜, hcov⟩ := h.exists_finset_affine_cover
  let N : ℕ := 2 * 𝒜.card + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let tval : Fin N → ℝ := fun k ↦ ((k : ℕ) : ℝ) / (N : ℝ)
  let pts : Finset (Fin N) := Finset.univ
  have htval_mem : ∀ k : Fin N, (fun _ : Fin 1 ↦ tval k) ∈ {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} :=
    fun k ↦ by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
      exact (div_le_one hNpos).mpr (Nat.cast_le.mpr (le_of_lt k.isLt))
  have hmap : ∀ k : Fin N, ∃ φ ∈ 𝒜, tval k * tval k = φ (fun _ ↦ tval k) :=
    fun k ↦ hcov (fun _ ↦ tval k) (htval_mem k)
  choose chosen hchosen_mem hchosen_eq using hmap
  have htval_inj : Function.Injective tval := fun a b hab ↦ by
    have hcast : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) :=
      (div_left_inj₀ hNpos.ne').mp hab
    exact Fin.ext (Nat.cast_injective hcast)
  have hfiber_le : ∀ φ ∈ 𝒜, (pts.filter fun k ↦ chosen k = φ).card ≤ 2 := by
    intro φ _
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    let s : ℝ := φ.linear (fun _ ↦ 1)
    let t : ℝ := φ 0
    have hval : ∀ k : Fin N, chosen k = φ → (tval k) ^ 2 = s * tval k + t := by
      intro k hk
      have heq := hchosen_eq k
      rw [hk] at heq
      have hkx : (fun _ : Fin 1 ↦ tval k) = tval k • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext _; simp
      have hφ : φ (fun _ ↦ tval k) = s * tval k + t := by
        rw [affineMap_apply_eq, hkx, map_smul, smul_eq_mul, mul_comm]
      nlinarith
    have hqa := hval a ha'.2
    have hqb := hval b hb'.2
    have hqc := hval c hc'.2
    have habR : tval a ≠ tval b := fun h ↦ hab (htval_inj h)
    have hacR : tval a ≠ tval c := fun h ↦ hac (htval_inj h)
    have hbcR : tval b ≠ tval c := fun h ↦ hbc (htval_inj h)
    have hsab : tval a + tval b = s := by
      have : (tval a - tval b) * (tval a + tval b - s) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) habR
      · linarith
    have hsac : tval a + tval c = s := by
      have : (tval a - tval c) * (tval a + tval c - s) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) hacR
      · linarith
    exact hbcR (by linarith)
  have hsum : N = ∑ φ ∈ 𝒜, (pts.filter fun k ↦ chosen k = φ).card := by
    rw [← Finset.card_biUnion]
    · have hunion : 𝒜.biUnion (fun φ ↦ pts.filter fun k ↦ chosen k = φ) = pts := by
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_filter, pts, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨chosen k, hchosen_mem k, rfl⟩⟩
      rw [hunion]
      simp [pts]
    · intro φ₁ _ φ₂ _ hne
      exact Finset.disjoint_left.mpr fun k h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle : ∑ φ ∈ 𝒜, (pts.filter fun k ↦ chosen k = φ).card ≤ 𝒜.card * 2 := by
    calc ∑ φ ∈ 𝒜, (pts.filter fun k ↦ chosen k = φ).card
        ≤ ∑ _φ ∈ 𝒜, 2 := Finset.sum_le_sum hfiber_le
      _ = 𝒜.card * 2 := by simp
  omega

/-- Counterexample to closure under pointwise multiplication on `Set.univ ⊆ ℝ¹`: the product
`x ↦ x 0 * x 0` of the coordinate affine function `x ↦ x 0` with itself is not a min-max affine
function on `Set.univ`. -/
theorem not_isMinMaxAffineOn_sq :
    ¬ IsMinMaxAffineOn (n := 1) Set.univ (fun x ↦ x 0 * x 0) :=
  fun h ↦ not_isMinMaxAffineOn_sq_Icc (h.mono (Set.subset_univ _))

end MinMaxAffine

end Papers.arxiv_2401_05076
