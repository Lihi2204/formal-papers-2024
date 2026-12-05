module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.TrapezoidalError

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Reciprocal and Real-Space Lattice Summability and Ewald Mode Integrals

This module proves absolute convergence of exponentially damped 2D reciprocal lattice sums,
Gaussian-damped 3D reciprocal lattice sums, short-range real-space Ewald2D cell series, and the
1D Gaussian theta and integral identities underlying Section 2.1 (`arXiv:2405.06333v1`,
`new.tex:235--287`).

## Main declarations

- `Papers.arxiv_2405_06333.summable_exp_neg_mul_recipVec2D_norm`,
  `Papers.arxiv_2405_06333.summable_exp_neg_mul_recipVec2D_div_norm`: absolute summability of
  exponentially damped 2D reciprocal lattice sums.
- `Papers.arxiv_2405_06333.summable_exp_neg_sq_recipVec3D`,
  `Papers.arxiv_2405_06333.summable_exp_neg_sq_recipVec3D_div_sq`: absolute summability of
  Gaussian-damped 3D reciprocal lattice sums.
- `Papers.arxiv_2405_06333.ewald2DKernelG_nonneg`, `ewald2DKernelG_le`,
  `Papers.arxiv_2405_06333.summable_ewald2DKernelG_modes`: nonnegativity, uniform exponential
  decay, and 2D mode summability of $\mathcal{G}_\alpha(h, z)$.
- `Papers.arxiv_2405_06333.ewald2DFourier_complex_eq`: equivalence between the real cosine
  definition of $U_{\mathrm{Fourier}}$ and the complex exponential formula.
- `Papers.arxiv_2405_06333.summable_ewald2DRealCellTerm`: absolute convergence of the real-space
  Ewald2D series.

## Source correspondence

- `new.tex` `\label{eq:ewald2d-1}`--`\label{eq:ewald2d-j0}` (Section 2.1, L267--287):
  `summable_ewald2DRealCellTerm`, `ewald2DKernelG_le`, `summable_ewald2DKernelG_modes`,
  `ewald2DFourier_complex_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Exponential and Gaussian reciprocal lattice summability -/

/-- For $\gamma > 0$, the two-sided exponential integer series
$\sum_{m \in \mathbb{Z}} e^{-\gamma |m|}$ is summable. -/
theorem summable_int_exp_neg_abs {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun m : ℤ ↦ Real.exp (-γ * |(m : ℝ)|)) := by
  have hq : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun k : ℕ ↦ (Real.exp (-γ)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hpos : Summable (fun k : ℕ ↦ Real.exp (-γ * |((k : ℤ) : ℝ)|)) := by
    refine hnat.congr fun k ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k), ← Real.exp_nat_mul]
    ring_nf
  refine Summable.of_nat_of_neg hpos ?_
  exact hpos.congr fun k ↦ by simp [abs_neg]

/-- For $\gamma > 0$, the Gaussian integer series $\sum_{m \in \mathbb{Z}} e^{-\gamma m^2}$ is
summable. -/
theorem summable_int_exp_neg_sq {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun m : ℤ ↦ Real.exp (-γ * (m : ℝ) ^ 2)) := by
  refine (summable_int_exp_neg_abs hγ).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
  apply Real.exp_le_exp.mpr
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hle : |(m : ℝ)| ≤ |(m : ℝ)| ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
    rw [sq_abs] at hle
    nlinarith

/-- Norm lower bound on 2D reciprocal wavevectors in terms of the $\ell^1$ integer norm. -/
theorem norm_recipVec2D_ge_sum_abs {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (n : ℤ × ℤ) :
    (π / max Lx Ly) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|) ≤ ‖recipVec2D Lx Ly n‖ := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  have hsq : ((π / max Lx Ly) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|)) ^ 2 ≤
      ‖recipVec2D Lx Ly n‖ ^ 2 := by
    rw [recipVec2D_def, norm_sq_vec3, zero_pow two_ne_zero, add_zero]
    have hx : (2 * π * (n.1 : ℝ) / max Lx Ly) ^ 2 ≤ (2 * π * (n.1 : ℝ) / Lx) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLx 2)
        (pow_le_pow_left₀ hLx.le (le_max_left Lx Ly) 2)
    have hy : (2 * π * (n.2 : ℝ) / max Lx Ly) ^ 2 ≤ (2 * π * (n.2 : ℝ) / Ly) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLy 2)
        (pow_le_pow_left₀ hLy.le (le_max_right Lx Ly) 2)
    have hl1 : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) ^ 2 ≤ 4 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
      have ha : |(n.1 : ℝ)| ^ 2 = (n.1 : ℝ) ^ 2 := sq_abs _
      have hb : |(n.2 : ℝ)| ^ 2 = (n.2 : ℝ) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(n.1 : ℝ)| - |(n.2 : ℝ)|), sq_nonneg (n.1 : ℝ), sq_nonneg (n.2 : ℝ)]
    calc
      ((π / max Lx Ly) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|)) ^ 2
          = (π / max Lx Ly) ^ 2 * (|(n.1 : ℝ)| + |(n.2 : ℝ)|) ^ 2 := by ring
      _ ≤ (π / max Lx Ly) ^ 2 * (4 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) := by gcongr
      _ = (2 * π * (n.1 : ℝ) / max Lx Ly) ^ 2 + (2 * π * (n.2 : ℝ) / max Lx Ly) ^ 2 := by ring
      _ ≤ (2 * π * (n.1 : ℝ) / Lx) ^ 2 + (2 * π * (n.2 : ℝ) / Ly) ^ 2 := add_le_add hx hy
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Exponentially damped sums over the 2D reciprocal lattice are summable. -/
theorem summable_exp_neg_mul_recipVec2D_norm {Lx Ly β : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hβ : 0 < β) :
    Summable (fun n : ℤ × ℤ ↦ Real.exp (-β * ‖recipVec2D Lx Ly n‖)) := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  let γ : ℝ := β * (π / max Lx Ly)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hs1 := summable_int_exp_neg_abs hγ
  have hprod := hs1.mul_of_nonneg hs1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine hprod.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlb := norm_recipVec2D_ge_sum_abs hLx hLy n
  have hmul : β * ((π / max Lx Ly) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|)) ≤ β * ‖recipVec2D Lx Ly n‖ :=
    mul_le_mul_of_nonneg_left hlb hβ.le
  dsimp [γ]
  linarith

/-- Exponentially damped sums with $1 / \|\bm{h}\|$ weight over nonzero 2D reciprocal wavevectors
are summable. -/
theorem summable_exp_neg_mul_recipVec2D_div_norm {Lx Ly β : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hβ : 0 < β) :
    Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-β * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  have hs := ((summable_exp_neg_mul_recipVec2D_norm hLx hLy hβ).comp_injective
    (Subtype.val_injective (p := fun n : ℤ × ℤ ↦ n ≠ 0))).mul_left (max Lx Ly / (2 * π))
  refine hs.of_nonneg_of_le (fun n ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun n ↦ ?_
  have hgap := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
  have hpos : 0 < 2 * π / max Lx Ly := by positivity
  calc
    Real.exp (-β * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖
        ≤ Real.exp (-β * ‖recipVec2D Lx Ly n.1‖) / (2 * π / max Lx Ly) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hpos hgap
    _ = (max Lx Ly / (2 * π)) * Real.exp (-β * ‖recipVec2D Lx Ly n.1‖) := by field_simp

/-- Gaussian-damped sums over the 3D reciprocal lattice are summable. -/
theorem summable_exp_neg_sq_recipVec3D {Lx Ly Lz β : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hβ : 0 < β) :
    Summable (fun n : ℤ × ℤ × ℤ ↦ Real.exp (-β * ‖recipVec3D Lx Ly Lz n‖ ^ 2)) := by
  have hsx := summable_int_exp_neg_sq (γ := β * (2 * π / Lx) ^ 2) (by positivity)
  have hsy := summable_int_exp_neg_sq (γ := β * (2 * π / Ly) ^ 2) (by positivity)
  have hsz := summable_int_exp_neg_sq (γ := β * (2 * π / Lz) ^ 2) (by positivity)
  have hyz := hsy.mul_of_nonneg hsz (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hxyz := hsx.mul_of_nonneg hyz (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine hxyz.congr fun n ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add, recipVec3D_def, norm_sq_vec3]
  congr 1
  ring

/-- Gaussian-damped sums with $1 / \|\bm{k}\|^2$ weight over nonzero 3D reciprocal wavevectors are
summable. -/
theorem summable_exp_neg_sq_recipVec3D_div_sq {Lx Ly Lz β : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hβ : 0 < β) :
    Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-β * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) / ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) := by
  let Lmax : ℝ := max Lx (max Ly Lz)
  have hLmax : 0 < Lmax := lt_max_of_lt_left hLx
  have hs := ((summable_exp_neg_sq_recipVec3D hLx hLy hLz hβ).comp_injective
    (Subtype.val_injective (p := fun n : ℤ × ℤ × ℤ ↦ n ≠ 0))).mul_left ((Lmax / (2 * π)) ^ 2)
  refine hs.of_nonneg_of_le (fun n ↦ div_nonneg (Real.exp_pos _).le (sq_nonneg _)) fun n ↦ ?_
  have h1 : 1 ≤ (n.1.1 : ℝ) ^ 2 + (n.1.2.1 : ℝ) ^ 2 + (n.1.2.2 : ℝ) ^ 2 := by
    have hint : (1 : ℤ) ≤ n.1.1 ^ 2 + n.1.2.1 ^ 2 + n.1.2.2 ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hs1 := sq_nonneg n.1.1
      have hs2 := sq_nonneg n.1.2.1
      have hs3 := sq_nonneg n.1.2.2
      have hz1 : n.1.1 = 0 := sq_eq_zero_iff.mp (by omega)
      have hz2 : n.1.2.1 = 0 := sq_eq_zero_iff.mp (by omega)
      have hz3 : n.1.2.2 = 0 := sq_eq_zero_iff.mp (by omega)
      exact n.2 (Prod.ext hz1 (Prod.ext hz2 hz3))
    exact_mod_cast hint
  have hgap : (2 * π / Lmax) ^ 2 ≤ ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 := by
    rw [recipVec3D_def, norm_sq_vec3]
    have hx : (2 * π * (n.1.1 : ℝ) / Lmax) ^ 2 ≤ (2 * π * (n.1.1 : ℝ) / Lx) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLx 2)
        (pow_le_pow_left₀ hLx.le (le_max_left Lx (max Ly Lz)) 2)
    have hy : (2 * π * (n.1.2.1 : ℝ) / Lmax) ^ 2 ≤ (2 * π * (n.1.2.1 : ℝ) / Ly) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLy 2)
        (pow_le_pow_left₀ hLy.le ((le_max_left Ly Lz).trans (le_max_right Lx _)) 2)
    have hz : (2 * π * (n.1.2.2 : ℝ) / Lmax) ^ 2 ≤ (2 * π * (n.1.2.2 : ℝ) / Lz) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLz 2)
        (pow_le_pow_left₀ hLz.le ((le_max_right Ly Lz).trans (le_max_right Lx _)) 2)
    calc
      (2 * π / Lmax) ^ 2
          ≤ (2 * π / Lmax) ^ 2 * ((n.1.1 : ℝ) ^ 2 + (n.1.2.1 : ℝ) ^ 2 + (n.1.2.2 : ℝ) ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg _) h1
      _ = (2 * π * (n.1.1 : ℝ) / Lmax) ^ 2 + (2 * π * (n.1.2.1 : ℝ) / Lmax) ^ 2 +
            (2 * π * (n.1.2.2 : ℝ) / Lmax) ^ 2 := by ring
      _ ≤ (2 * π * (n.1.1 : ℝ) / Lx) ^ 2 + (2 * π * (n.1.2.1 : ℝ) / Ly) ^ 2 +
            (2 * π * (n.1.2.2 : ℝ) / Lz) ^ 2 := add_le_add (add_le_add hx hy) hz
  have hpos : 0 < (2 * π / Lmax) ^ 2 := by positivity
  calc
    Real.exp (-β * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) / ‖recipVec3D Lx Ly Lz n.1‖ ^ 2
        ≤ Real.exp (-β * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) / (2 * π / Lmax) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hpos hgap
    _ = (Lmax / (2 * π)) ^ 2 * Real.exp (-β * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) := by field_simp

/-- The reciprocal-space Ewald2D kernel $\mathcal{G}_\alpha(h, z)$ is nonnegative for all real
parameters. -/
theorem ewald2DKernelG_nonneg (α h z : ℝ) : 0 ≤ ewald2DKernelG α h z := by
  rw [ewald2DKernelG_def]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le)

private lemma exp_mul_erfc_le_universal {X : ℝ} (hX : 0 ≤ X) (Y : ℝ) :
    Real.exp (2 * X * Y) * TauCeti.Real.erfc (X + Y) ≤ 2 * Real.exp (1 - 2 * X) := by
  rcases le_or_gt 0 (X + Y) with hXY | hXY
  · calc
      Real.exp (2 * X * Y) * TauCeti.Real.erfc (X + Y)
          ≤ Real.exp (2 * X * Y) * Real.exp (-(X + Y) ^ 2) := by
            gcongr; exact erfc_le_exp_neg_sq hXY
      _ = Real.exp (-X ^ 2 - Y ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (1 - 2 * X) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (X - 1), sq_nonneg Y])
      _ ≤ 2 * Real.exp (1 - 2 * X) := by linarith [Real.exp_pos (1 - 2 * X)]
  · calc
      Real.exp (2 * X * Y) * TauCeti.Real.erfc (X + Y)
          ≤ Real.exp (2 * X * Y) * 2 := by
            gcongr; exact (TauCeti.Real.erfc_lt_two _).le
      _ ≤ Real.exp (1 - 2 * X) * 2 := by
            gcongr
            nlinarith [sq_nonneg (X - 1)]
      _ = 2 * Real.exp (1 - 2 * X) := mul_comm _ _

/-- Uniform $z$-independent exponential bound on $\mathcal{G}_\alpha(h, z)$ for $h \ge 0$ and
$\alpha > 0$. -/
theorem ewald2DKernelG_le {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (z : ℝ) :
    ewald2DKernelG α h z ≤ 4 * Real.exp (1 - h / α) := by
  rw [ewald2DKernelG_def]
  have hX : 0 ≤ h / (2 * α) := by positivity
  have h1 := exp_mul_erfc_le_universal hX (α * z)
  have h2 := exp_mul_erfc_le_universal hX (-(α * z))
  have he1 : 2 * (h / (2 * α)) * (α * z) = h * z := by field_simp
  have he2 : 2 * (h / (2 * α)) * -(α * z) = -h * z := by field_simp
  have he3 : 1 - 2 * (h / (2 * α)) = 1 - h / α := by ring
  have ha2 : h / (2 * α) + -(α * z) = h / (2 * α) - α * z := by ring
  rw [he1, he3] at h1
  rw [he2, he3, ha2] at h2
  linarith

/-- Absolute summability of the $\bm{h} \neq \bm{0}$ Ewald2D Fourier modes. -/
theorem summable_ewald2DKernelG_modes {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    (z : ℝ) :
    Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z / ‖recipVec2D Lx Ly n.1‖) := by
  have hs := (summable_exp_neg_mul_recipVec2D_div_norm hLx hLy (inv_pos.mpr hα)).mul_left
    (4 * Real.exp 1)
  refine hs.of_nonneg_of_le
    (fun n ↦ div_nonneg (ewald2DKernelG_nonneg _ _ _) (norm_nonneg _)) fun n ↦ ?_
  have hbd := ewald2DKernelG_le hα (norm_nonneg (recipVec2D Lx Ly n.1)) z
  have hexp : 4 * Real.exp (1 - ‖recipVec2D Lx Ly n.1‖ / α) =
      4 * Real.exp 1 * Real.exp (-α⁻¹ * ‖recipVec2D Lx Ly n.1‖) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc
    ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z / ‖recipVec2D Lx Ly n.1‖
        ≤ (4 * Real.exp (1 - ‖recipVec2D Lx Ly n.1‖ / α)) / ‖recipVec2D Lx Ly n.1‖ :=
          div_le_div_of_nonneg_right hbd (norm_nonneg _)
    _ = 4 * Real.exp 1 *
          (Real.exp (-α⁻¹ * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) := by
          rw [hexp, mul_div_assoc]

/-! ### 2. Complex exponential form of Ewald2D Fourier energy (Eq. 2.7) -/

/-- Equivalence between the real cosine definition of `ewald2DFourier` and the complex exponential
series Eq. (2.7) (`\label{eq:ewald2d-2}`, `new.tex:273`) via $\bm{h} \mapsto -\bm{h}$ inversion
symmetry. -/
theorem ewald2DFourier_complex_eq {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (ewald2DFourier Lx Ly α q r : ℂ) =
      (π / (2 * Lx * Ly) : ℂ) *
        (∑ i, ∑ j, (q i * q j : ℂ) *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) /
              (‖recipVec2D Lx Ly n.1‖ : ℂ) *
              (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ (coordZ (r i) - coordZ (r j)) : ℂ)) -
      (α / √π : ℂ) * (∑ i, (q i : ℂ) ^ 2) + (ewald2DZeroMode Lx Ly α q r : ℂ) := by
  rw [ewald2DFourier_def]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  let z_ij : ℝ := coordZ (r i) - coordZ (r j)
  let δ : EuclideanSpace ℝ (Fin 3) := r i - r j
  let hc : {n : ℤ × ℤ // n ≠ 0} → ℂ := fun n ↦
    Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) /
      (‖recipVec2D Lx Ly n.1‖ : ℂ) *
      (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z_ij : ℂ)
  have hs_real := summable_ewald2DKernelG_modes hLx hLy hα z_ij
  have hs_hc : Summable hc := by
    refine Summable.of_norm_bounded hs_real fun n ↦ ?_
    dsimp [hc]
    have hce : ‖Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ))‖ = 1 := by
      have h1 : Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ) =
          (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ) * Complex.I := mul_comm _ _
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_div, hce, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (ewald2DKernelG_nonneg _ _ _), one_div_mul_eq_div]
  let negEquiv : {n : ℤ × ℤ // n ≠ 0} ≃ {n : ℤ × ℤ // n ≠ 0} :=
    { toFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
      invFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
      left_inv := fun n ↦ Subtype.ext (neg_neg n.1)
      right_inv := fun n ↦ Subtype.ext (neg_neg n.1) }
  have hneg_tsum : (∑' n, hc (negEquiv n)) = ∑' n, hc n := negEquiv.tsum_eq hc
  have hpair : ∀ n : {n : ℤ × ℤ // n ≠ 0},
      hc n + hc (negEquiv n) =
        2 * ((Real.cos ⟪recipVec2D Lx Ly n.1, δ⟫ / ‖recipVec2D Lx Ly n.1‖ *
          ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z_ij : ℝ) : ℂ) := by
    intro n
    dsimp [hc, negEquiv]
    rw [recipVec2D_neg, norm_neg, inner_neg_left]
    have hexp_sum : Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) +
        Complex.exp (Complex.I * ((-⟪recipVec2D Lx Ly n.1, δ⟫ : ℝ) : ℂ)) =
        2 * (Real.cos ⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ) := by
      have h1 : Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ) =
          (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ) * Complex.I := mul_comm _ _
      have h2 : Complex.I * ((-⟪recipVec2D Lx Ly n.1, δ⟫ : ℝ) : ℂ) =
          ((-⟪recipVec2D Lx Ly n.1, δ⟫ : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      simp [Complex.cos_neg, Complex.sin_neg]
      ring
    have hadd :
        Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) /
            (‖recipVec2D Lx Ly n.1‖ : ℂ) *
            (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z_ij : ℂ) +
          Complex.exp (Complex.I * ((-⟪recipVec2D Lx Ly n.1, δ⟫ : ℝ) : ℂ)) /
            (‖recipVec2D Lx Ly n.1‖ : ℂ) *
            (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z_ij : ℂ) =
        (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) +
            Complex.exp (Complex.I * ((-⟪recipVec2D Lx Ly n.1, δ⟫ : ℝ) : ℂ))) /
          (‖recipVec2D Lx Ly n.1‖ : ℂ) *
          (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z_ij : ℂ) := by ring
    rw [hadd, hexp_sum]
    push_cast
    ring
  have hsum2 : (∑' n, hc n) + (∑' n, hc (negEquiv n)) =
      2 * (((∑' n : {n : ℤ × ℤ // n ≠ 0},
        Real.cos ⟪recipVec2D Lx Ly n.1, δ⟫ / ‖recipVec2D Lx Ly n.1‖ *
          ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ z_ij) : ℝ) : ℂ) := by
    have hs_neg : Summable (fun n ↦ hc (negEquiv n)) := negEquiv.summable_iff.mpr hs_hc
    rw [← hs_hc.tsum_add hs_neg]
    simp_rw [hpair, tsum_mul_left, Complex.ofReal_tsum]
  rw [hneg_tsum] at hsum2
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ htwo
  dsimp [z_ij, δ] at hsum2
  linear_combination -hsum2

/-! ### 3. Real-space lattice summability -/

/-- Norm lower bound on 2D real-space lattice shifts. -/
theorem norm_latticeShift2D_ge_sum_abs {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (n : ℤ × ℤ) :
    (min Lx Ly / 2) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|) ≤ ‖latticeShift2D Lx Ly n‖ := by
  have hmin : 0 < min Lx Ly := lt_min hLx hLy
  have hsq : ((min Lx Ly / 2) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|)) ^ 2 ≤
      ‖latticeShift2D Lx Ly n‖ ^ 2 := by
    rw [latticeShift2D_def, norm_sq_vec3, zero_pow two_ne_zero, add_zero]
    have hx : ((n.1 : ℝ) * min Lx Ly) ^ 2 ≤ ((n.1 : ℝ) * Lx) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin.le (min_le_left Lx Ly) 2)
        (sq_nonneg _)
    have hy : ((n.2 : ℝ) * min Lx Ly) ^ 2 ≤ ((n.2 : ℝ) * Ly) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin.le (min_le_right Lx Ly) 2)
        (sq_nonneg _)
    have hl1 : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) ^ 2 ≤ 4 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) := by
      have ha : |(n.1 : ℝ)| ^ 2 = (n.1 : ℝ) ^ 2 := sq_abs _
      have hb : |(n.2 : ℝ)| ^ 2 = (n.2 : ℝ) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(n.1 : ℝ)| - |(n.2 : ℝ)|), sq_nonneg (n.1 : ℝ), sq_nonneg (n.2 : ℝ)]
    calc
      ((min Lx Ly / 2) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|)) ^ 2
          = (min Lx Ly) ^ 2 / 4 * (|(n.1 : ℝ)| + |(n.2 : ℝ)|) ^ 2 := by ring
      _ ≤ (min Lx Ly) ^ 2 / 4 * (4 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) := by gcongr
      _ = ((n.1 : ℝ) * min Lx Ly) ^ 2 + ((n.2 : ℝ) * min Lx Ly) ^ 2 := by ring
      _ ≤ ((n.1 : ℝ) * Lx) ^ 2 + ((n.2 : ℝ) * Ly) ^ 2 := add_le_add hx hy
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Absolute summability of the short-range real-space Ewald2D cell series. -/
theorem summable_ewald2DRealCellTerm {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Summable (ewald2DRealCellTerm Lx Ly α q r) := by
  let R0 : ℝ := 2 * (∑ i, ‖r i‖) + 2
  have hR0 : 2 ≤ R0 := by
    have : 0 ≤ ∑ i, ‖r i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [R0]; linarith
  have hmin : 0 < min Lx Ly := lt_min hLx hLy
  let K : ℕ := Nat.ceil (4 * R0 / min Lx Ly) + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let Q : ℝ := ∑ i, |q i|
  let c : ℝ := (α / 2) * (min Lx Ly / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hs1 := summable_int_exp_neg_abs hc
  have hdom : Summable (fun n : ℤ × ℤ ↦
      Q ^ 2 * Real.exp 1 *
        (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) :=
    (hs1.mul_of_nonneg hs1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left _
  have htail : Summable (fun n : ℤ × ℤ ↦
      if n ∈ box then (0 : ℝ) else |ewald2DRealCellTerm Lx Ly α q r n|) := by
    refine hdom.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
    split_ifs with hmem
    · positivity
    · have hout : (K : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
        simp only [box, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h1 | h2
        · have hk : (K : ℤ) < |n.1| := by
            rcases h1 with h1 | h1
            · exact lt_abs.mpr (Or.inr (by omega))
            · exact lt_abs.mpr (Or.inl h1)
          have hkr : (K : ℝ) < |(n.1 : ℝ)| := by exact_mod_cast hk
          linarith [abs_nonneg (n.2 : ℝ)]
        · have hk : (K : ℤ) < |n.2| := by
            rcases h2 with h2 | h2
            · exact lt_abs.mpr (Or.inr (by omega))
            · exact lt_abs.mpr (Or.inl h2)
          have hkr : (K : ℝ) < |(n.2 : ℝ)| := by exact_mod_cast hk
          linarith [abs_nonneg (n.1 : ℝ)]
      have hℓ_ge : 2 * R0 ≤ ‖latticeShift2D Lx Ly n‖ := by
        have hK_ge : 4 * R0 / min Lx Ly ≤ (K : ℝ) := by
          dsimp [K]
          push_cast
          linarith [Nat.le_ceil (4 * R0 / min Lx Ly)]
        have hmul : (min Lx Ly / 2) * (4 * R0 / min Lx Ly) ≤
            (min Lx Ly / 2) * (|(n.1 : ℝ)| + |(n.2 : ℝ)|) :=
          mul_le_mul_of_nonneg_left (hK_ge.trans hout.le) (by positivity)
        have hsimp : (min Lx Ly / 2) * (4 * R0 / min Lx Ly) = 2 * R0 := by
          field_simp [hmin.ne']
          ring
        linarith [norm_latticeShift2D_ge_sum_abs hLx hLy n]
      rw [ewald2DRealCellTerm_def]
      have hterm_le : ∀ i j : Fin N,
          |if i = j ∧ n = 0 then (0 : ℝ) else
              q i * q j * TauCeti.Real.erfc (α * ‖r i - r j + latticeShift2D Lx Ly n‖) /
                ‖r i - r j + latticeShift2D Lx Ly n‖| ≤
            |q i| * |q j| *
              (Real.exp 1 *
                (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) := by
        intro i j
        split_ifs with hij
        · simp only [abs_zero]; positivity
        · have hri : ‖r i - r j‖ ≤ R0 := by
            have hi : ‖r i‖ ≤ ∑ m, ‖r m‖ :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
            have hj : ‖r j‖ ≤ ∑ m, ‖r m‖ :=
              Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
            dsimp [R0]
            linarith [norm_sub_le (r i) (r j)]
          let d := ‖r i - r j + latticeShift2D Lx Ly n‖
          have hd_ge : ‖latticeShift2D Lx Ly n‖ / 2 ≤ d := by
            have htri := norm_sub_norm_le (latticeShift2D Lx Ly n) (-(r i - r j))
            rw [sub_neg_eq_add, add_comm, norm_neg] at htri
            linarith
          have hd_one : 1 ≤ d := by linarith
          have herfc : TauCeti.Real.erfc (α * d) / d ≤
              Real.exp 1 * Real.exp (-(α / 2) * ‖latticeShift2D Lx Ly n‖) := by
            have h1 : TauCeti.Real.erfc (α * d) ≤ Real.exp (-(α * d) ^ 2) :=
              erfc_le_exp_neg_sq (by positivity)
            have h2 : -(α * d) ^ 2 ≤ 1 - α * d := by nlinarith [sq_nonneg (α * d - 1)]
            have h3 : 1 - α * d ≤ 1 - (α / 2) * ‖latticeShift2D Lx Ly n‖ := by nlinarith
            calc
              TauCeti.Real.erfc (α * d) / d
                  ≤ TauCeti.Real.erfc (α * d) / 1 :=
                    div_le_div_of_nonneg_left (TauCeti.Real.erfc_pos _).le one_pos hd_one
              _ = TauCeti.Real.erfc (α * d) := div_one _
              _ ≤ Real.exp (-(α * d) ^ 2) := h1
              _ ≤ Real.exp (1 - (α / 2) * ‖latticeShift2D Lx Ly n‖) :=
                    Real.exp_le_exp.mpr (h2.trans h3)
              _ = Real.exp 1 * Real.exp (-(α / 2) * ‖latticeShift2D Lx Ly n‖) := by
                    rw [← Real.exp_add]; ring_nf
          have hexp_n : Real.exp (-(α / 2) * ‖latticeShift2D Lx Ly n‖) ≤
              Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hlb := norm_latticeShift2D_ge_sum_abs hLx hLy n
            have hm := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ α / 2)
            dsimp [c]
            linarith
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (TauCeti.Real.erfc_pos _),
            abs_of_pos (by positivity : 0 < d), mul_div_assoc]
          refine mul_le_mul_of_nonneg_left (herfc.trans ?_) (by positivity)
          gcongr
      calc
        |∑ i, ∑ j, if i = j ∧ n = 0 then 0 else
            q i * q j * TauCeti.Real.erfc (α * ‖r i - r j + latticeShift2D Lx Ly n‖) /
              ‖r i - r j + latticeShift2D Lx Ly n‖|
            ≤ ∑ i, |∑ j, if i = j ∧ n = 0 then 0 else
                q i * q j * TauCeti.Real.erfc (α * ‖r i - r j + latticeShift2D Lx Ly n‖) /
                  ‖r i - r j + latticeShift2D Lx Ly n‖| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |if i = j ∧ n = 0 then 0 else
              q i * q j * TauCeti.Real.erfc (α * ‖r i - r j + latticeShift2D Lx Ly n‖) /
                ‖r i - r j + latticeShift2D Lx Ly n‖| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |q i| * |q j| *
              (Real.exp 1 *
                (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
        _ = Q ^ 2 * Real.exp 1 *
              (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) := by
              dsimp [Q]
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
              ring
  have habs : Summable (fun n : ℤ × ℤ ↦ |ewald2DRealCellTerm Lx Ly α q r n|) := by
    have hfin : Summable (fun n : ℤ × ℤ ↦
        if n ∈ box then |ewald2DRealCellTerm Lx Ly α q r n| else 0) :=
      summable_of_ne_finset_zero (s := box) fun n hn ↦ by simp [hn]
    exact (hfin.add htail).congr fun n ↦ by split_ifs <;> ring
  exact Summable.of_abs habs

/-- Summability of the inverse-cubic 2D real-space lattice series $\sum_{\bm{n} \neq \bm{0}}
\|\bm{\ell}(\bm{n})\|^{-3}$ controlling quadrupole-canceled quasi-2D Coulomb tails. -/
theorem summable_inv_latticeShift2D_cube {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) :
    Summable (fun n : ℤ × ℤ ↦ if n = 0 then (0 : ℝ) else 1 / ‖latticeShift2D Lx Ly n‖ ^ 3) := by
  have hmin : 0 < min Lx Ly := lt_min hLx hLy
  let g1 : ℤ → ℝ := fun m ↦ if m = 0 then 1 else |(m : ℝ)| ^ (-(3 / 2 : ℝ))
  have hg1_nn : ∀ m : ℤ, 0 ≤ g1 m := fun m ↦ by
    dsimp [g1]
    split_ifs with hm
    · positivity
    · exact Real.rpow_nonneg (abs_nonneg _) _
  have hg1_sum : Summable g1 := by
    have hr := Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)
    have hdiff : Summable (fun m : ℤ ↦ if m = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
    refine (hr.add hdiff).of_nonneg_of_le hg1_nn fun m ↦ ?_
    dsimp [g1]
    split_ifs with hm
    · subst hm
      have h0 : |(0 : ℝ)| ^ (-(3 / 2 : ℝ)) = 0 := by simp
      linarith
    · linarith
  have hprod := (hg1_sum.mul_of_nonneg hg1_sum hg1_nn hg1_nn).mul_left (4 / (min Lx Ly) ^ 3)
  refine hprod.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ ?_
  split_ifs with hn0
  · positivity
  · have hnorm_sq : (min Lx Ly) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ≤
        ‖latticeShift2D Lx Ly n‖ ^ 2 := by
      rw [latticeShift2D_def, norm_sq_vec3, zero_pow two_ne_zero, add_zero]
      have hx : (min Lx Ly) ^ 2 * (n.1 : ℝ) ^ 2 ≤ ((n.1 : ℝ) * Lx) ^ 2 := by
        rw [mul_pow]
        nlinarith [pow_le_pow_left₀ hmin.le (min_le_left Lx Ly) 2, sq_nonneg (n.1 : ℝ)]
      have hy : (min Lx Ly) ^ 2 * (n.2 : ℝ) ^ 2 ≤ ((n.2 : ℝ) * Ly) ^ 2 := by
        rw [mul_pow]
        nlinarith [pow_le_pow_left₀ hmin.le (min_le_right Lx Ly) 2, sq_nonneg (n.2 : ℝ)]
      linarith
    have hpoly : (1 + |(n.1 : ℝ)| ^ 3) * (1 + |(n.2 : ℝ)| ^ 3) ≤
        16 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ 3 := by
      rcases eq_or_ne n.1 0 with h1 | h1
      · have h2 : n.2 ≠ 0 := fun h2 ↦ hn0 (Prod.ext h1 h2)
        have hb : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
        have hbsq : |(n.2 : ℝ)| ^ 2 = (n.2 : ℝ) ^ 2 := sq_abs _
        rw [h1]; simp only [Int.cast_zero, abs_zero, zero_pow (by norm_num : 3 ≠ 0),
          zero_pow two_ne_zero, add_zero, one_mul, zero_add]
        have hb3 : |(n.2 : ℝ)| ^ 3 ≤ |(n.2 : ℝ)| ^ 6 :=
          pow_le_pow_right₀ hb (by omega)
        have hb6 : |(n.2 : ℝ)| ^ 6 = ((n.2 : ℝ) ^ 2) ^ 3 := by
          calc |(n.2 : ℝ)| ^ 6 = (|(n.2 : ℝ)| ^ 2) ^ 3 := by ring
          _ = ((n.2 : ℝ) ^ 2) ^ 3 := by rw [hbsq]
        have hb1 : 1 ≤ |(n.2 : ℝ)| ^ 3 := one_le_pow₀ hb
        rw [hb6] at hb3
        linarith
      · rcases eq_or_ne n.2 0 with h2 | h2
        · have ha : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
          have hasq : |(n.1 : ℝ)| ^ 2 = (n.1 : ℝ) ^ 2 := sq_abs _
          rw [h2]; simp only [Int.cast_zero, abs_zero, zero_pow (by norm_num : 3 ≠ 0),
            zero_pow two_ne_zero, add_zero, mul_one]
          have ha3 : |(n.1 : ℝ)| ^ 3 ≤ |(n.1 : ℝ)| ^ 6 :=
            pow_le_pow_right₀ ha (by omega)
          have ha6 : |(n.1 : ℝ)| ^ 6 = ((n.1 : ℝ) ^ 2) ^ 3 := by
            calc |(n.1 : ℝ)| ^ 6 = (|(n.1 : ℝ)| ^ 2) ^ 3 := by ring
            _ = ((n.1 : ℝ) ^ 2) ^ 3 := by rw [hasq]
          have ha1 : 1 ≤ |(n.1 : ℝ)| ^ 3 := one_le_pow₀ ha
          rw [ha6] at ha3
          linarith
        · have ha : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
          have hb : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
          have ha3 : 1 ≤ |(n.1 : ℝ)| ^ 3 := one_le_pow₀ ha
          have hb3 : 1 ≤ |(n.2 : ℝ)| ^ 3 := one_le_pow₀ hb
          have hamgm : 2 * |(n.1 : ℝ)| * |(n.2 : ℝ)| ≤ (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := by
            have hasq : |(n.1 : ℝ)| ^ 2 = (n.1 : ℝ) ^ 2 := sq_abs _
            have hbsq : |(n.2 : ℝ)| ^ 2 = (n.2 : ℝ) ^ 2 := sq_abs _
            nlinarith [sq_nonneg (|(n.1 : ℝ)| - |(n.2 : ℝ)|)]
          have hcube : (2 * |(n.1 : ℝ)| * |(n.2 : ℝ)|) ^ 3 ≤
              ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hamgm 3
          nlinarith
    have hfactor : ∀ m : ℤ, 1 / √(1 + |(m : ℝ)| ^ 3) ≤ g1 m := fun m ↦ by
      dsimp [g1]
      split_ifs with hm
      · subst hm; simp
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have hm0 : 0 < |(m : ℝ)| := zero_lt_one.trans_le hm1
        have hrp : |(m : ℝ)| ^ (-(3 / 2 : ℝ)) = 1 / √(|(m : ℝ)| ^ 3) := by
          rw [Real.rpow_neg hm0.le, one_div,
            show (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 2) by norm_num,
            Real.rpow_mul hm0.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        rw [hrp]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by linarith))
    have hsq_cube : (min Lx Ly) ^ 6 * ((1 + |(n.1 : ℝ)| ^ 3) * (1 + |(n.2 : ℝ)| ^ 3)) ≤
        16 * (‖latticeShift2D Lx Ly n‖ ^ 3) ^ 2 := by
      have hpow3 : ((min Lx Ly) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) ^ 3 ≤
          (‖latticeShift2D Lx Ly n‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hnorm_sq 3
      calc
        (min Lx Ly) ^ 6 * ((1 + |(n.1 : ℝ)| ^ 3) * (1 + |(n.2 : ℝ)| ^ 3))
            ≤ (min Lx Ly) ^ 6 * (16 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2) ^ 3) := by gcongr
        _ = 16 * ((min Lx Ly) ^ 2 * ((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2)) ^ 3 := by ring
        _ ≤ 16 * (‖latticeShift2D Lx Ly n‖ ^ 2) ^ 3 := by gcongr
        _ = 16 * (‖latticeShift2D Lx Ly n‖ ^ 3) ^ 2 := by ring
    have hsqrt_le : (min Lx Ly) ^ 3 *
        (√(1 + |(n.1 : ℝ)| ^ 3) * √(1 + |(n.2 : ℝ)| ^ 3)) ≤
        4 * ‖latticeShift2D Lx Ly n‖ ^ 3 := by
      have hsq' : ((min Lx Ly) ^ 3 *
          (√(1 + |(n.1 : ℝ)| ^ 3) * √(1 + |(n.2 : ℝ)| ^ 3))) ^ 2 ≤
          (4 * ‖latticeShift2D Lx Ly n‖ ^ 3) ^ 2 := by
        have hs1 : √(1 + |(n.1 : ℝ)| ^ 3) ^ 2 = 1 + |(n.1 : ℝ)| ^ 3 :=
          Real.sq_sqrt (by positivity)
        have hs2 : √(1 + |(n.2 : ℝ)| ^ 3) ^ 2 = 1 + |(n.2 : ℝ)| ^ 3 :=
          Real.sq_sqrt (by positivity)
        calc
          ((min Lx Ly) ^ 3 *
              (√(1 + |(n.1 : ℝ)| ^ 3) * √(1 + |(n.2 : ℝ)| ^ 3))) ^ 2
              = (min Lx Ly) ^ 6 *
                  (√(1 + |(n.1 : ℝ)| ^ 3) ^ 2 * √(1 + |(n.2 : ℝ)| ^ 3) ^ 2) := by ring
          _ = (min Lx Ly) ^ 6 * ((1 + |(n.1 : ℝ)| ^ 3) * (1 + |(n.2 : ℝ)| ^ 3)) := by
                rw [hs1, hs2]
          _ ≤ 16 * (‖latticeShift2D Lx Ly n‖ ^ 3) ^ 2 := hsq_cube
          _ = (4 * ‖latticeShift2D Lx Ly n‖ ^ 3) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2
    have hpos_lhs : 0 < (min Lx Ly) ^ 3 *
        (√(1 + |(n.1 : ℝ)| ^ 3) * √(1 + |(n.2 : ℝ)| ^ 3)) := by positivity
    calc
      1 / ‖latticeShift2D Lx Ly n‖ ^ 3
          = 4 / (4 * ‖latticeShift2D Lx Ly n‖ ^ 3) := by ring
      _ ≤ 4 / ((min Lx Ly) ^ 3 *
            (√(1 + |(n.1 : ℝ)| ^ 3) * √(1 + |(n.2 : ℝ)| ^ 3))) :=
          div_le_div_of_nonneg_left (by positivity) hpos_lhs hsqrt_le
      _ = (4 / (min Lx Ly) ^ 3) *
            ((1 / √(1 + |(n.1 : ℝ)| ^ 3)) * (1 / √(1 + |(n.2 : ℝ)| ^ 3))) := by ring
      _ ≤ (4 / (min Lx Ly) ^ 3) * (g1 n.1 * g1 n.2) := by
          gcongr
          · exact hfactor n.1
          · exact hfactor n.2

/-! ### 4. 1D Gaussian theta identity and Ewald mode integrals -/

/-- Integral representation of the screened Coulomb kernel $\mathrm{erf}(\alpha R) / R$. -/
theorem erf_div_eq_integral_Ioc {α : ℝ} (hα : 0 < α) {R : ℝ} (hR : R ≠ 0) :
    TauCeti.Real.erf (α * R) / R =
      (2 / √π) * ∫ t in Ioc 0 α, Real.exp (-t ^ 2 * R ^ 2) := by
  have hd : ∀ t ∈ uIcc 0 α,
      HasDerivAt (fun u : ℝ ↦ TauCeti.Real.erf (u * R) / R)
        ((2 / √π) * Real.exp (-t ^ 2 * R ^ 2)) t := fun t _ ↦ by
    have hc := ((TauCeti.Real.hasDerivAt_erf (t * R)).comp t
      ((hasDerivAt_id t).mul_const R)).div_const R
    refine hc.congr_deriv ?_
    field_simp [hR]
  have hcont : Continuous (fun t : ℝ ↦ (2 / √π) * Real.exp (-t ^ 2 * R ^ 2)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 α)
  rw [intervalIntegral.integral_of_le hα.le, integral_const_mul] at hftc
  simpa [TauCeti.Real.erf_zero] using hftc.symm

/-- 1D Jacobi--Poisson Gaussian theta transformation for period $L > 0$. -/
theorem gaussian_theta_1D {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (x0 : ℝ) :
    (∑' n : ℤ, (Real.exp (-t ^ 2 * (x0 + (n : ℝ) * L) ^ 2) : ℂ)) =
      (√π / (t * L) : ℂ) * ∑' m : ℤ,
        (Real.exp (-π ^ 2 * (m : ℝ) ^ 2 / (t ^ 2 * L ^ 2)) : ℂ) *
          Complex.exp (2 * π * Complex.I * (m : ℂ) * ((x0 / L : ℝ) : ℂ)) := by
  let a : ℝ := t ^ 2 * L ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  let f : ℝ → ℂ := fun u ↦ (Real.exp (-a * u ^ 2) : ℂ)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_decay : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1 / a, ?_⟩
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    have hbd : ∀ u : ℝ, 1 ≤ |u| → ‖f u‖ ≤ (1 / a) * |u| ^ (-2 : ℝ) := by
      intro u hu1
      have hu0 : u ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hu1)
      have hrpow : |u| ^ (-2 : ℝ) = 1 / u ^ 2 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          abs_mul_abs_self, ← sq, one_div]
      dsimp [f]
      have hneg : -a * u ^ 2 = -(a * u ^ 2) := by ring
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hrpow, hneg, Real.exp_neg]
      have h1 : a * u ^ 2 ≤ Real.exp (a * u ^ 2) := by
        linarith [Real.add_one_le_exp (a * u ^ 2)]
      calc
        (Real.exp (a * u ^ 2))⁻¹ ≤ (a * u ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
        _ = (1 / a) * (1 / u ^ 2) := by field_simp
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbd u (by rw [abs_of_neg (by linarith)]; linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbd u (by rw [abs_of_pos (by linarith)]; linarith)
  have hFf : ∀ w : ℝ, 𝓕 f w =
      ((√π / (t * L) * Real.exp (-π ^ 2 * w ^ 2 / (t ^ 2 * L ^ 2)) : ℝ) : ℂ) := by
    intro w
    have hfre : 𝓕 f w = ∫ v : ℝ, Complex.exp (↑(-2 * π * v * w) * Complex.I) • f v := by
      rw [Real.fourier_real_eq_integral_exp_smul]
    rw [hfre]
    have hb : 0 < ((a : ℂ)).re := by simpa using ha
    have hfg := fourierIntegral_gaussian (b := (a : ℂ)) hb ((-2 * π * w : ℝ) : ℂ)
    have hint_eq : (∫ v : ℝ, Complex.exp (↑(-2 * π * v * w) * Complex.I) • f v) =
        ∫ v : ℝ, cexp (I * ((-2 * π * w : ℝ) : ℂ) * (v : ℂ)) * cexp (-(a : ℂ) * (v : ℂ) ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp [f]
      rw [Complex.ofReal_exp]
      congr 2 <;> push_cast <;> ring
    rw [hint_eq, hfg]
    have hc1 : ((π : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((√π / (t * L) : ℝ) : ℂ) := by
      have hpa : 0 ≤ π / a := by positivity
      have hsa : √a = t * L := by
        dsimp [a]
        rw [show t ^ 2 * L ^ 2 = (t * L) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hpa, ← Real.sqrt_eq_rpow, Real.sqrt_div pi_pos.le, hsa]
    have hc2 : -((-2 * π * w : ℝ) : ℂ) ^ (2 : ℕ) / (4 * (a : ℂ)) =
        ((-π ^ 2 * w ^ 2 / (t ^ 2 * L ^ 2) : ℝ) : ℂ) := by
      dsimp [a]
      push_cast
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      field_simp [ht0, hL0]
      ring
    rw [hc1, hc2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  let gF : ℤ → ℂ := fun m ↦ 𝓕 f (m : ℝ)
  have hs_gF : Summable gF := by
    have hs_real := (summable_int_exp_neg_sq (γ := π ^ 2 / (t ^ 2 * L ^ 2))
      (by positivity)).mul_left (√π / (t * L))
    refine (Complex.summable_ofReal.mpr hs_real).congr fun m ↦ ?_
    dsimp [gF]
    rw [hFf]
    congr 1
    congr 1
    congr 1
    ring
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two
    hf_decay hs_gF (x0 / L)
  have hl : (∑' n : ℤ, f (x0 / L + (n : ℝ))) =
      ∑' n : ℤ, (Real.exp (-t ^ 2 * (x0 + (n : ℝ) * L) ^ 2) : ℂ) := by
    refine tsum_congr fun n ↦ ?_
    dsimp [f, a]
    congr 2
    field_simp [hL.ne']
  rw [hl] at hp
  rw [hp, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [hFf, fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  push_cast
  ring

/-- Exact evaluation of the regularized zero-mode Gaussian integral on $(0, \alpha]$. -/
theorem integral_Ioc_zero_mode_gaussian {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ∫ t in Ioc 0 α, (Real.exp (-t ^ 2 * z ^ 2) - 1) / t ^ 2 =
      -((Real.exp (-α ^ 2 * z ^ 2) - 1) / α + √π * z * TauCeti.Real.erf (α * z)) := by
  let g : ℝ → ℝ := fun t ↦ (Real.exp (-t ^ 2 * z ^ 2) - 1) / t ^ 2
  let Φ : ℝ → ℝ := fun t ↦
    -((Real.exp (-t ^ 2 * z ^ 2) - 1) / t + √π * z * TauCeti.Real.erf (t * z))
  have hΦ_deriv : ∀ t > 0, HasDerivAt Φ (g t) t := by
    intro t ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2 * z ^ 2) - 1)
        (-2 * t * z ^ 2 * Real.exp (-t ^ 2 * z ^ 2)) t := by
      refine ((((hasDerivAt_pow 2 t).neg.mul_const (z ^ 2)).exp).sub_const 1).congr_deriv ?_
      dsimp
      ring
    have hdiv := hexp.div (hasDerivAt_id t) ht.ne'
    have herf : HasDerivAt (fun u : ℝ ↦ √π * z * TauCeti.Real.erf (u * z))
        (2 * z ^ 2 * Real.exp (-t ^ 2 * z ^ 2)) t := by
      have hc := ((TauCeti.Real.hasDerivAt_erf (t * z)).comp t
        ((hasDerivAt_id t).mul_const z)).const_mul (√π * z)
      refine hc.congr_deriv ?_
      have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
      field_simp [hpi]
    refine (hdiv.add herf).neg.congr_deriv ?_
    dsimp [g]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
    ring
  have hg_bd : ∀ t : ℝ, |g t| ≤ z ^ 2 := fun t ↦ by
    dsimp [g]
    by_cases ht : t = 0
    · subst ht; simp [sq_nonneg z]
    · have h1 : 1 - t ^ 2 * z ^ 2 ≤ Real.exp (-t ^ 2 * z ^ 2) := by
        linarith [Real.add_one_le_exp (-t ^ 2 * z ^ 2)]
      have h2 : Real.exp (-t ^ 2 * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_div, abs_of_pos (sq_pos_of_ne_zero ht), abs_of_nonpos (by linarith)]
      rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
      linarith
  let ε : ℕ → ℝ := fun k ↦ α / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < α := fun k ↦ by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ α * ((k : ℝ) + 2)⁻¹) atTop (𝓝 (α * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul α
    simpa [ε, div_eq_mul_inv] using ht
  have hftc_k : ∀ k : ℕ, ∫ t in Ioc 0 α, Set.indicator (Ioc (ε k) α) g t = Φ α - Φ (ε k) := by
    intro k
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc (hε_pos k).le le_rfl)]
    have hd : ∀ t ∈ uIcc (ε k) α, HasDerivAt Φ (g t) t := by
      intro t ht
      rw [uIcc_of_le (hε_lt k).le] at ht
      exact hΦ_deriv t ((hε_pos k).trans_le ht.1)
    have hcont : ContinuousOn g (Icc (ε k) α) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      exact pow_ne_zero 2 ((hε_pos k).trans_le ht.1).ne'
    rw [← intervalIntegral.integral_of_le (hε_lt k).le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt k).le |>.mpr
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have hdct : Tendsto (fun k : ℕ ↦ ∫ t in Ioc 0 α, Set.indicator (Ioc (ε k) α) g t) atTop
      (𝓝 (∫ t in Ioc 0 α, g t)) := by
    have hg_cont : ContinuousOn g (Ioc 0 α) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ pow_ne_zero 2 ht.1.ne'
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 α)) :=
      hg_cont.aestronglyMeasurable measurableSet_Ioc
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ z ^ 2)
      (fun k ↦ hg_meas.indicator measurableSet_Ioc)
      (integrableOn_const (hs := by simp [Real.volume_Ioc]))
      (fun k ↦ Eventually.of_forall fun t ↦ ?_)
      ?_
    · simp only [Real.norm_eq_abs]
      by_cases hm : t ∈ Ioc (ε k) α
      · rw [Set.indicator_of_mem hm]; exact hg_bd t
      · rw [Set.indicator_of_notMem hm, abs_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmem : ∀ᶠ k in atTop, t ∈ Ioc (ε k) α := by
        filter_upwards [hε_tend.eventually (gt_mem_nhds ht.1)] with k hk
        exact ⟨hk, ht.2⟩
      exact tendsto_const_nhds.congr' (hmem.mono fun k hk ↦ (Set.indicator_of_mem hk g).symm)
  have hΦ_zero : Tendsto (fun k : ℕ ↦ Φ (ε k)) atTop (𝓝 0) := by
    have hq_zero : Tendsto (fun k : ℕ ↦ (Real.exp (-(ε k) ^ 2 * z ^ 2) - 1) / ε k)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ ↦ z ^ 2 * ε k) (fun k ↦ ?_)
        (by simpa using hε_tend.const_mul (z ^ 2))
      have h := hg_bd (ε k)
      dsimp [g] at h
      have he0 : 0 < ε k := hε_pos k
      rw [Real.norm_eq_abs, abs_div, abs_of_pos he0]
      rw [abs_div, abs_of_pos (sq_pos_of_pos he0), div_le_iff₀ (sq_pos_of_pos he0)] at h
      rw [div_le_iff₀ he0]
      nlinarith
    have herf_zero : Tendsto (fun k : ℕ ↦ √π * z * TauCeti.Real.erf (ε k * z)) atTop (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ √π * z * TauCeti.Real.erf (u * z)) :=
        (TauCeti.Real.continuous_erf.comp (by fun_prop)).const_mul _
      have hcomp := (hc.tendsto 0).comp hε_tend
      simp only [zero_mul, TauCeti.Real.erf_zero, mul_zero] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    simpa [Φ] using (hq_zero.add herf_zero).neg
  have hlim_rhs : Tendsto (fun k : ℕ ↦ Φ α - Φ (ε k)) atTop (𝓝 (Φ α)) := by
    simpa using tendsto_const_nhds.sub hΦ_zero
  exact tendsto_nhds_unique hdct (hlim_rhs.congr fun k ↦ (hftc_k k).symm)

/-- Exact evaluation of the nonzero-mode Gaussian integral on $(0, \alpha]$ in terms of
$\mathcal{G}_\alpha(h, z)$. -/
theorem integral_Ioc_nonzero_mode_gaussian {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (z : ℝ) :
    ∫ t in Ioc 0 α, (1 / t ^ 2) * Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) =
      (√π / (2 * h)) * ewald2DKernelG α h z := by
  let g : ℝ → ℝ := fun t ↦ (1 / t ^ 2) * Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2)
  let Ψ : ℝ → ℝ := fun t ↦ (√π / (2 * h)) *
    (Real.exp (h * z) * TauCeti.Real.erfc (h / (2 * t) + t * z) +
      Real.exp (-h * z) * TauCeti.Real.erfc (h / (2 * t) - t * z))
  have hΨ_deriv : ∀ t > 0, HasDerivAt Ψ (g t) t := by
    intro t ht
    have hdiv : HasDerivAt (fun u : ℝ ↦ h / (2 * u)) (-h / (2 * t ^ 2)) t := by
      have hi := (((hasDerivAt_id t).const_mul 2).inv
        (mul_ne_zero two_ne_zero ht.ne')).const_mul h
      refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        dsimp; ring)).congr_deriv ?_
      dsimp
      field_simp [ht.ne']
    have ha1 : HasDerivAt (fun u : ℝ ↦ h / (2 * u) + u * z) (-h / (2 * t ^ 2) + z) t :=
      hdiv.add (((hasDerivAt_id t).mul_const z).congr_deriv (by ring))
    have ha2 : HasDerivAt (fun u : ℝ ↦ h / (2 * u) - u * z) (-h / (2 * t ^ 2) - z) t :=
      hdiv.sub (((hasDerivAt_id t).mul_const z).congr_deriv (by ring))
    have he1 := ((TauCeti.Real.hasDerivAt_erfc _).comp t ha1).const_mul (Real.exp (h * z))
    have he2 := ((TauCeti.Real.hasDerivAt_erfc _).comp t ha2).const_mul (Real.exp (-h * z))
    refine ((he1.add he2).const_mul (√π / (2 * h))).congr_deriv ?_
    have hex1 : Real.exp (h * z) * Real.exp (-(h / (2 * t) + t * z) ^ 2) =
        Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
    have hex2 : Real.exp (-h * z) * Real.exp (-(h / (2 * t) - t * z) ^ 2) =
        Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
    have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    dsimp [g]
    calc
      √π / (2 * h) *
          (Real.exp (h * z) *
              (-(2 / √π * Real.exp (-(h / (2 * t) + t * z) ^ 2)) * (-h / (2 * t ^ 2) + z)) +
            Real.exp (-h * z) *
              (-(2 / √π * Real.exp (-(h / (2 * t) - t * z) ^ 2)) * (-h / (2 * t ^ 2) - z)))
          = √π / (2 * h) * (2 / √π) *
              ((Real.exp (h * z) * Real.exp (-(h / (2 * t) + t * z) ^ 2)) *
                  (h / (2 * t ^ 2) - z) +
                (Real.exp (-h * z) * Real.exp (-(h / (2 * t) - t * z) ^ 2)) *
                  (h / (2 * t ^ 2) + z)) := by ring
      _ = √π / (2 * h) * (2 / √π) *
            (Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) * (h / t ^ 2)) := by
            rw [hex1, hex2]; ring
      _ = 1 / t ^ 2 * Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) := by
            field_simp [hpi, hh.ne', ht.ne']
  have hg_bd : ∀ t : ℝ, |g t| ≤ 4 / h ^ 2 := fun t ↦ by
    dsimp [g]
    by_cases ht : t = 0
    · subst ht
      simp only [zero_pow two_ne_zero, div_zero, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / t ^ 2), abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2) ≤
          Real.exp (-(h ^ 2 / (4 * t ^ 2))) := by
        apply Real.exp_le_exp.mpr
        have hrew : -h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2 =
            -(h ^ 2 / (4 * t ^ 2)) - t ^ 2 * z ^ 2 := by ring
        nlinarith [sq_nonneg (t * z)]
      have h2 : h ^ 2 / (4 * t ^ 2) ≤ Real.exp (h ^ 2 / (4 * t ^ 2)) := by
        linarith [Real.add_one_le_exp (h ^ 2 / (4 * t ^ 2))]
      have h3 : Real.exp (-(h ^ 2 / (4 * t ^ 2))) ≤ (h ^ 2 / (4 * t ^ 2))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (div_pos (sq_pos_of_pos hh) (by positivity)) h2
      calc
        1 / t ^ 2 * Real.exp (-h ^ 2 / (4 * t ^ 2) - t ^ 2 * z ^ 2)
            ≤ 1 / t ^ 2 * (h ^ 2 / (4 * t ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
        _ = 4 / h ^ 2 := by field_simp [ht, hh.ne']
  let ε : ℕ → ℝ := fun k ↦ α / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < α := fun k ↦ by
    dsimp [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ α * ((k : ℝ) + 2)⁻¹) atTop (𝓝 (α * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul α
    simpa [ε, div_eq_mul_inv] using ht
  have hε_inv_top : Tendsto (fun k : ℕ ↦ (ε k)⁻¹) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) * α⁻¹) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (inv_pos.mpr hα)
    exact h1.congr fun k ↦ by dsimp [ε]; field_simp
  have hftc_k : ∀ k : ℕ, ∫ t in Ioc 0 α, Set.indicator (Ioc (ε k) α) g t = Ψ α - Ψ (ε k) := by
    intro k
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc (hε_pos k).le le_rfl)]
    have hd : ∀ t ∈ uIcc (ε k) α, HasDerivAt Ψ (g t) t := by
      intro t ht
      rw [uIcc_of_le (hε_lt k).le] at ht
      exact hΨ_deriv t ((hε_pos k).trans_le ht.1)
    have hcont : ContinuousOn g (Icc (ε k) α) := by
      dsimp [g]
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦
          pow_ne_zero 2 ((hε_pos k).trans_le ht.1).ne'
      · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.sub ?_ ?_)
        · exact ContinuousOn.div continuousOn_const
            (continuousOn_const.mul (continuous_pow 2).continuousOn) fun t ht ↦
              mul_ne_zero (by norm_num) (pow_ne_zero 2 ((hε_pos k).trans_le ht.1).ne')
        · exact (continuous_pow 2).continuousOn.mul continuousOn_const
    rw [← intervalIntegral.integral_of_le (hε_lt k).le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt k).le |>.mpr
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have hdct : Tendsto (fun k : ℕ ↦ ∫ t in Ioc 0 α, Set.indicator (Ioc (ε k) α) g t) atTop
      (𝓝 (∫ t in Ioc 0 α, g t)) := by
    have hg_cont : ContinuousOn g (Ioc 0 α) := by
      dsimp [g]
      refine ContinuousOn.mul
        (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ pow_ne_zero 2 ht.1.ne')
        (Real.continuous_exp.comp_continuousOn
          (ContinuousOn.sub
            (ContinuousOn.div continuousOn_const
              (continuousOn_const.mul (continuous_pow 2).continuousOn) fun t ht ↦
                mul_ne_zero (by norm_num) (pow_ne_zero 2 ht.1.ne'))
            ((continuous_pow 2).continuousOn.mul continuousOn_const)))
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 α)) :=
      hg_cont.aestronglyMeasurable measurableSet_Ioc
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 / h ^ 2)
      (fun k ↦ hg_meas.indicator measurableSet_Ioc)
      (integrableOn_const (hs := by simp [Real.volume_Ioc]))
      (fun k ↦ Eventually.of_forall fun t ↦ ?_)
      ?_
    · simp only [Real.norm_eq_abs]
      by_cases hm : t ∈ Ioc (ε k) α
      · rw [Set.indicator_of_mem hm]; exact hg_bd t
      · rw [Set.indicator_of_notMem hm, abs_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmem : ∀ᶠ k in atTop, t ∈ Ioc (ε k) α := by
        filter_upwards [hε_tend.eventually (gt_mem_nhds ht.1)] with k hk
        exact ⟨hk, ht.2⟩
      exact tendsto_const_nhds.congr' (hmem.mono fun k hk ↦ (Set.indicator_of_mem hk g).symm)
  have hΨ_zero : Tendsto (fun k : ℕ ↦ Ψ (ε k)) atTop (𝓝 0) := by
    have htop : Tendsto (fun k : ℕ ↦ h / (2 * ε k)) atTop atTop := by
      have h1 := hε_inv_top.const_mul_atTop (show 0 < h / 2 by positivity)
      exact h1.congr fun k ↦ by ring
    have ha1 : Tendsto (fun k : ℕ ↦ h / (2 * ε k) + ε k * z) atTop atTop :=
      htop.atTop_add (by simpa using hε_tend.mul_const z)
    have ha2 : Tendsto (fun k : ℕ ↦ h / (2 * ε k) - ε k * z) atTop atTop := by
      simpa [sub_eq_add_neg] using htop.atTop_add (by simpa using (hε_tend.mul_const z).neg)
    have he1 := (TauCeti.Real.tendsto_erfc_atTop.comp ha1).const_mul (Real.exp (h * z))
    have he2 := (TauCeti.Real.tendsto_erfc_atTop.comp ha2).const_mul (Real.exp (-h * z))
    simpa [Ψ] using (he1.add he2).const_mul (√π / (2 * h))
  have hΨ_α : Ψ α = (√π / (2 * h)) * ewald2DKernelG α h z := by
    simp [Ψ, ewald2DKernelG_def, mul_comm α z]
  have hlim_rhs : Tendsto (fun k : ℕ ↦ Ψ α - Ψ (ε k)) atTop (𝓝 (Ψ α)) := by
    simpa using tendsto_const_nhds.sub hΨ_zero
  rw [← hΨ_α]
  exact tendsto_nhds_unique hdct (hlim_rhs.congr fun k ↦ (hftc_k k).symm)

end Papers.arxiv_2405_06333

end

end
