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

public import Papers.arxiv_2405_06333.DielectricFourier
public import Papers.arxiv_2405_06333.Quasi2DPoisson

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Three-Layer Dielectric Sandwich Energy and Image Reflection Truncation Error

This module formalizes the image-charge electrostatic energy $U^{\mathrm{c}}$ and truncated
energy $U^{\mathrm{c}}_M$, its exact Fourier representation Eq. (3.4), **Theorem 3.2**, and the
reflection-level selection criterion Eq. (3.9) from Sections 3.1--3.2 of
`arXiv:2405.06333v1`.

## Main declarations

- `Papers.arxiv_2405_06333.dielectricLayerEnergy`, `coulombEnergyDielectric`,
  `coulombEnergyDielectricTrunc`: $U^{\mathrm{c}}$ and $U^{\mathrm{c}}_M$.
- `Papers.arxiv_2405_06333.coulombEnergyDielectric_eq_fourier`: Eq. (3.4).
- `Papers.arxiv_2405_06333.thm_imagetrun_dielectric_error`,
  `Papers.arxiv_2405_06333.thm_imagetrun_isBigO_literal`: Theorem 3.2.
- `Papers.arxiv_2405_06333.dielectric_reflection_level_iff`: Eq. (3.9).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 4. Dielectric electrostatic energy $U^{\mathrm{c}}$, $U^{\mathrm{c}}_M$, and Theorem 3.2 -/

/-- PairwiseDistinctMod2D is preserved under planar image charge reflection `imagePosPlus`. -/
theorem PairwiseDistinctMod2D.imagePosPlus {Lx Ly H : ℝ} {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : PairwiseDistinctMod2D Lx Ly r) (l : ℕ) :
    PairwiseDistinctMod2D Lx Ly (fun j ↦ Papers.arxiv_2405_06333.imagePosPlus H (r j) l) := by
  rw [pairwiseDistinctMod2D_iff]
  have hr' := (pairwiseDistinctMod2D_iff Lx Ly r).mp hr
  intro i j n hne h0
  apply hr' i j n hne
  have hx : coordX (r i - r j + latticeShift2D Lx Ly n) = 0 := by
    simpa using congrArg coordX h0
  have hy : coordY (r i - r j + latticeShift2D Lx Ly n) = 0 := by
    simpa using congrArg coordY h0
  have hz_im : coordZ (Papers.arxiv_2405_06333.imagePosPlus H (r i) l -
      Papers.arxiv_2405_06333.imagePosPlus H (r j) l + latticeShift2D Lx Ly n) = 0 := by
    simpa using congrArg coordZ h0
  simp only [coordZ_add, coordZ_sub, coordZ_imagePosPlus, coordZ_latticeShift2D, add_zero,
    imageZPlus_def] at hz_im
  have hpow_ne : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have hz : coordZ (r i - r j + latticeShift2D Lx Ly n) = 0 := by
    simp only [coordZ_add, coordZ_sub, coordZ_latticeShift2D, add_zero]
    have hm : (-1 : ℝ) ^ l * (coordZ (r i) - coordZ (r j)) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left hpow_ne
  exact ext_coord (by simpa using hx) (by simpa using hy) (by simpa using hz)

/-- PairwiseDistinctMod2D is preserved under planar image charge reflection `imagePosMinus`. -/
theorem PairwiseDistinctMod2D.imagePosMinus {Lx Ly H : ℝ} {N : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : PairwiseDistinctMod2D Lx Ly r) (l : ℕ) :
    PairwiseDistinctMod2D Lx Ly (fun j ↦ Papers.arxiv_2405_06333.imagePosMinus H (r j) l) := by
  rw [pairwiseDistinctMod2D_iff]
  have hr' := (pairwiseDistinctMod2D_iff Lx Ly r).mp hr
  intro i j n hne h0
  apply hr' i j n hne
  have hx : coordX (r i - r j + latticeShift2D Lx Ly n) = 0 := by
    simpa using congrArg coordX h0
  have hy : coordY (r i - r j + latticeShift2D Lx Ly n) = 0 := by
    simpa using congrArg coordY h0
  have hz_im : coordZ (Papers.arxiv_2405_06333.imagePosMinus H (r i) l -
      Papers.arxiv_2405_06333.imagePosMinus H (r j) l + latticeShift2D Lx Ly n) = 0 := by
    simpa using congrArg coordZ h0
  simp only [coordZ_add, coordZ_sub, coordZ_imagePosMinus, coordZ_latticeShift2D, add_zero,
    imageZMinus_def] at hz_im
  have hpow_ne : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have hz : coordZ (r i - r j + latticeShift2D Lx Ly n) = 0 := by
    simp only [coordZ_add, coordZ_sub, coordZ_latticeShift2D, add_zero]
    have hm : (-1 : ℝ) ^ l * (coordZ (r i) - coordZ (r j)) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left hpow_ne
  exact ext_coord (by simpa using hx) (by simpa using hy) (by simpa using hz)

/-- Electrostatic polarization energy contributed by the $l$-th reflection layer of top and bottom
image charges in Eq. (3.2) (`\label{eq::Uc}`, `new.tex:521`). -/
def dielectricLayerEnergy (Lx Ly H γtop γbot : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (l : ℕ) : ℝ :=
  imageFactorPlus γtop γbot l *
    ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
      ∑ i, ∑ j, q i * q j / ‖r i - imagePosPlus H (r j) l + latticeShift2D Lx Ly n‖) +
  imageFactorMinus γtop γbot l *
    ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
      ∑ i, ∑ j, q i * q j / ‖r i - imagePosMinus H (r j) l + latticeShift2D Lx Ly n‖)

theorem dielectricLayerEnergy_def (Lx Ly H γtop γbot : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (l : ℕ) :
    dielectricLayerEnergy Lx Ly H γtop γbot q r l =
      imageFactorPlus γtop γbot l *
        ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
          ∑ i, ∑ j, q i * q j / ‖r i - imagePosPlus H (r j) l + latticeShift2D Lx Ly n‖) +
      imageFactorMinus γtop γbot l *
        ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
          ∑ i, ∑ j, q i * q j / ‖r i - imagePosMinus H (r j) l + latticeShift2D Lx Ly n‖) := (rfl)

/-- Total electrostatic energy $U^{\mathrm{c}}$ of a dielectrically confined quasi-2D Coulomb
system (`\label{eq::Uc}`, `new.tex:521`). -/
def coulombEnergyDielectric (Lx Ly H γtop γbot : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coulombEnergyQ2D Lx Ly q r + ∑' k : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1)

theorem coulombEnergyDielectric_def (Lx Ly H γtop γbot : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    coulombEnergyDielectric Lx Ly H γtop γbot q r =
      coulombEnergyQ2D Lx Ly q r +
        ∑' k : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1) := (rfl)

/-- Truncated dielectric electrostatic energy $U^{\mathrm{c}}_M$ retaining reflection levels
$1 \le l \le M$ (`new.tex:579, 600`). -/
def coulombEnergyDielectricTrunc (Lx Ly H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  coulombEnergyQ2D Lx Ly q r +
    ∑ k ∈ Finset.range M, dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1)

theorem coulombEnergyDielectricTrunc_def (Lx Ly H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    coulombEnergyDielectricTrunc Lx Ly H γtop γbot M q r =
      coulombEnergyQ2D Lx Ly q r +
        ∑ k ∈ Finset.range M, dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1) := (rfl)

/-- Layer-$l$ Fourier identity: for $l \ge 1$ on the open slab $(0, H)$, `dielectricLayerEnergy`
equals the $l$-th Fourier mode sum in Eq. (3.4). -/
theorem dielectricLayerEnergy_eq_fourier {Lx Ly H γtop γbot : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) {l : ℕ} (hl : 1 ≤ l) :
    dielectricLayerEnergy Lx Ly H γtop γbot q r l =
      (π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (imageFactorPlus γtop γbot l *
                Real.exp (-‖h‖ * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
              imageFactorMinus γtop γbot l *
                Real.exp (-‖h‖ * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|)) := by
  have hr_o := (inOpenSlab_iff H r).mp hr_open
  have hsep_p : ∀ i j, coordZ (r i) < imageZPlus H (coordZ (r j)) l :=
    fun i j ↦ lt_imageZPlus_of_openSlab (hr_o i).1 (hr_o i).2 (hr_o j).1 (hr_o j).2 hl
  have hsep_m : ∀ i j, imageZMinus H (coordZ (r j)) l < coordZ (r i) :=
    fun i j ↦ imageZMinus_lt_of_openSlab (hr_o i).1 (hr_o i).2 (hr_o j).1 (hr_o j).2 hl
  have hp := (crossCoulombQ2D_eq_fourier hLx hLy hq hr_dist (hr_dist.imagePosPlus l)
    (Or.inl fun i j ↦ by rw [coordZ_imagePosPlus]; exact hsep_p i j)).2
  have hm := (crossCoulombQ2D_eq_fourier hLx hLy hq hr_dist (hr_dist.imagePosMinus l)
    (Or.inr fun i j ↦ by rw [coordZ_imagePosMinus]; exact hsep_m i j)).2
  rw [dielectricLayerEnergy_def, hp, hm]
  -- Note `⟪h, r i - imagePosPlus H (r j) l⟫ = ⟪h, r i - r j⟫` since `coordZ h = 0`!
  have hinner_p : ∀ i j (n : {n : ℤ × ℤ // n ≠ 0}),
      ⟪recipVec2D Lx Ly n.1, r i - imagePosPlus H (r j) l⟫ =
        ⟪recipVec2D Lx Ly n.1, r i - r j⟫ := fun i j n ↦ by
    rw [inner_eq_coord, inner_eq_coord]; simp
  have hinner_m : ∀ i j (n : {n : ℤ × ℤ // n ≠ 0}),
      ⟪recipVec2D Lx Ly n.1, r i - imagePosMinus H (r j) l⟫ =
        ⟪recipVec2D Lx Ly n.1, r i - r j⟫ := fun i j n ↦ by
    rw [inner_eq_coord, inner_eq_coord]; simp
  simp_rw [hinner_p, hinner_m, coordZ_imagePosPlus, coordZ_imagePosMinus]
  -- Combine the two summable `n ≠ 0` sums for each `(i, j)`:
  have hpull : ∀ a b c x y : ℝ, a * (c * x) + b * (c * y) = c * (a * x + b * y) :=
    fun _ _ _ _ _ ↦ by ring
  rw [hpull]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdz_p : 0 < |coordZ (r i) - imageZPlus H (coordZ (r j)) l| :=
    abs_pos.mpr (sub_ne_zero.mpr (hsep_p i j).ne)
  have hdz_m : 0 < |coordZ (r i) - imageZMinus H (coordZ (r j)) l| :=
    abs_pos.mpr (sub_ne_zero.mpr (hsep_m i j).ne')
  have hs_p : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
        Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|)) := by
    refine Summable.of_abs ((summable_exp_neg_mul_recipVec2D_div_norm hLx hLy hdz_p).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    let h := ‖recipVec2D Lx Ly n.1‖
    have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
    rw [abs_mul, abs_div, abs_of_pos hh, abs_of_pos (Real.exp_pos _)]
    calc
      |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h *
          Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|)
          ≤ 1 / h * Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh.le) (Real.exp_pos _).le
      _ = Real.exp (-|coordZ (r i) - imageZPlus H (coordZ (r j)) l| * h) / h := by ring_nf
  have hs_m : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
        Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|)) := by
    refine Summable.of_abs ((summable_exp_neg_mul_recipVec2D_div_norm hLx hLy hdz_m).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    let h := ‖recipVec2D Lx Ly n.1‖
    have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
    rw [abs_mul, abs_div, abs_of_pos hh, abs_of_pos (Real.exp_pos _)]
    calc
      |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h *
          Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|)
          ≤ 1 / h * Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh.le) (Real.exp_pos _).le
      _ = Real.exp (-|coordZ (r i) - imageZMinus H (coordZ (r j)) l| * h) / h := by ring_nf
  let Tp := ∑' n : {n : ℤ × ℤ // n ≠ 0},
    Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
      Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|)
  let Tm := ∑' n : {n : ℤ × ℤ // n ≠ 0},
    Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
      Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|)
  have h1 := (hs_p.mul_left (imageFactorPlus γtop γbot l)).tsum_add
    (hs_m.mul_left (imageFactorMinus γtop γbot l))
  rw [tsum_mul_left, tsum_mul_left] at h1
  change imageFactorPlus γtop γbot l * (q i * q j * Tp) +
      imageFactorMinus γtop γbot l * (q i * q j * Tm) = _
  calc
    imageFactorPlus γtop γbot l * (q i * q j * Tp) +
        imageFactorMinus γtop γbot l * (q i * q j * Tm)
        = q i * q j * (imageFactorPlus γtop γbot l * Tp +
            imageFactorMinus γtop γbot l * Tm) := by ring
    _ = q i * q j * _ := by
          congr 1
          rw [← h1]
          exact tsum_congr fun _ ↦ by ring

/-- Layerwise bound on `|dielectricLayerEnergy ... (k + 1)|` for $k \ge 1$ ($l = k + 1 \ge 2$). -/
theorem abs_dielectricLayerEnergy_le {Lx Ly H γtop γbot : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) {l : ℕ} (hl : 2 ≤ l) :
    |dielectricLayerEnergy Lx Ly H γtop γbot q r l| ≤
      ((π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) *
      (|imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l|) *
      Real.exp (-2 * π * H * (((l - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly) := by
  rw [dielectricLayerEnergy_eq_fourier hLx hLy hq hr_dist hr_open (by omega),
    abs_mul, abs_of_pos (by positivity : 0 < π / (Lx * Ly))]
  have hr_c := hr_open.inClosedSlab
  have hr_ci := (inClosedSlab_iff H r).mp hr_c
  let S_half : ℝ := ∑' n : {n : ℤ × ℤ // n ≠ 0},
    Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖
  have hs_half : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) :=
    summable_exp_neg_mul_recipVec2D_div_norm hLx hLy (by positivity)
  let A_l : ℝ := (|imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l|) *
    Real.exp (-2 * π * H * (((l - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly)
  have hij_le : ∀ i j : Fin N,
      |∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (imageFactorPlus γtop γbot l *
                Real.exp (-‖h‖ * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
              imageFactorMinus γtop γbot l *
                Real.exp (-‖h‖ * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|))| ≤
        S_half * A_l := by
    intro i j
    have hl1 : 1 ≤ l := by omega
    have hp_ge : ((l - 1 : ℕ) : ℝ) * H ≤ |coordZ (r i) - imageZPlus H (coordZ (r j)) l| := by
      rw [abs_sub_imageZPlus_eq hH.le (hr_ci i).1 (hr_ci i).2 (hr_ci j).1 (hr_ci j).2 hl1]
      exact imageZPlus_sub_ge hH.le (hr_ci i).1 (hr_ci i).2 (hr_ci j).1 (hr_ci j).2 hl1
    have hm_ge : ((l - 1 : ℕ) : ℝ) * H ≤ |coordZ (r i) - imageZMinus H (coordZ (r j)) l| := by
      rw [abs_sub_imageZMinus_eq hH.le (hr_ci i).1 (hr_ci i).2 (hr_ci j).1 (hr_ci j).2 hl1]
      exact sub_imageZMinus_ge hH.le (hr_ci i).1 (hr_ci i).2 (hr_ci j).1 (hr_ci j).2 hl1
    have hmode_bd : ∀ n : {n : ℤ × ℤ // n ≠ 0},
        |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            (imageFactorPlus γtop γbot l *
                Real.exp (-‖recipVec2D Lx Ly n.1‖ *
                  |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
              imageFactorMinus γtop γbot l *
                Real.exp (-‖recipVec2D Lx Ly n.1‖ *
                  |coordZ (r i) - imageZMinus H (coordZ (r j)) l|))| ≤
          A_l * (Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) := by
      intro n
      let h := ‖recipVec2D Lx Ly n.1‖
      have hh_ge : 2 * π / max Lx Ly ≤ h := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
      have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
      have hh_pos : 0 < h := (by positivity : 0 < 2 * π / max Lx Ly).trans_le hh_ge
      have hl_half : 0 ≤ (((l - 1 : ℕ) : ℝ) - 1 / 2) * H := by
        have : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - 1)
        nlinarith
      have hexp_split : Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H)) ≤
          Real.exp (-2 * π * H * (((l - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly) *
            Real.exp (-(H / 2) * h) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hh_ge hl_half
        have hrew : -2 * π * H * (((l - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly =
            -((2 * π / max Lx Ly) * ((((l - 1 : ℕ) : ℝ) - 1 / 2) * H)) := by ring
        have halg : -h * (((l - 1 : ℕ) : ℝ) * H) =
            -(h * ((((l - 1 : ℕ) : ℝ) - 1 / 2) * H)) + -(H / 2) * h := by ring
        linarith
      have hep : Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) ≤
          Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hem : Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|) ≤
          Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [abs_mul, abs_div, abs_of_pos hh_pos]
      have hc : |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h ≤ 1 / h :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh_pos.le
      have hsum_abs : |imageFactorPlus γtop γbot l *
            Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
          imageFactorMinus γtop γbot l *
            Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|)| ≤
          (|imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l|) *
            Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H)) := by
        calc
          _ ≤ |imageFactorPlus γtop γbot l| *
                Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
              |imageFactorMinus γtop γbot l| *
                Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) l|) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          _ ≤ |imageFactorPlus γtop γbot l| * Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H)) +
              |imageFactorMinus γtop γbot l| * Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H)) :=
                add_le_add (mul_le_mul_of_nonneg_left hep (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hem (abs_nonneg _))
          _ = _ := by ring
      calc
        |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h * _
            ≤ (1 / h) * ((|imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l|) *
                Real.exp (-h * (((l - 1 : ℕ) : ℝ) * H))) :=
              mul_le_mul hc hsum_abs (abs_nonneg _) (by positivity)
        _ ≤ (1 / h) * ((|imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l|) *
              (Real.exp (-2 * π * H * (((l - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly) *
                Real.exp (-(H / 2) * h))) := by gcongr
        _ = A_l * (Real.exp (-(H / 2) * h) / h) := by dsimp [A_l]; ring
    have hs_mode : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
          (imageFactorPlus γtop γbot l *
              Real.exp (-‖recipVec2D Lx Ly n.1‖ *
                |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
            imageFactorMinus γtop γbot l *
              Real.exp (-‖recipVec2D Lx Ly n.1‖ *
                |coordZ (r i) - imageZMinus H (coordZ (r j)) l|))) :=
      Summable.of_abs ((hs_half.mul_left A_l).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hmode_bd)
    calc
      |∑' n : {n : ℤ × ℤ // n ≠ 0}, _|
          ≤ ∑' n : {n : ℤ × ℤ // n ≠ 0},
              |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
                (imageFactorPlus γtop γbot l *
                    Real.exp (-‖recipVec2D Lx Ly n.1‖ *
                      |coordZ (r i) - imageZPlus H (coordZ (r j)) l|) +
                  imageFactorMinus γtop γbot l *
                    Real.exp (-‖recipVec2D Lx Ly n.1‖ *
                      |coordZ (r i) - imageZMinus H (coordZ (r j)) l|))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_mode.norm
      _ ≤ ∑' n : {n : ℤ × ℤ // n ≠ 0},
            A_l * (Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) :=
            Summable.tsum_le_tsum hmode_bd hs_mode.abs (hs_half.mul_left A_l)
      _ = S_half * A_l := by rw [tsum_mul_left]; dsimp [S_half]; ring
  calc
    (π / (Lx * Ly)) * |∑ i, ∑ j, q i * q j * _|
        ≤ (π / (Lx * Ly)) * ∑ i, ∑ j, |q i| * |q j| * (S_half * A_l) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hij_le i j) (by positivity)
    _ = ((π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 * S_half) *
          (|imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l|) *
          Real.exp (-2 * π * H * (((l - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly) := by
          dsimp [A_l]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring

/-- Absolute summability of the image-layer series `dielectricLayerEnergy` over all reflection
levels $l \ge 1$. -/
theorem summable_dielectricLayerEnergy {Lx Ly H γtop γbot : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) :
    Summable (fun k : ℕ ↦ dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1)) := by
  rw [← summable_nat_add_iff 1]
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  let q_exp : ℝ := Real.exp (-2 * π * H / max Lx Ly)
  have hq_lt : q_exp < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hmax)
  let C0 : ℝ := ((π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) * 2 *
    Real.exp (-π * H / max Lx Ly)
  have hs_geom := (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left C0
  refine Summable.of_abs (hs_geom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_)
  have hbd := abs_dielectricLayerEnergy_le (γtop := γtop) (γbot := γbot)
    hLx hLy hH hq hr_dist hr_open (l := k + 2) (by omega)
  obtain ⟨hfp, hfm⟩ := abs_imageFactor_le_one hγt hγb (k + 2)
  have hsub : ((k + 2 - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    have : k + 2 - 1 = k + 1 := by omega
    rw [this]; push_cast; ring
  have hexp_eq : Real.exp (-2 * π * H * (((k + 2 - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly) =
      Real.exp (-π * H / max Lx Ly) * q_exp ^ k := by
    rw [hsub]
    dsimp only [q_exp]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [hexp_eq] at hbd
  calc
    |dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1 + 1)|
        ≤ ((π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
            ∑' n : {n : ℤ × ℤ // n ≠ 0},
              Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) *
            2 * (Real.exp (-π * H / max Lx Ly) * q_exp ^ k) := by
          have h2 : |imageFactorPlus γtop γbot (k + 2)| +
              |imageFactorMinus γtop γbot (k + 2)| ≤ 2 := by linarith
          have hnn1 : 0 ≤ (π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖ :=
            mul_nonneg (by positivity)
              (tsum_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _))
          have hnn2 : 0 ≤ Real.exp (-π * H / max Lx Ly) * q_exp ^ k := by dsimp [q_exp]; positivity
          exact hbd.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hnn1) hnn2)
    _ = C0 * q_exp ^ k := by dsimp [C0]; ring

/-- Exact Fourier representation Eq. (3.4) (`\label{eq::33}`, `new.tex:560`) of the dielectric
electrostatic energy $U^{\mathrm{c}}$. -/
theorem coulombEnergyDielectric_eq_fourier {Lx Ly H γtop γbot : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) :
    coulombEnergyDielectric Lx Ly H γtop γbot q r =
      coulombEnergyQ2D Lx Ly q r +
        (π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            let h := recipVec2D Lx Ly n.1
            Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
              dielectricBetaSeries γtop γbot H (coordZ (r i)) (coordZ (r j)) ‖h‖ := by
  rw [coulombEnergyDielectric_def]
  congr 1
  have hr_o := (inOpenSlab_iff H r).mp hr_open
  have hlayer : ∀ k : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1) =
      (π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (imageFactorPlus γtop γbot (k + 1) *
                Real.exp (-‖h‖ * |coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)|) +
              imageFactorMinus γtop γbot (k + 1) *
                Real.exp (-‖h‖ * |coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)|)) :=
    fun k ↦ dielectricLayerEnergy_eq_fourier hLx hLy hq hr_dist hr_open (Nat.succ_le_succ k.zero_le)
  simp_rw [hlayer, tsum_mul_left]
  congr 1
  -- Swap `∑' k : ℕ` with finite `∑ i, ∑ j` and with `∑' n : {n : ℤ × ℤ // n ≠ 0}`:
  let f_ij : Fin N → Fin N → ℕ → {n : ℤ × ℤ // n ≠ 0} → ℝ := fun i j k n ↦
    let h := recipVec2D Lx Ly n.1
    Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
      (imageFactorPlus γtop γbot (k + 1) *
          Real.exp (-‖h‖ * |coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)|) +
        imageFactorMinus γtop γbot (k + 1) *
          Real.exp (-‖h‖ * |coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)|))
  have hs_prod_ij : ∀ i j, Summable (Function.uncurry (f_ij i j)) := by
    intro i j
    -- Split `k = 0` (`l = 1`, positive gap on open slab) and `k ≥ 1` (`l ≥ 2`, geometric decay):
    let δ1 : ℝ := min (imageZPlus H (coordZ (r j)) 1 - coordZ (r i))
      (coordZ (r i) - imageZMinus H (coordZ (r j)) 1)
    have hδ1 : 0 < δ1 := lt_min
      (sub_pos.mpr (lt_imageZPlus_of_openSlab (hr_o i).1 (hr_o i).2 (hr_o j).1 (hr_o j).2 le_rfl))
      (sub_pos.mpr (imageZMinus_lt_of_openSlab (hr_o i).1 (hr_o i).2 (hr_o j).1 (hr_o j).2 le_rfl))
    let β0 : ℝ := min δ1 (H / 2)
    have hβ0 : 0 < β0 := lt_min hδ1 (by positivity)
    let q_k : ℝ := Real.exp (-2 * π * (H / 2) / max Lx Ly)
    have hqk_lt : q_k < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by nlinarith [pi_pos]) (lt_max_of_lt_left hLx))
    have hs_k : Summable (fun k : ℕ ↦ (2 / q_k) * q_k ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hqk_lt).mul_left (2 / q_k)
    have hs_n := summable_exp_neg_mul_recipVec2D_div_norm hLx hLy hβ0
    have hs_dom := hs_k.mul_of_nonneg hs_n
      (fun _ ↦ by dsimp [q_k]; positivity)
      (fun _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _))
    refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun ⟨k, n⟩ ↦ ?_)
    dsimp [Function.uncurry, f_ij]
    let h := ‖recipVec2D Lx Ly n.1‖
    have hh_ge : 2 * π / max Lx Ly ≤ h := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
    have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
    have hh_pos : 0 < h := (by positivity : 0 < 2 * π / max Lx Ly).trans_le hh_ge
    obtain ⟨hfp, hfm⟩ := abs_imageFactor_le_one hγt hγb (k + 1)
    rw [abs_mul, abs_div, abs_of_pos hh_pos]
    have hc : |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h ≤ 1 / h :=
      div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh_pos.le
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hp1 : β0 ≤ |coordZ (r i) - imageZPlus H (coordZ (r j)) 1| := by
        rw [abs_sub_imageZPlus_eq hH.le (hr_o i).1.le (hr_o i).2.le (hr_o j).1.le (hr_o j).2.le
          le_rfl]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have hm1 : β0 ≤ |coordZ (r i) - imageZMinus H (coordZ (r j)) 1| := by
        rw [abs_sub_imageZMinus_eq hH.le (hr_o i).1.le (hr_o i).2.le (hr_o j).1.le (hr_o j).2.le
          le_rfl]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hsum_le : |imageFactorPlus γtop γbot 1 *
            Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) 1|) +
          imageFactorMinus γtop γbot 1 *
            Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) 1|)| ≤
          (2 / q_k * q_k ^ 0) * Real.exp (-β0 * h) := by
        have hqk1 : q_k ≤ 1 := hqk_lt.le
        have hqk_pos : 0 < q_k := Real.exp_pos _
        have h2_le : 2 ≤ 2 / q_k * q_k ^ 0 := by
          rw [pow_zero, mul_one, le_div_iff₀ hqk_pos]; linarith
        have e1 : Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) 1|) ≤
            Real.exp (-β0 * h) := Real.exp_le_exp.mpr (by nlinarith)
        have e2 : Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) 1|) ≤
            Real.exp (-β0 * h) := Real.exp_le_exp.mpr (by nlinarith)
        calc
          _ ≤ 1 * Real.exp (-β0 * h) + 1 * Real.exp (-β0 * h) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
                exact add_le_add (mul_le_mul hfp e1 (Real.exp_pos _).le zero_le_one)
                  (mul_le_mul hfm e2 (Real.exp_pos _).le zero_le_one)
          _ = 2 * Real.exp (-β0 * h) := by ring
          _ ≤ (2 / q_k * q_k ^ 0) * Real.exp (-β0 * h) :=
                mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
      calc
        |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h * _
            ≤ (1 / h) * ((2 / q_k * q_k ^ 0) * Real.exp (-β0 * h)) :=
              mul_le_mul hc hsum_le (abs_nonneg _) (by positivity)
        _ = (2 / q_k * q_k ^ 0) * (Real.exp (-β0 * h) / h) := by ring
    · have hl1 : 1 ≤ k + 1 := by omega
      have hp_ge : (k : ℝ) * H ≤ |coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)| := by
        rw [abs_sub_imageZPlus_eq hH.le (hr_o i).1.le (hr_o i).2.le (hr_o j).1.le (hr_o j).2.le hl1]
        simpa using imageZPlus_sub_ge hH.le (hr_o i).1.le (hr_o i).2.le (hr_o j).1.le
          (hr_o j).2.le hl1
      have hm_ge : (k : ℝ) * H ≤ |coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)| := by
        rw [abs_sub_imageZMinus_eq hH.le (hr_o i).1.le (hr_o i).2.le
          (hr_o j).1.le (hr_o j).2.le hl1]
        simpa using sub_imageZMinus_ge hH.le (hr_o i).1.le (hr_o i).2.le (hr_o j).1.le
          (hr_o j).2.le hl1
      have hβ_le : β0 ≤ H / 2 := min_le_right _ _
      have hexp_k : Real.exp (-h * ((k : ℝ) * H)) ≤ (q_k ^ (k - 1)) * Real.exp (-β0 * h) := by
        dsimp only [q_k]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 / 2 := by
          rw [Nat.cast_sub hk_pos]; push_cast; linarith
        have h1 : ((k - 1 : ℕ) : ℝ) * (H / 2) ≤ (k : ℝ) * H - β0 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
        have hm1 : ((k - 1 : ℕ) : ℝ) * (H / 2) * (2 * π / max Lx Ly) ≤
            ((k - 1 : ℕ) : ℝ) * (H / 2) * h :=
          mul_le_mul_of_nonneg_left hh_ge (by positivity : 0 ≤ ((k - 1 : ℕ) : ℝ) * (H / 2))
        have hm2 : ((k - 1 : ℕ) : ℝ) * (H / 2) * h ≤ ((k : ℝ) * H - β0) * h :=
          mul_le_mul_of_nonneg_right h1 hh_pos.le
        have hrw : ((k - 1 : ℕ) : ℝ) * (-2 * π * (H / 2) / max Lx Ly) =
            -(((k - 1 : ℕ) : ℝ) * (H / 2) * (2 * π / max Lx Ly)) := by ring
        have halg : -h * ((k : ℝ) * H) = -(((k : ℝ) * H - β0) * h) + -β0 * h := by ring
        linarith
      have hqk_pow : 2 * q_k ^ (k - 1) = (2 / q_k) * q_k ^ k := by
        have hqk_ne : q_k ≠ 0 := (Real.exp_pos _).ne'
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        conv_rhs => rw [hk_eq, pow_succ]
        field_simp [hqk_ne]
      have e1 : Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)|) ≤
          Real.exp (-h * ((k : ℝ) * H)) := Real.exp_le_exp.mpr (by nlinarith)
      have e2 : Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)|) ≤
          Real.exp (-h * ((k : ℝ) * H)) := Real.exp_le_exp.mpr (by nlinarith)
      have hsum_le : |imageFactorPlus γtop γbot (k + 1) *
            Real.exp (-h * |coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)|) +
          imageFactorMinus γtop γbot (k + 1) *
            Real.exp (-h * |coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)|)| ≤
          (2 / q_k * q_k ^ k) * Real.exp (-β0 * h) := by
        calc
          _ ≤ 2 * Real.exp (-h * ((k : ℝ) * H)) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
                have := add_le_add (mul_le_mul hfp e1 (Real.exp_pos _).le zero_le_one)
                  (mul_le_mul hfm e2 (Real.exp_pos _).le zero_le_one)
                linarith
          _ ≤ 2 * (q_k ^ (k - 1) * Real.exp (-β0 * h)) :=
                mul_le_mul_of_nonneg_left hexp_k two_pos.le
          _ = (2 / q_k * q_k ^ k) * Real.exp (-β0 * h) := by rw [← mul_assoc, hqk_pow]
      calc
        |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h * _
            ≤ (1 / h) * ((2 / q_k * q_k ^ k) * Real.exp (-β0 * h)) :=
              mul_le_mul hc hsum_le (abs_nonneg _) (by positivity)
        _ = (2 / q_k * q_k ^ k) * (Real.exp (-β0 * h) / h) := by ring
  have htsum_fin : ∀ {ι : Type} (s : Finset (Fin N)) (g : Fin N → ι → ℝ),
      (∀ a ∈ s, Summable (g a)) →
        Summable (fun x ↦ ∑ a ∈ s, g a x) ∧ (∑' x, ∑ a ∈ s, g a x) = ∑ a ∈ s, ∑' x, g a x := by
    intro ι s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        obtain ⟨hs_s, hs_eq⟩ := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
        have ha_s := hg a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert ha]
        exact ⟨ha_s.add hs_s, by rw [ha_s.tsum_add hs_s, hs_eq]⟩
  have hs_k_ij : ∀ i j, Summable (fun k : ℕ ↦ q i * q j * ∑' n, f_ij i j k n) :=
    fun i j ↦ (hs_prod_ij i j).prod.mul_left (q i * q j)
  rw [(htsum_fin Finset.univ (fun i k ↦ ∑ j, q i * q j * ∑' n, f_ij i j k n)
    fun i _ ↦ (htsum_fin Finset.univ (fun j k ↦ q i * q j * ∑' n, f_ij i j k n)
      fun j _ ↦ hs_k_ij i j).1).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(htsum_fin Finset.univ (fun j k ↦ q i * q j * ∑' n, f_ij i j k n)
    fun j _ ↦ hs_k_ij i j).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left]
  congr 1
  rw [← (hs_prod_ij i j).tsum_comm]
  refine tsum_congr fun n ↦ ?_
  dsimp [f_ij]
  rw [tsum_mul_left, dielectricBetaSeries_def]

/-- **Theorem 3.2** (`\label{thm::imagetrun}`, `new.tex:578--583`, sharp
symmetric form): for any truncation level $M \ge 1$, the image-series truncation error satisfies
$|U^{\mathrm{c}} - U^{\mathrm{c}}_M| \le C \cdot (|\gamma_+^{(M+1)}| + |\gamma_-^{(M+1)}|)
e^{-2\pi H (M - 1) / \max(L_x, L_y)}$. -/
theorem thm_imagetrun_dielectric_error {Lx Ly H γtop γbot : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) {M : ℕ} (hM : 1 ≤ M) :
    |coulombEnergyDielectric Lx Ly H γtop γbot q r -
        coulombEnergyDielectricTrunc Lx Ly H γtop γbot M q r| ≤
      (((π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) *
        (Real.exp (-π * H / max Lx Ly) / (1 - Real.exp (-2 * π * H / max Lx Ly)))) *
      (|imageFactorPlus γtop γbot (M + 1)| + |imageFactorMinus γtop γbot (M + 1)|) *
      Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) := by
  have hs := summable_dielectricLayerEnergy hLx hLy hH hγt hγb hq hr_dist hr_open
  have htail : coulombEnergyDielectric Lx Ly H γtop γbot q r -
      coulombEnergyDielectricTrunc Lx Ly H γtop γbot M q r =
      ∑' m : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (M + 1 + m) := by
    rw [coulombEnergyDielectric_def, coulombEnergyDielectricTrunc_def]
    have hsplit := hs.sum_add_tsum_nat_add M
    have hcongr : (∑' m : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (m + M + 1)) =
        ∑' m : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (M + 1 + m) :=
      tsum_congr fun m ↦ by congr 1; omega
    linarith
  rw [htail]
  have hs_tail : Summable (fun m : ℕ ↦
      dielectricLayerEnergy Lx Ly H γtop γbot q r (M + 1 + m)) :=
    (summable_nat_add_iff M).mpr hs |>.congr fun m ↦ by congr 1; omega
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  let q_exp : ℝ := Real.exp (-2 * π * H / max Lx Ly)
  have hq_lt : q_exp < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hmax)
  let C_pre : ℝ := (π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖
  have hC_nn : 0 ≤ C_pre := mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _))
  let G_M : ℝ := (|imageFactorPlus γtop γbot (M + 1)| + |imageFactorMinus γtop γbot (M + 1)|) *
    Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) * Real.exp (-π * H / max Lx Ly)
  have hs_geom := (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left (C_pre * G_M)
  calc
    |∑' m : ℕ, dielectricLayerEnergy Lx Ly H γtop γbot q r (M + 1 + m)|
        ≤ ∑' m : ℕ, |dielectricLayerEnergy Lx Ly H γtop γbot q r (M + 1 + m)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail.norm
    _ ≤ ∑' m : ℕ, (C_pre * G_M) * q_exp ^ m := by
          refine Summable.tsum_le_tsum (fun m ↦ ?_) hs_tail.abs hs_geom
          have hbd := abs_dielectricLayerEnergy_le (γtop := γtop) (γbot := γbot)
            hLx hLy hH hq hr_dist hr_open (l := M + 1 + m) (by omega)
          have hmon := abs_imageFactor_sum_add_le hγt hγb (M + 1) m
          have hsub : ((M + 1 + m - 1 : ℕ) : ℝ) = (M : ℝ) + (m : ℝ) := by
            have : M + 1 + m - 1 = M + m := by omega
            rw [this]; push_cast; ring
          have hexp_split :
              Real.exp (-2 * π * H * (((M + 1 + m - 1 : ℕ) : ℝ) - 1 / 2) / max Lx Ly) =
                Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) *
                  Real.exp (-π * H / max Lx Ly) * q_exp ^ m := by
            dsimp [q_exp]
            rw [hsub, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          rw [hexp_split] at hbd
          have hnn_exp : 0 ≤ Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) *
              Real.exp (-π * H / max Lx Ly) * q_exp ^ m := by dsimp [q_exp]; positivity
          calc
            |dielectricLayerEnergy Lx Ly H γtop γbot q r (M + 1 + m)|
                ≤ C_pre * (|imageFactorPlus γtop γbot (M + 1 + m)| +
                    |imageFactorMinus γtop γbot (M + 1 + m)|) *
                    (Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) *
                      Real.exp (-π * H / max Lx Ly) * q_exp ^ m) := hbd
            _ ≤ C_pre * (|imageFactorPlus γtop γbot (M + 1)| +
                    |imageFactorMinus γtop γbot (M + 1)|) *
                    (Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) *
                      Real.exp (-π * H / max Lx Ly) * q_exp ^ m) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmon hC_nn) hnn_exp
            _ = (C_pre * G_M) * q_exp ^ m := by dsimp [G_M]; ring
    _ = (C_pre * G_M) * (1 / (1 - q_exp)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt, one_div]
    _ = (C_pre * (Real.exp (-π * H / max Lx Ly) / (1 - q_exp))) *
          (|imageFactorPlus γtop γbot (M + 1)| + |imageFactorMinus γtop γbot (M + 1)|) *
          Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) := by dsimp [G_M]; ring

/-- Literal asymptotic `=O[atTop]` statement of **Theorem 3.2** (`\label{thm::imagetrun}`,
`new.tex:578--583`):
$|U^{\mathrm{c}} - U^{\mathrm{c}}_M| = \mathcal{O}\bigl(|\gamma_{\mathrm{top}}|^{\lfloor (M+1)/2
\rfloor} |\gamma_{\mathrm{bot}}|^{\lceil (M+1)/2 \rceil}
e^{-2\pi H (M - 1) / \max(L_x, L_y)}\bigr)$ as $M \to \infty$. -/
theorem thm_imagetrun_isBigO_literal {Lx Ly H γtop γbot : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) :
    (fun M : ℕ ↦
      coulombEnergyDielectric Lx Ly H γtop γbot q r -
        coulombEnergyDielectricTrunc Lx Ly H γtop γbot M q r) =O[atTop]
      (fun M : ℕ ↦
        |γtop| ^ ((M + 1) / 2) * |γbot| ^ ((M + 2) / 2) *
          Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly)) := by
  let C_base : ℝ := (((π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
      ∑' n : {n : ℤ × ℤ // n ≠ 0},
        Real.exp (-(H / 2) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) *
    (Real.exp (-π * H / max Lx Ly) / (1 - Real.exp (-2 * π * H / max Lx Ly))))
  have hC_nn : 0 ≤ C_base := by
    have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
    have hden : 0 < 1 - Real.exp (-2 * π * H / max Lx Ly) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hmax))
    dsimp [C_base]
    exact mul_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _))) (by positivity)
  let K_ratio : ℝ := if γbot = 0 then 0 else 2 + |γtop| / |γbot|
  have hfac : ∀ M : ℕ, 1 ≤ M →
      |imageFactorPlus γtop γbot (M + 1)| + |imageFactorMinus γtop γbot (M + 1)| ≤
        K_ratio * (|γtop| ^ ((M + 1) / 2) * |γbot| ^ ((M + 2) / 2)) := by
    intro M hM
    simp only [imageFactorPlus_def, imageFactorMinus_def, abs_mul, abs_pow]
    by_cases hb0 : γbot = 0
    · have hd1 : (M + 1) / 2 ≠ 0 := by omega
      have hd2 : (M + 1 + 1) / 2 ≠ 0 := by omega
      simp [K_ratio, hb0, zero_pow hd1, zero_pow hd2]
    · have hb_pos : 0 < |γbot| := abs_pos.mpr hb0
      simp only [K_ratio, hb0, ↓reduceIte]
      rcases Nat.even_or_odd' M with ⟨k, rfl | rfl⟩
      · have d1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have d2 : (2 * k + 1) / 2 = k := by omega
        rw [d1, d2, pow_succ |γtop| k, pow_succ |γbot| k]
        have hid : (2 + |γtop| / |γbot|) * (|γtop| ^ k * (|γbot| ^ k * |γbot|)) =
            2 * (|γtop| ^ k * (|γbot| ^ k * |γbot|)) +
              |γtop| ^ k * |γbot| ^ k * |γtop| := by
          field_simp [hb_pos.ne']
        have hnn : 0 ≤ |γtop| ^ k * (|γbot| ^ k * |γbot|) := by positivity
        linarith
      · have d1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
        have d2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [d1, d2]
        have hnn : 0 ≤ (|γtop| / |γbot|) * (|γtop| ^ (k + 1) * |γbot| ^ (k + 1)) := by
          positivity
        linarith
  rw [isBigO_iff]
  refine ⟨C_base * K_ratio, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have herr := thm_imagetrun_dielectric_error hLx hLy hH hγt hγb hq hr_dist hr_open hM
  calc
    |coulombEnergyDielectric Lx Ly H γtop γbot q r -
        coulombEnergyDielectricTrunc Lx Ly H γtop γbot M q r|
        ≤ C_base * (|imageFactorPlus γtop γbot (M + 1)| + |imageFactorMinus γtop γbot (M + 1)|) *
            Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) := herr
    _ ≤ C_base * (K_ratio * (|γtop| ^ ((M + 1) / 2) * |γbot| ^ ((M + 2) / 2))) *
            Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfac M hM) hC_nn)
            (Real.exp_pos _).le
    _ = (C_base * K_ratio) * (|γtop| ^ ((M + 1) / 2) * |γbot| ^ ((M + 2) / 2) *
            Real.exp (-2 * π * H * ((M : ℝ) - 1) / max Lx Ly)) := by ring

/-- Reflection-level selection criterion (`\label{eq::38}`, `new.tex:588`): for
$0 < |\gamma_{\mathrm{top}} \gamma_{\mathrm{bot}}| \le 1$, $H > 0$, $L_x, L_y > 0$, and tolerance
$\varepsilon \in (0, 1]$, the symmetric asymptotic decay factor in Theorem 3.2 is at most
$\varepsilon$ if and only if
$M \ge \frac{2\log\varepsilon - 4\pi H / \max(L_x, L_y) - \log|\gamma_{\mathrm{top}}
\gamma_{\mathrm{bot}}|}{\log|\gamma_{\mathrm{top}}\gamma_{\mathrm{bot}}| - 4\pi H / \max(L_x,
L_y)}$. -/
theorem dielectric_reflection_level_iff {Lx Ly H γtop γbot ε M : ℝ}
    (hLx : 0 < Lx) (_hLy : 0 < Ly) (hH : 0 < H)
    (hγ_pos : 0 < |γtop * γbot|) (hγ_le : |γtop * γbot| ≤ 1)
    (hε0 : 0 < ε) :
    (|γtop * γbot|) ^ ((M + 1) / 2) * Real.exp (-2 * π * H * (M - 1) / max Lx Ly) ≤ ε ↔
      (2 * Real.log ε - 4 * π * H / max Lx Ly - Real.log |γtop * γbot|) /
        (Real.log |γtop * γbot| - 4 * π * H / max Lx Ly) ≤ M := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  have hlog_np : Real.log |γtop * γbot| ≤ 0 := Real.log_nonpos hγ_pos.le hγ_le
  have hbox_pos : 0 < 4 * π * H / max Lx Ly := by positivity
  let D : ℝ := Real.log |γtop * γbot| - 4 * π * H / max Lx Ly
  have hD_neg : D < 0 := by dsimp [D]; linarith
  have hnegD_pos : 0 < -D := neg_pos.mpr hD_neg
  rw [Real.rpow_def_of_pos hγ_pos, ← Real.exp_add]
  have hexp_eps : ∀ x : ℝ, Real.exp x ≤ ε ↔ x ≤ Real.log ε := fun x ↦ by
    conv_lhs => rw [← Real.exp_log hε0]
    exact Real.exp_le_exp
  rw [hexp_eps]
  let N_num : ℝ := 2 * Real.log ε - 4 * π * H / max Lx Ly - Real.log |γtop * γbot|
  change Real.log |γtop * γbot| * ((M + 1) / 2) + -2 * π * H * (M - 1) / max Lx Ly ≤
      Real.log ε ↔ N_num / D ≤ M
  have hdiv : N_num / D = (-N_num) / (-D) := by
    field_simp [hD_neg.ne', hnegD_pos.ne']
  rw [hdiv, div_le_iff₀ hnegD_pos]
  have hlin : Real.log |γtop * γbot| * ((M + 1) / 2) + -2 * π * H * (M - 1) / max Lx Ly =
      (1 / 2) * (M * D + Real.log |γtop * γbot| + 4 * π * H / max Lx Ly) := by
    dsimp [D]
    field_simp [hmax.ne']
    ring
  rw [hlin]
  dsimp [N_num]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2405_06333

end

end
