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

public import Papers.arxiv_2405_06333.DielectricLayerDecomp

import Mathlib.Analysis.Complex.Basic

/-!
# Theorem 3.3: Dielectric Ewald3D Reformulation, Error Rates, and Vacuum-Layer Criterion

This module proves **Theorem 3.3** (`\label{thm::FourDie}`, Eqs. `\eqref{eq::UcFour}`--
`\eqref{eq::49}`), the complex-to-real conjugate symmetry of the 3D reciprocal sum, and the
vacuum-layer selection criterion Eq. (3.20) (`\label{eq::LzM}`, `new.tex:690`) from Section 3.3 of
`arXiv:2405.06333v1`.

## Main declarations

- `Papers.arxiv_2405_06333.thm_fourDie_reformulation`: **Theorem 3.3**.
- `Papers.arxiv_2405_06333.dielectric3DFourier_complex_eq`: complex sum equivalence.
- `Papers.arxiv_2405_06333.dielectric_vacuum_layer_rate_le_iff`: Eq. (3.20).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 4. Proof of Theorem 3.3 and Eq. (3.20) -/

/-- **Theorem 3.3** (`\label{thm::FourDie}`, `new.tex:630--660`, repaired with $L_z > (M + 1) H$
and absolute reflection magnitudes $|\gamma_+^{(l)}| + |\gamma_-^{(l)}|$):
for $L_x, L_y, \alpha > 0$, $H \ge 0$, any truncation level $M \in \mathbb{N}$, charge-neutral
$q$, and particle positions $r$ in $[0, H]$:
1. For every $L_z > (M + 1) H$, Eq. (3.15) holds identically:
   $U^{\mathrm{c}}_{\mathrm{Fourier}} = \frac{2\pi}{L_x L_y L_z} \sum_{\bm{k} \neq \bm{0}}
   \frac{e^{-k^2/(4\alpha^2)}}{k^2} \mathrm{Re}(\rho_{\bm{k}} \bar{\rho}_{\bm{k}}^M)
   - \frac{\alpha}{\sqrt{\pi}} \sum_i q_i^2 + U_{\mathrm{IBC}}^M + U_{\mathrm{ELC}}^M +
   U_{\mathrm{err}}^M$.
2. As $L_z \to \infty$, $|U_{\mathrm{ELC}}^M|$ and $|U_{\mathrm{err}}^M|$ satisfy the sharp
   exponential bounds of Eqs. (3.18)--(3.19) (`\label{eq::48}`--`\label{eq::49}`). -/
theorem thm_fourDie_reformulation {Lx Ly H α γtop γbot : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α) (hH : 0 ≤ H) (M : ℕ)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    (∀ Lz : ℝ, ((M : ℝ) + 1) * H < Lz →
      ewaldDielectricFourier Lx Ly H α γtop γbot M q r =
        (2 * π / (Lx * Ly * Lz)) *
          (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (structureFactor k q r *
                dielectricStructureFactorConj k H γtop γbot M q r).re) -
        (α / √π) * (∑ i, q i ^ 2) +
        dielectricIBCEnergy Lx Ly Lz H γtop γbot M q r +
        dielectricELCEnergy Lx Ly Lz H γtop γbot M q r +
        dielectricReformulationErr Lx Ly Lz H α γtop γbot M q r) ∧
    ((fun Lz : ℝ ↦ dielectricELCEnergy Lx Ly Lz H γtop γbot M q r) =O[atTop]
      (fun Lz : ℝ ↦
        Real.exp (-2 * π * (Lz - H) / max Lx Ly) +
          ∑ m ∈ Finset.range M,
            (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
              Real.exp (-2 * π * (Lz - ((m : ℝ) + 2) * H) / max Lx Ly))) ∧
    ((fun Lz : ℝ ↦ dielectricReformulationErr Lx Ly Lz H α γtop γbot M q r) =O[atTop]
      (fun Lz : ℝ ↦
        Real.exp (-α ^ 2 * (Lz - H) ^ 2) +
          ∑ m ∈ Finset.range M,
            (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
              Real.exp (-α ^ 2 * (Lz - ((m : ℝ) + 2) * H) ^ 2))) := by
  have hr_c := (inClosedSlab_iff H r).mp hr
  -- Split `dielectricELCEnergy` into `elcEnergy + ∑ m ∈ range M, layer ELC` for `Lz > (M + 1) H`:
  have helc_split : ∀ Lz : ℝ, ((M : ℝ) + 1) * H < Lz →
      dielectricELCEnergy Lx Ly Lz H γtop γbot M q r =
        elcEnergy Lx Ly Lz q r +
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
                  ∑' n : {n : ℤ × ℤ // n ≠ 0},
                    let h := recipVec2D Lx Ly n.1
                    Real.cos ⟪h, r i - imagePosPlus H (r j) (m + 1)⟫ / ‖h‖ *
                      (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                        (1 - Real.exp (‖h‖ * Lz)))) +
              imageFactorMinus γtop γbot (m + 1) *
                ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
                  ∑' n : {n : ℤ × ℤ // n ≠ 0},
                    let h := recipVec2D Lx Ly n.1
                    Real.cos ⟪h, r i - imagePosMinus H (r j) (m + 1)⟫ / ‖h‖ *
                      (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                        (1 - Real.exp (‖h‖ * Lz))))) := fun Lz hLz ↦ by
    have hinner_p : ∀ i j m (n : {n : ℤ × ℤ // n ≠ 0}),
        ⟪recipVec2D Lx Ly n.1, r i - imagePosPlus H (r j) m⟫ =
          ⟪recipVec2D Lx Ly n.1, r i - r j⟫ := fun _ _ _ _ ↦ by
      rw [inner_eq_coord, inner_eq_coord]; simp
    have hinner_m : ∀ i j m (n : {n : ℤ × ℤ // n ≠ 0}),
        ⟪recipVec2D Lx Ly n.1, r i - imagePosMinus H (r j) m⟫ =
          ⟪recipVec2D Lx Ly n.1, r i - r j⟫ := fun _ _ _ _ ↦ by
      rw [inner_eq_coord, inner_eq_coord]; simp
    simp_rw [hinner_p, hinner_m]
    rw [dielectricELCEnergy_def, elcEnergy_def]
    -- Exchange finite `∑ m ∈ range M` with `∑ i, ∑ j` and summable `∑' n ≠ 0`:
    have hs0 : ∀ i j, Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
          (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz)))) :=
      fun i j ↦ summable_elc_modes hLx hLy
        ((abs_coordZ_sub_le hr i j).trans_lt (by nlinarith)) (r i - r j)
    have hsp : ∀ i j m, m ∈ Finset.range M → Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
          (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
            (1 - Real.exp (‖h‖ * Lz)))) := fun i j m hm ↦ by
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hz_le : |coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1)| ≤
          (((m + 1 : ℕ) : ℝ) + 1) * H := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          abs_sub_imageZPlus_le (l := m + 1) hH (hr_c i).1 (hr_c i).2 (hr_c j).1 (hr_c j).2
            (by omega)
      have hm_le : (((m + 1 : ℕ) : ℝ) + 1) * H ≤ ((M : ℝ) + 1) * H := by
        have : (((m + 1 : ℕ) : ℝ) + 1) ≤ (M : ℝ) + 1 := by
          exact_mod_cast (by omega : m + 2 ≤ M + 1)
        exact mul_le_mul_of_nonneg_right this hH
      exact summable_elc_modes hLx hLy (hz_le.trans_lt (hm_le.trans_lt hLz)) (r i - r j)
    have hsm : ∀ i j m, m ∈ Finset.range M → Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
          (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
            (1 - Real.exp (‖h‖ * Lz)))) := fun i j m hm ↦ by
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hz_le : |coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1)| ≤
          (((m + 1 : ℕ) : ℝ) + 1) * H := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          abs_sub_imageZMinus_le (l := m + 1) hH (hr_c i).1 (hr_c i).2 (hr_c j).1 (hr_c j).2
            (by omega)
      have hm_le : (((m + 1 : ℕ) : ℝ) + 1) * H ≤ ((M : ℝ) + 1) * H := by
        have : (((m + 1 : ℕ) : ℝ) + 1) ≤ (M : ℝ) + 1 := by
          exact_mod_cast (by omega : m + 2 ≤ M + 1)
        exact mul_le_mul_of_nonneg_right this hH
      exact summable_elc_modes hLx hLy (hz_le.trans_lt (hm_le.trans_lt hLz)) (r i - r j)
    have hpair_eq : ∀ i j : Fin N,
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            ((Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) +
                dielectricELCKernelG H γtop γbot M (coordZ (r i)) (coordZ (r j)) ‖h‖) /
              (1 - Real.exp (‖h‖ * Lz)))) =
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz)))) +
        ∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))) +
            imageFactorMinus γtop γbot (m + 1) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz))))) := fun i j ↦ by
      have hs_fin : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                (let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))) +
              imageFactorMinus γtop γbot (m + 1) *
                (let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))))) :=
        (summable_and_tsum_finset_sum _ fun m hm ↦
          ((hsp i j m hm).mul_left _).add ((hsm i j m hm).mul_left _)).1
      have htsum_sum : (∑' n : {n : ℤ × ℤ // n ≠ 0},
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                (let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))) +
              imageFactorMinus γtop γbot (m + 1) *
                (let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))))) =
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                (∑' n : {n : ℤ × ℤ // n ≠ 0},
                  let h := recipVec2D Lx Ly n.1
                  Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                    (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                      (1 - Real.exp (‖h‖ * Lz)))) +
              imageFactorMinus γtop γbot (m + 1) *
                (∑' n : {n : ℤ × ℤ // n ≠ 0},
                  let h := recipVec2D Lx Ly n.1
                  Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                    (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                      (1 - Real.exp (‖h‖ * Lz))))) := by
        rw [(summable_and_tsum_finset_sum _ fun m hm ↦
          ((hsp i j m hm).mul_left _).add ((hsm i j m hm).mul_left _)).2]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [((hsp i j m hm).mul_left _).tsum_add ((hsm i j m hm).mul_left _),
          tsum_mul_left, tsum_mul_left]
      rw [← htsum_sum, ← (hs0 i j).tsum_add hs_fin]
      refine tsum_congr fun n ↦ ?_
      dsimp only
      rw [dielectricELCKernelG_def, add_div, Finset.sum_div, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hpair_eq, mul_add]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
    congr 1
    have hcomm_ijm : (∑ i, ∑ j, q i * q j * ∑ m ∈ Finset.range M,
        (imageFactorPlus γtop γbot (m + 1) *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              let h := recipVec2D Lx Ly n.1
              Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                  (1 - Real.exp (‖h‖ * Lz)))) +
          imageFactorMinus γtop γbot (m + 1) *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              let h := recipVec2D Lx Ly n.1
              Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                  (1 - Real.exp (‖h‖ * Lz)))))) =
        ∑ m ∈ Finset.range M, ∑ i, ∑ j, q i * q j *
          (imageFactorPlus γtop γbot (m + 1) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))) +
            imageFactorMinus γtop γbot (m + 1) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz))))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [hcomm_ijm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [mul_add]
    simp_rw [Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact decomposition Eq. (3.15):
    intro Lz hLz
    have hHLz : H < Lz := by nlinarith
    have hLz_pos : 0 < Lz := hH.trans_lt hHLz
    have h0 := ewald2DFourier_eq_ewald3D_add_corrections hLx hLy hα hHLz q hr
    -- Layerwise decompositions from `crossEwald2DFourier_decomp`:
    have hp_m : ∀ m ∈ Finset.range M,
        crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (m + 1)) =
          (2 * π / (Lx * Ly * Lz)) *
            (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
              let k := recipVec3D Lx Ly Lz n.1
              Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                (structureFactor k q r *
                  starRingEnd ℂ (structureFactor k q (fun j ↦ imagePosPlus H (r j) (m + 1)))).re) +
          (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
            (∑ j, q j * imageZPlus H (coordZ (r j)) (m + 1)) +
          (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              let h := recipVec2D Lx Ly n.1
              Real.cos ⟪h, r i - imagePosPlus H (r j) (m + 1)⟫ / ‖h‖ *
                (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                  (1 - Real.exp (‖h‖ * Lz)))) +
          crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosPlus H (r j) (m + 1)) := by
      intro m hm
      have hm_lt : m < M := Finset.mem_range.mp hm
      let B_m : ℝ := (((m + 1 : ℕ) : ℝ) + 1) * H
      have hBm_nn : 0 ≤ B_m := by dsimp [B_m]; positivity
      have hBm_Lz : B_m < Lz := by
        have hle : (((m + 1 : ℕ) : ℝ) + 1) ≤ (M : ℝ) + 1 := by
          exact_mod_cast (by omega : m + 2 ≤ M + 1)
        exact (mul_le_mul_of_nonneg_right hle hH).trans_lt hLz
      have hd := (crossEwald2DFourier_decomp (z₀ := 0) (B := B_m) hLx hLy hα hBm_nn hBm_Lz hq
        (r := r) (r' := fun j ↦ imagePosPlus H (r j) (m + 1))
        (fun i ↦ ⟨(hr_c i).1, by dsimp [B_m]; nlinarith [(hr_c i).2]⟩)
        (fun j ↦ by
          rw [zero_add, coordZ_imagePosPlus]
          exact imageZPlus_in_interval hH (hr_c j).1 (hr_c j).2 (by omega))).1
      simpa only [coordZ_imagePosPlus] using hd
    have hm_m : ∀ m ∈ Finset.range M,
        crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (m + 1)) =
          (2 * π / (Lx * Ly * Lz)) *
            (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
              let k := recipVec3D Lx Ly Lz n.1
              Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                (structureFactor k q r *
                  starRingEnd ℂ (structureFactor k q (fun j ↦ imagePosMinus H (r j) (m + 1)))).re) +
          (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
            (∑ j, q j * imageZMinus H (coordZ (r j)) (m + 1)) +
          (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              let h := recipVec2D Lx Ly n.1
              Real.cos ⟪h, r i - imagePosMinus H (r j) (m + 1)⟫ / ‖h‖ *
                (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                  (1 - Real.exp (‖h‖ * Lz)))) +
          crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosMinus H (r j) (m + 1)) := by
      intro m hm
      have hm_lt : m < M := Finset.mem_range.mp hm
      let z₀ : ℝ := -((m + 1 : ℕ) : ℝ) * H
      let B_m : ℝ := (((m + 1 : ℕ) : ℝ) + 1) * H
      have hz0B : z₀ + B_m = H := by dsimp [z₀, B_m]; ring
      have hBm_nn : 0 ≤ B_m := by dsimp [B_m]; positivity
      have hBm_Lz : B_m < Lz := by
        have hle : (((m + 1 : ℕ) : ℝ) + 1) ≤ (M : ℝ) + 1 := by
          exact_mod_cast (by omega : m + 2 ≤ M + 1)
        exact (mul_le_mul_of_nonneg_right hle hH).trans_lt hLz
      have hd := (crossEwald2DFourier_decomp (z₀ := z₀) (B := B_m) hLx hLy hα hBm_nn hBm_Lz hq
        (r := r) (r' := fun j ↦ imagePosMinus H (r j) (m + 1))
        (fun i ↦ ⟨by dsimp [z₀]; nlinarith [(hr_c i).1], by rw [hz0B]; exact (hr_c i).2⟩)
        (fun j ↦ by
          rw [hz0B, coordZ_imagePosMinus]
          exact imageZMinus_in_interval hH (hr_c j).1 (hr_c j).2 (by omega))).1
      simpa only [coordZ_imagePosMinus] using hd
    -- Combine 3D reciprocal sums:
    have hs_cross_3d : ∀ (r' : Fin N → EuclideanSpace ℝ (Fin 3)),
        Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            (structureFactor k q r * starRingEnd ℂ (structureFactor k q r')).re) := fun r' ↦ by
      have hs_dom := (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz_pos
        (show 0 < 1 / (4 * α ^ 2) by positivity)).mul_left ((∑ i, |q i|) ^ 2)
      refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
      let k := recipVec3D Lx Ly Lz n.1
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2)]
      have hre_le : |(structureFactor k q r * starRingEnd ℂ (structureFactor k q r')).re| ≤
          (∑ i, |q i|) ^ 2 := by
        calc
          |(structureFactor k q r * starRingEnd ℂ (structureFactor k q r')).re|
              ≤ ‖structureFactor k q r * starRingEnd ℂ (structureFactor k q r')‖ :=
                Complex.abs_re_le_norm _
          _ = ‖structureFactor k q r‖ * ‖structureFactor k q r'‖ := by
                rw [norm_mul, RCLike.norm_conj]
          _ ≤ (∑ i, |q i|) * (∑ i, |q i|) :=
                mul_le_mul (norm_structureFactor_le k q r) (norm_structureFactor_le k q r')
                  (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          _ = (∑ i, |q i|) ^ 2 := (sq _).symm
      have he : -‖k‖ ^ 2 / (4 * α ^ 2) = -(1 / (4 * α ^ 2)) * ‖k‖ ^ 2 := by ring
      rw [he]
      calc
        Real.exp (-(1 / (4 * α ^ 2)) * ‖k‖ ^ 2) / ‖k‖ ^ 2 * _
            ≤ Real.exp (-(1 / (4 * α ^ 2)) * ‖k‖ ^ 2) / ‖k‖ ^ 2 * (∑ i, |q i|) ^ 2 :=
              mul_le_mul_of_nonneg_left hre_le (by positivity)
        _ = (∑ i, |q i|) ^ 2 * (Real.exp (-(1 / (4 * α ^ 2)) * ‖k‖ ^ 2) / ‖k‖ ^ 2) :=
              mul_comm _ _
    have h3d_tot :
        ewald3DFourier Lx Ly Lz α q r +
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                ((2 * π / (Lx * Ly * Lz)) *
                  ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
                    let k := recipVec3D Lx Ly Lz n.1
                    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                      (structureFactor k q r *
                        starRingEnd ℂ (structureFactor k q
                          (fun j ↦ imagePosPlus H (r j) (m + 1)))).re) +
              imageFactorMinus γtop γbot (m + 1) *
                ((2 * π / (Lx * Ly * Lz)) *
                  ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
                    let k := recipVec3D Lx Ly Lz n.1
                    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                      (structureFactor k q r *
                        starRingEnd ℂ (structureFactor k q
                          (fun j ↦ imagePosMinus H (r j) (m + 1)))).re)) =
        (2 * π / (Lx * Ly * Lz)) *
          (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (structureFactor k q r *
                dielectricStructureFactorConj k H γtop γbot M q r).re) -
          (α / √π) * ∑ i, q i ^ 2 := by
      rw [ewald3DFourier_def]
      have hs0_3d : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) := by
        refine (hs_cross_3d r).congr fun n ↦ ?_
        dsimp only
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hs_m_sum : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                (let k := recipVec3D Lx Ly Lz n.1
                Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                  (structureFactor k q r *
                    starRingEnd ℂ (structureFactor k q
                      (fun j ↦ imagePosPlus H (r j) (m + 1)))).re) +
              imageFactorMinus γtop γbot (m + 1) *
                (let k := recipVec3D Lx Ly Lz n.1
                Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                  (structureFactor k q r *
                    starRingEnd ℂ (structureFactor k q
                      (fun j ↦ imagePosMinus H (r j) (m + 1)))).re))) :=
        (summable_and_tsum_finset_sum _ fun m _ ↦
          ((hs_cross_3d _).mul_left _).add ((hs_cross_3d _).mul_left _)).1
      have htsum_m : (∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly * Lz)) *
                ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
                  let k := recipVec3D Lx Ly Lz n.1
                  Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                    (structureFactor k q r *
                      starRingEnd ℂ (structureFactor k q
                        (fun j ↦ imagePosPlus H (r j) (m + 1)))).re) +
            imageFactorMinus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly * Lz)) *
                ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
                  let k := recipVec3D Lx Ly Lz n.1
                  Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                    (structureFactor k q r *
                      starRingEnd ℂ (structureFactor k q
                        (fun j ↦ imagePosMinus H (r j) (m + 1)))).re))) =
          (2 * π / (Lx * Ly * Lz)) *
            ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
              ∑ m ∈ Finset.range M,
                (imageFactorPlus γtop γbot (m + 1) *
                    (let k := recipVec3D Lx Ly Lz n.1
                    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                      (structureFactor k q r *
                        starRingEnd ℂ (structureFactor k q
                          (fun j ↦ imagePosPlus H (r j) (m + 1)))).re) +
                  imageFactorMinus γtop γbot (m + 1) *
                    (let k := recipVec3D Lx Ly Lz n.1
                    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                      (structureFactor k q r *
                        starRingEnd ℂ (structureFactor k q
                          (fun j ↦ imagePosMinus H (r j) (m + 1)))).re)) := by
        rw [(summable_and_tsum_finset_sum _ fun m _ ↦
          ((hs_cross_3d _).mul_left _).add ((hs_cross_3d _).mul_left _)).2,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [((hs_cross_3d _).mul_left _).tsum_add ((hs_cross_3d _).mul_left _),
          tsum_mul_left, tsum_mul_left]
        ring
      rw [htsum_m, sub_add_eq_add_sub, ← mul_add, ← hs0_3d.tsum_add hs_m_sum]
      congr 2
      refine tsum_congr fun n ↦ ?_
      dsimp only
      rw [dielectricStructureFactorConj_def, dielectricStructureFactor_eq_layers,
        map_add, map_sum, mul_add, Complex.add_re, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_add, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [map_add, map_mul, Complex.conj_ofReal, mul_add, Complex.add_re]
      have r1 : (structureFactor (recipVec3D Lx Ly Lz n.1) q r *
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            starRingEnd ℂ (structureFactor (recipVec3D Lx Ly Lz n.1) q
              (fun j ↦ imagePosPlus H (r j) (m + 1))))).re =
          imageFactorPlus γtop γbot (m + 1) *
            (structureFactor (recipVec3D Lx Ly Lz n.1) q r *
              starRingEnd ℂ (structureFactor (recipVec3D Lx Ly Lz n.1) q
                (fun j ↦ imagePosPlus H (r j) (m + 1)))).re := by
        rw [← mul_assoc, mul_comm (structureFactor _ _ _) (imageFactorPlus _ _ _ : ℂ), mul_assoc,
          Complex.re_ofReal_mul]
      have r2 : (structureFactor (recipVec3D Lx Ly Lz n.1) q r *
          ((imageFactorMinus γtop γbot (m + 1) : ℂ) *
            starRingEnd ℂ (structureFactor (recipVec3D Lx Ly Lz n.1) q
              (fun j ↦ imagePosMinus H (r j) (m + 1))))).re =
          imageFactorMinus γtop γbot (m + 1) *
            (structureFactor (recipVec3D Lx Ly Lz n.1) q r *
              starRingEnd ℂ (structureFactor (recipVec3D Lx Ly Lz n.1) q
                (fun j ↦ imagePosMinus H (r j) (m + 1)))).re := by
        rw [← mul_assoc, mul_comm (structureFactor _ _ _) (imageFactorMinus _ _ _ : ℂ), mul_assoc,
          Complex.re_ofReal_mul]
      rw [r1, r2]; ring
    -- Combine IBC terms:
    have hibc_tot :
        ibcEnergy Lx Ly Lz q r +
          ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) *
                ((2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
                  (∑ j, q j * imageZPlus H (coordZ (r j)) (m + 1))) +
              imageFactorMinus γtop γbot (m + 1) *
                ((2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
                  (∑ j, q j * imageZMinus H (coordZ (r j)) (m + 1)))) =
        dielectricIBCEnergy Lx Ly Lz H γtop γbot M q r := by
      rw [ibcEnergy_def, dielectricIBCEnergy_def]
      let D0 := ∑ i, q i * coordZ (r i)
      have hsplit_j : (∑ j, q j *
          (coordZ (r j) +
            ∑ m ∈ Finset.range M,
              (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
                imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1)))) =
          D0 + ∑ m ∈ Finset.range M,
            (imageFactorPlus γtop γbot (m + 1) * (∑ j, q j * imageZPlus H (coordZ (r j)) (m + 1)) +
              imageFactorMinus γtop γbot (m + 1) *
                (∑ j, q j * imageZMinus H (coordZ (r j)) (m + 1))) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
      change (2 * π / (Lx * Ly * Lz)) * D0 ^ 2 + _ = (2 * π / (Lx * Ly * Lz)) * D0 * _
      rw [hsplit_j, mul_add, sq, ← mul_assoc]
      congr 1
      rw [Finset.mul_sum (Finset.range M)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [D0]
      ring
    -- Sum everything up!
    rw [ewaldDielectricFourier_def, h0]
    have hsum_layers :
        (∑ k ∈ Finset.range M,
          (imageFactorPlus γtop γbot (k + 1) *
              crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
            imageFactorMinus γtop γbot (k + 1) *
              crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1)))) =
        (∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly * Lz)) *
                ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
                  let k := recipVec3D Lx Ly Lz n.1
                  Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                    (structureFactor k q r *
                      starRingEnd ℂ (structureFactor k q
                        (fun j ↦ imagePosPlus H (r j) (m + 1)))).re) +
            imageFactorMinus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly * Lz)) *
                ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
                  let k := recipVec3D Lx Ly Lz n.1
                  Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
                    (structureFactor k q r *
                      starRingEnd ℂ (structureFactor k q
                        (fun j ↦ imagePosMinus H (r j) (m + 1)))).re))) +
        (∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
                (∑ j, q j * imageZPlus H (coordZ (r j)) (m + 1))) +
            imageFactorMinus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
                (∑ j, q j * imageZMinus H (coordZ (r j)) (m + 1))))) +
        (∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
                ∑' n : {n : ℤ × ℤ // n ≠ 0},
                  let h := recipVec2D Lx Ly n.1
                  Real.cos ⟪h, r i - imagePosPlus H (r j) (m + 1)⟫ / ‖h‖ *
                    (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                      (1 - Real.exp (‖h‖ * Lz)))) +
            imageFactorMinus γtop γbot (m + 1) *
              ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
                ∑' n : {n : ℤ × ℤ // n ≠ 0},
                  let h := recipVec2D Lx Ly n.1
                  Real.cos ⟪h, r i - imagePosMinus H (r j) (m + 1)⟫ / ‖h‖ *
                    (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                      (1 - Real.exp (‖h‖ * Lz)))))) +
        (∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosPlus H (r j) (m + 1)) +
            imageFactorMinus γtop γbot (m + 1) *
              crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosMinus H (r j) (m + 1)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hp_m m hm, hm_m m hm]
      ring
    rw [hsum_layers, helc_split Lz hLz, dielectricReformulationErr_def]
    linarith [h3d_tot, hibc_tot]
  · -- Part 2: ELC asymptotic decay rate Eq. (3.18):
    let C0 : ℝ := (2 * π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
      (Real.exp (2 * π / max Lx Ly) / (1 - Real.exp (-(2 * π / max Lx Ly)))) *
      ∑' n : {n : ℤ × ℤ // n ≠ 0},
        Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖
    have hC0_nn : 0 ≤ C0 := by
      have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
      have hd : 0 < 1 - Real.exp (-(2 * π / max Lx Ly)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
      dsimp [C0]
      exact mul_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rw [isBigO_iff]
    refine ⟨2 * C0, ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (((M : ℝ) + 1) * H + 1))] with Lz hLz
    have hLz1 : 1 ≤ Lz := (le_max_left _ _).trans hLz
    have hLzMH1 : ((M : ℝ) + 1) * H + 1 ≤ Lz := (le_max_right _ _).trans hLz
    have hLzMH : ((M : ℝ) + 1) * H < Lz := by linarith
    have hrhs_nn : 0 ≤ Real.exp (-2 * π * (Lz - H) / max Lx Ly) +
        ∑ m ∈ Finset.range M,
          (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
            Real.exp (-2 * π * (Lz - ((m : ℝ) + 2) * H) / max Lx Ly) :=
      add_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, helc_split Lz hLzMH]
    have b0 := abs_elcEnergy_le hLx hLy hLz1 (by nlinarith) q hr
    have bm : ∀ m ∈ Finset.range M,
        |imageFactorPlus γtop γbot (m + 1) *
            ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - imagePosPlus H (r j) (m + 1)⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz)))) +
          imageFactorMinus γtop γbot (m + 1) *
            ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - imagePosMinus H (r j) (m + 1)⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz))))| ≤
        (2 * C0) *
          ((|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
            Real.exp (-2 * π * (Lz - ((m : ℝ) + 2) * H) / max Lx Ly)) := by
      intro m hm
      have hm_lt : m < M := Finset.mem_range.mp hm
      let B_m : ℝ := ((m : ℝ) + 2) * H
      have hBm_eq : (((m + 1 : ℕ) : ℝ) + 1) * H = B_m := by dsimp [B_m]; push_cast; ring
      have hBm_nn : 0 ≤ B_m := by dsimp [B_m]; positivity
      have hBm_1 : B_m + 1 ≤ Lz := by
        have hle : ((m : ℝ) + 2) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ M + 1)
        nlinarith [mul_le_mul_of_nonneg_right hle hH]
      have bp := (crossEwald2DFourier_decomp (z₀ := 0) (B := B_m) hLx hLy hα hBm_nn (by linarith) hq
        (r := r) (r' := fun j ↦ imagePosPlus H (r j) (m + 1))
        (fun i ↦ ⟨(hr_c i).1, by dsimp [B_m]; nlinarith [(hr_c i).2]⟩)
        (fun j ↦ by
          rw [zero_add, coordZ_imagePosPlus, ← hBm_eq]
          exact imageZPlus_in_interval hH (hr_c j).1 (hr_c j).2 (by omega))).2.1 hLz1 hBm_1
      let z₀ : ℝ := -((m + 1 : ℕ) : ℝ) * H
      have hz0B : z₀ + B_m = H := by dsimp [z₀, B_m]; push_cast; ring
      have bm' := (crossEwald2DFourier_decomp (z₀ := z₀) (B := B_m) hLx hLy hα hBm_nn
        (by linarith) hq (r := r) (r' := fun j ↦ imagePosMinus H (r j) (m + 1))
        (fun i ↦ ⟨by dsimp [z₀]; nlinarith [(hr_c i).1], by rw [hz0B]; exact (hr_c i).2⟩)
        (fun j ↦ by
          rw [hz0B, coordZ_imagePosMinus]
          exact imageZMinus_in_interval hH (hr_c j).1 (hr_c j).2 (by omega))).2.1 hLz1 hBm_1
      simp only [coordZ_imagePosPlus] at bp
      simp only [coordZ_imagePosMinus] at bm'
      have bp_mul : |imageFactorPlus γtop γbot (m + 1) *
            ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - imagePosPlus H (r j) (m + 1)⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZPlus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz))))| ≤
          |imageFactorPlus γtop γbot (m + 1)| *
            (2 * (C0 * Real.exp (-2 * π * (Lz - B_m) / max Lx Ly))) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left bp (abs_nonneg _)
      have bm_mul : |imageFactorMinus γtop γbot (m + 1) *
            ((2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                let h := recipVec2D Lx Ly n.1
                Real.cos ⟪h, r i - imagePosMinus H (r j) (m + 1)⟫ / ‖h‖ *
                  (Real.cosh (‖h‖ * (coordZ (r i) - imageZMinus H (coordZ (r j)) (m + 1))) /
                    (1 - Real.exp (‖h‖ * Lz))))| ≤
          |imageFactorMinus γtop γbot (m + 1)| *
            (2 * (C0 * Real.exp (-2 * π * (Lz - B_m) / max Lx Ly))) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left bm' (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      linarith [bp_mul, bm_mul]
    have h0_le : |elcEnergy Lx Ly Lz q r| ≤
        (2 * C0) * Real.exp (-2 * π * (Lz - H) / max Lx Ly) := by
      have : C0 * Real.exp (-2 * π * (Lz - H) / max Lx Ly) ≤
          (2 * C0) * Real.exp (-2 * π * (Lz - H) / max Lx Ly) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      exact b0.trans this
    calc
      |elcEnergy Lx Ly Lz q r + ∑ m ∈ Finset.range M, _|
          ≤ |elcEnergy Lx Ly Lz q r| + ∑ m ∈ Finset.range M, |_| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (2 * C0) * Real.exp (-2 * π * (Lz - H) / max Lx Ly) +
            ∑ m ∈ Finset.range M,
              (2 * C0) * ((|imageFactorPlus γtop γbot (m + 1)| +
                |imageFactorMinus γtop γbot (m + 1)|) *
                Real.exp (-2 * π * (Lz - ((m : ℝ) + 2) * H) / max Lx Ly)) :=
            add_le_add h0_le (Finset.sum_le_sum bm)
      _ = (2 * C0) * _ := by rw [← Finset.mul_sum, ← mul_add]
  · -- Part 3: Quadrature remainder asymptotic decay rate Eq. (3.19):
    let C_err : ℝ := (1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
      (8 * α * π * (Real.exp 1 + 1) *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) +
        16 * π)
    have hCerr_nn : 0 ≤ C_err := by
      dsimp [C_err]
      refine mul_nonneg (by positivity) (add_nonneg ?_ (by positivity))
      exact mul_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _))
    rw [isBigO_iff]
    refine ⟨2 * C_err, ?_⟩
    filter_upwards [eventually_ge_atTop (((M : ℝ) + 1) * H + 1 / α)] with Lz hLz
    have hDLz_M : 1 ≤ α * (Lz - ((M : ℝ) + 1) * H) := by
      have : 1 / α ≤ Lz - ((M : ℝ) + 1) * H := by linarith
      have hm := mul_le_mul_of_nonneg_left this hα.le
      rwa [mul_one_div_cancel hα.ne'] at hm
    have hDLz0 : 1 ≤ α * (Lz - H) := by
      have : H ≤ ((M : ℝ) + 1) * H := by nlinarith
      nlinarith
    have hrhs_nn : 0 ≤ Real.exp (-α ^ 2 * (Lz - H) ^ 2) +
        ∑ m ∈ Finset.range M,
          (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
            Real.exp (-α ^ 2 * (Lz - ((m : ℝ) + 2) * H) ^ 2) :=
      add_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, dielectricReformulationErr_def]
    have b0 := abs_ewaldReformulationErr_le hLx hLy hα hH hDLz0 hq hr
    have h0_le : |ewaldReformulationErr Lx Ly Lz α q r| ≤
        (2 * C_err) * Real.exp (-α ^ 2 * (Lz - H) ^ 2) :=
      b0.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    have bm : ∀ m ∈ Finset.range M,
        |imageFactorPlus γtop γbot (m + 1) *
            crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosPlus H (r j) (m + 1)) +
          imageFactorMinus γtop γbot (m + 1) *
            crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosMinus H (r j) (m + 1))| ≤
        (2 * C_err) *
          ((|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
            Real.exp (-α ^ 2 * (Lz - ((m : ℝ) + 2) * H) ^ 2)) := by
      intro m hm
      have hm_lt : m < M := Finset.mem_range.mp hm
      let B_m : ℝ := ((m : ℝ) + 2) * H
      have hBm_eq : (((m + 1 : ℕ) : ℝ) + 1) * H = B_m := by dsimp [B_m]; push_cast; ring
      have hBm_nn : 0 ≤ B_m := by dsimp [B_m]; positivity
      have hBm_le : B_m ≤ ((M : ℝ) + 1) * H := by
        have hle : ((m : ℝ) + 2) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ M + 1)
        exact mul_le_mul_of_nonneg_right hle hH
      have hDLz_m : 1 ≤ α * (Lz - B_m) := by nlinarith
      have hBm_lt : B_m < Lz := by
        have : 0 < Lz - B_m := pos_of_mul_pos_right (zero_lt_one.trans_le hDLz_m) hα.le
        linarith
      have bp := (crossEwald2DFourier_decomp (z₀ := 0) (B := B_m) hLx hLy hα hBm_nn hBm_lt hq
        (r := r) (r' := fun j ↦ imagePosPlus H (r j) (m + 1))
        (fun i ↦ ⟨(hr_c i).1, by dsimp [B_m]; nlinarith [(hr_c i).2]⟩)
        (fun j ↦ by
          rw [zero_add, coordZ_imagePosPlus, ← hBm_eq]
          exact imageZPlus_in_interval hH (hr_c j).1 (hr_c j).2 (by omega))).2.2 hDLz_m
      let z₀ : ℝ := -((m + 1 : ℕ) : ℝ) * H
      have hz0B : z₀ + B_m = H := by dsimp [z₀, B_m]; push_cast; ring
      have bm' := (crossEwald2DFourier_decomp (z₀ := z₀) (B := B_m) hLx hLy hα hBm_nn hBm_lt hq
        (r := r) (r' := fun j ↦ imagePosMinus H (r j) (m + 1))
        (fun i ↦ ⟨by dsimp [z₀]; nlinarith [(hr_c i).1], by rw [hz0B]; exact (hr_c i).2⟩)
        (fun j ↦ by
          rw [hz0B, coordZ_imagePosMinus]
          exact imageZMinus_in_interval hH (hr_c j).1 (hr_c j).2 (by omega))).2.2 hDLz_m
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        |imageFactorPlus γtop γbot (m + 1)| * _ + |imageFactorMinus γtop γbot (m + 1)| * _
            ≤ |imageFactorPlus γtop γbot (m + 1)| *
                (2 * (C_err * Real.exp (-α ^ 2 * (Lz - B_m) ^ 2))) +
              |imageFactorMinus γtop γbot (m + 1)| *
                (2 * (C_err * Real.exp (-α ^ 2 * (Lz - B_m) ^ 2))) :=
              add_le_add (mul_le_mul_of_nonneg_left bp (abs_nonneg _))
                (mul_le_mul_of_nonneg_left bm' (abs_nonneg _))
        _ = (2 * C_err) *
              ((|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) *
                Real.exp (-α ^ 2 * (Lz - B_m) ^ 2)) := by ring
    calc
      |ewaldReformulationErr Lx Ly Lz α q r + ∑ m ∈ Finset.range M, _|
          ≤ |ewaldReformulationErr Lx Ly Lz α q r| + ∑ m ∈ Finset.range M, |_| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (2 * C_err) * Real.exp (-α ^ 2 * (Lz - H) ^ 2) +
            ∑ m ∈ Finset.range M,
              (2 * C_err) * ((|imageFactorPlus γtop γbot (m + 1)| +
                |imageFactorMinus γtop γbot (m + 1)|) *
                Real.exp (-α ^ 2 * (Lz - ((m : ℝ) + 2) * H) ^ 2)) :=
            add_le_add h0_le (Finset.sum_le_sum bm)
      _ = (2 * C_err) * _ := by rw [← Finset.mul_sum, ← mul_add]

/-- By $\bm{k} \mapsto -\bm{k}$ conjugate symmetry, the complex 3D reciprocal series
$\sum_{\bm{k} \neq \bm{0}} \frac{e^{-k^2/(4\alpha^2)}}{k^2} \rho_{\bm{k}} \bar{\rho}_{\bm{k}}^M$
in Eq. (3.15) (`\label{eq::UcFour}`, `new.tex:633`) is real-valued and equals the `.re` series. -/
theorem dielectric3DFourier_complex_eq {Lx Ly Lz H α γtop γbot : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hα : 0 < α) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      ((Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 : ℝ) : ℂ) *
        (structureFactor k q r * dielectricStructureFactorConj k H γtop γbot M q r)) =
    ((∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        (structureFactor k q r * dielectricStructureFactorConj k H γtop γbot M q r).re : ℝ) :
      ℂ) := by
  let B_conj : ℝ := (∑ j, |q j|) *
    (1 + ∑ m ∈ Finset.range M, (|imageFactorPlus γtop γbot (m + 1)| +
      |imageFactorMinus γtop γbot (m + 1)|))
  have hs_dom := (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz
    (show 0 < 1 / (4 * α ^ 2) by positivity)).mul_left ((∑ i, |q i|) * B_conj)
  have hnorm_bd : ∀ k, ‖structureFactor k q r *
      dielectricStructureFactorConj k H γtop γbot M q r‖ ≤ (∑ i, |q i|) * B_conj := fun k ↦ by
    rw [norm_mul, dielectricStructureFactorConj_def, RCLike.norm_conj,
      dielectricStructureFactor_eq_layers]
    refine mul_le_mul (norm_structureFactor_le k q r) ?_ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_structureFactor_le k q r
    have h2 : ‖∑ m ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            structureFactor k q (fun j ↦ imagePosPlus H (r j) (m + 1)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            structureFactor k q (fun j ↦ imagePosMinus H (r j) (m + 1)))‖ ≤
        (∑ j, |q j|) * ∑ m ∈ Finset.range M,
          (|imageFactorPlus γtop γbot (m + 1)| + |imageFactorMinus γtop γbot (m + 1)|) := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_add]
      have b1 := mul_le_mul_of_nonneg_left
        (norm_structureFactor_le k q (fun j ↦ imagePosPlus H (r j) (m + 1)))
        (abs_nonneg (imageFactorPlus γtop γbot (m + 1)))
      have b2 := mul_le_mul_of_nonneg_left
        (norm_structureFactor_le k q (fun j ↦ imagePosMinus H (r j) (m + 1)))
        (abs_nonneg (imageFactorMinus γtop γbot (m + 1)))
      linarith
    dsimp [B_conj]
    linarith
  let f_re : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
    let k := recipVec3D Lx Ly Lz n.1
    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
      (structureFactor k q r * dielectricStructureFactorConj k H γtop γbot M q r).re
  let f_im : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
    let k := recipVec3D Lx Ly Lz n.1
    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
      (structureFactor k q r * dielectricStructureFactorConj k H γtop γbot M q r).im
  have hs_re : Summable f_re := by
    refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    dsimp [f_re]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have he : -‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2) =
        -(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 := by ring
    rw [he, mul_comm ((∑ i, |q i|) * B_conj)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hnorm_bd _)) (by positivity)
  have hs_im : Summable f_im := by
    refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    dsimp [f_im]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have he : -‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2) =
        -(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 := by ring
    rw [he, mul_comm ((∑ i, |q i|) * B_conj)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hnorm_bd _)) (by positivity)
  have him_zero : ∑' n, f_im n = 0 := by
    let e_neg : {n : ℤ × ℤ × ℤ // n ≠ 0} ≃ {n : ℤ × ℤ × ℤ // n ≠ 0} :=
      { toFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
        invFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
        left_inv := fun n ↦ Subtype.ext (neg_neg n.1)
        right_inv := fun n ↦ Subtype.ext (neg_neg n.1) }
    have hodd : ∀ n, f_im (e_neg n) = -f_im n := fun n ↦ by
      dsimp [f_im, e_neg]
      simp only [recipVec3D_neg, norm_neg, structureFactor_neg, dielectricStructureFactorConj_def,
        dielectricStructureFactor_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hconj : starRingEnd ℂ (structureFactor (recipVec3D Lx Ly Lz n.1) q r) *
          dielectricStructureFactor (recipVec3D Lx Ly Lz n.1) H γtop γbot M q r =
          starRingEnd ℂ (structureFactor (recipVec3D Lx Ly Lz n.1) q r *
            starRingEnd ℂ (dielectricStructureFactor (recipVec3D Lx Ly Lz n.1) H γtop γbot M
              q r)) := by
        simp [map_mul]
      rw [hconj, Complex.conj_im]
      ring
    have heq := e_neg.tsum_eq f_im
    simp_rw [hodd, tsum_neg] at heq
    linarith
  have hsplit : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      (let k := recipVec3D Lx Ly Lz n.1
      ((Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 : ℝ) : ℂ) *
        (structureFactor k q r * dielectricStructureFactorConj k H γtop γbot M q r)) =
      (f_re n : ℂ) + Complex.I * (f_im n : ℂ) := fun n ↦ by
    dsimp [f_re, f_im]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    let z := structureFactor (recipVec3D Lx Ly Lz n.1) q r *
      dielectricStructureFactorConj (recipVec3D Lx Ly Lz n.1) H γtop γbot M q r
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    change _ * z = _ * (z.re : ℂ) + Complex.I * (_ * (z.im : ℂ))
    conv_lhs => rw [hz]
    ring
  have hs_re_c : Summable (fun n ↦ (f_re n : ℂ)) := Complex.summable_ofReal.mpr hs_re
  have hs_im_c : Summable (fun n ↦ (f_im n : ℂ)) := Complex.summable_ofReal.mpr hs_im
  have hcast_re : (∑' n, (f_re n : ℂ)) = ((∑' n, f_re n : ℝ) : ℂ) := (Complex.ofReal_tsum f_re).symm
  have hcast_im : (∑' n, (f_im n : ℂ)) = ((∑' n, f_im n : ℝ) : ℂ) := (Complex.ofReal_tsum f_im).symm
  simp_rw [hsplit]
  rw [hs_re_c.tsum_add (hs_im_c.mul_left Complex.I), tsum_mul_left,
    hcast_re, hcast_im, him_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- **Vacuum-layer selection criterion Eq. (3.20)** (`\label{eq::LzM}`, `new.tex:690`): in the
worst-case reflection scenario $|\gamma_{\mathrm{top}}| = |\gamma_{\mathrm{bot}}| = 1$, for
$L_x, L_y, \alpha > 0$, $L_z \ge (M + 1) H$, and tolerance $\varepsilon \in (0, 1]$, both dominant
level-$M$ asymptotic decay factors are at most $\varepsilon$ if and only if
$L_z \ge (M + 1) H + \max\bigl(\frac{\max(L_x, L_y)}{2\pi} \log(1/\varepsilon),\;
\frac{1}{\alpha}\sqrt{\log(1/\varepsilon)}\bigr)$. -/
theorem dielectric_vacuum_layer_rate_le_iff {Lx Ly Lz H α ε : ℝ} (M : ℕ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    (hLz : ((M : ℝ) + 1) * H ≤ Lz) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Real.exp (-2 * π * (Lz - ((M : ℝ) + 1) * H) / max Lx Ly) ≤ ε ∧
      Real.exp (-α ^ 2 * (Lz - ((M : ℝ) + 1) * H) ^ 2) ≤ ε) ↔
    ((M : ℝ) + 1) * H + max ((max Lx Ly / (2 * π)) * Real.log (1 / ε))
        ((1 / α) * √(Real.log (1 / ε))) ≤ Lz :=
  vacuum_layer_rate_le_iff hLx hLy hα hLz hε0 hε1

end Papers.arxiv_2405_06333

end

end
