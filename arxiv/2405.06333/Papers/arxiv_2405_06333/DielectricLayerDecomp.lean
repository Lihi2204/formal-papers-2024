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

public import Papers.arxiv_2405_06333.DielectricIntegral

import Mathlib.Analysis.PSeries

/-!
# Theorem 3.3: Dielectric Ewald3D Reformulation, Error Rates, and Vacuum-Layer Criterion

This module formalizes **Theorem 3.3** (`\label{thm::FourDie}`, Eqs. `\eqref{eq::UcFour}`--
`\eqref{eq::49}`) and the vacuum-layer selection criterion Eq. (3.20) (`\label{eq::LzM}`,
`new.tex:690`) from Section 3.3 of `arXiv:2405.06333v1` (`new.tex:630--696`), together with
machine-checked counterexamples for:
1. Divergence of $U_{\mathrm{ELC}}^M$ when $H < L_z < (M + 1) H$ (`new.tex:631` vs. `new.tex:692`),
   proved in `not_summable_dielectricELC_of_Lz_lt_two_H`.
2. Failure of the unsigned decay factor $\gamma_+^{(l)} + \gamma_-^{(l)}$ in Eqs. (3.18)--(3.19)
   (`new.tex:654, 658`) when outer permittivities exceed $\varepsilon_{\mathrm{c}}$
   ($\gamma_{\mathrm{top}}, \gamma_{\mathrm{bot}} < 0$, e.g. Accuracy Test Case IV at
   `new.tex:941`), proved in `not_dielectricELCEnergy_isBigO_literal_unsigned` and
   `dielectricErrRateLiteral_neg_testCaseIV`.

## Main declarations

- `Papers.arxiv_2405_06333.dielectricStructureFactor`, `dielectricStructureFactorConj`:
  asymmetric dielectric structure factors $\rho_{\bm{k}}^M$ and $\bar{\rho}_{\bm{k}}^M$
  (`new.tex:637`).
- `Papers.arxiv_2405_06333.dielectricIBCEnergy`, `dielectricELCKernelG`, `dielectricELCEnergy`,
  `dielectricReformulationErr`: $U_{\mathrm{IBC}}^M$, $\mathcal{G}_{ij}(h)$,
  $U_{\mathrm{ELC}}^M$, and $U_{\mathrm{err}}^M$.
- `Papers.arxiv_2405_06333.not_summable_dielectricELC_of_Lz_lt_two_H`,
  `not_dielectricELCEnergy_isBigO_literal_unsigned`, `dielectricErrRateLiteral_neg_testCaseIV`:
  errata counterexamples for Section 3.3.
- `Papers.arxiv_2405_06333.thm_fourDie_reformulation`, `dielectric3DFourier_complex_eq`:
  **Theorem 3.3**.
- `Papers.arxiv_2405_06333.dielectric_vacuum_layer_rate_le_iff`: Eq. (3.20).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Dielectric structure factors, IBC, ELC, and quadrature remainder -/

/-- Image-augmented charge structure factor $\rho_{\bm{k}}^M$ (`new.tex:637, 711`). -/
def dielectricStructureFactor (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∑ j, (q j : ℂ) *
    (Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) +
      ∑ m ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosPlus H (r j) (m + 1)⟫ : ℂ)) +
          (imageFactorMinus γtop γbot (m + 1) : ℂ) *
            Complex.exp (Complex.I * (⟪k, imagePosMinus H (r j) (m + 1)⟫ : ℂ))))

theorem dielectricStructureFactor_def (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricStructureFactor k H γtop γbot M q r =
      ∑ j, (q j : ℂ) *
        (Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) +
          ∑ m ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
                Complex.exp (Complex.I * (⟪k, imagePosPlus H (r j) (m + 1)⟫ : ℂ)) +
              (imageFactorMinus γtop γbot (m + 1) : ℂ) *
                Complex.exp (Complex.I * (⟪k, imagePosMinus H (r j) (m + 1)⟫ : ℂ)))) := (rfl)

/-- Conjugated image-augmented structure factor $\bar{\rho}_{\bm{k}}^M$ (`new.tex:637`, repairing
the unbound index typo $e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}$ to
$e^{-\mathsf{i}\bm{k}\cdot\bm{r}_j}$ inside $\sum_{j=1}^N$). -/
def dielectricStructureFactorConj (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℂ :=
  starRingEnd ℂ (dielectricStructureFactor k H γtop γbot M q r)

theorem dielectricStructureFactorConj_def (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricStructureFactorConj k H γtop γbot M q r =
      starRingEnd ℂ (dielectricStructureFactor k H γtop γbot M q r) := (rfl)

/-- Explicit series expansion of $\bar{\rho}_{\bm{k}}^M$ matching `new.tex:637`. -/
theorem dielectricStructureFactorConj_eq_sum (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ)
    (M : ℕ) {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricStructureFactorConj k H γtop γbot M q r =
      ∑ j, (q j : ℂ) *
        (Complex.exp (-Complex.I * (⟪k, r j⟫ : ℂ)) +
          ∑ m ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
                Complex.exp (-Complex.I * (⟪k, imagePosPlus H (r j) (m + 1)⟫ : ℂ)) +
              (imageFactorMinus γtop γbot (m + 1) : ℂ) *
                Complex.exp (-Complex.I * (⟪k, imagePosMinus H (r j) (m + 1)⟫ : ℂ)))) := by
  rw [dielectricStructureFactorConj_def, dielectricStructureFactor_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_add, map_sum, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]

/-- Linearity of $\rho_{\bm{k}}^M$ into the $l = 0$ structure factor plus image structure
factors. -/
theorem dielectricStructureFactor_eq_layers (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ)
    (M : ℕ) {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricStructureFactor k H γtop γbot M q r =
      structureFactor k q r +
        ∑ m ∈ Finset.range M,
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              structureFactor k q (fun j ↦ imagePosPlus H (r j) (m + 1)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              structureFactor k q (fun j ↦ imagePosMinus H (r j) (m + 1))) := by
  rw [dielectricStructureFactor_def, structureFactor_def]
  have h1 : ∀ j, (q j : ℂ) *
      (Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) +
        ∑ m ∈ Finset.range M,
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H (r j) (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H (r j) (m + 1)⟫ : ℂ)))) =
      (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ)) +
        ∑ m ∈ Finset.range M, (q j : ℂ) *
          ((imageFactorPlus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosPlus H (r j) (m + 1)⟫ : ℂ)) +
            (imageFactorMinus γtop γbot (m + 1) : ℂ) *
              Complex.exp (Complex.I * (⟪k, imagePosMinus H (r j) (m + 1)⟫ : ℂ))) :=
    fun j ↦ by rw [mul_add, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [structureFactor_def, structureFactor_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under wavevector inversion $\bm{k} \mapsto -\bm{k}$, $\rho_{-\bm{k}}^M =
\overline{\rho_{\bm{k}}^M} = \bar{\rho}_{\bm{k}}^M$. -/
@[simp]
theorem dielectricStructureFactor_neg (k : EuclideanSpace ℝ (Fin 3)) (H γtop γbot : ℝ) (M : ℕ)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricStructureFactor (-k) H γtop γbot M q r =
      dielectricStructureFactorConj k H γtop γbot M q r := by
  rw [dielectricStructureFactor_eq_layers, dielectricStructureFactorConj_def,
    dielectricStructureFactor_eq_layers]
  simp only [structureFactor_neg, map_add, map_sum, map_mul, Complex.conj_ofReal]

/-- Dielectric infinite boundary correction $U_{\mathrm{IBC}}^M$ (`new.tex:641`). -/
def dielectricIBCEnergy (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
    ∑ j, q j *
      (coordZ (r j) +
        ∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
            imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1)))

theorem dielectricIBCEnergy_def (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricIBCEnergy Lx Ly Lz H γtop γbot M q r =
      (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) *
        ∑ j, q j *
          (coordZ (r j) +
            ∑ m ∈ Finset.range M,
              (imageFactorPlus γtop γbot (m + 1) * imageZPlus H (coordZ (r j)) (m + 1) +
                imageFactorMinus γtop γbot (m + 1) * imageZMinus H (coordZ (r j)) (m + 1))) := (rfl)

/-- Dielectric ELC hyperbolic cosine kernel $\mathcal{G}_{ij}(h)$ (`new.tex:649`). -/
def dielectricELCKernelG (H γtop γbot : ℝ) (M : ℕ) (zi zj h : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M,
    (imageFactorPlus γtop γbot (m + 1) * Real.cosh (h * (zi - imageZPlus H zj (m + 1))) +
      imageFactorMinus γtop γbot (m + 1) * Real.cosh (h * (zi - imageZMinus H zj (m + 1))))

theorem dielectricELCKernelG_def (H γtop γbot : ℝ) (M : ℕ) (zi zj h : ℝ) :
    dielectricELCKernelG H γtop γbot M zi zj h =
      ∑ m ∈ Finset.range M,
        (imageFactorPlus γtop γbot (m + 1) * Real.cosh (h * (zi - imageZPlus H zj (m + 1))) +
          imageFactorMinus γtop γbot (m + 1) *
            Real.cosh (h * (zi - imageZMinus H zj (m + 1)))) := (rfl)

/-- Dielectric electrostatic layer correction $U_{\mathrm{ELC}}^M$ (`\label{eq::46}`,
`new.tex:645`). -/
def dielectricELCEnergy (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
        ((Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) +
            dielectricELCKernelG H γtop γbot M (coordZ (r i)) (coordZ (r j)) ‖h‖) /
          (1 - Real.exp (‖h‖ * Lz)))

theorem dielectricELCEnergy_def (Lx Ly Lz H γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricELCEnergy Lx Ly Lz H γtop γbot M q r =
      (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            ((Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) +
                dielectricELCKernelG H γtop γbot M (coordZ (r i)) (coordZ (r j)) ‖h‖) /
              (1 - Real.exp (‖h‖ * Lz))) := (rfl)

/-- Cross trapezoidal quadrature remainder between actual charges `r` and an image layer `r'`. -/
def crossReformulationErr (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) *
    (ewaldReformulationErr Lx Ly Lz α (fun k ↦ Fin.addCases q (fun j ↦ 1 * q j) k)
        (fun k ↦ Fin.addCases r r' k) -
      ewaldReformulationErr Lx Ly Lz α (fun k ↦ Fin.addCases q (fun j ↦ (-1) * q j) k)
        (fun k ↦ Fin.addCases r r' k))

theorem crossReformulationErr_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    crossReformulationErr Lx Ly Lz α q r r' =
      (1 / 4 : ℝ) *
        (ewaldReformulationErr Lx Ly Lz α (fun k ↦ Fin.addCases q (fun j ↦ 1 * q j) k)
            (fun k ↦ Fin.addCases r r' k) -
          ewaldReformulationErr Lx Ly Lz α (fun k ↦ Fin.addCases q (fun j ↦ (-1) * q j) k)
            (fun k ↦ Fin.addCases r r' k)) := (rfl)

/-- Dielectric trapezoidal quadrature remainder $U_{\mathrm{err}}^M$ (`\label{eq::UcFour}`,
`new.tex:633`). -/
def dielectricReformulationErr (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ewaldReformulationErr Lx Ly Lz α q r +
    ∑ m ∈ Finset.range M,
      (imageFactorPlus γtop γbot (m + 1) *
          crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosPlus H (r j) (m + 1)) +
        imageFactorMinus γtop γbot (m + 1) *
          crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosMinus H (r j) (m + 1)))

theorem dielectricReformulationErr_def (Lx Ly Lz H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    dielectricReformulationErr Lx Ly Lz H α γtop γbot M q r =
      ewaldReformulationErr Lx Ly Lz α q r +
        ∑ m ∈ Finset.range M,
          (imageFactorPlus γtop γbot (m + 1) *
              crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosPlus H (r j) (m + 1)) +
            imageFactorMinus γtop γbot (m + 1) *
              crossReformulationErr Lx Ly Lz α q r (fun j ↦ imagePosMinus H (r j) (m + 1))) := (rfl)

/-! ### 2. Polarization decomposition and vertical interval bounds -/

private lemma ewaldReformulationErr_shiftZ {Lx Ly Lz α : ℝ} (c : ℝ) {M_N : ℕ}
    {Q : Fin M_N → ℝ} (hQ : IsChargeNeutral Q) (R : Fin M_N → EuclideanSpace ℝ (Fin 3)) :
    ewaldReformulationErr Lx Ly Lz α Q (fun k ↦ R k + vec3 0 0 c) =
      ewaldReformulationErr Lx Ly Lz α Q R := by
  have hQ0 : ∑ k, Q k = 0 := (isChargeNeutral_iff Q).mp hQ
  have hdiff : ∀ k₁ k₂, (R k₁ + vec3 0 0 c) - (R k₂ + vec3 0 0 c) = R k₁ - R k₂ :=
    fun _ _ ↦ by abel
  have hnz : ewaldNonzeroModeQuadErr Lx Ly Lz α Q (fun k ↦ R k + vec3 0 0 c) =
      ewaldNonzeroModeQuadErr Lx Ly Lz α Q R := by
    simp only [ewaldNonzeroModeQuadErr_def, hdiff, coordZ_add, coordZ_vec3,
      add_sub_add_right_eq_sub]
  have hz0 : ewald2DZeroMode Lx Ly α Q (fun k ↦ R k + vec3 0 0 c) =
      ewald2DZeroMode Lx Ly α Q R := by
    rw [ewald2DZeroMode_def, ewald2DZeroMode_def]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hcz : coordZ (R k₁ + vec3 0 0 c) - coordZ (R k₂ + vec3 0 0 c) =
        coordZ (R k₁) - coordZ (R k₂) := by simp
    rw [hcz]
  have h3d0 : ewald3DZeroXYModes Lx Ly Lz α Q (fun k ↦ R k + vec3 0 0 c) =
      ewald3DZeroXYModes Lx Ly Lz α Q R := by
    rw [ewald3DZeroXYModes_def, ewald3DZeroXYModes_def]
    congr 1
    refine tsum_congr fun m ↦ ?_
    dsimp only
    rw [norm_sq_structureFactor, norm_sq_structureFactor]
    simp only [hdiff]
  have hibc : ibcEnergy Lx Ly Lz Q (fun k ↦ R k + vec3 0 0 c) = ibcEnergy Lx Ly Lz Q R := by
    rw [ibcEnergy_def, ibcEnergy_def]
    congr 2
    have hsum : ∑ k, Q k * coordZ (R k + vec3 0 0 c) =
        (∑ k, Q k * coordZ (R k)) + c * ∑ k, Q k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by simp; ring
    rw [hsum, hQ0, mul_zero, add_zero]
  rw [ewaldReformulationErr_def, ewaldReformulationErr_def, ewaldZeroModeQuadErr_def,
    ewaldZeroModeQuadErr_def, hnz, hz0, h3d0, hibc]

/-- Internal helper `crossEwald2DFourier_decomp`. -/
theorem crossEwald2DFourier_decomp {Lx Ly Lz α z₀ B : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α) (hB : 0 ≤ B) (hBLz : B < Lz)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r r' : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : ∀ i, z₀ ≤ coordZ (r i) ∧ coordZ (r i) ≤ z₀ + B)
    (hr' : ∀ j, z₀ ≤ coordZ (r' j) ∧ coordZ (r' j) ≤ z₀ + B) :
    crossEwald2DFourier Lx Ly α q r r' =
      (2 * π / (Lx * Ly * Lz)) *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            (structureFactor k q r * starRingEnd ℂ (structureFactor k q r')).re) +
      (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) * (∑ j, q j * coordZ (r' j)) +
      (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r' j))) / (1 - Real.exp (‖h‖ * Lz)))) +
      crossReformulationErr Lx Ly Lz α q r r' ∧
    (∀ (_hLz1 : 1 ≤ Lz) (_hLzB : B + 1 ≤ Lz),
      |(2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r' j))) / (1 - Real.exp (‖h‖ * Lz))))| ≤
      2 * (((2 * π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
        (Real.exp (2 * π / max Lx Ly) / (1 - Real.exp (-(2 * π / max Lx Ly)))) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) *
        Real.exp (-2 * π * (Lz - B) / max Lx Ly))) ∧
    (∀ (_hDLz : 1 ≤ α * (Lz - B)),
      |crossReformulationErr Lx Ly Lz α q r r'| ≤
      2 * (((1 / (2 * α * Lx * Ly)) * (∑ i, |q i|) ^ 2 *
        (8 * α * π * (Real.exp 1 + 1) *
          (∑' n : {n : ℤ × ℤ // n ≠ 0},
            Real.exp (-(1 / (2 * α)) * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) +
          16 * π)) *
        Real.exp (-α ^ 2 * (Lz - B) ^ 2))) := by
  have hLz_pos : 0 < Lz := hB.trans_lt hBLz
  have hq0 : ∑ i, q i = 0 := (isChargeNeutral_iff q).mp hq
  let qComb : ℝ → Fin (N + N) → ℝ := fun s k ↦ Fin.addCases q (fun j ↦ s * q j) k
  let rComb : Fin (N + N) → EuclideanSpace ℝ (Fin 3) := fun k ↦ Fin.addCases r r' k
  let rShift : Fin (N + N) → EuclideanSpace ℝ (Fin 3) := fun k ↦ rComb k + vec3 0 0 (-z₀)
  have hqComb : ∀ s : ℝ, IsChargeNeutral (qComb s) := fun s ↦ by
    rw [isChargeNeutral_iff, Fin.sum_univ_add]
    simp only [qComb, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hq0, mul_zero,
      add_zero]
  have hqComb_abs : ∀ s : ℝ, |s| = 1 → ∑ k, |qComb s k| = 2 * ∑ i, |q i| := fun s hs ↦ by
    rw [Fin.sum_univ_add]
    have h2 : ∑ j : Fin N, |qComb s (Fin.natAdd N j)| = ∑ j : Fin N, |q j| :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [qComb, Fin.addCases_right, abs_mul, hs, one_mul]
    have h1 : ∑ i : Fin N, |qComb s (Fin.castAdd N i)| = ∑ i : Fin N, |q i| :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [qComb, Fin.addCases_left]
    rw [h1, h2]; ring
  have hrShift_slab : InClosedSlab B rShift := by
    rw [inClosedSlab_iff]
    intro k
    exact Fin.addCases (m := N) (n := N) (motive := fun k ↦
      0 ≤ coordZ (rShift k) ∧ coordZ (rShift k) ≤ B)
      (fun i ↦ by
        simp only [rShift, rComb, Fin.addCases_left, coordZ_add, coordZ_vec3]
        exact ⟨by linarith [(hr i).1], by linarith [(hr i).2]⟩)
      (fun j ↦ by
        simp only [rShift, rComb, Fin.addCases_right, coordZ_add, coordZ_vec3]
        exact ⟨by linarith [(hr' j).1], by linarith [(hr' j).2]⟩) k
  have hdiff_sh : ∀ k₁ k₂, rShift k₁ - rShift k₂ = rComb k₁ - rComb k₂ := fun _ _ ↦ by
    dsimp [rShift]; abel
  have hcz_sh : ∀ k₁ k₂, coordZ (rShift k₁) - coordZ (rShift k₂) =
      coordZ (rComb k₁ - rComb k₂) := fun _ _ ↦ by simp [rShift]
  have hself_eq : (∑ k, qComb 1 k ^ 2) = ∑ k, qComb (-1) k ^ 2 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [qComb]; rw [Fin.addCases_left, Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [qComb]; rw [Fin.addCases_right, Fin.addCases_right]; ring
  -- 1. Polarize `ewald2DFourier`:
  have h2d_pol : (1 / 4 : ℝ) *
      (ewald2DFourier Lx Ly α (qComb 1) rShift - ewald2DFourier Lx Ly α (qComb (-1)) rShift) =
      crossEwald2DFourier Lx Ly α q r r' := by
    rw [ewald2DFourier_def, ewald2DFourier_def, ewald2DZeroMode_def, ewald2DZeroMode_def, hself_eq]
    simp only [hdiff_sh]
    simp_rw [hcz_sh]
    let M1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      ∑' n : {n : ℤ × ℤ // n ≠ 0},
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, v⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ (coordZ v)
    have hM1 : ∀ v, M1 (-v) = M1 v := fun v ↦ by
      dsimp [M1]; refine tsum_congr fun n ↦ ?_
      simp only [inner_neg_right, Real.cos_neg, coordZ_neg, ewald2DKernelG_neg_z]
    let M0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      coordZ v * TauCeti.Real.erf (α * coordZ v) +
        1 / (α * √π) * Real.exp (-α ^ 2 * coordZ v ^ 2)
    have hM0 : ∀ v, M0 (-v) = M0 v := fun v ↦ by
      dsimp [M0]; simp only [coordZ_neg, mul_neg, TauCeti.Real.erf_neg, even_two.neg_pow]; ring
    have p1 := cross_bilin_polarization_ring q r r' M1 hM1
    have p0 := cross_bilin_polarization_ring q r r' M0 hM0
    dsimp only [qComb, rComb] at p1 p0
    rw [crossEwald2DFourier_def]
    simp_rw [← coordZ_sub]
    change (1 / 4 : ℝ) *
        ((π / (2 * Lx * Ly) * (∑ i, ∑ j, qComb 1 i * qComb 1 j * M1 (rComb i - rComb j)) -
            α / √π * ∑ i, qComb (-1) i ^ 2 +
            (-π / (Lx * Ly)) * (∑ i, ∑ j, qComb 1 i * qComb 1 j * M0 (rComb i - rComb j))) -
          (π / (2 * Lx * Ly) * (∑ i, ∑ j, qComb (-1) i * qComb (-1) j * M1 (rComb i - rComb j)) -
            α / √π * ∑ i, qComb (-1) i ^ 2 +
            (-π / (Lx * Ly)) * (∑ i, ∑ j, qComb (-1) i * qComb (-1) j * M0 (rComb i - rComb j)))) =
      (π / (2 * Lx * Ly)) * (∑ i, ∑ j, q i * q j * M1 (r i - r' j)) +
        (-π / (Lx * Ly)) * (∑ i, ∑ j, q i * q j * M0 (r i - r' j))
    dsimp only [qComb, rComb]
    linear_combination (1 / 4) * (π / (2 * Lx * Ly)) * p1 + (1 / 4) * (-π / (Lx * Ly)) * p0
  -- 2. Polarize `ewald3DFourier`:
  have hsf_comb : ∀ (k : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      ‖structureFactor k (qComb s) rShift‖ ^ 2 =
        ‖structureFactor k q r + (s : ℂ) * structureFactor k q r'‖ ^ 2 := fun k s ↦ by
    have hsh : structureFactor k (qComb s) rShift =
        Complex.exp (Complex.I * (⟪k, vec3 0 0 (-z₀)⟫ : ℂ)) *
          structureFactor k (qComb s) rComb := by
      rw [structureFactor_def, structureFactor_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [rShift]
      rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    have hnorm_e : ‖Complex.exp (Complex.I * (⟪k, vec3 0 0 (-z₀)⟫ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hsh, norm_mul, hnorm_e, one_mul]
    congr 2
    rw [structureFactor_def, Fin.sum_univ_add, structureFactor_def, structureFactor_def,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp only [qComb, rComb, Fin.addCases_left]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [qComb, rComb, Fin.addCases_right, Complex.ofReal_mul, mul_assoc]
  have h3d_pol : (1 / 4 : ℝ) *
      (ewald3DFourier Lx Ly Lz α (qComb 1) rShift -
        ewald3DFourier Lx Ly Lz α (qComb (-1)) rShift) =
      (2 * π / (Lx * Ly * Lz)) *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            (structureFactor k q r * starRingEnd ℂ (structureFactor k q r')).re) := by
    rw [ewald3DFourier_def, ewald3DFourier_def, hself_eq]
    have hs_3d : ∀ s : ℝ, Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
        let k := recipVec3D Lx Ly Lz n.1
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
          ‖structureFactor k (qComb s) rShift‖ ^ 2) := fun s ↦ by
      have hs_dom := (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz_pos
        (show 0 < 1 / (4 * α ^ 2) by positivity)).mul_left ((∑ m, |qComb s m|) ^ 2)
      refine hs_dom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      dsimp only
      have hsf := norm_sq_structureFactor_le (recipVec3D Lx Ly Lz n.1) (qComb s) rShift
      have he : -‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2) =
          -(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 := by ring
      rw [he]
      calc
        _ ≤ Real.exp (-(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) /
            ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 * (∑ m, |qComb s m|) ^ 2 := by gcongr
        _ = _ := mul_comm _ _
    have hdiff_tsum := (hs_3d 1).tsum_sub (hs_3d (-1))
    have hterm_3d : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0},
        (let k := recipVec3D Lx Ly Lz n.1
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
          ‖structureFactor k (qComb 1) rShift‖ ^ 2) -
        (let k := recipVec3D Lx Ly Lz n.1
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
          ‖structureFactor k (qComb (-1)) rShift‖ ^ 2) =
        4 * (let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            (structureFactor k q r * starRingEnd ℂ (structureFactor k q r')).re) := fun n ↦ by
      dsimp only
      rw [hsf_comb _ 1, hsf_comb _ (-1)]
      let A := structureFactor (recipVec3D Lx Ly Lz n.1) q r
      let B_c := structureFactor (recipVec3D Lx Ly Lz n.1) q r'
      have hAB : ‖A + ((1 : ℝ) : ℂ) * B_c‖ ^ 2 - ‖A + ((-1 : ℝ) : ℂ) * B_c‖ ^ 2 =
          4 * (A * starRingEnd ℂ B_c).re := by
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, ← sub_eq_add_neg,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      change _ * ‖A + ((1 : ℝ) : ℂ) * B_c‖ ^ 2 - _ * ‖A + ((-1 : ℝ) : ℂ) * B_c‖ ^ 2 =
        4 * (_ * (A * starRingEnd ℂ B_c).re)
      linear_combination (Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) /
        ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) * hAB
    simp_rw [hterm_3d, tsum_mul_left] at hdiff_tsum
    dsimp only
    linear_combination (1 / 4) * (2 * π / (Lx * Ly * Lz)) * hdiff_tsum.symm
  -- 3. Polarize `ibcEnergy`:
  have hibc_pol : (1 / 4 : ℝ) *
      (ibcEnergy Lx Ly Lz (qComb 1) rShift - ibcEnergy Lx Ly Lz (qComb (-1)) rShift) =
      (2 * π / (Lx * Ly * Lz)) * (∑ i, q i * coordZ (r i)) * (∑ j, q j * coordZ (r' j)) := by
    have hsum_z : ∀ s : ℝ, ∑ m, qComb s m * coordZ (rShift m) =
        (∑ i, q i * coordZ (r i)) + s * (∑ j, q j * coordZ (r' j)) := fun s ↦ by
      have hsh : ∑ m, qComb s m * coordZ (rShift m) =
          (∑ m, qComb s m * coordZ (rComb m)) + (-z₀) * ∑ m, qComb s m := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [rShift]; ring
      rw [hsh, (isChargeNeutral_iff _).mp (hqComb s), mul_zero, add_zero, Fin.sum_univ_add,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp only [qComb, rComb, Fin.addCases_left]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [qComb, rComb, Fin.addCases_right]; ring
    rw [ibcEnergy_def, ibcEnergy_def, hsum_z 1, hsum_z (-1)]
    ring
  -- 4. Polarize `elcEnergy`:
  have helc_pol : (1 / 4 : ℝ) *
      (elcEnergy Lx Ly Lz (qComb 1) rShift - elcEnergy Lx Ly Lz (qComb (-1)) rShift) =
      (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r' j))) / (1 - Real.exp (‖h‖ * Lz)))) := by
    rw [elcEnergy_def, elcEnergy_def]
    simp only [hdiff_sh]
    simp_rw [hcz_sh]
    let M_elc : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      ∑' n : {n : ℤ × ℤ // n ≠ 0},
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, v⟫ / ‖h‖ * (Real.cosh (‖h‖ * coordZ v) / (1 - Real.exp (‖h‖ * Lz)))
    have hM_elc : ∀ v, M_elc (-v) = M_elc v := fun v ↦ by
      dsimp [M_elc]; refine tsum_congr fun n ↦ ?_
      simp only [inner_neg_right, Real.cos_neg, coordZ_neg, mul_neg, Real.cosh_neg]
    have p_elc := cross_bilin_polarization_ring q r r' M_elc hM_elc
    dsimp only [qComb, rComb] at p_elc
    simp_rw [← coordZ_sub]
    change (1 / 4 : ℝ) *
        ((2 * π / (Lx * Ly)) * (∑ i, ∑ j, qComb 1 i * qComb 1 j * M_elc (rComb i - rComb j)) -
          (2 * π / (Lx * Ly)) *
            (∑ i, ∑ j, qComb (-1) i * qComb (-1) j * M_elc (rComb i - rComb j))) =
      (2 * π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j * M_elc (r i - r' j)
    dsimp only [qComb, rComb]
    linear_combination (1 / 4) * (2 * π / (Lx * Ly)) * p_elc
  -- 5. Shift invariance on `crossReformulationErr`:
  have herr_pol : (1 / 4 : ℝ) *
      (ewaldReformulationErr Lx Ly Lz α (qComb 1) rShift -
        ewaldReformulationErr Lx Ly Lz α (qComb (-1)) rShift) =
      crossReformulationErr Lx Ly Lz α q r r' := by
    rw [ewaldReformulationErr_shiftZ (-z₀) (hqComb 1) rComb,
      ewaldReformulationErr_shiftZ (-z₀) (hqComb (-1)) rComb, crossReformulationErr_def]
  refine ⟨?_, ?_, ?_⟩
  · have e1 := ewald2DFourier_eq_ewald3D_add_corrections hLx hLy hα hBLz (qComb 1) hrShift_slab
    have em1 := ewald2DFourier_eq_ewald3D_add_corrections hLx hLy hα hBLz (qComb (-1)) hrShift_slab
    linarith
  · intro hLz1 hLzB
    rw [← helc_pol]
    have b1 := abs_elcEnergy_le hLx hLy hLz1 hLzB (qComb 1) hrShift_slab
    have bm1 := abs_elcEnergy_le hLx hLy hLz1 hLzB (qComb (-1)) hrShift_slab
    rw [hqComb_abs 1 (by norm_num)] at b1
    rw [hqComb_abs (-1) (by norm_num)] at bm1
    calc
      |(1 / 4 : ℝ) * (elcEnergy Lx Ly Lz (qComb 1) rShift -
          elcEnergy Lx Ly Lz (qComb (-1)) rShift)|
          ≤ (1 / 4 : ℝ) * (|elcEnergy Lx Ly Lz (qComb 1) rShift| +
              |elcEnergy Lx Ly Lz (qComb (-1)) rShift|) := by
            rw [abs_mul, abs_of_pos (by norm_num)]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add b1 bm1) (by norm_num)
      _ = _ := by ring
  · intro hDLz
    rw [← herr_pol]
    have b1 := abs_ewaldReformulationErr_le hLx hLy hα hB hDLz (hqComb 1) hrShift_slab
    have bm1 := abs_ewaldReformulationErr_le hLx hLy hα hB hDLz (hqComb (-1)) hrShift_slab
    rw [hqComb_abs 1 (by norm_num)] at b1
    rw [hqComb_abs (-1) (by norm_num)] at bm1
    calc
      |(1 / 4 : ℝ) * (ewaldReformulationErr Lx Ly Lz α (qComb 1) rShift -
          ewaldReformulationErr Lx Ly Lz α (qComb (-1)) rShift)|
          ≤ (1 / 4 : ℝ) * (|ewaldReformulationErr Lx Ly Lz α (qComb 1) rShift| +
              |ewaldReformulationErr Lx Ly Lz α (qComb (-1)) rShift|) := by
            rw [abs_mul, abs_of_pos (by norm_num)]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add b1 bm1) (by norm_num)
      _ = _ := by ring

/-- Internal helper `imageZPlus_in_interval`. -/
theorem imageZPlus_in_interval {H z : ℝ} (hH : 0 ≤ H) (hz0 : 0 ≤ z) (hzH : z ≤ H)
    {l : ℕ} (hl : 1 ≤ l) :
    0 ≤ imageZPlus H z l ∧ imageZPlus H z l ≤ ((l : ℝ) + 1) * H := by
  rw [imageZPlus_def]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hp : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hd : (2 * k + 1) / 2 = k := by omega
    rw [hp, hd]; push_cast; constructor <;> nlinarith
  · have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hd : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hp, hd]; push_cast; constructor <;> nlinarith

/-- Internal helper `imageZMinus_in_interval`. -/
theorem imageZMinus_in_interval {H z : ℝ} (hH : 0 ≤ H) (hz0 : 0 ≤ z) (hzH : z ≤ H)
    {l : ℕ} (_hl : 1 ≤ l) :
    -(l : ℝ) * H ≤ imageZMinus H z l ∧ imageZMinus H z l ≤ H := by
  rw [imageZMinus_def]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hp : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hd : (2 * k) / 2 = k := by omega
    rw [hp, hd]; push_cast; constructor <;> nlinarith
  · have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hd : (2 * k + 1) / 2 = k := by omega
    rw [hp, hd]; push_cast; constructor <;> nlinarith

/-! ### 3. Machine-checked errata counterexamples for Section 3.3 -/

/-- **Counterexample 1 to Theorem 3.3 (`new.tex:631`)**: at $M = 1$ and $L_z = \frac{3}{2} H > H$
(which satisfies the literal assumption $L_z > H$ of `new.tex:631`, while violating
$L_z > (M + 1) H = 2 H$ noted at `new.tex:692`), a charge-neutral open-slab configuration with
$\gamma_{\mathrm{top}} = 1/2, \gamma_{\mathrm{bot}} = 0$ causes the $(0, 0)$ inner $\bm{h} \neq
\bm{0}$ series of $U_{\mathrm{ELC}}^M$ to diverge exponentially. -/
theorem not_summable_dielectricELC_of_Lz_lt_two_H {Lx Ly H : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) :
    let Lz := (3 / 2 : ℝ) * H
    H < Lz ∧
    ∃ (q : Fin 2 → ℝ) (r : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      IsChargeNeutral q ∧ InOpenSlab H r ∧ PairwiseDistinctMod2D Lx Ly r ∧
      ¬ Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r 0 - r 0⟫ / ‖h‖ *
            ((Real.cosh (‖h‖ * (coordZ (r 0) - coordZ (r 0))) +
                dielectricELCKernelG H (1 / 2) 0 1 (coordZ (r 0)) (coordZ (r 0)) ‖h‖) /
              (1 - Real.exp (‖h‖ * Lz)))) := by
  intro Lz
  refine ⟨by dsimp [Lz]; linarith, ![1, -1], ![vec3 0 0 (H / 8), vec3 0 0 (7 * H / 8)], ?_, ?_,
    ?_, ?_⟩
  · rw [isChargeNeutral_iff, Fin.sum_univ_two]; simp
  · rw [inOpenSlab_iff]; intro i; fin_cases i <;> simp <;> constructor <;> linarith
  · rw [pairwiseDistinctMod2D_iff]
    intro i j n hne h0
    rcases eq_or_ne i j with rfl | hij
    · have hn0 : n ≠ 0 := fun hn ↦ hne ⟨rfl, hn⟩
      have hsh : latticeShift2D Lx Ly n = 0 := by simpa using h0
      have hx : (n.1 : ℝ) * Lx = 0 := by simpa using congrArg coordX hsh
      have hy : (n.2 : ℝ) * Ly = 0 := by simpa using congrArg coordY hsh
      exact hn0 (Prod.ext
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hLx.ne'))
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hLy.ne')))
    · have hz : coordZ (![vec3 0 0 (H / 8), vec3 0 0 (7 * H / 8)] i -
          ![vec3 0 0 (H / 8), vec3 0 0 (7 * H / 8)] j + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      fin_cases i <;> fin_cases j <;> simp at hij hz <;> linarith
  · intro hs
    let ι : ℕ → {n : ℤ × ℤ // n ≠ 0} := fun m ↦ ⟨((m : ℤ) + 1, 0), fun h ↦ by
      have : (m : ℤ) + 1 = 0 := congrArg Prod.fst h
      omega⟩
    have hι : Function.Injective ι := fun m₁ m₂ h ↦ by
      have : (m₁ : ℤ) + 1 = (m₂ : ℤ) + 1 := congrArg (fun x ↦ x.1.1) h
      omega
    have hsub := (hs.comp_injective hι).neg
    have hdom : ∀ m : ℕ, (Lx / (8 * π)) * ((m : ℝ) + 1)⁻¹ ≤
        -((fun n : {n : ℤ × ℤ // n ≠ 0} ↦
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, vec3 0 0 (H / 8) - vec3 0 0 (H / 8)⟫ / ‖h‖ *
            ((Real.cosh (‖h‖ * (coordZ (vec3 0 0 (H / 8)) - coordZ (vec3 0 0 (H / 8)))) +
                dielectricELCKernelG H (1 / 2) 0 1 (coordZ (vec3 0 0 (H / 8)))
                  (coordZ (vec3 0 0 (H / 8))) ‖h‖) /
              (1 - Real.exp (‖h‖ * Lz)))) (ι m)) := fun m ↦ by
      let hk : ℝ := 2 * π * ((m : ℝ) + 1) / Lx
      have hhk : 0 < hk := by dsimp [hk]; positivity
      have hvec : recipVec2D Lx Ly (ι m).1 = vec3 hk 0 0 := by
        apply ext_coord <;> simp [ι, hk]
      have hnorm : ‖recipVec2D Lx Ly (ι m).1‖ = hk := by
        rw [hvec]
        have hsq : ‖vec3 hk 0 0‖ ^ 2 = hk ^ 2 := by rw [norm_sq_vec3]; ring
        nlinarith [norm_nonneg (vec3 hk 0 0)]
      dsimp only
      rw [sub_self, sub_self, inner_zero_right, Real.cos_zero, hnorm, mul_zero, Real.cosh_zero,
        dielectricELCKernelG_def, Finset.sum_range_one]
      simp only [coordZ_vec3, imageFactorPlus_def, imageFactorMinus_def, imageZPlus_def]
      norm_num
      have harg : hk * (H / 8 - (-(H / 8) + 2 * H)) = -(7 / 4 * hk * H) := by ring
      rw [harg, Real.cosh_neg]
      have hexp_gt : 1 < Real.exp (hk * Lz) :=
        Real.one_lt_exp_iff.mpr (by dsimp [Lz]; positivity)
      have hden_pos : 0 < Real.exp (hk * Lz) - 1 := sub_pos.mpr hexp_gt
      have hcosh_ge : Real.exp (hk * Lz) ≤ 2 * Real.cosh (7 / 4 * hk * H) := by
        rw [Real.cosh_eq]
        have he_le : Real.exp (hk * Lz) ≤ Real.exp (7 / 4 * hk * H) :=
          Real.exp_le_exp.mpr (by dsimp [Lz]; nlinarith)
        linarith [Real.exp_pos (-(7 / 4 * hk * H))]
      have hrew : -(hk⁻¹ * ((1 + 1 / 2 * Real.cosh (7 / 4 * hk * H)) /
          (1 - Real.exp (hk * Lz)))) =
          (1 / hk) * ((1 + 2⁻¹ * Real.cosh (7 / 4 * hk * H)) / (Real.exp (hk * Lz) - 1)) := by
        have hne : 1 - Real.exp (hk * Lz) ≠ 0 := by linarith
        field_simp [hhk.ne', hne, hden_pos.ne']; ring
      rw [hrew]
      have hfrac : (1 / 4 : ℝ) ≤
          (1 + 2⁻¹ * Real.cosh (7 / 4 * hk * H)) / (Real.exp (hk * Lz) - 1) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        linarith
      calc
        (Lx / (8 * π)) * ((m : ℝ) + 1)⁻¹ = (1 / hk) * (1 / 4) := by
          dsimp [hk]; field_simp [hLx.ne', pi_pos.ne']; ring
        _ ≤ (1 / hk) * ((1 + 2⁻¹ * Real.cosh (7 / 4 * hk * H)) / (Real.exp (hk * Lz) - 1)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hharm := hsub.of_nonneg_of_le (fun _ ↦ by positivity) hdom
    have hinv : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) := by
      refine (hharm.mul_left ((8 * π) / Lx)).congr fun m ↦ ?_
      push_cast; field_simp [hLx.ne', pi_pos.ne']
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- **Counterexample 2 to Theorem 3.3 (`new.tex:654`)**: when
$\gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = -\frac{1}{2} e^{-2\pi H / \max(L_x, L_y)} \in
(-1, 0)$ (conducting outer media $\varepsilon_{\mathrm{top}}, \varepsilon_{\mathrm{bot}} >
\varepsilon_{\mathrm{c}}$) and $M = 1$, the literal unsigned rate function
$e^{-2\pi(L_z - H)/\max(L_x, L_y)} + (\gamma_+^{(1)} + \gamma_-^{(1)})
e^{-2\pi(L_z - 2H)/\max(L_x, L_y)}$ in Eq. (3.18) vanishes identically for all
$L_z \in \mathbb{R}$, whereas $U_{\mathrm{ELC}}^1(L_z) > 0$ for every $L_z > 2H$; thus the
unsigned `=O[atTop]` bound fails unless $\gamma_\pm^{(l)}$ are replaced by $|\gamma_\pm^{(l)}|$. -/
theorem not_dielectricELCEnergy_isBigO_literal_unsigned {Lx Ly H : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hH : 0 < H) :
    ∃ (γtop γbot : ℝ) (q : Fin 2 → ℝ) (r : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      |γtop| ≤ 1 ∧ |γbot| ≤ 1 ∧ IsChargeNeutral q ∧ InOpenSlab H r ∧
      PairwiseDistinctMod2D Lx Ly r ∧
      ¬ ((fun Lz : ℝ ↦ dielectricELCEnergy Lx Ly Lz H γtop γbot 1 q r) =O[atTop]
          (fun Lz : ℝ ↦
            Real.exp (-2 * π * (Lz - H) / max Lx Ly) +
              ∑ m ∈ Finset.range 1,
                (imageFactorPlus γtop γbot (m + 1) + imageFactorMinus γtop γbot (m + 1)) *
                  Real.exp (-2 * π * (Lz - ((m : ℝ) + 2) * H) / max Lx Ly))) := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  let γ : ℝ := -(1 / 2 : ℝ) * Real.exp (-2 * π * H / max Lx Ly)
  have hγ_neg : γ < 0 := by
    dsimp [γ]; exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
  have hγ_abs : |γ| ≤ 1 := by
    rw [abs_of_neg hγ_neg]
    dsimp [γ]
    have he1 : Real.exp (-2 * π * H / max Lx Ly) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hmax).le
    linarith
  let q : Fin 2 → ℝ := ![1, -1]
  let r : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![vec3 0 0 (H / 4), vec3 0 0 (3 * H / 4)]
  refine ⟨γ, γ, q, r, hγ_abs, hγ_abs, ?_, ?_, ?_, ?_⟩
  · rw [isChargeNeutral_iff, Fin.sum_univ_two]; simp [q]
  · rw [inOpenSlab_iff]; intro i; fin_cases i <;> simp [r] <;> constructor <;> linarith
  · rw [pairwiseDistinctMod2D_iff]
    intro i j n hne h0
    rcases eq_or_ne i j with rfl | hij
    · have hn0 : n ≠ 0 := fun hn ↦ hne ⟨rfl, hn⟩
      have hsh : latticeShift2D Lx Ly n = 0 := by simpa using h0
      have hx : (n.1 : ℝ) * Lx = 0 := by simpa using congrArg coordX hsh
      have hy : (n.2 : ℝ) * Ly = 0 := by simpa using congrArg coordY hsh
      exact hn0 (Prod.ext
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hLx.ne'))
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hLy.ne')))
    · have hz : coordZ (r i - r j + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      fin_cases i <;> fin_cases j <;> simp [r] at hij hz <;> linarith
  · have hrhs_zero : (fun Lz : ℝ ↦
        Real.exp (-2 * π * (Lz - H) / max Lx Ly) +
          ∑ m ∈ Finset.range 1,
            (imageFactorPlus γ γ (m + 1) + imageFactorMinus γ γ (m + 1)) *
              Real.exp (-2 * π * (Lz - ((m : ℝ) + 2) * H) / max Lx Ly)) = fun _ ↦ 0 := by
      ext Lz
      rw [Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_add, imageFactorPlus_def, imageFactorMinus_def]
      dsimp [γ]
      have hsplit : -2 * π * (Lz - H) / max Lx Ly =
          -2 * π * H / max Lx Ly + -2 * π * (Lz - 2 * H) / max Lx Ly := by ring
      rw [hsplit, Real.exp_add]
      ring
    rw [hrhs_zero, isBigO_zero_right_iff]
    intro hev
    rw [Filter.EventuallyEq, eventually_atTop] at hev
    obtain ⟨L₀, hL₀⟩ := hev
    let Lz : ℝ := max L₀ (2 * H + 1)
    have hLz_ge : L₀ ≤ Lz := le_max_left _ _
    have hLz_gt : 2 * H < Lz := by dsimp [Lz]; linarith [le_max_right L₀ (2 * H + 1)]
    have hzero := hL₀ Lz hLz_ge
    have hpos_elc : 0 < dielectricELCEnergy Lx Ly Lz H γ γ 1 q r := by
      rw [dielectricELCEnergy_def]
      let f_ij : Fin 2 → Fin 2 → {n : ℤ × ℤ // n ≠ 0} → ℝ := fun i j n ↦
        let h := recipVec2D Lx Ly n.1
        q i * q j * (Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
          ((Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) +
              dielectricELCKernelG H γ γ 1 (coordZ (r i)) (coordZ (r j)) ‖h‖) /
            (1 - Real.exp (‖h‖ * Lz))))
      have hs_ij : ∀ i j : Fin 2, Summable (f_ij i j) := fun i j ↦ by
        have hz0 : |coordZ (r i) - coordZ (r j)| < Lz := by
          rw [abs_lt]
          fin_cases i <;> fin_cases j <;> constructor <;> simp [r] <;> linarith
        have hzp : |coordZ (r i) - imageZPlus H (coordZ (r j)) 1| < Lz := by
          rw [abs_lt]
          fin_cases i <;> fin_cases j <;> constructor <;> simp [r, imageZPlus_def] <;> linarith
        have hzm : |coordZ (r i) - imageZMinus H (coordZ (r j)) 1| < Lz := by
          rw [abs_lt]
          fin_cases i <;> fin_cases j <;> constructor <;> simp [r, imageZMinus_def] <;> linarith
        have s0 := summable_elc_modes hLx hLy hz0 (r i - r j)
        have sp := (summable_elc_modes hLx hLy hzp (r i - r j)).mul_left (imageFactorPlus γ γ 1)
        have sm := (summable_elc_modes hLx hLy hzm (r i - r j)).mul_left (imageFactorMinus γ γ 1)
        refine ((s0.add (sp.add sm)).mul_left (q i * q j)).congr fun n ↦ ?_
        dsimp [f_ij]
        rw [dielectricELCKernelG_def, Finset.sum_range_one]
        ring
      let g_tot : {n : ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
        f_ij 0 0 n + f_ij 0 1 n + (f_ij 1 0 n + f_ij 1 1 n)
      have hs_tot : Summable g_tot :=
        ((hs_ij 0 0).add (hs_ij 0 1)).add ((hs_ij 1 0).add (hs_ij 1 1))
      have hsum_eq : (∑ i, ∑ j, q i * q j *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            let h := recipVec2D Lx Ly n.1
            Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
              ((Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) +
                  dielectricELCKernelG H γ γ 1 (coordZ (r i)) (coordZ (r j)) ‖h‖) /
                (1 - Real.exp (‖h‖ * Lz)))) = ∑' n, g_tot n := by
        simp_rw [← tsum_mul_left]
        change (∑ i : Fin 2, ∑ j : Fin 2, ∑' n, f_ij i j n) = ∑' n, g_tot n
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          ← (hs_ij 0 0).tsum_add (hs_ij 0 1), ← (hs_ij 1 0).tsum_add (hs_ij 1 1),
          ← ((hs_ij 0 0).add (hs_ij 0 1)).tsum_add ((hs_ij 1 0).add (hs_ij 1 1))]
      rw [hsum_eq]
      have hg_pos : ∀ n : {n : ℤ × ℤ // n ≠ 0}, 0 < g_tot n := fun n ↦ by
        let h := ‖recipVec2D Lx Ly n.1‖
        have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
        have hin0 : ∀ i j : Fin 2, ⟪recipVec2D Lx Ly n.1, r i - r j⟫ = 0 := fun i j ↦ by
          rw [inner_eq_coord]; fin_cases i <;> fin_cases j <;> simp [r]
        have hr0 : coordZ (r 0) = H / 4 := by simp [r]
        have hr1 : coordZ (r 1) = 3 * H / 4 := by simp [r]
        have hq0' : q 0 = 1 := rfl
        have hq1' : q 1 = -1 := rfl
        have hfp1 : imageFactorPlus γ γ 1 = γ := by simp [imageFactorPlus_def]
        have hfm1 : imageFactorMinus γ γ 1 = γ := by simp [imageFactorMinus_def]
        change 0 < f_ij 0 0 n + f_ij 0 1 n + (f_ij 1 0 n + f_ij 1 1 n)
        dsimp only [f_ij]
        simp only [hin0, Real.cos_zero, hq0', hq1', hr0, hr1, dielectricELCKernelG_def,
          Finset.sum_range_one, zero_add, hfp1, hfm1, imageZPlus_def, imageZMinus_def]
        have hpow1 : (-1 : ℝ) ^ 1 = -1 := by norm_num
        have hdiv1 : ((1 + 1) / 2 : ℕ) = 1 := by decide
        have hdiv0 : (1 / 2 : ℕ) = 0 := by decide
        rw [hpow1, hdiv1, hdiv0]
        simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        simp_rw [show ‖recipVec2D Lx Ly n.1‖ = h from rfl]
        -- Simplify hyperbolic cosines in terms of `x := exp (h * H / 2) > 1`:
        let x : ℝ := Real.exp (h * H / 2)
        have hx_gt : 1 < x := Real.one_lt_exp_iff.mpr (by positivity)
        have hx_pos : 0 < x := zero_lt_one.trans hx_gt
        have hc0 : Real.cosh (h * (H / 4 - 3 * H / 4)) = (x + x⁻¹) / 2 := by
          rw [show h * (H / 4 - 3 * H / 4) = -(h * H / 2) by ring, Real.cosh_neg, Real.cosh_eq,
            Real.exp_neg]
        have hc0' : Real.cosh (h * (3 * H / 4 - H / 4)) = (x + x⁻¹) / 2 := by
          rw [show h * (3 * H / 4 - H / 4) = h * H / 2 by ring, Real.cosh_eq, Real.exp_neg]
        have hc1 : ∀ u : ℝ, u = -(3 * (h * H / 2)) ∨ u = 3 * (h * H / 2) →
            Real.cosh u = (x ^ 3 + (x ^ 3)⁻¹) / 2 := fun u hu ↦ by
          have hexp3 : Real.exp (3 * (h * H / 2)) = x ^ 3 := by
            dsimp [x]; rw [← Real.exp_nat_mul]; push_cast; rfl
          rcases hu with rfl | rfl
          · rw [Real.cosh_neg, Real.cosh_eq, Real.exp_neg, hexp3]
          · rw [Real.cosh_eq, Real.exp_neg, hexp3]
        have hc2 : ∀ u : ℝ, u = -(2 * (h * H / 2)) ∨ u = 2 * (h * H / 2) →
            Real.cosh u = (x ^ 2 + (x ^ 2)⁻¹) / 2 := fun u hu ↦ by
          have hexp2 : Real.exp (2 * (h * H / 2)) = x ^ 2 := by
            dsimp [x]; rw [← Real.exp_nat_mul]; push_cast; rfl
          rcases hu with rfl | rfl
          · rw [Real.cosh_neg, Real.cosh_eq, Real.exp_neg, hexp2]
          · rw [Real.cosh_eq, Real.exp_neg, hexp2]
        have hc3 : ∀ u : ℝ, u = -(h * H / 2) ∨ u = h * H / 2 →
            Real.cosh u = (x + x⁻¹) / 2 := fun u hu ↦ by
          rcases hu with rfl | rfl
          · rw [Real.cosh_neg, Real.cosh_eq, Real.exp_neg]
          · rw [Real.cosh_eq, Real.exp_neg]
        have p00 : Real.cosh (h * (H / 4 - (-1 * (H / 4) + 2 * 1 * H))) =
            (x ^ 3 + (x ^ 3)⁻¹) / 2 := hc1 _ (Or.inl (by ring))
        have p01 : Real.cosh (h * (H / 4 - (-1 * (3 * H / 4) + 2 * 1 * H))) =
            (x ^ 2 + (x ^ 2)⁻¹) / 2 := hc2 _ (Or.inl (by ring))
        have p10 : Real.cosh (h * (3 * H / 4 - (-1 * (H / 4) + 2 * 1 * H))) =
            (x ^ 2 + (x ^ 2)⁻¹) / 2 := hc2 _ (Or.inl (by ring))
        have p11 : Real.cosh (h * (3 * H / 4 - (-1 * (3 * H / 4) + 2 * 1 * H))) =
            (x + x⁻¹) / 2 := hc3 _ (Or.inl (by ring))
        have m00 : Real.cosh (h * (H / 4 - -1 * (H / 4))) =
            (x + x⁻¹) / 2 := hc3 _ (Or.inr (by ring))
        have m01 : Real.cosh (h * (H / 4 - -1 * (3 * H / 4))) =
            (x ^ 2 + (x ^ 2)⁻¹) / 2 := hc2 _ (Or.inr (by ring))
        have m10 : Real.cosh (h * (3 * H / 4 - -1 * (H / 4))) =
            (x ^ 2 + (x ^ 2)⁻¹) / 2 := hc2 _ (Or.inr (by ring))
        have m11 : Real.cosh (h * (3 * H / 4 - -1 * (3 * H / 4))) =
            (x ^ 3 + (x ^ 3)⁻¹) / 2 := hc1 _ (Or.inr (by ring))
        have hself_sub : h * (H / 4 - H / 4) = 0 := by ring
        have hself_sub2 : h * (3 * H / 4 - 3 * H / 4) = 0 := by ring
        rw [hself_sub, hself_sub2, Real.cosh_zero, hc0, hc0', p00, p01, p10, p11, m00, m01,
          m10, m11]
        have hden_p : 0 < Real.exp (h * Lz) - 1 := by
          have : 1 < Real.exp (h * Lz) := Real.one_lt_exp_iff.mpr (by positivity)
          linarith
        have hcomb_alg :
            1 * 1 * (1 / h * ((1 + (γ * ((x ^ 3 + (x ^ 3)⁻¹) / 2) + γ * ((x + x⁻¹) / 2))) /
                (1 - Real.exp (h * Lz)))) +
              1 * -1 * (1 / h * (((x + x⁻¹) / 2 +
                  (γ * ((x ^ 2 + (x ^ 2)⁻¹) / 2) + γ * ((x ^ 2 + (x ^ 2)⁻¹) / 2))) /
                (1 - Real.exp (h * Lz)))) +
              (-1 * 1 * (1 / h * (((x + x⁻¹) / 2 +
                  (γ * ((x ^ 2 + (x ^ 2)⁻¹) / 2) + γ * ((x ^ 2 + (x ^ 2)⁻¹) / 2))) /
                (1 - Real.exp (h * Lz)))) +
                -1 * -1 * (1 / h * ((1 + (γ * ((x + x⁻¹) / 2) + γ * ((x ^ 3 + (x ^ 3)⁻¹) / 2))) /
                  (1 - Real.exp (h * Lz))))) =
            (1 / (h * (Real.exp (h * Lz) - 1))) *
              ((x - 1) ^ 2 / x + (-γ) * ((x ^ 4 + 1) * (x - 1) ^ 2 / x ^ 3)) := by
          rw [show 1 - Real.exp (h * Lz) = -(Real.exp (h * Lz) - 1) by ring,
            show x⁻¹ = 1 / x from (one_div x).symm,
            show (x ^ 2)⁻¹ = 1 / x ^ 2 from (one_div _).symm,
            show (x ^ 3)⁻¹ = 1 / x ^ 3 from (one_div _).symm]
          field_simp [hh.ne', hden_p.ne', hx_pos.ne']
          ring
        rw [hcomb_alg]
        have hx1 : 0 < (x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx_gt)
        have hnγ : 0 < -γ := neg_pos.mpr hγ_neg
        positivity
      let n₀ : {n : ℤ × ℤ // n ≠ 0} := ⟨(1, 0), fun h ↦ by
        have : (1 : ℤ) = 0 := congrArg Prod.fst h
        omega⟩
      have hle_tsum : g_tot n₀ ≤ ∑' n, g_tot n :=
        hs_tot.le_tsum n₀ fun m _ ↦ (hg_pos m).le
      have htsum_pos : 0 < ∑' n, g_tot n := (hg_pos n₀).trans_le hle_tsum
      exact mul_pos (by positivity) htsum_pos
    dsimp only [Pi.zero_apply] at hzero
    linarith

/-- For Accuracy Test Case IV (`\gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = -1/2`,
`new.tex:941`), the literal unsigned error-rate expression in Eq. (3.19) (`\label{eq::49}`,
`new.tex:658`) at $M = 1$ is strictly negative for all sufficiently large $L_z$. -/
theorem dielectricErrRateLiteral_neg_testCaseIV {H α : ℝ} (hH : 0 < H) (hα : 0 < α) :
    ∀ᶠ Lz : ℝ in atTop,
      Real.exp (-α ^ 2 * (Lz - H) ^ 2) +
        (imageFactorPlus (-1 / 2) (-1 / 2) 1 + imageFactorMinus (-1 / 2) (-1 / 2) 1) *
          Real.exp (-α ^ 2 * (Lz - 2 * H) ^ 2) < 0 := by
  filter_upwards [eventually_gt_atTop (2 * H + 1 / (α ^ 2 * H))] with Lz hLz
  simp only [imageFactorPlus_def, imageFactorMinus_def]
  norm_num
  have h1 : 0 < α ^ 2 * H * (2 * Lz - 3 * H) := by
    have : 2 * H < Lz := by
      have hp : 0 < 1 / (α ^ 2 * H) := by positivity
      linarith
    have : 0 < 2 * Lz - 3 * H := by linarith
    positivity
  linarith [show α ^ 2 * (Lz - H) ^ 2 - α ^ 2 * (Lz - 2 * H) ^ 2 =
    α ^ 2 * H * (2 * Lz - 3 * H) by ring]


end Papers.arxiv_2405_06333

end

end
