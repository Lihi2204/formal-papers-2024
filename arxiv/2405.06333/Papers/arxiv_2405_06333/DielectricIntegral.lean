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

public import Papers.arxiv_2405_06333.DielectricTruncation
public import Papers.arxiv_2405_06333.EwaldReformulation

/-!
# Truncated Dielectric Ewald Splitting and Whole-Line Integral Representation

This module formalizes the first part of Section 3.3 of `arXiv:2405.06333v1` (`new.tex:598--628`):
1. Exact Ewald splitting $U^{\mathrm{c}}_M = U^{\mathrm{c}}_{\mathrm{real}} +
   U^{\mathrm{c}}_{\mathrm{Fourier}}$.
2. Truncated phase factor $\Gamma_{ij}^M(t)$ vs. the literal $\sum_{l=1}^\infty$ upper limit in
   `new.tex:623` (`dielectricGammaInfinite_ne_trunc`).
3. Whole-line integral representation Eq. (3.12) of
   $U^{\mathrm{c}}_{\mathrm{Fourier}}$.

## Main declarations

- `Papers.arxiv_2405_06333.ewaldDielectricReal`, `ewaldDielectricFourier`,
  `coulombEnergyDielectricTrunc_eq_ewald`: Eqs. (3.10)--(3.11).
- `Papers.arxiv_2405_06333.dielectricGammaTrunc`, `dielectricGammaInfinite`,
  `dielectricGammaInfinite_ne_trunc`: phase factor $\Gamma_{ij}^M(t)$ and errata counterexample.
- `Papers.arxiv_2405_06333.ewaldDielectricFourier_eq_integral_form`: Eq. (3.12).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Truncated dielectric Ewald splitting (Eqs. 3.10--3.11) -/

/-- Cross real-space Ewald2D interaction energy between actual charges `r` and an image layer
`r'`. -/
def crossEwald2DReal (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, ∑ i, ∑ j,
    q i * q j * TauCeti.Real.erfc (α * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
      ‖r i - r' j + latticeShift2D Lx Ly n‖

theorem crossEwald2DReal_def (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    crossEwald2DReal Lx Ly α q r r' =
      (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, ∑ i, ∑ j,
        q i * q j * TauCeti.Real.erfc (α * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
          ‖r i - r' j + latticeShift2D Lx Ly n‖ := (rfl)

/-- Cross Fourier-space Ewald2D interaction energy between actual charges `r` and an image layer
`r'`. -/
def crossEwald2DFourier (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    (∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
        ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r' j))) +
  (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    ((coordZ (r i) - coordZ (r' j)) *
        TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r' j))) +
      1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2))

theorem crossEwald2DFourier_def (Lx Ly α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    crossEwald2DFourier Lx Ly α q r r' =
      (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r' j))) +
      (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r' j)) *
            TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r' j))) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2)) := (rfl)

/-- Real-space component $U^{\mathrm{c}}_{\mathrm{real}}$ of the $M$-truncated dielectric Ewald
energy (`\label{eq::UcReal}`, `new.tex:607--612`). -/
def ewaldDielectricReal (Lx Ly H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ewald2DReal Lx Ly α q r +
    ∑ k ∈ Finset.range M,
      (imageFactorPlus γtop γbot (k + 1) *
          crossEwald2DReal Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
        imageFactorMinus γtop γbot (k + 1) *
          crossEwald2DReal Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1)))

theorem ewaldDielectricReal_def (Lx Ly H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewaldDielectricReal Lx Ly H α γtop γbot M q r =
      ewald2DReal Lx Ly α q r +
        ∑ k ∈ Finset.range M,
          (imageFactorPlus γtop γbot (k + 1) *
              crossEwald2DReal Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
            imageFactorMinus γtop γbot (k + 1) *
              crossEwald2DReal Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1))) := (rfl)

/-- Fourier-space component $U^{\mathrm{c}}_{\mathrm{Fourier}}$ of the $M$-truncated dielectric
Ewald energy (`\label{eq::39}`, `new.tex:600`). -/
def ewaldDielectricFourier (Lx Ly H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ewald2DFourier Lx Ly α q r +
    ∑ k ∈ Finset.range M,
      (imageFactorPlus γtop γbot (k + 1) *
          crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
        imageFactorMinus γtop γbot (k + 1) *
          crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1)))

theorem ewaldDielectricFourier_def (Lx Ly H α γtop γbot : ℝ) (M : ℕ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewaldDielectricFourier Lx Ly H α γtop γbot M q r =
      ewald2DFourier Lx Ly α q r +
        ∑ k ∈ Finset.range M,
          (imageFactorPlus γtop γbot (k + 1) *
              crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
            imageFactorMinus γtop γbot (k + 1) *
              crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1))) := (rfl)

/-- Exact Ewald decomposition $U^{\mathrm{c}}_M = U^{\mathrm{c}}_{\mathrm{real}} +
U^{\mathrm{c}}_{\mathrm{Fourier}}$ (`\label{eq::39}`, `new.tex:600`) for any truncation level
$M \in \mathbb{N}$ on the open slab $(0, H)$. -/
theorem coulombEnergyDielectricTrunc_eq_ewald {Lx Ly H α γtop γbot : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α) (M : ℕ)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr_dist : PairwiseDistinctMod2D Lx Ly r)
    (hr_open : InOpenSlab H r) :
    coulombEnergyDielectricTrunc Lx Ly H γtop γbot M q r =
      ewaldDielectricReal Lx Ly H α γtop γbot M q r +
        ewaldDielectricFourier Lx Ly H α γtop γbot M q r := by
  have hr_o := (inOpenSlab_iff H r).mp hr_open
  rw [coulombEnergyDielectricTrunc_def, coulombEnergyQ2D_eq_ewald2D hLx hLy hα hq hr_dist,
    ewaldDielectricReal_def, ewaldDielectricFourier_def]
  have hlayers : ∑ k ∈ Finset.range M, dielectricLayerEnergy Lx Ly H γtop γbot q r (k + 1) =
      (∑ k ∈ Finset.range M,
        (imageFactorPlus γtop γbot (k + 1) *
            crossEwald2DReal Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
          imageFactorMinus γtop γbot (k + 1) *
            crossEwald2DReal Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1)))) +
      (∑ k ∈ Finset.range M,
        (imageFactorPlus γtop γbot (k + 1) *
            crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
          imageFactorMinus γtop γbot (k + 1) *
            crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hl1 : 1 ≤ k + 1 := Nat.succ_le_succ k.zero_le
    have hp := crossCoulombQ2D_eq_ewald2D hLx hLy hα hq hr_dist (hr_dist.imagePosPlus (k + 1))
      (Or.inl fun i j ↦ by
        rw [coordZ_imagePosPlus]
        exact lt_imageZPlus_of_openSlab (hr_o i).1 (hr_o i).2 (hr_o j).1 (hr_o j).2 hl1)
    have hm := crossCoulombQ2D_eq_ewald2D hLx hLy hα hq hr_dist (hr_dist.imagePosMinus (k + 1))
      (Or.inr fun i j ↦ by
        rw [coordZ_imagePosMinus]
        exact imageZMinus_lt_of_openSlab (hr_o i).1 (hr_o i).2 (hr_o j).1 (hr_o j).2 hl1)
    rw [dielectricLayerEnergy_def, hp, hm, crossEwald2DReal_def, crossEwald2DReal_def,
      crossEwald2DFourier_def, crossEwald2DFourier_def]
    ring
  linarith

/-- Truncated vertical phase factor $\Gamma_{ij}^M(t) = e^{2\mathsf{i}\alpha z_{ij} t} +
\sum_{l=1}^M \bigl[\gamma_+^{(l)} e^{2\mathsf{i}\alpha t (z_i - z_{j+}^{(l)})} +
\gamma_-^{(l)} e^{2\mathsf{i}\alpha t (z_i - z_{j-}^{(l)})}\bigr]$ corresponding to the
$M$-truncated image system $\Omega_{\mathrm{Q2D}}^M$ (`new.tex:600, 623, 637`). -/
def dielectricGammaTrunc (H α γtop γbot : ℝ) (M : ℕ) (zi zj t : ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * (α : ℂ) * ((zi - zj : ℝ) : ℂ) * (t : ℂ)) +
    ∑ k ∈ Finset.range M,
      ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
          Complex.exp (2 * Complex.I * (α : ℂ) *
            ((zi - imageZPlus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ)) +
        (imageFactorMinus γtop γbot (k + 1) : ℂ) *
          Complex.exp (2 * Complex.I * (α : ℂ) *
            ((zi - imageZMinus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ)))

theorem dielectricGammaTrunc_def (H α γtop γbot : ℝ) (M : ℕ) (zi zj t : ℝ) :
    dielectricGammaTrunc H α γtop γbot M zi zj t =
      Complex.exp (2 * Complex.I * (α : ℂ) * ((zi - zj : ℝ) : ℂ) * (t : ℂ)) +
        ∑ k ∈ Finset.range M,
          ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((zi - imageZPlus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ)) +
            (imageFactorMinus γtop γbot (k + 1) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((zi - imageZMinus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ))) := (rfl)

/-- Literal untruncated $\sum_{l=1}^\infty$ phase factor printed in `new.tex:623`. -/
def dielectricGammaInfinite (H α γtop γbot : ℝ) (zi zj t : ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * (α : ℂ) * ((zi - zj : ℝ) : ℂ) * (t : ℂ)) +
    ∑' k : ℕ,
      ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
          Complex.exp (2 * Complex.I * (α : ℂ) *
            ((zi - imageZPlus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ)) +
        (imageFactorMinus γtop γbot (k + 1) : ℂ) *
          Complex.exp (2 * Complex.I * (α : ℂ) *
            ((zi - imageZMinus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ)))

theorem dielectricGammaInfinite_def (H α γtop γbot : ℝ) (zi zj t : ℝ) :
    dielectricGammaInfinite H α γtop γbot zi zj t =
      Complex.exp (2 * Complex.I * (α : ℂ) * ((zi - zj : ℝ) : ℂ) * (t : ℂ)) +
        ∑' k : ℕ,
          ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((zi - imageZPlus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ)) +
            (imageFactorMinus γtop γbot (k + 1) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((zi - imageZMinus H zj (k + 1) : ℝ) : ℂ) * (t : ℂ))) := (rfl)

/-- Counterexample to the upper summation limit $\infty$ printed in `new.tex:623`: for
$\gamma_{\mathrm{top}} = \gamma_{\mathrm{bot}} = 1/2$ and truncation level $M = 1$, the
untruncated series $\Gamma_{ij}^{\infty}(0) = 3$ strictly differs from the $M$-truncated factor
$\Gamma_{ij}^1(0) = 2$ required by Eqs. (3.10) and (3.15). -/
theorem dielectricGammaInfinite_ne_trunc (H α zi zj : ℝ) :
    |(1 / 2 : ℝ)| ≤ 1 ∧
    dielectricGammaInfinite H α (1 / 2) (1 / 2) zi zj 0 ≠
      dielectricGammaTrunc H α (1 / 2) (1 / 2) 1 zi zj 0 := by
  refine ⟨by norm_num, ?_⟩
  have hterm : ∀ k : ℕ,
      imageFactorPlus (1 / 2) (1 / 2) (k + 1) + imageFactorMinus (1 / 2) (1 / 2) (k + 1) =
        2 * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [imageFactorPlus_def, imageFactorMinus_def, ← pow_add, ← pow_add]
    have h1 : (k + 1 + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
    have h2 : (k + 1) / 2 + (k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]; ring
  have hinf : dielectricGammaInfinite H α (1 / 2) (1 / 2) zi zj 0 = (3 : ℂ) := by
    rw [dielectricGammaInfinite_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hcast : (∑' k : ℕ, ((imageFactorPlus (1 / 2) (1 / 2) (k + 1) : ℂ) +
        (imageFactorMinus (1 / 2) (1 / 2) (k + 1) : ℂ))) =
        ((∑' k : ℕ, (imageFactorPlus (1 / 2) (1 / 2) (k + 1) +
          imageFactorMinus (1 / 2) (1 / 2) (k + 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      exact tsum_congr fun k ↦ by push_cast; rfl
    rw [hcast]
    simp_rw [hterm, pow_succ, ← mul_assoc]
    have hgeom : (∑' k : ℕ, (2 * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ))) = 2 := by
      have hrew : (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by ext k; ring
      rw [hrew, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hgeom]
    norm_num
  have htr : dielectricGammaTrunc H α (1 / 2) (1 / 2) 1 zi zj 0 = (2 : ℂ) := by
    rw [dielectricGammaTrunc_def, Finset.sum_range_one]
    simp [imageFactorPlus_def, imageFactorMinus_def]
    norm_num
  rw [hinf, htr]
  norm_num

/-! ### 2. Polarization machinery and whole-line integral form Eq. (3.12) -/

/-- Bilinear polarization identity separating cross-layer pair interactions. -/
theorem cross_bilin_polarization_ring {R_ty : Type*} [CommRing R_ty] {N : ℕ}
    (q : Fin N → R_ty) (r r' : Fin N → EuclideanSpace ℝ (Fin 3))
    (M_fn : EuclideanSpace ℝ (Fin 3) → R_ty) (heven : ∀ v, M_fn (-v) = M_fn v) :
    let qComb : R_ty → Fin (N + N) → R_ty := fun s k ↦ Fin.addCases q (fun j ↦ s * q j) k
    let rComb : Fin (N + N) → EuclideanSpace ℝ (Fin 3) := fun k ↦ Fin.addCases r r' k
    ((∑ k₁, ∑ k₂, qComb 1 k₁ * qComb 1 k₂ * M_fn (rComb k₁ - rComb k₂)) -
      (∑ k₁, ∑ k₂, qComb (-1) k₁ * qComb (-1) k₂ * M_fn (rComb k₁ - rComb k₂))) =
      4 * ∑ i, ∑ j, q i * q j * M_fn (r i - r' j) := by
  intro qComb rComb
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  have b11 : (∑ i : Fin N, ∑ j : Fin N,
      (qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.castAdd N j) *
          M_fn (rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j)) -
        qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.castAdd N j) *
          M_fn (rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j)))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [qComb, Fin.addCases_left]; ring
  have b22 : (∑ i : Fin N, ∑ j : Fin N,
      (qComb 1 (Fin.natAdd N i) * qComb 1 (Fin.natAdd N j) *
          M_fn (rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j)) -
        qComb (-1) (Fin.natAdd N i) * qComb (-1) (Fin.natAdd N j) *
          M_fn (rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j)))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [qComb, Fin.addCases_right]; ring
  have b12 : (∑ i : Fin N, ∑ j : Fin N,
      (qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.natAdd N j) *
          M_fn (rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j)) -
        qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.natAdd N j) *
          M_fn (rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j)))) =
      2 * ∑ i, ∑ j, q i * q j * M_fn (r i - r' j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [qComb, rComb, Fin.addCases_left, Fin.addCases_right]; ring
  have b21 : (∑ j : Fin N, ∑ i : Fin N,
      (qComb 1 (Fin.natAdd N j) * qComb 1 (Fin.castAdd N i) *
          M_fn (rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i)) -
        qComb (-1) (Fin.natAdd N j) * qComb (-1) (Fin.castAdd N i) *
          M_fn (rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i)))) =
      2 * ∑ i, ∑ j, q i * q j * M_fn (r i - r' j) := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [qComb, rComb, Fin.addCases_left, Fin.addCases_right]
    have hneg : r' j - r i = -(r i - r' j) := by abel
    rw [hneg, heven]; ring
  rw [b11, b12, b21, b22]; ring

private lemma integrable_and_integral_finset_sum_local {ι E_ty : Type*} [NormedAddCommGroup E_ty]
    [NormedSpace ℝ E_ty] (s : Finset ι) {f : ι → ℝ → E_ty}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) ∧
      (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      obtain ⟨h_int, h_eq⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have ha_int := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      refine ⟨ha_int.add h_int, ?_⟩
      rw [integral_add ha_int h_int, h_eq]

/-- Internal helper `summable_and_tsum_finset_sum`. -/
theorem summable_and_tsum_finset_sum {ι β E_ty : Type*} [NormedAddCommGroup E_ty]
    (s : Finset ι) {f : ι → β → E_ty} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun n : β ↦ ∑ i ∈ s, f i n) ∧
      (∑' n : β, ∑ i ∈ s, f i n) = ∑ i ∈ s, ∑' n : β, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      obtain ⟨h_sum, h_eq⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have ha_sum := hf a (Finset.mem_insert_self a s)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_sum.add h_sum, by rw [ha_sum.tsum_add h_sum, h_eq]⟩

private lemma integral_odd_charge_neutral_sin {α : ℝ} {N : ℕ} {q : Fin N → ℝ}
    (hq : IsChargeNeutral q) (u v : Fin N → ℝ) :
    Integrable (fun t : ℝ ↦
      ∑ i, ∑ j, q i * q j *
        (Real.exp (-t ^ 2) * Real.sin (2 * α * (u i - v j) * t) / t ^ 2)) ∧
    (∫ t : ℝ, ∑ i, ∑ j, q i * q j *
      (Real.exp (-t ^ 2) * Real.sin (2 * α * (u i - v j) * t) / t ^ 2)) = 0 := by
  have hq0 : ∑ i, q i = 0 := (isChargeNeutral_iff q).mp hq
  let g : ℝ → ℝ := fun t ↦
    ∑ i, ∑ j, q i * q j * (Real.exp (-t ^ 2) * Real.sin (2 * α * (u i - v j) * t) / t ^ 2)
  have hfac : ∀ t : ℝ, g t = Real.exp (-t ^ 2) *
      ((∑ i, q i * (Real.sin (2 * α * u i * t) / t)) *
        (∑ j, q j * ((Real.cos (2 * α * v j * t) - 1) / t)) -
      (∑ i, q i * ((Real.cos (2 * α * u i * t) - 1) / t)) *
        (∑ j, q j * (Real.sin (2 * α * v j * t) / t))) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp [g]
    · have h1 : ∑ j, q j * (1 / t) = 0 := by rw [← Finset.sum_mul, hq0, zero_mul]
      have h2 : ∑ i, q i * (1 / t) = 0 := by rw [← Finset.sum_mul, hq0, zero_mul]
      have hcos_v : ∑ j, q j * ((Real.cos (2 * α * v j * t) - 1) / t) =
          ∑ j, q j * (Real.cos (2 * α * v j * t) / t) := by
        simp_rw [sub_div, mul_sub, Finset.sum_sub_distrib, h1, sub_zero]
      have hcos_u : ∑ i, q i * ((Real.cos (2 * α * u i * t) - 1) / t) =
          ∑ i, q i * (Real.cos (2 * α * u i * t) / t) := by
        simp_rw [sub_div, mul_sub, Finset.sum_sub_distrib, h2, sub_zero]
      rw [hcos_v, hcos_u]
      dsimp only [g]
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : 2 * α * (u i - v j) * t = 2 * α * u i * t - 2 * α * v j * t := by ring
      rw [harg, Real.sin_sub]
      field_simp [ht]
  let B_u : ℝ := ∑ i, |q i| * |2 * α * u i|
  let B_v : ℝ := ∑ j, |q j| * |2 * α * v j|
  have hsin_q : ∀ (c t : ℝ), |Real.sin (c * t) / t| ≤ |c| := fun c t ↦ by
    by_cases ht : t = 0
    · subst ht; simp
    · rw [abs_div]
      calc
        |Real.sin (c * t)| / |t| ≤ |c * t| / |t| :=
          div_le_div_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg t)
        _ = |c| := by rw [abs_mul, mul_div_cancel_right₀ _ (abs_pos.mpr ht).ne']
  have hcos_q : ∀ (c t : ℝ), |(Real.cos (c * t) - 1) / t| ≤ |c| := fun c t ↦ by
    by_cases ht : t = 0
    · subst ht; simp
    · rw [abs_div]
      have hc1 : |Real.cos (c * t) - 1| ≤ |c * t| := by
        have hid : 1 - Real.cos (c * t) = 2 * Real.sin (c * t / 2) ^ 2 := by
          have := Real.cos_two_mul (c * t / 2)
          have h2 : 2 * (c * t / 2) = c * t := by ring
          rw [h2] at this
          linarith [Real.sin_sq_add_cos_sq (c * t / 2)]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one (c * t)]), hid]
        have hs1 : |Real.sin (c * t / 2)| ≤ |c * t / 2| := Real.abs_sin_le_abs
        have hs2 : |Real.sin (c * t / 2)| ≤ 1 := Real.abs_sin_le_one _
        have hmul : |Real.sin (c * t / 2)| * |Real.sin (c * t / 2)| ≤ |c * t / 2| * 1 :=
          mul_le_mul hs1 hs2 (abs_nonneg _) (abs_nonneg _)
        have hsq : Real.sin (c * t / 2) ^ 2 ≤ |c * t / 2| := by
          rw [← sq_abs, sq]; linarith
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        have habs2 : 2 * |c * t / 2| = |c * t| := by
          rw [abs_div, h2abs]; ring
        linarith
      calc
        |Real.cos (c * t) - 1| / |t| ≤ |c * t| / |t| :=
          div_le_div_of_nonneg_right hc1 (abs_nonneg t)
        _ = |c| := by rw [abs_mul, mul_div_cancel_right₀ _ (abs_pos.mpr ht).ne']
  have hg_int : Integrable g := by
    have hdom : Integrable (fun t : ℝ ↦ (2 * B_u * B_v) * Real.exp (-t ^ 2)) :=
      ((integrable_exp_neg_mul_sq one_pos).congr (Eventually.of_forall fun t ↦ by simp)).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, hfac t, abs_mul, abs_of_pos (Real.exp_pos _)]
    have b1 : |∑ i, q i * (Real.sin (2 * α * u i * t) / t)| ≤ B_u :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsin_q _ t) (abs_nonneg _))
    have b2 : |∑ j, q j * ((Real.cos (2 * α * v j * t) - 1) / t)| ≤ B_v :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcos_q _ t) (abs_nonneg _))
    have b3 : |∑ i, q i * ((Real.cos (2 * α * u i * t) - 1) / t)| ≤ B_u :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcos_q _ t) (abs_nonneg _))
    have b4 : |∑ j, q j * (Real.sin (2 * α * v j * t) / t)| ≤ B_v :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsin_q _ t) (abs_nonneg _))
    have hBu : 0 ≤ B_u := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsub_le : |(∑ i, q i * (Real.sin (2 * α * u i * t) / t)) *
          (∑ j, q j * ((Real.cos (2 * α * v j * t) - 1) / t)) -
        (∑ i, q i * ((Real.cos (2 * α * u i * t) - 1) / t)) *
          (∑ j, q j * (Real.sin (2 * α * v j * t) / t))| ≤ 2 * B_u * B_v := by
      have p1 : |(∑ i, q i * (Real.sin (2 * α * u i * t) / t)) *
          (∑ j, q j * ((Real.cos (2 * α * v j * t) - 1) / t))| ≤ B_u * B_v := by
        rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) hBu
      have p2 : |(∑ i, q i * ((Real.cos (2 * α * u i * t) - 1) / t)) *
          (∑ j, q j * (Real.sin (2 * α * v j * t) / t))| ≤ B_u * B_v := by
        rw [abs_mul]; exact mul_le_mul b3 b4 (abs_nonneg _) hBu
      have htri := abs_sub
        ((∑ i, q i * (Real.sin (2 * α * u i * t) / t)) *
          (∑ j, q j * ((Real.cos (2 * α * v j * t) - 1) / t)))
        ((∑ i, q i * ((Real.cos (2 * α * u i * t) - 1) / t)) *
          (∑ j, q j * (Real.sin (2 * α * v j * t) / t)))
      linarith
    calc
      Real.exp (-t ^ 2) * _ ≤ Real.exp (-t ^ 2) * (2 * B_u * B_v) :=
        mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le
      _ = (2 * B_u * B_v) * Real.exp (-t ^ 2) := mul_comm _ _
  refine ⟨hg_int, ?_⟩
  have hneg := Measure.integral_comp_mul_left g (-1 : ℝ)
  have h1 : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  simp only [neg_one_mul] at hneg
  rw [h1, one_smul] at hneg
  have hodd : (fun t : ℝ ↦ g (-t)) = fun t : ℝ ↦ -g t := by
    ext t
    dsimp [g]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [even_two.neg_pow, mul_neg, Real.sin_neg]
    ring
  rw [hodd, integral_neg] at hneg
  linarith

private lemma cross_zero_mode_complex_integrable_and_eq {Lx Ly α : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q) (u v : Fin N → ℝ) :
    Integrable (fun t : ℝ ↦
      ∑ i, ∑ j, (q i * q j : ℂ) *
        (((Real.exp (-t ^ 2) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) * ((u i - v j : ℝ) : ℂ) * (t : ℂ)) - 1) /
          (t : ℂ) ^ 2)) ∧
    (((-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
      ((u i - v j) * TauCeti.Real.erf (α * (u i - v j)) +
        1 / (α * √π) * Real.exp (-α ^ 2 * (u i - v j) ^ 2)) : ℝ) : ℂ) =
    (1 / (2 * α * Lx * Ly) : ℂ) *
      ∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
        (((Real.exp (-t ^ 2) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) * ((u i - v j : ℝ) : ℂ) * (t : ℂ)) - 1) /
          (t : ℂ) ^ 2) := by
  let g_re : ℝ → ℝ := fun t ↦ ∑ i, ∑ j, q i * q j *
    ((Real.exp (-t ^ 2) * Real.cos (t * (2 * α * (u i - v j))) - 1) / t ^ 2)
  let g_im : ℝ → ℝ := fun t ↦ ∑ i, ∑ j, q i * q j *
    (Real.exp (-t ^ 2) * Real.sin (2 * α * (u i - v j) * t) / t ^ 2)
  have hre_int : Integrable g_re :=
    (integrable_and_integral_finset_sum_local _ fun i _ ↦
      (integrable_and_integral_finset_sum_local _ fun j _ ↦
        (integrable_zero_mode_cos (2 * α * (u i - v j))).const_mul (q i * q j)).1).1
  obtain ⟨him_int, him_zero⟩ : Integrable g_im ∧ ∫ t, g_im t = 0 :=
    integral_odd_charge_neutral_sin (α := α) hq u v
  have hsplit : ∀ t : ℝ,
      (∑ i, ∑ j, (q i * q j : ℂ) *
        (((Real.exp (-t ^ 2) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) * ((u i - v j : ℝ) : ℂ) * (t : ℂ)) - 1) /
          (t : ℂ) ^ 2)) =
      (g_re t : ℂ) + Complex.I * (g_im t : ℂ) := fun t ↦ by
    dsimp only [g_re, g_im]
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : 2 * Complex.I * (α : ℂ) * ((u i - v j : ℝ) : ℂ) * (t : ℂ) =
        ((2 * α * (u i - v j) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hc_eq : Real.cos (t * (2 * α * (u i - v j))) =
        Real.cos (2 * α * (u i - v j) * t) := by ring_nf
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc_eq]
    by_cases ht : t = 0
    · subst ht; simp
    · have htc : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
      push_cast; field_simp [htc]; ring
  have hint_re_c : Integrable (fun t : ℝ ↦ (g_re t : ℂ)) := hre_int.ofReal
  have hint_im_c : Integrable (fun t : ℝ ↦ Complex.I * (g_im t : ℂ)) :=
    him_int.ofReal.const_mul Complex.I
  have hint_c : Integrable (fun t : ℝ ↦ (g_re t : ℂ) + Complex.I * (g_im t : ℂ)) :=
    hint_re_c.add hint_im_c
  refine ⟨hint_c.congr (Eventually.of_forall fun t ↦ (hsplit t).symm), ?_⟩
  have hcast_re : (∫ t : ℝ, (g_re t : ℂ)) = ((∫ t : ℝ, g_re t : ℝ) : ℂ) := integral_ofReal
  have hcast_im : (∫ t : ℝ, (g_im t : ℂ)) = ((∫ t : ℝ, g_im t : ℝ) : ℂ) := integral_ofReal
  simp_rw [hsplit]
  rw [integral_add hint_re_c hint_im_c, integral_const_mul, hcast_re, hcast_im,
    him_zero, Complex.ofReal_zero, mul_zero, add_zero]
  have hfin_int : ∫ t : ℝ, g_re t = ∑ i, ∑ j, q i * q j *
      (-π * ((2 * α * (u i - v j)) * TauCeti.Real.erf ((2 * α * (u i - v j)) / 2) +
        2 * Real.exp (-(2 * α * (u i - v j)) ^ 2 / 4) / √π)) := by
    change (∫ t : ℝ, ∑ i, ∑ j, q i * q j *
      ((Real.exp (-t ^ 2) * Real.cos (t * (2 * α * (u i - v j))) - 1) / t ^ 2)) = _
    rw [(integrable_and_integral_finset_sum_local _ fun i _ ↦
      (integrable_and_integral_finset_sum_local _ fun j _ ↦
        (integrable_zero_mode_cos _).const_mul _).1).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(integrable_and_integral_finset_sum_local _ fun j _ ↦
      (integrable_zero_mode_cos _).const_mul _).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, erdelyi_zero_mode_integral_cos]
  rw [hfin_int]
  have hpic : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hreal_eq : (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((u i - v j) * TauCeti.Real.erf (α * (u i - v j)) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (u i - v j) ^ 2)) =
      (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (-π * ((2 * α * (u i - v j)) * TauCeti.Real.erf ((2 * α * (u i - v j)) / 2) +
          2 * Real.exp (-(2 * α * (u i - v j)) ^ 2 / 4) / √π)) := by
    have hterm : ∀ i j,
        q i * q j * (-π * ((2 * α * (u i - v j)) * TauCeti.Real.erf ((2 * α * (u i - v j)) / 2) +
          2 * Real.exp (-(2 * α * (u i - v j)) ^ 2 / 4) / √π)) =
        (-2 * α * π) * (q i * q j * ((u i - v j) * TauCeti.Real.erf (α * (u i - v j)) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (u i - v j) ^ 2))) := fun i j ↦ by
      have e1 : (2 * α * (u i - v j)) / 2 = α * (u i - v j) := by ring
      have e2 : -(2 * α * (u i - v j)) ^ 2 / 4 = -α ^ 2 * (u i - v j) ^ 2 := by ring
      rw [e1, e2]; field_simp [hα.ne', hpic]
    simp_rw [hterm, ← Finset.mul_sum]
    generalize (∑ i, ∑ j, q i * q j * ((u i - v j) * TauCeti.Real.erf (α * (u i - v j)) +
      1 / (α * √π) * Real.exp (-α ^ 2 * (u i - v j) ^ 2))) = S
    field_simp [hα.ne', hLx.ne', hLy.ne']
  simpa using congrArg (Complex.ofReal : ℝ → ℂ) hreal_eq

private lemma crossEwald2DFourier_eq_integral_form {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3))
    (hxy : ∀ j, coordX (r' j) = coordX (r j) ∧ coordY (r' j) = coordY (r j)) :
    (crossEwald2DFourier Lx Ly α q r r' : ℂ) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        (∑ i, ∑ j, (q i * q j : ℂ) *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
              trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                (2 * α * (coordZ (r i) - coordZ (r' j)))) +
      (1 / (2 * α * Lx * Ly) : ℂ) *
        ∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
          (((Real.exp (-t ^ 2) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((coordZ (r i) - coordZ (r' j) : ℝ) : ℂ) * (t : ℂ)) - 1) /
            (t : ℂ) ^ 2) := by
  let qComb : ℝ → Fin (N + N) → ℝ := fun s k ↦ Fin.addCases q (fun j ↦ s * q j) k
  let rComb : Fin (N + N) → EuclideanSpace ℝ (Fin 3) := fun k ↦ Fin.addCases r r' k
  have hself_eq : (∑ k, qComb 1 k ^ 2) = ∑ k, qComb (-1) k ^ 2 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [qComb]; rw [Fin.addCases_left, Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [qComb]; rw [Fin.addCases_right, Fin.addCases_right]; ring
  have h1 := ewald2DFourier_eq_integral_form hLx hLy hα (qComb 1) rComb
  have hm1 := ewald2DFourier_eq_integral_form hLx hLy hα (qComb (-1)) rComb
  have h0_1 := ewald2DZeroMode_eq_integral (Lx := Lx) (Ly := Ly) hα (qComb 1) rComb
  have h0_m1 := ewald2DZeroMode_eq_integral (Lx := Lx) (Ly := Ly) hα (qComb (-1)) rComb
  let M_int : EuclideanSpace ℝ (Fin 3) → ℂ := fun v ↦
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, v⟫ : ℂ)) *
        trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α)) (2 * α * coordZ v)
  have hM_int_even : ∀ v, M_int (-v) = M_int v := fun v ↦ by
    dsimp [M_int]
    let e_neg : {n : ℤ × ℤ // n ≠ 0} ≃ {n : ℤ × ℤ // n ≠ 0} :=
      { toFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
        invFun := fun n ↦ ⟨-n.1, neg_ne_zero.mpr n.2⟩
        left_inv := fun n ↦ Subtype.ext (neg_neg n.1)
        right_inv := fun n ↦ Subtype.ext (neg_neg n.1) }
    rw [← e_neg.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hh : 0 < ‖recipVec2D Lx Ly n.1‖ := recipVec2D_norm_pos hLx hLy n.2
    have ha : 0 < ‖recipVec2D Lx Ly n.1‖ / (2 * α) := div_pos hh (by positivity)
    dsimp [e_neg]
    simp only [recipVec2D_neg, norm_neg, inner_neg_left, inner_neg_right, neg_neg, coordZ_neg]
    congr 1
    rw [trapezoidalTargetIntegral_eq_erfc ha, trapezoidalTargetIntegral_eq_erfc ha]
    congr 1
    ring_nf
  have hpol_int := cross_bilin_polarization_ring (fun i ↦ (q i : ℂ)) r r' M_int hM_int_even
  have hinner_eq : ∀ i j (n : {n : ℤ × ℤ // n ≠ 0}),
      ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ = ⟪recipVec2D Lx Ly n.1, r i - r j⟫ := fun i j n ↦ by
    rw [inner_eq_coord, inner_eq_coord]; simp [(hxy j).1, (hxy j).2]
  let M_re : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, v⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ (coordZ v)
  have hM_re_even : ∀ v, M_re (-v) = M_re v := fun v ↦ by
    dsimp [M_re]; refine tsum_congr fun n ↦ ?_
    simp only [inner_neg_right, Real.cos_neg, coordZ_neg, ewald2DKernelG_neg_z]
  have hpol_re := cross_bilin_polarization_ring q r r' M_re hM_re_even
  have hmodes_match :
      (((π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j * M_re (r i - r' j) : ℝ) : ℂ) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        ∑ i, ∑ j, (q i * q j : ℂ) * M_int (r i - r' j) := by
    have heq1 : ((ewald2DFourier Lx Ly α (qComb 1) rComb -
        ewald2DZeroMode Lx Ly α (qComb 1) rComb) -
      (ewald2DFourier Lx Ly α (qComb (-1)) rComb -
        ewald2DZeroMode Lx Ly α (qComb (-1)) rComb)) =
      (π / (2 * Lx * Ly)) * (4 * ∑ i, ∑ j, q i * q j * M_re (r i - r' j)) := by
      rw [ewald2DFourier_def, ewald2DFourier_def, hself_eq]
      simp_rw [← coordZ_sub]
      dsimp only [qComb, rComb] at hpol_re
      change (π / (2 * Lx * Ly) * (∑ i, ∑ j, qComb 1 i * qComb 1 j * M_re (rComb i - rComb j)) -
          α / √π * ∑ i, qComb (-1) i ^ 2 + ewald2DZeroMode Lx Ly α (qComb 1) rComb -
          ewald2DZeroMode Lx Ly α (qComb 1) rComb) -
        (π / (2 * Lx * Ly) * (∑ i, ∑ j, qComb (-1) i * qComb (-1) j * M_re (rComb i - rComb j)) -
          α / √π * ∑ i, qComb (-1) i ^ 2 + ewald2DZeroMode Lx Ly α (qComb (-1)) rComb -
          ewald2DZeroMode Lx Ly α (qComb (-1)) rComb) =
        π / (2 * Lx * Ly) * (4 * ∑ i, ∑ j, q i * q j * M_re (r i - r' j))
      linear_combination (π / (2 * Lx * Ly)) * hpol_re
    have heq2 : (((ewald2DFourier Lx Ly α (qComb 1) rComb -
        ewald2DZeroMode Lx Ly α (qComb 1) rComb) -
      (ewald2DFourier Lx Ly α (qComb (-1)) rComb -
        ewald2DZeroMode Lx Ly α (qComb (-1)) rComb) : ℝ) : ℂ) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        (4 * ∑ i, ∑ j, (q i * q j : ℂ) * M_int (r i - r' j)) := by
      push_cast
      rw [h1, hm1, h0_1, h0_m1]
      have hs_c : (∑ k, (qComb 1 k : ℂ) ^ 2) = ∑ k, (qComb (-1) k : ℂ) ^ 2 := by
        exact_mod_cast hself_eq
      rw [hs_c]
      simp_rw [← coordZ_sub]
      have hrew : ∀ s : ℝ,
          (∑ i, ∑ j, (qComb s i : ℂ) * (qComb s j : ℂ) * M_int (rComb i - rComb j)) =
          ∑ k₁, ∑ k₂, Fin.addCases (fun i ↦ (q i : ℂ)) (fun j ↦ (s : ℂ) * (q j : ℂ)) k₁ *
            Fin.addCases (fun i ↦ (q i : ℂ)) (fun j ↦ (s : ℂ) * (q j : ℂ)) k₂ *
            M_int (Fin.addCases r r' k₁ - Fin.addCases r r' k₂) := fun s ↦ by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [qComb, rComb, Fin.addCases_left]
          · exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [qComb, rComb, Fin.addCases_left, Fin.addCases_right, Complex.ofReal_mul]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_add, Fin.sum_univ_add]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [qComb, rComb, Fin.addCases_left, Fin.addCases_right, Complex.ofReal_mul]
          · exact Finset.sum_congr rfl fun j _ ↦ by
              simp only [qComb, rComb, Fin.addCases_right, Complex.ofReal_mul]
      have hrew1 : (∑ i, ∑ j, (qComb 1 i : ℂ) * (qComb 1 j : ℂ) * M_int (rComb i - rComb j)) =
          ∑ k₁, ∑ k₂, Fin.addCases (fun i ↦ (q i : ℂ)) (fun j ↦ (1 : ℂ) * (q j : ℂ)) k₁ *
            Fin.addCases (fun i ↦ (q i : ℂ)) (fun j ↦ (1 : ℂ) * (q j : ℂ)) k₂ *
            M_int (Fin.addCases r r' k₁ - Fin.addCases r r' k₂) := by
        simpa only [Complex.ofReal_one] using hrew 1
      have hrew2 : (∑ i, ∑ j, (qComb (-1) i : ℂ) * (qComb (-1) j : ℂ) *
            M_int (rComb i - rComb j)) =
          ∑ k₁, ∑ k₂, Fin.addCases (fun i ↦ (q i : ℂ)) (fun j ↦ (-1 : ℂ) * (q j : ℂ)) k₁ *
            Fin.addCases (fun i ↦ (q i : ℂ)) (fun j ↦ (-1 : ℂ) * (q j : ℂ)) k₂ *
            M_int (Fin.addCases r r' k₁ - Fin.addCases r r' k₂) := by
        simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hrew (-1)
      change (1 / (2 * (α : ℂ) * (Lx : ℂ) * (Ly : ℂ)) *
          (∑ i, ∑ j, (qComb 1 i : ℂ) * (qComb 1 j : ℂ) * M_int (rComb i - rComb j)) - _ + _ - _) -
        (1 / (2 * (α : ℂ) * (Lx : ℂ) * (Ly : ℂ)) *
          (∑ i, ∑ j, (qComb (-1) i : ℂ) * (qComb (-1) j : ℂ) * M_int (rComb i - rComb j)) -
          _ + _ - _) = _
      dsimp only at hpol_int
      rw [hrew1, hrew2]
      linear_combination (1 / (2 * α * Lx * Ly) : ℂ) * hpol_int
    rw [heq1] at heq2
    push_cast at heq2 ⊢
    linear_combination (1 / 4 : ℂ) * heq2
  have hz_eq := (cross_zero_mode_complex_integrable_and_eq hLx hLy hα hq
    (fun i ↦ coordZ (r i)) (fun j ↦ coordZ (r' j))).2
  rw [crossEwald2DFourier_def, Complex.ofReal_add]
  dsimp [M_re, M_int] at hmodes_match
  simp only [coordZ_sub] at hmodes_match
  rw [hmodes_match, hz_eq]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [hinner_eq i j n]

/-- Whole-line integral representation Eq. (3.12) (`\label{eq::40}`, `new.tex:616--628`) of the
$M$-truncated dielectric Fourier energy $U^{\mathrm{c}}_{\mathrm{Fourier}}$ with the $M$-truncated
phase factor $\Gamma_{ij}^M(t)$. -/
theorem ewaldDielectricFourier_eq_integral_form {Lx Ly H α γtop γbot : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α) (M : ℕ)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (ewaldDielectricFourier Lx Ly H α γtop γbot M q r : ℂ) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        (∑ i, ∑ j, (q i * q j : ℂ) *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
              ∫ t : ℝ,
                ((Real.exp (-((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + t ^ 2)) /
                    ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + t ^ 2) : ℝ) : ℂ) *
                  dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t) -
      (α / √π : ℂ) * (∑ i, (q i : ℂ) ^ 2) +
      (1 / (2 * α * Lx * Ly) : ℂ) *
        ∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
          (((Real.exp (-t ^ 2) : ℂ) *
              dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t -
            dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) 0) /
            (t : ℂ) ^ 2) := by
  -- 1. Integrability of `trapezoidalTargetIntegral` integrand for `a > 0`:
  have htarg_int : ∀ {a : ℝ}, 0 < a → ∀ b : ℝ,
      Integrable (fun t : ℝ ↦ ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Complex.I * (α : ℂ) * (b : ℂ) * (t : ℂ))) := fun {a} ha b ↦ by
    have hdom : Integrable (fun t : ℝ ↦ (1 / a ^ 2) * Real.exp (-t ^ 2)) :=
      ((integrable_exp_neg_mul_sq one_pos).congr (Eventually.of_forall fun t ↦ by simp)).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t ↦ ?_)
    have hce : ‖Complex.exp (2 * Complex.I * (α : ℂ) * (b : ℂ) * (t : ℂ))‖ = 1 := by
      have : 2 * Complex.I * (α : ℂ) * (b : ℂ) * (t : ℂ) =
          ((2 * α * b * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hce, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have he : Real.exp (-(a ^ 2 + t ^ 2)) ≤ Real.exp (-t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2)
          ≤ Real.exp (-t ^ 2) / a ^ 2 :=
            (div_le_div_of_nonneg_right he (by positivity)).trans
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos ha) (by nlinarith))
      _ = (1 / a ^ 2) * Real.exp (-t ^ 2) := by ring
  have htarg_val : ∀ (a b : ℝ),
      (∫ t : ℝ, ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Complex.I * (α : ℂ) * (b : ℂ) * (t : ℂ))) =
      trapezoidalTargetIntegral a (2 * α * b) := fun a b ↦ by
    rw [trapezoidalTargetIntegral_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    congr 1
    rw [show 2 * Complex.I * (α : ℂ) * (b : ℂ) * (t : ℂ) =
      Complex.I * ((2 * α * b : ℝ) : ℂ) * (t : ℂ) by push_cast; ring]
  -- 2. Summability over `n ≠ 0` of any `trapezoidalTargetIntegral` mode series:
  have hs_targ : ∀ (i j : Fin N) (b : ℝ), Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
        trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α)) (2 * α * b)) :=
    fun i j b ↦ by
      have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
      let hmin := 2 * π / max Lx Ly
      have hhmin : 0 < hmin := by dsimp [hmin]; positivity
      have hs_dom := (summable_exp_neg_mul_recipVec2D_div_norm hLx hLy
        (show 0 < hmin / (8 * α ^ 2) by positivity)).mul_left
        (4 * π * α * Real.exp (α ^ 2 * b ^ 2))
      refine Summable.of_norm (hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      let h := ‖recipVec2D Lx Ly n.1‖
      have hh_ge : hmin ≤ h := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
      have hh_pos : 0 < h := hhmin.trans_le hh_ge
      have ha : 0 < h / (2 * α) := div_pos hh_pos (by positivity)
      have hce : ‖Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hce, one_mul, trapezoidalTargetIntegral_eq_erfc ha, Complex.norm_real,
        Real.norm_eq_abs]
      have hpart : ∀ s : ℝ, s ^ 2 = 1 →
          Real.exp (s * (h / (2 * α)) * (2 * α * b)) *
            TauCeti.Real.erfc (h / (2 * α) + s * (2 * α * b) / 2) ≤
          2 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(hmin / (8 * α ^ 2)) * h) := fun s hs2 ↦ by
        have hexp_h : Real.exp (-(1 / (8 * α ^ 2)) * h ^ 2) ≤
            Real.exp (-(hmin / (8 * α ^ 2)) * h) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_right hh_ge (show 0 ≤ h / (8 * α ^ 2) by positivity)
          linarith [show -(1 / (8 * α ^ 2)) * h ^ 2 = -(h * (h / (8 * α ^ 2))) by ring,
            show -(hmin / (8 * α ^ 2)) * h = -(hmin * (h / (8 * α ^ 2))) by ring]
        rcases le_or_gt 0 (h / (2 * α) + s * (2 * α * b) / 2) with harg | harg
        · calc
            Real.exp (s * (h / (2 * α)) * (2 * α * b)) *
                TauCeti.Real.erfc (h / (2 * α) + s * (2 * α * b) / 2)
                ≤ Real.exp (s * (h / (2 * α)) * (2 * α * b)) *
                    Real.exp (-(h / (2 * α) + s * (2 * α * b) / 2) ^ 2) :=
                  mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq harg) (Real.exp_pos _).le
            _ = Real.exp (-(1 / (4 * α ^ 2)) * h ^ 2 - s ^ 2 * α ^ 2 * b ^ 2) := by
                  rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
            _ ≤ 2 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(1 / (8 * α ^ 2)) * h ^ 2) := by
                  have hle : Real.exp (-(1 / (4 * α ^ 2)) * h ^ 2 - s ^ 2 * α ^ 2 * b ^ 2) ≤
                      Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(1 / (8 * α ^ 2)) * h ^ 2) := by
                    rw [← Real.exp_add, hs2]
                    apply Real.exp_le_exp.mpr
                    have hp1 : 0 ≤ h ^ 2 / (8 * α ^ 2) := by positivity
                    have hp2 : 0 ≤ α ^ 2 * b ^ 2 := by positivity
                    linarith [show -(1 / (4 * α ^ 2)) * h ^ 2 =
                      -(1 / (8 * α ^ 2)) * h ^ 2 - h ^ 2 / (8 * α ^ 2) by ring]
                  linarith [mul_nonneg (Real.exp_pos (α ^ 2 * b ^ 2)).le
                    (Real.exp_pos (-(1 / (8 * α ^ 2)) * h ^ 2)).le]
            _ ≤ 2 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(hmin / (8 * α ^ 2)) * h) := by gcongr
        · have herfc2 : TauCeti.Real.erfc (h / (2 * α) + s * (2 * α * b) / 2) ≤ 2 :=
            (TauCeti.Real.erfc_lt_two _).le
          have hexp_neg : s * (h / (2 * α)) * (2 * α * b) ≤ -(1 / (8 * α ^ 2)) * h ^ 2 := by
            have h1 : s * α * b < -(h / (2 * α)) := by
              have harg' : h / (2 * α) + s * α * b < 0 := by
                have heq : h / (2 * α) + s * (2 * α * b) / 2 = h / (2 * α) + s * α * b := by ring
                rwa [← heq]
              linarith
            have hm := mul_le_mul_of_nonneg_left h1.le hh_pos.le
            have hl : h * (s * α * b) = α * (s * (h / (2 * α)) * (2 * α * b)) := by
              field_simp [hα.ne']
            have hr : h * -(h / (2 * α)) = α * (-h ^ 2 / (2 * α ^ 2)) := by
              field_simp [hα.ne']
            rw [hl, hr] at hm
            have hm' := le_of_mul_le_mul_left hm hα
            have hp : 0 ≤ h ^ 2 / (8 * α ^ 2) := by positivity
            linarith [show -h ^ 2 / (2 * α ^ 2) =
              -(1 / (8 * α ^ 2)) * h ^ 2 - 3 * (h ^ 2 / (8 * α ^ 2)) by ring]
          calc
            Real.exp (s * (h / (2 * α)) * (2 * α * b)) *
                TauCeti.Real.erfc (h / (2 * α) + s * (2 * α * b) / 2)
                ≤ Real.exp (-(1 / (8 * α ^ 2)) * h ^ 2) * 2 :=
                  mul_le_mul (Real.exp_le_exp.mpr hexp_neg) herfc2
                    (TauCeti.Real.erfc_pos _).le (Real.exp_pos _).le
            _ ≤ 2 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(1 / (8 * α ^ 2)) * h ^ 2) := by
                  have h1 : 1 ≤ Real.exp (α ^ 2 * b ^ 2) := Real.one_le_exp (by positivity)
                  nlinarith [Real.exp_pos (-(1 / (8 * α ^ 2)) * h ^ 2)]
            _ ≤ 2 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(hmin / (8 * α ^ 2)) * h) := by gcongr
      have hp1 := hpart 1 (by norm_num)
      have hp2 := hpart (-1) (by norm_num)
      simp only [one_mul, neg_one_mul] at hp1 hp2
      have hpos_all : 0 ≤ (π / (2 * (h / (2 * α)))) *
          (Real.exp (h / (2 * α) * (2 * α * b)) *
              TauCeti.Real.erfc (h / (2 * α) + 2 * α * b / 2) +
            Real.exp (-(h / (2 * α)) * (2 * α * b)) *
              TauCeti.Real.erfc (h / (2 * α) - 2 * α * b / 2)) :=
        mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le))
      rw [abs_of_nonneg hpos_all]
      have hsub_eq : h / (2 * α) - 2 * α * b / 2 = h / (2 * α) + -(2 * α * b) / 2 := by ring
      have hneg_m : -(h / (2 * α)) * (2 * α * b) = -(h / (2 * α) * (2 * α * b)) := by ring
      rw [hneg_m] at hp2
      rw [hsub_eq, hneg_m]
      have hsum_le : Real.exp (h / (2 * α) * (2 * α * b)) *
            TauCeti.Real.erfc (h / (2 * α) + 2 * α * b / 2) +
          Real.exp (-(h / (2 * α) * (2 * α * b))) *
            TauCeti.Real.erfc (h / (2 * α) + -(2 * α * b) / 2) ≤
          4 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(hmin / (8 * α ^ 2)) * h) := by linarith
      calc
        (π / (2 * (h / (2 * α)))) * _
            ≤ (π / (2 * (h / (2 * α)))) *
                (4 * Real.exp (α ^ 2 * b ^ 2) * Real.exp (-(hmin / (8 * α ^ 2)) * h)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 4 * π * α * Real.exp (α ^ 2 * b ^ 2) *
              (Real.exp (-(hmin / (8 * α ^ 2)) * h) / h) := by
              field_simp [hα.ne', hh_pos.ne']
  -- 3. Direct finite-sum assembly over `k ∈ Finset.range M`:
  rw [ewaldDielectricFourier_def, Complex.ofReal_add, Complex.ofReal_sum,
    ewald2DFourier_eq_integral_form hLx hLy hα q r]
  have hlayer_eq : ∀ k : ℕ,
      (((imageFactorPlus γtop γbot (k + 1) *
          crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosPlus H (r j) (k + 1)) +
        imageFactorMinus γtop γbot (k + 1) *
          crossEwald2DFourier Lx Ly α q r (fun j ↦ imagePosMinus H (r j) (k + 1)) : ℝ) : ℂ)) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        (∑ i, ∑ j, (q i * q j : ℂ) *
          ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
            (imageFactorMinus γtop γbot (k + 1) : ℂ) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)))))) +
      (1 / (2 * α * Lx * Ly) : ℂ) *
        ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
            (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
              (((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                1) / (t : ℂ) ^ 2)) +
          (imageFactorMinus γtop γbot (k + 1) : ℂ) *
            (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
              (((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                1) / (t : ℂ) ^ 2))) := fun k ↦ by
    have hp := crossEwald2DFourier_eq_integral_form hLx hLy hα hq r
      (fun j ↦ imagePosPlus H (r j) (k + 1))
      (fun j ↦ ⟨coordX_imagePosPlus _ _ _, coordY_imagePosPlus _ _ _⟩)
    have hm := crossEwald2DFourier_eq_integral_form hLx hLy hα hq r
      (fun j ↦ imagePosMinus H (r j) (k + 1))
      (fun j ↦ ⟨coordX_imagePosMinus _ _ _, coordY_imagePosMinus _ _ _⟩)
    simp only [coordZ_imagePosPlus, coordZ_imagePosMinus] at hp hm
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, hp, hm]
    have hcomb_ij :
        (imageFactorPlus γtop γbot (k + 1) : ℂ) *
            (∑ i, ∑ j, (q i * q j : ℂ) *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
          (imageFactorMinus γtop γbot (k + 1) : ℂ) *
            (∑ i, ∑ j, (q i * q j : ℂ) *
              ∑' n : {n : ℤ × ℤ // n ≠ 0},
                Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)))) =
        ∑ i, ∑ j, (q i * q j : ℂ) *
          ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
            (imageFactorMinus γtop γbot (k + 1) : ℂ) *
              (∑' n : {n : ℤ × ℤ // n ≠ 0},
                Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1))))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination (1 / (2 * α * Lx * Ly) : ℂ) * hcomb_ij
  simp_rw [hlayer_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Match the `n ≠ 0` mode part:
  have hmodes_all :
      (∑ i, ∑ j, (q i * q j : ℂ) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
            trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
              (2 * α * (coordZ (r i) - coordZ (r j)))) +
      (∑ k ∈ Finset.range M, ∑ i, ∑ j, (q i * q j : ℂ) *
        ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                  (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
          (imageFactorMinus γtop γbot (k + 1) : ℂ) *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                  (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)))))) =
      ∑ i, ∑ j, (q i * q j : ℂ) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
            ∫ t : ℝ,
              ((Real.exp (-((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + t ^ 2)) /
                  ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + t ^ 2) : ℝ) : ℂ) *
                dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t := by
    rw [Finset.sum_comm (s := Finset.range M), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.range M), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    have hs_fin : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        ∑ k ∈ Finset.range M,
          ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
              (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                  (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
            (imageFactorMinus γtop γbot (k + 1) : ℂ) *
              (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                  (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)))))) :=
      (summable_and_tsum_finset_sum _ fun k _ ↦
        ((hs_targ i j _).mul_left _).add ((hs_targ i j _).mul_left _)).1
    have htsum_k : (∑ k ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                  (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
          (imageFactorMinus γtop γbot (k + 1) : ℂ) *
            (∑' n : {n : ℤ × ℤ // n ≠ 0},
              Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                  (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)))))) =
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          ∑ k ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
                (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1)))) +
              (imageFactorMinus γtop γbot (k + 1) : ℂ) *
                (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
                  trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                    (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1))))) := by
      rw [(summable_and_tsum_finset_sum _ fun k _ ↦
        ((hs_targ i j _).mul_left _).add ((hs_targ i j _).mul_left _)).2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [((hs_targ i j _).mul_left _).tsum_add ((hs_targ i j _).mul_left _),
        tsum_mul_left, tsum_mul_left]
    rw [htsum_k, ← (hs_targ i j (coordZ (r i) - coordZ (r j))).tsum_add hs_fin]
    refine tsum_congr fun n ↦ ?_
    let a := ‖recipVec2D Lx Ly n.1‖ / (2 * α)
    have ha : 0 < a := div_pos (recipVec2D_norm_pos hLx hLy n.2) (by positivity)
    let f0 : ℝ → ℂ := fun t ↦ ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Complex.I * (α : ℂ) * ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ))
    let fk : ℕ → ℝ → ℂ := fun k t ↦
      (imageFactorPlus γtop γbot (k + 1) : ℂ) *
          (((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) *
              ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ))) +
        (imageFactorMinus γtop γbot (k + 1) : ℂ) *
          (((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) *
              ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)))
    have hf0 : Integrable f0 := htarg_int ha _
    have hfk : ∀ k, Integrable (fk k) := fun k ↦
      ((htarg_int ha _).const_mul _).add ((htarg_int ha _).const_mul _)
    have hint_eq : (∫ t : ℝ,
          ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
            dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t) =
        trapezoidalTargetIntegral a (2 * α * (coordZ (r i) - coordZ (r j))) +
          ∑ k ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
                trapezoidalTargetIntegral a
                  (2 * α * (coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1))) +
              (imageFactorMinus γtop γbot (k + 1) : ℂ) *
                trapezoidalTargetIntegral a
                  (2 * α * (coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1)))) := by
      have hpt : (fun t : ℝ ↦ ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
            dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t) =
          fun t : ℝ ↦ f0 t + ∑ k ∈ Finset.range M, fk k t := by
        ext t
        dsimp [f0, fk]
        rw [dielectricGammaTrunc_def, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hsum_fk := integrable_and_integral_finset_sum_local (Finset.range M) (f := fk)
        fun k _ ↦ hfk k
      rw [hpt, integral_add hf0 hsum_fk.1, hsum_fk.2, ← htarg_val]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [fk]
      rw [integral_add ((htarg_int ha _).const_mul _) ((htarg_int ha _).const_mul _),
        integral_const_mul, integral_const_mul, htarg_val, htarg_val]
    change _ = Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
      (∫ t : ℝ, ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
        dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t)
    rw [hint_eq, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- Match the zero-mode integral part:
  have hzero_all :
      (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
          (((Real.exp (-t ^ 2) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ)) - 1) / (t : ℂ) ^ 2)) +
      (∑ k ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
            (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
              (((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                1) / (t : ℂ) ^ 2)) +
          (imageFactorMinus γtop γbot (k + 1) : ℂ) *
            (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
              (((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                1) / (t : ℂ) ^ 2)))) =
      ∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
        (((Real.exp (-t ^ 2) : ℂ) *
            dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) t -
          dielectricGammaTrunc H α γtop γbot M (coordZ (r i)) (coordZ (r j)) 0) /
          (t : ℂ) ^ 2) := by
    let z0 : ℝ → ℂ := fun t ↦ ∑ i, ∑ j, (q i * q j : ℂ) *
      (((Real.exp (-t ^ 2) : ℂ) *
          Complex.exp (2 * Complex.I * (α : ℂ) * ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) *
            (t : ℂ)) - 1) / (t : ℂ) ^ 2)
    let zk : ℕ → ℝ → ℂ := fun k t ↦
      (imageFactorPlus γtop γbot (k + 1) : ℂ) *
          (∑ i, ∑ j, (q i * q j : ℂ) *
            (((Real.exp (-t ^ 2) : ℂ) *
                Complex.exp (2 * Complex.I * (α : ℂ) *
                  ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
              1) / (t : ℂ) ^ 2)) +
        (imageFactorMinus γtop γbot (k + 1) : ℂ) *
          (∑ i, ∑ j, (q i * q j : ℂ) *
            (((Real.exp (-t ^ 2) : ℂ) *
                Complex.exp (2 * Complex.I * (α : ℂ) *
                  ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
              1) / (t : ℂ) ^ 2))
    have hz0_int : Integrable z0 :=
      (cross_zero_mode_complex_integrable_and_eq hLx hLy hα hq _ _).1
    have hzk_int : ∀ k, Integrable (zk k) := fun k ↦
      (((cross_zero_mode_complex_integrable_and_eq hLx hLy hα hq _ _).1).const_mul _).add
        (((cross_zero_mode_complex_integrable_and_eq hLx hLy hα hq _ _).1).const_mul _)
    have hsum_zk_int := integrable_and_integral_finset_sum_local (Finset.range M) (f := zk)
      fun k _ ↦ hzk_int k
    have hsum_zk : (∑ k ∈ Finset.range M,
        ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
            (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
              (((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                1) / (t : ℂ) ^ 2)) +
          (imageFactorMinus γtop γbot (k + 1) : ℂ) *
            (∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
              (((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                1) / (t : ℂ) ^ 2)))) =
        ∫ t : ℝ, ∑ k ∈ Finset.range M, zk k t := by
      rw [hsum_zk_int.2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [zk]
      rw [integral_add
        (((cross_zero_mode_complex_integrable_and_eq hLx hLy hα hq
          (fun i ↦ coordZ (r i)) (fun j ↦ imageZPlus H (coordZ (r j)) (k + 1))).1).const_mul
          (imageFactorPlus γtop γbot (k + 1) : ℂ))
        (((cross_zero_mode_complex_integrable_and_eq hLx hLy hα hq
          (fun i ↦ coordZ (r i)) (fun j ↦ imageZMinus H (coordZ (r j)) (k + 1))).1).const_mul
          (imageFactorMinus γtop γbot (k + 1) : ℂ)),
        integral_const_mul, integral_const_mul]
    change (∫ t : ℝ, z0 t) + _ = _
    rw [hsum_zk, ← integral_add hz0_int hsum_zk_int.1]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [z0, zk]
    by_cases ht : t = 0
    · subst ht; simp
    · simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range M), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.range M), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dielectricGammaTrunc_def, dielectricGammaTrunc_def]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hnum : (Real.exp (-t ^ 2) : ℂ) *
          (Complex.exp (2 * Complex.I * (α : ℂ) * ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) *
            (t : ℂ)) + ∑ k ∈ Finset.range M,
              ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) +
                (imageFactorMinus γtop γbot (k + 1) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)))) -
          (1 + ∑ k ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (k + 1) : ℂ) +
              (imageFactorMinus γtop γbot (k + 1) : ℂ))) =
          ((Real.exp (-t ^ 2) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) * ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) *
              (t : ℂ)) - 1) +
          ∑ k ∈ Finset.range M,
            ((imageFactorPlus γtop γbot (k + 1) : ℂ) *
                ((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZPlus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                  1) +
              (imageFactorMinus γtop γbot (k + 1) : ℂ) *
                ((Real.exp (-t ^ 2) : ℂ) *
                  Complex.exp (2 * Complex.I * (α : ℂ) *
                    ((coordZ (r i) - imageZMinus H (coordZ (r j)) (k + 1) : ℝ) : ℂ) * (t : ℂ)) -
                  1)) := by
        rw [mul_add, Finset.mul_sum]
        have hsub_s : ∀ (a b : ℂ) (f g : ℕ → ℂ),
            (a + ∑ k ∈ Finset.range M, f k) - (b + ∑ k ∈ Finset.range M, g k) =
              (a - b) + ∑ k ∈ Finset.range M, (f k - g k) := fun a b f g ↦ by
          rw [Finset.sum_sub_distrib]; ring
        rw [hsub_s]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hnum, add_div, Finset.sum_div, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp only [div_eq_mul_inv]
        ring
  linear_combination (1 / (2 * α * Lx * Ly) : ℂ) * hmodes_all +
    (1 / (2 * α * Lx * Ly) : ℂ) * hzero_all

end Papers.arxiv_2405_06333

end

end
