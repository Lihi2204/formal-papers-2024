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

public import Papers.arxiv_2405_06333.Ewald2DSummation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ewald2D Integral Form, ELC Decay, and Exact Ewald3D Decomposition

This module formalizes the first half of Section 2.2 (`arXiv:2405.06333v1`, `new.tex:289--355`):
1. Whole-line integral form of $U_{\mathrm{Fourier}}$.
2. Boundary divergence counterexample for $U_{\mathrm{ELC}}$ at $L_z = H$ (`new.tex:320, 329`).
3. Sharp exponential decay of $U_{\mathrm{ELC}}$.
4. Exact decomposition $U_{\mathrm{Fourier}}(\Omega_{\mathrm{Q2D}}) =
   U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}}) + U_{\mathrm{IBC}} + U_{\mathrm{ELC}} +
   U_{\mathrm{err}}$.

## Main declarations

- `Papers.arxiv_2405_06333.ewald2DFourier_eq_integral_form`: Eq. (2.12).
- `Papers.arxiv_2405_06333.not_summable_elc_at_boundary_Lz_eq_H`: boundary divergence at
  $L_z = H$.
- `Papers.arxiv_2405_06333.elcEnergy_isBigO`: asymptotic exponential decay of $U_{\mathrm{ELC}}$.
- `Papers.arxiv_2405_06333.ewaldReformulationErr`: trapezoidal quadrature remainder
  $U_{\mathrm{err}}$.
- `Papers.arxiv_2405_06333.ewald2DFourier_eq_ewald3D_add_corrections`: Eq. (2.14) / Eq. (2.18).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Structure factor identities and integral form of Ewald2D Fourier energy -/

/-- Pairwise cosine expansion of the squared modulus of the charge structure factor:
$\|\rho(\bm{k})\|^2 = \sum_{i,j} q_i q_j \cos(\bm{k} \cdot (\bm{r}_i - \bm{r}_j))$. -/
theorem norm_sq_structureFactor (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖structureFactor k q r‖ ^ 2 = ∑ i, ∑ j, q i * q j * Real.cos ⟪k, r i - r j⟫ := by
  have hsq : ‖structureFactor k q r‖ ^ 2 =
      ((structureFactor k q r) * starRingEnd ℂ (structureFactor k q r)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, structureFactor_def, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
  have hprod : (q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ)) *
      ((q j : ℂ) * Complex.exp (-Complex.I * (⟪k, r j⟫ : ℂ))) =
      ((q i * q j : ℝ) : ℂ) *
        Complex.exp ((⟪k, r i - r j⟫ : ℂ) * Complex.I) := by
    have hmul : (q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ)) *
        ((q j : ℂ) * Complex.exp (-Complex.I * (⟪k, r j⟫ : ℂ))) =
        ((q i * q j : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ)) *
            Complex.exp (-Complex.I * (⟪k, r j⟫ : ℂ))) := by push_cast; ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right]
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Triangle inequality bound $\|\rho(\bm{k})\| \le \sum_i |q_i|$. -/
theorem norm_structureFactor_le (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖structureFactor k q r‖ ≤ ∑ i, |q i| := by
  rw [structureFactor_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hce : ‖Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hce, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Squared modulus bound $\|\rho(\bm{k})\|^2 \le (\sum_i |q_i|)^2$. -/
theorem norm_sq_structureFactor_le (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖structureFactor k q r‖ ^ 2 ≤ (∑ i, |q i|) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_structureFactor_le k q r) 2

/-- Whole-line integral representation of the Ewald2D Fourier energy (`\label{eq:ewald2d-intform1}`,
`new.tex:307--316`). -/
theorem ewald2DFourier_eq_integral_form {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (ewald2DFourier Lx Ly α q r : ℂ) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        (∑ i, ∑ j, (q i * q j : ℂ) *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
              trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
                (2 * α * (coordZ (r i) - coordZ (r j)))) -
      (α / √π : ℂ) * (∑ i, (q i : ℂ) ^ 2) +
      (1 / (2 * α * Lx * Ly) : ℂ) *
        ∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
          (((Real.exp (-t ^ 2) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ)) - 1) /
            (t : ℂ) ^ 2) := by
  rw [ewald2DFourier_complex_eq hLx hLy hα, ewald2DZeroMode_eq_integral hα]
  congr 2
  have hterm : ∀ (i j : Fin N) (n : {n : ℤ × ℤ // n ≠ 0}),
      Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) *
        trapezoidalTargetIntegral (‖recipVec2D Lx Ly n.1‖ / (2 * α))
          (2 * α * (coordZ (r i) - coordZ (r j))) =
      ((π * α : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) /
          (‖recipVec2D Lx Ly n.1‖ : ℂ) *
          (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ (coordZ (r i) - coordZ (r j)) : ℂ)) := by
    intro i j n
    let h := ‖recipVec2D Lx Ly n.1‖
    let z := coordZ (r i) - coordZ (r j)
    have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
    have ha : 0 < h / (2 * α) := div_pos hh (by positivity)
    rw [trapezoidalTargetIntegral_eq_erfc ha]
    have hreal : (π / (2 * (h / (2 * α)))) *
        (Real.exp (h / (2 * α) * (2 * α * z)) * TauCeti.Real.erfc (h / (2 * α) + 2 * α * z / 2) +
          Real.exp (-(h / (2 * α)) * (2 * α * z)) *
            TauCeti.Real.erfc (h / (2 * α) - 2 * α * z / 2)) =
        (π * α) * (ewald2DKernelG α h z / h) := by
      rw [ewald2DKernelG_def]
      have e1 : h / (2 * α) * (2 * α * z) = h * z := by field_simp [hα.ne']
      have e2 : -(h / (2 * α)) * (2 * α * z) = -h * z := by field_simp [hα.ne']
      have e3 : 2 * α * z / 2 = α * z := by ring
      rw [e1, e2, e3]
      field_simp [hα.ne', hh.ne']
    change Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) * _ =
      ((π * α : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) /
          (h : ℂ) * (ewald2DKernelG α h z : ℂ))
    rw [hreal]
    push_cast
    ring
  simp_rw [hterm, tsum_mul_left]
  simp_rw [← mul_assoc, mul_comm _ ((π * α : ℝ) : ℂ), mul_assoc, ← Finset.mul_sum]
  generalize (∑ i, ∑ j, (q i * q j : ℂ) *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, r i - r j⟫ : ℂ)) /
        (‖recipVec2D Lx Ly n.1‖ : ℂ) *
        (ewald2DKernelG α ‖recipVec2D Lx Ly n.1‖ (coordZ (r i) - coordZ (r j)) : ℂ)) = S
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hLxc : (Lx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLx.ne'
  have hLyc : (Ly : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLy.ne'
  push_cast
  field_simp [hαc, hLxc, hLyc]

/-! ### 2. Boundary divergence counterexample at $L_z = H$ -/

/-- At the boundary value $L_z = H > 0$ permitted by the literal hypothesis $L_z \ge H$ of
Theorem 2.1 (`new.tex:320`), a charge-neutral pair of opposite charges placed on the slab
boundaries $z_1 = H$ and $z_2 = 0$ causes the inner $\bm{h} \neq \bm{0}$ reciprocal-lattice series
of $U_{\mathrm{ELC}}$ (`new.tex:329`) to diverge. Strict vacuum padding $L_z > H$ (or open-slab
confinement $z_i \in (0, H)$) is therefore required for absolute convergence. -/
theorem not_summable_elc_at_boundary_Lz_eq_H {Lx Ly H : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hH : 0 < H) :
    ∃ (q : Fin 2 → ℝ) (r : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      IsChargeNeutral q ∧ InClosedSlab H r ∧ PairwiseDistinctMod2D Lx Ly r ∧
        q 0 * q 1 ≠ 0 ∧
        ¬ Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
            let h := recipVec2D Lx Ly n.1
            Real.cos ⟪h, r 0 - r 1⟫ / ‖h‖ *
              (Real.cosh (‖h‖ * (coordZ (r 0) - coordZ (r 1))) /
                (1 - Real.exp (‖h‖ * H)))) := by
  let q : Fin 2 → ℝ := ![1, -1]
  let r : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![vec3 0 0 H, vec3 0 0 0]
  refine ⟨q, r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isChargeNeutral_iff, Fin.sum_univ_two]
    simp [q]
  · rw [inClosedSlab_iff]
    intro i
    fin_cases i <;> simp [r, hH.le]
  · rw [pairwiseDistinctMod2D_iff]
    intro i j n hne h0
    rcases eq_or_ne i j with rfl | hij
    · have hn0 : n ≠ 0 := fun hn ↦ hne ⟨rfl, hn⟩
      have hshift : latticeShift2D Lx Ly n = 0 := by simpa using h0
      have hx : (n.1 : ℝ) * Lx = 0 := by simpa using congrArg coordX hshift
      have hy : (n.2 : ℝ) * Ly = 0 := by simpa using congrArg coordY hshift
      have hn1 : n.1 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hLx.ne')
      have hn2 : n.2 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hLy.ne')
      exact hn0 (Prod.ext hn1 hn2)
    · have hz : coordZ (r i - r j + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      simp only [coordZ_add, coordZ_sub, coordZ_latticeShift2D, add_zero] at hz
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · simp [r] at hz; linarith
      · simp [r] at hz; linarith
      · exact hij rfl
  · simp [q]
  · intro hs
    let ι : ℕ → {n : ℤ × ℤ // n ≠ 0} := fun k ↦
      ⟨(((k : ℤ) + 1), 0), fun h ↦ by
        have : (k : ℤ) + 1 = 0 := congrArg Prod.fst h
        omega⟩
    have hι_inj : Function.Injective ι := by
      intro k₁ k₂ h
      have h1 : (k₁ : ℤ) + 1 = (k₂ : ℤ) + 1 := congrArg (fun x ↦ x.1.1) h
      omega
    have hsub : Summable (fun k : ℕ ↦ -((fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, r 0 - r 1⟫ / ‖h‖ *
          (Real.cosh (‖h‖ * (coordZ (r 0) - coordZ (r 1))) /
            (1 - Real.exp (‖h‖ * H)))) (ι k))) :=
      (hs.comp_injective hι_inj).neg
    have hdom : ∀ k : ℕ, (Lx / (4 * π)) * (((k : ℝ) + 1)⁻¹) ≤
        -((fun n : {n : ℤ × ℤ // n ≠ 0} ↦
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r 0 - r 1⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r 0) - coordZ (r 1))) /
              (1 - Real.exp (‖h‖ * H)))) (ι k)) := by
      intro k
      let hk_norm : ℝ := 2 * π * ((k : ℝ) + 1) / Lx
      have hhk_pos : 0 < hk_norm := by dsimp [hk_norm]; positivity
      have hvec : recipVec2D Lx Ly (ι k).1 = vec3 hk_norm 0 0 := by
        apply ext_coord <;> simp [ι, hk_norm]
      have hnorm : ‖recipVec2D Lx Ly (ι k).1‖ = hk_norm := by
        rw [hvec]
        have hsq : ‖vec3 hk_norm 0 0‖ ^ 2 = hk_norm ^ 2 := by
          rw [norm_sq_vec3]; ring
        nlinarith [norm_nonneg (vec3 hk_norm 0 0)]
      have hinner : ⟪recipVec2D Lx Ly (ι k).1, r 0 - r 1⟫ = 0 := by
        rw [hvec, inner_eq_coord]
        simp [r]
      have hz01 : coordZ (r 0) - coordZ (r 1) = H := by simp [r]
      dsimp only
      rw [hinner, Real.cos_zero, hnorm, hz01]
      let u : ℝ := hk_norm * H
      have hu : 0 < u := mul_pos hhk_pos hH
      have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
      have hcosh_ge : Real.exp u / 2 ≤ Real.cosh u := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-u)]
      have hden_pos : 0 < Real.exp u - 1 := sub_pos.mpr hexp_gt
      have hden_le : Real.exp u - 1 ≤ Real.exp u := by linarith
      have hrew : -(1 / hk_norm * (Real.cosh u / (1 - Real.exp u))) =
          (1 / hk_norm) * (Real.cosh u / (Real.exp u - 1)) := by
        have hne : 1 - Real.exp u ≠ 0 := by linarith
        field_simp [hhk_pos.ne', hne, hden_pos.ne']
        ring
      change (Lx / (4 * π)) * ((k : ℝ) + 1)⁻¹ ≤ -(1 / hk_norm * (Real.cosh u / (1 - Real.exp u)))
      rw [hrew]
      have hfrac : (1 : ℝ) / 2 ≤ Real.cosh u / (Real.exp u - 1) := by
        rw [div_le_div_iff₀ two_pos hden_pos]
        linarith
      calc
        (Lx / (4 * π)) * ((k : ℝ) + 1)⁻¹
            = (1 / hk_norm) * (1 / 2) := by
              dsimp [hk_norm]
              field_simp [hLx.ne', pi_pos.ne']
              ring
        _ ≤ (1 / hk_norm) * (Real.cosh u / (Real.exp u - 1)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hharm_sum : Summable (fun k : ℕ ↦ (Lx / (4 * π)) * (((k : ℝ) + 1)⁻¹)) :=
      hsub.of_nonneg_of_le (fun k ↦ by positivity) hdom
    have hinv_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
      have h1 := hharm_sum.mul_left ((4 * π) / Lx)
      refine h1.congr fun k ↦ ?_
      push_cast
      field_simp [hLx.ne', pi_pos.ne']
    have hnat_inv : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
      (summable_nat_add_iff 1).mp hinv_sum
    exact Real.not_summable_natCast_inv hnat_inv

/-! ### 3. Summability and sharp exponential decay of $U_{\mathrm{ELC}}$ -/

/-- Absolute summability of the inner $\bm{h} \neq \bm{0}$ series of $U_{\mathrm{ELC}}$ whenever
$|z| < L_z$. -/
theorem summable_elc_modes {Lx Ly Lz z : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hz : |z| < Lz)
    (δ : EuclideanSpace ℝ (Fin 3)) :
    Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, δ⟫ / ‖h‖ * (Real.cosh (‖h‖ * z) / (1 - Real.exp (‖h‖ * Lz)))) := by
  have hLz : 0 < Lz := (abs_nonneg z).trans_lt hz
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  let hmin : ℝ := 2 * π / max Lx Ly
  have hhmin : 0 < hmin := by dsimp [hmin]; positivity
  have hden0 : 0 < 1 - Real.exp (-hmin * Lz) := by
    have : Real.exp (-hmin * Lz) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hs := (summable_exp_neg_mul_recipVec2D_div_norm hLx hLy (sub_pos.mpr hz)).mul_left
    (1 / (1 - Real.exp (-hmin * Lz)))
  refine Summable.of_abs (hs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
  dsimp only
  let h := ‖recipVec2D Lx Ly n.1‖
  have hh_ge : hmin ≤ h := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
  have hh_pos : 0 < h := hhmin.trans_le hh_ge
  have hexp_gt : 1 < Real.exp (h * Lz) := Real.one_lt_exp_iff.mpr (by positivity)
  have hcosh_le : Real.cosh (h * z) ≤ Real.exp (h * |z|) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (h * z) ≤ Real.exp (h * |z|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self z) hh_pos.le)
    have h2 : Real.exp (-(h * z)) ≤ Real.exp (h * |z|) := by
      have : -(h * z) ≤ h * |z| := by
        have := neg_le_abs z
        nlinarith
      exact Real.exp_le_exp.mpr this
    linarith
  have hden_ge : Real.exp (h * Lz) * (1 - Real.exp (-hmin * Lz)) ≤ Real.exp (h * Lz) - 1 := by
    have he1 : Real.exp (-h * Lz) ≤ Real.exp (-hmin * Lz) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod : Real.exp (h * Lz) * Real.exp (-h * Lz) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (h * Lz)]
  rw [abs_mul, abs_div, abs_div, abs_of_pos hh_pos, abs_of_pos (Real.cosh_pos _),
    abs_of_neg (by linarith : 1 - Real.exp (h * Lz) < 0), neg_sub]
  have hcos : |Real.cos ⟪recipVec2D Lx Ly n.1, δ⟫| / h ≤ 1 / h :=
    div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh_pos.le
  have hratio : Real.cosh (h * z) / (Real.exp (h * Lz) - 1) ≤
      Real.exp (-(Lz - |z|) * h) / (1 - Real.exp (-hmin * Lz)) := by
    calc
      Real.cosh (h * z) / (Real.exp (h * Lz) - 1)
          ≤ Real.exp (h * |z|) / (Real.exp (h * Lz) * (1 - Real.exp (-hmin * Lz))) := by
            exact div_le_div₀ (Real.exp_pos _).le hcosh_le (by positivity) hden_ge
      _ = (Real.exp (h * |z|) / Real.exp (h * Lz)) / (1 - Real.exp (-hmin * Lz)) :=
            div_mul_eq_div_div _ _ _
      _ = Real.exp (-(Lz - |z|) * h) / (1 - Real.exp (-hmin * Lz)) := by
            rw [← Real.exp_sub]; congr 2; ring
  calc
    |Real.cos ⟪recipVec2D Lx Ly n.1, δ⟫| / h * (Real.cosh (h * z) / (Real.exp (h * Lz) - 1))
        ≤ (1 / h) * (Real.exp (-(Lz - |z|) * h) / (1 - Real.exp (-hmin * Lz))) :=
          mul_le_mul hcos hratio (by positivity) (by positivity)
    _ = 1 / (1 - Real.exp (-hmin * Lz)) * (Real.exp (-(Lz - |z|) * h) / h) := by ring

/-- Quantitative exponential upper bound on $|U_{\mathrm{ELC}}|$ for $L_z \ge \max(1, H + 1)$ and
particles confined to $[0, H]$. -/
theorem abs_elcEnergy_le {Lx Ly Lz H : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz1 : 1 ≤ Lz) (hLzH : H + 1 ≤ Lz) {N : ℕ} (q : Fin N → ℝ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    |elcEnergy Lx Ly Lz q r| ≤
      ((2 * π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
        (Real.exp (2 * π / max Lx Ly) / (1 - Real.exp (-(2 * π / max Lx Ly)))) *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) *
      Real.exp (-2 * π * (Lz - H) / max Lx Ly) := by
  have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
  let hmin : ℝ := 2 * π / max Lx Ly
  have hhmin : 0 < hmin := by dsimp [hmin]; positivity
  have hden0 : 0 < 1 - Real.exp (-hmin) := by
    have : Real.exp (-hmin) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let S1 : ℝ := ∑' n : {n : ℤ × ℤ // n ≠ 0},
    Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖
  have hs1 : Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) :=
    summable_exp_neg_mul_recipVec2D_div_norm hLx hLy one_pos
  have hS1_nn : 0 ≤ S1 := tsum_nonneg fun n ↦ div_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let K : ℝ := (Real.exp hmin / (1 - Real.exp (-hmin))) * S1 *
    Real.exp (-2 * π * (Lz - H) / max Lx Ly)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hij_le : ∀ i j : Fin N,
      |∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz)))| ≤
        K := by
    intro i j
    let z := coordZ (r i) - coordZ (r j)
    have hzH : |z| ≤ H := abs_coordZ_sub_le hr i j
    have hzLz : |z| < Lz := by linarith
    have hs_ij := summable_elc_modes hLx hLy hzLz (r i - r j)
    have hmode_le : ∀ n : {n : ℤ × ℤ // n ≠ 0},
        |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            (Real.cosh (‖recipVec2D Lx Ly n.1‖ * z) /
              (1 - Real.exp (‖recipVec2D Lx Ly n.1‖ * Lz)))| ≤
          ((Real.exp hmin / (1 - Real.exp (-hmin))) *
            Real.exp (-2 * π * (Lz - H) / max Lx Ly)) *
            (Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) := by
      intro n
      let h := ‖recipVec2D Lx Ly n.1‖
      have hh_ge : hmin ≤ h := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
      have hh_pos : 0 < h := hhmin.trans_le hh_ge
      have hexp_gt : 1 < Real.exp (h * Lz) := Real.one_lt_exp_iff.mpr (by positivity)
      have hcosh_le : Real.cosh (h * z) ≤ Real.exp (h * H) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (h * z) ≤ Real.exp (h * H) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self z).trans hzH) hh_pos.le)
        have h2 : Real.exp (-(h * z)) ≤ Real.exp (h * H) :=
          Real.exp_le_exp.mpr (by nlinarith [neg_le_abs z])
        linarith
      have hden_ge : Real.exp (h * Lz) * (1 - Real.exp (-hmin)) ≤ Real.exp (h * Lz) - 1 := by
        have he1 : Real.exp (-h * Lz) ≤ Real.exp (-hmin) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hprod : Real.exp (h * Lz) * Real.exp (-h * Lz) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        nlinarith [Real.exp_pos (h * Lz)]
      have hexp_split : Real.exp (-(Lz - H) * h) ≤
          Real.exp hmin * Real.exp (-2 * π * (Lz - H) / max Lx Ly) * Real.exp (-1 * h) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul : (Lz - H - 1) * hmin ≤ (Lz - H - 1) * h :=
          mul_le_mul_of_nonneg_left hh_ge (by linarith)
        have hhmin_rew : -2 * π * (Lz - H) / max Lx Ly = -(Lz - H) * hmin := by
          dsimp [hmin]; ring
        rw [hhmin_rew]
        linarith
      rw [abs_mul, abs_div, abs_div, abs_of_pos hh_pos, abs_of_pos (Real.cosh_pos _),
        abs_of_neg (by linarith : 1 - Real.exp (h * Lz) < 0), neg_sub]
      have hcos : |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h ≤ 1 / h :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh_pos.le
      have hratio : Real.cosh (h * z) / (Real.exp (h * Lz) - 1) ≤
          Real.exp (-(Lz - H) * h) / (1 - Real.exp (-hmin)) := by
        calc
          Real.cosh (h * z) / (Real.exp (h * Lz) - 1)
              ≤ Real.exp (h * H) / (Real.exp (h * Lz) * (1 - Real.exp (-hmin))) :=
                div_le_div₀ (Real.exp_pos _).le hcosh_le (by positivity) hden_ge
          _ = (Real.exp (h * H) / Real.exp (h * Lz)) / (1 - Real.exp (-hmin)) :=
                div_mul_eq_div_div _ _ _
          _ = Real.exp (-(Lz - H) * h) / (1 - Real.exp (-hmin)) := by
                rw [← Real.exp_sub]; congr 2; ring
      calc
        |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫| / h *
            (Real.cosh (h * z) / (Real.exp (h * Lz) - 1))
            ≤ (1 / h) * (Real.exp (-(Lz - H) * h) / (1 - Real.exp (-hmin))) :=
              mul_le_mul hcos hratio (by positivity) (by positivity)
        _ ≤ (1 / h) *
              ((Real.exp hmin * Real.exp (-2 * π * (Lz - H) / max Lx Ly) * Real.exp (-1 * h)) /
                (1 - Real.exp (-hmin))) := by
              gcongr
        _ = ((Real.exp hmin / (1 - Real.exp (-hmin))) *
              Real.exp (-2 * π * (Lz - H) / max Lx Ly)) *
              (Real.exp (-1 * h) / h) := by ring
    calc
      |∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            (Real.cosh (‖recipVec2D Lx Ly n.1‖ * z) /
              (1 - Real.exp (‖recipVec2D Lx Ly n.1‖ * Lz)))|
          ≤ ∑' n : {n : ℤ × ℤ // n ≠ 0},
              |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
                (Real.cosh (‖recipVec2D Lx Ly n.1‖ * z) /
                  (1 - Real.exp (‖recipVec2D Lx Ly n.1‖ * Lz)))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_ij.norm
      _ ≤ ∑' n : {n : ℤ × ℤ // n ≠ 0},
            ((Real.exp hmin / (1 - Real.exp (-hmin))) *
              Real.exp (-2 * π * (Lz - H) / max Lx Ly)) *
              (Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖) :=
            Summable.tsum_le_tsum hmode_le hs_ij.abs (hs1.mul_left _)
      _ = K := by rw [tsum_mul_left]; dsimp [K, S1]; ring
  rw [elcEnergy_def, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / (Lx * Ly))]
  calc
    (2 * π / (Lx * Ly)) *
        |∑ i, ∑ j, q i * q j *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Real.cos ⟪recipVec2D Lx Ly n.1, r i - r j⟫ / ‖recipVec2D Lx Ly n.1‖ *
              (Real.cosh (‖recipVec2D Lx Ly n.1‖ * (coordZ (r i) - coordZ (r j))) /
                (1 - Real.exp (‖recipVec2D Lx Ly n.1‖ * Lz)))|
        ≤ (2 * π / (Lx * Ly)) *
            ∑ i, ∑ j, |q i| * |q j| * K := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hij_le i j) (by positivity)
    _ = ((2 * π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
          (Real.exp hmin / (1 - Real.exp (-hmin))) * S1) *
          Real.exp (-2 * π * (Lz - H) / max Lx Ly) := by
          dsimp [K]
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring

/-- Asymptotic exponential decay $|U_{\mathrm{ELC}}| =
\mathcal{O}(e^{-2\pi(L_z - H) / \max(L_x, L_y)})$ as $L_z \to \infty$
(`\label{eq::ELCerr}`, `new.tex:333`). -/
theorem elcEnergy_isBigO {Lx Ly H : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {N : ℕ} (q : Fin N → ℝ) {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    (fun Lz : ℝ ↦ elcEnergy Lx Ly Lz q r) =O[atTop]
      (fun Lz : ℝ ↦ Real.exp (-2 * π * (Lz - H) / max Lx Ly)) := by
  rw [isBigO_iff]
  refine ⟨(2 * π / (Lx * Ly)) * (∑ i, |q i|) ^ 2 *
    (Real.exp (2 * π / max Lx Ly) / (1 - Real.exp (-(2 * π / max Lx Ly)))) *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      Real.exp (-1 * ‖recipVec2D Lx Ly n.1‖) / ‖recipVec2D Lx Ly n.1‖, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (H + 1))] with Lz hLz
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact abs_elcEnergy_le hLx hLy ((le_max_left _ _).trans hLz) ((le_max_right _ _).trans hLz) q hr

/-! ### 4. Trapezoidal quadrature remainder $U_{\mathrm{err}}$ and exact decomposition -/

/-- The $\bm{h} = \bm{0}$, $k_z \neq 0$ mode slice of the Ewald3D Fourier sum. -/
def ewald3DZeroXYModes (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * π / (Lx * Ly * Lz)) *
    ∑' m : {m : ℤ // m ≠ 0},
      let k := recipVec3D Lx Ly Lz (0, (0, m.1))
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2

theorem ewald3DZeroXYModes_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewald3DZeroXYModes Lx Ly Lz α q r =
      (2 * π / (Lx * Ly * Lz)) *
        ∑' m : {m : ℤ // m ≠ 0},
          let k := recipVec3D Lx Ly Lz (0, (0, m.1))
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2 := (rfl)

/-- Nonzero-$\bm{h}$ trapezoidal quadrature remainder from Appendix A (`trapezoidalErrTerm`). -/
def ewaldNonzeroModeQuadErr (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
    ∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
        trapezoidalErrTerm (π / (α * Lz)) (‖h‖ / (2 * α))
          (2 * α * (coordZ (r i) - coordZ (r j))))

theorem ewaldNonzeroModeQuadErr_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewaldNonzeroModeQuadErr Lx Ly Lz α q r =
      (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
            trapezoidalErrTerm (π / (α * Lz)) (‖h‖ / (2 * α))
              (2 * α * (coordZ (r i) - coordZ (r j)))) := (rfl)

/-- Zero-mode ($\bm{h} = \bm{0}$) trapezoidal quadrature remainder on $\mathcal{J}_0$
(proved in `tendsto_zeroMode_trapezoidalErrTerm` to be the $\omega \to 0^+$ limit of the
Appendix A remainder `trapezoidalErrTerm`). -/
def ewaldZeroModeQuadErr (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ewald2DZeroMode Lx Ly α q r - ewald3DZeroXYModes Lx Ly Lz α q r - ibcEnergy Lx Ly Lz q r

theorem ewaldZeroModeQuadErr_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewaldZeroModeQuadErr Lx Ly Lz α q r =
      ewald2DZeroMode Lx Ly α q r - ewald3DZeroXYModes Lx Ly Lz α q r -
        ibcEnergy Lx Ly Lz q r := (rfl)

/-- Total trapezoidal quadrature remainder $U_{\mathrm{err}}$ in Theorem 2.1
(`\label{eq:ewald2d-ELC}`, `new.tex:323, 331`). -/
def ewaldReformulationErr (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ewaldNonzeroModeQuadErr Lx Ly Lz α q r + ewaldZeroModeQuadErr Lx Ly Lz α q r

theorem ewaldReformulationErr_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewaldReformulationErr Lx Ly Lz α q r =
      ewaldNonzeroModeQuadErr Lx Ly Lz α q r + ewaldZeroModeQuadErr Lx Ly Lz α q r := (rfl)

/-- Summability of the whole-line trapezoidal quadrature nodes for $\xi, a > 0$. -/
theorem summable_trapezoidal_nodes_aux {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (b : ℝ) :
    Summable (fun j : ℤ ↦
      ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))) := by
  have hs := (summable_int_exp_neg_sq (γ := ξ ^ 2) (by positivity)).mul_left (1 / a ^ 2)
  refine Summable.of_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  have hce : ‖Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))‖ = 1 := by
    have h1 : Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ) =
        ((b * (j : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hce, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he : Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) ≤ Real.exp (-ξ ^ 2 * (j : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2)
        ≤ Real.exp (-ξ ^ 2 * (j : ℝ) ^ 2) / a ^ 2 :=
          (div_le_div_of_nonneg_right he (by positivity)).trans
            (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos ha) (by nlinarith))
    _ = (1 / a ^ 2) * Real.exp (-ξ ^ 2 * (j : ℝ) ^ 2) := by ring

private lemma ewald3DFourier_split_xy {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hα : 0 < α) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ewald3DFourier Lx Ly Lz α q r =
      (2 * π / (Lx * Ly * Lz)) *
        (∑' m : {m : ℤ × ℤ // m ≠ 0}, ∑' nz : ℤ,
          let k := recipVec3D Lx Ly Lz (m.1.1, (m.1.2, nz))
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) +
        ewald3DZeroXYModes Lx Ly Lz α q r - (α / √π) * ∑ i, q i ^ 2 := by
  let G : ℤ × ℤ × ℤ → ℝ := fun n ↦
    if n = 0 then 0 else
      let k := recipVec3D Lx Ly Lz n
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2
  have hG_nn : ∀ n, 0 ≤ G n := fun n ↦ by
    dsimp [G]
    split_ifs
    · exact le_rfl
    · positivity
  have hG_sum : Summable G := by
    have hs_sub := (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz
      (show 0 < 1 / (4 * α ^ 2) by positivity)).mul_left ((∑ i, |q i|) ^ 2)
    have hs_G_sub : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦ G n.1) := by
      refine hs_sub.of_nonneg_of_le (fun n ↦ hG_nn n.1) fun n ↦ ?_
      dsimp [G]
      simp only [n.2, ↓reduceIte]
      have hsf := norm_sq_structureFactor_le (recipVec3D Lx Ly Lz n.1) q r
      have hexp_rew : -‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2) =
          -(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 := by ring
      rw [hexp_rew]
      calc
        Real.exp (-(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) /
            ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 *
            ‖structureFactor (recipVec3D Lx Ly Lz n.1) q r‖ ^ 2
            ≤ Real.exp (-(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) /
                ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 * (∑ i, |q i|) ^ 2 := by gcongr
        _ = (∑ i, |q i|) ^ 2 *
              (Real.exp (-(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) /
                ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) := mul_comm _ _
    have hs_ind : Summable (Set.indicator {n : ℤ × ℤ × ℤ | n ≠ 0} G) :=
      (summable_subtype_iff_indicator).mp hs_G_sub
    refine hs_ind.congr fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [G, hn]
  have htsum_3d : (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) =
      ∑' n : ℤ × ℤ × ℤ, G n := by
    have hcongr : (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
        let k := recipVec3D Lx Ly Lz n.1
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) =
        ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0}, G n.1 :=
      tsum_congr fun n ↦ by simp [G, n.2]
    have hsub : (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0}, G n.1) =
        ∑' n : ℤ × ℤ × ℤ, Set.indicator {n : ℤ × ℤ × ℤ | n ≠ 0} G n :=
      tsum_subtype {n : ℤ × ℤ × ℤ | n ≠ 0} G
    rw [hcongr, hsub]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [G, hn]
  let e : ((ℤ × ℤ) × ℤ) ≃ (ℤ × ℤ × ℤ) := Equiv.prodAssoc ℤ ℤ ℤ
  have hG_e_sum : Summable (G ∘ e) := e.summable_iff.mpr hG_sum
  have hprod_eq : (∑' n : ℤ × ℤ × ℤ, G n) =
      ∑' m : ℤ × ℤ, ∑' nz : ℤ, G (m.1, (m.2, nz)) :=
    (e.tsum_eq G).symm.trans hG_e_sum.tsum_prod
  let Hm : ℤ × ℤ → ℝ := fun m ↦ ∑' nz : ℤ, G (m.1, (m.2, nz))
  have hHm_sum : Summable Hm := hG_e_sum.prod
  have hsplit_m : (∑' m : ℤ × ℤ, Hm m) = Hm 0 + ∑' m : {m : ℤ × ℤ // m ≠ 0}, Hm m.1 := by
    have hs_zero : Summable (fun m : ℤ × ℤ ↦ if m = 0 then Hm 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
    have hs_ind : Summable (Set.indicator {m : ℤ × ℤ | m ≠ 0} Hm) :=
      hHm_sum.indicator {m : ℤ × ℤ | m ≠ 0}
    have hadd_fn : (fun m : ℤ × ℤ ↦ (if m = 0 then Hm 0 else 0) +
        Set.indicator {m : ℤ × ℤ | m ≠ 0} Hm m) = Hm := by
      ext m; by_cases hm : m = 0 <;> simp [hm]
    have hsub_m : (∑' m : {m : ℤ × ℤ // m ≠ 0}, Hm m.1) =
        ∑' m : ℤ × ℤ, Set.indicator {m : ℤ × ℤ | m ≠ 0} Hm m :=
      tsum_subtype {m : ℤ × ℤ | m ≠ 0} Hm
    rw [hsub_m,
      show Hm 0 = ∑' m : ℤ × ℤ, (if m = 0 then Hm 0 else 0) from
        (tsum_ite_eq (0 : ℤ × ℤ) (fun _ ↦ Hm 0)).symm,
      ← hs_zero.tsum_add hs_ind, hadd_fn]
  have hHm0 : Hm 0 = ∑' nz : {nz : ℤ // nz ≠ 0},
      let k := recipVec3D Lx Ly Lz (0, (0, nz.1))
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2 := by
    dsimp [Hm]
    have hcongr : (∑' nz : {nz : ℤ // nz ≠ 0},
        let k := recipVec3D Lx Ly Lz (0, (0, nz.1))
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) =
        ∑' nz : {nz : ℤ // nz ≠ 0}, G (0, (0, nz.1)) := by
      refine tsum_congr fun nz ↦ ?_
      have hne : ((0 : ℤ), ((0 : ℤ), nz.1)) ≠ 0 := fun h ↦ nz.2 (congrArg (fun p ↦ p.2.2) h)
      simp [G, hne]
    have hsub_nz : (∑' nz : {nz : ℤ // nz ≠ 0}, G (0, (0, nz.1))) =
        ∑' nz : ℤ, Set.indicator {nz : ℤ | nz ≠ 0} (fun nz ↦ G (0, (0, nz))) nz :=
      tsum_subtype {nz : ℤ | nz ≠ 0} (fun nz ↦ G (0, (0, nz)))
    rw [hcongr, hsub_nz]
    refine tsum_congr fun nz ↦ ?_
    by_cases hnz : nz = 0
    · subst hnz; simp [G]
    · simp [hnz]
  have hHm_ne : ∀ m : {m : ℤ × ℤ // m ≠ 0}, Hm m.1 = ∑' nz : ℤ,
      let k := recipVec3D Lx Ly Lz (m.1.1, (m.1.2, nz))
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2 := by
    intro m
    dsimp [Hm]
    refine tsum_congr fun nz ↦ ?_
    have hne : (m.1.1, (m.1.2, nz)) ≠ (0 : ℤ × ℤ × ℤ) := by
      intro h
      apply m.2
      exact Prod.ext (congrArg (fun p : ℤ × ℤ × ℤ ↦ p.1) h)
        (congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) h)
    simp [G, hne]
  rw [ewald3DFourier_def, ewald3DZeroXYModes_def, htsum_3d, hprod_eq]
  change (2 * π / (Lx * Ly * Lz)) * (∑' m : ℤ × ℤ, Hm m) - (α / √π) * ∑ i, q i ^ 2 = _
  rw [hsplit_m, hHm0]
  simp_rw [hHm_ne]
  ring

theorem summable_nonzero_quad_err_modes {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) {z : ℝ} (hz : |z| < Lz) (δ : EuclideanSpace ℝ (Fin 3)) :
    Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
      let h := recipVec2D Lx Ly n.1
      RCLike.re (Complex.exp (Complex.I * (⟪h, δ⟫ : ℂ)) *
        trapezoidalErrTerm (π / (α * Lz)) (‖h‖ / (2 * α)) (2 * α * z))) := by
  have hLz : 0 < Lz := (abs_nonneg z).trans_lt hz
  let ξ : ℝ := π / (α * Lz)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let D : ℝ := π / ξ - |2 * α * z| / 2
  have hD_eq : D = α * (Lz - |z|) := by
    dsimp [D, ξ]
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hα]
    field_simp [hα.ne', hLz.ne', pi_pos.ne']
  have hD : 0 < D := by rw [hD_eq]; exact mul_pos hα (sub_pos.mpr hz)
  have hden : 0 < 1 - Real.exp (-D ^ 2) := by
    have : Real.exp (-D ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hD])
    linarith
  have hs1 := summable_exp_neg_mul_recipVec2D_div_norm hLx hLy (show 0 < 1 / (2 * α) by positivity)
  have hs2 := summable_exp_neg_mul_recipVec2D_div_norm hLx hLy (show 0 < D / (2 * α) by positivity)
  have hdom := ((hs1.mul_left (Real.exp 1)).add hs2).mul_left
    (4 * α * π * (Real.exp (-D ^ 2) / (1 - Real.exp (-D ^ 2))))
  refine Summable.of_abs (hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
  dsimp only
  let h := ‖recipVec2D Lx Ly n.1‖
  have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
  have ha : 0 < h / (2 * α) := by positivity
  have hbd := norm_trapezoidalErrTerm_le hξ ha hD
  have hce : ‖Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hre_le : |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) *
      trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z))| ≤
      ‖trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z)‖ := by
    calc
      |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) *
          trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z))|
          ≤ ‖Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) *
              trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z)‖ := by
            simpa only [RCLike.re_eq_complex_re] using Complex.abs_re_le_norm _
      _ = ‖trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z)‖ := by rw [norm_mul, hce, one_mul]
  have hexp_sq : Real.exp (-(h / (2 * α)) ^ 2) ≤ Real.exp 1 * Real.exp (-(1 / (2 * α)) * h) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg (h / (2 * α) - 1 / 2), show (1 / (2 * α)) * h = h / (2 * α) by ring])
  have hexp_D : Real.exp (-(h / (2 * α)) * D) = Real.exp (-(D / (2 * α)) * h) := by
    congr 1; ring
  calc
    |RCLike.re (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n.1, δ⟫ : ℂ)) *
        trapezoidalErrTerm ξ (h / (2 * α)) (2 * α * z))|
        ≤ (π / (h / (2 * α))) *
            (2 * Real.exp (-(h / (2 * α)) ^ 2) + 2 * Real.exp (-(h / (2 * α)) * D)) *
            (Real.exp (-D ^ 2) / (1 - Real.exp (-D ^ 2))) := hre_le.trans hbd
    _ ≤ (π / (h / (2 * α))) *
          (2 * (Real.exp 1 * Real.exp (-(1 / (2 * α)) * h)) +
            2 * Real.exp (-(D / (2 * α)) * h)) *
          (Real.exp (-D ^ 2) / (1 - Real.exp (-D ^ 2))) := by
          rw [hexp_D]; gcongr
    _ = (4 * α * π * (Real.exp (-D ^ 2) / (1 - Real.exp (-D ^ 2)))) *
          (Real.exp 1 * (Real.exp (-(1 / (2 * α)) * h) / h) +
            Real.exp (-(D / (2 * α)) * h) / h) := by
          field_simp [hα.ne', hh.ne']; ring

/-- Exact Ewald2D Fourier reformulation Eq. (2.14) / Eq. (2.18) (`\label{eq:ewald2d-ELC}`,
`new.tex:321--325, 352`): for $L_z > H$ and particles confined to $[0, H]$,
$U_{\mathrm{Fourier}}(\Omega_{\mathrm{Q2D}}) = U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}}) +
U_{\mathrm{IBC}} + U_{\mathrm{ELC}} + U_{\mathrm{err}}$. -/
theorem ewald2DFourier_eq_ewald3D_add_corrections {Lx Ly Lz H α : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α) (hLz : H < Lz)
    {N : ℕ} (q : Fin N → ℝ) {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r) :
    ewald2DFourier Lx Ly α q r =
      ewald3DFourier Lx Ly Lz α q r + ibcEnergy Lx Ly Lz q r +
        elcEnergy Lx Ly Lz q r + ewaldReformulationErr Lx Ly Lz α q r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [ewald2DFourier_def, ewald2DZeroMode_def, ewald3DFourier_def, structureFactor_def,
      ibcEnergy_def, elcEnergy_def, ewaldReformulationErr_def, ewaldNonzeroModeQuadErr_def,
      ewaldZeroModeQuadErr_def, ewald3DZeroXYModes_def]
  have hH_nn : 0 ≤ H := by
    have h0 := (inClosedSlab_iff H r).mp hr ⟨0, hN_pos⟩
    linarith
  have hLz_pos : 0 < Lz := hH_nn.trans_lt hLz
  let ξ : ℝ := π / (α * Lz)
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  -- Relate each `m ≠ 0` mode via `trapezoidalLimitRemainder_eq`:
  have hmode_decomp : ∀ (i j : Fin N) (n : {n : ℤ × ℤ // n ≠ 0}),
      let h := recipVec2D Lx Ly n.1
      let z := coordZ (r i) - coordZ (r j)
      (π * α) * (Real.cos ⟪h, r i - r j⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ z) =
        (ξ * ∑' nz : ℤ,
            Real.exp (-(‖h‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
              ((‖h‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
              Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫) +
        (4 * α * π) *
          (Real.cos ⟪h, r i - r j⟫ / ‖h‖ * (Real.cosh (‖h‖ * z) / (1 - Real.exp (‖h‖ * Lz)))) +
        RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
          trapezoidalErrTerm ξ (‖h‖ / (2 * α)) (2 * α * z)) := by
    intro i j n
    dsimp only
    let h := recipVec2D Lx Ly n.1
    let z := coordZ (r i) - coordZ (r j)
    let a : ℝ := ‖h‖ / (2 * α)
    let b : ℝ := 2 * α * z
    have hh : 0 < ‖h‖ := recipVec2D_norm_pos hLx hLy n.2
    have ha : 0 < a := by dsimp [a]; positivity
    have htrap : trapezoidalTargetIntegral a b =
        trapezoidalInfiniteSum ξ a b + (trapezoidalResidueTerm ξ a b : ℂ) +
          trapezoidalErrTerm ξ a b := by
      have h1 := trapezoidalLimitRemainder_eq ξ a b
      rw [trapezoidalLimitRemainder_def] at h1
      linear_combination h1
    have hmul := congrArg (fun w : ℂ ↦
      RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) * w)) htrap
    rw [mul_add, mul_add, map_add, map_add] at hmul
    have hLHS : RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
        trapezoidalTargetIntegral a b) =
        (π * α) * (Real.cos ⟪h, r i - r j⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ z) := by
      rw [trapezoidalTargetIntegral_eq_erfc ha, RCLike.re_eq_complex_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        show Complex.I * (⟪h, r i - r j⟫ : ℂ) = (⟪h, r i - r j⟫ : ℂ) * Complex.I from mul_comm _ _,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
        Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero,
        ewald2DKernelG_def]
      dsimp [a, b]
      have e1 : ‖h‖ / (2 * α) * (2 * α * z) = ‖h‖ * z := by field_simp [hα.ne']
      have e2 : -(‖h‖ / (2 * α)) * (2 * α * z) = -‖h‖ * z := by field_simp [hα.ne']
      have e3 : 2 * α * z / 2 = α * z := by ring
      rw [e1, e2, e3]
      field_simp [hα.ne', hh.ne']
    have hInf : RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
        trapezoidalInfiniteSum ξ a b) =
        ξ * ∑' nz : ℤ,
          Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
            Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫ := by
      rw [trapezoidalInfiniteSum_def]
      have hs_nodes := summable_trapezoidal_nodes_aux hξ ha b
      have hcomm : Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
          ((ξ : ℂ) * ∑' nz : ℤ,
            ((Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (b : ℂ) * (nz : ℂ) * (ξ : ℂ))) =
          (ξ : ℂ) * ∑' nz : ℤ,
            Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
              (((Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (b : ℂ) * (nz : ℂ) * (ξ : ℂ))) := by
        rw [← mul_assoc, mul_comm (Complex.exp _) (ξ : ℂ), mul_assoc, ← tsum_mul_left]
      rw [hcomm, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
        Complex.re_tsum (hs_nodes.mul_left _)]
      congr 1
      refine tsum_congr fun nz ↦ ?_
      have hphase : ⟪h, r i - r j⟫ + b * (nz : ℝ) * ξ =
          ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫ := by
        dsimp [h, b, z, ξ]
        rw [inner_eq_coord, inner_eq_coord]
        simp only [coordX_recipVec2D, coordY_recipVec2D, coordZ_recipVec2D,
          coordX_recipVec3D, coordY_recipVec3D, coordZ_recipVec3D,
          coordX_sub, coordY_sub, coordZ_sub, zero_mul, add_zero]
        field_simp [hα.ne', hLz_pos.ne']
      have hexp_c : Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
          (((Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (b : ℂ) * (nz : ℂ) * (ξ : ℂ))) =
          ((Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
            Complex.exp ((⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫ : ℂ) *
              Complex.I) := by
        calc
          _ = ((Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
                  Complex.exp (Complex.I * (b : ℂ) * (nz : ℂ) * (ξ : ℂ))) := by ring
          _ = ((Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
                Complex.exp ((⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫ : ℂ) *
                  Complex.I) := by
                rw [← Complex.exp_add, ← hphase]
                congr 2
                push_cast
                ring
      rw [hexp_c, Complex.re_ofReal_mul, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_I_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hRes : RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
        (trapezoidalResidueTerm ξ a b : ℂ)) =
        (4 * α * π) *
          (Real.cos ⟪h, r i - r j⟫ / ‖h‖ * (Real.cosh (‖h‖ * z) / (1 - Real.exp (‖h‖ * Lz)))) := by
      rw [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero,
        show Complex.I * (⟪h, r i - r j⟫ : ℂ) = (⟪h, r i - r j⟫ : ℂ) * Complex.I from mul_comm _ _,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
        Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero,
        trapezoidalResidueTerm_def, Real.cosh_eq]
      dsimp [a, b, ξ]
      have e1 : -(‖h‖ / (2 * α)) * (2 * α * z) = -(‖h‖ * z) := by field_simp [hα.ne']
      have e2 : ‖h‖ / (2 * α) * (2 * α * z) = ‖h‖ * z := by field_simp [hα.ne']
      have e3 : 2 * π * (‖h‖ / (2 * α)) / (π / (α * Lz)) = ‖h‖ * Lz := by
        field_simp [hα.ne', hLz_pos.ne', pi_pos.ne']
      rw [e1, e2, e3]
      have hden_ne : 1 - Real.exp (‖h‖ * Lz) ≠ 0 := by
        have : 1 < Real.exp (‖h‖ * Lz) := Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      field_simp [hα.ne', hh.ne', hden_ne]
      ring
    rw [hLHS, hInf, hRes] at hmul
    exact hmul
  -- Sum `hmode_decomp` over `n : {n : ℤ × ℤ // n ≠ 0}` and `i, j`:
  have hsum_3d_ij : ∀ (i j : Fin N) (n : {n : ℤ × ℤ // n ≠ 0}),
      Summable (fun nz : ℤ ↦
        Real.exp (-(‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
          ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
          Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫) := by
    intro i j n
    have hh : 0 < ‖recipVec2D Lx Ly n.1‖ := recipVec2D_norm_pos hLx hLy n.2
    let a := ‖recipVec2D Lx Ly n.1‖ / (2 * α)
    have ha : 0 < a := by dsimp [a]; positivity
    have hs := (summable_int_exp_neg_sq (γ := ξ ^ 2) (by positivity)).mul_left (1 / a ^ 2)
    refine Summable.of_abs (hs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun nz ↦ ?_)
    rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
    have hc := Real.abs_cos_le_one ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫
    have he : Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) ≤ Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdiv : Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2) ≤
        (1 / a ^ 2) * Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2) := by
      calc
        Real.exp (-a ^ 2 - ((nz : ℝ) * ξ) ^ 2) / (a ^ 2 + ((nz : ℝ) * ξ) ^ 2)
            ≤ Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2) / a ^ 2 :=
              (div_le_div_of_nonneg_right he (by positivity)).trans
                (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos ha) (by nlinarith))
        _ = (1 / a ^ 2) * Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2) := by ring
    exact (mul_le_of_le_one_right (by positivity) hc).trans hdiv
  have hsum_3d_modes : ∀ i j : Fin N,
      Summable (fun n : {n : ℤ × ℤ // n ≠ 0} ↦
        ξ * ∑' nz : ℤ,
          Real.exp (-(‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
            ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
            Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫) := by
    intro i j
    let C_nz : ℝ := ∑' nz : ℤ, Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2)
    have hC_nn : 0 ≤ C_nz := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hs_dom := ((summable_exp_neg_mul_recipVec2D_div_norm hLx hLy
      (show 0 < 1 / (2 * α) by positivity)).mul_left
      (ξ * C_nz * (2 * α) ^ 2 * (max Lx Ly / (2 * π)) * Real.exp 1))
    refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    let h := ‖recipVec2D Lx Ly n.1‖
    have hh_ge := two_pi_div_max_le_recipVec2D_norm hLx hLy n.2
    have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
    have hh_pos : 0 < h := (by positivity : 0 < 2 * π / max Lx Ly).trans_le hh_ge
    rw [abs_mul, abs_of_pos hξ]
    have htsum_le : |∑' nz : ℤ,
        Real.exp (-(h / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
          ((h / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
          Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫| ≤
        (Real.exp (-(h / (2 * α)) ^ 2) / (h / (2 * α)) ^ 2) * C_nz := by
      have hs_nz := hsum_3d_ij i j n
      have hs_g := (summable_int_exp_neg_sq (γ := ξ ^ 2) (by positivity)).mul_left
        (Real.exp (-(h / (2 * α)) ^ 2) / (h / (2 * α)) ^ 2)
      calc
        |∑' nz : ℤ, _|
            ≤ ∑' nz : ℤ, |Real.exp (-(h / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
                ((h / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
                Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_nz.norm
        _ ≤ ∑' nz : ℤ, (Real.exp (-(h / (2 * α)) ^ 2) / (h / (2 * α)) ^ 2) *
              Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2) := by
              refine Summable.tsum_le_tsum (fun nz ↦ ?_) hs_nz.abs hs_g
              rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
              have hc := Real.abs_cos_le_one ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫
              have hsplit : Real.exp (-(h / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) =
                  Real.exp (-(h / (2 * α)) ^ 2) * Real.exp (-ξ ^ 2 * (nz : ℝ) ^ 2) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hsplit]
              refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
              rw [mul_div_right_comm]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by nlinarith))
                (Real.exp_pos _).le
        _ = (Real.exp (-(h / (2 * α)) ^ 2) / (h / (2 * α)) ^ 2) * C_nz := tsum_mul_left
    have hexp_le : Real.exp (-(h / (2 * α)) ^ 2) ≤ Real.exp 1 * Real.exp (-(1 / (2 * α)) * h) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [sq_nonneg (h / (2 * α) - 1 / 2),
          show (1 / (2 * α)) * h = h / (2 * α) by ring])
    have hinv_h : 1 / h ≤ max Lx Ly / (2 * π) := by
      have hp : 0 < 2 * π / max Lx Ly := by positivity
      calc
        1 / h ≤ 1 / (2 * π / max Lx Ly) := one_div_le_one_div_of_le hp hh_ge
        _ = max Lx Ly / (2 * π) := by field_simp
    calc
      ξ * |∑' nz : ℤ, _|
          ≤ ξ * ((Real.exp (-(h / (2 * α)) ^ 2) / (h / (2 * α)) ^ 2) * C_nz) :=
            mul_le_mul_of_nonneg_left htsum_le hξ.le
      _ = ξ * C_nz * (2 * α) ^ 2 * (1 / h) * (Real.exp (-(h / (2 * α)) ^ 2) / h) := by
            field_simp [hα.ne', hh_pos.ne']
      _ ≤ ξ * C_nz * (2 * α) ^ 2 * (max Lx Ly / (2 * π)) *
            ((Real.exp 1 * Real.exp (-(1 / (2 * α)) * h)) / h) := by
            gcongr
      _ = (ξ * C_nz * (2 * α) ^ 2 * (max Lx Ly / (2 * π)) * Real.exp 1) *
            (Real.exp (-(1 / (2 * α)) * h) / h) := by ring
  -- Combine per-pair series sums:
  have hpair_tsum : ∀ i j : Fin N,
      (π * α) * (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) =
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          ξ * ∑' nz : ℤ,
            Real.exp (-(‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
              ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
              Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫) +
        (4 * α * π) * (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz)))) +
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          RCLike.re (Complex.exp (Complex.I * (⟪h, r i - r j⟫ : ℂ)) *
            trapezoidalErrTerm ξ (‖h‖ / (2 * α)) (2 * α * (coordZ (r i) - coordZ (r j))))) := by
    intro i j
    have hz : |coordZ (r i) - coordZ (r j)| < Lz := (abs_coordZ_sub_le hr i j).trans_lt hLz
    have hsA := hsum_3d_modes i j
    have hsB := (summable_elc_modes hLx hLy hz (r i - r j)).mul_left (4 * α * π)
    have hsC := summable_nonzero_quad_err_modes hLx hLy hα hz (r i - r j)
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_add hsC]
    exact tsum_congr fun n ↦ hmode_decomp i j n
  -- Relate the `q_i q_j`-summed 3D `m ≠ 0` sum to `ewald3DFourier_split_xy`:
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
  have h3d_match : (1 / (2 * α * Lx * Ly)) *
      (∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          ξ * ∑' nz : ℤ,
            Real.exp (-(‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
              ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
              Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫) =
      (2 * π / (Lx * Ly * Lz)) *
        ∑' m : {m : ℤ × ℤ // m ≠ 0}, ∑' nz : ℤ,
          let k := recipVec3D Lx Ly Lz (m.1.1, (m.1.2, nz))
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2 := by
    let term_ij : Fin N → Fin N → {n : ℤ × ℤ // n ≠ 0} → ℝ := fun i j n ↦
      q i * q j * (ξ * ∑' nz : ℤ,
        Real.exp (-(‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
          ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
          Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫)
    have hs_tij : ∀ i j, Summable (term_ij i j) := fun i j ↦ (hsum_3d_modes i j).mul_left _
    have hswap1 : (∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          ξ * ∑' nz : ℤ,
            Real.exp (-(‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
              ((‖recipVec2D Lx Ly n.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
              Real.cos ⟪recipVec3D Lx Ly Lz (n.1.1, (n.1.2, nz)), r i - r j⟫) =
        ∑' n : {n : ℤ × ℤ // n ≠ 0}, ∑ i, ∑ j, term_ij i j n := by
      rw [(htsum_fin Finset.univ (fun i n ↦ ∑ j, term_ij i j n)
        fun i _ ↦ (htsum_fin Finset.univ (term_ij i) fun j _ ↦ hs_tij i j).1).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(htsum_fin Finset.univ (term_ij i) fun j _ ↦ hs_tij i j).2]
      refine Finset.sum_congr rfl fun j _ ↦ (tsum_mul_left).symm
    rw [hswap1, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    let term_nz : Fin N → Fin N → ℤ → ℝ := fun i j nz ↦
      q i * q j * (ξ *
        (Real.exp (-(‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
          ((‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
          Real.cos ⟪recipVec3D Lx Ly Lz (m.1.1, (m.1.2, nz)), r i - r j⟫))
    have hs_tnz : ∀ i j, Summable (term_nz i j) :=
      fun i j ↦ ((hsum_3d_ij i j m).mul_left ξ).mul_left (q i * q j)
    have hswap2 : (∑ i, ∑ j, term_ij i j m) = ∑' nz : ℤ, ∑ i, ∑ j, term_nz i j nz := by
      rw [(htsum_fin Finset.univ (fun i nz ↦ ∑ j, term_nz i j nz)
        fun i _ ↦ (htsum_fin Finset.univ (term_nz i) fun j _ ↦ hs_tnz i j).1).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(htsum_fin Finset.univ (term_nz i) fun j _ ↦ hs_tnz i j).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [term_ij, term_nz]
      rw [← tsum_mul_left, ← tsum_mul_left]
    rw [hswap2, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun nz ↦ ?_
    let k := recipVec3D Lx Ly Lz (m.1.1, (m.1.2, nz))
    have hk_sq : ‖k‖ ^ 2 = 4 * α ^ 2 *
        ((‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) := by
      dsimp [k, ξ]
      rw [recipVec3D_def, recipVec2D_def, norm_sq_vec3, div_pow ‖vec3 _ _ _‖ (2 * α) 2,
        norm_sq_vec3, zero_pow two_ne_zero, add_zero]
      field_simp [hα.ne', hLz_pos.ne']
      ring
    have hexp_k : -‖k‖ ^ 2 / (4 * α ^ 2) =
        -(‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2 := by
      rw [hk_sq]; field_simp [hα.ne']; ring
    have hden_ne : (‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2 ≠ 0 := by
      have hh : 0 < ‖recipVec2D Lx Ly m.1‖ := recipVec2D_norm_pos hLx hLy m.2
      positivity
    dsimp only [term_nz]
    change (1 / (2 * α * Lx * Ly)) * _ =
      (2 * π / (Lx * Ly * Lz)) *
        (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2)
    rw [norm_sq_structureFactor k q r, hexp_k, hk_sq]
    have hfactor : (∑ i, ∑ j, q i * q j *
        (ξ * (Real.exp (-(‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
          ((‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2) *
          Real.cos ⟪k, r i - r j⟫))) =
        (ξ * (Real.exp (-(‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 - ((nz : ℝ) * ξ) ^ 2) /
          ((‖recipVec2D Lx Ly m.1‖ / (2 * α)) ^ 2 + ((nz : ℝ) * ξ) ^ 2))) *
        (∑ i, ∑ j, q i * q j * Real.cos ⟪k, r i - r j⟫) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor]
    dsimp [ξ]
    field_simp [hLx.ne', hLy.ne', hLz_pos.ne', hα.ne', hden_ne]
    ring
  -- Assemble the full identity:
  have hQ2D_modes : (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
      (∑' n : {n : ℤ × ℤ // n ≠ 0},
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
          ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) =
      (2 * π / (Lx * Ly * Lz)) *
        (∑' m : {m : ℤ × ℤ // m ≠ 0}, ∑' nz : ℤ,
          let k := recipVec3D Lx Ly Lz (m.1.1, (m.1.2, nz))
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * ‖structureFactor k q r‖ ^ 2) +
      elcEnergy Lx Ly Lz q r + ewaldNonzeroModeQuadErr Lx Ly Lz α q r := by
    have hrew_lhs : (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
            ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) =
        (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
          ((π * α) * ∑' n : {n : ℤ × ℤ // n ≠ 0},
            let h := recipVec2D Lx Ly n.1
            Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
              ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r j))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hα.ne', hLx.ne', hLy.ne']
    rw [hrew_lhs]
    simp_rw [hpair_tsum, mul_add, Finset.sum_add_distrib, mul_add, ← h3d_match, elcEnergy_def,
      ewaldNonzeroModeQuadErr_def]
    congr 1
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    generalize (∑' n : {n : ℤ × ℤ // n ≠ 0},
      let h := recipVec2D Lx Ly n.1
      Real.cos ⟪h, r i - r j⟫ / ‖h‖ *
        (Real.cosh (‖h‖ * (coordZ (r i) - coordZ (r j))) / (1 - Real.exp (‖h‖ * Lz)))) = T
    field_simp [hα.ne', hLx.ne', hLy.ne']
    ring
  rw [ewald2DFourier_def, hQ2D_modes, ewald3DFourier_split_xy hLx hLy hLz_pos hα q r,
    ewaldReformulationErr_def, ewaldZeroModeQuadErr_def]
  ring

end Papers.arxiv_2405_06333

end

end
