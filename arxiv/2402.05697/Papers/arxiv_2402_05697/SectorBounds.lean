module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.SectorAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sector Closure Coverage, Cramer-Rule Reduction, and Endpoint Asymptotics

This module establishes the sector-coverage, remainder-arithmetic, Wronskian Cramer-rule, and
single-interval Birkhoff asymptotic foundations for V. A. Yurko, *"Global Solution of the
Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex Weights"*
(`arXiv:2402.05697v1`).

## Main declarations

* `closure_sectorS_im_sign`, `mem_closure_sectorS_univ`, `exists_im_margin_add`: imaginary-part
  sign laws on closed spectral sectors `closure (sectorS L.a₁ L.a₂ j)`, complete coverage of
  `ℂ` by the four closed sectors, and the uniform lower bound
  `c * ‖ρ‖ ≤ |(ρ * L.a₁).im| + |(ρ * L.a₂).im|`.
* `intervalODESol_cramer`, `wronskian_birkhoffLeft_asymptotics`,
  `wronskian_birkhoffRight_asymptotics`: Cramer-rule representation of Carathéodory ODE
  solutions on `[c, d]` and non-vanishing Wronskian asymptotics of `{e_k}` and `{E_k}`.
* `phi_sector_asymptotics_left`, `phi_asymptotics_left`, `psi_sector_asymptotics_right`,
  `psi_asymptotics_right`: uniform `[1] = 1 + O(1/ρ)` asymptotics of `φ^{(ν)}(x, ρ²)` on
  `[0, b]` and `ψ^{(ν)}(x, ρ²)` on `[b, T]`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 135–145: closed sectors
  `\overline{S_j}` covering the `ρ`-plane.
* `main.tex` (`arXiv:2402.05697v1`), lines 163–168, 189–192:
  Cramer-rule asymptotics of `φ^{(ν)}(x, λ)` on `[0, b]` and `ψ^{(ν)}(x, λ)` on `[b, T]`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Sector Closure Coverage and Imaginary-Part Margins -/

/-- Sign of `(ρ * a₁).im` and `(ρ * a₂).im` on each closed spectral sector
`closure (sectorS a₁ a₂ j)`. -/
theorem closure_sectorS_im_sign (a₁ a₂ : ℂ) (j : Fin 4) {ρ : ℂ}
    (hρ : ρ ∈ closure (sectorS a₁ a₂ j)) :
    match j with
    | 0 => 0 ≤ (ρ * a₁).im ∧ 0 ≤ (ρ * a₂).im
    | 1 => (ρ * a₁).im ≤ 0 ∧ 0 ≤ (ρ * a₂).im
    | 2 => (ρ * a₁).im ≤ 0 ∧ (ρ * a₂).im ≤ 0
    | 3 => 0 ≤ (ρ * a₁).im ∧ (ρ * a₂).im ≤ 0 := by
  have hf₁ : Continuous fun z : ℂ ↦ (z * a₁).im :=
    Complex.continuous_im.comp (continuous_id.mul continuous_const)
  have hf₂ : Continuous fun z : ℂ ↦ (z * a₂).im :=
    Complex.continuous_im.comp (continuous_id.mul continuous_const)
  fin_cases j <;> dsimp only
  · have hsub : sectorS a₁ a₂ 0 ⊆ {z : ℂ | 0 ≤ (z * a₁).im ∧ 0 ≤ (z * a₂).im} :=
      fun z hz ↦ ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact closure_minimal hsub
      ((isClosed_le continuous_const hf₁).and (isClosed_le continuous_const hf₂)) hρ
  · have hsub : sectorS a₁ a₂ 1 ⊆ {z : ℂ | (z * a₁).im ≤ 0 ∧ 0 ≤ (z * a₂).im} :=
      fun z hz ↦ ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact closure_minimal hsub
      ((isClosed_le hf₁ continuous_const).and (isClosed_le continuous_const hf₂)) hρ
  · have hsub : sectorS a₁ a₂ 2 ⊆ {z : ℂ | (z * a₁).im ≤ 0 ∧ (z * a₂).im ≤ 0} :=
      fun z hz ↦ ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact closure_minimal hsub
      ((isClosed_le hf₁ continuous_const).and (isClosed_le hf₂ continuous_const)) hρ
  · have hsub : sectorS a₁ a₂ 3 ⊆ {z : ℂ | 0 ≤ (z * a₁).im ∧ (z * a₂).im ≤ 0} :=
      fun z hz ↦ ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact closure_minimal hsub
      ((isClosed_le continuous_const hf₁).and (isClosed_le hf₂ continuous_const)) hρ

private lemma sectorS_nonempty_of_regular (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (j : Fin 4) : (sectorS L.a₁ L.a₂ j).Nonempty := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  have hmin : 0 < min (φ₁ - φ₂) (Real.pi - (φ₁ - φ₂)) :=
    lt_min (sub_pos.mpr hφ₁₂) (by linarith)
  have hhalf : 0 < min (φ₁ - φ₂) (Real.pi - (φ₁ - φ₂)) / 2 := half_pos hmin
  obtain ⟨⟨v, hv⟩, hsub⟩ := sectorSDelta_nonempty_and_subset_sectorS hr₁ hr₂ hφ₂ hφ₁₂ hφ₁
    ha₁ ha₂ (half_pos hhalf) (half_lt_self hhalf) j
  exact ⟨v, hsub hv⟩

private lemma mem_closure_sectorS_of_signs {a₁ a₂ ρ : ℂ} (j : Fin 4)
    (hne : (sectorS a₁ a₂ j).Nonempty)
    (hsign :
      match j with
      | 0 => 0 ≤ (ρ * a₁).im ∧ 0 ≤ (ρ * a₂).im
      | 1 => (ρ * a₁).im ≤ 0 ∧ 0 ≤ (ρ * a₂).im
      | 2 => (ρ * a₁).im ≤ 0 ∧ (ρ * a₂).im ≤ 0
      | 3 => 0 ≤ (ρ * a₁).im ∧ (ρ * a₂).im ≤ 0) :
    ρ ∈ closure (sectorS a₁ a₂ j) := by
  obtain ⟨v, hv⟩ := hne
  let seq : ℕ → ℂ := fun n ↦ ρ + Complex.ofReal ((n : ℝ)⁻¹) * v
  have htend : Tendsto seq atTop (𝓝 ρ) := by
    have h0 : Tendsto (fun n : ℕ ↦ Complex.ofReal ((n : ℝ)⁻¹)) atTop (𝓝 (Complex.ofReal 0)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_nhds_zero_nat
    simpa [seq] using tendsto_const_nhds.add (h0.mul_const v)
  refine mem_closure_of_tendsto htend (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
  have him (a : ℂ) : (seq n * a).im = (ρ * a).im + (n : ℝ)⁻¹ * (v * a).im := by
    simp only [seq, add_mul, mul_assoc, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  fin_cases j <;>
    simp only [Fin.reduceFinMk, sectorS_zero, sectorS_one, sectorS_two, sectorS_three,
      mem_inter_iff, mem_halfPlanePos, mem_halfPlaneNeg] at hv hsign ⊢ <;>
    exact ⟨by rw [him a₁]; nlinarith [hsign.1, hv.1],
      by rw [him a₂]; nlinarith [hsign.2, hv.2]⟩

/-- Every `ρ : ℂ` lies in the closure of at least one spectral sector `sectorS L.a₁ L.a₂ j`. -/
theorem mem_closure_sectorS_univ (L : JumpSturmLiouville) [IsRegularJumpSL L] (ρ : ℂ) :
    ∃ j : Fin 4, ρ ∈ closure (sectorS L.a₁ L.a₂ j) := by
  rcases le_total 0 (ρ * L.a₁).im with h1 | h1 <;>
    rcases le_total 0 (ρ * L.a₂).im with h2 | h2
  · exact ⟨0, mem_closure_sectorS_of_signs 0 (sectorS_nonempty_of_regular L 0) ⟨h1, h2⟩⟩
  · exact ⟨3, mem_closure_sectorS_of_signs 3 (sectorS_nonempty_of_regular L 3) ⟨h1, h2⟩⟩
  · exact ⟨1, mem_closure_sectorS_of_signs 1 (sectorS_nonempty_of_regular L 1) ⟨h1, h2⟩⟩
  · exact ⟨2, mem_closure_sectorS_of_signs 2 (sectorS_nonempty_of_regular L 2) ⟨h1, h2⟩⟩

/-- Uniform imaginary-part lower bound `c * ‖ρ‖ ≤ |(ρ * L.a₁).im| + |(ρ * L.a₂).im|` for all
`ρ : ℂ` when `L` satisfies `IsRegularJumpSL`. -/
theorem exists_im_margin_add (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    ∃ c > 0, ∀ ρ : ℂ, c * ‖ρ‖ ≤ |(ρ * L.a₁).im| + |(ρ * L.a₂).im| := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  set q : ℂ := L.a₁ / L.a₂
  have hq_eq : q = (((r₁ / r₂ : ℝ) : ℂ)) * Complex.exp (Complex.I * ((φ₁ - φ₂ : ℝ) : ℂ)) := by
    simp only [q, ha₁, ha₂]; rw [mul_div_mul_comm, ← Complex.exp_sub]; push_cast; ring_nf
  have hq_im : q.im = (r₁ / r₂) * Real.sin (φ₁ - φ₂) := by
    rw [hq_eq, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsin_pos : 0 < Real.sin (φ₁ - φ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ₁₂) (by linarith)
  have hq_im_pos : 0 < q.im := by rw [hq_im]; positivity
  set D : ℝ := 1 + |q.re| + q.im
  have hD_pos : 0 < D := by positivity
  refine ⟨(q.im * r₂) / D, by positivity, fun ρ ↦ ?_⟩
  have hprod : ρ * L.a₁ = (ρ * L.a₂) * q := by
    dsimp only [q]
    rw [mul_assoc, div_eq_mul_inv, mul_left_comm L.a₂ L.a₁ L.a₂⁻¹, mul_inv_cancel₀ L.ha₂_ne,
      mul_one]
  have him : (ρ * L.a₁).im = (ρ * L.a₂).re * q.im + (ρ * L.a₂).im * q.re := by
    rw [hprod, Complex.mul_im]
  have hre_bound : q.im * |(ρ * L.a₂).re| ≤ |(ρ * L.a₁).im| + |q.re| * |(ρ * L.a₂).im| := by
    have h1 : q.im * |(ρ * L.a₂).re| = |(ρ * L.a₁).im - (ρ * L.a₂).im * q.re| := by
      rw [show (ρ * L.a₁).im - (ρ * L.a₂).im * q.re = (ρ * L.a₂).re * q.im by
        linear_combination him, abs_mul, abs_of_pos hq_im_pos, mul_comm]
    rw [h1]
    calc
      |(ρ * L.a₁).im - (ρ * L.a₂).im * q.re|
          ≤ |(ρ * L.a₁).im| + |(ρ * L.a₂).im * q.re| := abs_sub _ _
      _ = |(ρ * L.a₁).im| + |q.re| * |(ρ * L.a₂).im| := by
        rw [abs_mul, mul_comm |(ρ * L.a₂).im| |q.re|]
  have hnorm_a2 : ‖L.a₂‖ = r₂ := by
    rw [ha₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_prod : r₂ * ‖ρ‖ ≤ |(ρ * L.a₂).re| + |(ρ * L.a₂).im| := by
    calc
      r₂ * ‖ρ‖ = ‖ρ * L.a₂‖ := by rw [norm_mul, hnorm_a2, mul_comm]
      _ ≤ |(ρ * L.a₂).re| + |(ρ * L.a₂).im| := Complex.norm_le_abs_re_add_abs_im _
  have h1 : q.im * r₂ * ‖ρ‖ ≤ q.im * |(ρ * L.a₂).re| + q.im * |(ρ * L.a₂).im| := by
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left hnorm_prod hq_im_pos.le
  have h2 : |(ρ * L.a₁).im| + (|q.re| + q.im) * |(ρ * L.a₂).im| ≤
      D * (|(ρ * L.a₁).im| + |(ρ * L.a₂).im|) := by
    have ha : 0 ≤ |(ρ * L.a₁).im| := abs_nonneg _
    have hb : 0 ≤ |(ρ * L.a₂).im| := abs_nonneg _
    have hqab : 0 ≤ |q.re| + q.im := by positivity
    dsimp only [D]; nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀' hD_pos]
  calc
    q.im * r₂ * ‖ρ‖ ≤ q.im * |(ρ * L.a₂).re| + q.im * |(ρ * L.a₂).im| := h1
    _ ≤ (|(ρ * L.a₁).im| + |q.re| * |(ρ * L.a₂).im|) + q.im * |(ρ * L.a₂).im| :=
      add_le_add hre_bound le_rfl
    _ = |(ρ * L.a₁).im| + (|q.re| + q.im) * |(ρ * L.a₂).im| := by ring
    _ ≤ D * (|(ρ * L.a₁).im| + |(ρ * L.a₂).im|) := h2

/-! ### Part 2: Remainder Arithmetic, Cramer-Rule Reduction, and Birkhoff Wronskians -/

/-- Uniform bound `‖1 + u‖ ≤ 1 + K` from `‖u‖ ≤ K / r` and `1 ≤ r`. -/
theorem norm_one_add_le_of_div {u : ℂ} {K r : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hu : ‖u‖ ≤ K / r) : ‖1 + u‖ ≤ 1 + K := by
  calc
    ‖1 + u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
    _ ≤ 1 + K := by rw [norm_one]; linarith [div_le_self hK hr]

/-- Product remainder bound `(1 + u)(1 + v) = 1 + w` with `‖w‖ ≤ (C₁ + C₂ + C₁ C₂) / r`. -/
theorem oneAdd_mul_norm {u v : ℂ} {C₁ C₂ r : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hr : 1 ≤ r) (hu : ‖u‖ ≤ C₁ / r) (hv : ‖v‖ ≤ C₂ / r) :
    (1 + u) * (1 + v) = 1 + (u + v + u * v) ∧
      ‖u + v + u * v‖ ≤ (C₁ + C₂ + C₁ * C₂) / r := by
  refine ⟨by ring, ?_⟩
  have hr_pos : 0 < r := by linarith
  have huv : ‖u * v‖ ≤ (C₁ * C₂) / r := by
    rw [norm_mul]
    calc
      ‖u‖ * ‖v‖ ≤ (C₁ / r) * (C₂ / r) :=
        mul_le_mul hu hv (norm_nonneg _) (div_nonneg hC₁ hr_pos.le)
      _ = ((C₁ * C₂) / r) / r := by ring
      _ ≤ (C₁ * C₂) / r := div_le_self (div_nonneg (mul_nonneg hC₁ hC₂) hr_pos.le) hr
  calc
    ‖u + v + u * v‖ ≤ ‖u + v‖ + ‖u * v‖ := norm_add_le _ _
    _ ≤ ‖u‖ + ‖v‖ + ‖u * v‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ C₁ / r + C₂ / r + (C₁ * C₂) / r := add_le_add (add_le_add hu hv) huv
    _ = (C₁ + C₂ + C₁ * C₂) / r := by ring

/-- Quotient remainder bound `‖num / den - A‖ ≤ 2 (C₁ + ‖A‖ C₂) / r` when `‖den - 1‖ ≤ C₂ / r`. -/
theorem oneAdd_div_norm {num A den : ℂ} {C₁ C₂ r : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hr : 2 * C₂ + 1 ≤ r)
    (hnum : ‖num - A‖ ≤ C₁ / r) (hden : ‖den - 1‖ ≤ C₂ / r) :
    den ≠ 0 ∧ ‖num / den - A‖ ≤ (2 * (C₁ + ‖A‖ * C₂)) / r := by
  have hr_pos : 0 < r := by linarith
  have hden_le : ‖den - 1‖ ≤ 1 / 2 :=
    hden.trans ((div_le_iff₀ hr_pos).mpr (by linarith))
  have hden_ge : (1 / 2 : ℝ) ≤ ‖den‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖den‖ ≤ ‖(1 : ℂ) - den‖ := norm_sub_norm_le 1 den
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hden_ne : den ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hden_ne, ?_⟩
  have hid : num / den - A = ((num - A) - A * (den - 1)) / den := by
    field_simp [hden_ne]; ring
  rw [hid, norm_div]
  have htop : ‖(num - A) - A * (den - 1)‖ ≤ (C₁ + ‖A‖ * C₂) / r := by
    calc
      ‖(num - A) - A * (den - 1)‖ ≤ ‖num - A‖ + ‖A * (den - 1)‖ := norm_sub_le _ _
      _ = ‖num - A‖ + ‖A‖ * ‖den - 1‖ := by rw [norm_mul]
      _ ≤ C₁ / r + ‖A‖ * (C₂ / r) :=
        add_le_add hnum (mul_le_mul_of_nonneg_left hden (norm_nonneg _))
      _ = (C₁ + ‖A‖ * C₂) / r := by ring
  have hnonneg : 0 ≤ (C₁ + ‖A‖ * C₂) / r := by positivity
  calc
    ‖(num - A) - A * (den - 1)‖ / ‖den‖
        ≤ ((C₁ + ‖A‖ * C₂) / r) / (1 / 2) := div_le_div₀ hnonneg htop (by norm_num) hden_ge
    _ = (2 * (C₁ + ‖A‖ * C₂)) / r := by ring

private lemma isIntervalODESol_add {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hq : IntervalIntegrable q volume c d) {y y' z z' : ℝ → ℂ}
    (hy : IsIntervalODESol q a lam c d y y')
    (hz : IsIntervalODESol q a lam c d z z') :
    IsIntervalODESol q a lam c d (fun x ↦ y x + z x) (fun x ↦ y' x + z' x) := by
  refine ⟨hy.1.add hz.1, hy.2.1.add hz.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).add (hz.2.2.1 x hx), fun x hx ↦ ?_⟩
  have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc le_rfl hx.2
  have huIcc : uIcc c x ⊆ uIcc c d := by rw [uIcc_of_le hx.1, uIcc_of_le hcd]; exact hsub
  have hq_cx : IntervalIntegrable q volume c x := hq.mono_set huIcc
  have hy_u : ContinuousOn y (uIcc c x) := by rw [uIcc_of_le hx.1]; exact hy.1.mono hsub
  have hz_u : ContinuousOn z (uIcc c x) := by rw [uIcc_of_le hx.1]; exact hz.1.mono hsub
  have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c x :=
    (hq_cx.sub intervalIntegrable_const).mul_continuousOn hy_u
  have hg_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * z t) volume c x :=
    (hq_cx.sub intervalIntegrable_const).mul_continuousOn hz_u
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (y t + z t)) =
      fun t ↦ (q t - lam * a ^ 2) * y t + (q t - lam * a ^ 2) * z t := by ext t; ring
  rw [heq, intervalIntegral.integral_add hf_int hg_int, ← hy.2.2.2 x hx, ← hz.2.2.2 x hx]
  ring

private lemma isIntervalODESol_const_mul (α : ℂ) {q : ℝ → ℂ} {a lam : ℂ} {c d : ℝ}
    {y y' : ℝ → ℂ} (hy : IsIntervalODESol q a lam c d y y') :
    IsIntervalODESol q a lam c d (fun x ↦ α * y x) (fun x ↦ α * y' x) := by
  refine ⟨continuousOn_const.mul hy.1, continuousOn_const.mul hy.2.1,
    fun x hx ↦ (hy.2.2.1 x hx).const_mul α, fun x hx ↦ ?_⟩
  have heq : (fun t ↦ (q t - lam * a ^ 2) * (α * y t)) =
      fun t ↦ α * ((q t - lam * a ^ 2) * y t) := by ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, ← hy.2.2.2 x hx]
  ring

private lemma isIntervalODESol_mono {q : ℝ → ℂ} {a lam : ℂ} {c d c' d' : ℝ}
    (hcd' : c' ≤ d') (hsub : Icc c' d' ⊆ Icc c d)
    (hq : IntervalIntegrable q volume c d) {y y' : ℝ → ℂ}
    (hy : IsIntervalODESol q a lam c d y y') :
    IsIntervalODESol q a lam c' d' y y' := by
  have hcd : c ≤ d :=
    (hsub (left_mem_Icc.mpr hcd')).1.trans (hcd'.trans (hsub (right_mem_Icc.mpr hcd')).2)
  refine ⟨hy.1.mono hsub, hy.2.1.mono hsub,
    fun x hx ↦ (hy.2.2.1 x (hsub hx)).mono hsub, fun x hx ↦ ?_⟩
  have hc' : c' ∈ Icc c d := hsub (left_mem_Icc.mpr hcd')
  have hx' : x ∈ Icc c d := hsub hx
  have hy_u : ContinuousOn y (uIcc c d) := by rw [uIcc_of_le hcd]; exact hy.1
  have hf_int : IntervalIntegrable (fun t ↦ (q t - lam * a ^ 2) * y t) volume c d :=
    (hq.sub intervalIntegrable_const).mul_continuousOn hy_u
  have hf_x := hf_int.mono_set (by
    rw [uIcc_of_le hx'.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hx'.2)
  have hf_c' := hf_int.mono_set (by
    rw [uIcc_of_le hc'.1, uIcc_of_le hcd]; exact Icc_subset_Icc le_rfl hc'.2)
  rw [show y' x - y' c' = (y' x - y' c) - (y' c' - y' c) by ring,
    hy.2.2.2 x hx', hy.2.2.2 c' hc']
  exact intervalIntegral.integral_interval_sub_left hf_x hf_c'

/-- Cramer-rule representation on `[c, d]`: any solution `(y, y')` of
`-y'' + q(x) y = λ a^2 y` is a linear combination of two solutions `(y₁, y₁')` and `(y₂, y₂')`
whose Wronskian at a point `x₀ ∈ [c, d]` is nonzero. -/
theorem intervalODESol_cramer {q : ℝ → ℂ} {a lam : ℂ} {c d x₀ : ℝ}
    {y y' y₁ y₁' y₂ y₂' : ℝ → ℂ} (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d)
    (hy₁ : IsIntervalODESol q a lam c d y₁ y₁')
    (hy₂ : IsIntervalODESol q a lam c d y₂ y₂')
    (hy : IsIntervalODESol q a lam c d y y')
    (hx₀ : x₀ ∈ Icc c d) (hW : wronskian y₁ y₁' y₂ y₂' x₀ ≠ 0) :
    let c₁ := wronskian y y' y₂ y₂' x₀ / wronskian y₁ y₁' y₂ y₂' x₀
    let c₂ := wronskian y₁ y₁' y y' x₀ / wronskian y₁ y₁' y₂ y₂' x₀
    ∀ x ∈ Icc c d, y x = c₁ * y₁ x + c₂ * y₂ x ∧ y' x = c₁ * y₁' x + c₂ * y₂' x := by
  intro c₁ c₂ x hx
  let z : ℝ → ℂ := fun t ↦ c₁ * y₁ t + c₂ * y₂ t
  let z' : ℝ → ℂ := fun t ↦ c₁ * y₁' t + c₂ * y₂' t
  have hz : IsIntervalODESol q a lam c d z z' :=
    isIntervalODESol_add hcd hq (isIntervalODESol_const_mul c₁ hy₁)
      (isIntervalODESol_const_mul c₂ hy₂)
  have hzx₀ : z x₀ = y x₀ := by
    dsimp only [z, c₁, c₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW]
    simp only [wronskian_apply]; ring
  have hz'x₀ : z' x₀ = y' x₀ := by
    dsimp only [z', c₁, c₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW]
    simp only [wronskian_apply]; ring
  rcases le_total x x₀ with hxx₀ | hx₀x
  · have hsub : Icc c x₀ ⊆ Icc c d := Icc_subset_Icc le_rfl hx₀.2
    have hq_sub : IntervalIntegrable q volume c x₀ :=
      hq.mono_set (by rw [uIcc_of_le hx₀.1, uIcc_of_le hcd]; exact hsub)
    exact intervalODESol_unique_backward hx₀.1 hq_sub
      (isIntervalODESol_mono hx₀.1 hsub hq hy)
      (isIntervalODESol_mono hx₀.1 hsub hq hz) hzx₀.symm hz'x₀.symm x ⟨hx.1, hxx₀⟩
  · have hsub : Icc x₀ d ⊆ Icc c d := Icc_subset_Icc hx₀.1 le_rfl
    have hq_sub : IntervalIntegrable q volume x₀ d :=
      hq.mono_set (by rw [uIcc_of_le hx₀.2, uIcc_of_le hcd]; exact hsub)
    exact intervalODESol_unique_forward hx₀.2 hq_sub
      (isIntervalODESol_mono hx₀.2 hsub hq hy)
      (isIntervalODESol_mono hx₀.2 hsub hq hz) hzx₀.symm hz'x₀.symm x ⟨hx₀x, hx.2⟩

private lemma wronskian_birkhoff_pair_asymp {a : ℂ} (ha : a ≠ 0) {ρ : ℂ} (hρ : ρ ≠ 0)
    {e₁ e₁' e₂ e₂' : ℂ} (z : ℂ) {K : ℝ} (hK : 0 ≤ K) (hr : 4 * K + 1 ≤ ‖ρ‖)
    (he₁ : ‖e₁ * Complex.exp (-Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖)
    (he₁' : ‖e₁' / (Complex.I * ρ * a) * Complex.exp (-Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖)
    (he₂ : ‖e₂ * Complex.exp (Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖)
    (he₂' : ‖e₂' / (-Complex.I * ρ * a) * Complex.exp (Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖) :
    (e₁ * e₂' - e₁' * e₂) ≠ 0 ∧
      ‖(e₁ * e₂' - e₁' * e₂) / (-2 * Complex.I * ρ * a) - 1‖ ≤ (3 * K) / ‖ρ‖ := by
  set Epos : ℂ := Complex.exp (Complex.I * ρ * a * z)
  set Eneg : ℂ := Complex.exp (-Complex.I * ρ * a * z)
  have hE_mul : Epos * Eneg = 1 := by
    simp only [Epos, Eneg, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  set u₁ : ℂ := e₁ * Eneg - 1
  set v₁ : ℂ := e₁' / (Complex.I * ρ * a) * Eneg - 1
  set u₂ : ℂ := e₂ * Epos - 1
  set v₂ : ℂ := e₂' / (-Complex.I * ρ * a) * Epos - 1
  have hu₁_le : ‖u₁‖ ≤ K / ‖ρ‖ := he₁
  have hv₁_le : ‖v₁‖ ≤ K / ‖ρ‖ := he₁'
  have hu₂_le : ‖u₂‖ ≤ K / ‖ρ‖ := he₂
  have hv₂_le : ‖v₂‖ ≤ K / ‖ρ‖ := he₂'
  have hfac : -2 * Complex.I * ρ * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) hρ) ha
  have hira : Complex.I * ρ * a ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hρ) ha
  have hira_neg : -Complex.I * ρ * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ) ha
  have he₁_eq : e₁ = (1 + u₁) * Epos := by
    calc
      e₁ = (e₁ * Eneg) * Epos := by rw [mul_assoc, mul_comm Eneg Epos, hE_mul, mul_one]
      _ = (1 + u₁) * Epos := by dsimp only [u₁]; ring
  have he₁'_eq : e₁' = (Complex.I * ρ * a) * (1 + v₁) * Epos := by
    have hv : e₁' / (Complex.I * ρ * a) * Eneg = 1 + v₁ := by dsimp only [v₁]; ring
    calc
      e₁' = (e₁' / (Complex.I * ρ * a) * Eneg) * (Complex.I * ρ * a) * Epos := by
        field_simp [hira]; rw [mul_assoc, mul_comm Eneg Epos, hE_mul, mul_one]
      _ = (Complex.I * ρ * a) * (1 + v₁) * Epos := by rw [hv]; ring
  have he₂_eq : e₂ = (1 + u₂) * Eneg := by
    calc
      e₂ = (e₂ * Epos) * Eneg := by rw [mul_assoc, hE_mul, mul_one]
      _ = (1 + u₂) * Eneg := by dsimp only [u₂]; ring
  have he₂'_eq : e₂' = (-Complex.I * ρ * a) * (1 + v₂) * Eneg := by
    have hv : e₂' / (-Complex.I * ρ * a) * Epos = 1 + v₂ := by dsimp only [v₂]; ring
    calc
      e₂' = (e₂' / (-Complex.I * ρ * a) * Epos) * (-Complex.I * ρ * a) * Eneg := by
        field_simp [hira_neg]; rw [mul_assoc, hE_mul, mul_one]
      _ = (-Complex.I * ρ * a) * (1 + v₂) * Eneg := by rw [hv]; ring
  have hw_eq : e₁ * e₂' - e₁' * e₂ = (-2 * Complex.I * ρ * a) *
      (1 + (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2) := by
    rw [he₁_eq, he₁'_eq, he₂_eq, he₂'_eq]
    calc
      (1 + u₁) * Epos * ((-Complex.I * ρ * a) * (1 + v₂) * Eneg) -
          (Complex.I * ρ * a) * (1 + v₁) * Epos * ((1 + u₂) * Eneg)
          = (-Complex.I * ρ * a) * ((1 + u₁) * (1 + v₂) + (1 + v₁) * (1 + u₂)) *
              (Epos * Eneg) := by ring
      _ = (-2 * Complex.I * ρ * a) * (1 + (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2) := by
          rw [hE_mul, mul_one]; ring
  have hρ_pos : 0 < ‖ρ‖ := by linarith
  have hK_le : K / ‖ρ‖ ≤ 1 / 4 := by rw [div_le_iff₀ hρ_pos]; linarith
  have hp1 : ‖u₁ + v₂ + u₁ * v₂‖ ≤ (9 / 4) * (K / ‖ρ‖) := by
    have huv : ‖u₁ * v₂‖ ≤ (K / ‖ρ‖) * (1 / 4) := by
      rw [norm_mul]
      exact mul_le_mul hu₁_le (hv₂_le.trans hK_le) (norm_nonneg _) (div_nonneg hK hρ_pos.le)
    calc
      ‖u₁ + v₂ + u₁ * v₂‖ ≤ ‖u₁ + v₂‖ + ‖u₁ * v₂‖ := norm_add_le _ _
      _ ≤ ‖u₁‖ + ‖v₂‖ + ‖u₁ * v₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ K / ‖ρ‖ + K / ‖ρ‖ + (K / ‖ρ‖) * (1 / 4) := add_le_add (add_le_add hu₁_le hv₂_le) huv
      _ = (9 / 4) * (K / ‖ρ‖) := by ring
  have hp2 : ‖v₁ + u₂ + v₁ * u₂‖ ≤ (9 / 4) * (K / ‖ρ‖) := by
    have hvu : ‖v₁ * u₂‖ ≤ (K / ‖ρ‖) * (1 / 4) := by
      rw [norm_mul]
      exact mul_le_mul hv₁_le (hu₂_le.trans hK_le) (norm_nonneg _) (div_nonneg hK hρ_pos.le)
    calc
      ‖v₁ + u₂ + v₁ * u₂‖ ≤ ‖v₁ + u₂‖ + ‖v₁ * u₂‖ := norm_add_le _ _
      _ ≤ ‖v₁‖ + ‖u₂‖ + ‖v₁ * u₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ K / ‖ρ‖ + K / ‖ρ‖ + (K / ‖ρ‖) * (1 / 4) := add_le_add (add_le_add hv₁_le hu₂_le) hvu
      _ = (9 / 4) * (K / ‖ρ‖) := by ring
  have herr_le : ‖(u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2‖ ≤ (3 * K) / ‖ρ‖ := by
    rw [norm_div, Complex.norm_ofNat,
      show u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂ =
        (u₁ + v₂ + u₁ * v₂) + (v₁ + u₂ + v₁ * u₂) by ring]
    have hsum : ‖(u₁ + v₂ + u₁ * v₂) + (v₁ + u₂ + v₁ * u₂)‖ ≤ (9 / 2) * (K / ‖ρ‖) := by
      calc
        ‖(u₁ + v₂ + u₁ * v₂) + (v₁ + u₂ + v₁ * u₂)‖
            ≤ ‖u₁ + v₂ + u₁ * v₂‖ + ‖v₁ + u₂ + v₁ * u₂‖ := norm_add_le _ _
        _ ≤ (9 / 4) * (K / ‖ρ‖) + (9 / 4) * (K / ‖ρ‖) := add_le_add hp1 hp2
        _ = (9 / 2) * (K / ‖ρ‖) := by ring
    have hnn : 0 ≤ K / ‖ρ‖ := div_nonneg hK hρ_pos.le
    calc
      ‖(u₁ + v₂ + u₁ * v₂) + (v₁ + u₂ + v₁ * u₂)‖ / 2
          ≤ ((9 / 2) * (K / ‖ρ‖)) / 2 := by gcongr
      _ = (9 / 4) * (K / ‖ρ‖) := by ring
      _ ≤ 3 * (K / ‖ρ‖) := by linarith
      _ = (3 * K) / ‖ρ‖ := by ring
  have herr_lt : ‖(u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2‖ ≤ 3 / 4 := by
    calc
      ‖(u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2‖ ≤ (3 * K) / ‖ρ‖ := herr_le
      _ ≤ 3 / 4 := by rw [div_le_iff₀ hρ_pos]; linarith
  have hunit_ne : (1 + (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2) ≠ 0 := by
    intro h0
    have hnorm0 : ‖(1 : ℂ) + (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2‖ = 0 := by
      rw [h0, norm_zero]
    have hrev : ‖(1 : ℂ)‖ - ‖(u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2‖ ≤
        ‖(1 : ℂ) + (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2‖ := by
      simpa [sub_neg_eq_add] using
        norm_sub_norm_le (1 : ℂ) (-((u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2))
    rw [norm_one, hnorm0] at hrev
    linarith
  refine ⟨?_, ?_⟩
  · rw [hw_eq]; exact mul_ne_zero hfac hunit_ne
  · rw [hw_eq]
    have hdiv : (-2 * Complex.I * ρ * a) *
        (1 + (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2) / (-2 * Complex.I * ρ * a) - 1 =
        (u₁ + v₂ + u₁ * v₂ + v₁ + u₂ + v₁ * u₂) / 2 := by
      field_simp [hfac]; ring
    rw [hdiv]
    exact herr_le

/-- Non-vanishing and Wronskian asymptotics of the left-interval Birkhoff fundamental system
`{e₁, e₂}` on `[0, b]`. -/
theorem wronskian_birkhoffLeft_asymptotics (L : JumpSturmLiouville) (F : HasBirkhoffSectorFSS L)
    (j : Fin 4) {ρ : ℂ} (hρ_sec : ρ ∈ closure (sectorS L.a₁ L.a₂ j))
    (hρ_norm : max F.rhoMin (4 * F.asympConst + 1) ≤ ‖ρ‖)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    wronskian (F.eLeft j 0 ρ) (F.eDerivLeft j 0 ρ)
      (F.eLeft j 1 ρ) (F.eDerivLeft j 1 ρ) x ≠ 0 ∧
    ‖wronskian (F.eLeft j 0 ρ) (F.eDerivLeft j 0 ρ)
        (F.eLeft j 1 ρ) (F.eDerivLeft j 1 ρ) x / (-2 * Complex.I * ρ * L.a₁) - 1‖ ≤
      (3 * F.asympConst) / ‖ρ‖ := by
  have hρ_min : F.rhoMin ≤ ‖ρ‖ := (le_max_left _ _).trans hρ_norm
  have hρ_c : 4 * F.asympConst + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le F.rhoMin_pos hρ_min)
  have ha0 := F.eLeft_asymp j 0 ρ hρ_sec hρ_min x hx
  have ha1 := F.eLeft_asymp j 1 ρ hρ_sec hρ_min x hx
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, neg_neg] at ha0 ha1
  exact wronskian_birkhoff_pair_asymp L.ha₁_ne hρ_ne (x : ℂ) F.asympConst_nonneg hρ_c
    ha0.1 ha0.2 ha1.1 ha1.2

/-- Non-vanishing and Wronskian asymptotics of the right-interval Birkhoff fundamental system
`{E₁, E₂}` on `[b, T]`. -/
theorem wronskian_birkhoffRight_asymptotics (L : JumpSturmLiouville) (F : HasBirkhoffSectorFSS L)
    (j : Fin 4) {ρ : ℂ} (hρ_sec : ρ ∈ closure (sectorS L.a₁ L.a₂ j))
    (hρ_norm : max F.rhoMin (4 * F.asympConst + 1) ≤ ‖ρ‖)
    {x : ℝ} (hx : x ∈ Icc L.b L.T) :
    wronskian (F.eRight j 0 ρ) (F.eDerivRight j 0 ρ)
      (F.eRight j 1 ρ) (F.eDerivRight j 1 ρ) x ≠ 0 ∧
    ‖wronskian (F.eRight j 0 ρ) (F.eDerivRight j 0 ρ)
        (F.eRight j 1 ρ) (F.eDerivRight j 1 ρ) x / (-2 * Complex.I * ρ * L.a₂) - 1‖ ≤
      (3 * F.asympConst) / ‖ρ‖ := by
  have hρ_min : F.rhoMin ≤ ‖ρ‖ := (le_max_left _ _).trans hρ_norm
  have hρ_c : 4 * F.asympConst + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le F.rhoMin_pos hρ_min)
  have ha0 := F.eRight_asymp j 0 ρ hρ_sec hρ_min x hx
  have ha1 := F.eRight_asymp j 1 ρ hρ_sec hρ_min x hx
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, neg_neg] at ha0 ha1
  exact wronskian_birkhoff_pair_asymp L.ha₂_ne hρ_ne ((x - L.b : ℝ) : ℂ)
    F.asympConst_nonneg hρ_c ha0.1 ha0.2 ha1.1 ha1.2

/-! ### Part 3: Endpoint Cramer-Rule Asymptotics and Shared Extraction Helpers -/

/-- Factoring out the leading exponential and `[1]` remainder from a Birkhoff pair. -/
theorem birkhoff_pair_extract {e₁ e₁' e₂ e₂' a ρ : ℂ} (z : ℂ) {K : ℝ}
    (ha : a ≠ 0) (hρ : ρ ≠ 0)
    (he₁ : ‖e₁ * Complex.exp (-Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖)
    (he₁' : ‖e₁' / (Complex.I * ρ * a) * Complex.exp (-Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖)
    (he₂ : ‖e₂ * Complex.exp (Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖)
    (he₂' : ‖e₂' / (-Complex.I * ρ * a) * Complex.exp (Complex.I * ρ * a * z) - 1‖ ≤ K / ‖ρ‖) :
    ∃ u₁ v₁ u₂ v₂ : ℂ,
      ‖u₁‖ ≤ K / ‖ρ‖ ∧ ‖v₁‖ ≤ K / ‖ρ‖ ∧ ‖u₂‖ ≤ K / ‖ρ‖ ∧ ‖v₂‖ ≤ K / ‖ρ‖ ∧
      e₁ = (1 + u₁) * Complex.exp (Complex.I * ρ * a * z) ∧
      e₁' = (Complex.I * ρ * a) * (1 + v₁) * Complex.exp (Complex.I * ρ * a * z) ∧
      e₂ = (1 + u₂) * Complex.exp (-Complex.I * ρ * a * z) ∧
      e₂' = (-Complex.I * ρ * a) * (1 + v₂) * Complex.exp (-Complex.I * ρ * a * z) := by
  have hira : Complex.I * ρ * a ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hρ) ha
  have hira_neg : -Complex.I * ρ * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hρ) ha
  have hexp1 : Complex.exp (-Complex.I * ρ * a * z) * Complex.exp (Complex.I * ρ * a * z) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hexp2 : Complex.exp (Complex.I * ρ * a * z) * Complex.exp (-Complex.I * ρ * a * z) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  refine ⟨_, _, _, _, he₁, he₁', he₂, he₂', ?_, ?_, ?_, ?_⟩
  · calc
      e₁ = e₁ * (Complex.exp (-Complex.I * ρ * a * z) * Complex.exp (Complex.I * ρ * a * z)) := by
        rw [hexp1, mul_one]
      _ = _ := by ring
  · have hm : 1 + (e₁' / (Complex.I * ρ * a) * Complex.exp (-Complex.I * ρ * a * z) - 1) =
        e₁' / (Complex.I * ρ * a) * Complex.exp (-Complex.I * ρ * a * z) := by ring
    rw [hm]
    calc
      e₁' = (e₁' / (Complex.I * ρ * a)) * (Complex.I * ρ * a) *
          (Complex.exp (-Complex.I * ρ * a * z) * Complex.exp (Complex.I * ρ * a * z)) := by
        rw [div_mul_cancel₀ _ hira, hexp1, mul_one]
      _ = _ := by ring
  · calc
      e₂ = e₂ * (Complex.exp (Complex.I * ρ * a * z) * Complex.exp (-Complex.I * ρ * a * z)) := by
        rw [hexp2, mul_one]
      _ = _ := by ring
  · have hm : 1 + (e₂' / (-Complex.I * ρ * a) * Complex.exp (Complex.I * ρ * a * z) - 1) =
        e₂' / (-Complex.I * ρ * a) * Complex.exp (Complex.I * ρ * a * z) := by ring
    rw [hm]
    calc
      e₂' = (e₂' / (-Complex.I * ρ * a)) * (-Complex.I * ρ * a) *
          (Complex.exp (Complex.I * ρ * a * z) * Complex.exp (-Complex.I * ρ * a * z)) := by
        rw [div_mul_cancel₀ _ hira_neg, hexp2, mul_one]
      _ = _ := by ring

/-- Combining a 2×2 `[1]`-coefficient matrix with a Birkhoff pair `(e₁, e₂)`. -/
theorem birkhoff_comb_asymp {C₀ K : ℝ} (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) {ρ : ℂ} (hρ : 1 ≤ ‖ρ‖)
    {η₁₁ η₁₂ η₂₁ η₂₂ u₁ v₁ u₂ v₂ : ℂ}
    (hη₁₁ : ‖η₁₁‖ ≤ C₀ / ‖ρ‖) (hη₁₂ : ‖η₁₂‖ ≤ C₀ / ‖ρ‖)
    (hη₂₁ : ‖η₂₁‖ ≤ C₀ / ‖ρ‖) (hη₂₂ : ‖η₂₂‖ ≤ C₀ / ‖ρ‖)
    (hu₁ : ‖u₁‖ ≤ K / ‖ρ‖) (hv₁ : ‖v₁‖ ≤ K / ‖ρ‖)
    (hu₂ : ‖u₂‖ ≤ K / ‖ρ‖) (hv₂ : ‖v₂‖ ≤ K / ‖ρ‖)
    (fac Ep_in En_in ω₁₁ ω₁₂ ω₂₁ ω₂₂ Ep_out En_out ira : ℂ) :
    let C := C₀ + K + C₀ * K
    ∃ ε₁₁ ε₁₂ ε₂₁ ε₂₂ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
      ‖ε₁₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₁₂‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂₂‖ ≤ C / ‖ρ‖ ∧
      ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
      fac * (ω₁₁ * Ep_in * (1 + η₁₁) + ω₁₂ * En_in * (1 + η₁₂)) * ((1 + u₁) * Ep_out) +
        fac * (ω₂₁ * Ep_in * (1 + η₂₁) + ω₂₂ * En_in * (1 + η₂₂)) * ((1 + u₂) * En_out) =
        fac * ((ω₁₁ * Ep_in * (1 + ε₁₁) + ω₁₂ * En_in * (1 + ε₁₂)) * Ep_out +
          (ω₂₁ * Ep_in * (1 + ε₂₁) + ω₂₂ * En_in * (1 + ε₂₂)) * En_out) ∧
      fac * (ω₁₁ * Ep_in * (1 + η₁₁) + ω₁₂ * En_in * (1 + η₁₂)) * (ira * (1 + v₁) * Ep_out) +
        fac * (ω₂₁ * Ep_in * (1 + η₂₁) + ω₂₂ * En_in * (1 + η₂₂)) *
          ((-ira) * (1 + v₂) * En_out) =
        fac * ((ω₁₁ * Ep_in * (1 + δ₁₁) + ω₁₂ * En_in * (1 + δ₁₂)) * ira * Ep_out +
          (ω₂₁ * Ep_in * (1 + δ₂₁) + ω₂₂ * En_in * (1 + δ₂₂)) * (-ira) * En_out) := by
  obtain ⟨hm11, hε₁₁⟩ := oneAdd_mul_norm hC₀ hK hρ hη₁₁ hu₁
  obtain ⟨hm12, hε₁₂⟩ := oneAdd_mul_norm hC₀ hK hρ hη₁₂ hu₁
  obtain ⟨hm21, hε₂₁⟩ := oneAdd_mul_norm hC₀ hK hρ hη₂₁ hu₂
  obtain ⟨hm22, hε₂₂⟩ := oneAdd_mul_norm hC₀ hK hρ hη₂₂ hu₂
  obtain ⟨hn11, hδ₁₁⟩ := oneAdd_mul_norm hC₀ hK hρ hη₁₁ hv₁
  obtain ⟨hn12, hδ₁₂⟩ := oneAdd_mul_norm hC₀ hK hρ hη₁₂ hv₁
  obtain ⟨hn21, hδ₂₁⟩ := oneAdd_mul_norm hC₀ hK hρ hη₂₁ hv₂
  obtain ⟨hn22, hδ₂₂⟩ := oneAdd_mul_norm hC₀ hK hρ hη₂₂ hv₂
  refine ⟨_, _, _, _, _, _, _, _, hε₁₁, hε₁₂, hε₂₁, hε₂₂, hδ₁₁, hδ₁₂, hδ₂₁, hδ₂₂, ?_, ?_⟩
  · rw [← hm11, ← hm12, ← hm21, ← hm22]; ring
  · rw [← hn11, ← hn12, ← hn21, ← hn22]; ring

private lemma birkhoff_endpoint_cramer {q : ℝ → ℂ} {a ρ h₀ : ℂ} {c d x₀ : ℝ}
    (hcd : c ≤ d) (hq : IntervalIntegrable q volume c d) (ha : a ≠ 0) (hρ : 1 ≤ ‖ρ‖)
    {K : ℝ} (hK : 0 ≤ K) (hr : 6 * K + 1 ≤ ‖ρ‖)
    {y y' e₁ e₁' e₂ e₂' : ℝ → ℂ}
    (hy : IsIntervalODESol q a (ρ ^ 2) c d y y')
    (he₁ : IsIntervalODESol q a (ρ ^ 2) c d e₁ e₁')
    (he₂ : IsIntervalODESol q a (ρ ^ 2) c d e₂ e₂')
    (hx₀ : x₀ ∈ Icc c d) (hyx₀ : y x₀ = 1) (hy'x₀ : y' x₀ = h₀)
    (hasymp : ∀ x ∈ Icc c d,
      ‖e₁ x * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖e₁' x / (Complex.I * ρ * a) *
          Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖e₂ x * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖e₂' x / (-Complex.I * ρ * a) *
          Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖) :
    let C₀ := 4 * (K + ‖h₀‖ * (1 + K) / ‖a‖) + 6 * K
    let C := C₀ + K + C₀ * K
    ∀ x ∈ Icc c d, ∃ ε₁ ε₂ δ₁ δ₂ : ℂ,
      ‖ε₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂‖ ≤ C / ‖ρ‖ ∧
      y x = (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * ρ * a * ((x - x₀ : ℝ) : ℂ)) * (1 + ε₁) +
         Complex.exp (-Complex.I * ρ * a * ((x - x₀ : ℝ) : ℂ)) * (1 + ε₂)) ∧
      y' x = (1 / 2 : ℂ) *
        ((Complex.I * ρ * a) * Complex.exp (Complex.I * ρ * a * ((x - x₀ : ℝ) : ℂ)) * (1 + δ₁) +
         (-Complex.I * ρ * a) * Complex.exp (-Complex.I * ρ * a * ((x - x₀ : ℝ) : ℂ)) * (1 +
           δ₂)) := by
  intro C₀ C x hx
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hira : Complex.I * ρ * a ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hρ_ne) ha
  have ha_x₀ := hasymp x₀ hx₀
  obtain ⟨u₁₀, v₁₀, u₂₀, v₂₀, hu₁₀, hv₁₀, hu₂₀, hv₂₀, he₁₀, he₁'₀, he₂₀, he₂'₀⟩ :=
    birkhoff_pair_extract ((x₀ - c : ℝ) : ℂ) ha hρ_ne ha_x₀.1 ha_x₀.2.1 ha_x₀.2.2.1 ha_x₀.2.2.2
  obtain ⟨hW_ne, hW_asymp⟩ := wronskian_birkhoff_pair_asymp ha hρ_ne ((x₀ - c : ℝ) : ℂ)
    hK (by linarith) ha_x₀.1 ha_x₀.2.1 ha_x₀.2.2.1 ha_x₀.2.2.2
  set Ep₀ := Complex.exp (Complex.I * ρ * a * ((x₀ - c : ℝ) : ℂ))
  set En₀ := Complex.exp (-Complex.I * ρ * a * ((x₀ - c : ℝ) : ℂ))
  have hE₀_mul : Ep₀ * En₀ = 1 := by
    simp only [Ep₀, En₀, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  set W₀ := wronskian e₁ e₁' e₂ e₂' x₀
  set den := W₀ / (-2 * Complex.I * ρ * a)
  set num₁ := (wronskian y y' e₂ e₂' x₀ / (-2 * Complex.I * ρ * a)) * Ep₀
  set num₂ := (wronskian e₁ e₁' y y' x₀ / (-2 * Complex.I * ρ * a)) * En₀
  have hnum₁_eq : num₁ - (1 / 2 : ℂ) = (v₂₀ + h₀ * (1 + u₂₀) / (Complex.I * ρ * a)) / 2 := by
    simp only [num₁, wronskian_apply, hyx₀, hy'x₀, he₂₀, he₂'₀]
    have h1 : (1 * ((-Complex.I * ρ * a) * (1 + v₂₀) * En₀) - h₀ * ((1 + u₂₀) * En₀)) /
        (-2 * Complex.I * ρ * a) * Ep₀ =
        ((1 + v₂₀) + h₀ * (1 + u₂₀) / (Complex.I * ρ * a)) / 2 * (Ep₀ * En₀) := by
      field_simp [hira]; ring
    rw [h1, hE₀_mul, mul_one]; ring
  have hnum₂_eq : num₂ - (1 / 2 : ℂ) = (v₁₀ - h₀ * (1 + u₁₀) / (Complex.I * ρ * a)) / 2 := by
    simp only [num₂, wronskian_apply, hyx₀, hy'x₀, he₁₀, he₁'₀]
    have h1 : ((1 + u₁₀) * Ep₀ * h₀ - (Complex.I * ρ * a) * (1 + v₁₀) * Ep₀ * 1) /
        (-2 * Complex.I * ρ * a) * En₀ =
        ((1 + v₁₀) - h₀ * (1 + u₁₀) / (Complex.I * ρ * a)) / 2 * (Ep₀ * En₀) := by
      field_simp [hira]; ring
    rw [h1, hE₀_mul, mul_one]; ring
  set M₀ : ℝ := K + ‖h₀‖ * (1 + K) / ‖a‖
  have hM₀ : 0 ≤ M₀ := by positivity
  have hdiv_ira : ∀ {u : ℂ}, ‖1 + u‖ ≤ 1 + K →
      ‖h₀ * (1 + u) / (Complex.I * ρ * a)‖ ≤ (‖h₀‖ * (1 + K) / ‖a‖) / ‖ρ‖ := by
    intro u h1u
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
    calc
      ‖h₀‖ * ‖1 + u‖ / (‖ρ‖ * ‖a‖) ≤ ‖h₀‖ * (1 + K) / (‖ρ‖ * ‖a‖) := by gcongr
      _ = (‖h₀‖ * (1 + K) / ‖a‖) / ‖ρ‖ := by ring
  have hnum₁_le : ‖num₁ - (1 / 2 : ℂ)‖ ≤ M₀ / ‖ρ‖ := by
    rw [hnum₁_eq, norm_div, Complex.norm_ofNat]
    have hadd : ‖v₂₀ + h₀ * (1 + u₂₀) / (Complex.I * ρ * a)‖ ≤ M₀ / ‖ρ‖ := by
      calc
        ‖v₂₀ + h₀ * (1 + u₂₀) / (Complex.I * ρ * a)‖
            ≤ ‖v₂₀‖ + ‖h₀ * (1 + u₂₀) / (Complex.I * ρ * a)‖ := norm_add_le _ _
        _ ≤ K / ‖ρ‖ + (‖h₀‖ * (1 + K) / ‖a‖) / ‖ρ‖ :=
          add_le_add hv₂₀ (hdiv_ira (norm_one_add_le_of_div hK hρ hu₂₀))
        _ = M₀ / ‖ρ‖ := by dsimp only [M₀]; ring
    linarith [div_nonneg hM₀ (norm_nonneg ρ)]
  have hnum₂_le : ‖num₂ - (1 / 2 : ℂ)‖ ≤ M₀ / ‖ρ‖ := by
    rw [hnum₂_eq, norm_div, Complex.norm_ofNat]
    have hsub : ‖v₁₀ - h₀ * (1 + u₁₀) / (Complex.I * ρ * a)‖ ≤ M₀ / ‖ρ‖ := by
      calc
        ‖v₁₀ - h₀ * (1 + u₁₀) / (Complex.I * ρ * a)‖
            ≤ ‖v₁₀‖ + ‖h₀ * (1 + u₁₀) / (Complex.I * ρ * a)‖ := norm_sub_le _ _
        _ ≤ K / ‖ρ‖ + (‖h₀‖ * (1 + K) / ‖a‖) / ‖ρ‖ :=
          add_le_add hv₁₀ (hdiv_ira (norm_one_add_le_of_div hK hρ hu₁₀))
        _ = M₀ / ‖ρ‖ := by dsimp only [M₀]; ring
    linarith [div_nonneg hM₀ (norm_nonneg ρ)]
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hc₁_div := oneAdd_div_norm hM₀ (by positivity : 0 ≤ 3 * K) (by linarith) hnum₁_le hW_asymp
  have hc₂_div := oneAdd_div_norm hM₀ (by positivity : 0 ≤ 3 * K) (by linarith) hnum₂_le hW_asymp
  rw [hnorm_half] at hc₁_div hc₂_div
  let c₁ := wronskian y y' e₂ e₂' x₀ / W₀
  let c₂ := wronskian e₁ e₁' y y' x₀ / W₀
  have hc₁_eq : c₁ = (num₁ / den) * En₀ := by
    dsimp only [c₁, num₁, den, W₀]
    calc
      wronskian y y' e₂ e₂' x₀ / W₀ = (wronskian y y' e₂ e₂' x₀ / W₀) * (Ep₀ * En₀) := by
        rw [hE₀_mul, mul_one]
      _ = _ := by field_simp [ha, hρ_ne]; ring
  have hc₂_eq : c₂ = (num₂ / den) * Ep₀ := by
    dsimp only [c₂, num₂, den, W₀]
    calc
      wronskian e₁ e₁' y y' x₀ / W₀ = (wronskian e₁ e₁' y y' x₀ / W₀) * (Ep₀ * En₀) := by
        rw [hE₀_mul, mul_one]
      _ = _ := by field_simp [ha, hρ_ne]; ring
  set α₁ : ℂ := 2 * (num₁ / den) - 1
  set α₂ : ℂ := 2 * (num₂ / den) - 1
  have hC₀_eq : C₀ = 4 * M₀ + 6 * K := rfl
  have hC₀_nn : 0 ≤ C₀ := by rw [hC₀_eq]; positivity
  have hα₁ : ‖α₁‖ ≤ C₀ / ‖ρ‖ := by
    have heq : α₁ = 2 * (num₁ / den - 1 / 2) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat, hC₀_eq]
    calc
      2 * ‖num₁ / den - 1 / 2‖ ≤ 2 * ((2 * (M₀ + 1 / 2 * (3 * K))) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hc₁_div.2 zero_le_two
      _ = (4 * M₀ + 6 * K) / ‖ρ‖ := by ring
  have hα₂ : ‖α₂‖ ≤ C₀ / ‖ρ‖ := by
    have heq : α₂ = 2 * (num₂ / den - 1 / 2) := by ring
    rw [heq, norm_mul, Complex.norm_ofNat, hC₀_eq]
    calc
      2 * ‖num₂ / den - 1 / 2‖ ≤ 2 * ((2 * (M₀ + 1 / 2 * (3 * K))) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hc₂_div.2 zero_le_two
      _ = (4 * M₀ + 6 * K) / ‖ρ‖ := by ring
  rcases intervalODESol_cramer hcd hq he₁ he₂ hy hx₀ hW_ne x hx with ⟨hcram1, hcram2⟩
  change y x = c₁ * e₁ x + c₂ * e₂ x at hcram1
  change y' x = c₁ * e₁' x + c₂ * e₂' x at hcram2
  have ha_x := hasymp x hx
  obtain ⟨u₁, v₁, u₂, v₂, hu₁, hv₁, hu₂, hv₂, he₁x, he₁'x, he₂x, he₂'x⟩ :=
    birkhoff_pair_extract ((x - c : ℝ) : ℂ) ha hρ_ne ha_x.1 ha_x.2.1 ha_x.2.2.1 ha_x.2.2.2
  have hexp_p : En₀ * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ρ * a * ((x - x₀ : ℝ) : ℂ)) := by
    dsimp only [En₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_n : Ep₀ * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ρ * a * ((x - x₀ : ℝ) : ℂ)) := by
    dsimp only [Ep₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨hm1, hε₁⟩ := oneAdd_mul_norm hC₀_nn hK hρ hα₁ hu₁
  obtain ⟨hm2, hε₂⟩ := oneAdd_mul_norm hC₀_nn hK hρ hα₂ hu₂
  obtain ⟨hm3, hδ₁⟩ := oneAdd_mul_norm hC₀_nn hK hρ hα₁ hv₁
  obtain ⟨hm4, hδ₂⟩ := oneAdd_mul_norm hC₀_nn hK hρ hα₂ hv₂
  have hnd1 : num₁ / den = (1 / 2 : ℂ) * (1 + α₁) := by dsimp only [α₁]; ring
  have hnd2 : num₂ / den = (1 / 2 : ℂ) * (1 + α₂) := by dsimp only [α₂]; ring
  refine ⟨_, _, _, _, hε₁, hε₂, hδ₁, hδ₂, ?_, ?_⟩
  · rw [hcram1, hc₁_eq, hc₂_eq, hnd1, hnd2, he₁x, he₂x]
    calc
      (1 / 2 : ℂ) * (1 + α₁) * En₀ *
            ((1 + u₁) * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) +
          (1 / 2 : ℂ) * (1 + α₂) * Ep₀ *
            ((1 + u₂) * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)))
          = (1 / 2 : ℂ) *
              ((En₀ * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) * ((1 + α₁) * (1 + u₁)) +
               (Ep₀ * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) * ((1 + α₂) * (1 +
                 u₂))) := by
        ring
      _ = _ := by rw [hexp_p, hexp_n, hm1, hm2]
  · rw [hcram2, hc₁_eq, hc₂_eq, hnd1, hnd2, he₁'x, he₂'x]
    calc
      (1 / 2 : ℂ) * (1 + α₁) * En₀ *
            ((Complex.I * ρ * a) * (1 + v₁) *
              Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) +
          (1 / 2 : ℂ) * (1 + α₂) * Ep₀ *
            ((-Complex.I * ρ * a) * (1 + v₂) *
              Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ)))
          = (1 / 2 : ℂ) *
              ((Complex.I * ρ * a) * (En₀ * Complex.exp (Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) *
                ((1 + α₁) * (1 + v₁)) +
               (-Complex.I * ρ * a) * (Ep₀ * Complex.exp (-Complex.I * ρ * a * ((x - c : ℝ) : ℂ))) *
                ((1 + α₂) * (1 + v₂))) := by ring
      _ = _ := by rw [hexp_p, hexp_n, hm3, hm4]

/-- Uniform Cramer-rule sector asymptotics of `φ(x, ρ²)` and `φ'(x, ρ²)` on `[0, b]`. -/
theorem phi_sector_asymptotics_left (L : JumpSturmLiouville) (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (j : Fin 4) (ρ : ℂ),
      ρ ∈ closure (sectorS L.a₁ L.a₂ j) → ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 L.b, ∃ ε₁ ε₂ δ₁ δ₂ : ℂ,
        ‖ε₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂‖ ≤ C / ‖ρ‖ ∧
        L.phiLeft (ρ ^ 2) x = (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + ε₁) +
           Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + ε₂)) ∧
        L.phiDerivLeft (ρ ^ 2) x = (1 / 2 : ℂ) *
          ((Complex.I * ρ * L.a₁) * Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + δ₁) +
           (-Complex.I * ρ * L.a₁) * Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + δ₂)) := by
  set K := F.asympConst
  have hK : 0 ≤ K := F.asympConst_nonneg
  set C₀ : ℝ := 4 * (K + ‖L.h‖ * (1 + K) / ‖L.a₁‖) + 6 * K
  set C : ℝ := C₀ + K + C₀ * K
  set ρ₀ : ℝ := max (max F.rhoMin (6 * K + 1)) 1
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, le_max_right _ _, C, hC, fun j ρ hρ_sec hρ_norm x hx ↦ ?_⟩
  have hρ_min : F.rhoMin ≤ ‖ρ‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_6K : 6 * K + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_1 : 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hasymp : ∀ t ∈ Icc 0 L.b,
      ‖F.eLeft j 0 ρ t * Complex.exp (-Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eDerivLeft j 0 ρ t / (Complex.I * ρ * L.a₁) *
          Complex.exp (-Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eLeft j 1 ρ t * Complex.exp (Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eDerivLeft j 1 ρ t / (-Complex.I * ρ * L.a₁) *
          Complex.exp (Complex.I * ρ * L.a₁ * ((t - 0 : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ := by
    intro t ht
    have ha0 := F.eLeft_asymp j 0 ρ hρ_sec hρ_min t ht
    have ha1 := F.eLeft_asymp j 1 ρ hρ_sec hρ_min t ht
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, neg_neg] at ha0 ha1
    simpa only [sub_zero] using And.intro ha0.1 (And.intro ha0.2 (And.intro ha1.1 ha1.2))
  have hcr := birkhoff_endpoint_cramer L.hb_pos.le L.hq_int_left L.ha₁_ne hρ_1 hK hρ_6K
    (L.phi_isJumpODESol (ρ ^ 2)).1 (F.eLeft_sol j 0 ρ hρ_sec hρ_min)
    (F.eLeft_sol j 1 ρ hρ_sec hρ_min) (left_mem_Icc.mpr L.hb_pos.le)
    (L.phiLeft_zero (ρ ^ 2)) (L.phiDerivLeft_zero (ρ ^ 2)) hasymp x hx
  simpa only [sub_zero] using hcr

/-- Uniform sector-free asymptotics of `φ(x, ρ²)` and `φ'(x, ρ²)` on `[0, b]` for all `ρ` with
`ρ₀ ≤ ‖ρ‖`. -/
theorem phi_asymptotics_left (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 L.b, ∃ ε₁ ε₂ δ₁ δ₂ : ℂ,
        ‖ε₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂‖ ≤ C / ‖ρ‖ ∧
        L.phiLeft (ρ ^ 2) x = (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + ε₁) +
           Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + ε₂)) ∧
        L.phiDerivLeft (ρ ^ 2) x = (1 / 2 : ℂ) *
          ((Complex.I * ρ * L.a₁) * Complex.exp (Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + δ₁) +
           (-Complex.I * ρ * L.a₁) * Complex.exp (-Complex.I * ρ * L.a₁ * (x : ℂ)) * (1 + δ₂)) := by
  obtain ⟨ρ₀, hρ₀, C, hC, hsec⟩ := phi_sector_asymptotics_left L F
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_closure_sectorS_univ L ρ
  exact hsec j ρ hj hρ x hx

/-- Uniform Cramer-rule sector asymptotics of `ψ(x, ρ²)` and `ψ'(x, ρ²)` on `[b, T]`. -/
theorem psi_sector_asymptotics_right (L : JumpSturmLiouville) (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (j : Fin 4) (ρ : ℂ),
      ρ ∈ closure (sectorS L.a₁ L.a₂ j) → ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc L.b L.T, ∃ ε₁ ε₂ δ₁ δ₂ : ℂ,
        ‖ε₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂‖ ≤ C / ‖ρ‖ ∧
        L.psiRight (ρ ^ 2) x = (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + ε₁) +
           Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + ε₂)) ∧
        L.psiDerivRight (ρ ^ 2) x = (1 / 2 : ℂ) *
          ((-Complex.I * ρ * L.a₂) *
              Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + δ₁) +
           (Complex.I * ρ * L.a₂) *
              Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + δ₂)) := by
  set K := F.asympConst
  have hK : 0 ≤ K := F.asympConst_nonneg
  set C₀ : ℝ := 4 * (K + ‖-L.H‖ * (1 + K) / ‖L.a₂‖) + 6 * K
  set C : ℝ := C₀ + K + C₀ * K
  set ρ₀ : ℝ := max (max F.rhoMin (6 * K + 1)) 1
  have hC : 0 ≤ C := by positivity
  refine ⟨ρ₀, le_max_right _ _, C, hC, fun j ρ hρ_sec hρ_norm x hx ↦ ?_⟩
  have hρ_min : F.rhoMin ≤ ‖ρ‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_6K : 6 * K + 1 ≤ ‖ρ‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ_norm)
  have hρ_1 : 1 ≤ ‖ρ‖ := (le_max_right _ _).trans hρ_norm
  have hasymp : ∀ t ∈ Icc L.b L.T,
      ‖F.eRight j 0 ρ t * Complex.exp (-Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤
        K / ‖ρ‖ ∧
      ‖F.eDerivRight j 0 ρ t / (Complex.I * ρ * L.a₂) *
          Complex.exp (-Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ ∧
      ‖F.eRight j 1 ρ t * Complex.exp (Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤
        K / ‖ρ‖ ∧
      ‖F.eDerivRight j 1 ρ t / (-Complex.I * ρ * L.a₂) *
          Complex.exp (Complex.I * ρ * L.a₂ * ((t - L.b : ℝ) : ℂ)) - 1‖ ≤ K / ‖ρ‖ := by
    intro t ht
    have ha0 := F.eRight_asymp j 0 ρ hρ_sec hρ_min t ht
    have ha1 := F.eRight_asymp j 1 ρ hρ_sec hρ_min t ht
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_one_mul, neg_neg] at ha0 ha1
    exact ⟨ha0.1, ha0.2, ha1.1, ha1.2⟩
  obtain ⟨ε₁, ε₂, δ₁, δ₂, hε₁, hε₂, hδ₁, hδ₂, hpsi, hpsi'⟩ :=
    birkhoff_endpoint_cramer L.hb_lt.le L.hq_int_right L.ha₂_ne hρ_1 hK hρ_6K
      (L.psi_isJumpODESol (ρ ^ 2)).2.1 (F.eRight_sol j 0 ρ hρ_sec hρ_min)
      (F.eRight_sol j 1 ρ hρ_sec hρ_min) (right_mem_Icc.mpr L.hb_lt.le)
      (L.psiRight_T (ρ ^ 2)) (L.psiDerivRight_T (ρ ^ 2)) hasymp x hx
  have hexp1 : Complex.exp (Complex.I * ρ * L.a₂ * ((x - L.T : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have hexp2 : Complex.exp (-Complex.I * ρ * L.a₂ * ((x - L.T : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  refine ⟨ε₂, ε₁, δ₂, δ₁, hε₂, hε₁, hδ₂, hδ₁, ?_, ?_⟩
  · rw [hpsi, hexp1, hexp2]; ring
  · rw [hpsi', hexp1, hexp2]; ring

/-- Uniform sector-free asymptotics of `ψ(x, ρ²)` and `ψ'(x, ρ²)` on `[b, T]` for all `ρ` with
`ρ₀ ≤ ‖ρ‖`. -/
theorem psi_asymptotics_right (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc L.b L.T, ∃ ε₁ ε₂ δ₁ δ₂ : ℂ,
        ‖ε₁‖ ≤ C / ‖ρ‖ ∧ ‖ε₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂‖ ≤ C / ‖ρ‖ ∧
        L.psiRight (ρ ^ 2) x = (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + ε₁) +
           Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + ε₂)) ∧
        L.psiDerivRight (ρ ^ 2) x = (1 / 2 : ℂ) *
          ((-Complex.I * ρ * L.a₂) *
              Complex.exp (Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + δ₁) +
           (Complex.I * ρ * L.a₂) *
              Complex.exp (-Complex.I * ρ * L.a₂ * ((L.T - x : ℝ) : ℂ)) * (1 + δ₂)) := by
  obtain ⟨ρ₀, hρ₀, C, hC, hsec⟩ := psi_sector_asymptotics_right L F
  refine ⟨ρ₀, hρ₀, C, hC, fun ρ hρ x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_closure_sectorS_univ L ρ
  exact hsec j ρ hj hρ x hx

end Papers.arxiv_2402_05697
