module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Papers.arxiv_2411_07190.Defs

import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bohr Almost Periodicity and Horizontal-Strip Lower Bounds for Dirichlet Series

This module establishes the first two analytic properties of absolutely convergent Dirichlet
series `Q` with bounded real frequency support and only real zeros in S. Yu. Favorov,
*Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series*
(`arXiv:2411.07190`, lines 155–156 and 172):

1. **Bohr almost periodicity on `ℂ`**: `DirichletSeries.isAlmostPeriodicOnStrip`, proved via
   finite-sum approximation, compactness of `BohrReal`, and density of `BohrReal.realToBohr`.
2. **Uniform horizontal-strip lower bounds**:
   `DirichletSeries.exists_strip_lower_bound_of_hasOnlyRealZeros`, proved via compactness of
   `BohrReal`, the Bohr mean-value identity on countable frequency supports, and Hurwitz's
   zero-limit theorem.

## Main declarations

* `Papers.arxiv_2411_07190.DirichletSeries.isAlmostPeriodicOnStrip`
* `Papers.arxiv_2411_07190.DirichletSeries.exists_strip_lower_bound_of_hasOnlyRealZeros`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 155–156: `DirichletSeries.isAlmostPeriodicOnStrip`
* Line 172: `DirichletSeries.exists_strip_lower_bound_of_hasOnlyRealZeros`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2411_07190

/-! ### 1. Bohr Almost Periodicity of Dirichlet Series on `ℂ` -/

private lemma fourierChar_mul_coe_eq_exp (x ω : ℝ) :
    (Real.fourierChar (x * ω) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) := by
  rw [Real.fourierChar_apply]
  push_cast
  congr 1
  ring

private lemma exists_relDense_bohr_nhds (s : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, ∃ τ ∈ Set.Ioo x (x + L),
      ∀ ω ∈ s, ‖(BohrReal.realToBohr τ ω : ℂ) - 1‖ < δ := by
  let V : Set BohrReal := {χ : BohrReal | ∀ ω ∈ s, dist (χ ω) 1 < δ / 2}
  have hV_open : IsOpen V := by
    have heq : V = ⋂ ω ∈ s, {χ : BohrReal | dist (χ ω) 1 < δ / 2} := by
      ext χ
      simp [V]
    rw [heq]
    refine isOpen_biInter_finset fun ω _ ↦ ?_
    exact isOpen_lt (continuous_dist.comp ((BohrReal.continuous_eval ω).prodMk continuous_const))
      continuous_const
  have h1V : (1 : BohrReal) ∈ V := fun ω _ ↦ by simp [half_pos hδ]
  let U : BohrReal → Set BohrReal := fun ψ ↦ (fun χ : BohrReal ↦ χ * ψ⁻¹) ⁻¹' V
  have hU_open : ∀ ψ : BohrReal, IsOpen (U ψ) := fun ψ ↦
    hV_open.preimage (continuous_mul_const ψ⁻¹)
  have hU_cov : (Set.univ : Set BohrReal) ⊆ ⋃ ψ : BohrReal, U ψ := by
    intro ψ _
    refine Set.mem_iUnion.mpr ⟨ψ, ?_⟩
    simp [U, h1V]
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  have hpick : ∀ ψ : BohrReal, ∃ t : ℝ, BohrReal.realToBohr t ∈ U ψ := by
    intro ψ
    have hne : (U ψ).Nonempty := ⟨ψ, by simp [U, h1V]⟩
    exact BohrReal.denseRange_realToBohr.exists_mem_open (hU_open ψ) hne
  let tOf : BohrReal → ℝ := fun ψ ↦ Classical.choose (hpick ψ)
  have htOf : ∀ ψ : BohrReal, BohrReal.realToBohr (tOf ψ) ∈ U ψ := fun ψ ↦
    Classical.choose_spec (hpick ψ)
  let R : ℝ := if hF_ne : F.Nonempty then F.sup' hF_ne (fun ψ ↦ |tOf ψ|) + 1 else 1
  have hR_pos : 0 < R := by
    dsimp only [R]
    split_ifs with hF_ne
    · obtain ⟨ψ₀, hψ₀⟩ := hF_ne
      have h0 : 0 ≤ F.sup' ⟨ψ₀, hψ₀⟩ (fun ψ ↦ |tOf ψ|) :=
        (abs_nonneg (tOf ψ₀)).trans (Finset.le_sup' (fun ψ ↦ |tOf ψ|) hψ₀)
      linarith
    · exact zero_lt_one
  refine ⟨2 * R + 1, by linarith, fun x ↦ ?_⟩
  let c : ℝ := x + R + 1 / 2
  have hc_mem : BohrReal.realToBohr c ∈ ⋃ ψ ∈ F, U ψ := hF (Set.mem_univ _)
  simp only [Set.mem_iUnion, exists_prop] at hc_mem
  obtain ⟨ψ, hψF, hcψ⟩ := hc_mem
  have htψ : BohrReal.realToBohr (tOf ψ) ∈ U ψ := htOf ψ
  refine ⟨c - tOf ψ, ?_, fun ω hω ↦ ?_⟩
  · have hF_ne : F.Nonempty := ⟨ψ, hψF⟩
    have hle : |tOf ψ| ≤ F.sup' hF_ne (fun ψ' ↦ |tOf ψ'|) :=
      Finset.le_sup' (fun ψ' ↦ |tOf ψ'|) hψF
    have habs : |tOf ψ| < R := by
      dsimp only [R]
      split_ifs
      linarith
    rw [abs_lt] at habs
    constructor <;> dsimp only [c] <;> linarith
  · have h1 : ‖((BohrReal.realToBohr c * ψ⁻¹) ω : ℂ) - 1‖ < δ / 2 := by
      rw [← dist_eq_norm]
      exact hcψ ω hω
    have h2 : ‖((BohrReal.realToBohr (tOf ψ) * ψ⁻¹) ω : ℂ) - 1‖ < δ / 2 := by
      rw [← dist_eq_norm]
      exact htψ ω hω
    have hprod : BohrReal.realToBohr (c - tOf ψ) =
        (BohrReal.realToBohr c * ψ⁻¹) * (BohrReal.realToBohr (tOf ψ) * ψ⁻¹)⁻¹ := by
      rw [sub_eq_add_neg, BohrReal.realToBohr_add, BohrReal.realToBohr_neg]
      group
    rw [hprod, BohrReal.mul_apply, BohrReal.inv_apply, Circle.coe_mul, Circle.coe_inv]
    set a : Circle := (BohrReal.realToBohr c * ψ⁻¹) ω
    set b : Circle := (BohrReal.realToBohr (tOf ψ) * ψ⁻¹) ω
    have hb_ne : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
    calc
      ‖(a : ℂ) * (b : ℂ)⁻¹ - 1‖ = ‖((a : ℂ) - (b : ℂ)) * (b : ℂ)⁻¹‖ := by
        congr 1; field_simp [hb_ne]
      _ = ‖(a : ℂ) - (b : ℂ)‖ * ‖(b : ℂ)⁻¹‖ := norm_mul _ _
      _ = ‖((a : ℂ) - 1) - ((b : ℂ) - 1)‖ := by simp [Circle.norm_coe]
      _ ≤ ‖(a : ℂ) - 1‖ + ‖(b : ℂ) - 1‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ

/-- Every absolutely convergent Dirichlet series `Q` with bounded real frequency support is Bohr
almost periodic on the entire complex plane `S_{(-∞, +∞)}` (lines 155–156 of `main.tex`). -/
theorem DirichletSeries.isAlmostPeriodicOnStrip (Q : DirichletSeries) :
    IsAlmostPeriodicOnStrip (Q : ℂ → ℂ) ⊥ ⊤ := by
  refine ⟨Q.differentiable.continuous.continuousOn, fun α' β' ε _ hαβ _ hε ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := Q.exists_freq_bound
  let Y : ℝ := max |α'| |β'|
  have hY0 : 0 ≤ Y := le_trans (abs_nonneg α') (le_max_left _ _)
  let E : ℝ := Real.exp (2 * Real.pi * M * Y)
  have hE_pos : 0 < E := Real.exp_pos _
  let A : ℝ := ∑' ω : ℝ, ‖Q.coeff ω‖
  have hA0 : 0 ≤ A := tsum_nonneg fun _ ↦ norm_nonneg _
  have hsum_coeff : HasSum (fun ω : ℝ ↦ ‖Q.coeff ω‖) A := Q.summable_norm_coeff.hasSum
  have hev : ∀ᶠ s : Finset ℝ in atTop, A - ε / (4 * E) < ∑ ω ∈ s, ‖Q.coeff ω‖ :=
    (tendsto_order.1 hsum_coeff).1 (A - ε / (4 * E)) (sub_lt_self A (by positivity))
  obtain ⟨s, hs⟩ := hev.exists
  let δ : ℝ := ε / (2 * E * (A + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨L, hL_pos, hL⟩ := exists_relDense_bohr_nhds s hδ_pos
  refine ⟨L, hL_pos, fun x ↦ ?_⟩
  obtain ⟨τ, hτ_mem, hτ⟩ := hL x
  refine ⟨τ, hτ_mem, fun u y hyα hyβ ↦ ?_⟩
  have hyY : |y| ≤ Y := by
    rw [abs_le]
    have h1 : -Y ≤ α' := neg_le.mp ((neg_le_abs α').trans (le_max_left _ _))
    have h2 : β' ≤ Y := (le_abs_self β').trans (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩
  let z : ℂ := ((u + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I
  let w : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have hdiff_tsum : Q z - Q w =
      ∑' ω : ℝ, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) *
        (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1) := by
    rw [DirichletSeries.eval_def, DirichletSeries.eval_def,
      ← (Q.summable_term z).tsum_sub (Q.summable_term w)]
    refine tsum_congr fun ω ↦ ?_
    have hexp_split : Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) =
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) *
          Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [z, w, Complex.ofReal_add]
      ring
    rw [hexp_split]
    ring
  let g₁ : ℝ → ℝ := fun ω ↦ if ω ∈ s then ‖Q.coeff ω‖ * E * δ else 0
  let g₂ : ℝ → ℝ := fun ω ↦ if ω ∈ s then 0 else ‖Q.coeff ω‖ * E * 2
  let g : ℝ → ℝ := fun ω ↦ g₁ ω + g₂ ω
  have hg₁ : Summable g₁ := summable_of_ne_finset_zero (s := s) fun ω hω ↦ by simp [g₁, hω]
  have hg₂ : Summable g₂ := by
    refine (Q.summable_norm_coeff.mul_right (E * 2)).of_nonneg_of_le
      (fun ω ↦ by dsimp only [g₂]; split_ifs <;> positivity)
      (fun ω ↦ ?_)
    dsimp only [g₂]
    split_ifs
    · positivity
    · nlinarith [norm_nonneg (Q.coeff ω)]
  have hg_sum : Summable g := hg₁.add hg₂
  have hterm_le : ∀ ω : ℝ,
      ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) *
        (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1)‖ ≤ g ω := by
    intro ω
    by_cases hω0 : Q.coeff ω = 0
    · dsimp only [g, g₁, g₂]
      rw [hω0]
      split_ifs <;> simp
    · have hw_re : (2 * Real.pi * Complex.I * (ω : ℂ) * w).re = -2 * Real.pi * ω * y := by
        simp [w, Complex.mul_re, Complex.mul_im]
      have hexp_w : ‖Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)‖ ≤ E := by
        rw [Complex.norm_exp, hw_re]
        refine Real.exp_le_exp.mpr ?_
        have hprod : -ω * y ≤ M * Y := by
          calc -ω * y ≤ |-ω * y| := le_abs_self _
            _ = |ω| * |y| := by rw [abs_mul, abs_neg]
            _ ≤ M * Y := mul_le_mul (hM ω hω0) hyY (abs_nonneg y) hM0
        nlinarith [Real.pi_pos]
      rw [norm_mul, norm_mul]
      dsimp only [g, g₁, g₂]
      split_ifs with hωs
      · rw [add_zero]
        have hτ_ω : ‖Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1‖ ≤ δ := by
          rw [← fourierChar_mul_coe_eq_exp τ ω]
          exact (hτ ω hωs).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_w (norm_nonneg _)) hτ_ω
          (norm_nonneg _) (by positivity)
      · rw [zero_add]
        have hτ_2 : ‖Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1‖ ≤ 2 := by
          calc
            ‖Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1‖
                ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ))‖ + ‖(1 : ℂ)‖ :=
                  norm_sub_le _ _
            _ = 2 := by
                  rw [← fourierChar_mul_coe_eq_exp τ ω, Circle.norm_coe, norm_one]
                  norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_w (norm_nonneg _)) hτ_2
          (norm_nonneg _) (by positivity)
  have hsum_g : ∑' ω : ℝ, g ω < ε := by
    have hsplit : ∑' ω : ℝ, g ω =
        (∑ ω ∈ s, ‖Q.coeff ω‖ * E * δ) + (∑' ω : ℝ, g₂ ω) := by
      rw [hg₁.tsum_add hg₂, tsum_eq_sum (s := s) (fun ω hω ↦ by simp [g₁, hω])]
      congr 1
      exact Finset.sum_congr rfl fun ω hω ↦ by simp [g₁, hω]
    have htail : (∑' ω : ℝ, if ω ∈ s then 0 else ‖Q.coeff ω‖) = A - ∑ ω ∈ s, ‖Q.coeff ω‖ := by
      have hsplit_norm :
          (∑' ω : ℝ, if ω ∈ s then ‖Q.coeff ω‖ else 0) +
            (∑' ω : ℝ, if ω ∈ s then 0 else ‖Q.coeff ω‖) = A := by
        rw [← (summable_of_ne_finset_zero (s := s) fun ω hω ↦ by simp [hω]).tsum_add
          (Q.summable_norm_coeff.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by split_ifs <;> simp))]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω : ω ∈ s <;> simp [hω]
      have hfin_norm : (∑' ω : ℝ, if ω ∈ s then ‖Q.coeff ω‖ else 0) = ∑ ω ∈ s, ‖Q.coeff ω‖ := by
        rw [tsum_eq_sum (s := s) (fun ω hω ↦ by simp [hω])]
        exact Finset.sum_congr rfl fun ω hω ↦ by simp [hω]
      linarith
    have hsum1 : ∑ ω ∈ s, ‖Q.coeff ω‖ * E * δ ≤ A * E * δ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hle : ∑ ω ∈ s, ‖Q.coeff ω‖ ≤ A :=
        Summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _) Q.summable_norm_coeff
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hE_pos.le) hδ_pos.le
    have hsum2 : ∑' ω : ℝ, g₂ ω = (A - ∑ ω ∈ s, ‖Q.coeff ω‖) * (E * 2) := by
      have hpull : g₂ = fun ω : ℝ ↦ (if ω ∈ s then 0 else ‖Q.coeff ω‖) * (E * 2) := by
        ext ω
        dsimp only [g₂]
        split_ifs <;> ring
      rw [hpull, tsum_mul_right, htail]
    have hb1 : A * E * δ < ε / 2 := by
      dsimp only [δ]
      have hlt : A / (A + 1) < 1 := (div_lt_one (by linarith)).mpr (lt_add_one A)
      calc
        A * E * (ε / (2 * E * (A + 1))) = (ε / 2) * (A / (A + 1)) := by
          field_simp [hE_pos.ne']
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hε)
        _ = ε / 2 := mul_one _
    have hb2 : (A - ∑ ω ∈ s, ‖Q.coeff ω‖) * (E * 2) < ε / 2 := by
      calc
        (A - ∑ ω ∈ s, ‖Q.coeff ω‖) * (E * 2)
            < (ε / (4 * E)) * (E * 2) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hE_pos.ne']; ring
    rw [hsplit, hsum2]
    linarith
  have hnorm_sum : Summable fun ω : ℝ ↦
      ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) *
        (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1)‖ :=
    hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [hdiff_tsum]
  calc
    ‖∑' ω : ℝ, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) *
        (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1)‖
        ≤ ∑' ω : ℝ, ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) *
            (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (τ : ℂ)) - 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' ω : ℝ, g ω := hnorm_sum.tsum_le_tsum hterm_le hg_sum
    _ < ε := hsum_g

/-! ### 2. Bohr Limit Series, Bohr Mean Value, and Hurwitz Zero-Avoidance -/

/-- Twist of a `DirichletSeries` by a character `χ : BohrReal`. -/
private def DirichletSeries.bohrShift (Q : DirichletSeries) (χ : BohrReal) : DirichletSeries where
  freqSet := Q.freqSet
  coeff ω := Q.coeff ω * (χ ω : ℂ)
  isBounded_freqSet := Q.isBounded_freqSet
  support_coeff_subset ω hω := Q.support_coeff_subset fun h0 ↦ hω (by simp [h0])
  summable_norm_coeff := by
    simpa [norm_mul, Circle.norm_coe] using Q.summable_norm_coeff

private lemma DirichletSeries.bohrShift_realToBohr (Q : DirichletSeries) (x : ℝ) (w : ℂ) :
    Q.bohrShift (BohrReal.realToBohr x) w = Q (w + (x : ℂ)) := by
  rw [DirichletSeries.eval_def, DirichletSeries.eval_def]
  refine tsum_congr fun ω ↦ ?_
  dsimp only [DirichletSeries.bohrShift]
  rw [BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma DirichletSeries.tendstoLocallyUniformlyOn_bohrShift
    {ι : Type*} {l : Filter ι} (Q : DirichletSeries) {x : ι → ℝ} {χ : BohrReal}
    (hx : Tendsto (fun n ↦ BohrReal.realToBohr (x n)) l (𝓝 χ)) :
    TendstoLocallyUniformlyOn (fun n (w : ℂ) ↦ Q (w + (x n : ℂ)))
      (Q.bohrShift χ : ℂ → ℂ) l Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  by_cases hKne : K.Nonempty
  · obtain ⟨M, hM0, hM⟩ := Q.exists_freq_bound
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let Y : ℝ := max R 0
    let u : ℝ → ℝ := fun ω ↦ ‖Q.coeff ω‖ * Real.exp (2 * Real.pi * M * Y)
    have hu : Summable u := Q.summable_norm_coeff.mul_right _
    rw [tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ᶠ s : Finset ℝ in atTop,
        (∑' ω : ℝ, u ω) - ε / 4 < ∑ ω ∈ s, u ω :=
      (tendsto_order.1 hu.hasSum).1 _ (sub_lt_self _ (by positivity))
    obtain ⟨s, hs⟩ := hev.exists
    let δ : ℝ := ε / (2 * ((∑' ω : ℝ, u ω) + 1))
    have hfin : ∀ᶠ n in l, ∀ ω ∈ s,
        ‖(BohrReal.realToBohr (x n) ω : ℂ) - (χ ω : ℂ)‖ < δ := by
      have hcoord : ∀ ω ∈ s, ∀ᶠ n in l,
          ‖(BohrReal.realToBohr (x n) ω : ℂ) - (χ ω : ℂ)‖ < δ := by
        intro ω _
        have hc : Tendsto (fun n ↦ (BohrReal.realToBohr (x n) ω : ℂ)) l (𝓝 (χ ω : ℂ)) :=
          (continuous_subtype_val.comp (BohrReal.continuous_eval ω)).continuousAt.tendsto.comp hx
        exact (tendsto_iff_norm_sub_tendsto_zero.1 hc).eventually
          (gt_mem_nhds (by positivity))
      exact eventually_all_finset s |>.mpr hcoord
    filter_upwards [hfin] with n hn w hw
    rw [dist_eq_norm, ← Q.bohrShift_realToBohr (x n) w, DirichletSeries.eval_def,
      DirichletSeries.eval_def,
      ← ((Q.bohrShift χ).summable_term w).tsum_sub
        ((Q.bohrShift (BohrReal.realToBohr (x n))).summable_term w)]
    have hw_im : |w.im| ≤ Y := by
      have hwR : ‖w‖ ≤ R := by simpa using hR hw
      exact (Complex.abs_im_le_norm w).trans (hwR.trans (le_max_left R 0))
    have hexp_bound : ∀ ω : ℝ,
        ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)‖ ≤ u ω := by
      intro ω
      by_cases hω0 : Q.coeff ω = 0
      · simp [u, hω0]
      · have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * w).re = -2 * Real.pi * ω * w.im := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [norm_mul, Complex.norm_exp, hre]
        dsimp only [u]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hprod : -ω * w.im ≤ M * Y := by
          calc -ω * w.im ≤ |-ω * w.im| := le_abs_self _
            _ = |ω| * |w.im| := by rw [abs_mul, abs_neg]
            _ ≤ M * Y := mul_le_mul (hM ω hω0) hw_im (abs_nonneg w.im) hM0
        nlinarith [Real.pi_pos]
    let g₁ : ℝ → ℝ := fun ω ↦ if ω ∈ s then u ω * δ else 0
    let g₂ : ℝ → ℝ := fun ω ↦ if ω ∈ s then 0 else u ω * 2
    let g : ℝ → ℝ := fun ω ↦ g₁ ω + g₂ ω
    have hg₁ : Summable g₁ := summable_of_ne_finset_zero (s := s) fun ω hω ↦ by simp [g₁, hω]
    have hg₂ : Summable g₂ := by
      refine (hu.mul_right 2).of_nonneg_of_le
        (fun ω ↦ by dsimp only [g₂]; split_ifs <;> positivity)
        (fun ω ↦ ?_)
      dsimp only [g₂]
      split_ifs
      · positivity
      · exact le_rfl
    have hg_sum : Summable g := hg₁.add hg₂
    have hterm_le : ∀ ω : ℝ,
        ‖(Q.bohrShift χ).coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) -
          (Q.bohrShift (BohrReal.realToBohr (x n))).coeff ω *
            Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)‖ ≤ g ω := by
      intro ω
      have hfac :
          (Q.bohrShift χ).coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) -
            (Q.bohrShift (BohrReal.realToBohr (x n))).coeff ω *
              Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) =
          (Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)) *
            ((χ ω : ℂ) - (BohrReal.realToBohr (x n) ω : ℂ)) := by
        dsimp only [DirichletSeries.bohrShift]
        ring
      rw [hfac, norm_mul]
      dsimp only [g, g₁, g₂]
      split_ifs with hωs
      · rw [add_zero, norm_sub_rev]
        exact mul_le_mul (hexp_bound ω) (hn ω hωs).le (norm_nonneg _) (by positivity)
      · rw [zero_add]
        have h2 : ‖(χ ω : ℂ) - (BohrReal.realToBohr (x n) ω : ℂ)‖ ≤ 2 := by
          calc
            ‖(χ ω : ℂ) - (BohrReal.realToBohr (x n) ω : ℂ)‖
                ≤ ‖(χ ω : ℂ)‖ + ‖(BohrReal.realToBohr (x n) ω : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by simp [Circle.norm_coe]; norm_num
        exact mul_le_mul (hexp_bound ω) h2 (norm_nonneg _) (by positivity)
    have hsum_g : ∑' ω : ℝ, g ω < ε := by
      have hsplit : ∑' ω : ℝ, g ω = (∑ ω ∈ s, u ω * δ) + (∑' ω : ℝ, g₂ ω) := by
        rw [hg₁.tsum_add hg₂, tsum_eq_sum (s := s) (fun ω hω ↦ by simp [g₁, hω])]
        congr 1
        exact Finset.sum_congr rfl fun ω hω ↦ by simp [g₁, hω]
      have htail : (∑' ω : ℝ, if ω ∈ s then 0 else u ω) = (∑' ω : ℝ, u ω) - ∑ ω ∈ s, u ω := by
        have hsplit_u :
            (∑' ω : ℝ, if ω ∈ s then u ω else 0) +
              (∑' ω : ℝ, if ω ∈ s then 0 else u ω) = ∑' ω : ℝ, u ω := by
          rw [← (summable_of_ne_finset_zero (s := s) fun ω hω ↦ by simp [hω]).tsum_add
            (hu.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
              (fun _ ↦ by split_ifs; { dsimp only [u]; positivity }; exact le_rfl))]
          refine tsum_congr fun ω ↦ ?_
          by_cases hω : ω ∈ s <;> simp [hω]
        have hfin_u : (∑' ω : ℝ, if ω ∈ s then u ω else 0) = ∑ ω ∈ s, u ω := by
          rw [tsum_eq_sum (s := s) (fun ω hω ↦ by simp [hω])]
          exact Finset.sum_congr rfl fun ω hω ↦ by simp [hω]
        linarith
      have hsum1 : ∑ ω ∈ s, u ω * δ ≤ (∑' ω : ℝ, u ω) * δ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Summable.sum_le_tsum s (fun _ _ ↦ by positivity) hu) (by positivity)
      have hsum2 : ∑' ω : ℝ, g₂ ω = ((∑' ω : ℝ, u ω) - ∑ ω ∈ s, u ω) * 2 := by
        have hpull : g₂ = fun ω : ℝ ↦ (if ω ∈ s then 0 else u ω) * 2 := by
          ext ω
          dsimp only [g₂]
          split_ifs <;> ring
        rw [hpull, tsum_mul_right, htail]
      have hU0 : 0 ≤ ∑' ω : ℝ, u ω := tsum_nonneg fun _ ↦ by positivity
      have hb1 : (∑' ω : ℝ, u ω) * δ < ε / 2 := by
        dsimp only [δ]
        have hlt : (∑' ω : ℝ, u ω) / ((∑' ω : ℝ, u ω) + 1) < 1 :=
          (div_lt_one (by linarith)).mpr (lt_add_one _)
        calc
          (∑' ω : ℝ, u ω) * (ε / (2 * ((∑' ω : ℝ, u ω) + 1)))
              = (ε / 2) * ((∑' ω : ℝ, u ω) / ((∑' ω : ℝ, u ω) + 1)) := by field_simp
          _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hε)
          _ = ε / 2 := mul_one _
      have hb2 : ((∑' ω : ℝ, u ω) - ∑ ω ∈ s, u ω) * 2 < ε / 2 := by linarith
      rw [hsplit, hsum2]
      linarith
    have hnorm_sum : Summable fun ω : ℝ ↦
        ‖(Q.bohrShift χ).coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) -
          (Q.bohrShift (BohrReal.realToBohr (x n))).coeff ω *
            Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)‖ :=
      hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    calc
      ‖∑' ω : ℝ, ((Q.bohrShift χ).coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) -
          (Q.bohrShift (BohrReal.realToBohr (x n))).coeff ω *
            Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w))‖
          ≤ ∑' ω : ℝ,
              ‖(Q.bohrShift χ).coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w) -
                (Q.bohrShift (BohrReal.realToBohr (x n))).coeff ω *
                  Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * w)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' ω : ℝ, g ω := hnorm_sum.tsum_le_tsum hterm_le hg_sum
      _ < ε := hsum_g
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    simp [TendstoUniformlyOn]

private lemma bohrMeanValue_exp_tendsto (δ : ℝ) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
          Complex.exp (2 * Real.pi * Complex.I * (δ : ℂ) * (x : ℂ)))
      atTop (𝓝 (if δ = 0 then (1 : ℂ) else 0)) := by
  by_cases hδ : δ = 0
  · subst hδ
    simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have hev : ∀ᶠ T : ℝ in atTop,
        ((2 * T : ℂ)⁻¹) * ((T - -T : ℝ) : ℂ) = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have h2T : (2 * T : ℂ) ≠ 0 := by
        exact_mod_cast (show 2 * T ≠ 0 by linarith)
      have hsub : ((T - -T : ℝ) : ℂ) = (2 * T : ℂ) := by
        push_cast
        ring
      rw [hsub, inv_mul_cancel₀ h2T]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with T hT
    exact hT.symm
  · simp only [hδ, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * Complex.I * (δ : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hδ]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, Complex.exp (c * (x : ℂ))‖ ≤
          (1 / ‖c‖) * T⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [integral_exp_mul_complex hc, norm_mul, norm_inv, norm_div]
      have h2T : ‖(2 * T : ℂ)‖ = 2 * T := by
        have : (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hnum : ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
        have hre1 : (c * (T : ℂ)).re = 0 := by simp [c, Complex.mul_re]
        have hre2 : (c * ((-T : ℝ) : ℂ)).re = 0 := by simp [c, Complex.mul_re]
        calc
          ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖
              ≤ ‖Complex.exp (c * (T : ℂ))‖ + ‖Complex.exp (c * ((-T : ℝ) : ℂ))‖ :=
                norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp, hre1, Complex.norm_exp, hre2]; norm_num
      rw [h2T]
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc
        (2 * T)⁻¹ * (‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ / ‖c‖)
            ≤ (2 * T)⁻¹ * (2 / ‖c‖) := by gcongr
        _ = (1 / ‖c‖) * T⁻¹ := by field_simp
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using tendsto_inv_atTop_zero.const_mul (1 / ‖c‖)

private lemma bohrMeanValue_tendsto_of_l1 (a : ℝ → ℂ) (ha : Summable fun ω : ℝ ↦ ‖a ω‖) (ω₀ : ℝ) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
          (∑' ω : ℝ, a ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ)))
      atTop (𝓝 (a ω₀)) := by
  have hsupp_eq : Function.support a = Function.support fun ω : ℝ ↦ ‖a ω‖ := by
    ext ω
    simp
  have : Countable (Function.support a) :=
    (hsupp_eq ▸ ha.countable_support).to_subtype
  let F : ℝ → ℝ → ℂ := fun ω x ↦
    a ω * Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ))
  have hrewrite : ∀ x : ℝ,
      (∑' ω : ℝ, a ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ)) =
      ∑' ω : ℝ, F ω x := by
    intro x
    have hs : Summable fun ω : ℝ ↦
        a ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) :=
      Summable.of_norm <| by
        simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using ha
    rw [← hs.tsum_mul_right]
    refine tsum_congr fun ω ↦ ?_
    dsimp only [F]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hterm_norm : ∀ (ω x : ℝ), ‖F ω x‖ = ‖a ω‖ := by
    intro ω x
    dsimp only [F]
    have hre : (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hint_swap : ∀ T : ℝ, 0 ≤ T →
      (∫ x : ℝ in (-T)..T, ∑' ω : ℝ, F ω x) =
        ∑' ω : ℝ, ∫ x : ℝ in (-T)..T, F ω x := by
    intro T hT
    have hsub1 : ∀ x : ℝ, (∑' ω : ℝ, F ω x) = ∑' ω : Function.support a, F ω.1 x := by
      intro x
      refine (tsum_subtype_eq_of_support_subset fun ω hω ↦ ?_).symm
      simp only [Function.mem_support, F, ne_eq, mul_eq_zero, Complex.exp_ne_zero,
        or_false] at hω
      exact hω
    have hsub2 : (∑' ω : ℝ, ∫ x : ℝ in (-T)..T, F ω x) =
        ∑' ω : Function.support a, ∫ x : ℝ in (-T)..T, F ω.1 x := by
      refine (tsum_subtype_eq_of_support_subset fun ω hω ↦ ?_).symm
      simp only [Function.mem_support, ne_eq] at hω ⊢
      intro ha0
      apply hω
      have hF0 : F ω = fun _ ↦ 0 := by ext x; simp [F, ha0]
      rw [hF0]
      simp
    simp_rw [hsub1]
    rw [hsub2, intervalIntegral.integral_of_le (by linarith)]
    have hF_int : ∀ ω : Function.support a, MeasureTheory.Integrable (F ω.1)
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioc (-T) T)) := by
      intro ω
      refine Continuous.integrableOn_Ioc ?_
      dsimp only [F]
      fun_prop
    have hF_sum : Summable fun ω : Function.support a ↦
        ∫ x : ℝ in Set.Ioc (-T) T, ‖F ω.1 x‖ := by
      simp_rw [hterm_norm, MeasureTheory.integral_const, smul_eq_mul]
      exact (ha.subtype (fun ω ↦ ω ∈ Function.support a)).mul_left _
    have hres := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    simpa only [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] using hres.symm
  have hdom : ∀ (T : ℝ), 0 < T → ∀ ω : ℝ,
      ‖((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ω x‖ ≤ ‖a ω‖ := by
    intro T hT ω
    rw [norm_mul, norm_inv]
    have h2T : ‖(2 * T : ℂ)‖ = 2 * T := by
      have : (2 * T : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hint_le : ‖∫ x : ℝ in (-T)..T, F ω x‖ ≤ ‖a ω‖ * |T - -T| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ (hterm_norm ω x).le
    have habs : |T - -T| = 2 * T := by
      rw [show T - -T = 2 * T by ring, abs_of_pos (by linarith)]
    rw [habs] at hint_le
    rw [h2T]
    calc
      (2 * T)⁻¹ * ‖∫ x : ℝ in (-T)..T, F ω x‖
          ≤ (2 * T)⁻¹ * (‖a ω‖ * (2 * T)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ‖a ω‖ := by field_simp
  have hpoint : ∀ ω : ℝ,
      Tendsto (fun T : ℝ ↦ ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ω x)
        atTop (𝓝 (if ω = ω₀ then a ω₀ else 0)) := by
    intro ω
    have hpull : ∀ T : ℝ, ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ω x =
        a ω * (((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
          Complex.exp (2 * Real.pi * Complex.I * ((ω - ω₀ : ℝ) : ℂ) * (x : ℂ))) := by
      intro T
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul]
      ring
    simp_rw [hpull]
    have hlim := (bohrMeanValue_exp_tendsto (ω - ω₀)).const_mul (a ω)
    convert hlim using 2
    by_cases hω : ω = ω₀
    · subst hω; simp
    · have hsub : ω - ω₀ ≠ 0 := sub_ne_zero.mpr hω
      simp [hω, hsub]
  have htsum_lim :
      Tendsto
        (fun T : ℝ ↦ ∑' ω : ℝ, ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T, F ω x)
        atTop (𝓝 (∑' ω : ℝ, if ω = ω₀ then a ω₀ else 0)) :=
    tendsto_tsum_of_dominated_convergence ha hpoint
      (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ω ↦ hdom T hT ω)
  rw [tsum_ite_eq] at htsum_lim
  refine htsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp_rw [hrewrite]
  rw [hint_swap T hT.le, tsum_mul_left]

private lemma DirichletSeries.bohrShift_ne_zero_of_ne_zero {Q : DirichletSeries}
    (hne : ∃ z : ℂ, Q z ≠ 0) (χ : BohrReal) :
    ∃ w : ℂ, Q.bohrShift χ w ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hex_ω : ∃ ω₀ : ℝ, Q.coeff ω₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz₀
    rw [DirichletSeries.eval_def]
    simp [hall]
  obtain ⟨ω₀, hω₀⟩ := hex_ω
  by_contra hzero
  push Not at hzero
  have hlim := bohrMeanValue_tendsto_of_l1 (Q.bohrShift χ).coeff
    (Q.bohrShift χ).summable_norm_coeff ω₀
  have hzero_int : ∀ T : ℝ,
      ((2 * T : ℂ)⁻¹) * ∫ x : ℝ in (-T)..T,
        (∑' ω : ℝ, (Q.bohrShift χ).coeff ω *
          Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω₀ : ℂ) * (x : ℂ)) = 0 := by
    intro T
    have hfun : ∀ x : ℝ,
        (∑' ω : ℝ, (Q.bohrShift χ).coeff ω *
          Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) = 0 := fun x ↦ by
      rw [← DirichletSeries.eval_def]
      exact hzero (x : ℂ)
    simp [hfun]
  simp_rw [hzero_int] at hlim
  have hcoeff0 : (Q.bohrShift χ).coeff ω₀ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  dsimp only [DirichletSeries.bohrShift] at hcoeff0
  rw [mul_eq_zero] at hcoeff0
  rcases hcoeff0 with hq0 | hχ0
  · exact hω₀ hq0
  · exact Circle.coe_ne_zero (χ ω₀) hχ0

private lemma hurwitz_exists_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hF_diff : ∀ᶠ n in l, Differentiable ℂ (F n))
    (hF_lim : TendstoLocallyUniformlyOn F f l Set.univ)
    (hf_ne : ∃ z : ℂ, f z ≠ 0) (hfw₀ : f w₀ = 0) :
    ∀ᶠ n in l, ∃ w ∈ Metric.closedBall w₀ r, F n w = 0 := by
  have hf_diff : DifferentiableOn ℂ f Set.univ :=
    hF_lim.differentiableOn (hF_diff.mono fun _ h ↦ h.differentiableOn) isOpen_univ
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf_diff.analyticOnNhd isOpen_univ
  have hev_ne : ∀ᶠ w in 𝓝[≠] w₀, f w ≠ 0 := by
    rcases hf_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
      hzero | hne
    · obtain ⟨z, hz⟩ := hf_ne
      exact False.elim (hz (hzero (Set.mem_univ z)))
    · have hmem := mem_codiscreteWithin.mp hne w₀ (Set.mem_univ w₀)
      rw [← Set.compl_eq_univ_sdiff, Filter.disjoint_principal_right, compl_compl] at hmem
      exact hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev_ne
  let ρ : ℝ := min (r / 2) (δ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (half_pos hδ₀_pos)
  have hρ_le_r : ρ ≤ r := (min_le_left _ _).trans (half_le_self hr.le)
  have hρ_lt_δ₀ : ρ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
  have hsphere_ne : ∀ w ∈ Metric.sphere w₀ ρ, f w ≠ 0 := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    apply hδ₀
    · rw [dist_eq_norm, hw]
      exact hρ_lt_δ₀
    · intro hww₀
      rw [hww₀, sub_self, norm_zero] at hw
      linarith
  have hsphere_ne_emp : (Metric.sphere w₀ ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ_pos.le
  have hcont_norm : ContinuousOn (fun w : ℂ ↦ ‖f w‖) (Metric.sphere w₀ ρ) :=
    (hf_diff.continuousOn.mono (Set.subset_univ _)).norm
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_sphere w₀ ρ).exists_isMinOn hsphere_ne_emp hcont_norm
  let m : ℝ := ‖f w_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hsphere_ne w_min hw_min_mem)
  have hunif_cb : TendstoUniformlyOn F f l (Metric.closedBall w₀ ρ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hF_lim
      (Metric.closedBall w₀ ρ) (Set.subset_univ _) (isCompact_closedBall w₀ ρ)
  have hunif_sp : ∀ᶠ n in l, ∀ w ∈ Metric.sphere w₀ ρ, ‖f w - F n w‖ < m / 2 := by
    filter_upwards [(tendstoUniformlyOn_iff.1 hunif_cb) (m / 2) (half_pos hm_pos)] with n hn w hw
    rw [← dist_eq_norm]
    exact hn w (Metric.sphere_subset_closedBall hw)
  have hw₀_lim : ∀ᶠ n in l, ‖F n w₀‖ < m / 2 := by
    have ht : Tendsto (fun n ↦ F n w₀) l (𝓝 (f w₀)) := hF_lim.tendsto_at (Set.mem_univ w₀)
    rw [hfw₀] at ht
    exact (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually (gt_mem_nhds (half_pos hm_pos))
  filter_upwards [hF_diff, hunif_sp, hw₀_lim] with n hn_diff hn_sp hn_w₀
  by_contra hno_zero
  push Not at hno_zero
  have hno_cb : ∀ w ∈ Metric.closedBall w₀ ρ, F n w ≠ 0 := fun w hw ↦
    hno_zero w (Metric.closedBall_subset_closedBall hρ_le_r hw)
  let g : ℂ → ℂ := fun w ↦ (F n w)⁻¹
  have hcl_sub : closure (Metric.ball w₀ ρ) ⊆ Metric.closedBall w₀ ρ :=
    isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall
  have hg_diff : DiffContOnCl ℂ g (Metric.ball w₀ ρ) := by
    have hdiff_cb : DifferentiableOn ℂ g (Metric.closedBall w₀ ρ) := fun w hw ↦
      (hn_diff.differentiableAt.inv (hno_cb w hw)).differentiableWithinAt
    exact ⟨hdiff_cb.mono Metric.ball_subset_closedBall, hdiff_cb.continuousOn.mono hcl_sub⟩
  have hg_front : ∀ w ∈ frontier (Metric.ball w₀ ρ), ‖g w‖ ≤ (m / 2)⁻¹ := by
    intro w hw
    rw [frontier_ball w₀ hρ_pos.ne'] at hw
    have hw_sp : w ∈ Metric.sphere w₀ ρ := hw
    have hFn_ge : m / 2 ≤ ‖F n w‖ := by
      have hm_le : m ≤ ‖f w‖ := hw_min hw_sp
      have hsub : ‖f w - F n w‖ < m / 2 := hn_sp w hw_sp
      have htri : ‖f w‖ ≤ ‖F n w‖ + ‖f w - F n w‖ := by
        simpa [sub_add_cancel] using norm_add_le (F n w) (f w - F n w)
      linarith
    dsimp only [g]
    rw [norm_inv]
    exact inv_anti₀ (half_pos hm_pos) hFn_ge
  have hw₀_cl : w₀ ∈ closure (Metric.ball w₀ ρ) :=
    subset_closure (Metric.mem_ball_self hρ_pos)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hg_diff hg_front hw₀_cl
  dsimp only [g] at hmax
  rw [norm_inv] at hmax
  have hFn0_pos : 0 < ‖F n w₀‖ :=
    norm_pos_iff.mpr (hno_cb w₀ (Metric.mem_closedBall_self hρ_pos.le))
  have hcontr : m / 2 ≤ ‖F n w₀‖ := by
    have h1 := inv_anti₀ (inv_pos.mpr hFn0_pos) hmax
    rwa [inv_inv, inv_inv] at h1
  linarith

/-- Uniform positive lower bound for `‖Q z‖` on `|z.im| ≤ Y` at distance at least `ε > 0`
from the zero set of `Q`. -/
lemma DirichletSeries.exists_lower_bound_of_dist_zeros
    {Q : DirichletSeries} (hne : ∃ z : ℂ, Q z ≠ 0)
    {Y ε : ℝ} (hY : 0 ≤ Y) (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, |z.im| ≤ Y →
      (∀ w : ℂ, Q w = 0 → ε ≤ dist z w) → m ≤ ‖Q z‖ := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ z : ℂ, |z.im| ≤ Y ∧
      (∀ w : ℂ, Q w = 0 → ε ≤ dist z w) ∧ ‖Q z‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    exact hno (1 / ((n : ℝ) + 1)) (by positivity)
  let z : ℕ → ℂ := fun n ↦ Classical.choose (hseq n)
  have hz_im : ∀ n : ℕ, |(z n).im| ≤ Y := fun n ↦ (Classical.choose_spec (hseq n)).1
  have hz_dist : ∀ (n : ℕ) (w : ℂ), Q w = 0 → ε ≤ dist (z n) w := fun n ↦
    (Classical.choose_spec (hseq n)).2.1
  have hz_norm : ∀ n : ℕ, ‖Q (z n)‖ < 1 / ((n : ℝ) + 1) := fun n ↦
    (Classical.choose_spec (hseq n)).2.2
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have him_mem : ∀ n : ℕ, (z n).im ∈ Set.Icc (-Y) Y := fun n ↦ abs_le.mp (hz_im n)
  obtain ⟨t₀, ht₀_mem, ht₀_cl⟩ :=
    isCompact_Icc.exists_clusterPt
      (f := Filter.map (fun n ↦ (z n).im) (𝒰 : Filter ℕ))
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall him_mem)))
  have ht₀_lim : Tendsto (fun n ↦ (z n).im) (𝒰 : Filter ℕ) (𝓝 t₀) :=
    (𝒰.map (fun n ↦ (z n).im)).clusterPt_iff.mp ht₀_cl
  let x : ℕ → ℝ := fun n ↦ (z n).re
  obtain ⟨χ₀, _, hχ₀_cl⟩ :=
    isCompact_univ.exists_clusterPt
      (f := Filter.map (fun n ↦ BohrReal.realToBohr (x n)) (𝒰 : Filter ℕ))
      (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hχ₀_lim : Tendsto (fun n ↦ BohrReal.realToBohr (x n)) (𝒰 : Filter ℕ) (𝓝 χ₀) :=
    (𝒰.map (fun n ↦ BohrReal.realToBohr (x n))).clusterPt_iff.mp hχ₀_cl
  have hloc := Q.tendstoLocallyUniformlyOn_bohrShift hχ₀_lim
  let w₀ : ℂ := (t₀ : ℂ) * Complex.I
  let w : ℕ → ℂ := fun n ↦ ((z n).im : ℂ) * Complex.I
  have hw_lim : Tendsto w (𝒰 : Filter ℕ) (𝓝 w₀) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousAt.tendsto.comp ht₀_lim
  have hQw_eq : ∀ n : ℕ, Q (w n + (x n : ℂ)) = Q (z n) := by
    intro n
    congr 1
    dsimp only [w, x]
    rw [add_comm]
    exact Complex.re_add_im (z n)
  have hQ_lim0 : Tendsto (fun n ↦ Q (w n + (x n : ℂ))) (𝒰 : Filter ℕ) (𝓝 0) := by
    simp_rw [hQw_eq]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (𝒰 : Filter ℕ) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hz_norm n).le) hlim_inv
  have hQ_lim_w₀ :
      Tendsto (fun n ↦ Q (w n + (x n : ℂ))) (𝒰 : Filter ℕ) (𝓝 (Q.bohrShift χ₀ w₀)) := by
    have hY_rad : Y ≤ 2 * Y + 1 := by linarith [hY]
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hloc
      (Metric.closedBall (0 : ℂ) (2 * Y + 1)) (Set.subset_univ _)
      (isCompact_closedBall (0 : ℂ) (2 * Y + 1))
    have hcont : ContinuousAt (Q.bohrShift χ₀ : ℂ → ℂ) w₀ :=
      (Q.bohrShift χ₀).differentiable.continuous.continuousAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hu1 := (tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)
    have hw_cb : ∀ n : ℕ, w n ∈ Metric.closedBall (0 : ℂ) (2 * Y + 1) := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖w n‖ ≤ Y := by simpa [w, Complex.norm_real] using hz_im n
      exact hwn.trans hY_rad
    have hc1 : ∀ᶠ n in (𝒰 : Filter ℕ),
        dist ((Q.bohrShift χ₀ : ℂ → ℂ) (w n)) ((Q.bohrShift χ₀ : ℂ → ℂ) w₀) < ε / 2 :=
      (Metric.tendsto_nhds.1 (hcont.tendsto.comp hw_lim)) (ε / 2) (half_pos hε)
    filter_upwards [hu1, hc1] with n hnu hnc
    calc
      dist (Q (w n + (x n : ℂ))) ((Q.bohrShift χ₀ : ℂ → ℂ) w₀)
          ≤ dist (Q (w n + (x n : ℂ))) ((Q.bohrShift χ₀ : ℂ → ℂ) (w n)) +
              dist ((Q.bohrShift χ₀ : ℂ → ℂ) (w n)) ((Q.bohrShift χ₀ : ℂ → ℂ) w₀) :=
            dist_triangle _ _ _
      _ = dist ((Q.bohrShift χ₀ : ℂ → ℂ) (w n)) (Q (w n + (x n : ℂ))) +
            dist ((Q.bohrShift χ₀ : ℂ → ℂ) (w n)) ((Q.bohrShift χ₀ : ℂ → ℂ) w₀) := by
          rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add (hnu (w n) (hw_cb n)) hnc
      _ = ε := add_halves ε
  have hQχ_w₀ : Q.bohrShift χ₀ w₀ = 0 := tendsto_nhds_unique hQ_lim_w₀ hQ_lim0
  have hhurw := hurwitz_exists_zero (r := ε / 4) (by positivity)
    (Eventually.of_forall fun n ↦
      Q.differentiable.comp (differentiable_id.add (differentiable_const _)))
    hloc (Q.bohrShift_ne_zero_of_ne_zero hne χ₀) hQχ_w₀
  have hw_close : ∀ᶠ n in (𝒰 : Filter ℕ), dist (w n) w₀ < ε / 4 :=
    (tendsto_iff_dist_tendsto_zero.1 hw_lim).eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, ⟨u, hu_cb, hu_zero⟩, hwn_close⟩ := (hhurw.and hw_close).exists
  have hQ_zero : Q (u + (x n : ℂ)) = 0 := hu_zero
  have hdist_ge : ε ≤ dist (z n) (u + (x n : ℂ)) := hz_dist n (u + (x n : ℂ)) hQ_zero
  have hdist_eq : dist (z n) (u + (x n : ℂ)) = dist (w n) u := by
    have hzn : z n = w n + (x n : ℂ) := by
      dsimp only [w, x]
      rw [add_comm]
      exact (Complex.re_add_im (z n)).symm
    rw [hzn, dist_add_right]
  have hdist_lt : dist (w n) u < ε / 2 := by
    calc
      dist (w n) u ≤ dist (w n) w₀ + dist w₀ u := dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add_of_lt_of_le hwn_close (Metric.mem_closedBall'.mp hu_cb)
      _ = ε / 2 := by ring
  linarith

/-- Uniform positive lower bound for `‖Q z‖` on every closed horizontal strip
`0 < y₁ ≤ |z.im| ≤ y₂` when `Q` has only real zeros (line 172 of `main.tex`). -/
theorem DirichletSeries.exists_strip_lower_bound_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ))
    {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₁₂ : y₁ ≤ y₂) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, y₁ ≤ |z.im| → |z.im| ≤ y₂ → m ≤ ‖Q z‖ := by
  have hne : ∃ z : ℂ, Q z ≠ 0 := ⟨Complex.I, hreal.apply_I_ne_zero⟩
  obtain ⟨m, hm, hbound⟩ := Q.exists_lower_bound_of_dist_zeros hne (by linarith) hy₁
  refine ⟨m, hm, fun z hz1 hz2 ↦ hbound z hz2 fun w hw ↦ ?_⟩
  have hw_im : w.im = 0 := hreal w hw
  calc
    y₁ ≤ |z.im| := hz1
    _ = |(z - w).im| := by simp [hw_im]
    _ ≤ ‖z - w‖ := Complex.abs_im_le_norm (z - w)
    _ = dist z w := (dist_eq_norm z w).symm

end Papers.arxiv_2411_07190
