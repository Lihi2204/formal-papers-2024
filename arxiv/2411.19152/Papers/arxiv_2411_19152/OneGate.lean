module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.FejerFourier
public import Papers.arxiv_2411_19152.GQSP

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Coordinate Fixed-Encoding Approximation and Gate Complexity (Lemma A1 & Corollary A1)

This module proves:

- **Lemma A1 (`le.one_gate`, `main.tex:630-636`)**:
  - `not_approx_oneGate_literal`: public counterexample showing the literal `α = π` gate block
    cannot approximate `exp(i (π/2) x σ_z)` uniformly on `[0, 1]` within Frobenius error `< 1`.
  - `approx_oneGate_general`: sharp repair for every encoding frequency `α ∈ (0, π)` on `[0, 1]`.
  - `approx_oneGate_halfPi`: specialization to `α = π / 2` on `[0, 1]`.
  - `approx_oneGate_literal_halfInterval`: specialization keeping literal `α = π` on `[0, 1 / 2]`.
- **Corollary A1 (`cor.errors`, `main.tex:719-724`)**:
  - `cor_errors_gate_count`: explicit quantitative gate-count upper bound
    `N ≤ C * (|w| + ε⁻¹ ^ 2 * log (2 + ε⁻¹))` (`Õ(|w| + ε⁻²)`) for approximating `exp(i w x σ_z)`
    to Frobenius precision `ε ∈ (0, 1]` using `oneGateBlock (π / 2)`.
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex

namespace Papers.arxiv_2411_19152

/-! ### Lemma A1: Single-Coordinate Fixed-Encoding Gate Approximation (`le.one_gate`) -/

/-- Public counterexample to the literal `α = π` statement of **Lemma A1**
(`le.one_gate`, `main.tex:630-636`): for every `N` and all angles `θ, φ : Fin N → ℝ`,
`oneGateBlock π N θ φ x` has Frobenius distance at least `1` from `rotZ ((π / 2) * x)` at
either `x = 0` or `x = 1`. -/
theorem not_approx_oneGate_literal (N : ℕ) (θ φ : Fin N → ℝ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ frobeniusNorm (oneGateBlock Real.pi N θ φ x - rotZ ((Real.pi / 2) * x)) := by
  let s : ℂ := (-1 : ℂ) ^ N
  have hs_cases : s = 1 ∨ s = -1 := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      dsimp only [s]
      rw [← two_mul, pow_mul]
      norm_num
    · right
      dsimp only [s]
      rw [pow_add, pow_mul]
      norm_num
  have hR1 : oneGateBlock Real.pi N θ φ 1 = s • oneGateBlock Real.pi N θ φ 0 :=
    oneGateBlock_pi_one N θ φ
  have hdist_target : frobeniusNorm (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - rotZ (Real.pi / 2)) =
      2 := by
    have hexp : Complex.exp (I * (Real.pi / 2 : ℝ)) = I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp
    have hexp_neg : Complex.exp (-(I * (Real.pi / 2 : ℝ))) = -I := by
      rw [Complex.exp_neg, hexp, inv_I]
    rw [← sq_eq_sq₀ (frobeniusNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), frobeniusNorm_sq]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one, mul_zero, rotZ_apply_00, rotZ_apply_01, rotZ_apply_10, rotZ_apply_11,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, sub_zero, hexp, hexp_neg, norm_zero,
      zero_pow two_ne_zero, add_zero, zero_add]
    have hnorm1 : ∀ c : ℝ, ‖(c : ℂ) - I‖ ^ 2 = c ^ 2 + 1 := fun c ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hnorm2 : ∀ c : ℝ, ‖(c : ℂ) - -I‖ ^ 2 = c ^ 2 + 1 := fun c ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rcases hs_cases with h1 | hm1
    · rw [h1]
      have ha := hnorm1 1
      have hb := hnorm2 1
      norm_num at ha hb ⊢
      linarith
    · rw [hm1]
      have ha := hnorm1 (-1)
      have hb := hnorm2 (-1)
      norm_num at ha hb ⊢
      linarith
  have hsmul_frob : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, frobeniusNorm (s • A) = frobeniusNorm A := by
    intro A
    have hss : s * conj s = 1 := by
      rcases hs_cases with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hU : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hss]
    have hmul : s • A = (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hmul, frobeniusNorm_mul_left_unitary hU]
  have htri : 2 ≤ frobeniusNorm (oneGateBlock Real.pi N θ φ 0 - rotZ ((Real.pi / 2) * 0)) +
      frobeniusNorm (oneGateBlock Real.pi N θ φ 1 - rotZ ((Real.pi / 2) * 1)) := by
    have hsplit : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - rotZ (Real.pi / 2) =
        s • (1 - oneGateBlock Real.pi N θ φ 0) +
        (oneGateBlock Real.pi N θ φ 1 - rotZ (Real.pi / 2)) := by
      rw [hR1, smul_sub]
      abel
    calc (2 : ℝ)
        = frobeniusNorm (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - rotZ (Real.pi / 2)) :=
          hdist_target.symm
      _ ≤ frobeniusNorm (s • (1 - oneGateBlock Real.pi N θ φ 0)) +
          frobeniusNorm (oneGateBlock Real.pi N θ φ 1 - rotZ (Real.pi / 2)) := by
            rw [hsplit]
            exact frobeniusNorm_add_le _ _
      _ = frobeniusNorm (oneGateBlock Real.pi N θ φ 0 - rotZ ((Real.pi / 2) * 0)) +
          frobeniusNorm (oneGateBlock Real.pi N θ φ 1 - rotZ ((Real.pi / 2) * 1)) := by
            rw [hsmul_frob, frobeniusNorm_sub_comm, mul_zero, rotZ_zero, mul_one]
  by_cases h0 : 1 ≤ frobeniusNorm (oneGateBlock Real.pi N θ φ 0 - rotZ ((Real.pi / 2) * 0))
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith⟩

private lemma rotZ_eq_diag_conj (t : ℝ) :
    rotZ t = Matrix.diagonal (fun i : Fin 2 ↦
      if i = 0 then Complex.exp (I * t) else conj (Complex.exp (I * t))) := by
  rw [rotZ_eq_diagonal]
  congr 1
  funext i
  split_ifs
  · rfl
  · rw [← Complex.exp_conj]
    simp [Complex.conj_I, Complex.conj_ofReal]

/-- General sharp repair of **Lemma A1** (`le.one_gate`, `main.tex:630-636`): for ANY encoding
frequency `α ∈ (0, π)`, any weight `w : ℝ`, and any `ε > 0`, there exist `L : ℕ` and angles
`θ, φ : Fin (2 * L + 2) → ℝ` such that `oneGateBlock α (2 * L + 2) θ φ x` approximates
`rotZ (w * x)` within Frobenius norm `ε` uniformly over `x ∈ [0, 1]`. -/
theorem approx_oneGate_general {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi)
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (θ φ : Fin (2 * L + 2) → ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      frobeniusNorm (oneGateBlock α (2 * L + 2) θ φ x - rotZ (w * x)) ≤ ε := by
  let T : ℝ := Real.pi / α
  have hT : 1 < T := (one_lt_div hα0).mpr hαpi
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  have : Fact (0 < T) := ⟨hTpos⟩
  let a : AddCircle T → ℂ := reflectPeriodic hT (fun s : ℝ ↦ Complex.exp (I * (w * s)))
  have ha_cont : Continuous a := continuous_reflectPeriodic hT (by fun_prop)
  have ha_bd : ∀ t : AddCircle T, ‖a t‖ ≤ 1 := by
    refine norm_reflectPeriodic_le hT fun s _ ↦ ?_
    have : I * ((w : ℂ) * (s : ℂ)) = ((w * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  let δ : ℝ := min 1 (ε ^ 2 / 6)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨L, hL⟩ := fejer_tendstoUniformly ha_cont δ hδ_pos
  let d : ℤ → ℂ := fun n ↦
    (((L + 1 - n.natAbs : ℕ) : ℂ) / ((L + 1 : ℕ) : ℂ)) * fourierCoeff a n
  have hces_eq : ∀ x : ℝ,
      cesaroMean L a (x : AddCircle T) =
        ∑ n ∈ Finset.Icc (-(L : ℤ)) L, d n * Complex.exp (I * (2 * α) * n * x) := by
    intro x
    rw [cesaroMean_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [d, fourier_coe_apply]
    congr 2
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [T]
    push_cast
    field_simp [hαc, hpic]
  have hd_bd : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc (-(L : ℤ)) L, d n * Complex.exp (I * n * t)‖ ≤ 1 := by
    intro t
    have hrew : ∑ n ∈ Finset.Icc (-(L : ℤ)) L, d n * Complex.exp (I * n * t) =
        cesaroMean L a ((t / (2 * α) : ℝ) : AddCircle T) := by
      rw [hces_eq]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
      push_cast
      field_simp [hαc]
    rw [hrew]
    exact norm_cesaroMean_le L ha_cont ha_bd _
  obtain ⟨θ1, φ1, θ₀, φ₀, lam, hcirc⟩ := su2_laurent_synthesis α L d hd_bd
  obtain ⟨θ, φ, hblk⟩ := univariateFixedCircuit_eq_oneGateBlock α (2 * L) θ1 φ1 θ₀ φ₀ lam
  refine ⟨L, θ, φ, fun x hx ↦ ?_⟩
  have hU_su2 : oneGateBlock α (2 * L + 2) θ φ x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    oneGateBlock_mem_specialUnitaryGroup α (2 * L + 2) θ φ x
  have hz_norm : ‖Complex.exp (I * ((w * x : ℝ) : ℂ))‖ = 1 := by
    have : I * ((w * x : ℝ) : ℂ) = ((w * x : ℝ) : ℂ) * I := mul_comm _ _
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h00 : oneGateBlock α (2 * L + 2) θ φ x 0 0 = cesaroMean L a (x : AddCircle T) := by
    have h1 := hcirc x
    rw [circuitOutput_eq] at h1
    rw [hblk x, h1, hces_eq x]
  have hP_err : ‖Complex.exp (I * ((w * x : ℝ) : ℂ)) - oneGateBlock α (2 * L + 2) θ φ x 0 0‖ ≤
      δ := by
    rw [h00]
    have h1 := hL L le_rfl (x : AddCircle T)
    have ha_x : a (x : AddCircle T) = Complex.exp (I * ((w * x : ℝ) : ℂ)) := by
      dsimp only [a]
      rw [reflectPeriodic_coe_eq hT _ hx.1 hx.2, Complex.ofReal_mul]
    rw [ha_x, norm_sub_rev] at h1
    exact h1
  rw [rotZ_eq_diag_conj (w * x)]
  calc frobeniusNorm (oneGateBlock α (2 * L + 2) θ φ x -
          Matrix.diagonal (fun i : Fin 2 ↦
            if i = 0 then Complex.exp (I * ↑(w * x)) else conj (Complex.exp (I * ↑(w * x)))))
      ≤ Real.sqrt (2 * (‖Complex.exp (I * ↑(w * x)) - oneGateBlock α (2 * L + 2) θ φ x 0 0‖ ^ 2 +
          2 * ‖Complex.exp (I * ↑(w * x)) - oneGateBlock α (2 * L + 2) θ φ x 0 0‖)) :=
        frobeniusNorm_su2_sub_diag_le hU_su2 hz_norm
    _ ≤ Real.sqrt (ε ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hδ2 : δ ≤ ε ^ 2 / 6 := min_le_right _ _
        have hsq : ‖Complex.exp (I * ↑(w * x)) - oneGateBlock α (2 * L + 2) θ φ x 0 0‖ ^ 2 ≤
            δ := by
          have hnn := norm_nonneg
            (Complex.exp (I * ↑(w * x)) - oneGateBlock α (2 * L + 2) θ φ x 0 0)
          nlinarith
        linarith
    _ = ε := Real.sqrt_sq hε.le

/-- Sharp repair (a) of **Lemma A1** (`le.one_gate`, `main.tex:630-636`): with encoding frequency
`α = π / 2`, any `rotZ (w * x)` is uniformly approximated on `[0, 1]` to arbitrary Frobenius
precision `ε > 0` by an even-depth `oneGateBlock (π / 2) (2 * L + 2)`. -/
theorem approx_oneGate_halfPi (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (θ φ : Fin (2 * L + 2) → ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      frobeniusNorm (oneGateBlock (Real.pi / 2) (2 * L + 2) θ φ x - rotZ (w * x)) ≤ ε :=
  approx_oneGate_general (by positivity) (by linarith [Real.pi_pos]) w hε

/-- Sharp repair (b) of **Lemma A1** (`le.one_gate`, `main.tex:630-636`): keeping the literal
encoding frequency `α = π`, any `rotZ (w * x)` is uniformly approximated on `[0, 1 / 2]` to
arbitrary Frobenius precision `ε > 0` by an even-depth `oneGateBlock π (2 * L + 2)`. -/
theorem approx_oneGate_literal_halfInterval (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (θ φ : Fin (2 * L + 2) → ℝ), ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      frobeniusNorm (oneGateBlock Real.pi (2 * L + 2) θ φ x - rotZ (w * x)) ≤ ε := by
  obtain ⟨L, θ, φ, h⟩ := approx_oneGate_halfPi (w / 2) hε
  refine ⟨L, θ, φ, fun x hx ↦ ?_⟩
  have h2x : 2 * x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := h (2 * x) h2x
  have hblk : oneGateBlock (Real.pi / 2) (2 * L + 2) θ φ (2 * x) =
      oneGateBlock Real.pi (2 * L + 2) θ φ x := by
    simp only [oneGateBlock_eq_matProd]
    congr 1
    funext n
    congr 2
    ring
  have hrot : rotZ (w / 2 * (2 * x)) = rotZ (w * x) := by congr 1; ring
  rwa [hblk, hrot] at h1

/-! ### Corollary A1: Quantitative Gate-Count Bound (`cor.errors`, `main.tex:719-724`) -/

private lemma fourierCoeff_reflectExp_bound {w : ℝ} (hw : |w| ≤ Real.pi / 2)
    {n : ℤ} (hn : n ≠ 0) :
    let hT2 : (1 : ℝ) < 2 := by norm_num
    have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
    ‖fourierCoeff (reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w * s)))) n‖ ≤
      1 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1 / 4)) := by
  intro hT2
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let a : AddCircle (2 : ℝ) → ℂ :=
    reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w * s)))
  have ha_cont : Continuous a := continuous_reflectPeriodic hT2 (by fun_prop)
  have hfc := fourierCoeff_eq_intervalIntegral a n 0
  have h02 : (0 : ℝ) + 2 = 2 := by norm_num
  rw [h02] at hfc
  have hint_fn : Continuous (fun x : ℝ ↦ fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) •
      a (x : AddCircle (2 : ℝ))) := by
    have hq : Continuous (fun x : ℝ ↦ (x : AddCircle (2 : ℝ))) := continuous_quot_mk
    exact ((fourier (T := (2 : ℝ)) (-n)).continuous.comp hq).smul (ha_cont.comp hq)
  have hsplit : ∫ x in (0 : ℝ)..2,
        fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) • a (x : AddCircle (2 : ℝ)) =
      (∫ x in (0 : ℝ)..1,
        fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) • a (x : AddCircle (2 : ℝ))) +
      (∫ x in (1 : ℝ)..2,
        fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) • a (x : AddCircle (2 : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn.intervalIntegrable 0 1) (hint_fn.intervalIntegrable 1 2)).symm
  have hnat1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
    have : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    exact_mod_cast this
  have habs_n : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hwn_ne : (I * ((w - n * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by rwa [habs_n]
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases le_or_gt 0 (n : ℝ) with hnp | hnn
    · rw [abs_of_nonneg hnp] at hn1
      have : Real.pi ≤ (n : ℝ) * Real.pi := by nlinarith
      linarith [le_abs_self w]
    · rw [abs_of_neg hnn] at hn1
      have : (n : ℝ) * Real.pi ≤ -Real.pi := by nlinarith
      linarith [neg_le_abs w]
  have hwp_ne : (-(I * ((w + n * Real.pi : ℝ) : ℂ))) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_))
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by rwa [habs_n]
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases le_or_gt 0 (n : ℝ) with hnp | hnn
    · rw [abs_of_nonneg hnp] at hn1
      have : Real.pi ≤ (n : ℝ) * Real.pi := by nlinarith
      linarith [neg_le_abs w]
    · rw [abs_of_neg hnn] at hn1
      have : (n : ℝ) * Real.pi ≤ -Real.pi := by nlinarith
      linarith [le_abs_self w]
  have hI1 : ∫ x in (0 : ℝ)..1,
      fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) • a (x : AddCircle (2 : ℝ)) =
      (Complex.exp (I * ((w - n * Real.pi : ℝ) : ℂ)) - 1) /
        (I * ((w - n * Real.pi : ℝ) : ℂ)) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) •
          a (x : AddCircle (2 : ℝ)))
        (fun x : ℝ ↦ Complex.exp ((I * ((w - n * Real.pi : ℝ) : ℂ)) * (x : ℂ)))
        (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp only [a, reflectPeriodic_coe_eq hT2 _ hx.1 hx.2, smul_eq_mul, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr,
      integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hwn_ne]
    simp
  have hI2 : ∫ x in (1 : ℝ)..2,
      fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) • a (x : AddCircle (2 : ℝ)) =
      Complex.exp (I * (2 * (w : ℂ))) *
        ((Complex.exp (-(I * ((w + n * Real.pi : ℝ) : ℂ)) * 2) -
          Complex.exp (-(I * ((w + n * Real.pi : ℝ) : ℂ)))) /
          (-(I * ((w + n * Real.pi : ℝ) : ℂ)))) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ fourier (T := (2 : ℝ)) (-n) (x : AddCircle (2 : ℝ)) •
          a (x : AddCircle (2 : ℝ)))
        (fun x : ℝ ↦ Complex.exp (I * (2 * (w : ℂ))) *
          Complex.exp ((-(I * ((w + n * Real.pi : ℝ) : ℂ))) * (x : ℂ)))
        (Set.uIcc 1 2) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      have ha_val : a (x : AddCircle (2 : ℝ)) = Complex.exp (I * ((w * (2 - x) : ℝ) : ℂ)) := by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · have h20 : ((2 : ℝ) : AddCircle (2 : ℝ)) = ((0 : ℝ) : AddCircle (2 : ℝ)) := by
            simp
          rw [h20]
          dsimp only [a]
          rw [reflectPeriodic_coe_eq hT2 _ le_rfl zero_le_one]
          simp
        · dsimp only [a]
          rw [reflectPeriodic_coe_right hT2 _ hx.1 hlt]
          congr 2
          push_cast
          ring
      dsimp only
      rw [ha_val]
      simp only [smul_eq_mul, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (a := (1 : ℝ)) (b := 2) hwp_ne]
    simp
  have hexp_npi : Complex.exp (-(I * ((n : ℂ) * Real.pi))) = (-1 : ℂ) ^ n := by
    have h1 : -(I * ((n : ℂ) * Real.pi)) = (n : ℤ) * (-(Real.pi * I)) := by ring
    rw [h1, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp_2npi : Complex.exp (-(I * ((n : ℂ) * Real.pi)) * 2) = 1 := by
    have h1 : -(I * ((n : ℂ) * Real.pi)) * 2 = (-n : ℤ) * (2 * Real.pi * I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hI1_simp : Complex.exp (I * ((w - n * Real.pi : ℝ) : ℂ)) =
      (-1 : ℂ) ^ n * Complex.exp (I * w) := by
    have h1 : I * ((w - n * Real.pi : ℝ) : ℂ) = -(I * ((n : ℂ) * Real.pi)) + I * w := by
      push_cast; ring
    rw [h1, Complex.exp_add, hexp_npi]
  have hI2_num : Complex.exp (I * (2 * (w : ℂ))) *
      (Complex.exp (-(I * ((w + n * Real.pi : ℝ) : ℂ)) * 2) -
        Complex.exp (-(I * ((w + n * Real.pi : ℝ) : ℂ)))) =
      1 - (-1 : ℂ) ^ n * Complex.exp (I * w) := by
    have h1 : I * (2 * (w : ℂ)) + -(I * ((w + n * Real.pi : ℝ) : ℂ)) * 2 =
        -(I * ((n : ℂ) * Real.pi)) * 2 := by push_cast; ring
    have h2 : I * (2 * (w : ℂ)) + -(I * ((w + n * Real.pi : ℝ) : ℂ)) =
        -(I * ((n : ℂ) * Real.pi)) + I * w := by push_cast; ring
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, h1, h2, hexp_2npi, Complex.exp_add,
      hexp_npi]
  have hfc_exact : fourierCoeff a n =
      ((-1 : ℂ) ^ n * Complex.exp (I * w) - 1) * (w : ℂ) /
        (I * ((w : ℂ) ^ 2 - ((n : ℂ) * Real.pi) ^ 2)) := by
    rw [hfc, hsplit, hI1, hI2, hI1_simp, mul_div_assoc', hI2_num, Complex.real_smul]
    have hd1 : ((w : ℂ) - (n : ℂ) * Real.pi) ≠ 0 := by
      intro h0
      exact hwn_ne (by push_cast; rw [h0, mul_zero])
    have hd2 : ((w : ℂ) + (n : ℂ) * Real.pi) ≠ 0 := by
      intro h0
      exact hwp_ne (by push_cast; rw [h0, mul_zero, neg_zero])
    have hd3 : ((w : ℂ) ^ 2 - (n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      have hfact : (w : ℂ) ^ 2 - (n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 =
          ((w : ℂ) - (n : ℂ) * Real.pi) * ((w : ℂ) + (n : ℂ) * Real.pi) := by ring
      rw [hfact]
      exact mul_ne_zero hd1 hd2
    have hmul_pow : ((n : ℂ) * Real.pi) ^ 2 = (n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 := mul_pow _ _ 2
    rw [hmul_pow]
    push_cast
    field_simp [Complex.I_ne_zero, hd1, hd2, hd3]
    ring
  change ‖fourierCoeff a n‖ ≤ _
  rw [hfc_exact, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hnum1 : ‖(-1 : ℂ) ^ n * Complex.exp (I * w) - 1‖ ≤ 2 := by
    have h1 : ‖(-1 : ℂ) ^ n * Complex.exp (I * w)‖ = 1 := by
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_comm,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖(-1 : ℂ) ^ n * Complex.exp (I * w) - 1‖
        ≤ ‖(-1 : ℂ) ^ n * Complex.exp (I * w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, norm_one]; norm_num
  have hnum : ‖(-1 : ℂ) ^ n * Complex.exp (I * w) - 1‖ * |w| ≤ Real.pi := by
    calc ‖(-1 : ℂ) ^ n * Complex.exp (I * w) - 1‖ * |w|
        ≤ 2 * (Real.pi / 2) := mul_le_mul hnum1 hw (abs_nonneg w) (by norm_num)
      _ = Real.pi := by ring
  have hnsq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
    rw [← sq_abs (n : ℝ), habs_n]
  have hnat_sq : (1 : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by nlinarith
  have hden_ge : Real.pi ^ 2 * ((n.natAbs : ℝ) ^ 2 - 1 / 4) ≤
      ‖(w : ℂ) ^ 2 - ((n : ℂ) * Real.pi) ^ 2‖ := by
    have hrew : (w : ℂ) ^ 2 - ((n : ℂ) * Real.pi) ^ 2 =
        ((w ^ 2 - ((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_eq_abs]
    have hw2 : w ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      have := sq_abs w
      nlinarith [abs_nonneg w]
    have hneg : w ^ 2 - ((n : ℝ) * Real.pi) ^ 2 ≤ 0 := by
      rw [mul_pow, hnsq]
      nlinarith [sq_nonneg Real.pi]
    rw [abs_of_nonpos hneg, neg_sub, mul_pow, hnsq]
    nlinarith [sq_nonneg Real.pi]
  have hden_pos : 0 < Real.pi ^ 2 * ((n.natAbs : ℝ) ^ 2 - 1 / 4) := by
    have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    nlinarith
  calc ‖(-1 : ℂ) ^ n * Complex.exp (I * w) - 1‖ * |w| / ‖(w : ℂ) ^ 2 - ((n : ℂ) * Real.pi) ^ 2‖
      ≤ Real.pi / (Real.pi ^ 2 * ((n.natAbs : ℝ) ^ 2 - 1 / 4)) :=
        div_le_div₀ Real.pi_pos.le hnum hden_pos hden_ge
    _ = 1 / (Real.pi * ((n.natAbs : ℝ) ^ 2 - 1 / 4)) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]

private lemma harmonic_sum_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Icc 1 L, (1 / (k : ℝ)) ≤ 1 + Real.log (L : ℝ) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']
        ring
      linarith
    push_cast
    linarith

private lemma fin_telescoping_inv_sq (L M : ℕ) (hLM : L ≤ M) :
    ∑ k ∈ Finset.Icc (L + 1) M, (1 / ((k : ℝ) ^ 2 - 1 / 4)) ≤ 1 / ((L : ℝ) + 1 / 2) := by
  have heq : ∑ k ∈ Finset.Icc (L + 1) M, (1 / ((k : ℝ) ^ 2 - 1 / 4)) =
      1 / ((L : ℝ) + 1 / 2) - 1 / ((M : ℝ) + 1 / 2) := by
    induction M, hLM using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : L + 1 ≤ m + 1), ih]
      have hterm : 1 / (((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) =
          1 / ((m : ℝ) + 1 / 2) - 1 / (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
        have h1 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
        have h2 : ((m : ℝ) + 1) + 1 / 2 ≠ 0 := by positivity
        have h3 : ((m : ℝ) + 1) ^ 2 - 1 / 4 ≠ 0 := by
          have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          nlinarith
        push_cast
        rw [div_sub_div _ _ h1 h2, div_eq_div_iff h3 (mul_ne_zero h1 h2)]
        ring
      rw [hterm]
      ring
  rw [heq]
  have hpos : 0 ≤ 1 / ((M : ℝ) + 1 / 2) := by positivity
  linarith

private lemma cesaro_reflectExp_rate {T : ℝ} (hT : T = 2) (hT2 : (1 : ℝ) < T) [Fact (0 < T)]
    {w : ℝ} (hw : |w| ≤ Real.pi / 2) (L : ℕ) (hL : 1 ≤ L) (t : AddCircle T) :
    ‖cesaroMean L (reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w * s)))) t -
      reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w * s))) t‖ ≤
      3 * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by
  subst hT
  let a : AddCircle (2 : ℝ) → ℂ :=
    reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w * s)))
  have ha_cont : Continuous a := continuous_reflectPeriodic hT2 (by fun_prop)
  -- Show `Summable (fourierCoeff a)` by finite telescoping bound
  have hfc_summable_norm : Summable (fun n : ℤ ↦ ‖fourierCoeff a n‖) := by
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ‖fourierCoeff a 0‖ + 4 / Real.pi)
      fun F ↦ ?_
    let M : ℕ := F.sup Int.natAbs
    have hsub : F ⊆ Finset.Icc (-(M : ℤ)) M := fun n hn ↦ by
      have hle : n.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_le : ∑ n ∈ F, ‖fourierCoeff a n‖ ≤
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖fourierCoeff a n‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have herase : (Finset.Icc (-(M : ℤ)) M).erase 0 =
        (Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ)) := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k2, hk2, heq⟩
      have := (Finset.mem_Icc.mp hk1).1
      have := (Finset.mem_Icc.mp hk2).1
      omega
    have hIcc_eq : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖fourierCoeff a n‖ =
        ‖fourierCoeff a 0‖ + ∑ k ∈ Finset.Icc 1 M,
          (‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖) := by
      rw [← Finset.add_sum_erase _ _ h0_mem, herase, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h ↦ by omega),
        Finset.sum_image (fun x _ y _ h ↦ by omega),
        Finset.sum_add_distrib]
    have htail_le : ∑ k ∈ Finset.Icc 1 M,
        (‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖) ≤ 4 / Real.pi := by
      calc ∑ k ∈ Finset.Icc 1 M, (‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖)
          ≤ ∑ k ∈ Finset.Icc 1 M, (2 / Real.pi) * (1 / ((k : ℝ) ^ 2 - 1 / 4)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hp := fourierCoeff_reflectExp_bound hw (show (k : ℤ) ≠ 0 by omega)
            have hm := fourierCoeff_reflectExp_bound hw (show -(k : ℤ) ≠ 0 by omega)
            simp only [Int.natAbs_natCast, Int.natAbs_neg] at hp hm
            have heq2 : 1 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) +
                1 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) =
                (2 / Real.pi) * (1 / ((k : ℝ) ^ 2 - 1 / 4)) := by
              rw [← add_div, div_mul_div_comm]
              norm_num
            linarith
        _ = (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 M, (1 / ((k : ℝ) ^ 2 - 1 / 4)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / Real.pi) * (1 / ((0 : ℕ) + 1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (fin_telescoping_inv_sq 0 M (Nat.zero_le M)) (by positivity)
        _ = 4 / Real.pi := by norm_num; ring
    linarith
  have hfc_summable : Summable (fourierCoeff a) := hfc_summable_norm.of_norm
  have hseries := hasSum_fourier_series_of_summable (f := ⟨a, ha_cont⟩) hfc_summable
  have hpt : HasSum (fun n : ℤ ↦ fourierCoeff a n * fourier n t) (a t) := by
    have heval := (ContinuousMap.evalCLM ℂ t).hasSum hseries
    simpa [ContinuousMap.evalCLM_apply] using heval
  have hcofinal : Filter.Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup Int.natAbs, fun M hM n hn ↦ ?_⟩
    have hle : n.natAbs ≤ M := le_trans (Finset.le_sup (f := Int.natAbs) hn) hM
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htend : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff a n * fourier n t)
      Filter.atTop (𝓝 (a t)) := hpt.comp hcofinal
  have hnorm_tend : Filter.Tendsto
      (fun M : ℕ ↦ ‖cesaroMean L a t -
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff a n * fourier n t‖)
      Filter.atTop (𝓝 ‖cesaroMean L a t - a t‖) :=
    (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp htend
  have hfn : ∀ n : ℤ, ‖fourier (T := (2 : ℝ)) n t‖ = 1 := by
    intro n
    induction t using QuotientAddGroup.induction_on with
    | H x =>
      rw [fourier_coe_apply]
      have harg : 2 * (Real.pi : ℂ) * I * (n : ℂ) * (x : ℂ) / ((2 : ℝ) : ℂ) =
          ((Real.pi * (n : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hfin_bound : ∀ M : ℕ, L ≤ M →
      ‖cesaroMean L a t - ∑ n ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff a n * fourier n t‖ ≤
        3 * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by
    intro M hLM
    let S : Finset ℤ := Finset.Icc (-(L : ℤ)) L
    let SM : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    have hsub : S ⊆ SM := fun n hn ↦ by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdiff_eq : cesaroMean L a t - ∑ n ∈ SM, fourierCoeff a n * fourier n t =
        (∑ n ∈ S, -(((n.natAbs : ℂ) / ((L : ℂ) + 1)) * (fourierCoeff a n * fourier n t))) -
        (∑ n ∈ SM \ S, fourierCoeff a n * fourier n t) := by
      rw [cesaroMean_eq_sum, ← Finset.sum_sdiff hsub]
      have hS_sub :
          (∑ n ∈ S, (((L + 1 - n.natAbs : ℕ) : ℂ) / ((L + 1 : ℕ) : ℂ)) *
              fourierCoeff a n * fourier n t) -
          ∑ n ∈ S, fourierCoeff a n * fourier n t =
          ∑ n ∈ S, -(((n.natAbs : ℂ) / ((L : ℂ) + 1)) * (fourierCoeff a n * fourier n t)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hle : n.natAbs ≤ L := by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
          omega
        have hsub_cast : ((L + 1 - n.natAbs : ℕ) : ℂ) = ((L : ℂ) + 1) - (n.natAbs : ℂ) := by
          rw [Nat.cast_sub (by omega : n.natAbs ≤ L + 1)]
          push_cast
          ring
        have hL1 : ((L : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero L
        rw [hsub_cast]
        push_cast
        field_simp [hL1]
        ring
      rw [← hS_sub]
      ring
    rw [hdiff_eq]
    have htri : ‖(∑ n ∈ S, -(((n.natAbs : ℂ) / ((L : ℂ) + 1)) *
            (fourierCoeff a n * fourier n t))) -
          (∑ n ∈ SM \ S, fourierCoeff a n * fourier n t)‖ ≤
        (∑ n ∈ S, ((n.natAbs : ℝ) / ((L : ℝ) + 1)) * ‖fourierCoeff a n‖) +
        (∑ n ∈ SM \ S, ‖fourierCoeff a n‖) := by
      have h1 : ‖∑ n ∈ S, -(((n.natAbs : ℂ) / ((L : ℂ) + 1)) *
            (fourierCoeff a n * fourier n t))‖ ≤
          ∑ n ∈ S, ((n.natAbs : ℝ) / ((L : ℝ) + 1)) * ‖fourierCoeff a n‖ := by
        calc _ ≤ ∑ n ∈ S, ‖-(((n.natAbs : ℂ) / ((L : ℂ) + 1)) *
                (fourierCoeff a n * fourier n t))‖ := norm_sum_le _ _
          _ = ∑ n ∈ S, ((n.natAbs : ℝ) / ((L : ℝ) + 1)) * ‖fourierCoeff a n‖ := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [norm_neg, norm_mul, norm_mul, hfn n, mul_one, norm_div, Complex.norm_natCast]
              have hL1 : ‖((L : ℂ) + 1)‖ = (L : ℝ) + 1 := by
                rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
              rw [hL1]
      have h2 : ‖∑ n ∈ SM \ S, fourierCoeff a n * fourier n t‖ ≤
          ∑ n ∈ SM \ S, ‖fourierCoeff a n‖ := by
        calc _ ≤ ∑ n ∈ SM \ S, ‖fourierCoeff a n * fourier n t‖ := norm_sum_le _ _
          _ = ∑ n ∈ SM \ S, ‖fourierCoeff a n‖ := by
              refine Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, hfn n, mul_one]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hbody : ∑ n ∈ S, ((n.natAbs : ℝ) / ((L : ℝ) + 1)) * ‖fourierCoeff a n‖ ≤
        (8 / (3 * Real.pi)) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by
      have h0_mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have herase : S.erase 0 =
          (Finset.Icc 1 L).image (fun k : ℕ ↦ (k : ℤ)) ∪
          (Finset.Icc 1 L).image (fun k : ℕ ↦ -(k : ℤ)) := by
        ext n
        simp only [Finset.mem_erase, S, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hne, h1, h2⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
          · left; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 L).image (fun k : ℕ ↦ (k : ℤ)))
          ((Finset.Icc 1 L).image (fun k : ℕ ↦ -(k : ℤ))) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k2, hk2, heq⟩
        have := (Finset.mem_Icc.mp hk1).1
        have := (Finset.mem_Icc.mp hk2).1
        omega
      have hsplit_S : ∑ n ∈ S, ((n.natAbs : ℝ) / ((L : ℝ) + 1)) * ‖fourierCoeff a n‖ =
          ∑ k ∈ Finset.Icc 1 L,
            ((k : ℝ) / ((L : ℝ) + 1)) *
              (‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖) := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, zero_mul, zero_add]
        rw [herase, Finset.sum_union hdisj,
          Finset.sum_image (fun x _ y _ h ↦ by omega),
          Finset.sum_image (fun x _ y _ h ↦ by omega),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Int.natAbs_natCast, Int.natAbs_neg]
        ring
      rw [hsplit_S]
      calc ∑ k ∈ Finset.Icc 1 L,
              ((k : ℝ) / ((L : ℝ) + 1)) *
                (‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖)
          ≤ ∑ k ∈ Finset.Icc 1 L,
              ((k : ℝ) / ((L : ℝ) + 1)) * (2 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hp := fourierCoeff_reflectExp_bound hw (show (k : ℤ) ≠ 0 by omega)
            have hm := fourierCoeff_reflectExp_bound hw (show -(k : ℤ) ≠ 0 by omega)
            simp only [Int.natAbs_natCast, Int.natAbs_neg] at hp hm
            have hsum2 : ‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖ ≤
                2 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) := by
              have : 1 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) +
                  1 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) =
                  2 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) := by ring
              linarith
            exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 1 L, (8 / (3 * Real.pi * ((L : ℝ) + 1))) * (1 / (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hpi : 0 < Real.pi := Real.pi_pos
            have hq : (3 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 - 1 / 4 := by nlinarith
            have hinv : 1 / ((k : ℝ) ^ 2 - 1 / 4) ≤ 1 / ((3 / 4 : ℝ) * (k : ℝ) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) hq
            have hrew1 : ((k : ℝ) / ((L : ℝ) + 1)) * (2 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4))) =
                (2 * (k : ℝ) / (Real.pi * ((L : ℝ) + 1))) * (1 / ((k : ℝ) ^ 2 - 1 / 4)) := by
              field_simp [hpi.ne']
            have hrew2 : (2 * (k : ℝ) / (Real.pi * ((L : ℝ) + 1))) *
                (1 / ((3 / 4 : ℝ) * (k : ℝ) ^ 2)) =
                (8 / (3 * Real.pi * ((L : ℝ) + 1))) * (1 / (k : ℝ)) := by
              have hkpos : (k : ℝ) ≠ 0 := by linarith
              field_simp [hpi.ne', hkpos]
              ring
            rw [hrew1, ← hrew2]
            exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (8 / (3 * Real.pi * ((L : ℝ) + 1))) * ∑ k ∈ Finset.Icc 1 L, (1 / (k : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (8 / (3 * Real.pi * ((L : ℝ) + 1))) * (1 + Real.log ((L : ℝ) + 1)) := by
            have hlog : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) + 1) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith)
            exact mul_le_mul_of_nonneg_left (le_trans (harmonic_sum_le L hL) (by linarith))
              (by positivity)
        _ = (8 / (3 * Real.pi)) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hpi, hL1]
    have htail : ∑ n ∈ SM \ S, ‖fourierCoeff a n‖ ≤ (4 / Real.pi) / ((L : ℝ) + 1) := by
      have hsdiff : SM \ S =
          (Finset.Icc (L + 1) M).image (fun k : ℕ ↦ (k : ℤ)) ∪
          (Finset.Icc (L + 1) M).image (fun k : ℕ ↦ -(k : ℤ)) := by
        ext n
        simp only [Finset.mem_sdiff, SM, S, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          by_cases hpos : 0 ≤ n
          · left; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨n.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;>
            refine ⟨⟨by omega, by omega⟩, ?_⟩ <;> omega
      have hdisj : Disjoint ((Finset.Icc (L + 1) M).image (fun k : ℕ ↦ (k : ℤ)))
          ((Finset.Icc (L + 1) M).image (fun k : ℕ ↦ -(k : ℤ))) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨k1, hk1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k2, hk2, heq⟩
        have := (Finset.mem_Icc.mp hk1).1
        have := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hsdiff, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h ↦ by omega),
        Finset.sum_image (fun x _ y _ h ↦ by omega),
        ← Finset.sum_add_distrib]
      calc ∑ k ∈ Finset.Icc (L + 1) M, (‖fourierCoeff a (k : ℤ)‖ + ‖fourierCoeff a (-(k : ℤ))‖)
          ≤ ∑ k ∈ Finset.Icc (L + 1) M, (2 / Real.pi) * (1 / ((k : ℝ) ^ 2 - 1 / 4)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : L + 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hp := fourierCoeff_reflectExp_bound hw (show (k : ℤ) ≠ 0 by omega)
            have hm := fourierCoeff_reflectExp_bound hw (show -(k : ℤ) ≠ 0 by omega)
            simp only [Int.natAbs_natCast, Int.natAbs_neg] at hp hm
            have heq2 : 1 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) +
                1 / (Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) =
                (2 / Real.pi) * (1 / ((k : ℝ) ^ 2 - 1 / 4)) := by
              rw [← add_div, div_mul_div_comm]
              norm_num
            linarith
        _ = (2 / Real.pi) * ∑ k ∈ Finset.Icc (L + 1) M, (1 / ((k : ℝ) ^ 2 - 1 / 4)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / Real.pi) * (1 / ((L : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left (fin_telescoping_inv_sq L M hLM) (by positivity)
        _ ≤ (4 / Real.pi) / ((L : ℝ) + 1) := by
            have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
            have hcomp : 1 / ((L : ℝ) + 1 / 2) ≤ 2 / ((L : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            calc (2 / Real.pi) * (1 / ((L : ℝ) + 1 / 2))
                ≤ (2 / Real.pi) * (2 / ((L : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hcomp (by positivity)
              _ = (4 / Real.pi) / ((L : ℝ) + 1) := by ring
    have hlog_nn : 0 ≤ Real.log ((L : ℝ) + 1) := by
      have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL
      exact Real.log_nonneg (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hconst : 8 / (3 * Real.pi) + 4 / Real.pi ≤ 3 := by
      have h1 : 8 / (3 * Real.pi) + 4 / Real.pi = 20 / (3 * Real.pi) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [h1, div_le_iff₀ (by positivity)]
      linarith
    have h4le : (4 / Real.pi) / ((L : ℝ) + 1) ≤
        (4 / Real.pi) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by
      have h1 : (4 / Real.pi) ≤ (4 / Real.pi) * (1 + Real.log ((L : ℝ) + 1)) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      exact div_le_div_of_nonneg_right h1 (by positivity)
    calc ‖(∑ n ∈ S, -(((n.natAbs : ℂ) / ((L : ℂ) + 1)) * (fourierCoeff a n * fourier n t))) -
            (∑ n ∈ SM \ S, fourierCoeff a n * fourier n t)‖
        ≤ (8 / (3 * Real.pi)) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) +
            (4 / Real.pi) / ((L : ℝ) + 1) := le_trans htri (add_le_add hbody htail)
      _ ≤ (8 / (3 * Real.pi)) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) +
            (4 / Real.pi) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by linarith
      _ = (8 / (3 * Real.pi) + 4 / Real.pi) * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by
          ring
      _ ≤ 3 * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) := by gcongr
  exact le_of_tendsto hnorm_tend (Filter.eventually_atTop.mpr ⟨L, hfin_bound⟩)

private lemma oneGateBlock_int_halfPi (q : ℤ) :
    ∃ θ φ : Fin (q.natAbs + 4) → ℝ, ∀ x : ℝ,
      oneGateBlock (Real.pi / 2) (q.natAbs + 4) θ φ x =
        rotZ ((q : ℝ) * (Real.pi / 2) * x) := by
  have hpos : ∀ k : ℕ, ∃ θ φ : Fin k → ℝ, ∀ x : ℝ,
      oneGateBlock (Real.pi / 2) k θ φ x = rotZ ((k : ℝ) * (Real.pi / 2) * x) := by
    intro k
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun x ↦ ?_⟩
    induction k with
    | zero => simp [oneGateBlock_eq_matProd, matProd_zero, rotZ_zero]
    | succ k ih =>
      rw [oneGateBlock_eq_matProd, matProd_succ]
      have hih : matProd k (fun _ : Fin k ↦ rotZ 0 * rotY 0 * rotZ (Real.pi / 2 * x)) =
          rotZ ((k : ℝ) * (Real.pi / 2) * x) := by
        simpa [oneGateBlock_eq_matProd] using ih
      rw [hih, rotZ_zero, rotY_zero, Matrix.one_mul, Matrix.one_mul, ← rotZ_add]
      congr 1
      push_cast
      ring
  obtain ⟨θk, φk, hk⟩ := hpos q.natAbs
  by_cases hq : 0 ≤ q
  · obtain ⟨θid1, φid1, hid1⟩ := oneGateBlock_two_eq_one (Real.pi / 2)
    obtain ⟨θid2, φid2, hid2⟩ := oneGateBlock_two_eq_one (Real.pi / 2)
    obtain ⟨θ1, φ1, h1⟩ := oneGateBlock_append (Real.pi / 2) θk φk θid1 φid1
    obtain ⟨θ2, φ2, h2⟩ := oneGateBlock_append (Real.pi / 2) θ1 φ1 θid2 φid2
    refine ⟨θ2, φ2, fun x ↦ ?_⟩
    rw [h2 x, hid2 x, one_mul, h1 x, hid1 x, one_mul, hk x]
    congr 1
    have hq_int : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq
    have hq_eq : (q.natAbs : ℝ) = (q : ℝ) := by rw [← Int.cast_natCast, hq_int]
    rw [hq_eq]
  · push Not at hq
    obtain ⟨θL, φL, hL⟩ := oneGateBlock_two_eq_su2 (Real.pi / 2)
      (rotY_mem_specialUnitaryGroup (Real.pi / 2))
    obtain ⟨θR, φR, hR⟩ := oneGateBlock_two_eq_su2 (Real.pi / 2)
      (rotY_mem_specialUnitaryGroup (-(Real.pi / 2)))
    obtain ⟨θ1, φ1, h1⟩ := oneGateBlock_append (Real.pi / 2) θR φR θk φk
    obtain ⟨θ2, φ2, h2⟩ := oneGateBlock_append (Real.pi / 2) θ1 φ1 θL φL
    have heq : 2 + q.natAbs + 2 = q.natAbs + 4 := by omega
    let e : Fin (q.natAbs + 4) ≃ Fin (2 + q.natAbs + 2) := finCongr heq.symm
    refine ⟨fun i ↦ θ2 (e i), fun i ↦ φ2 (e i), fun x ↦ ?_⟩
    rw [oneGateBlock_eq_matProd,
      matProd_cast heq (fun j ↦ rotZ (θ2 j) * rotY (φ2 j) * rotZ (Real.pi / 2 * x)),
      ← oneGateBlock_eq_matProd, h2 x, hL x, h1 x, hk x, hR x]
    rw [← Matrix.mul_assoc, rotY_pi_div_two_mul_rotZ, Matrix.mul_assoc, ← rotY_add,
      add_neg_cancel, rotY_zero, Matrix.mul_one]
    congr 1
    have hq_int : -(q.natAbs : ℤ) = q := by omega
    have hq_eq : -(q.natAbs : ℝ) = (q : ℝ) := by exact_mod_cast hq_int
    rw [← hq_eq]
    ring

/-- **Corollary A1** (`cor.errors`, `main.tex:719-724`, repaired with `α = π / 2` and `|w|`):
there exists an absolute constant `C > 0` such that for every real weight `w : ℝ` and every
precision `ε ∈ (0, 1]`, the gate `rotZ (w * x)` can be approximated uniformly on `[0, 1]` to
Frobenius accuracy `ε` by `oneGateBlock (π / 2) N θ φ x` using
`N ≤ C * (|w| + ε⁻¹ ^ 2 * log (2 + ε⁻¹))` (`Õ(|w| + ε⁻²)`) fixed-encoding gates. -/
theorem cor_errors_gate_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (N : ℕ) (θ φ : Fin N → ℝ),
        (N : ℝ) ≤ C * (|w| + ε⁻¹ ^ 2 * Real.log (2 + ε⁻¹)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          frobeniusNorm (oneGateBlock (Real.pi / 2) N θ φ x - rotZ (w * x)) ≤ ε := by
  refine ⟨3000, by norm_num, fun w ε hε hε1 ↦ ?_⟩
  let q : ℤ := round (w / (Real.pi / 2))
  let w' : ℝ := w - (q : ℝ) * (Real.pi / 2)
  have hr : |w / (Real.pi / 2) - (q : ℝ)| ≤ 1 / 2 := abs_sub_round (w / (Real.pi / 2))
  have hw' : |w'| ≤ Real.pi / 2 := by
    have hpi2 : 0 < Real.pi / 2 := by positivity
    have hrew : w' = (w / (Real.pi / 2) - (q : ℝ)) * (Real.pi / 2) := by
      dsimp [w', q]; field_simp [hpi2.ne']
    rw [hrew, abs_mul, abs_of_pos hpi2]
    nlinarith
  have hq_bound : (q.natAbs : ℝ) ≤ |w| + 1 := by
    have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hq_abs : (q.natAbs : ℝ) = |(q : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hq_abs]
    have htri : |(q : ℝ)| ≤ |w / (Real.pi / 2)| + |w / (Real.pi / 2) - (q : ℝ)| := by
      have hsub := abs_sub (w / (Real.pi / 2)) (w / (Real.pi / 2) - (q : ℝ))
      have heq : w / (Real.pi / 2) - (w / (Real.pi / 2) - (q : ℝ)) = (q : ℝ) := by ring
      rwa [heq] at hsub
    have hdiv : |w / (Real.pi / 2)| ≤ |w| := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.pi / 2)]
      exact div_le_self (abs_nonneg w) hpi2.le
    linarith
  let v : ℝ := ε⁻¹
  have hv1 : 1 ≤ v := (one_le_inv₀ hε).mpr hε1
  let B : ℝ := Real.log (2 + v)
  have hB1 : 1 ≤ B := by
    have h3 : Real.exp 1 ≤ 2 + v := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  let L : ℕ := Nat.ceil (1000 * v ^ 2 * B)
  have hL_ge : 1000 * v ^ 2 * B ≤ (L : ℝ) := Nat.le_ceil _
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by nlinarith
    exact_mod_cast this
  have hL_le : (L : ℝ) < 1000 * v ^ 2 * B + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB_le : B ≤ 2 + v := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + v by linarith)
    linarith
  have hL1_le_pow : (L : ℝ) + 1 ≤ (2 + v) ^ 11 := by
    have h2v : 3 ≤ 2 + v := by linarith
    have hpow8 : (1002 : ℝ) ≤ (2 + v) ^ 8 := by
      calc (1002 : ℝ) ≤ 3 ^ 8 := by norm_num
        _ ≤ (2 + v) ^ 8 := pow_le_pow_left₀ (by norm_num) h2v 8
    have hpow3 : v ^ 2 * (2 + v) ≤ (2 + v) ^ 3 := by
      have hv2 : v ^ 2 ≤ (2 + v) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have hprod : 1002 * (v ^ 2 * (2 + v)) ≤ (2 + v) ^ 11 := by
      calc 1002 * (v ^ 2 * (2 + v))
          ≤ (2 + v) ^ 8 * (2 + v) ^ 3 :=
            mul_le_mul hpow8 hpow3 (by positivity) (by positivity)
        _ = (2 + v) ^ 11 := by ring
    have h1 : 1 ≤ v ^ 2 * B := by nlinarith
    nlinarith
  have hlog_L1 : Real.log ((L : ℝ) + 1) ≤ 11 * B := by
    calc Real.log ((L : ℝ) + 1)
        ≤ Real.log ((2 + v) ^ 11) := Real.log_le_log (by positivity) hL1_le_pow
      _ = 11 * B := by rw [Real.log_pow]; norm_num; rfl
  have hrate : 3 * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1) ≤ ε ^ 2 / 6 := by
    have hnum : 3 * (1 + Real.log ((L : ℝ) + 1)) ≤ 36 * B := by linarith
    have hden : 1000 * v ^ 2 * B ≤ (L : ℝ) + 1 := by linarith
    calc 3 * (1 + Real.log ((L : ℝ) + 1)) / ((L : ℝ) + 1)
        ≤ (36 * B) / (1000 * v ^ 2 * B) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (36 / 1000) * ε ^ 2 := by
          have hBpos : B ≠ 0 := by linarith
          dsimp only [v]
          field_simp [hBpos, hε.ne']
      _ ≤ ε ^ 2 / 6 := by nlinarith [sq_nonneg ε]
  have hT2 : (1 : ℝ) < 2 := by norm_num
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let a : AddCircle (2 : ℝ) → ℂ :=
    reflectPeriodic hT2 (fun s : ℝ ↦ Complex.exp (I * (w' * s)))
  have ha_cont : Continuous a := continuous_reflectPeriodic hT2 (by fun_prop)
  have ha_bd : ∀ t : AddCircle (2 : ℝ), ‖a t‖ ≤ 1 := by
    refine norm_reflectPeriodic_le hT2 fun s _ ↦ ?_
    have : I * ((w' : ℂ) * (s : ℂ)) = ((w' * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  let d : ℤ → ℂ := fun n ↦
    (((L + 1 - n.natAbs : ℕ) : ℂ) / ((L + 1 : ℕ) : ℂ)) * fourierCoeff a n
  have hces_eq : ∀ x : ℝ,
      cesaroMean L a (x : AddCircle (2 : ℝ)) =
        ∑ n ∈ Finset.Icc (-(L : ℤ)) L, d n * Complex.exp (I * (2 * (Real.pi / 2)) * n * x) := by
    intro x
    rw [cesaroMean_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [d, fourier_coe_apply]
    congr 2
    push_cast
    ring
  have hd_bd : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc (-(L : ℤ)) L, d n * Complex.exp (I * n * t)‖ ≤ 1 := by
    intro t
    have hrew : ∑ n ∈ Finset.Icc (-(L : ℤ)) L, d n * Complex.exp (I * n * t) =
        cesaroMean L a ((t / Real.pi : ℝ) : AddCircle (2 : ℝ)) := by
      rw [hces_eq]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpic]
    rw [hrew]
    exact norm_cesaroMean_le L ha_cont ha_bd _
  obtain ⟨θ1, φ1, θ₀, φ₀, lam, hcirc⟩ := su2_laurent_synthesis (Real.pi / 2) L d hd_bd
  obtain ⟨θw, φw, hblkw⟩ := univariateFixedCircuit_eq_oneGateBlock (Real.pi / 2) (2 * L)
    θ1 φ1 θ₀ φ₀ lam
  obtain ⟨θq, φq, hblkq⟩ := oneGateBlock_int_halfPi q
  obtain ⟨θ, φ, hblk⟩ := oneGateBlock_append (Real.pi / 2) θw φw θq φq
  refine ⟨(2 * L + 2) + (q.natAbs + 4), θ, φ, ?_, fun x hx ↦ ?_⟩
  · have hv2B : 1 ≤ v ^ 2 * B := by nlinarith
    have habs_nn : 0 ≤ |w| := abs_nonneg w
    change (((2 * L + 2) + (q.natAbs + 4) : ℕ) : ℝ) ≤ 3000 * (|w| + v ^ 2 * B)
    push_cast
    linarith [hL_le, hq_bound]
  · rw [hblk x, hblkq x]
    have hrot_split : rotZ (w * x) = rotZ ((q : ℝ) * (Real.pi / 2) * x) * rotZ (w' * x) := by
      rw [← rotZ_add]
      congr 1
      dsimp [w']
      ring
    rw [hrot_split, ← Matrix.mul_sub,
      frobeniusNorm_mul_left_unitary
        (Matrix.mem_specialUnitaryGroup_iff.mp (rotZ_mem_specialUnitaryGroup _)).1]
    have hU_su2 : oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      oneGateBlock_mem_specialUnitaryGroup _ _ _ _ _
    have hz_norm : ‖Complex.exp (I * ((w' * x : ℝ) : ℂ))‖ = 1 := by
      have : I * ((w' * x : ℝ) : ℂ) = ((w' * x : ℝ) : ℂ) * I := mul_comm _ _
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have h00 : oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x 0 0 =
        cesaroMean L a (x : AddCircle (2 : ℝ)) := by
      have h1 := hcirc x
      rw [circuitOutput_eq] at h1
      rw [hblkw x, h1, hces_eq x]
      push_cast
      rfl
    have hP_err : ‖Complex.exp (I * ((w' * x : ℝ) : ℂ)) -
        oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x 0 0‖ ≤ ε ^ 2 / 6 := by
      rw [h00]
      have h1 := cesaro_reflectExp_rate rfl hT2 hw' L hL1 (x : AddCircle (2 : ℝ))
      change ‖cesaroMean L a (x : AddCircle (2 : ℝ)) - a (x : AddCircle (2 : ℝ))‖ ≤ _ at h1
      have ha_x : a (x : AddCircle (2 : ℝ)) = Complex.exp (I * ((w' * x : ℝ) : ℂ)) := by
        dsimp only [a]
        rw [reflectPeriodic_coe_eq hT2 _ hx.1 hx.2, Complex.ofReal_mul]
      rw [ha_x, norm_sub_rev] at h1
      exact le_trans h1 hrate
    rw [rotZ_eq_diag_conj (w' * x)]
    calc frobeniusNorm (oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x -
            Matrix.diagonal (fun i : Fin 2 ↦
              if i = 0 then Complex.exp (I * ↑(w' * x)) else conj (Complex.exp (I * ↑(w' * x)))))
        ≤ Real.sqrt (2 * (‖Complex.exp (I * ↑(w' * x)) -
              oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x 0 0‖ ^ 2 +
            2 * ‖Complex.exp (I * ↑(w' * x)) -
              oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x 0 0‖)) :=
          frobeniusNorm_su2_sub_diag_le hU_su2 hz_norm
      _ ≤ Real.sqrt (ε ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hle1 : ε ^ 2 / 6 ≤ 1 := by nlinarith
          have hnn := norm_nonneg
            (Complex.exp (I * ↑(w' * x)) - oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x 0 0)
          have hsq : ‖Complex.exp (I * ↑(w' * x)) -
              oneGateBlock (Real.pi / 2) (2 * L + 2) θw φw x 0 0‖ ^ 2 ≤ ε ^ 2 / 6 := by
            nlinarith
          linarith
      _ = ε := Real.sqrt_sq hε.le

end Papers.arxiv_2411_19152
