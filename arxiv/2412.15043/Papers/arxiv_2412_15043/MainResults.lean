/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.MGFStepBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Main Functional Hungarian Theorems, Cramér Corollary, and Non-Vacuity

Formalization of Section 2 (`\label{sec:NR}`, lines 340–506) of Grama and Nussbaum: the
exponential-moment functional Hungarian approximation (`\label{T3}`, `theorem_T3`), the uniform
large-deviation functional Komlós–Major–Tusnády tail inequality (`\label{T1}`, `theorem_T1`), the
Cramér-condition specialization (`cramer_implies_hasSakhanenkoCond`,
`theorem_cramer_functional_kmt`), the repaired Gaussian Sakhanenko variance-scale remark
(`\label{Rem-S-for-norm}`, `remark_S_for_norm`) together with a counterexample to its literal
inverse-variance print (`remark_S_for_norm_raw_counterexample`), and a non-degenerate joint
non-vacuity witness (`mainResults_nonvacuity`).

## Main declarations

* `Papers.arxiv_2412_15043.neg_mem_holderHalfBall`: closure of `holderHalfBall` under
  pointwise negation.
* `Papers.arxiv_2412_15043.theorem_T3`: exponential-moment functional Hungarian construction
  under Sakhanenko's condition with parameter `lam_n`.
* `Papers.arxiv_2412_15043.theorem_T1`: uniform large-deviation tail bound over
  `holderHalfBall L`.
* `Papers.arxiv_2412_15043.cramer_implies_hasSakhanenkoCond` and
  `Papers.arxiv_2412_15043.theorem_cramer_functional_kmt`: Cramér exponential-moment reduction
  and functional KMT tail bound.
* `Papers.arxiv_2412_15043.remark_S_for_norm` and
  `Papers.arxiv_2412_15043.remark_S_for_norm_raw_counterexample`: repaired Gaussian Sakhanenko
  variance-scale remark and counterexample to the unrooted `c / Cmax` print.
* `Papers.arxiv_2412_15043.mainResults_nonvacuity`: concrete non-degenerate joint non-vacuity
  witness on standard normal coordinates.

## Source correspondence

* `main.tex`: Section 2 (`\label{sec:NR}`, lines 340–506),
  Theorem `\label{T1}` (lines 382–392), Theorem `\label{T3}` (lines 414–424), Cramér-condition
  theorem (lines 464–493), and Remark `\label{Rem-S-for-norm}` (lines 495–506).

## Formalization Notes

* `main.tex:503`: prints `c / C_max ≤ c (E' X_i^2)^{-1/2}`, which
  fails when `0 < C_max < 1` (`remark_S_for_norm_raw_counterexample`); the valid bound is
  `c / √C_max ≤ c / √(E' X_i^2)` (`remark_S_for_norm`).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Negation Closure in the Half-Hölder Ball -/

section HolderNeg

/-- Symmetry of the `1/2`-Hölder ball under pointwise negation. -/
lemma neg_mem_holderHalfBall {L : ℝ} {f : ℝ → ℝ} (hf : f ∈ holderHalfBall L) :
    (fun x ↦ -f x) ∈ holderHalfBall L := by
  obtain ⟨hf_hold, hf_bd⟩ := mem_holderHalfBall_iff.mp hf
  refine mem_holderHalfBall_iff.mpr ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
    exact hf_hold x hx y hy
  · rw [abs_neg]
    exact hf_bd x hx

end HolderNeg

/-! ### Exponential-Moment and Tail Functional Hungarian Theorems -/

section MainTheorems

/-- Functional Hungarian exponential-moment approximation for independent Sakhanenko random
variables with uniformly bounded variances and Sakhanenko parameter `lam_n`. -/
theorem theorem_T3 :
    ∀ {Cmin Cmax lam L : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam → 0 ≤ L →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n : ℕ} {lam_n : ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          2 ≤ n → 0 < lam_n → lam_n ≤ lam →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
          (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
          (∀ i ∈ Finset.Icc 1 n, Cmin ≤ ∫ ω', X i ω' ^ 2 ∂P') →
          (∀ i ∈ Finset.Icc 1 n, ∫ ω', X i ω' ^ 2 ∂P' ≤ Cmax) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam_n) →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
          (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
          (∀ k ∈ Finset.Icc 1 n,
            HasLaw (N k) (gaussianReal 0 (∫ ω', X k ω' ^ 2 ∂P').toNNReal) P) →
          ∃ Xtilde : ℕ → Ω → ℝ,
            (∀ k ∈ Finset.Icc 1 n, Measurable (Xtilde k)) ∧
            iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ Xtilde k.1) P ∧
            (∀ k ∈ Finset.Icc 1 n, HasLaw (Xtilde k) (P'.map (X k)) P) ∧
            (∃ Φ : (↥(Finset.Icc 1 n) → ℝ) → (↥(Finset.Icc 1 n) → ℝ), Measurable Φ ∧
              ∀ (ω : Ω) (k : ↥(Finset.Icc 1 n)), Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
            ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {t : ℝ}, |t| ≤ c₁ →
              Integrable (fun ω ↦ Real.exp ((t * lam_n / (Real.log (n : ℝ)) ^ 2) *
                ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω))) P ∧
              ∫ ω, Real.exp ((t * lam_n / (Real.log (n : ℝ)) ^ 2) *
                ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)) ∂P ≤
                Real.exp (c₂ * t ^ 2) := by
  intro Cmin Cmax lam L hCmin hC hlam hL
  obtain ⟨b₁, b₂, hb₁, hb₂, hT32⟩ := theorem_T3_2 hCmin hC zero_lt_one hL
  let lam₀ : ℝ := max lam 1
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
  refine ⟨b₁ / lam₀, b₂ * lam₀ ^ 2, by positivity, by positivity, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n lam_n X N hn2 hlamn hlamn_le hX_indep hX_meas hvl hvu hX_sak
    hN_indep hN_meas hN_law
  let r : ℝ := lam_n / lam₀
  have hr : 0 < r := div_pos hlamn hlam₀_pos
  have hr1 : r ≤ 1 := (div_le_one hlam₀_pos).mpr (hlamn_le.trans (le_max_left lam 1))
  let Y (i : ℕ) (ω' : Ω') : ℝ := r * X i ω'
  let M (i : ℕ) (ω : Ω) : ℝ := r * N i ω
  have hY_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ Y k.1) P' :=
    hX_indep.comp (fun _ x ↦ r * x) fun _ ↦ measurable_const.mul measurable_id
  have hY_meas (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : Measurable (Y k) :=
    measurable_const.mul (hX_meas k hk)
  have hY_var (i : ℕ) : ∫ ω', Y i ω' ^ 2 ∂P' = r ^ 2 * ∫ ω', X i ω' ^ 2 ∂P' := by
    simp_rw [Y, mul_pow, integral_const_mul]
  have hY_lo (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : r ^ 2 * Cmin ≤ ∫ ω', Y i ω' ^ 2 ∂P' := by
    rw [hY_var i]; exact mul_le_mul_of_nonneg_left (hvl i hi) (sq_nonneg r)
  have hY_hi (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ∫ ω', Y i ω' ^ 2 ∂P' ≤ r ^ 2 * Cmax := by
    rw [hY_var i]; exact mul_le_mul_of_nonneg_left (hvu i hi) (sq_nonneg r)
  have hY_sak (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : HasSakhanenkoCond (P'.map (Y i)) 1 := by
    have hrm : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
    have hmap : P'.map (Y i) = (P'.map (X i)).map (fun x : ℝ ↦ r * x) :=
      (Measure.map_map hrm (hX_meas i hi)).symm
    have hs := (hX_sak i hi).smul hr
    have hlam_ge : 1 ≤ lam_n / r := by
      rw [show lam_n / r = lam₀ by dsimp only [r]; field_simp [hlamn.ne', hlam₀_pos.ne']]
      exact le_max_right lam 1
    exact hmap ▸ hs.mono zero_lt_one hlam_ge
  have hM_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ M k.1) P :=
    hN_indep.comp (fun _ x ↦ r * x) fun _ ↦ measurable_const.mul measurable_id
  have hM_meas (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : Measurable (M k) :=
    measurable_const.mul (hN_meas k hk)
  have hM_law (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      HasLaw (M k) (gaussianReal 0 (∫ ω', Y k ω' ^ 2 ∂P').toNNReal) P := by
    have hrm : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
    have hcomp := HasLaw.comp (Y := fun x : ℝ ↦ r * x) ⟨hrm.aemeasurable, rfl⟩ (hN_law k hk)
    rw [gaussianReal_map_const_mul r, mul_zero] at hcomp
    have hvar_eq : NNReal.mk (r ^ 2) (sq_nonneg r) * (∫ ω', X k ω' ^ 2 ∂P').toNNReal =
        (∫ ω', Y k ω' ^ 2 ∂P').toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _), hY_var k]
    rwa [hvar_eq] at hcomp
  obtain ⟨Ytilde, hYt_m, hYt_ind, hYt_law, ⟨Φ_Y, hΦY_m, hΦY_eq⟩, hYt_mgf⟩ :=
    hT32 hn2 hr hr1 hY_indep hY_meas hY_lo hY_hi hY_sak hM_indep hM_meas hM_law
  let Xtilde (k : ℕ) (ω : Ω) : ℝ := r⁻¹ * Ytilde k ω
  let Φ (w : ↥(Finset.Icc 1 n) → ℝ) (k : ↥(Finset.Icc 1 n)) : ℝ :=
    r⁻¹ * Φ_Y (fun j ↦ r * w j) k
  refine ⟨Xtilde, fun k hk ↦ measurable_const.mul (hYt_m k hk),
    hYt_ind.comp (fun _ x ↦ r⁻¹ * x) fun _ ↦ measurable_const.mul measurable_id, fun k hk ↦ ?_,
    ⟨Φ, ?_, fun ω k ↦ ?_⟩, ?_⟩
  · refine ⟨(measurable_const.mul (hYt_m k hk)).aemeasurable, ?_⟩
    have hm1 : Measurable (fun x : ℝ ↦ r⁻¹ * x) := measurable_const.mul measurable_id
    have hm2 : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
    calc Measure.map (Xtilde k) P
        = Measure.map (fun x : ℝ ↦ r⁻¹ * x) (Measure.map (Ytilde k) P) :=
          (Measure.map_map hm1 (hYt_m k hk)).symm
      _ = Measure.map (fun x : ℝ ↦ r⁻¹ * x) (Measure.map (Y k) P') := by
          rw [(hYt_law k hk).map_eq]
      _ = Measure.map (fun x : ℝ ↦ r⁻¹ * x)
            (Measure.map (fun x : ℝ ↦ r * x) (Measure.map (X k) P')) := by
          rw [show Y k = (fun x : ℝ ↦ r * x) ∘ X k from rfl,
            ← Measure.map_map hm2 (hX_meas k hk)]
      _ = Measure.map ((fun x : ℝ ↦ r⁻¹ * x) ∘ fun x : ℝ ↦ r * x) (Measure.map (X k) P') :=
          Measure.map_map hm1 hm2
      _ = Measure.map (X k) P' := by
          rw [show (fun x : ℝ ↦ r⁻¹ * x) ∘ (fun x : ℝ ↦ r * x) = id from
            funext fun x ↦ inv_mul_cancel_left₀ hr.ne' x, Measure.map_id]
  · refine measurable_pi_iff.mpr fun k ↦ measurable_const.mul ?_
    exact (measurable_pi_apply k).comp
      (hΦY_m.comp (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)))
  · dsimp only [Xtilde, Φ]
    rw [hΦY_eq ω k]
  · intro f hf t ht
    let s : ℝ := t * lam₀
    have hs : |s| ≤ b₁ := by
      rw [show s = t * lam₀ from rfl, abs_mul, abs_of_pos hlam₀_pos]
      exact (mul_le_mul_of_nonneg_right ht hlam₀_pos.le).trans_eq (div_mul_cancel₀ _ hlam₀_pos.ne')
    have hmgf := hYt_mgf hf hs
    have hexp_eq : (fun ω ↦ Real.exp ((s / (Real.log (n : ℝ)) ^ 2) *
        ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Ytilde i ω - M i ω))) =
        fun ω ↦ Real.exp ((t * lam_n / (Real.log (n : ℝ)) ^ 2) *
          ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)) := by
      ext ω; congr 1
      have hterm : ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Ytilde i ω - M i ω) =
          r * ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hXr : Ytilde i ω = r * Xtilde i ω := by
          dsimp only [Xtilde]; rw [mul_inv_cancel_left₀ hr.ne']
        dsimp only [M]; rw [hXr]; ring
      rw [hterm]
      have hsr : s * r = t * lam_n := by
        dsimp only [s, r]; field_simp [hlam₀_pos.ne']
      calc (s / (Real.log (n : ℝ)) ^ 2) * (r * ∑ i ∈ Finset.Icc 1 n,
            f (designPoint n i) * (Xtilde i ω - N i ω))
          = (s * r / (Real.log (n : ℝ)) ^ 2) * ∑ i ∈ Finset.Icc 1 n,
              f (designPoint n i) * (Xtilde i ω - N i ω) := by ring
        _ = (t * lam_n / (Real.log (n : ℝ)) ^ 2) * ∑ i ∈ Finset.Icc 1 n,
              f (designPoint n i) * (Xtilde i ω - N i ω) := by rw [hsr]
    rw [hexp_eq] at hmgf
    refine ⟨hmgf.1, hmgf.2.trans_eq ?_⟩
    congr 1; dsimp only [s]; ring

/-- Uniform large-deviation tail bound for the functional Hungarian construction across `f` in the
`1/2`-Hölder ball `holderHalfBall L`. -/
theorem theorem_T1 :
    ∀ {Cmin Cmax lam L : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam → 0 ≤ L →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n : ℕ} {lam_n : ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          2 ≤ n → 0 < lam_n → lam_n ≤ lam →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
          (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
          (∀ i ∈ Finset.Icc 1 n, Cmin ≤ ∫ ω', X i ω' ^ 2 ∂P') →
          (∀ i ∈ Finset.Icc 1 n, ∫ ω', X i ω' ^ 2 ∂P' ≤ Cmax) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam_n) →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
          (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
          (∀ k ∈ Finset.Icc 1 n,
            HasLaw (N k) (gaussianReal 0 (∫ ω', X k ω' ^ 2 ∂P').toNNReal) P) →
          ∃ Xtilde : ℕ → Ω → ℝ,
            (∀ k ∈ Finset.Icc 1 n, Measurable (Xtilde k)) ∧
            iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ Xtilde k.1) P ∧
            (∀ k ∈ Finset.Icc 1 n, HasLaw (Xtilde k) (P'.map (X k)) P) ∧
            (∃ Φ : (↥(Finset.Icc 1 n) → ℝ) → (↥(Finset.Icc 1 n) → ℝ), Measurable Φ ∧
              ∀ (ω : Ω) (k : ↥(Finset.Icc 1 n)), Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
            ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {x : ℝ},
              P.real {ω | x * (Real.log (n : ℝ)) ^ 2 / lam_n <
                |∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)|} ≤
                c₁ * Real.exp (-c₂ * x) := by
  intro Cmin Cmax lam L hCmin hC hlam hL
  obtain ⟨b₁, b₂, hb₁, hb₂, hT3⟩ := theorem_T3 hCmin hC hlam hL
  refine ⟨2 * Real.exp (b₂ * b₁ ^ 2), b₁, by positivity, hb₁, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n lam_n X N hn2 hlamn hlamn_le hX_indep hX_meas hvl hvu hX_sak
    hN_indep hN_meas hN_law
  obtain ⟨Xtilde, hXm, hXind, hXlaw, hmap, hmgf⟩ := hT3 hn2 hlamn hlamn_le hX_indep hX_meas hvl
    hvu hX_sak hN_indep hN_meas hN_law
  refine ⟨Xtilde, hXm, hXind, hXlaw, hmap, ?_⟩
  intro f hf x
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  let K : ℝ := b₁ * lam_n / (Real.log (n : ℝ)) ^ 2
  have hK : 0 < K := by positivity
  let Z (ω : Ω) : ℝ := ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)
  have hKx : K * (x * (Real.log (n : ℝ)) ^ 2 / lam_n) = b₁ * x := by
    dsimp only [K]; field_simp [hlamn.ne', hlogn.ne']
  let Spos : Set Ω := {ω | Real.exp (b₁ * x) ≤ Real.exp (K * Z ω)}
  let Sneg : Set Ω := {ω | Real.exp (b₁ * x) ≤ Real.exp (K * (-Z ω))}
  have hsub : {ω | x * (Real.log (n : ℝ)) ^ 2 / lam_n < |Z ω|} ⊆ Spos ∪ Sneg := by
    intro ω hω
    change x * (Real.log (n : ℝ)) ^ 2 / lam_n < |Z ω| at hω
    rcases lt_or_ge (Z ω) 0 with hZ | hZ
    · right
      change Real.exp (b₁ * x) ≤ Real.exp (K * (-Z ω))
      apply Real.exp_le_exp.mpr
      rw [abs_of_neg hZ] at hω
      linarith [mul_le_mul_of_nonneg_left hω.le hK.le, hKx]
    · left
      change Real.exp (b₁ * x) ≤ Real.exp (K * Z ω)
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg hZ] at hω
      linarith [mul_le_mul_of_nonneg_left hω.le hK.le, hKx]
  have hpos_mgf := hmgf hf (t := b₁) (by rw [abs_of_pos hb₁])
  have hneg_mgf := hmgf (neg_mem_holderHalfBall hf) (t := b₁) (by rw [abs_of_pos hb₁])
  have hneg_eq : (fun ω ↦ Real.exp ((b₁ * lam_n / (Real.log (n : ℝ)) ^ 2) *
      ∑ i ∈ Finset.Icc 1 n, (-f (designPoint n i)) * (Xtilde i ω - N i ω))) =
      fun ω ↦ Real.exp (K * (-Z ω)) := by
    ext ω; dsimp only [K, Z]; congr 1
    rw [show ∑ i ∈ Finset.Icc 1 n, (-f (designPoint n i)) * (Xtilde i ω - N i ω) =
      -(∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [hneg_eq] at hneg_mgf
  have hSpos_le : P.real Spos ≤ Real.exp (b₂ * b₁ ^ 2) * Real.exp (-b₁ * x) := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hpos_mgf.1 (Real.exp (b₁ * x))
    have hmul : Real.exp (b₁ * x) * P.real Spos ≤ Real.exp (b₂ * b₁ ^ 2) := hmk.trans hpos_mgf.2
    calc P.real Spos
        = Real.exp (-b₁ * x) * (Real.exp (b₁ * x) * P.real Spos) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-b₁ * x) * Real.exp (b₂ * b₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = Real.exp (b₂ * b₁ ^ 2) * Real.exp (-b₁ * x) := mul_comm _ _
  have hSneg_le : P.real Sneg ≤ Real.exp (b₂ * b₁ ^ 2) * Real.exp (-b₁ * x) := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hneg_mgf.1 (Real.exp (b₁ * x))
    have hmul : Real.exp (b₁ * x) * P.real Sneg ≤ Real.exp (b₂ * b₁ ^ 2) := hmk.trans hneg_mgf.2
    calc P.real Sneg
        = Real.exp (-b₁ * x) * (Real.exp (b₁ * x) * P.real Sneg) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-b₁ * x) * Real.exp (b₂ * b₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = Real.exp (b₂ * b₁ ^ 2) * Real.exp (-b₁ * x) := mul_comm _ _
  calc P.real {ω | x * (Real.log (n : ℝ)) ^ 2 / lam_n < |Z ω|}
      ≤ P.real (Spos ∪ Sneg) := measureReal_mono hsub
    _ ≤ P.real Spos + P.real Sneg := measureReal_union_le Spos Sneg
    _ ≤ (2 * Real.exp (b₂ * b₁ ^ 2)) * Real.exp (-b₁ * x) := by linarith

end MainTheorems

/-! ### Cramér-Condition Functional KMT Corollary -/

section CramerCorollary

/-- A centered probability measure on `ℝ` with variance bounded below by `Cmin > 0` and finite
exponential moment `∫ exp (C₁ |x|) ≤ C₂` satisfies Sakhanenko's condition with explicit parameter
`min (C₁ / 2) (Cmin * C₁ ^ 3 / (48 * C₂))`. -/
theorem cramer_implies_hasSakhanenkoCond {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Cmin C₁ C₂ : ℝ} (hCmin : 0 < Cmin) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hmean : ∫ x, x ∂ν = 0) (hvar : Cmin ≤ ∫ x, x ^ 2 ∂ν)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (C₁ * |x|)) ν)
    (hC₂_le : ∫ x, Real.exp (C₁ * |x|) ∂ν ≤ C₂) :
    HasSakhanenkoCond ν (min (C₁ / 2) (Cmin * C₁ ^ 3 / (48 * C₂))) := by
  let lam : ℝ := min (C₁ / 2) (Cmin * C₁ ^ 3 / (48 * C₂))
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_half : lam ≤ C₁ / 2 := min_le_left _ _
  have hlam_bound : lam ≤ Cmin * C₁ ^ 3 / (48 * C₂) := min_le_right _ _
  have hpt : ∀ x : ℝ, |x| ^ 3 * Real.exp (lam * |x|) ≤ (48 / C₁ ^ 3) * Real.exp (C₁ * |x|) := by
    intro x
    have hu_nn : 0 ≤ (C₁ / 2) * |x| := by positivity
    have hpow := Real.pow_div_factorial_le_exp _ hu_nn 3
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hx3 : |x| ^ 3 ≤ (48 / C₁ ^ 3) * Real.exp ((C₁ / 2) * |x|) := by
      have hu3 : ((C₁ / 2) * |x|) ^ 3 ≤ 6 * Real.exp ((C₁ / 2) * |x|) := by
        rw [hfac, div_le_iff₀ (by norm_num)] at hpow; linarith
      calc |x| ^ 3 = (8 / C₁ ^ 3) * ((C₁ / 2) * |x|) ^ 3 := by field_simp [hC₁.ne']; ring
        _ ≤ (8 / C₁ ^ 3) * (6 * Real.exp ((C₁ / 2) * |x|)) :=
            mul_le_mul_of_nonneg_left hu3 (by positivity)
        _ = (48 / C₁ ^ 3) * Real.exp ((C₁ / 2) * |x|) := by ring
    have hexp_le : Real.exp (lam * |x|) ≤ Real.exp ((C₁ / 2) * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam_half (abs_nonneg x))
    calc |x| ^ 3 * Real.exp (lam * |x|)
        ≤ ((48 / C₁ ^ 3) * Real.exp ((C₁ / 2) * |x|)) * Real.exp ((C₁ / 2) * |x|) :=
          mul_le_mul hx3 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (48 / C₁ ^ 3) * (Real.exp ((C₁ / 2) * |x|) * Real.exp ((C₁ / 2) * |x|)) := by ring
      _ = (48 / C₁ ^ 3) * Real.exp (C₁ * |x|) := by
          rw [← Real.exp_add, show (C₁ / 2) * |x| + (C₁ / 2) * |x| = C₁ * |x| by ring]
  have hint : Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (lam * |x|)) ν :=
    (hexp.const_mul (48 / C₁ ^ 3)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) 3)
        (Real.exp_pos _).le)]
      exact hpt x)
  have hmom : lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν ≤ ∫ x, x ^ 2 ∂ν := by
    have hint_le : ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν ≤ (48 / C₁ ^ 3) * C₂ := by
      calc ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν
          ≤ ∫ x, (48 / C₁ ^ 3) * Real.exp (C₁ * |x|) ∂ν :=
            integral_mono hint (hexp.const_mul (48 / C₁ ^ 3)) hpt
        _ = (48 / C₁ ^ 3) * ∫ x, Real.exp (C₁ * |x|) ∂ν := integral_const_mul _ _
        _ ≤ (48 / C₁ ^ 3) * C₂ := mul_le_mul_of_nonneg_left hC₂_le (by positivity)
    calc lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν
        ≤ (Cmin * C₁ ^ 3 / (48 * C₂)) * ((48 / C₁ ^ 3) * C₂) :=
          mul_le_mul hlam_bound hint_le (integral_nonneg fun x ↦
            mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le) (by positivity)
      _ = Cmin := by field_simp [hC₁.ne', hC₂.ne']
      _ ≤ ∫ x, x ^ 2 ∂ν := hvar
  exact ⟨hlam, inferInstance, hmean, hCmin.trans_le hvar, hint, hmom⟩

/-- Functional Hungarian approximation under Cramér's exponential moment condition. -/
theorem theorem_cramer_functional_kmt :
    ∀ {Cmin Cmax C₁ C₂ L : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < C₁ → 0 < C₂ → 0 ≤ L →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n : ℕ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          2 ≤ n →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
          (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
          (∀ i ∈ Finset.Icc 1 n, ∫ ω', X i ω' ∂P' = 0) →
          (∀ i ∈ Finset.Icc 1 n, Cmin ≤ ∫ ω', X i ω' ^ 2 ∂P') →
          (∀ i ∈ Finset.Icc 1 n, ∫ ω', X i ω' ^ 2 ∂P' ≤ Cmax) →
          (∀ i ∈ Finset.Icc 1 n, Integrable (fun ω' ↦ Real.exp (C₁ * |X i ω'|)) P') →
          (∀ i ∈ Finset.Icc 1 n, ∫ ω', Real.exp (C₁ * |X i ω'|) ∂P' ≤ C₂) →
          iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
          (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
          (∀ k ∈ Finset.Icc 1 n,
            HasLaw (N k) (gaussianReal 0 (∫ ω', X k ω' ^ 2 ∂P').toNNReal) P) →
          ∃ Xtilde : ℕ → Ω → ℝ,
            (∀ k ∈ Finset.Icc 1 n, Measurable (Xtilde k)) ∧
            iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ Xtilde k.1) P ∧
            (∀ k ∈ Finset.Icc 1 n, HasLaw (Xtilde k) (P'.map (X k)) P) ∧
            (∃ Φ : (↥(Finset.Icc 1 n) → ℝ) → (↥(Finset.Icc 1 n) → ℝ), Measurable Φ ∧
              ∀ (ω : Ω) (k : ↥(Finset.Icc 1 n)), Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
            ∀ {f : ℝ → ℝ}, f ∈ holderHalfBall L → ∀ {x : ℝ},
              P.real {ω | x * (Real.log (n : ℝ)) ^ 2 <
                |∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (Xtilde i ω - N i ω)|} ≤
                c₁ * Real.exp (-c₂ * x) := by
  intro Cmin Cmax C₁ C₂ L hCmin hC hC₁ hC₂ hL
  let lam_c : ℝ := min (C₁ / 2) (Cmin * C₁ ^ 3 / (48 * C₂))
  have hlam_c : 0 < lam_c := lt_min (by positivity) (by positivity)
  obtain ⟨b₁, b₂, hb₁, hb₂, hT1⟩ := theorem_T1 hCmin hC hlam_c hL
  refine ⟨b₁, b₂ * lam_c, hb₁, mul_pos hb₂ hlam_c, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n X N hn2 hX_indep hX_meas hX_mean hvl hvu hexp_int hexp_le
    hN_indep hN_meas hN_law
  have hX_sak (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : HasSakhanenkoCond (P'.map (X i)) lam_c := by
    have _ : IsProbabilityMeasure (P'.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX_meas i hi).aemeasurable).mpr inferInstance
    have hm : ∫ x : ℝ, x ∂(P'.map (X i)) = 0 := by
      change ∫ x : ℝ, id x ∂(P'.map (X i)) = 0
      rw [integral_map (hX_meas i hi).aemeasurable measurable_id.aestronglyMeasurable]
      exact hX_mean i hi
    have hv : Cmin ≤ ∫ x : ℝ, x ^ 2 ∂(P'.map (X i)) := by
      rw [integral_map (hX_meas i hi).aemeasurable (by fun_prop)]; exact hvl i hi
    have he_int : Integrable (fun x : ℝ ↦ Real.exp (C₁ * |x|)) (P'.map (X i)) :=
      (integrable_map_measure (by fun_prop) (hX_meas i hi).aemeasurable).mpr (hexp_int i hi)
    have he_le : ∫ x : ℝ, Real.exp (C₁ * |x|) ∂(P'.map (X i)) ≤ C₂ := by
      rw [integral_map (hX_meas i hi).aemeasurable (by fun_prop)]; exact hexp_le i hi
    exact cramer_implies_hasSakhanenkoCond hCmin hC₁ hC₂ hm hv he_int he_le
  obtain ⟨Xtilde, hXm, hXind, hXlaw, hmap, htail⟩ :=
    hT1 hn2 hlam_c le_rfl hX_indep hX_meas hvl hvu hX_sak hN_indep hN_meas hN_law
  refine ⟨Xtilde, hXm, hXind, hXlaw, hmap, ?_⟩
  intro f hf x
  have hres := htail hf (x := x * lam_c)
  rw [show (x * lam_c) * (Real.log (n : ℝ)) ^ 2 / lam_c = x * (Real.log (n : ℝ)) ^ 2 by
    field_simp [hlam_c.ne']] at hres
  rwa [show -(b₂ * lam_c) * x = -b₂ * (x * lam_c) by ring]

end CramerCorollary

/-! ### Variance-Scale Remark and Source Counterexample -/

section RemarkSForNorm

/-- Repaired Sakhanenko remark for Gaussian laws: any `lam ≤ (8 * √Cmax)⁻¹` satisfies
`lam ≤ (8 * √v)⁻¹` whenever `v ≤ r ^ 2 * Cmax` with `0 < r ≤ 1`, ensuring
`HasSakhanenkoCond (gaussianReal 0 v.toNNReal) lam'` for all `0 < lam' ≤ lam`. -/
theorem remark_S_for_norm {Cmin Cmax r v lam : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hr : 0 < r) (hr1 : r ≤ 1) (hvl : r ^ 2 * Cmin ≤ v) (hvu : v ≤ r ^ 2 * Cmax)
    (hlam : 0 < lam) (hlam_le : lam ≤ 1 / (8 * Real.sqrt Cmax)) :
    (1 / (8 * Real.sqrt Cmax) ≤ 1 / (8 * Real.sqrt v)) ∧
      HasSakhanenkoCond (gaussianReal 0 v.toNNReal) lam ∧
      ∀ {lam' : ℝ}, 0 < lam' → lam' ≤ lam →
        HasSakhanenkoCond (gaussianReal 0 v.toNNReal) lam' := by
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  have hv_pos : 0 < v := (mul_pos (sq_pos_of_pos hr) hCmin).trans_le hvl
  have hsqrt_le : Real.sqrt v ≤ Real.sqrt Cmax := by
    calc Real.sqrt v ≤ Real.sqrt (r ^ 2 * Cmax) := Real.sqrt_le_sqrt hvu
      _ = r * Real.sqrt Cmax := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      _ ≤ 1 * Real.sqrt Cmax := mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg _)
      _ = Real.sqrt Cmax := one_mul _
  have hinv_le : 1 / (8 * Real.sqrt Cmax) ≤ 1 / (8 * Real.sqrt v) :=
    one_div_le_one_div_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv_pos))
      (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num))
  have hsak : HasSakhanenkoCond (gaussianReal 0 v.toNNReal) lam := by
    refine hasSakhanenkoCond_gaussianReal (by rw [Real.coe_toNNReal _ hv_pos.le]; exact hv_pos)
      hlam ?_
    rw [Real.coe_toNNReal _ hv_pos.le]
    calc lam * Real.sqrt v ≤ lam * Real.sqrt Cmax := mul_le_mul_of_nonneg_left hsqrt_le hlam.le
      _ ≤ (1 / (8 * Real.sqrt Cmax)) * Real.sqrt Cmax :=
          mul_le_mul_of_nonneg_right hlam_le (Real.sqrt_nonneg _)
      _ = 1 / 8 := by field_simp [(Real.sqrt_pos.mpr hCmax_pos).ne']
  exact ⟨hinv_le, hsak, fun hlam' hle ↦ hsak.mono hlam' hle⟩

/-- Counterexample showing that for every `c > 0`, the literal variance ratio inequality
`c / Cmax ≤ c * v ^ (-(1 / 2 : ℝ))` fails when `0 < Cmax < 1` (even for `v = Cmax = 1 / 4`). -/
theorem remark_S_for_norm_raw_counterexample :
    ∀ {c : ℝ}, 0 < c →
      ∃ Cmax v : ℝ, 0 < Cmax ∧ 0 < v ∧ v ≤ Cmax ∧
        ¬ (c / Cmax ≤ c * v ^ (-(1 / 2 : ℝ))) := by
  intro c hc
  refine ⟨1 / 4, 1 / 4, by norm_num, by norm_num, le_rfl, ?_⟩
  have hpow : ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) = 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    norm_num
  rw [hpow]
  linarith

end RemarkSForNorm

/-! ### Joint Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate joint non-vacuity witness on standard normal product coordinates
`(Fin 2 → ℝ, Measure.pi fun _ ↦ gaussianReal 0 1)` with non-Lipschitz weight
`f x = √x - 1 / 2`, jointly verifying every standing hypothesis and full conclusion of
`theorem_T1`, `theorem_T3`, `theorem_T3_2`, and `theorem_cramer_functional_kmt`. -/
theorem mainResults_nonvacuity :
    ∃ (P : Measure (Fin 2 → ℝ)) (X N : ℕ → (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k ∈ Finset.Icc 1 2, Measurable (X k)) ∧
      iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ X k.1) P ∧
      (∀ i ∈ Finset.Icc 1 2, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i ∈ Finset.Icc 1 2, (1 / 2 : ℝ) ≤ ∫ ω, X i ω ^ 2 ∂P) ∧
      (∀ i ∈ Finset.Icc 1 2, ∫ ω, X i ω ^ 2 ∂P ≤ 2) ∧
      (∀ i ∈ Finset.Icc 1 2, HasSakhanenkoCond (P.map (X i)) (1 / 8)) ∧
      (∀ i ∈ Finset.Icc 1 2, Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * |X i ω|)) P) ∧
      (∀ i ∈ Finset.Icc 1 2, ∫ ω, Real.exp ((1 / 2 : ℝ) * |X i ω|) ∂P ≤ 6) ∧
      (∀ k ∈ Finset.Icc 1 2, Measurable (N k)) ∧
      iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ N k.1) P ∧
      (∀ k ∈ Finset.Icc 1 2,
        HasLaw (N k) (gaussianReal 0 (∫ ω', X k ω' ^ 2 ∂P).toNNReal) P) ∧
      (fun x : ℝ ↦ Real.sqrt x - 1 / 2) ∈ holderHalfBall 1 ∧
      ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ,
        0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₈ ∧
        (∃ Xtilde : ℕ → (Fin 2 → ℝ) → ℝ,
          (∀ k ∈ Finset.Icc 1 2, Measurable (Xtilde k)) ∧
          iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ Xtilde k.1) P ∧
          (∀ k ∈ Finset.Icc 1 2, HasLaw (Xtilde k) (P.map (X k)) P) ∧
          (∃ Φ : (↥(Finset.Icc 1 2) → ℝ) → (↥(Finset.Icc 1 2) → ℝ), Measurable Φ ∧
            ∀ (ω : Fin 2 → ℝ) (k : ↥(Finset.Icc 1 2)),
              Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
          ∀ {x : ℝ}, P.real {ω | x * (Real.log (2 : ℝ)) ^ 2 / (1 / 8 : ℝ) <
            |∑ i ∈ Finset.Icc 1 2,
              (Real.sqrt (designPoint 2 i) - 1 / 2) * (Xtilde i ω - N i ω)|} ≤
            c₁ * Real.exp (-c₂ * x)) ∧
        (∃ Xtilde : ℕ → (Fin 2 → ℝ) → ℝ,
          (∀ k ∈ Finset.Icc 1 2, Measurable (Xtilde k)) ∧
          iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ Xtilde k.1) P ∧
          (∀ k ∈ Finset.Icc 1 2, HasLaw (Xtilde k) (P.map (X k)) P) ∧
          (∃ Φ : (↥(Finset.Icc 1 2) → ℝ) → (↥(Finset.Icc 1 2) → ℝ), Measurable Φ ∧
            ∀ (ω : Fin 2 → ℝ) (k : ↥(Finset.Icc 1 2)),
              Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
          ∀ {t : ℝ}, |t| ≤ c₃ →
            Integrable (fun ω ↦ Real.exp ((t * (1 / 8 : ℝ) / (Real.log (2 : ℝ)) ^ 2) *
              ∑ i ∈ Finset.Icc 1 2,
                (Real.sqrt (designPoint 2 i) - 1 / 2) * (Xtilde i ω - N i ω))) P ∧
            ∫ ω, Real.exp ((t * (1 / 8 : ℝ) / (Real.log (2 : ℝ)) ^ 2) *
              ∑ i ∈ Finset.Icc 1 2,
                (Real.sqrt (designPoint 2 i) - 1 / 2) * (Xtilde i ω - N i ω)) ∂P ≤
              Real.exp (c₄ * t ^ 2)) ∧
        (∃ Xtilde : ℕ → (Fin 2 → ℝ) → ℝ,
          (∀ k ∈ Finset.Icc 1 2, Measurable (Xtilde k)) ∧
          iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ Xtilde k.1) P ∧
          (∀ k ∈ Finset.Icc 1 2, HasLaw (Xtilde k) (P.map (X k)) P) ∧
          (∃ Φ : (↥(Finset.Icc 1 2) → ℝ) → (↥(Finset.Icc 1 2) → ℝ), Measurable Φ ∧
            ∀ (ω : Fin 2 → ℝ) (k : ↥(Finset.Icc 1 2)),
              Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
          ∀ {t : ℝ}, |t| ≤ c₅ →
            Integrable (fun ω ↦ Real.exp ((t / (Real.log (2 : ℝ)) ^ 2) *
              ∑ i ∈ Finset.Icc 1 2,
                (Real.sqrt (designPoint 2 i) - 1 / 2) * (Xtilde i ω - N i ω))) P ∧
            ∫ ω, Real.exp ((t / (Real.log (2 : ℝ)) ^ 2) *
              ∑ i ∈ Finset.Icc 1 2,
                (Real.sqrt (designPoint 2 i) - 1 / 2) * (Xtilde i ω - N i ω)) ∂P ≤
              Real.exp (c₆ * t ^ 2)) ∧
        (∃ Xtilde : ℕ → (Fin 2 → ℝ) → ℝ,
          (∀ k ∈ Finset.Icc 1 2, Measurable (Xtilde k)) ∧
          iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ Xtilde k.1) P ∧
          (∀ k ∈ Finset.Icc 1 2, HasLaw (Xtilde k) (P.map (X k)) P) ∧
          (∃ Φ : (↥(Finset.Icc 1 2) → ℝ) → (↥(Finset.Icc 1 2) → ℝ), Measurable Φ ∧
            ∀ (ω : Fin 2 → ℝ) (k : ↥(Finset.Icc 1 2)),
              Xtilde k.1 ω = Φ (fun j ↦ N j.1 ω) k) ∧
          ∀ {x : ℝ}, P.real {ω | x * (Real.log (2 : ℝ)) ^ 2 <
            |∑ i ∈ Finset.Icc 1 2,
              (Real.sqrt (designPoint 2 i) - 1 / 2) * (Xtilde i ω - N i ω)|} ≤
            c₇ * Real.exp (-c₈ * x)) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have _ : IsProbabilityMeasure P := inferInstance
  let idx (k : ℕ) : Fin 2 := if k = 2 then 1 else 0
  let X (k : ℕ) (ω : Fin 2 → ℝ) : ℝ := ω (idx k)
  have hX_meas (k : ℕ) : Measurable (X k) := measurable_pi_apply (idx k)
  have hidx_inj : Function.Injective (fun k : ↥(Finset.Icc 1 2) ↦ idx k.1) := by
    intro a b hab
    have ha := Finset.mem_Icc.mp a.2; have hb := Finset.mem_Icc.mp b.2
    ext; dsimp only [idx] at hab
    split_ifs at hab <;> omega
  have hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 2) ↦ X k.1) P := by
    have hpi : iIndepFun (fun i : Fin 2 ↦ fun ω : Fin 2 → ℝ ↦ ω i) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hpi.precomp hidx_inj
  have hX_law (k : ℕ) : HasLaw (X k) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) (idx k)).hasLaw
  have hX_mean (k : ℕ) : ∫ ω, X k ω ∂P = 0 := by
    have hm : ∫ x : ℝ, x ∂(P.map (X k)) = ∫ ω, X k ω ∂P :=
      integral_map (hX_meas k).aemeasurable measurable_id.aestronglyMeasurable
    rw [← hm, (hX_law k).map_eq]
    exact integral_id_gaussianReal
  have hX_var (k : ℕ) : ∫ ω, X k ω ^ 2 ∂P = 1 := by
    rw [integral_sq_eq_of_hasLaw (hX_law k)]
    have hsq := TauCeti.Probability.integral_sq_gaussianReal 0 1
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      NNReal.coe_one] using hsq
  have hX_sak (k : ℕ) : HasSakhanenkoCond (P.map (X k)) (1 / 8) := by
    rw [(hX_law k).map_eq]
    exact hasSakhanenkoCond_gaussianReal (by norm_num) (by norm_num) (by norm_num)
  have hX_gauss (k : ℕ) : HasLaw (X k) (gaussianReal 0 (∫ ω, X k ω ^ 2 ∂P).toNNReal) P := by
    rw [hX_var k, Real.toNNReal_one]; exact hX_law k
  have hX_cram_int (k : ℕ) : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * |X k ω|)) P := by
    refine (integrable_map_measure (g := fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * |x|))
      (by fun_prop) (hX_meas k).aemeasurable).mp ?_
    rw [(hX_law k).map_eq]
    have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (1 / 2)
    have h2 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-(1 / 2))
    refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    dsimp only [Pi.add_apply]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(1 / 2 : ℝ) * x)]
    · rw [abs_of_nonpos hx, show (1 / 2 : ℝ) * -x = -(1 / 2) * x by ring]
      linarith [Real.exp_pos ((1 / 2 : ℝ) * x)]
  have hX_cram_le (k : ℕ) : ∫ ω, Real.exp ((1 / 2 : ℝ) * |X k ω|) ∂P ≤ 6 := by
    have hint_map : Integrable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * |x|)) (gaussianReal 0 1) := by
      rw [← (hX_law k).map_eq]
      exact (integrable_map_measure (by fun_prop) (hX_meas k).aemeasurable).mpr (hX_cram_int k)
    have heq : ∫ ω, Real.exp ((1 / 2 : ℝ) * |X k ω|) ∂P =
        ∫ x : ℝ, Real.exp ((1 / 2 : ℝ) * |x|) ∂(gaussianReal 0 1) := by
      have hg : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * |x|)) (P.map (X k)) := by
        fun_prop
      rw [← (hX_law k).map_eq]
      exact (integral_map (hX_meas k).aemeasurable hg).symm
    have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (1 / 2)
    have h2 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-(1 / 2))
    have hpt (x : ℝ) : Real.exp ((1 / 2 : ℝ) * |x|) ≤
        Real.exp ((1 / 2 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(1 / 2 : ℝ) * x)]
      · rw [abs_of_nonpos hx, show (1 / 2 : ℝ) * -x = -(1 / 2) * x by ring]
        linarith [Real.exp_pos ((1 / 2 : ℝ) * x)]
    have hmono : ∫ x : ℝ, Real.exp ((1 / 2 : ℝ) * |x|) ∂(gaussianReal 0 1) ≤
        ∫ x : ℝ, Real.exp ((1 / 2 : ℝ) * x) + Real.exp (-(1 / 2 : ℝ) * x) ∂(gaussianReal 0 1) :=
      integral_mono hint_map (h1.add h2) hpt
    have hm1 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (1 / 2)
    have hm2 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (-(1 / 2))
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one] at hm1 hm2
    have hexp_le : Real.exp ((1 / 2 : ℝ) ^ 2 / 2) ≤ 3 :=
      (Real.exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ^ 2 / 2 ≤ 1)).trans (by
        linarith [Real.exp_one_lt_d9])
    rw [heq]
    rw [integral_add h1 h2, hm1, hm2] at hmono
    linarith
  have hf_mem : (fun x : ℝ ↦ Real.sqrt x - 1 / 2) ∈ holderHalfBall 1 := by
    simpa using sqrtSubHalf_mem_holderHalfBall (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨c₁, c₂, hc₁, hc₂, hT1⟩ := theorem_T1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨c₃, c₄, hc₃, hc₄, hT3⟩ := theorem_T3 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨c₅, c₆, hc₅, hc₆, hT32⟩ := theorem_T3_2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨c₇, c₈, hc₇, hc₈, hCr⟩ := theorem_cramer_functional_kmt (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨X₁, hX₁m, hX₁i, hX₁l, hX₁map, hX₁t⟩ := hT1 le_rfl (by norm_num) (by norm_num) hX_indep
    (fun k _ ↦ hX_meas k) (fun i _ ↦ by rw [hX_var i]; norm_num)
    (fun i _ ↦ by rw [hX_var i]; norm_num) (fun i _ ↦ hX_sak i) hX_indep (fun k _ ↦ hX_meas k)
    fun k _ ↦ hX_gauss k
  obtain ⟨X₃, hX₃m, hX₃i, hX₃l, hX₃map, hX₃t⟩ := hT3 le_rfl (by norm_num) (by norm_num) hX_indep
    (fun k _ ↦ hX_meas k) (fun i _ ↦ by rw [hX_var i]; norm_num)
    (fun i _ ↦ by rw [hX_var i]; norm_num) (fun i _ ↦ hX_sak i) hX_indep (fun k _ ↦ hX_meas k)
    fun k _ ↦ hX_gauss k
  obtain ⟨X₃₂, hX₃₂m, hX₃₂i, hX₃₂l, hX₃₂map, hX₃₂t⟩ := hT32 le_rfl (by norm_num) le_rfl hX_indep
    (fun k _ ↦ hX_meas k) (fun i _ ↦ by rw [hX_var i]; norm_num)
    (fun i _ ↦ by rw [hX_var i]; norm_num) (fun i _ ↦ hX_sak i) hX_indep (fun k _ ↦ hX_meas k)
    fun k _ ↦ hX_gauss k
  obtain ⟨X₄, hX₄m, hX₄i, hX₄l, hX₄map, hX₄t⟩ := hCr le_rfl hX_indep (fun k _ ↦ hX_meas k)
    (fun i _ ↦ hX_mean i) (fun i _ ↦ by rw [hX_var i]; norm_num)
    (fun i _ ↦ by rw [hX_var i]; norm_num) (fun i _ ↦ hX_cram_int i) (fun i _ ↦ hX_cram_le i)
    hX_indep (fun k _ ↦ hX_meas k) fun k _ ↦ hX_gauss k
  exact ⟨P, X, X, inferInstance, fun k _ ↦ hX_meas k, hX_indep, fun i _ ↦ hX_mean i,
    fun i _ ↦ by rw [hX_var i]; norm_num, fun i _ ↦ by rw [hX_var i]; norm_num,
    fun i _ ↦ hX_sak i, fun i _ ↦ hX_cram_int i, fun i _ ↦ hX_cram_le i,
    fun k _ ↦ hX_meas k, hX_indep, fun k _ ↦ hX_gauss k, hf_mem,
    c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈,
    hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hc₇, hc₈,
    ⟨X₁, hX₁m, hX₁i, hX₁l, hX₁map, fun {x} ↦ hX₁t hf_mem⟩,
    ⟨X₃, hX₃m, hX₃i, hX₃l, hX₃map, fun {t} ht ↦ hX₃t hf_mem ht⟩,
    ⟨X₃₂, hX₃₂m, hX₃₂i, hX₃₂l, hX₃₂map, fun {t} ht ↦ hX₃₂t hf_mem ht⟩,
    ⟨X₄, hX₄m, hX₄i, hX₄l, hX₄map, fun {x} ↦ hX₄t hf_mem⟩⟩

end NonVacuity

end Papers.arxiv_2412_15043
