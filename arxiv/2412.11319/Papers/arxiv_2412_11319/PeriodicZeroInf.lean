module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_11319.PeriodicZeroMatrix

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Ultimately Periodic Shifts with Infinitely Many Zeros: Trichotomy

This module formalizes the infinitely-many-zeros branch of Theorem 6.5 and
Remark 6.6 from Section 6 of Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`), building on the
`2 × 2` transition-matrix machinery in `PeriodicZeroMatrix`.

Classifying `M = periodStepMat a b u (t + 2) l` via Cayley–Hamilton `M ^ 2 = τ • M - δ • 1` yields
the full trichotomy:
1. `realSeqRatioSet f` is finite, with `projRatioSeq f` eventually periodic of period `l` at
   preperiod `t + l`, or of period `r * l` (`r ∈ {1, 2, 3, 4, 6}`) at preperiod `t`, or `f`
   eventually zero from `t + 2 * l` (when `M` is nilpotent, `det M = tr M = 0`);
2. `accPtSetOnePoint (realSeqRatioSet f)` and `keplerSet f` are finite of cardinality `≤ l`;
3. `realSeqRatioSet f` is dense in `ℝ` and `keplerSet f = Set.univ`.

## Main declarations

* `periodic_exists_zero_trichotomy`: complete trichotomy and Kepler-set classification when `u` is
  ultimately periodic and takes the value `0` at some index `≥ m`.
* `nilpotentPeriodZeroSeq`, `counterexample_periodic_exists_zero_nilpotent`: nilpotent sharpness
  counterexample (`a = -2`, `b = 4`, period `3`, `t = 1`) where `f(n) = 0` for all `n ≥ t + 2 * l`
  and `projRatioSeq f` fails periodicity at `t + l` (period `l`) and `t` (periods `r * l`,
  `r ∈ {1, 2, 3, 4, 6}`).

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, lines 495–600; infinitely-many-zeros
  branch, lines 537–600) and Remark 6.6 (lines 602–604).

## Formalization notes

In the nilpotent `det M = tr M = 0` subcase of Theorem 6.5, `f(n) = 0` for
all `n ≥ t + 2 * l` (where the real ratio `f(n + 1) / f(n)` is undefined), and `projRatioSeq f`
need not be periodic of period `l` from `t + l` or period `r * l` (`r ∈ {1, 2, 3, 4, 6}`) from
`t`, as witnessed by `nilpotentPeriodZeroSeq` and `counterexample_periodic_exists_zero_nilpotent`
(see `Papers/arxiv_2412_11319/README.md`, `## Formalization Notes`).
-/

public section

open scoped OnePoint Topology Matrix

namespace Papers.arxiv_2412_11319

/-! ### 4. Complete trichotomy for the infinitely-many-zeros branch -/

private lemma periodic_exists_zero_elliptic {a b : ℤ} {u : ℕ → Fin 2} {m l t : ℕ} (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) (ht : m - 2 ≤ t) (hu₀ : u (t + 2) = 0)
    (hΔ : (periodStepMat a b u (t + 2) l 0 0 + periodStepMat a b u (t + 2) l 1 1) ^ 2 <
      4 * (periodStepMat a b u (t + 2) l 0 0 * periodStepMat a b u (t + 2) l 1 1 -
        periodStepMat a b u (t + 2) l 0 1 * periodStepMat a b u (t + 2) l 1 0)) :
    let f := metaFib a b u
    (∃ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∀ n ≥ t, projRatioSeq f (n + r * l) = projRatioSeq f n) ∨
    (Dense (realSeqRatioSet f) ∧ keplerSet f = Set.univ) := by
  intro f
  set M := periodStepMat a b u (t + 2) l
  set τ : ℤ := M 0 0 + M 1 1
  set δ : ℤ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  have hδ_pos : 0 < δ := by nlinarith [sq_nonneg τ]
  set v₀ : Fin 2 → ℤ := ![f (t + 1), f t]
  by_cases hv0 : v₀ = 0
  · left
    refine ⟨1, by decide, ?_⟩
    have hf_zero : ∀ n ≥ t, f n = 0 := fun n hn ↦ by
      set j := (n - t) / l
      set i := (n - t) % l
      have hdecomp : n = t + j * l + i := by
        have hdm : l * j + i = n - t := Nat.div_add_mod (n - t) l
        have hmul : j * l = l * j := Nat.mul_comm j l
        omega
      have hpair := metaFib_pair_period_mod a b hper ht hu₀ j i
      have h1 := congr_fun hpair 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      dsimp only [f]
      rw [hdecomp, h1]
      change (periodPairMat a b u (t + 2) i *ᵥ (M ^ j *ᵥ v₀)) 1 = 0
      simp [hv0]
    intro n hn
    have h0 := (finite_realSeqRatioSet_of_eventually_zero hf_zero).2.2
    rw [h0 (n + 1 * l) (by omega), h0 n hn]
  · set r : ℝ := Real.sqrt (δ : ℝ)
    have hδ_r : (0 : ℝ) < (δ : ℝ) := Int.cast_pos.mpr hδ_pos
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ_r
    have hr2 : r ^ 2 = (δ : ℝ) := Real.sq_sqrt hδ_r.le
    set θ : ℝ := Real.arccos ((τ : ℝ) / (2 * r))
    have harg_lt : |(τ : ℝ) / (2 * r)| < 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_lt_one (by positivity)]
      have hsq : (τ : ℝ) ^ 2 < (2 * r) ^ 2 := by
        rw [mul_pow, hr2]
        have : ((τ ^ 2 : ℤ) : ℝ) < ((4 * δ : ℤ) : ℝ) := Int.cast_lt.mpr hΔ
        push_cast at this; linarith
      have hsq' : |(τ : ℝ)| ^ 2 < (2 * r) ^ 2 := by simpa [sq_abs] using hsq
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq'
    have hcos : Real.cos θ = (τ : ℝ) / (2 * r) :=
      Real.cos_arccos (neg_le_of_abs_le harg_lt.le) (le_of_abs_le harg_lt.le)
    have hsin_pos : 0 < Real.sin θ := by
      have hsq : 0 < 1 - ((τ : ℝ) / (2 * r)) ^ 2 := by
        have hlt1 : |(τ : ℝ) / (2 * r)| ^ 2 < 1 := by
          nlinarith [abs_nonneg ((τ : ℝ) / (2 * r)), harg_lt]
        rw [sq_abs] at hlt1
        linarith
      rw [Real.sin_arccos]
      exact Real.sqrt_pos.mpr hsq
    by_cases hirr : Irrational (θ / Real.pi)
    · right
      set MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (Int.cast : ℤ → ℝ)
      set vR : Fin 2 → ℝ := fun k ↦ (v₀ k : ℝ)
      have hτR : MR 0 0 + MR 1 1 = (τ : ℝ) := by simp [MR, τ]
      have hδR : MR 0 0 * MR 1 1 - MR 0 1 * MR 1 0 = (δ : ℝ) := by simp [MR, δ]
      set w : Fin 2 → ℝ := (1 / (r * Real.sin θ)) • ((MR - ((τ : ℝ) / 2) • 1) *ᵥ vR)
      have hvR_ne : vR ≠ 0 := fun h ↦ hv0 (funext fun k ↦ Int.cast_eq_zero.mp (congr_fun h k))
      have hdet_ne : vR 0 * w 1 - vR 1 * w 0 ≠ 0 := by
        intro hdet0
        have hrsin_ne : r * Real.sin θ ≠ 0 := mul_ne_zero hr_pos.ne' hsin_pos.ne'
        set uR : Fin 2 → ℝ := MR *ᵥ vR
        have hcross : vR 0 * uR 1 = vR 1 * uR 0 := by
          have hw0 : w 0 = (uR 0 - ((τ : ℝ) / 2) * vR 0) / (r * Real.sin θ) := by
            simp [w, uR, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, div_eq_inv_mul]
          have hw1 : w 1 = (uR 1 - ((τ : ℝ) / 2) * vR 1) / (r * Real.sin θ) := by
            simp [w, uR, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, div_eq_inv_mul]
          rw [hw0, hw1] at hdet0
          field_simp [hrsin_ne] at hdet0
          linarith
        have heig : ∃ μ : ℝ, uR = μ • vR := by
          by_cases h0 : vR 0 = 0
          · have h1 : vR 1 ≠ 0 := fun h1 ↦ hvR_ne (funext fun k ↦ by fin_cases k <;> assumption)
            refine ⟨uR 1 / vR 1, funext fun k ↦ ?_⟩
            fin_cases k
            · have hu0 : uR 0 = 0 := by
                rw [h0, zero_mul] at hcross
                exact (mul_eq_zero.mp hcross.symm).resolve_left h1
              simp [h0, hu0]
            · simp [div_mul_cancel₀ _ h1]
          · refine ⟨uR 0 / vR 0, funext fun k ↦ ?_⟩
            fin_cases k
            · simp [div_mul_cancel₀ _ h0]
            · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
              field_simp [h0]
              linarith [hcross]
        obtain ⟨μ, hμ⟩ := heig
        have hch := mat2_cayley_hamilton MR
        rw [hτR, hδR] at hch
        have hsq : MR ^ 2 *ᵥ vR = (μ ^ 2) • vR := by
          rw [sq, ← Matrix.mulVec_mulVec, show MR *ᵥ vR = uR from rfl, hμ, Matrix.mulVec_smul,
            show MR *ᵥ vR = uR from rfl, hμ, smul_smul, sq]
        have hch_v : (μ ^ 2 - (τ : ℝ) * μ + (δ : ℝ)) • vR = 0 := by
          have := congr_arg (fun A ↦ A *ᵥ vR) hch
          rw [hsq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            show MR *ᵥ vR = uR from rfl, hμ, smul_smul] at this
          ext k
          have hk := congr_fun this k
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          linarith
        have hquad : μ ^ 2 - (τ : ℝ) * μ + (δ : ℝ) = 0 := by
          by_contra hq
          apply hvR_ne
          ext k
          have hk := congr_fun hch_v k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hk
          exact hk.resolve_left hq
        have hΔr : (τ : ℝ) ^ 2 < 4 * (δ : ℝ) := by
          have : ((τ ^ 2 : ℤ) : ℝ) < ((4 * δ : ℤ) : ℝ) := Int.cast_lt.mpr hΔ
          push_cast at this; linarith
        nlinarith [sq_nonneg (2 * μ - (τ : ℝ))]
      let z₁ : ℂ := ⟨vR 0, -w 0⟩
      let z₀ : ℂ := ⟨vR 1, -w 1⟩
      have hz₁_ne : z₁ ≠ 0 := fun h ↦ hdet_ne (by
        have hre : vR 0 = 0 := by simpa [z₁] using congr_arg Complex.re h
        have him : w 0 = 0 := by simpa [z₁] using congr_arg Complex.im h
        rw [hre, him]; ring)
      have hz₀_ne : z₀ ≠ 0 := fun h ↦ hdet_ne (by
        have hre : vR 1 = 0 := by simpa [z₀] using congr_arg Complex.re h
        have him : w 1 = 0 := by simpa [z₀] using congr_arg Complex.im h
        rw [hre, him]; ring)
      set A₁ : ℝ := ‖z₁‖
      set φ₁ : ℝ := z₁.arg
      set A₀ : ℝ := ‖z₀‖
      set φ₀ : ℝ := z₀.arg
      have hA₁_ne : A₁ ≠ 0 := norm_ne_zero_iff.mpr hz₁_ne
      have hA₀_ne : A₀ ≠ 0 := norm_ne_zero_iff.mpr hz₀_ne
      obtain ⟨hA₁c, hA₁s⟩ := complex_polar_re_im z₁
      obtain ⟨hA₀c, hA₀s⟩ := complex_polar_re_im z₀
      have hsin_diff : Real.sin (φ₁ - φ₀) ≠ 0 := by
        intro h0
        apply hdet_ne
        have hprod : A₁ * A₀ * Real.sin (φ₁ - φ₀) = vR 0 * w 1 - vR 1 * w 0 := by
          rw [Real.sin_sub]
          have hc1 : A₁ * Real.cos φ₁ = vR 0 := hA₁c
          have hs1 : A₁ * Real.sin φ₁ = -w 0 := hA₁s
          have hc0 : A₀ * Real.cos φ₀ = vR 1 := hA₀c
          have hs0 : A₀ * Real.sin φ₀ = -w 1 := hA₀s
          linear_combination (A₀ * Real.cos φ₀) * hs1 - (A₁ * Real.cos φ₁) * hs0 +
            (-w 0) * hc0 - (-w 1) * hc1
        rw [h0, mul_zero] at hprod
        exact hprod.symm
      have hpow_trig : ∀ j : ℕ,
          (f (t + j * l + 1) : ℝ) = A₁ * r ^ j * Real.cos ((j : ℝ) * θ + φ₁) ∧
          (f (t + j * l) : ℝ) = A₀ * r ^ j * Real.cos ((j : ℝ) * θ + φ₀) := by
        intro j
        have hpair := metaFib_pair_period_pow a b hper ht hu₀ j
        have hcast : ∀ q : Fin 2, ((![f (t + j * l + 1), f (t + j * l)] q : ℤ) : ℝ) =
            (MR ^ j *ᵥ vR) q := fun q ↦ by
          rw [hpair]
          have := congr_fun (mat_map_cast_mulVec (M ^ j) v₀) q
          rwa [mat_map_cast_pow] at this
        have hMpow := mat2_elliptic_pow MR hτR hδR hr_pos hr2 hcos hsin_pos.ne' j
        have hv_pow : MR ^ j *ᵥ vR =
            r ^ j • (Real.cos ((j : ℝ) * θ) • vR + Real.sin ((j : ℝ) * θ) • w) := by
          rw [hMpow, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, show (Real.sin ((j : ℝ) * θ) / (r * Real.sin θ)) •
              ((MR - ((τ : ℝ) / 2) • 1) *ᵥ vR) = Real.sin ((j : ℝ) * θ) • w by
              simp only [w, smul_smul, div_eq_mul_inv, one_mul]]
        have hc1 : A₁ * Real.cos φ₁ = vR 0 := hA₁c
        have hs1 : A₁ * Real.sin φ₁ = -w 0 := hA₁s
        have hc0 : A₀ * Real.cos φ₀ = vR 1 := hA₀c
        have hs0 : A₀ * Real.sin φ₀ = -w 1 := hA₀s
        constructor
        · have h0' := hcast 0
          simp only [Matrix.cons_val_zero] at h0'
          rw [h0', hv_pow, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.cos_add]
          linear_combination -r ^ j * Real.cos ((j : ℝ) * θ) * hc1 +
            r ^ j * Real.sin ((j : ℝ) * θ) * hs1
        · have h1' := hcast 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1'
          rw [h1', hv_pow, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.cos_add]
          linear_combination -r ^ j * Real.cos ((j : ℝ) * θ) * hc0 +
            r ^ j * Real.sin ((j : ℝ) * θ) * hs0
      have hdense : Dense (realSeqRatioSet f) :=
        dense_real_of_trig_ratio_perturb (R := A₁ / A₀) (φ₀ := φ₁) (φ₁ := φ₀)
          (div_ne_zero hA₁_ne hA₀_ne) hirr hsin_diff
          (e₀ := fun _ ↦ 0) (e₁ := fun _ ↦ 0) tendsto_const_nhds tendsto_const_nhds
          fun j hden ↦ by
            simp only [add_zero] at hden ⊢
            have hfj := (hpow_trig j).2
            have hfj1 := (hpow_trig j).1
            have hne : f (t + j * l) ≠ 0 := fun h0 ↦ by
              have : (f (t + j * l) : ℝ) = 0 := by exact_mod_cast h0
              rw [hfj] at this
              exact mul_ne_zero (mul_ne_zero hA₀_ne (pow_ne_zero j hr_pos.ne')) hden this
            refine ⟨t + j * l, hne, ?_⟩
            rw [hfj1, hfj]
            field_simp [hA₀_ne, pow_ne_zero j hr_pos.ne', hden]
      exact ⟨hdense, keplerSet_eq_univ_of_dense hdense⟩
    · left
      have hrat : ∃ q : ℚ, θ / Real.pi = (q : ℝ) := by
        rw [Irrational, Set.mem_range, not_not] at hirr
        obtain ⟨q, hq⟩ := hirr
        exact ⟨q, hq.symm⟩
      have hch : M ^ 2 = τ • M - δ • (1 : Matrix (Fin 2) (Fin 2) ℤ) := mat2_cayley_hamilton M
      have hM3 : M ^ 3 = (τ ^ 2 - δ) • M - (τ * δ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [pow_succ, hch, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← sq, hch]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hM4 : M ^ 4 = (τ * (τ ^ 2 - 2 * δ)) • M -
          (δ * (τ ^ 2 - δ)) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [pow_succ, hM3, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← sq, hch]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hfrom_pow : ∀ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∀ c : ℤ, c ≠ 0 →
          M ^ r = c • (1 : Matrix (Fin 2) (Fin 2) ℤ) →
          ∃ r' ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
            ∀ n ≥ t, projRatioSeq f (n + r' * l) = projRatioSeq f n := by
        intro r hr c hc hMr
        refine ⟨r, hr, by
          simpa only [zero_mul, add_zero] using projRatioSeq_periodic_of_real_step (a := a) (b := b)
            hl hper ht hu₀ (r := r) (N_j := 0) (c := (c : ℝ)) (Int.cast_ne_zero.mpr hc) fun j _ ↦ by
              have hMrR : (M.map (Int.cast : ℤ → ℝ)) ^ r =
                  (c : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
                rw [← mat_map_cast_pow, hMr]
                ext a b
                fin_cases a <;> fin_cases b <;>
                  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
                  simp
              rw [pow_add, hMrR, Matrix.mul_smul, mul_one, Matrix.smul_mulVec]⟩
      rcases quadratic_trace_sq_cases_of_rat_angle hδ_pos hΔ hrat with
        h0 | h1 | h2 | h3
      · refine hfrom_pow 2 (by decide) (-δ) (by omega) ?_
        rw [hch, h0, zero_smul, zero_sub, neg_smul]
      · have hτ_ne : τ ≠ 0 := fun h ↦ by rw [h] at h1; linarith
        refine hfrom_pow 3 (by decide) (-(τ * δ))
          (neg_ne_zero.mpr (mul_ne_zero hτ_ne hδ_pos.ne')) ?_
        rw [hM3, h1, sub_self, zero_smul, zero_sub, neg_smul]
      · refine hfrom_pow 4 (by decide) (-(δ ^ 2)) (neg_ne_zero.mpr (pow_ne_zero 2 hδ_pos.ne')) ?_
        rw [hM4, h2]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · refine hfrom_pow 6 (by decide) (-(δ ^ 3)) (neg_ne_zero.mpr (pow_ne_zero 3 hδ_pos.ne')) ?_
        have hM4' : M ^ 4 = (τ * δ) • M - (2 * δ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [hM4, h3]
          ext a b
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hM5 : M ^ 5 = (δ ^ 2) • M - (τ * δ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [pow_succ, hM4', sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← sq, hch]
          ext a b
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          linear_combination δ * M a b * h3
        rw [pow_succ, hM5, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← sq, hch]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring

/-- Trichotomy and Kepler-set classification for an ultimately periodic binary shift sequence `u`
of period `l > 0` and preperiod `m` that takes `0` at some index `≥ m` (so `0` occurs infinitely
often): for any `a, b : ℤ`, the sequence `f = metaFib a b u` falls into one of three regimes (with
`t = periodPreperiod u m`):
1. `realSeqRatioSet f` and `seqRatioSet f` are finite, with `keplerSet f` finite of size `≤ 6 * l`,
   and either `projRatioSeq f` is eventually periodic of period `l` from `t + l`, or eventually
   periodic of period `r * l` (`r ∈ {1, 2, 3, 4, 6}`) from `t`, or `f` is eventually zero from
   `t + 2 * l`;
2. `accPtSetOnePoint (realSeqRatioSet f)` and `keplerSet f` are finite of cardinality `≤ l`;
3. `realSeqRatioSet f` is dense in `ℝ` and `keplerSet f = Set.univ`. -/
theorem periodic_exists_zero_trichotomy (a b : ℤ) (u : ℕ → Fin 2) (m l : ℕ) (hl : 0 < l)
    (hper : ∀ n ≥ m, u (n + l) = u n) (hz : ∃ k ≥ m, u k = 0) :
    ((realSeqRatioSet (metaFib a b u)).Finite ∧ (seqRatioSet (metaFib a b u)).Finite ∧
      ((∀ n ≥ periodPreperiod u m + l,
          projRatioSeq (metaFib a b u) (n + l) = projRatioSeq (metaFib a b u) n) ∨
        (∃ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∀ n ≥ periodPreperiod u m,
          projRatioSeq (metaFib a b u) (n + r * l) = projRatioSeq (metaFib a b u) n) ∨
        (∀ n ≥ periodPreperiod u m + 2 * l, metaFib a b u n = 0)) ∧
      (keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ 6 * l) ∨
    ((accPtSetOnePoint (realSeqRatioSet (metaFib a b u))).Finite ∧
      (accPtSetOnePoint (realSeqRatioSet (metaFib a b u))).ncard ≤ l ∧
      (keplerSet (metaFib a b u)).Finite ∧ (keplerSet (metaFib a b u)).ncard ≤ l) ∨
    (Dense (realSeqRatioSet (metaFib a b u)) ∧ keplerSet (metaFib a b u) = Set.univ) := by
  set f := metaFib a b u
  set t := periodPreperiod u m
  obtain ⟨ht_ge, hu₀, _⟩ := periodPreperiod_spec_of_exists_zero hl hper hz
  set M := periodStepMat a b u (t + 2) l
  set τ : ℤ := M 0 0 + M 1 1
  set δ : ℤ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  set v₀ : Fin 2 → ℤ := ![f (t + 1), f t]
  have hch : M ^ 2 = τ • M - δ • (1 : Matrix (Fin 2) (Fin 2) ℤ) := mat2_cayley_hamilton M
  have mk_per_r : ∀ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      (∀ n ≥ t, projRatioSeq f (n + r * l) = projRatioSeq f n) →
      (realSeqRatioSet f).Finite ∧ (seqRatioSet f).Finite ∧
        ((∀ n ≥ t + l, projRatioSeq f (n + l) = projRatioSeq f n) ∨
          (∃ r' ∈ ({1, 2, 3, 4, 6} : Finset ℕ), ∀ n ≥ t,
            projRatioSeq f (n + r' * l) = projRatioSeq f n) ∨
          (∀ n ≥ t + 2 * l, f n = 0)) ∧
        (keplerSet f).Finite ∧ (keplerSet f).ncard ≤ 6 * l := by
    intro r hr hpr
    have hr_pos : 0 < r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    have hr_le : r ≤ 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    have hfin := finite_realSeqRatioSet_of_eventually_periodic (Nat.mul_pos hr_pos hl) hpr
    have hk := keplerSet_ncard_le_of_eventually_periodic (Nat.mul_pos hr_pos hl) hpr
    exact ⟨hfin.1, hfin.2, Or.inr (Or.inl ⟨r, hr, hpr⟩), hk.1,
      hk.2.trans (Nat.mul_le_mul_right l hr_le)⟩
  by_cases hδ : δ = 0
  · left
    by_cases hτ : τ = 0
    · have hM2 : M ^ 2 = 0 := by rw [hch, hτ, hδ]; simp
      have hzero : ∀ n ≥ t + 2 * l, f n = 0 := fun n hn ↦ by
        set j := (n - t) / l
        set i := (n - t) % l
        have hdecomp : n = t + j * l + i := by
          have hdm : l * j + i = n - t := Nat.div_add_mod (n - t) l
          have hmul : j * l = l * j := Nat.mul_comm j l
          omega
        have hj2 : 2 ≤ j := (Nat.le_div_iff_mul_le hl).mpr (by omega)
        have hMj : M ^ j = 0 := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hj2
          rw [hq, pow_add, hM2, zero_mul]
        have hpair := metaFib_pair_period_mod a b hper ht_ge hu₀ j i
        have h1 := congr_fun hpair 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        dsimp only [f]
        rw [hdecomp, h1]
        change (periodPairMat a b u (t + 2) i *ᵥ (M ^ j *ᵥ v₀)) 1 = 0
        rw [hMj]; simp
      have hfin := finite_realSeqRatioSet_of_eventually_zero hzero
      have hk := keplerSet_ncard_le_of_eventually_periodic (N := t + 2 * l) (p := 1) one_pos
        fun n hn ↦ by rw [hfin.2.2 (n + 1) (by omega), hfin.2.2 n hn]
      exact ⟨hfin.1, hfin.2.1, Or.inr (Or.inr hzero), hk.1, by omega⟩
    · have hM2 : M ^ 2 = τ • M := by rw [hch, hδ]; simp
      have hpr := projRatioSeq_periodic_of_real_step hl hper ht_ge hu₀ (r := 1) (N_j := 1)
        (c := (τ : ℝ)) (Int.cast_ne_zero.mpr hτ) fun j hj ↦ by
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hj
          have hM2R : (M.map (Int.cast : ℤ → ℝ)) ^ 2 = (τ : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
            rw [← mat_map_cast_pow, hM2]
            ext a b
            simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
          rw [hq, show 1 + q + 1 = q + 2 by omega, pow_add, hM2R, Matrix.mul_smul,
            ← pow_succ, show q + 1 = 1 + q by omega, Matrix.smul_mulVec]
      have hpr' : ∀ n ≥ t + l, projRatioSeq f (n + l) = projRatioSeq f n := fun n hn ↦ by
        simpa [one_mul] using hpr n (by simpa [one_mul] using hn)
      have hfin := finite_realSeqRatioSet_of_eventually_periodic hl hpr'
      have hk := keplerSet_ncard_le_of_eventually_periodic hl hpr'
      exact ⟨hfin.1, hfin.2, Or.inl hpr', hk.1, by omega⟩
  · rcases lt_trichotomy (τ ^ 2) (4 * δ) with hΔ | hΔ | hΔ
    · rcases periodic_exists_zero_elliptic hl hper ht_ge hu₀ hΔ with ⟨r, hr, hpr⟩ | hdense
      · exact Or.inl (mk_per_r r hr hpr)
      · exact Or.inr (Or.inr hdense)
    · set MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (Int.cast : ℤ → ℝ)
      set vR : Fin 2 → ℝ := fun k ↦ (v₀ k : ℝ)
      set lam : ℝ := (τ : ℝ) / 2
      have hτ_ne : τ ≠ 0 := fun h ↦ hδ (by rw [h] at hΔ; omega)
      have hlam_ne : lam ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hτ_ne) two_ne_zero
      have hnil : (MR - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 0 := by
        have hchR := mat2_cayley_hamilton MR
        have hτR : MR 0 0 + MR 1 1 = (τ : ℝ) := by simp [MR, τ]
        have hδR : MR 0 0 * MR 1 1 - MR 0 1 * MR 1 0 = (δ : ℝ) := by simp [MR, δ]
        have hΔR : (τ : ℝ) ^ 2 = 4 * (δ : ℝ) := by exact_mod_cast hΔ
        rw [sq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
          ← sq, hchR, hτR, hδR]
        ext a b; fin_cases a <;> fin_cases b <;> simp [lam] <;> nlinarith [hΔR]
      set w : Fin 2 → ℝ := MR *ᵥ vR - lam • vR
      have hMw : MR *ᵥ w = lam • w := by
        have h0 : (MR - lam • 1) *ᵥ ((MR - lam • 1) *ᵥ vR) = 0 := by
          rw [Matrix.mulVec_mulVec, ← sq, hnil, Matrix.zero_mulVec]
        have hw_eq : (MR - lam • 1) *ᵥ vR = w := by
          simp [w, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hw_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
        exact h0
      have hpow_par : ∀ j : ℕ, MR ^ j *ᵥ vR = lam ^ j • (vR + ((j : ℝ) / lam) • w) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.mulVec_add,
            Matrix.mulVec_smul, hMw, show MR *ᵥ vR = lam • vR + w by simp [w], pow_succ]
          ext k
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          push_cast
          field_simp [hlam_ne]
          ring
      by_cases hw : w = 0
      · left
        refine mk_per_r 1 (by decide) (by
          simpa only [zero_mul, add_zero] using projRatioSeq_periodic_of_real_step (a := a) (b := b)
            hl hper ht_ge hu₀ (r := 1) (N_j := 0) (c := lam) hlam_ne fun j _ ↦ by
              change MR ^ (j + 1) *ᵥ vR = lam • (MR ^ j *ᵥ vR)
              rw [hpow_par (j + 1), hpow_par j]
              simp only [hw, smul_zero, add_zero, pow_succ', mul_smul])
      · right; left
        refine accPt_and_kepler_le_of_tendsto_mod (t := t) hl fun i ↦ ?_
        set Ai : Matrix (Fin 2) (Fin 2) ℝ :=
          (periodPairMat a b u (t + 2) i.1).map (Int.cast : ℤ → ℝ)
        set u0 : Fin 2 → ℝ := Ai *ᵥ vR
        set u1 : Fin 2 → ℝ := Ai *ᵥ ((1 / lam) • w)
        have hdecomp : ∀ j : ℕ,
            (f (t + j * l + i.1 + 1) : ℝ) = lam ^ j * (u0 0 + (j : ℝ) * u1 0) ∧
            (f (t + j * l + i.1) : ℝ) = lam ^ j * (u0 1 + (j : ℝ) * u1 1) := fun j ↦ by
          have hpair := metaFib_pair_period_mod a b hper ht_ge hu₀ j i.1
          have hcast : ∀ q : Fin 2,
              ((![f (t + j * l + i.1 + 1), f (t + j * l + i.1)] q : ℤ) : ℝ) =
                (Ai *ᵥ (MR ^ j *ᵥ vR)) q := fun q ↦ by
            rw [hpair]
            have := congr_fun
              (mat_map_cast_mulVec (periodPairMat a b u (t + 2) i.1) (M ^ j *ᵥ v₀)) q
            rwa [mat_map_cast_mulVec, mat_map_cast_pow] at this
          have hvec : Ai *ᵥ (MR ^ j *ᵥ vR) = lam ^ j • (u0 + (j : ℝ) • u1) := by
            rw [hpow_par j, Matrix.mulVec_smul, Matrix.mulVec_add,
              show ((j : ℝ) / lam) • w = (j : ℝ) • ((1 / lam) • w) by
                rw [smul_smul, div_eq_mul_inv, one_div],
              Matrix.mulVec_smul]
          constructor
          · simpa [hvec] using hcast 0
          · simpa [hvec] using hcast 1
        by_cases hu1 : u1 = 0
        · exact tendsto_mod_of_geometric hlam_ne (u := u0)
            (fun j ↦ by rw [(hdecomp j).2, hu1]; simp)
            (fun j ↦ by rw [(hdecomp j).1, hu1]; simp)
        · have hL : u1 0 ≠ 0 ∨ u1 1 ≠ 0 := by
            by_contra h
            push Not at h
            exact hu1 (funext fun k ↦ by fin_cases k <;> [exact h.1; exact h.2])
          refine tendsto_mod_of_scaled hL
            (scale := fun j ↦ ((j : ℝ) + 1) * lam ^ j)
            (num := fun j ↦ (u0 0 - u1 0) / ((j : ℝ) + 1) + u1 0)
            (den := fun j ↦ (u0 1 - u1 1) / ((j : ℝ) + 1) + u1 1)
            (fun j ↦ mul_ne_zero (by positivity) (pow_ne_zero j hlam_ne))
            (fun j ↦ by
              rw [(hdecomp j).1]
              have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
              have h2 : lam ^ j ≠ 0 := pow_ne_zero j hlam_ne
              field_simp [h1, h2]; ring)
            (fun j ↦ by
              rw [(hdecomp j).2]
              have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
              have h2 : lam ^ j ≠ 0 := pow_ne_zero j hlam_ne
              field_simp [h1, h2]; ring)
            ?_ ?_
          · have hinv : Filter.Tendsto (fun j : ℕ ↦ (u0 0 - u1 0) / ((j : ℝ) + 1))
                Filter.atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using hinv.add tendsto_const_nhds
          · have hinv : Filter.Tendsto (fun j : ℕ ↦ (u0 1 - u1 1) / ((j : ℝ) + 1))
                Filter.atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using hinv.add tendsto_const_nhds
    · by_cases hτ : τ = 0
      · left
        have hM2 : M ^ 2 = (-δ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [hch, hτ, zero_smul, zero_sub, neg_smul]
        refine mk_per_r 2 (by decide) (by
          simpa only [zero_mul, add_zero] using projRatioSeq_periodic_of_real_step (a := a) (b := b)
            hl hper ht_ge hu₀ (r := 2) (N_j := 0) (c := ((-δ : ℤ) : ℝ))
            (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hδ)) fun j _ ↦ by
              have hM2R : (M.map (Int.cast : ℤ → ℝ)) ^ 2 =
                  ((-δ : ℤ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
                rw [← mat_map_cast_pow, hM2]
                ext a b
                fin_cases a <;> fin_cases b <;>
                  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
                  simp
              rw [pow_add, hM2R, Matrix.mul_smul, mul_one, Matrix.smul_mulVec])
      · set MR : Matrix (Fin 2) (Fin 2) ℝ := M.map (Int.cast : ℤ → ℝ)
        set vR : Fin 2 → ℝ := fun k ↦ (v₀ k : ℝ)
        set D : ℝ := Real.sqrt ((τ : ℝ) ^ 2 - 4 * (δ : ℝ))
        have hΔR : (0 : ℝ) < (τ : ℝ) ^ 2 - 4 * (δ : ℝ) := by
          have : ((4 * δ : ℤ) : ℝ) < ((τ ^ 2 : ℤ) : ℝ) := Int.cast_lt.mpr hΔ
          push_cast at this; linarith
        have hD_pos : 0 < D := Real.sqrt_pos.mpr hΔR
        have hD2 : D ^ 2 = (τ : ℝ) ^ 2 - 4 * (δ : ℝ) := Real.sq_sqrt hΔR.le
        set lam₁ : ℝ := if 0 < τ then ((τ : ℝ) + D) / 2 else ((τ : ℝ) - D) / 2
        set lam₂ : ℝ := if 0 < τ then ((τ : ℝ) - D) / 2 else ((τ : ℝ) + D) / 2
        have hsum : lam₁ + lam₂ = (τ : ℝ) := by
          dsimp only [lam₁, lam₂]; split_ifs <;> ring
        have hprod : lam₁ * lam₂ = (δ : ℝ) := by
          dsimp only [lam₁, lam₂]; split_ifs <;> linear_combination -(1 / 4 : ℝ) * hD2
        have hdiff_ne : lam₁ - lam₂ ≠ 0 := by
          dsimp only [lam₁, lam₂]; split_ifs <;> linarith [hD_pos]
        have hlam₁_ne : lam₁ ≠ 0 := fun h ↦ hδ (Int.cast_eq_zero.mp (by rw [← hprod, h, zero_mul]))
        have hlam₂_ne : lam₂ ≠ 0 := fun h ↦ hδ (Int.cast_eq_zero.mp (by rw [← hprod, h, mul_zero]))
        have habs_lt : |lam₂| < |lam₁| := by
          have hsq : lam₂ ^ 2 < lam₁ ^ 2 := by
            dsimp only [lam₁, lam₂]
            split_ifs with hpos
            · have hτp : (0 : ℝ) < (τ : ℝ) := Int.cast_pos.mpr hpos
              nlinarith [hD_pos, hτp]
            · have hτn : (τ : ℝ) < 0 := Int.cast_lt_zero.mpr (by omega)
              nlinarith [hD_pos, hτn]
          have hsq' : |lam₂| ^ 2 < |lam₁| ^ 2 := by simpa [sq_abs] using hsq
          exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg lam₁) hsq'
        have hfac : (MR - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            (MR - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
          have hchR := mat2_cayley_hamilton MR
          have hτR : MR 0 0 + MR 1 1 = (τ : ℝ) := by simp [MR, τ]
          have hδR : MR 0 0 * MR 1 1 - MR 0 1 * MR 1 0 = (δ : ℝ) := by simp [MR, δ]
          rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            ← sq, hchR, hτR, hδR, ← hsum, ← hprod]
          ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
        have hfac' : (MR - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            (MR - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
          have hchR := mat2_cayley_hamilton MR
          have hτR : MR 0 0 + MR 1 1 = (τ : ℝ) := by simp [MR, τ]
          have hδR : MR 0 0 * MR 1 1 - MR 0 1 * MR 1 0 = (δ : ℝ) := by simp [MR, δ]
          rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            ← sq, hchR, hτR, hδR, ← hsum, ← hprod]
          ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
        set w₁ : Fin 2 → ℝ := (1 / (lam₁ - lam₂)) • ((MR - lam₂ • 1) *ᵥ vR)
        set w₂ : Fin 2 → ℝ := (1 / (lam₂ - lam₁)) • ((MR - lam₁ • 1) *ᵥ vR)
        have hv_sum : vR = w₁ + w₂ := by
          ext k
          simp only [w₁, w₂, Pi.add_apply, Pi.smul_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, Pi.sub_apply, smul_eq_mul]
          have hdiff2 : lam₂ - lam₁ ≠ 0 := fun h ↦ hdiff_ne (by linarith)
          field_simp [hdiff_ne, hdiff2]
          ring
        have hMw₁ : MR *ᵥ w₁ = lam₁ • w₁ := by
          have h0 : (MR - lam₁ • 1) *ᵥ ((MR - lam₂ • 1) *ᵥ vR) = 0 := by
            rw [Matrix.mulVec_mulVec, hfac, Matrix.zero_mulVec]
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
          dsimp only [w₁]
          rw [Matrix.mulVec_smul, h0, smul_comm]
        have hMw₂ : MR *ᵥ w₂ = lam₂ • w₂ := by
          have h0 : (MR - lam₂ • 1) *ᵥ ((MR - lam₁ • 1) *ᵥ vR) = 0 := by
            rw [Matrix.mulVec_mulVec, hfac', Matrix.zero_mulVec]
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
          dsimp only [w₂]
          rw [Matrix.mulVec_smul, h0, smul_comm]
        have hpow_hyp : ∀ j : ℕ, MR ^ j *ᵥ vR = lam₁ ^ j • w₁ + lam₂ ^ j • w₂ := by
          intro j
          induction j with
          | zero => simpa using hv_sum
          | succ j ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add]
            have h1' : MR *ᵥ (lam₁ ^ j • w₁) = lam₁ ^ (j + 1) • w₁ := by
              rw [Matrix.mulVec_smul, hMw₁, smul_smul, pow_succ]
            have h2' : MR *ᵥ (lam₂ ^ j • w₂) = lam₂ ^ (j + 1) • w₂ := by
              rw [Matrix.mulVec_smul, hMw₂, smul_smul, pow_succ]
            rw [h1', h2']
        by_cases hw₁ : w₁ = 0
        · left
          refine mk_per_r 1 (by decide) (by
            simpa only [zero_mul, add_zero] using projRatioSeq_periodic_of_real_step (a := a)
              (b := b) hl hper ht_ge hu₀ (r := 1) (N_j := 0) (c := lam₂) hlam₂_ne fun j _ ↦ by
                change MR ^ (j + 1) *ᵥ vR = lam₂ • (MR ^ j *ᵥ vR)
                rw [hpow_hyp (j + 1), hpow_hyp j]
                simp only [hw₁, smul_zero, zero_add, pow_succ', mul_smul])
        · by_cases hw₂ : w₂ = 0
          · left
            refine mk_per_r 1 (by decide) (by
              simpa only [zero_mul, add_zero] using projRatioSeq_periodic_of_real_step (a := a)
                (b := b) hl hper ht_ge hu₀ (r := 1) (N_j := 0) (c := lam₁) hlam₁_ne fun j _ ↦ by
                  change MR ^ (j + 1) *ᵥ vR = lam₁ • (MR ^ j *ᵥ vR)
                  rw [hpow_hyp (j + 1), hpow_hyp j]
                  simp only [hw₂, smul_zero, add_zero, pow_succ', mul_smul])
          · right; left
            have hrat : |lam₂ / lam₁| < 1 := by
              rw [abs_div, div_lt_one (abs_pos.mpr hlam₁_ne)]; exact habs_lt
            have hpow0 : Filter.Tendsto (fun j : ℕ ↦ (lam₂ / lam₁) ^ j) Filter.atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat
            refine accPt_and_kepler_le_of_tendsto_mod (t := t) hl fun i ↦ ?_
            set Ai : Matrix (Fin 2) (Fin 2) ℝ :=
              (periodPairMat a b u (t + 2) i.1).map (Int.cast : ℤ → ℝ)
            set u1 : Fin 2 → ℝ := Ai *ᵥ w₁
            set u2 : Fin 2 → ℝ := Ai *ᵥ w₂
            have hdecomp : ∀ j : ℕ,
                (f (t + j * l + i.1 + 1) : ℝ) = lam₁ ^ j * u1 0 + lam₂ ^ j * u2 0 ∧
                (f (t + j * l + i.1) : ℝ) = lam₁ ^ j * u1 1 + lam₂ ^ j * u2 1 := fun j ↦ by
              have hpair := metaFib_pair_period_mod a b hper ht_ge hu₀ j i.1
              have hcast : ∀ q : Fin 2,
                  ((![f (t + j * l + i.1 + 1), f (t + j * l + i.1)] q : ℤ) : ℝ) =
                    (Ai *ᵥ (MR ^ j *ᵥ vR)) q := fun q ↦ by
                rw [hpair]
                have := congr_fun
                  (mat_map_cast_mulVec (periodPairMat a b u (t + 2) i.1) (M ^ j *ᵥ v₀)) q
                rwa [mat_map_cast_mulVec, mat_map_cast_pow] at this
              have hvec : Ai *ᵥ (MR ^ j *ᵥ vR) = lam₁ ^ j • u1 + lam₂ ^ j • u2 := by
                rw [hpow_hyp j, Matrix.mulVec_add]; simp only [Matrix.mulVec_smul]; rfl
              constructor
              · simpa [hvec] using hcast 0
              · simpa [hvec] using hcast 1
            by_cases hu1 : u1 = 0
            · exact tendsto_mod_of_geometric hlam₂_ne (u := u2)
                (fun j ↦ by rw [(hdecomp j).2, hu1]; simp)
                (fun j ↦ by rw [(hdecomp j).1, hu1]; simp)
            · have hL : u1 0 ≠ 0 ∨ u1 1 ≠ 0 := by
                by_contra h
                push Not at h
                exact hu1 (funext fun k ↦ by fin_cases k <;> [exact h.1; exact h.2])
              refine tendsto_mod_of_scaled hL
                (scale := fun j ↦ lam₁ ^ j)
                (num := fun j ↦ u1 0 + u2 0 * (lam₂ / lam₁) ^ j)
                (den := fun j ↦ u1 1 + u2 1 * (lam₂ / lam₁) ^ j)
                (fun j ↦ pow_ne_zero j hlam₁_ne)
                (fun j ↦ by
                  rw [(hdecomp j).1, add_div, mul_div_cancel_left₀ _ (pow_ne_zero j hlam₁_ne),
                    div_pow]
                  ring)
                (fun j ↦ by
                  rw [(hdecomp j).2, add_div, mul_div_cancel_left₀ _ (pow_ne_zero j hlam₁_ne),
                    div_pow]
                  ring)
                ?_ ?_
              · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow0)
              · simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow0)

/-! ### 5. Sharpness counterexample for the nilpotent subcase -/

/-- Period-`3` binary shift sequence equal to `1` when `n % 3 = 2` and `0` otherwise. -/
def nilpotentPeriodZeroSeq (n : ℕ) : Fin 2 :=
  if n % 3 = 2 then 1 else 0

/-- Definitional unfolding of `nilpotentPeriodZeroSeq`. -/
theorem nilpotentPeriodZeroSeq_def (n : ℕ) :
    nilpotentPeriodZeroSeq n = if n % 3 = 2 then 1 else 0 := by
  unfold nilpotentPeriodZeroSeq; rfl

private lemma metaFib_nilpotentPeriodZeroSeq_vals :
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 0 = 1 ∧
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 1 = 1 ∧
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 2 = 2 ∧
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 3 = 0 ∧
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 4 = 8 ∧
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 5 = 8 ∧
    metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 6 = 16 ∧
    ∀ n ≥ 7, metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq n = 0 := by
  have h0 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 0 = 1 := by simp
  have h1 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 1 = 1 := by simp
  have h2 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 2 = 2 := by simp
  have h3 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 3 = 0 := by
    rw [metaFib_of_eq_zero (-2) 4 nilpotentPeriodZeroSeq (by omega)
      (by simp [nilpotentPeriodZeroSeq_def])]
    simp
  have h4 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 4 = 8 := by
    rw [metaFib_of_eq_zero (-2) 4 nilpotentPeriodZeroSeq (by omega)
      (by simp [nilpotentPeriodZeroSeq_def])]
    simp [h3]
  have h5 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 5 = 8 := by
    rw [metaFib_of_eq_one (-2) 4 nilpotentPeriodZeroSeq (by omega)
      (by simp [nilpotentPeriodZeroSeq_def])]
    simp [h3]
  have h6 : metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq 6 = 16 := by
    rw [metaFib_of_eq_zero (-2) 4 nilpotentPeriodZeroSeq (by omega)
      (by simp [nilpotentPeriodZeroSeq_def])]
    simp [h5, h4]
  have htail : ∀ n ≥ 7, metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq n = 0 := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind k ih =>
      rcases (by omega : k = 7 ∨ k = 8 ∨ k = 9 ∨ 10 ≤ k) with rfl | rfl | rfl | hk10
      · rw [metaFib_of_eq_zero (-2) 4 nilpotentPeriodZeroSeq (by omega)
          (by simp [nilpotentPeriodZeroSeq_def])]
        simp [h6, h5]
      · rw [metaFib_of_eq_one (-2) 4 nilpotentPeriodZeroSeq (by omega)
          (by simp [nilpotentPeriodZeroSeq_def])]
        simp [h6, h5]
      · rw [metaFib_of_eq_zero (-2) 4 nilpotentPeriodZeroSeq (by omega)
          (by simp [nilpotentPeriodZeroSeq_def])]
        rw [ih 8 (by omega) (by omega), ih 7 (by omega) (by omega)]
        norm_num
      · have hu_lt : (nilpotentPeriodZeroSeq k : ℕ) < 2 := (nilpotentPeriodZeroSeq k).isLt
        rw [metaFib_of_ge_three (-2) 4 nilpotentPeriodZeroSeq (by omega),
          ih (k - (nilpotentPeriodZeroSeq k : ℕ) - 1) (by omega) (by omega),
          ih (k - (nilpotentPeriodZeroSeq k : ℕ) - 2) (by omega) (by omega)]
        norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, htail⟩

/-- Nilpotent sharpness counterexample (`det M = tr M = 0`) to the non-vanishing ratio-periodicity
clauses in the infinitely-many-zeros regime: for `a = -2`, `b = 4`, `m = 0`, `l = 3`, and
`u = nilpotentPeriodZeroSeq` (`t = periodPreperiod nilpotentPeriodZeroSeq 0 = 1`), `u` is
`3`-periodic and takes the value `0`, `metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq` vanishes
identically from `t + 2 * l = 7` onward, `projRatioSeq` fails periodicity of period `3` from
`t + 3 = 4` (since `projRatioSeq f 4 = 1 ≠ 0 = projRatioSeq f 7`), and fails periodicity of period
`r * 3` from `t = 1` for every `r ∈ {1, 2, 3, 4, 6}` (since `projRatioSeq f 1 = 2`,
`projRatioSeq f 4 = 1`, and `projRatioSeq f (1 + r * 3) = 0` for `r ≥ 2`). -/
theorem counterexample_periodic_exists_zero_nilpotent :
    (∀ n ≥ 0, nilpotentPeriodZeroSeq (n + 3) = nilpotentPeriodZeroSeq n) ∧
    (∃ k ≥ 0, nilpotentPeriodZeroSeq k = 0) ∧
    periodPreperiod nilpotentPeriodZeroSeq 0 = 1 ∧
    (∀ n ≥ 1 + 2 * 3, metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq n = 0) ∧
    ¬ (∀ n ≥ 1 + 3,
        projRatioSeq (metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq) (n + 3) =
          projRatioSeq (metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq) n) ∧
    (∀ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ¬ (∀ n ≥ 1,
          projRatioSeq (metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq) (n + r * 3) =
            projRatioSeq (metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq) n)) := by
  set f := metaFib (-2 : ℤ) 4 nilpotentPeriodZeroSeq
  have hper_u : ∀ n ≥ 0, nilpotentPeriodZeroSeq (n + 3) = nilpotentPeriodZeroSeq n := fun n _ ↦ by
    simp [nilpotentPeriodZeroSeq_def, Nat.add_mod_right]
  have hz_u : ∃ k ≥ 0, nilpotentPeriodZeroSeq k = 0 :=
    ⟨0, le_rfl, by simp [nilpotentPeriodZeroSeq_def]⟩
  have ht : periodPreperiod nilpotentPeriodZeroSeq 0 = 1 := by
    obtain ⟨_, hu2, hmin⟩ := periodPreperiod_spec_of_exists_zero (by omega : 0 < 3) hper_u hz_u
    have hle : periodPreperiod nilpotentPeriodZeroSeq 0 ≤ 1 :=
      hmin 1 (by omega) (by simp [nilpotentPeriodZeroSeq_def])
    have hne0 : periodPreperiod nilpotentPeriodZeroSeq 0 ≠ 0 := by
      intro h0
      rw [h0] at hu2
      simp [nilpotentPeriodZeroSeq_def] at hu2
    omega
  obtain ⟨_, hf1, hf2, _, hf4, hf5, _, htail⟩ := metaFib_nilpotentPeriodZeroSeq_vals
  have hzero : ∀ n ≥ 1 + 2 * 3, f n = 0 := fun n hn ↦ htail n (by omega)
  have hr1 : projRatioSeq f 1 = ((2 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (by dsimp [f]; omega)]
    simp [f, hf2, hf1]
  have hr4 : projRatioSeq f 4 = ((1 : ℝ) : OnePoint ℝ) := by
    rw [projRatioSeq_of_ne_zero (by dsimp [f]; omega)]
    simp [f, hf5, hf4]
  have hr_tail : ∀ n ≥ 7, projRatioSeq f n = ((0 : ℝ) : OnePoint ℝ) := fun n hn ↦ by
    rw [projRatioSeq_def, hzero n (by omega), hzero (n + 1) (by omega)]
    simp
  have h01_ne : ((0 : ℝ) : OnePoint ℝ) ≠ ((1 : ℝ) : OnePoint ℝ) := fun h ↦ by
    have : (0 : ℝ) = 1 := OnePoint.coe_injective h
    norm_num at this
  have h12_ne : ((1 : ℝ) : OnePoint ℝ) ≠ ((2 : ℝ) : OnePoint ℝ) := fun h ↦ by
    have : (1 : ℝ) = 2 := OnePoint.coe_injective h
    norm_num at this
  have h02_ne : ((0 : ℝ) : OnePoint ℝ) ≠ ((2 : ℝ) : OnePoint ℝ) := fun h ↦ by
    have : (0 : ℝ) = 2 := OnePoint.coe_injective h
    norm_num at this
  have hnot_per3 : ¬ (∀ n ≥ 1 + 3, projRatioSeq f (n + 3) = projRatioSeq f n) := fun h ↦ by
    have h47 := h 4 (by omega)
    rw [hr_tail 7 (by omega), hr4] at h47
    exact h01_ne h47
  have hnot_t : ∀ r ∈ ({1, 2, 3, 4, 6} : Finset ℕ),
      ¬ (∀ n ≥ 1, projRatioSeq f (n + r * 3) = projRatioSeq f n) := by
    intro r hr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h14 := h 1 le_rfl
      rw [show 1 + 1 * 3 = 4 by norm_num, hr4, hr1] at h14
      exact h12_ne h14
    all_goals
      have h1r := h 1 le_rfl
      rw [hr_tail _ (by omega), hr1] at h1r
      exact h02_ne h1r
  exact ⟨hper_u, hz_u, ht, hzero, hnot_per3, hnot_t⟩

end Papers.arxiv_2412_11319

