module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v1),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.Foundations

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Super-Coherent Vectors and Lemma 2.1

Formalization of Section 2.1 and Lemma 2.1 (`\label{11}`) of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v1`).

## Main declarations

- `xi_mem_creatOp_pow_domain`, `creatOp_pow_xi`: iterated creation powers
  `(a*)^k ξ_n = √((n + k)! / n!) ξ_{n + k}`.
- `superCoherentVec`: the super-coherent vector `e^{β (a*)² / 2} Ω` for `|β| < 1`.
- `vacuum_mem_opExp_creatOp_sq_iff`, `opExp_creatOp_sq_vacuum`, `norm_sq_superCoherent`,
  `superCoherent_mem_creatOp_pow_domain`: Lemma 2.1 (`\label{11}`): convergence iff `|β| < 1`,
  exact norm identity `‖e^{β (a*)² / 2} Ω‖² = (1 - |β|²)⁻¹/²`, and membership in `D((a*)^n)` for
  every `n : ℕ`.
- `superCoherentSpan`: the linear hull `𝒮 = span {e^{β (a*)² / 2} Ω | |β| < 1}`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v1`):
Section 2.1 and Lemma 2.1 (`\label{11}`, lines 347–408).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-- Powers of `a*` on basis vectors `ξ_n`:
`(a*)^k ξ_n = √((n + k)! / n!) ξ_{n + k}`. -/
theorem xi_mem_creatOp_pow_domain (n k : ℕ) : xi n ∈ (creatOp.pow k).domain := by
  induction k generalizing n with
  | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ k ih =>
    rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
    refine ⟨xi_mem_creatOp_domain n, ?_⟩
    rw [creatOp_xi]
    exact (creatOp.domainPow k).smul_mem _ (ih (n + 1))

theorem creatOp_pow_xi (n k : ℕ) :
    creatOp.pow k ⟨xi n, xi_mem_creatOp_pow_domain n k⟩ =
      (Real.sqrt (((n + k).factorial : ℝ) / (n.factorial : ℝ)) : ℂ) • xi (n + k) := by
  induction k generalizing n with
  | zero =>
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    simp only [add_zero, div_self hpos.ne', Real.sqrt_one, Complex.ofReal_one, one_smul]
    rfl
  | succ k ih =>
    rw [LinearPMap.pow_succ_apply]
    have hstep : (⟨creatOp ⟨xi n, xi_mem_creatOp_domain n⟩,
        LinearPMap.apply_mem_domainPow (xi_mem_creatOp_pow_domain n (k + 1))⟩ :
        (creatOp.pow k).domain) =
        (Real.sqrt (n + 1 : ℝ) : ℂ) • ⟨xi (n + 1), xi_mem_creatOp_pow_domain (n + 1) k⟩ :=
      Subtype.ext (creatOp_xi n)
    rw [hstep, (creatOp.pow k).map_smul, ih (n + 1), smul_smul]
    have heq : n + 1 + k = n + (k + 1) := by omega
    rw [heq]
    congr 1
    have hfac : (((n + 1).factorial : ℝ)) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hcalc : Real.sqrt ((n : ℝ) + 1) *
        Real.sqrt (((n + (k + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ)) =
        Real.sqrt (((n + (k + 1)).factorial : ℝ) / (n.factorial : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity), hfac]
      congr 1
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    exact_mod_cast hcalc

/-- Central binomial coefficient ratio `a_k = (2k)! / (4^k (k!)²)`. -/
private def superCoherentCoeffSq (k : ℕ) : ℝ :=
  ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2)

private lemma superCoherentCoeffSq_zero : superCoherentCoeffSq 0 = 1 := by
  simp [superCoherentCoeffSq]

private lemma superCoherentCoeffSq_succ (k : ℕ) :
    superCoherentCoeffSq (k + 1) =
      ((2 * k + 1 : ℝ) / (2 * k + 2 : ℝ)) * superCoherentCoeffSq k := by
  unfold superCoherentCoeffSq
  have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [h2k, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h4, hf, hk1, h2k2]
  ring

private lemma superCoherentCoeffSq_eq_ringChoose (k : ℕ) :
    superCoherentCoeffSq k = Ring.choose ((1 / 2 : ℝ) + k - 1) k := by
  induction k with
  | zero => simp [superCoherentCoeffSq_zero]
  | succ k ih =>
    rw [superCoherentCoeffSq_succ, ih]
    have hch := Ring.choose_add_smul_choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k 1
    simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hch
    have hr : (1 / 2 : ℝ) + (k : ℝ) - 1 + 1 = (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    have hr' : (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = (1 / 2 : ℝ) + (k : ℝ) := by
      push_cast; ring
    rw [hr] at hch
    have hch' : ((k : ℝ) + 1) * Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        ((1 / 2 : ℝ) + (k : ℝ)) * Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k := by
      have hch2 : ((k + 1 : ℕ) : ℝ) * Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
          ((1 / 2 : ℝ) + (k : ℝ)) * Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k :=
        hch.trans (by rw [hr'])
      simpa only [Nat.cast_add, Nat.cast_one] using hch2
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hsol : Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        (((1 / 2 : ℝ) + (k : ℝ)) / ((k : ℝ) + 1)) * Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k := by
      rw [div_mul_eq_mul_div, eq_div_iff hk1, mul_comm]
      exact hch'
    rw [hsol]
    congr 1
    field_simp [hk1, h2k2]
    ring

private lemma superCoherentCoeffSq_bounds (k : ℕ) :
    ((2 * k + 1 : ℝ)⁻¹) ≤ superCoherentCoeffSq k ∧ superCoherentCoeffSq k ≤ 1 := by
  induction k with
  | zero => simp [superCoherentCoeffSq_zero]
  | succ k ih =>
    rw [superCoherentCoeffSq_succ]
    constructor
    · have hpos : (0 : ℝ) < 2 * k + 2 := by positivity
      have hpos1 : (0 : ℝ) < 2 * k + 1 := by positivity
      have hstep : (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)⁻¹ =
          (2 * k + 2 : ℝ)⁻¹ := by
        field_simp [hpos.ne', hpos1.ne']
      calc ((2 * ((k + 1 : ℕ) : ℝ) + 1)⁻¹)
          ≤ (2 * k + 2 : ℝ)⁻¹ := by
            apply inv_anti₀ hpos; push_cast; linarith
        _ = (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)⁻¹ := hstep.symm
        _ ≤ (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) * superCoherentCoeffSq k :=
            mul_le_mul_of_nonneg_left ih.1 (by positivity)
    · have hfrac : (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have hnonneg : 0 ≤ superCoherentCoeffSq k := by unfold superCoherentCoeffSq; positivity
      nlinarith [ih.2]

private lemma hasSum_superCoherentCoeffSq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ superCoherentCoeffSq k * r ^ k) ((1 - r) ^ (-(1 / 2 : ℝ))) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hball : r ∈ Metric.eball (0 : ℝ) 1 := by
    simp only [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    exact ENNReal.ofReal_lt_one.mpr hr1
  have hsum := hps.hasSum hball
  have hval : 1 / (1 - r) ^ (1 / 2 : ℝ) = (1 - r) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.rpow_neg (by linarith)]
  rw [zero_add, hval] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    superCoherentCoeffSq_eq_ringChoose]

private lemma norm_sq_superCoherent_term (β : ℂ) (k : ℕ) :
    ‖(β / 2) ^ k / (k.factorial : ℂ) * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)‖ ^ 2 =
      superCoherentCoeffSq k * (‖β‖ ^ 2) ^ k := by
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), superCoherentCoeffSq]
  have h2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hβ : (‖β‖ ^ k) ^ 2 = (‖β‖ ^ 2) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
  rw [h2, hβ]
  ring

/-- The super-coherent vector `e^{β (a*)² / 2} Ω` in `ℓ²(ℕ)` for `|β| < 1`. -/
@[expose]
def superCoherentVec (β : ℂ) (hβ : ‖β‖ < 1) : ell2 :=
  mkEll2
    (fun n ↦ if Even n then
      (β / 2) ^ (n / 2) / ((n / 2).factorial : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ)
    else 0)
    (by
      have hsub : Summable fun k : ℕ ↦ superCoherentCoeffSq k * (‖β‖ ^ 2) ^ k :=
        (hasSum_superCoherentCoeffSq (sq_nonneg _) (by nlinarith [norm_nonneg β])).summable
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
      refine (hinj.summable_iff ?_).mp ?_
      · intro n hn
        have hodd : ¬ Even n := fun ⟨m, hm⟩ ↦ hn ⟨m, by dsimp; omega⟩
        simp [hodd]
      · refine hsub.congr fun k ↦ ?_
        have hev : Even (2 * k) := ⟨k, by omega⟩
        simp only [Function.comp_apply, hev, ↓reduceIte, Nat.mul_div_cancel_left k two_pos]
        exact (norm_sq_superCoherent_term β k).symm)

@[simp]
theorem superCoherentVec_apply_even (β : ℂ) (hβ : ‖β‖ < 1) (k : ℕ) :
    superCoherentVec β hβ (2 * k) =
      (β / 2) ^ k / (k.factorial : ℂ) * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  simp [superCoherentVec, mkEll2_apply, hev]

@[simp]
theorem superCoherentVec_apply_odd (β : ℂ) (hβ : ‖β‖ < 1) (k : ℕ) :
    superCoherentVec β hβ (2 * k + 1) = 0 := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [superCoherentVec, mkEll2_apply, hodd]

private lemma creatOp_sq_pow_vacuum_mem (β : ℂ) (k : ℕ) :
    vacuum ∈ (((β / 2) • creatOp.pow 2).pow k).domain := by
  have hsmul : ∀ m : ℕ, xi m ∈ (((β / 2) • creatOp.pow 2).pow k).domain := by
    induction k with
    | zero =>
      intro m; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro m
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      refine ⟨xi_mem_creatOp_pow_domain m 2, ?_⟩
      change (β / 2) • creatOp.pow 2 ⟨xi m, xi_mem_creatOp_pow_domain m 2⟩ ∈ _
      rw [creatOp_pow_xi, smul_smul]
      exact (((β / 2) • creatOp.pow 2).domainPow k).smul_mem _ (ih (m + 2))
  exact hsmul 0

private lemma creatOp_sq_pow_vacuum_apply (β : ℂ) (k : ℕ) :
    ((β / 2) • creatOp.pow 2).pow k ⟨vacuum, creatOp_sq_pow_vacuum_mem β k⟩ =
      ((β / 2) ^ k * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ)) • xi (2 * k) := by
  have hgen : ∀ n : ℕ, ∃ h : xi n ∈ (((β / 2) • creatOp.pow 2).pow k).domain,
      ((β / 2) • creatOp.pow 2).pow k ⟨xi n, h⟩ =
        ((β / 2) ^ k * (Real.sqrt (((n + 2 * k).factorial : ℝ) / (n.factorial : ℝ)) : ℂ)) •
          xi (n + 2 * k) := by
    induction k with
    | zero =>
      intro n
      refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      simp only [mul_zero, add_zero, pow_zero, div_self hpos.ne', Real.sqrt_one,
        Complex.ofReal_one, one_mul, one_smul]
      rfl
    | succ k ih =>
      intro n
      obtain ⟨h2, h2eq⟩ := ih (n + 2)
      have hmem : xi n ∈ (((β / 2) • creatOp.pow 2).pow (k + 1)).domain := by
        rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
        refine ⟨xi_mem_creatOp_pow_domain n 2, ?_⟩
        change (β / 2) • creatOp.pow 2 ⟨xi n, xi_mem_creatOp_pow_domain n 2⟩ ∈ _
        rw [creatOp_pow_xi, smul_smul]
        exact (((β / 2) • creatOp.pow 2).domainPow k).smul_mem _ h2
      refine ⟨hmem, ?_⟩
      rw [LinearPMap.pow_succ_apply]
      have hstep : (⟨((β / 2) • creatOp.pow 2) ⟨xi n, xi_mem_creatOp_pow_domain n 2⟩,
          LinearPMap.apply_mem_domainPow hmem⟩ : (((β / 2) • creatOp.pow 2).pow k).domain) =
          ((β / 2) * (Real.sqrt (((n + 2).factorial : ℝ) / (n.factorial : ℝ)) : ℂ)) •
            ⟨xi (n + 2), h2⟩ := by
        apply Subtype.ext
        change (β / 2) • creatOp.pow 2 ⟨xi n, xi_mem_creatOp_pow_domain n 2⟩ =
          ((β / 2) * (Real.sqrt (((n + 2).factorial : ℝ) / (n.factorial : ℝ)) : ℂ)) • xi (n + 2)
        rw [creatOp_pow_xi, smul_smul]
      rw [hstep, (((β / 2) • creatOp.pow 2).pow k).map_smul, h2eq, smul_smul]
      have heq : n + 2 + 2 * k = n + 2 * (k + 1) := by omega
      rw [heq]
      congr 1
      have hsqrt :
          Real.sqrt (((n + 2).factorial : ℝ) / (n.factorial : ℝ)) *
            Real.sqrt (((n + 2 * (k + 1)).factorial : ℝ) / ((n + 2).factorial : ℝ)) =
          Real.sqrt (((n + 2 * (k + 1)).factorial : ℝ) / (n.factorial : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        have hf2 : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
        have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hf2, hf0]
      rw [pow_succ']
      calc (β / 2) * (Real.sqrt (((n + 2).factorial : ℝ) / (n.factorial : ℝ)) : ℂ) *
              ((β / 2) ^ k *
                (Real.sqrt (((n + 2 * (k + 1)).factorial : ℝ) / ((n + 2).factorial : ℝ)) : ℂ))
          = (β / 2) * (β / 2) ^ k *
              ((Real.sqrt (((n + 2).factorial : ℝ) / (n.factorial : ℝ)) : ℂ) *
                (Real.sqrt (((n + 2 * (k + 1)).factorial : ℝ) / ((n + 2).factorial : ℝ)) : ℂ)) :=
            by ring
        _ = (β / 2) * (β / 2) ^ k *
              (Real.sqrt (((n + 2 * (k + 1)).factorial : ℝ) / (n.factorial : ℝ)) : ℂ) := by
            congr 1; exact_mod_cast hsqrt
  obtain ⟨_, h0⟩ := hgen 0
  simpa [vacuum_eq_xi_zero] using h0

/-- **Lemma 2.1 (`\label{11}`, Part 1)**: `Ω ∈ D(e^{β (a*)² / 2})` if and only if `|β| < 1`. -/
theorem vacuum_mem_opExp_creatOp_sq_iff (β : ℂ) :
    vacuum ∈ (opExp ((β / 2) • creatOp.pow 2)).domain ↔ ‖β‖ < 1 := by
  let c : ℕ → ℂ := fun k ↦
    ((k.factorial : ℂ)⁻¹) * ((β / 2) ^ k * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ))
  have hterm : ∀ k : ℕ, (((k.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow k)
      ⟨vacuum, creatOp_sq_pow_vacuum_mem β k⟩ = c k • xi (2 * k) := fun k ↦ by
    change ((k.factorial : ℂ)⁻¹) •
      ((β / 2) • creatOp.pow 2).pow k ⟨vacuum, creatOp_sq_pow_vacuum_mem β k⟩ = _
    rw [creatOp_sq_pow_vacuum_apply, smul_smul]
  have hcsq : ∀ k : ℕ, ‖c k‖ ^ 2 = superCoherentCoeffSq k * (‖β‖ ^ 2) ^ k := fun k ↦ by
    have hceq : c k = (β / 2) ^ k / (k.factorial : ℂ) * (Real.sqrt ((2 * k).factorial : ℝ) : ℂ) :=
      by simp only [c]; ring
    rw [hceq]
    exact norm_sq_superCoherent_term β k
  constructor
  · rintro ⟨hdom, L, hL⟩
    by_contra hge
    push Not at hge
    have hnormL : Tendsto (fun K : ℕ ↦ ‖∑ k ∈ Finset.range K, c k • xi (2 * k)‖ ^ 2)
        atTop (𝓝 (‖L‖ ^ 2)) := by
      have hcongr : (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
          (((k.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow k) ⟨vacuum, hdom k⟩) =
          fun K : ℕ ↦ ∑ k ∈ Finset.range K, c k • xi (2 * k) := by
        funext K; exact Finset.sum_congr rfl fun k _ ↦ hterm k
      rw [hcongr] at hL
      exact (hL.norm).pow 2
    have hpyth : ∀ K : ℕ, ‖∑ k ∈ Finset.range K, c k • xi (2 * k)‖ ^ 2 =
        ∑ k ∈ Finset.range K, ‖c k‖ ^ 2 := fun K ↦ by
      rw [ell2_norm_sq_eq_tsum]
      have hcoord : ∀ n : ℕ, (∑ k ∈ Finset.range K, c k • xi (2 * k)) n =
          if Even n ∧ n / 2 < K then c (n / 2) else 0 := by
        intro n
        rw [lp.coeFn_sum, Finset.sum_apply]
        split_ifs with h
        · obtain ⟨⟨m, rfl⟩, hm⟩ := h
          have hm' : m < K := by omega
          rw [Finset.sum_eq_single m]
          · simp [xi_apply, show m + m = 2 * m by omega]
          · intro j _ hj; simp [xi_apply, show m + m ≠ 2 * j by omega]
          · intro hmK; exact (hmK (Finset.mem_range.mpr hm')).elim
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_range] at hj
          have hne : n ≠ 2 * j := fun hEq ↦ h ⟨⟨j, by omega⟩, by omega⟩
          simp [xi_apply, hne]
      simp_rw [hcoord]
      rw [tsum_eq_sum (s := (Finset.range K).image (fun k ↦ 2 * k))]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < K := Finset.mem_range.mp hk
        have hcond : Even (2 * k) ∧ (2 * k) / 2 < K := ⟨⟨k, by omega⟩, by omega⟩
        simp [hcond, hk']
      · intro n hn
        have hnot : ¬ (Even n ∧ n / 2 < K) := by
          rintro ⟨⟨m, rfl⟩, hm⟩
          exact hn (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), by omega⟩)
        simp [hnot]
    simp_rw [hpyth, hcsq] at hnormL
    have hsumm : Summable fun k : ℕ ↦ superCoherentCoeffSq k * (‖β‖ ^ 2) ^ k :=
      ((hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by unfold superCoherentCoeffSq; positivity)
        _).mpr hnormL).summable
    have hge1 : ∀ k : ℕ, ((2 * k + 1 : ℝ)⁻¹) ≤ superCoherentCoeffSq k * (‖β‖ ^ 2) ^ k := fun k ↦ by
      have hpow : (1 : ℝ) ≤ (‖β‖ ^ 2) ^ k := one_le_pow₀ (by nlinarith)
      have hlb := (superCoherentCoeffSq_bounds k).1
      nlinarith [show (0 : ℝ) ≤ (2 * k + 1 : ℝ)⁻¹ by positivity]
    have hharm : Summable fun k : ℕ ↦ ((2 * k + 1 : ℝ)⁻¹) :=
      hsumm.of_nonneg_of_le (fun _ ↦ by positivity) hge1
    have hharm2 : Summable fun n : ℕ ↦ ((n : ℝ)⁻¹) := by
      have heven : Summable fun k : ℕ ↦ (((2 * (k + 1) : ℕ) : ℝ)⁻¹) :=
        hharm.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
          push_cast; exact inv_anti₀ (by positivity) (by linarith)
      have hscale : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ :=
        (heven.mul_left 2).congr fun k ↦ by push_cast; field_simp
      exact (summable_nat_add_iff 1).mp hscale
    exact Real.not_summable_natCast_inv hharm2
  · intro hβ
    refine ⟨fun k ↦ creatOp_sq_pow_vacuum_mem β k, superCoherentVec β hβ, ?_⟩
    have hcongr : (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        (((k.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow k)
          ⟨vacuum, creatOp_sq_pow_vacuum_mem β k⟩) =
        fun K : ℕ ↦ ∑ k ∈ Finset.range K, c k • xi (2 * k) := by
      funext K; exact Finset.sum_congr rfl fun k _ ↦ hterm k
    rw [hcongr, Metric.tendsto_nhds]
    intro ε hε
    have hsumm : Summable fun n : ℕ ↦ ‖superCoherentVec β hβ n‖ ^ 2 :=
      ell2_summable_norm_sq (superCoherentVec β hβ)
    have h2K : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
      tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id
    have htail : Tendsto (fun K : ℕ ↦ ∑' n : ℕ, ‖superCoherentVec β hβ n‖ ^ 2 -
        ∑ n ∈ Finset.range (2 * K), ‖superCoherentVec β hβ n‖ ^ 2) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖superCoherentVec β hβ n‖ ^ 2)).sub
        (hsumm.hasSum.tendsto_sum_nat.comp h2K)
      simpa only [sub_self, Function.comp_apply] using hsub
    filter_upwards [(Metric.tendsto_nhds.mp htail) (ε ^ 2) (sq_pos_of_pos hε)] with K hK
    rw [dist_eq_norm]
    have hsq : ‖(∑ k ∈ Finset.range K, c k • xi (2 * k)) - superCoherentVec β hβ‖ ^ 2 =
        ∑' n : ℕ, ‖superCoherentVec β hβ n‖ ^ 2 -
          ∑ n ∈ Finset.range (2 * K), ‖superCoherentVec β hβ n‖ ^ 2 := by
      rw [ell2_norm_sq_eq_tsum]
      have hdiff : ∀ n : ℕ,
          ‖((∑ k ∈ Finset.range K, c k • xi (2 * k)) - superCoherentVec β hβ) n‖ ^ 2 =
          if n < 2 * K then 0 else ‖superCoherentVec β hβ n‖ ^ 2 := by
        intro n
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
        by_cases hlt : n < 2 * K
        · simp only [hlt, ↓reduceIte]
          have hzero : (∑ k ∈ Finset.range K, (c k • xi (2 * k)) n) = superCoherentVec β hβ n := by
            rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · have hmK : m < K := by omega
              rw [Finset.sum_eq_single m]
              · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply,
                  show m + m = 2 * m by omega, ↓reduceIte, mul_one, superCoherentVec_apply_even, c]
                ring
              · intro j _ hj; simp [xi_apply, show m + m ≠ 2 * j by omega]
              · intro h'; exact (h' (Finset.mem_range.mpr hmK)).elim
            · rw [Finset.sum_eq_zero, superCoherentVec_apply_odd]
              intro j _; simp [xi_apply, show 2 * m + 1 ≠ 2 * j by omega]
          rw [hzero, sub_self, norm_zero, zero_pow two_ne_zero]
        · simp only [hlt, ↓reduceIte]
          have hsum0 : (∑ k ∈ Finset.range K, (c k • xi (2 * k)) n) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_range] at hj
            simp [xi_apply, show n ≠ 2 * j by omega]
          rw [hsum0, zero_sub, norm_neg]
      simp_rw [hdiff]
      have hsplit := hsumm.sum_add_tsum_nat_add (2 * K)
      have htail_eq : ∑' n : ℕ, (if n < 2 * K then (0 : ℝ) else ‖superCoherentVec β hβ n‖ ^ 2) =
          ∑' m : ℕ, ‖superCoherentVec β hβ (m + 2 * K)‖ ^ 2 := by
        have hs1 : Summable fun n : ℕ ↦
            if n < 2 * K then (0 : ℝ) else ‖superCoherentVec β hβ n‖ ^ 2 :=
          hsumm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ by
            split_ifs <;> simp
        rw [← hs1.sum_add_tsum_nat_add (2 * K)]
        have h0 : ∑ n ∈ Finset.range (2 * K),
            (if n < 2 * K then (0 : ℝ) else ‖superCoherentVec β hβ n‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by simp [Finset.mem_range.mp hn]
        rw [h0, zero_add]
        exact tsum_congr fun m ↦ by simp [show ¬(m + 2 * K < 2 * K) by omega]
      rw [htail_eq]
      linarith
    have hlt : ‖(∑ k ∈ Finset.range K, c k • xi (2 * k)) - superCoherentVec β hβ‖ ^ 2 < ε ^ 2 := by
      rw [hsq]
      rw [Real.dist_eq, sub_zero] at hK
      exact (le_abs_self _).trans_lt hK
    nlinarith [norm_nonneg ((∑ k ∈ Finset.range K, c k • xi (2 * k)) - superCoherentVec β hβ)]

/-- Evaluation of `e^{β (a*)² / 2} Ω = superCoherentVec β hβ` for `|β| < 1`. -/
theorem opExp_creatOp_sq_vacuum (β : ℂ) (hβ : ‖β‖ < 1) :
    opExp ((β / 2) • creatOp.pow 2) ⟨vacuum, (vacuum_mem_opExp_creatOp_sq_iff β).mpr hβ⟩ =
      superCoherentVec β hβ := by
  have hdom : ∀ k : ℕ, vacuum ∈ (((k.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow k).domain :=
    fun k ↦ creatOp_sq_pow_vacuum_mem β k
  obtain ⟨_, L, hL⟩ := (vacuum_mem_opExp_creatOp_sq_iff β).mpr hβ
  have heq : L = superCoherentVec β hβ := by
    ext n
    have h1 : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, (((k.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow k)
          ⟨vacuum, hdom k⟩) n) atTop (𝓝 (L n)) :=
      ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.tendsto L).comp hL
    have h2 : ∀ᶠ K in atTop,
        (∑ k ∈ Finset.range K, (((k.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow k)
          ⟨vacuum, hdom k⟩) n = superCoherentVec β hβ n := by
      filter_upwards [eventually_gt_atTop n] with K hK
      rw [lp.coeFn_sum, Finset.sum_apply]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmK : m < K := by omega
        rw [Finset.sum_eq_single m]
        · change (((m.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow m
            ⟨vacuum, creatOp_sq_pow_vacuum_mem β m⟩) (m + m) = _
          rw [creatOp_sq_pow_vacuum_apply, smul_smul]
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply,
            show m + m = 2 * m by omega, ↓reduceIte, mul_one, superCoherentVec_apply_even]
          ring
        · intro j _ hj
          change (((j.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow j
            ⟨vacuum, creatOp_sq_pow_vacuum_mem β j⟩) (m + m) = 0
          rw [creatOp_sq_pow_vacuum_apply, smul_smul]
          simp [xi_apply, show m + m ≠ 2 * j by omega]
        · intro h'; exact (h' (Finset.mem_range.mpr hmK)).elim
      · rw [Finset.sum_eq_zero, superCoherentVec_apply_odd]
        intro j _
        change (((j.factorial : ℂ)⁻¹) • ((β / 2) • creatOp.pow 2).pow j
          ⟨vacuum, creatOp_sq_pow_vacuum_mem β j⟩) (2 * m + 1) = 0
        rw [creatOp_sq_pow_vacuum_apply, smul_smul]
        simp [xi_apply, show 2 * m + 1 ≠ 2 * j by omega]
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
  exact opSeries_apply_eq hdom (heq ▸ hL)

/-- **Lemma 2.1 (`\label{11}`, norm formula)**: `‖e^{β (a*)² / 2} Ω‖² = (1 - |β|²)⁻¹/²`. -/
theorem norm_sq_superCoherent (β : ℂ) (hβ : ‖β‖ < 1) :
    ‖superCoherentVec β hβ‖ ^ 2 = (1 - ‖β‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [ell2_norm_sq_eq_tsum]
  have hsum := hasSum_superCoherentCoeffSq (sq_nonneg ‖β‖) (by nlinarith [norm_nonneg β])
  rw [← hsum.tsum_eq]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
  have htsum : (∑' n : ℕ, ‖superCoherentVec β hβ n‖ ^ 2) =
      ∑' k : ℕ, ‖superCoherentVec β hβ (2 * k)‖ ^ 2 := by
    refine (hinj.tsum_eq ?_).symm
    intro n hn
    rw [Function.mem_support] at hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by dsimp; omega⟩
    · exfalso; exact hn (by simp)
  rw [htsum]
  refine tsum_congr fun k ↦ ?_
  rw [superCoherentVec_apply_even]
  exact norm_sq_superCoherent_term β k

/-- **Lemma 2.1 (`\label{11}`, Part 2)**: For `|β| < 1` and every `n ∈ ℕ`,
`e^{β (a*)² / 2} Ω ∈ D((a*)^n)`. -/
theorem superCoherent_mem_creatOp_pow_domain (β : ℂ) (hβ : ‖β‖ < 1) (n : ℕ) :
    superCoherentVec β hβ ∈ (creatOp.pow n).domain := by
  have hgen : ∀ m : ℕ, ∀ φ : ell2,
      (Summable fun k : ℕ ↦ ((k + m : ℝ) ^ m) * ‖φ k‖ ^ 2) → φ ∈ (creatOp.pow m).domain := by
    intro m
    induction m with
    | zero =>
      intro φ _; rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top
    | succ m ih =>
      intro φ hφ
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      have hdom1 : φ ∈ creatOp.domain := by
        rw [mem_creatOp_domain_iff]
        refine hφ.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        have h1 : (k : ℝ) ≤ ((k + (m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
          have hk : (k : ℝ) ≤ (k + (m + 1 : ℕ) : ℝ) := by push_cast; linarith
          calc (k : ℝ) ≤ (k + (m + 1 : ℕ) : ℝ) ^ 1 := by simpa using hk
            _ ≤ (k + (m + 1 : ℕ) : ℝ) ^ (m + 1) :=
              pow_le_pow_right₀ (by push_cast; linarith) (by omega)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      refine ⟨hdom1, ih (creatOp ⟨φ, hdom1⟩) ?_⟩
      rw [← summable_nat_add_iff 1]
      refine hφ.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      rw [creatOp_apply_succ, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      have hle : (((k + 1 : ℕ) : ℝ) + (m : ℝ)) ^ m * ((k : ℝ) + 1) ≤
          ((k : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
        have heq : ((k + 1 : ℕ) : ℝ) + (m : ℝ) = (k : ℝ) + ((m + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [heq, pow_succ]
        exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
      calc (((k + 1 : ℕ) : ℝ) + (m : ℝ)) ^ m * (((k : ℝ) + 1) * ‖φ k‖ ^ 2)
          = ((((k + 1 : ℕ) : ℝ) + (m : ℝ)) ^ m * ((k : ℝ) + 1)) * ‖φ k‖ ^ 2 := by ring
        _ ≤ ((k : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) * ‖φ k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  refine hgen n (superCoherentVec β hβ) ?_
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by dsimp at h; omega
  refine (hinj.summable_iff ?_).mp ?_
  · intro k hk
    have hodd : ¬ Even k := fun ⟨j, hj⟩ ↦ hk ⟨j, by dsimp; omega⟩
    simp [superCoherentVec, mkEll2_apply, hodd]
  · have hr : ‖‖β‖ ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg β]
    have hpoly : Summable fun k : ℕ ↦ ((k : ℝ) ^ n) * (‖β‖ ^ 2) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one n hr
    have hgeom : Summable fun k : ℕ ↦ (‖β‖ ^ 2) ^ k :=
      summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg β])
    have hdom : Summable fun k : ℕ ↦
        ((2 : ℝ) ^ (2 * n) * (k : ℝ) ^ n + (2 : ℝ) ^ n * (n : ℝ) ^ n) * (‖β‖ ^ 2) ^ k :=
      ((hpoly.mul_left ((2 : ℝ) ^ (2 * n))).add
        (hgeom.mul_left ((2 : ℝ) ^ n * (n : ℝ) ^ n))).congr fun k ↦ by ring
    refine hdom.of_nonneg_of_le (fun k ↦ by
      simp only [Function.comp_apply, superCoherentVec_apply_even, norm_sq_superCoherent_term]
      have hsc : 0 ≤ superCoherentCoeffSq k := by unfold superCoherentCoeffSq; positivity
      positivity) fun k ↦ ?_
    simp only [Function.comp_apply, superCoherentVec_apply_even, norm_sq_superCoherent_term]
    have hle1 : superCoherentCoeffSq k ≤ 1 := (superCoherentCoeffSq_bounds k).2
    have hle2 : (((2 * k : ℕ) : ℝ) + (n : ℝ)) ^ n ≤
        (2 : ℝ) ^ (2 * n) * (k : ℝ) ^ n + (2 : ℝ) ^ n * (n : ℝ) ^ n := by
      have hmax : ((2 * k : ℕ) : ℝ) + (n : ℝ) ≤ 2 * max (2 * (k : ℝ)) (n : ℝ) := by
        push_cast; linarith [le_max_left (2 * (k : ℝ)) (n : ℝ), le_max_right (2 * (k : ℝ)) (n : ℝ)]
      calc (((2 * k : ℕ) : ℝ) + (n : ℝ)) ^ n
          ≤ (2 * max (2 * (k : ℝ)) (n : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hmax n
        _ = (2 : ℝ) ^ n * (max (2 * (k : ℝ)) (n : ℝ)) ^ n := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ n * ((2 * (k : ℝ)) ^ n + (n : ℝ) ^ n) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total (2 * (k : ℝ)) (n : ℝ) with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * k) n]
            · rw [max_eq_left h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) n]
        _ = (2 : ℝ) ^ (2 * n) * (k : ℝ) ^ n + (2 : ℝ) ^ n * (n : ℝ) ^ n := by
            rw [mul_pow, mul_add, ← mul_assoc, ← pow_add, two_mul]
    calc (((2 * k : ℕ) : ℝ) + (n : ℝ)) ^ n * (superCoherentCoeffSq k * (‖β‖ ^ 2) ^ k)
        ≤ (((2 * k : ℕ) : ℝ) + (n : ℝ)) ^ n * (1 * (‖β‖ ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle1 (by positivity)) (by positivity)
      _ = (((2 * k : ℕ) : ℝ) + (n : ℝ)) ^ n * (‖β‖ ^ 2) ^ k := by rw [one_mul]
      _ ≤ ((2 : ℝ) ^ (2 * n) * (k : ℝ) ^ n + (2 : ℝ) ^ n * (n : ℝ) ^ n) * (‖β‖ ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right hle2 (by positivity)

/-- The linear hull `𝒮 = span {e^{β (a*)² / 2} Ω | |β| < 1}` of super-coherent vectors. -/
@[expose]
def superCoherentSpan : Submodule ℂ ell2 :=
  Submodule.span ℂ {v : ell2 | ∃ (β : ℂ) (hβ : ‖β‖ < 1), v = superCoherentVec β hβ}

end Papers.arxiv_2404_12286

end
