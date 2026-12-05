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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-!
# Discrete Hilbert–Toeplitz Bound and Bounded Self-Adjoint Operator `galaponMOp`

Fourier-analytic proof of the discrete Hilbert–Toeplitz `ℓ²(ℕ)` norm bound and construction of
the bounded self-adjoint Toeplitz operator `galaponMOp` extending `L_{m, ω}` on `ℓ²(ℕ)` for
`‖ω‖ = 1`, `m ≥ 1` (Section 6.3, Theorem 6.4 of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator*, `arXiv:2404.12286v1`).

## Main declarations

- `unit_mul_star`, `toeplitzEntry`: unit-circle algebra helper and pointwise Toeplitz coordinate
  formula for `galaponMCore`.
- `galaponMCore`, `omegaLogShiftScalar`, `galaponMOp`: bounded self-adjoint Toeplitz operator
  extending `L_{m, ω}` on `ℓ²(ℕ)`.
- `inner_galaponMOp_symm`: symmetry of `galaponMOp` on all of `ℓ²(ℕ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

section ToeplitzBounded

private lemma continuous_sum_range {E : Type*} [NormedAddCommGroup E] (M : ℕ)
    (f : ℕ → ℝ → E) (hf : ∀ r < M, Continuous (f r)) :
    Continuous (fun θ : ℝ ↦ ∑ r ∈ Finset.range M, f r θ) := by
  induction M with
  | zero => simpa using continuous_const
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)).add (hf M (Nat.lt_succ_self M))

private lemma tendsto_sum_range_real (M : ℕ) {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ n ∈ Finset.range M, Tendsto (fun N ↦ f N n) atTop (𝓝 (L n))) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range M, f N n) atTop (𝓝 (∑ n ∈ Finset.range M, L n)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun n hn ↦
      hf n (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)))).add
      (hf M (Finset.mem_range.mpr (Nat.lt_succ_self M)))

private lemma intervalIntegral_sum_range (M : ℕ) {a b : ℝ} (f : ℕ → ℝ → ℂ)
    (hf : ∀ r < M, IntervalIntegrable (f r) volume a b) :
    ∫ θ in a..b, (∑ r ∈ Finset.range M, f r θ) =
      ∑ r ∈ Finset.range M, ∫ θ in a..b, f r θ := by
  have hint : ∀ K ≤ M, IntervalIntegrable (fun θ ↦ ∑ r ∈ Finset.range K, f r θ) volume a b := by
    intro K hK
    induction K with
    | zero => simp
    | succ K ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih (Nat.le_of_succ_le hK)).add (hf K hK)
  induction M with
  | zero => simp
  | succ M ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (hint M (Nat.le_succ M)) (hf M (Nat.lt_succ_self M)),
      ih (fun r hr ↦ hf r (Nat.lt_succ_of_lt hr))
        (fun K hK ↦ hint K (le_trans hK (Nat.le_succ M)))]

/-! ### 1. Discrete Hilbert–Toeplitz `ℓ²` Bound via Fourier Analysis -/

private lemma fourier_sawtooth_coeff (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Real.pi - θ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then 0 else -((2 * Real.pi : ℝ) : ℂ) * Complex.I / (k : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    have hid_int : IntervalIntegrable (fun θ : ℝ ↦ θ) volume 0 (2 * Real.pi) :=
      continuous_id.intervalIntegrable _ _
    have hreal : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) = 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid_int,
        intervalIntegral.integral_const, integral_id]
      simp; ring
    have hC := Complex.ofRealCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi) (f := fun θ : ℝ ↦ Real.pi - θ)
      (intervalIntegrable_const.sub hid_int)
    simpa [hreal] using hC
  · simp only [hk, ↓reduceIte]
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let u : ℝ → ℂ := fun θ ↦ ((Real.pi - θ : ℝ) : ℂ)
    let u' : ℝ → ℂ := fun _ ↦ (-1 : ℂ)
    let v : ℝ → ℂ := fun θ ↦
      (Complex.I / (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
    let v' : ℝ → ℂ := fun θ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))
    have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (u' θ) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1 : ℝ) θ := by
        have hsub : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (0 - 1 : ℝ) θ :=
          (hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ)
        simpa using hsub
      have h2 : HasDerivAt u (Complex.ofRealCLM (-1 : ℝ)) θ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h1
      simpa [u', Complex.ofRealCLM_apply] using h2
    have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt v (v' θ) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(Complex.I * (k : ℂ) * (t : ℂ)))
          (-(Complex.I * (k : ℂ))) θ := by
        have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        convert (hid.const_mul (Complex.I * (k : ℂ))).neg using 1; ring
      have h2 := h1.cexp.const_mul (Complex.I / (k : ℂ))
      convert h2 using 1
      dsimp only [v']
      field_simp [hkC]; rw [Complex.I_sq]; ring
    have hu_int : IntervalIntegrable u' volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hv_int : IntervalIntegrable v' volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
    have hexp2pi : Complex.exp (-(Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      have heq : -(Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have hzero_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), u' θ * v θ = 0 := by
      have hprim : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦
            (((k : ℂ) ^ 2)⁻¹) * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))))
            (u' θ * v θ) θ := fun θ _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(Complex.I * (k : ℂ) * (t : ℂ)))
            (-(Complex.I * (k : ℂ))) θ := by
          have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
          convert (hid.const_mul (Complex.I * (k : ℂ))).neg using 1; ring
        have h2 := h1.cexp.const_mul (((k : ℂ) ^ 2)⁻¹)
        convert h2 using 1
        dsimp only [u', v]
        field_simp [hkC]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (hu_int.mul_continuousOn (by
          exact (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).neg))).continuousOn))]
      rw [hexp2pi]; simp
    rw [hibp, hzero_int, sub_zero]
    dsimp only [u, v]
    rw [hexp2pi]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
    push_cast; ring

private lemma fourier_ortho (a b : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (θ : ℂ)) =
      if a = b then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, sub_self, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero]
    simp [Complex.real_smul]
  · simp only [hab, ↓reduceIte]
    have hd : ((a : ℤ) - (b : ℤ) : ℂ) ≠ 0 := by
      have : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hprim : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦
          (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ))⁻¹ *
            Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * (t : ℂ))
          (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ)) θ := by
        have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        convert hid.const_mul (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ)) using 1; ring
      have h2 := h1.cexp.const_mul (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ))⁻¹
      convert h2 using 1
      have hne : Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hd
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hexp :
        Complex.exp (Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have heq : Complex.I * ((a : ℤ) - (b : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    rw [hexp]; simp

/-- Discrete Hilbert–Toeplitz `ℓ²` inequality on finite sequences:
`∑_{j < M} |∑_{r < M, r ≠ j} a r / (j - r)|^2 ≤ π^2 ∑_{r < M} |a r|^2`. -/
private lemma discrete_hilbert_toeplitz_bound (M : ℕ) (a : ℕ → ℂ) :
    ∑ j ∈ Finset.range M,
        ‖∑ r ∈ Finset.range M,
          if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)‖ ^ 2 ≤
      Real.pi ^ 2 * ∑ r ∈ Finset.range M, ‖a r‖ ^ 2 := by
  let P : ℝ → ℂ := fun θ ↦ ∑ r ∈ Finset.range M, a r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))
  let F : ℝ → ℂ := fun θ ↦ Complex.I * ((Real.pi - θ : ℝ) : ℂ) * P θ
  have hP_cont : Continuous P := continuous_sum_range M _ fun r _ ↦
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hF_cont : Continuous F :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).mul
      hP_cont
  let c : ℕ → ℂ := fun j ↦
    ∑ r ∈ Finset.range M, if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_int : ∀ j : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ)))) =
        ((2 * Real.pi : ℝ) : ℂ) * c j := fun j ↦ by
    have hexp_F : ∀ θ : ℝ, F θ * Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ))) =
        ∑ r ∈ Finset.range M, (Complex.I * a r) *
          (((Real.pi - θ : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (((j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) := fun θ ↦ by
      dsimp only [F, P]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have he : Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ))) =
          Complex.exp (-(Complex.I * (((j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.I * ((Real.pi - θ : ℝ) : ℂ) *
              (a r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) *
              Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ)))
          = (Complex.I * a r) * (((Real.pi - θ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) *
                Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ))))) := by ring
        _ = _ := by rw [he]
    simp_rw [hexp_F]
    rw [intervalIntegral_sum_range M (fun r θ ↦ (Complex.I * a r) *
        (((Real.pi - θ : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (((j : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ))))) (fun r _ ↦
      (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).neg)))).intervalIntegrable _ _)]
    dsimp only [c]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, fourier_sawtooth_coeff ((j : ℤ) - (r : ℤ))]
    by_cases hrj : r = j
    · subst hrj; simp
    · have hne : (j : ℤ) - (r : ℤ) ≠ 0 := by omega
      simp only [hrj, hne, ↓reduceIte]
      have hneC : (((j : ℤ) - (r : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
      have hI2 : Complex.I * (-((2 * Real.pi : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) := by
        calc Complex.I * (-((2 * Real.pi : ℝ) : ℂ) * Complex.I)
            = -((2 * Real.pi : ℝ) : ℂ) * (Complex.I ^ 2) := by ring
          _ = ((2 * Real.pi : ℝ) : ℂ) := by rw [Complex.I_sq]; ring
      calc (Complex.I * a r) *
              (-((2 * Real.pi : ℝ) : ℂ) * Complex.I / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ))
          = (Complex.I * (-((2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
              (a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)) := by field_simp [hneC]
        _ = ((2 * Real.pi : ℝ) : ℂ) * (a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)) := by rw [hI2]
  let Q : ℝ → ℂ := fun θ ↦ ∑ j ∈ Finset.range M, c j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
  have hQ_cont : Continuous Q := continuous_sum_range M _ fun j _ ↦
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hparseval : ∀ (b : ℕ → ℂ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∑ r ∈ Finset.range M, b r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ ^ 2 =
        (2 * Real.pi) * ∑ r ∈ Finset.range M, ‖b r‖ ^ 2 := fun b ↦ by
    have hC_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖∑ r ∈ Finset.range M,
          b r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        ((2 * Real.pi : ℝ) : ℂ) * ∑ r ∈ Finset.range M, ((‖b r‖ ^ 2 : ℝ) : ℂ) := by
      have hexp : ∀ θ : ℝ,
          ((‖∑ r ∈ Finset.range M,
            b r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
            (b r * star (b s)) *
              Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (Complex.I * (s : ℂ) * (θ : ℂ)) =
            -(Complex.I * (s : ℂ) * (θ : ℂ)) := by
          simp [Complex.conj_I, Complex.conj_ofReal]
        rw [hconj]
        have he : Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) *
            Complex.exp (-(Complex.I * (s : ℂ) * (θ : ℂ))) =
            Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hstar : starRingEnd ℂ (b s) = star (b s) := rfl
        rw [hstar]
        calc b r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) *
                (star (b s) * Complex.exp (-(Complex.I * (s : ℂ) * (θ : ℂ))))
            = (b r * star (b s)) *
                (Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) *
                  Complex.exp (-(Complex.I * (s : ℂ) * (θ : ℂ)))) := by ring
          _ = _ := by rw [he]
      simp_rw [hexp]
      rw [intervalIntegral_sum_range M (fun r θ ↦ ∑ s ∈ Finset.range M,
        (b r * star (b s)) * Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (θ : ℂ)))
        (fun r _ ↦ (continuous_sum_range M _ fun s _ ↦ continuous_const.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [intervalIntegral_sum_range M (fun s θ ↦
        (b r * star (b s)) * Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (θ : ℂ)))
        (fun s _ ↦ (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
      have hinner : ∀ s ∈ Finset.range M,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (b r * star (b s)) * Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (θ : ℂ)) =
          if r = s then ((2 * Real.pi : ℝ) : ℂ) * ((‖b r‖ ^ 2 : ℝ) : ℂ) else 0 := fun s _ ↦ by
        rw [intervalIntegral.integral_const_mul, fourier_ortho r s]
        split_ifs with hrs
        · subst hrs; rw [mul_comm]; congr 1
          rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq (Finset.range M) r]
      simp [hr]
    have hpull := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) (a := (0 : ℝ))
      (b := 2 * Real.pi)
      (f := fun θ : ℝ ↦
        ‖∑ r ∈ Finset.range M, b r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ ^ 2)
      (((continuous_sum_range M _ fun r _ ↦ continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2).intervalIntegrable _ _)
    have hC2 : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ r ∈ Finset.range M, b r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        (((2 * Real.pi) * ∑ r ∈ Finset.range M, ‖b r‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul, Complex.ofReal_sum] using hpull.symm.trans hC_eq
    exact Complex.ofReal_injective hC2
  have hcross : ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ * star (Q θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * ∑ j ∈ Finset.range M, ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ θ : ℝ, F θ * star (Q θ) =
        ∑ j ∈ Finset.range M, star (c j) *
          (F θ * Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ)))) := fun θ ↦ by
      dsimp only [Q]; rw [Complex.star_def, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * (j : ℂ) * (θ : ℂ)) =
          -(Complex.I * (j : ℂ) * (θ : ℂ)) := by simp [Complex.conj_I, Complex.conj_ofReal]
      have hst : starRingEnd ℂ (c j) = star (c j) := rfl
      rw [hconj, hst]; ring
    simp_rw [hexp]
    rw [intervalIntegral_sum_range M (fun j θ ↦
      star (c j) * (F θ * Complex.exp (-(Complex.I * (j : ℂ) * (θ : ℂ))))) (fun j _ ↦
      (continuous_const.mul (hF_cont.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)))).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hc_int j]
    calc star (c j) * (((2 * Real.pi : ℝ) : ℂ) * c j)
        = ((2 * Real.pi : ℝ) : ℂ) * (c j * star (c j)) := by ring
      _ = ((2 * Real.pi : ℝ) : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ - Q θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ ↦ sq_nonneg _
  have hdiff_id : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ - Q θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2) -
        (2 * Real.pi) * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 := by
    have hnorm_sub : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * star v).re + ‖v‖ ^ 2 := by
      intro u v
      have h1 : ((‖u - v‖ ^ 2 : ℝ) : ℂ) =
          ((‖u‖ ^ 2 : ℝ) : ℂ) - u * star v - star (u * star v) + ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow,
          ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj',
          Complex.star_def, map_sub, map_mul, starRingEnd_self_apply]
        ring
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.star_def,
        Complex.conj_re] at hre
      rw [Complex.star_def]
      linarith
    have hpt : ∀ θ : ℝ, ‖F θ - Q θ‖ ^ 2 =
        ‖F θ‖ ^ 2 - 2 * (F θ * star (Q θ)).re + ‖Q θ‖ ^ 2 := fun θ ↦ hnorm_sub (F θ) (Q θ)
    simp_rw [hpt]
    have hI1 : IntervalIntegrable (fun θ ↦ ‖F θ‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hF_cont.norm.pow 2).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun θ ↦ 2 * (F θ * star (Q θ)).re) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_re.comp
        (hF_cont.mul (Complex.continuous_conj.comp hQ_cont)))).intervalIntegrable _ _
    have hI3 : IntervalIntegrable (fun θ ↦ ‖Q θ‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hQ_cont.norm.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_const_mul, hparseval c]
    have hre_cross : ∫ θ in (0 : ℝ)..(2 * Real.pi), (F θ * star (Q θ)).re =
        (2 * Real.pi) * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 := by
      have hpull := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := (0 : ℝ))
        (b := 2 * Real.pi) (f := fun θ : ℝ ↦ F θ * star (Q θ))
        ((hF_cont.mul (Complex.continuous_conj.comp hQ_cont)).intervalIntegrable _ _)
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.reCLM (F θ * star (Q θ)) = _
      rw [hpull, hcross]
      simp [Complex.reCLM_apply, -Complex.ofReal_pow]
    rw [hre_cross]; ring
  have hF_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2 ≤
      Real.pi ^ 2 * ((2 * Real.pi) * ∑ r ∈ Finset.range M, ‖a r‖ ^ 2) := by
    rw [← hparseval a, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h2pi_pos.le
      ((hF_cont.norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (hP_cont.norm.pow 2)).intervalIntegrable _ _) fun θ hθ ↦ ?_
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow]
    have habs : ‖Real.pi - θ‖ ^ 2 ≤ Real.pi ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      have h1 : -Real.pi ≤ Real.pi - θ := by linarith [hθ.2]
      have h2 : Real.pi - θ ≤ Real.pi := by linarith [hθ.1]
      nlinarith
    exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)
  have hmul_le : (2 * Real.pi) * ∑ j ∈ Finset.range M, ‖c j‖ ^ 2 ≤
      (2 * Real.pi) * (Real.pi ^ 2 * ∑ r ∈ Finset.range M, ‖a r‖ ^ 2) := by linarith
  exact le_of_mul_le_mul_left hmul_le h2pi_pos

/-! ### 2. Bounded Self-Adjoint Toeplitz Operator `galaponMOp` -/

/-- For `‖ω‖ = 1`, `ω * star ω = 1`. -/
theorem unit_mul_star {ω : ℂ} (hω : ‖ω‖ = 1) : ω * star ω = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hω]; norm_num

/-- For `‖ω‖ = 1`, `ω⁻¹ = star ω`. -/
theorem unit_inv_eq_star {ω : ℂ} (hω : ‖ω‖ = 1) : ω⁻¹ = star ω := by
  have hne : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; norm_num at hω
  exact inv_eq_of_mul_eq_one_right (unit_mul_star hω)

/-- Tail series of the discrete Hilbert–Toeplitz entry is summable in `ℂ`. -/
theorem toeplitz_tail_summable {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    (φ : ell2) (n : ℕ) :
    Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1))) := by
  refine Summable.of_norm ?_
  have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  have h2 : Summable (fun k : ℕ ↦ ‖φ (n + m * (k + 1))‖ ^ 2) := by
    have hinj : Function.Injective (fun k : ℕ ↦ n + m * (k + 1)) := fun a b hab ↦ by
      have hmul : m * (a + 1) = m * (b + 1) := Nat.add_left_cancel hab
      have := mul_left_cancel₀ hm.ne' hmul; omega
    exact (ell2_summable_norm_sq φ).comp_injective hinj
  refine (h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_star, hω, one_pow,
    mul_one]
  have hsq : 0 ≤ ((((k + 1 : ℕ) : ℝ))⁻¹ - ‖φ (n + m * (k + 1))‖) ^ 2 := sq_nonneg _
  have hinv_sq : ((((k + 1 : ℕ) : ℝ))⁻¹) ^ 2 = (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_pow _ 2
  nlinarith

/-- Pointwise coordinate formula for the discrete Hilbert–Toeplitz operator `galaponMCore`. -/
@[expose]
def toeplitzEntry (ω : ℂ) (m : ℕ) (φ : ell2) (n : ℕ) : ℂ :=
  (Complex.I / (m : ℂ)) *
    ((∑ k ∈ Finset.range (n / m),
        (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))) -
     (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1))))

theorem toeplitzEntry_def (ω : ℂ) (m : ℕ) (φ : ell2) (n : ℕ) :
    toeplitzEntry ω m φ n =
      (Complex.I / (m : ℂ)) *
        ((∑ k ∈ Finset.range (n / m),
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))) -
         (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1)))) := rfl

/-- Re-index a finite sum over `Finset.range (m * M)` by residue classes mod `m`. -/
theorem sum_range_mul_eq_sum_sum (m M : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range (m * M), f n =
      ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range M, f (l + m * j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [add_comm]

/-- Square-summability and `π / m` norm bound for `toeplitzEntry`. -/
theorem toeplitzEntry_summable_and_bound {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    (φ : ell2) :
    Summable (fun n : ℕ ↦ ‖toeplitzEntry ω m φ n‖ ^ 2) ∧
      ∑' n : ℕ, ‖toeplitzEntry ω m φ n‖ ^ 2 ≤ (Real.pi / (m : ℝ)) ^ 2 * ‖φ‖ ^ 2 := by
  have hω_star : ω * star ω = 1 := unit_mul_star hω
  have hpartial : ∀ M : ℕ, ∑ n ∈ Finset.range (m * M), ‖toeplitzEntry ω m φ n‖ ^ 2 ≤
      (Real.pi / (m : ℝ)) ^ 2 * ‖φ‖ ^ 2 := by
    intro M
    let trunc : ℕ → ℕ → ℂ := fun N n ↦
      let j := n / m
      (Complex.I / (m : ℂ)) *
        ((∑ k ∈ Finset.range j,
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))) -
         (∑ k ∈ Finset.range (M + N - j - 1),
            (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1))))
    have htrunc_tendsto : ∀ n ∈ Finset.range (m * M),
        Tendsto (fun N : ℕ ↦ ‖trunc N n‖ ^ 2) atTop (𝓝 (‖toeplitzEntry ω m φ n‖ ^ 2)) := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hjM : n / m < M := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hn)
      have hshift : Tendsto (fun N : ℕ ↦ M + N - n / m - 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
      have ht := ((toeplitz_tail_summable hω hm φ n).hasSum.tendsto_sum_nat).comp hshift
      have ht1 : Tendsto (fun _ : ℕ ↦ ∑ k ∈ Finset.range (n / m),
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1)))
          atTop (𝓝 (∑ k ∈ Finset.range (n / m),
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1)))) :=
        tendsto_const_nhds
      have ht2 := (ht1.sub ht).const_mul (Complex.I / (m : ℂ))
      exact (ht2.norm).pow 2
    have htrunc_le : ∀ N : ℕ,
        ∑ n ∈ Finset.range (m * M), ‖trunc N n‖ ^ 2 ≤ (Real.pi / (m : ℝ)) ^ 2 * ‖φ‖ ^ 2 := by
      intro N
      rw [sum_range_mul_eq_sum_sum]
      have hM2 : ∀ l ∈ Finset.range m,
          ∑ j ∈ Finset.range M, ‖trunc N (l + m * j)‖ ^ 2 ≤
            (Real.pi / (m : ℝ)) ^ 2 * ∑ r ∈ Finset.range (M + N), ‖φ (l + m * r)‖ ^ 2 := by
        intro l hl
        rw [Finset.mem_range] at hl
        let a : ℕ → ℂ := fun r ↦ (star ω) ^ r * φ (l + m * r)
        have hbound := discrete_hilbert_toeplitz_bound (M + N) a
        have hterm_eq : ∀ j ∈ Finset.range M,
            ‖trunc N (l + m * j)‖ ^ 2 =
              ((m : ℝ) ^ 2)⁻¹ *
                ‖∑ r ∈ Finset.range (M + N),
                  if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)‖ ^ 2 := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hdiv : (l + m * j) / m = j := by
            rw [Nat.add_mul_div_left l j hm, Nat.div_eq_of_lt hl, zero_add]
          have hval : trunc N (l + m * j) =
              ((Complex.I / (m : ℂ)) * ω ^ j) *
                (∑ r ∈ Finset.range (M + N),
                  if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)) := by
            dsimp only [trunc]
            rw [hdiv, mul_assoc]
            congr 1
            have h1 : M + N = (j + 1) + (M + N - j - 1) := by omega
            have hsplit :
                (∑ r ∈ Finset.range (M + N),
                  if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)) =
                (∑ r ∈ Finset.range j, a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)) +
                (∑ k ∈ Finset.range (M + N - j - 1),
                  a (j + 1 + k) / (-(((k + 1 : ℕ) : ℂ)))) := by
              conv_lhs => rw [h1, Finset.sum_range_add]
              rw [Finset.sum_range_succ]
              simp only [↓reduceIte, add_zero]
              congr 1
              · refine Finset.sum_congr rfl fun r hr ↦ ?_
                rw [Finset.mem_range] at hr; simp [hr.ne]
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hne : j + 1 + k ≠ j := by omega
                simp only [hne, ↓reduceIte]
                congr 1; push_cast; ring
            rw [hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
            have hpart1 :
                ∑ r ∈ Finset.range j, ω ^ j * (a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)) =
                ∑ k ∈ Finset.range j,
                  (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (l + m * j - m * (k + 1)) := by
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              have hidx : l + m * (j - 1 - k) = l + m * j - m * (k + 1) := by
                have : m * (j - 1 - k) + m * (k + 1) = m * j := by
                  rw [← mul_add]; congr 1; omega
                omega
              have hpow : ω ^ j * (star ω) ^ (j - 1 - k) = ω ^ (k + 1) := by
                have hj_eq : j = (k + 1) + (j - 1 - k) := by omega
                calc ω ^ j * (star ω) ^ (j - 1 - k)
                    = ω ^ ((k + 1) + (j - 1 - k)) * (star ω) ^ (j - 1 - k) := by rw [← hj_eq]
                  _ = ω ^ (k + 1) * ((ω * star ω) ^ (j - 1 - k)) := by
                        rw [pow_add, mul_assoc, mul_pow]
                  _ = ω ^ (k + 1) := by rw [hω_star, one_pow, mul_one]
              have hden : (((j : ℤ) - ((j - 1 - k : ℕ) : ℤ) : ℤ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by
                have : (j : ℤ) - ((j - 1 - k : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
                exact_mod_cast this
              calc ω ^ j * (a (j - 1 - k) / (((j : ℤ) - ((j - 1 - k : ℕ) : ℤ) : ℤ) : ℂ))
                  = ω ^ j * (((star ω) ^ (j - 1 - k) * φ (l + m * (j - 1 - k))) /
                      ((k + 1 : ℕ) : ℂ)) := by rw [hden]
                _ = (((k + 1 : ℕ) : ℂ)⁻¹) * (ω ^ j * (star ω) ^ (j - 1 - k)) *
                      φ (l + m * j - m * (k + 1)) := by rw [hidx]; ring
                _ = (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (l + m * j - m * (k + 1)) := by
                      rw [hpow]
            have hpart2 :
                ∑ k ∈ Finset.range (M + N - j - 1),
                  ω ^ j * (a (j + 1 + k) / (-(((k + 1 : ℕ) : ℂ)))) =
                -(∑ k ∈ Finset.range (M + N - j - 1),
                  (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (l + m * j + m * (k + 1))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hidx : l + m * (j + 1 + k) = l + m * j + m * (k + 1) := by ring
              have hpow : ω ^ j * (star ω) ^ (j + 1 + k) = (star ω) ^ (k + 1) := by
                rw [show j + 1 + k = j + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
                  hω_star, one_pow, one_mul]
              calc ω ^ j * (a (j + 1 + k) / (-(((k + 1 : ℕ) : ℂ))))
                  = -((((k + 1 : ℕ) : ℂ)⁻¹) * (ω ^ j * (star ω) ^ (j + 1 + k)) *
                      φ (l + m * j + m * (k + 1))) := by
                        change ω ^ j * (((star ω) ^ (j + 1 + k) * φ (l + m * (j + 1 + k))) /
                          (-(((k + 1 : ℕ) : ℂ)))) = _
                        rw [hidx]; ring
                _ = -((((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
                      φ (l + m * j + m * (k + 1))) := by rw [hpow]
            rw [hpart1, hpart2, ← sub_eq_add_neg]
          rw [hval, norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_natCast, norm_pow,
            hω, one_pow, mul_one, one_div, mul_pow, inv_pow]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
        have hsub : ∑ j ∈ Finset.range M,
              ‖∑ r ∈ Finset.range (M + N),
                if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)‖ ^ 2 ≤
            ∑ j ∈ Finset.range (M + N),
              ‖∑ r ∈ Finset.range (M + N),
                if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right M N))
            (fun _ _ _ ↦ sq_nonneg _)
        have hanorm : ∑ r ∈ Finset.range (M + N), ‖a r‖ ^ 2 =
            ∑ r ∈ Finset.range (M + N), ‖φ (l + m * r)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [a, hω]
        calc ((m : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range M,
              ‖∑ r ∈ Finset.range (M + N),
                if r = j then (0 : ℂ) else a r / (((j : ℤ) - (r : ℤ) : ℤ) : ℂ)‖ ^ 2
            ≤ ((m : ℝ) ^ 2)⁻¹ * (Real.pi ^ 2 * ∑ r ∈ Finset.range (M + N), ‖a r‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hsub.trans hbound) (by positivity)
          _ = (Real.pi / (m : ℝ)) ^ 2 * ∑ r ∈ Finset.range (M + N), ‖φ (l + m * r)‖ ^ 2 := by
              rw [hanorm, div_pow]; ring
      calc ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range M, ‖trunc N (l + m * j)‖ ^ 2
          ≤ ∑ l ∈ Finset.range m,
              ((Real.pi / (m : ℝ)) ^ 2 * ∑ r ∈ Finset.range (M + N), ‖φ (l + m * r)‖ ^ 2) :=
            Finset.sum_le_sum hM2
        _ = (Real.pi / (m : ℝ)) ^ 2 * ∑ n ∈ Finset.range (m * (M + N)), ‖φ n‖ ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact (sum_range_mul_eq_sum_sum m (M + N) (fun n ↦ ‖φ n‖ ^ 2)).symm
        _ ≤ (Real.pi / (m : ℝ)) ^ 2 * ‖φ‖ ^ 2 := by
            rw [ell2_norm_sq_eq_tsum]
            exact mul_le_mul_of_nonneg_left
              ((ell2_summable_norm_sq φ).sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (m * M), ‖trunc N n‖ ^ 2)
        atTop (𝓝 (∑ n ∈ Finset.range (m * M), ‖toeplitzEntry ω m φ n‖ ^ 2)) :=
      tendsto_sum_range_real (m * M) htrunc_tendsto
    exact le_of_tendsto hsum_tendsto (Eventually.of_forall htrunc_le)
  have hle_any : ∀ K : ℕ, ∑ n ∈ Finset.range K, ‖toeplitzEntry ω m φ n‖ ^ 2 ≤
      (Real.pi / (m : ℝ)) ^ 2 * ‖φ‖ ^ 2 := fun K ↦ by
    have hsub : K ≤ m * K := Nat.le_mul_of_pos_left K hm
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
      (fun _ _ _ ↦ sq_nonneg _)).trans (hpartial K)
  have hsumm : Summable (fun n : ℕ ↦ ‖toeplitzEntry ω m φ n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hle_any
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hle_any⟩

/-- Bounded discrete Hilbert–Toeplitz core operator on `ℓ²(ℕ)` with norm bound `π / m`. -/
@[expose]
def galaponMCore (ω : ℂ) (hω : ‖ω‖ = 1) (m : ℕ) (hm : 0 < m) : ell2 →L[ℂ] ell2 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        mkEll2 (toeplitzEntry ω m φ) (toeplitzEntry_summable_and_bound hω hm φ).1
      map_add' := fun φ ψ ↦ by
        ext n
        simp only [mkEll2_apply, lp.coeFn_add, Pi.add_apply, toeplitzEntry]
        have h1 : ∑ k ∈ Finset.range (n / m),
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * (φ (n - m * (k + 1)) + ψ (n - m * (k + 1))) =
            (∑ k ∈ Finset.range (n / m),
                (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1))) +
              (∑ k ∈ Finset.range (n / m),
                (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * ψ (n - m * (k + 1))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
              (φ (n + m * (k + 1)) + ψ (n + m * (k + 1))) =
            (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1))) +
              (∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * ψ (n + m * (k + 1))) := by
          rw [← (toeplitz_tail_summable hω hm φ n).tsum_add (toeplitz_tail_summable hω hm ψ n)]
          exact tsum_congr fun _ ↦ by ring
        rw [h1, h2]; ring
      map_smul' := fun c φ ↦ by
        ext n
        simp only [mkEll2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          toeplitzEntry]
        have h1 : ∑ k ∈ Finset.range (n / m),
            (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * (c * φ (n - m * (k + 1))) =
            c * ∑ k ∈ Finset.range (n / m),
              (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * φ (n - m * (k + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) *
              (c * φ (n + m * (k + 1))) =
            c * ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * φ (n + m * (k + 1)) := by
          rw [← tsum_mul_left]; refine tsum_congr fun _ ↦ by ring
        rw [h1, h2]; ring }
    (Real.pi / (m : ℝ))
    (fun φ ↦ by
      have hpm : 0 ≤ Real.pi / (m : ℝ) := by positivity
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hpm (norm_nonneg _)), ell2_norm_sq_eq_tsum,
        mul_pow]
      exact (toeplitzEntry_summable_and_bound hω hm φ).2)

/-- Coordinate evaluation of `galaponMCore`. -/
theorem galaponMCore_apply {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    (φ : ell2) (n : ℕ) :
    galaponMCore ω hω m hm φ n = toeplitzEntry ω m φ n := by
  simp [galaponMCore]

/-- Constant real scalar shift `(i / m) (log ω - log ω̄)` arising from `Log(ω 1 - L^m) -
Log(ω̄ 1 - (L*)^m)` for `‖ω‖ = 1`. -/
@[expose]
def omegaLogShiftScalar (ω : ℂ) (m : ℕ) : ℂ :=
  (Complex.I / (m : ℂ)) * (Complex.log ω - Complex.log (star ω))

theorem omegaLogShiftScalar_def (ω : ℂ) (m : ℕ) :
    omegaLogShiftScalar ω m =
      (Complex.I / (m : ℂ)) * (Complex.log ω - Complex.log (star ω)) := rfl

private lemma star_omegaLogShiftScalar {ω : ℂ} (hω : ‖ω‖ = 1) (m : ℕ) :
    star (omegaLogShiftScalar ω m) = omegaLogShiftScalar ω m := by
  unfold omegaLogShiftScalar
  have hre1 : (Complex.log ω).re = 0 := by rw [Complex.log_re, hω, Real.log_one]
  have hre2 : (Complex.log (star ω)).re = 0 := by
    rw [Complex.log_re, norm_star, hω, Real.log_one]
  have him : Complex.log ω - Complex.log (star ω) =
      (((Complex.log ω).im - (Complex.log (star ω)).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re, hre1, hre2, sub_self, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    · simp
  rw [him, Complex.star_def, map_mul, map_div₀, Complex.conj_I, map_natCast, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Bounded self-adjoint operator on `ℓ²(ℕ)` extending `opLOmega ω m` for `‖ω‖ = 1`, `m ≥ 1`. -/
@[expose]
def galaponMOp (ω : ℂ) (hω : ‖ω‖ = 1) (m : ℕ) (hm : 0 < m) : ell2 →L[ℂ] ell2 :=
  galaponMCore ω hω m hm + omegaLogShiftScalar ω m • ContinuousLinearMap.id ℂ ell2

theorem galaponMOp_def (ω : ℂ) (hω : ‖ω‖ = 1) (m : ℕ) (hm : 0 < m) :
    galaponMOp ω hω m hm =
      galaponMCore ω hω m hm + omegaLogShiftScalar ω m • ContinuousLinearMap.id ℂ ell2 := rfl

private lemma galaponMCore_xi_apply {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    galaponMCore ω hω m hm (xi a) b =
      if a < b ∧ (b - a) % m = 0 then
        (Complex.I / (m : ℂ)) * ((((b - a) / m : ℕ) : ℂ)⁻¹) * ω ^ ((b - a) / m)
      else if b < a ∧ (a - b) % m = 0 then
        -(Complex.I / (m : ℂ)) * ((((a - b) / m : ℕ) : ℂ)⁻¹) * (star ω) ^ ((a - b) / m)
      else 0 := by
  rw [galaponMCore_apply, toeplitzEntry]
  have hsum1 : ∑ k ∈ Finset.range (b / m),
      (((k + 1 : ℕ) : ℂ)⁻¹) * ω ^ (k + 1) * xi a (b - m * (k + 1)) =
      if a < b ∧ (b - a) % m = 0 then
        ((((b - a) / m : ℕ) : ℂ)⁻¹) * ω ^ ((b - a) / m)
      else 0 := by
    split_ifs with h
    · obtain ⟨hlt, hmod⟩ := h
      have hqpos : 0 < (b - a) / m := Nat.div_pos (by
        have hne : b - a ≠ 0 := by omega
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mod_eq_zero hmod)) hm
      let k₀ := (b - a) / m - 1
      have hk₀_eq : k₀ + 1 = (b - a) / m := Nat.sub_add_cancel hqpos
      have hmul_eq : m * (k₀ + 1) = b - a := by
        rw [hk₀_eq]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hk₀_mem : k₀ ∈ Finset.range (b / m) := by
        rw [Finset.mem_range]
        have : m * (k₀ + 1) ≤ b := by omega
        have : k₀ + 1 ≤ b / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using this)
        omega
      rw [Finset.sum_eq_single k₀]
      · rw [hmul_eq, show b - (b - a) = a by omega, xi_apply, hk₀_eq]; simp
      · intro k hk hne
        rw [Finset.mem_range] at hk
        have hne_idx : b - m * (k + 1) ≠ a := by
          intro heq
          have hm1 : m * (k + 1) ≤ b := by
            have := (Nat.le_div_iff_mul_le hm).mp (show k + 1 ≤ b / m by omega)
            linarith
          have : m * (k + 1) = m * (k₀ + 1) := by omega
          have := mul_left_cancel₀ hm.ne' this
          omega
        simp [xi_apply, hne_idx]
      · intro hnot; exact (hnot hk₀_mem).elim
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hne_idx : b - m * (k + 1) ≠ a := by
        intro heq
        have hm1 : m * (k + 1) ≤ b := by
          have := (Nat.le_div_iff_mul_le hm).mp (show k + 1 ≤ b / m by omega)
          linarith
        have hpos : 0 < m * (k + 1) := by positivity
        have hba : b - a = m * (k + 1) := by omega
        apply h
        exact ⟨by omega, by rw [hba, Nat.mul_mod_right]⟩
      simp [xi_apply, hne_idx]
  have hsum2 : ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * xi a (b + m * (k + 1)) =
      if b < a ∧ (a - b) % m = 0 then
        ((((a - b) / m : ℕ) : ℂ)⁻¹) * (star ω) ^ ((a - b) / m)
      else 0 := by
    split_ifs with h
    · obtain ⟨hlt, hmod⟩ := h
      have hqpos : 0 < (a - b) / m := Nat.div_pos (by
        have hne : a - b ≠ 0 := by omega
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mod_eq_zero hmod)) hm
      let k₀ := (a - b) / m - 1
      have hk₀_eq : k₀ + 1 = (a - b) / m := Nat.sub_add_cancel hqpos
      have hmul_eq : m * (k₀ + 1) = a - b := by
        rw [hk₀_eq]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [tsum_eq_single k₀]
      · rw [hmul_eq, show b + (a - b) = a by omega, xi_apply, hk₀_eq]; simp
      · intro k hne
        have hne_idx : b + m * (k + 1) ≠ a := by
          intro heq
          have : m * (k + 1) = m * (k₀ + 1) := by omega
          have := mul_left_cancel₀ hm.ne' this
          omega
        simp [xi_apply, hne_idx]
    · have hzero : ∀ k : ℕ,
          (((k + 1 : ℕ) : ℂ)⁻¹) * (star ω) ^ (k + 1) * xi a (b + m * (k + 1)) = 0 := fun k ↦ by
        have hne_idx : b + m * (k + 1) ≠ a := by
          intro heq
          have hpos : 0 < m * (k + 1) := by positivity
          have hab : a - b = m * (k + 1) := by omega
          apply h
          exact ⟨by omega, by rw [hab, Nat.mul_mod_right]⟩
        simp [xi_apply, hne_idx]
      simp_rw [hzero]; exact tsum_zero
  rw [hsum1, hsum2]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · simp

private lemma inner_galaponMCore_symm {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m)
    (φ ψ : ell2) :
    ⟪galaponMCore ω hω m hm φ, ψ⟫_ℂ = ⟪φ, galaponMCore ω hω m hm ψ⟫_ℂ := by
  have hbasis : ∀ a b : ℕ,
      ⟪galaponMCore ω hω m hm (xi a), xi b⟫_ℂ = ⟪xi a, galaponMCore ω hω m hm (xi b)⟫_ℂ := by
    intro a b
    rw [inner_apply_xi, inner_xi_apply, galaponMCore_xi_apply hω hm a b,
      galaponMCore_xi_apply hω hm b a]
    by_cases h1 : a < b ∧ (b - a) % m = 0
    · have h2 : ¬(b < a ∧ (a - b) % m = 0) := by omega
      simp [h1, h2]
      ring
    · by_cases h2 : b < a ∧ (a - b) % m = 0
      · simp [h1, h2]
        ring
      · simp [h1, h2]
  have hfin : ∀ φ' ∈ ell2Fin, ∀ ψ' ∈ ell2Fin,
      ⟪galaponMCore ω hω m hm φ', ψ'⟫_ℂ = ⟪φ', galaponMCore ω hω m hm ψ'⟫_ℂ := by
    intro φ' hφ'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ'
    · rintro _ ⟨a, rfl⟩ ψ' hψ'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ'
      · rintro _ ⟨b, rfl⟩; exact hbasis a b
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, map_add, inner_add_right, hx, hy]
      · intro c x _ hx; rw [inner_smul_right, map_smul, inner_smul_right, hx]
    · intro ψ' _; simp
    · intro x y _ _ hx hy ψ' hψ'
      rw [map_add, inner_add_left, inner_add_left, hx ψ' hψ', hy ψ' hψ']
    · intro c x _ hx ψ' hψ'
      rw [map_smul, inner_smul_left, inner_smul_left, hx ψ' hψ']
  have hcont_left : ∀ ψ' ∈ ell2Fin, ∀ x : ell2,
      ⟪galaponMCore ω hω m hm x, ψ'⟫_ℂ = ⟪x, galaponMCore ω hω m hm ψ'⟫_ℂ := fun ψ' hψ' ↦ by
    have hL : Continuous fun x : ell2 ↦ ⟪galaponMCore ω hω m hm x, ψ'⟫_ℂ :=
      (galaponMCore ω hω m hm).continuous.inner continuous_const
    have hR : Continuous fun x : ell2 ↦ ⟪x, galaponMCore ω hω m hm ψ'⟫_ℂ :=
      continuous_id.inner continuous_const
    exact fun x ↦ congrFun (hL.ext_on ell2Fin_dense hR fun y hy ↦ hfin y hy ψ' hψ') x
  have hL : Continuous fun y : ell2 ↦ ⟪galaponMCore ω hω m hm φ, y⟫_ℂ :=
    continuous_const.inner continuous_id
  have hR : Continuous fun y : ell2 ↦ ⟪φ, galaponMCore ω hω m hm y⟫_ℂ :=
    continuous_const.inner (galaponMCore ω hω m hm).continuous
  exact congrFun (hL.ext_on ell2Fin_dense hR fun y hy ↦ hcont_left y hy φ) ψ

/-- `galaponMOp ω hω m hm` is symmetric on all of `ℓ²(ℕ)`. -/
theorem inner_galaponMOp_symm {ω : ℂ} (hω : ‖ω‖ = 1) {m : ℕ} (hm : 0 < m) (φ ψ : ell2) :
    ⟪galaponMOp ω hω m hm φ, ψ⟫_ℂ = ⟪φ, galaponMOp ω hω m hm ψ⟫_ℂ := by
  change ⟪galaponMCore ω hω m hm φ + omegaLogShiftScalar ω m • φ, ψ⟫_ℂ =
    ⟪φ, galaponMCore ω hω m hm ψ + omegaLogShiftScalar ω m • ψ⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_galaponMCore_symm hω hm φ ψ]
  have hst := star_omegaLogShiftScalar hω m
  rw [Complex.star_def] at hst
  rw [hst]


end ToeplitzBounded

end Papers.arxiv_2404_12286

end
