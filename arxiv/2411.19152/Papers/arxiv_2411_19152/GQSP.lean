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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.FejerFourier

import Mathlib.Algebra.Polynomial.Div
import Papers.arxiv_2411_19152.FejerRiesz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Quantum Signal Processing, `SU(2)` Laurent Synthesis, and Theorem A3

This module proves:

- **Theorem A4 (`eq.R`, `main.tex:548-566`, Generalized Quantum Signal Processing)**:
  - `gqsp_theorem` (Motlagh–Wiebe Theorem 3): exact synthesis of any complementary polynomial pair
    `(P, Q)` of degree `≤ d` with `|P(e^{ix})|² + |Q(e^{ix})|² = 1` by a length-`d` GQSP circuit.
  - `gqsp_arbitrary_poly` (Motlagh–Wiebe Corollary 5): arbitrary `P` of degree `≤ d` with
    `|P(e^{ix})| ≤ 1` realized as the `(0, 0)` entry of a length-`d` GQSP circuit via `fejer_riesz`.
- **`SU(2)` Euler decomposition, 2-layer `x`-cancellation, and Laurent synthesis**:
  - `exists_euler_zyz_of_mem_su2`, `oneGateBlock_two_eq_su2`, `oneGateBlock_two_eq_one`,
    `oneGateBlock_append`, `oneGateBlock_pad_even`, `univariateFixedCircuit_eq_oneGateBlock`.
  - `su2_laurent_synthesis`: exact synthesis of any degree-`≤ L` symmetric Laurent polynomial
    `∑_{n=-L}^L c_n e^{i(2α)nx}` bounded by `1` via `univariateFixedCircuit α (2 * L)`.
- **Theorem A3 (`th.dru_fixed`, `main.tex:537-545`)**:
  - Public counterexample `not_universal_univariateFixed_twoPi` refuting the literal `2π` encoding
    on `[0, 1]` (via `f(x) = (1 + e^{2π i x}) / 2`, `L²`-error `≥ 1/2`).
  - Sharp repairs `universal_univariateFixed_pi` (`α = π` on `[0, 1]`) and
    `universal_univariateFixed_twoPi_halfInterval` (literal `α = 2π` on `[0, 1/2]`).
-/

public section

open scoped BigOperators ComplexConjugate Topology Polynomial Pointwise
open Complex Polynomial MeasureTheory

namespace Papers.arxiv_2411_19152

/-! ### Theorem A4: Generalized Quantum Signal Processing (`eq.R`, `main.tex:548-566`) -/

private lemma exists_gqsp_reduction_step (a0 b0 ad bd : ℂ)
    (horth : ad * conj a0 + bd * conj b0 = 0) :
    ∃ θ φ : ℝ,
      Complex.exp (-(I * φ)) * Real.cos θ * a0 + Real.sin θ * b0 = 0 ∧
      Complex.exp (-(I * φ)) * Real.sin θ * ad - Real.cos θ * bd = 0 := by
  by_cases htop : ad = 0 ∧ bd = 0
  · rcases htop with ⟨rfl, rfl⟩
    by_cases ha0 : a0 = 0
    · refine ⟨0, 0, ?_, ?_⟩ <;> simp [ha0]
    · set na : ℝ := ‖a0‖
      set nb : ℝ := ‖b0‖
      let r : ℝ := Real.sqrt (na ^ 2 + nb ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
        have : 0 < na ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
        nlinarith [sq_nonneg nb])
      have hcos_le : nb / r ≤ 1 := by
        rw [div_le_one hr_pos]
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg na])
      have hcos_nn : 0 ≤ nb / r := div_nonneg (norm_nonneg _) hr_pos.le
      let θ : ℝ := Real.arccos (nb / r)
      let φ : ℝ := a0.arg - b0.arg + Real.pi
      have hcos : Real.cos θ = nb / r := Real.cos_arccos (by linarith) hcos_le
      have hsin : Real.sin θ = na / r := by
        rw [Real.sin_arccos]
        have hsq : 1 - (nb / r) ^ 2 = (na / r) ^ 2 := by
          have hr2 : r ^ 2 = na ^ 2 + nb ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hr_pos.ne']
          linarith
        rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hr_pos.le)]
      refine ⟨θ, φ, ?_, by simp⟩
      have hpolar_a : a0 = (na : ℂ) * Complex.exp (a0.arg * I) :=
        (Complex.norm_mul_exp_arg_mul_I a0).symm
      have hpolar_b : b0 = (nb : ℂ) * Complex.exp (b0.arg * I) :=
        (Complex.norm_mul_exp_arg_mul_I b0).symm
      have hexp : Complex.exp (-(I * (φ : ℂ))) * Complex.exp (a0.arg * I) =
          -Complex.exp (b0.arg * I) := by
        rw [← Complex.exp_add]
        have harg : -(I * (φ : ℂ)) + (a0.arg : ℂ) * I = (b0.arg : ℂ) * I - Real.pi * I := by
          dsimp only [φ]; push_cast; ring
        rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]
        ring
      rw [hcos, hsin, hpolar_a, hpolar_b]
      calc Complex.exp (-(I * ↑φ)) * ↑(nb / r) * (↑na * Complex.exp (↑a0.arg * I)) +
            ↑(na / r) * (↑nb * Complex.exp (↑b0.arg * I))
          = (Complex.exp (-(I * ↑φ)) * Complex.exp (↑a0.arg * I)) *
              (↑(nb / r) * ↑na) + ↑(na / r) * ↑nb * Complex.exp (↑b0.arg * I) := by ring
        _ = (-Complex.exp (↑b0.arg * I)) * (↑(nb / r) * ↑na) +
              ↑(na / r) * ↑nb * Complex.exp (↑b0.arg * I) := by rw [hexp]
        _ = 0 := by push_cast; ring
  · set na : ℝ := ‖ad‖
    set nb : ℝ := ‖bd‖
    let r : ℝ := Real.sqrt (na ^ 2 + nb ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
      by_contra hle
      push Not at hle
      have h1 : na = 0 := by nlinarith [sq_nonneg na, sq_nonneg nb]
      have h2 : nb = 0 := by nlinarith [sq_nonneg na, sq_nonneg nb]
      exact htop ⟨norm_eq_zero.mp h1, norm_eq_zero.mp h2⟩)
    have hcos_le : na / r ≤ 1 := by
      rw [div_le_one hr_pos]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg nb])
    have hcos_nn : 0 ≤ na / r := div_nonneg (norm_nonneg _) hr_pos.le
    let θ : ℝ := Real.arccos (na / r)
    let φ : ℝ := ad.arg - bd.arg
    have hcos : Real.cos θ = na / r := Real.cos_arccos (by linarith) hcos_le
    have hsin : Real.sin θ = nb / r := by
      rw [Real.sin_arccos]
      have hsq : 1 - (na / r) ^ 2 = (nb / r) ^ 2 := by
        have hr2 : r ^ 2 = na ^ 2 + nb ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr_pos.ne']
        linarith
      rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hr_pos.le)]
    have hpolar_ad : ad = (na : ℂ) * Complex.exp (ad.arg * I) :=
      (Complex.norm_mul_exp_arg_mul_I ad).symm
    have hpolar_bd : bd = (nb : ℂ) * Complex.exp (bd.arg * I) :=
      (Complex.norm_mul_exp_arg_mul_I bd).symm
    have hexp_ad : Complex.exp (-(I * (φ : ℂ))) * Complex.exp (ad.arg * I) =
        Complex.exp (bd.arg * I) := by
      rw [← Complex.exp_add]
      congr 1; dsimp only [φ]; push_cast; ring
    refine ⟨θ, φ, ?_, ?_⟩
    · by_cases hbd0 : bd = 0
      · have had0 : ad ≠ 0 := fun h ↦ htop ⟨h, hbd0⟩
        rw [hbd0, zero_mul, add_zero, mul_eq_zero] at horth
        have ha0 : a0 = 0 := (_root_.map_eq_zero _).mp (horth.resolve_left had0)
        have hnb0 : nb = 0 := by simp [nb, hbd0]
        simp [ha0, hsin, hnb0]
      · by_cases had0 : ad = 0
        · rw [had0, zero_mul, zero_add, mul_eq_zero] at horth
          have hb0 : b0 = 0 := (_root_.map_eq_zero _).mp (horth.resolve_left hbd0)
          have hna0 : na = 0 := by simp [na, had0]
          simp [hb0, hcos, hna0]
        · have hconj_orth : conj ad * a0 + conj bd * b0 = 0 := by
            have := congr_arg conj horth
            simpa [map_add, map_mul] using this
          have hnbd : (nb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hbd0)
          have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have h1 : Complex.exp (-(I * (φ : ℂ))) * (Real.cos θ : ℂ) =
              conj ad * bd / ((r : ℂ) * (nb : ℂ)) := by
            have hcad : conj ad = (na : ℂ) * Complex.exp (-(ad.arg * I)) := by
              conv_lhs => rw [hpolar_ad]
              rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
                Complex.conj_ofReal, Complex.conj_I, mul_neg]
            have hexp2 : Complex.exp (-(I * (φ : ℂ))) =
                Complex.exp (-(ad.arg * I)) * Complex.exp (bd.arg * I) := by
              rw [← Complex.exp_add]; congr 1; dsimp only [φ]; push_cast; ring
            rw [hcos, hcad, hpolar_bd, hexp2]
            push_cast
            field_simp [hnbd, hrc]
          have h2 : (Real.sin θ : ℂ) = conj bd * bd / ((r : ℂ) * (nb : ℂ)) := by
            have hbb : conj bd * bd = (nb : ℂ) ^ 2 := by
              rw [Complex.conj_mul']
            rw [hsin, hbb, sq]
            push_cast
            field_simp [hnbd, hrc]
          rw [h1, h2]
          calc conj ad * bd / (↑r * ↑nb) * a0 + conj bd * bd / (↑r * ↑nb) * b0
              = bd / (↑r * ↑nb) * (conj ad * a0 + conj bd * b0) := by ring
            _ = 0 := by rw [hconj_orth, mul_zero]
    · rw [hcos, hsin, hpolar_ad, hpolar_bd]
      calc Complex.exp (-(I * ↑φ)) * ↑(nb / r) * (↑na * Complex.exp (↑ad.arg * I)) -
            ↑(na / r) * (↑nb * Complex.exp (↑bd.arg * I))
          = (Complex.exp (-(I * ↑φ)) * Complex.exp (↑ad.arg * I)) *
              (↑(nb / r) * ↑na) - ↑(na / r) * ↑nb * Complex.exp (↑bd.arg * I) := by ring
        _ = Complex.exp (↑bd.arg * I) * (↑(nb / r) * ↑na) -
              ↑(na / r) * ↑nb * Complex.exp (↑bd.arg * I) := by rw [hexp_ad]
        _ = 0 := by push_cast; ring

/-- **Theorem A4** (Generalized Quantum Signal Processing, Motlagh–Wiebe Theorem 3,
`main.tex:548-565`): for any polynomials `P, Q : ℂ[X]` of degree `≤ d` satisfying
`‖P(e^{iθ})‖² + ‖Q(e^{iθ})‖² = 1` for all `θ ∈ ℝ`, there exist `θ, φ : Fin (d + 1) → ℝ` and
`lam : ℝ` such that the length-`d` GQSP circuit has first column `(P(e^{ix}), Q(e^{ix}))`. -/
theorem gqsp_theorem (d : ℕ) (P Q : ℂ[X]) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hPQ : ∀ x : ℝ, ‖P.eval (Complex.exp (I * x))‖ ^ 2 + ‖Q.eval (Complex.exp (I * x))‖ ^ 2 = 1) :
    ∃ (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), ∀ x : ℝ,
      let W := matProd d (fun j ↦ gqspGate (θ j.succ) (φ j.succ) x) *
        gqspGate (θ 0) (φ 0) lam
      W 0 0 = P.eval (Complex.exp (I * x)) ∧ W 1 0 = Q.eval (Complex.exp (I * x)) := by
  induction d generalizing P Q with
  | zero =>
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hP)
    obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hQ)
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by simpa using hPQ 0
    have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
    let θ₀ : ℝ := Real.arccos ‖a‖
    let lam : ℝ := b.arg
    let φ₀ : ℝ := a.arg - b.arg
    have hcos : Real.cos θ₀ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
    have hsin : Real.sin θ₀ = ‖b‖ := by
      rw [Real.sin_arccos]
      have hsq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq (norm_nonneg b)]
    refine ⟨fun _ ↦ θ₀, fun _ ↦ φ₀, lam, fun x ↦ ?_⟩
    simp only [matProd_zero, one_mul, gqspGate_apply_00, gqspGate_apply_10, Polynomial.eval_C,
      hcos, hsin]
    constructor
    · have harg : I * ((φ₀ : ℂ) + (lam : ℂ)) = (a.arg : ℂ) * I := by
        dsimp only [φ₀, lam]; push_cast; ring
      rw [harg, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I a
    · have harg : I * (lam : ℂ) = (b.arg : ℂ) * I := by dsimp only [lam]; ring
      rw [harg, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I b
  | succ d ih =>
    have hpoly_id : P * polyStar (d + 1) P + Q * polyStar (d + 1) Q = X ^ (d + 1) := by
      apply poly_eq_of_eval_unitCircle
      intro x
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        polyStar_eval_exp hP, polyStar_eval_exp hQ, Polynomial.eval_pow, Polynomial.eval_X]
      have hPnorm : P.eval (Complex.exp (I * x)) * conj (P.eval (Complex.exp (I * x))) =
          ((‖P.eval (Complex.exp (I * x))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hQnorm : Q.eval (Complex.exp (I * x)) * conj (Q.eval (Complex.exp (I * x))) =
          ((‖Q.eval (Complex.exp (I * x))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hsum : ((‖P.eval (Complex.exp (I * x))‖ ^ 2 : ℝ) : ℂ) +
          ((‖Q.eval (Complex.exp (I * x))‖ ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast hPQ x
      calc P.eval (Complex.exp (I * x)) *
              (Complex.exp (I * x) ^ (d + 1) * conj (P.eval (Complex.exp (I * x)))) +
            Q.eval (Complex.exp (I * x)) *
              (Complex.exp (I * x) ^ (d + 1) * conj (Q.eval (Complex.exp (I * x))))
          = Complex.exp (I * x) ^ (d + 1) *
              (P.eval (Complex.exp (I * x)) * conj (P.eval (Complex.exp (I * x))) +
               Q.eval (Complex.exp (I * x)) * conj (Q.eval (Complex.exp (I * x)))) := by ring
        _ = Complex.exp (I * x) ^ (d + 1) := by rw [hPnorm, hQnorm, hsum, mul_one]
    have hcoeff_top : P.coeff (d + 1) * conj (P.coeff 0) +
        Q.coeff (d + 1) * conj (Q.coeff 0) = 0 := by
      have hc := congr_arg (fun f : ℂ[X] ↦ f.coeff (2 * (d + 1))) hpoly_id
      have hrhs : (X ^ (d + 1) : ℂ[X]).coeff (2 * (d + 1)) = 0 := by
        rw [Polynomial.coeff_X_pow]
        simp [show 2 * (d + 1) ≠ d + 1 by omega]
      have hmul_top : ∀ {R : ℂ[X]}, R.natDegree ≤ d + 1 →
          (R * polyStar (d + 1) R).coeff (2 * (d + 1)) = R.coeff (d + 1) * conj (R.coeff 0) := by
        intro R hR
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single (d + 1)]
        · have hsub : 2 * (d + 1) - (d + 1) = d + 1 := by omega
          rw [hsub, polyStar_coeff (d + 1) R le_rfl, Nat.sub_self]
        · intro k hk hkne
          have hk_le : k ≤ 2 * (d + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hgt : d + 1 < k
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR hgt), zero_mul]
          · have hgt2 : d + 1 < 2 * (d + 1) - k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (polyStar_natDegree_le (d + 1) R) hgt2), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [Polynomial.coeff_add, hmul_top hP, hmul_top hQ, hrhs] at hc
      exact hc
    obtain ⟨θ_top, φ_top, hkill0, hkilltop⟩ :=
      exists_gqsp_reduction_step (P.coeff 0) (Q.coeff 0) (P.coeff (d + 1)) (Q.coeff (d + 1))
        hcoeff_top
    let P_new : ℂ[X] := C (Complex.exp (-(I * φ_top)) * Real.cos θ_top) * P +
      C (Real.sin θ_top : ℂ) * Q
    let Q' : ℂ[X] := C (Complex.exp (-(I * φ_top)) * Real.sin θ_top) * P -
      C (Real.cos θ_top : ℂ) * Q
    have hP_new_0 : P_new.coeff 0 = 0 := by
      simp only [P_new, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      exact hkill0
    obtain ⟨P', hP'_eq⟩ : ∃ P' : ℂ[X], P_new = X * P' := Polynomial.X_dvd_iff.mpr hP_new_0
    have hP_new_deg : P_new.natDegree ≤ d + 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hP)
                ((Polynomial.natDegree_C_mul_le _ _).trans hQ))
    have hP'_deg : P'.natDegree ≤ d := by
      by_cases h0 : P' = 0
      · simp [h0]
      · have hdeg := congr_arg Polynomial.natDegree hP'_eq
        rw [Polynomial.natDegree_X_mul h0] at hdeg
        omega
    have hQ'_deg : Q'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hk1 : k = d + 1
      · subst hk1
        simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        exact hkilltop
      · have hgt : d + 1 < k := by omega
        simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt),
          mul_zero, sub_zero]
    have hstep_vec : ∀ x : ℝ,
        Complex.exp (I * x) * P'.eval (Complex.exp (I * x)) =
          Complex.exp (-(I * φ_top)) * Real.cos θ_top * P.eval (Complex.exp (I * x)) +
            Real.sin θ_top * Q.eval (Complex.exp (I * x)) ∧
        Q'.eval (Complex.exp (I * x)) =
          Complex.exp (-(I * φ_top)) * Real.sin θ_top * P.eval (Complex.exp (I * x)) -
            Real.cos θ_top * Q.eval (Complex.exp (I * x)) := by
      intro x
      constructor
      · have h := congr_arg (fun f : ℂ[X] ↦ f.eval (Complex.exp (I * x))) hP'_eq
        simpa [P_new] using h.symm
      · simp [Q']
    have hPQ' : ∀ x : ℝ,
        ‖P'.eval (Complex.exp (I * x))‖ ^ 2 + ‖Q'.eval (Complex.exp (I * x))‖ ^ 2 = 1 := by
      intro x
      have hnorm_P' : ‖P'.eval (Complex.exp (I * x))‖ =
          ‖Complex.exp (I * x) * P'.eval (Complex.exp (I * x))‖ := by
        rw [norm_mul, mul_comm I (x : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hnorm_P', (hstep_vec x).1, (hstep_vec x).2]
      have hsq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * conj z).re := fun z ↦ by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hsq, hsq, ← Complex.add_re]
      have hexp_mul : Complex.exp (-(I * φ_top)) * Complex.exp (I * φ_top) = 1 := by
        rw [← Complex.exp_add]; simp
      have hconj_e : conj (Complex.exp (-(I * φ_top))) = Complex.exp (I * φ_top) := by
        rw [← Complex.exp_conj]; simp
      set p := P.eval (Complex.exp (I * x))
      set q := Q.eval (Complex.exp (I * x))
      set e := Complex.exp (-(I * φ_top))
      have hec : e * conj e = 1 := by dsimp only [e]; rw [hconj_e, hexp_mul]
      have hcs : (Real.cos θ_top : ℂ) ^ 2 + (Real.sin θ_top : ℂ) ^ 2 = 1 := by
        norm_cast; linarith [Real.sin_sq_add_cos_sq θ_top]
      have halg : (e * Real.cos θ_top * p + Real.sin θ_top * q) *
            conj (e * Real.cos θ_top * p + Real.sin θ_top * q) +
          (e * Real.sin θ_top * p - Real.cos θ_top * q) *
            conj (e * Real.sin θ_top * p - Real.cos θ_top * q) =
          p * conj p + q * conj q := by
        simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
        calc (e * ↑(Real.cos θ_top) * p + ↑(Real.sin θ_top) * q) *
              (conj e * ↑(Real.cos θ_top) * conj p + ↑(Real.sin θ_top) * conj q) +
            (e * ↑(Real.sin θ_top) * p - ↑(Real.cos θ_top) * q) *
              (conj e * ↑(Real.sin θ_top) * conj p - ↑(Real.cos θ_top) * conj q)
            = (e * conj e) * ((Real.cos θ_top : ℂ) ^ 2 + (Real.sin θ_top : ℂ) ^ 2) * (p * conj p) +
              ((Real.cos θ_top : ℂ) ^ 2 + (Real.sin θ_top : ℂ) ^ 2) * (q * conj q) := by ring
          _ = p * conj p + q * conj q := by rw [hec, hcs]; ring
      rw [halg, Complex.add_re, ← hsq p, ← hsq q]
      exact hPQ x
    obtain ⟨θ', φ', lam, hih⟩ := ih P' Q' hP'_deg hQ'_deg hPQ'
    let θ_ext : Fin (d + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) θ' θ_top
    let φ_ext : Fin (d + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) φ' φ_top
    refine ⟨θ_ext, φ_ext, lam, fun x ↦ ?_⟩
    set W_prev := matProd d (fun j ↦ gqspGate (θ' j.succ) (φ' j.succ) x) *
      gqspGate (θ' 0) (φ' 0) lam
    have hW_eq :
        matProd (d + 1) (fun j ↦ gqspGate (θ_ext j.succ) (φ_ext j.succ) x) *
          gqspGate (θ_ext 0) (φ_ext 0) lam =
        gqspGate θ_top φ_top x * W_prev := by
      simp only [matProd_succ, Matrix.mul_assoc, θ_ext, φ_ext]
      have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
      have h0 : (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc := rfl
      rw [hlast, Fin.snoc_last, Fin.snoc_last, h0, Fin.snoc_castSucc, Fin.snoc_castSucc]
      congr 2
      congr 1
      ext j
      have hjs : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hjs, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [hW_eq]
    obtain ⟨hW0, hW1⟩ := hih x
    have hexp_cancel : Complex.exp (I * φ_top) * Complex.exp (-(I * φ_top)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hcs : (Real.cos θ_top : ℂ) ^ 2 + (Real.sin θ_top : ℂ) ^ 2 = 1 := by
      norm_cast; linarith [Real.sin_sq_add_cos_sq θ_top]
    constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, gqspGate_apply_00, gqspGate_apply_01]
      dsimp only [W_prev]
      rw [hW0, hW1]
      have hmul_exp : Complex.exp (I * (↑φ_top + ↑x)) * ↑(Real.cos θ_top) *
            P'.eval (Complex.exp (I * x)) =
          Complex.exp (I * ↑φ_top) * ↑(Real.cos θ_top) *
            (Complex.exp (I * ↑x) * P'.eval (Complex.exp (I * x))) := by
        rw [mul_add, Complex.exp_add]; ring
      rw [hmul_exp, (hstep_vec x).1, (hstep_vec x).2]
      calc Complex.exp (I * ↑φ_top) * ↑(Real.cos θ_top) *
              (Complex.exp (-(I * ↑φ_top)) * ↑(Real.cos θ_top) * P.eval (Complex.exp (I * x)) +
                ↑(Real.sin θ_top) * Q.eval (Complex.exp (I * x))) +
            Complex.exp (I * ↑φ_top) * ↑(Real.sin θ_top) *
              (Complex.exp (-(I * ↑φ_top)) * ↑(Real.sin θ_top) * P.eval (Complex.exp (I * x)) -
                ↑(Real.cos θ_top) * Q.eval (Complex.exp (I * x)))
          = (Complex.exp (I * ↑φ_top) * Complex.exp (-(I * ↑φ_top))) *
              ((Real.cos θ_top : ℂ) ^ 2 + (Real.sin θ_top : ℂ) ^ 2) *
              P.eval (Complex.exp (I * x)) := by ring
        _ = P.eval (Complex.exp (I * x)) := by rw [hexp_cancel, hcs]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, gqspGate_apply_10, gqspGate_apply_11]
      dsimp only [W_prev]
      rw [hW0, hW1]
      have hmul_exp : Complex.exp (I * ↑x) * ↑(Real.sin θ_top) * P'.eval (Complex.exp (I * x)) =
          ↑(Real.sin θ_top) * (Complex.exp (I * ↑x) * P'.eval (Complex.exp (I * x))) := by ring
      rw [hmul_exp, (hstep_vec x).1, (hstep_vec x).2]
      calc ↑(Real.sin θ_top) *
              (Complex.exp (-(I * ↑φ_top)) * ↑(Real.cos θ_top) * P.eval (Complex.exp (I * x)) +
                ↑(Real.sin θ_top) * Q.eval (Complex.exp (I * x))) +
            -↑(Real.cos θ_top) *
              (Complex.exp (-(I * ↑φ_top)) * ↑(Real.sin θ_top) * P.eval (Complex.exp (I * x)) -
                ↑(Real.cos θ_top) * Q.eval (Complex.exp (I * x)))
          = ((Real.cos θ_top : ℂ) ^ 2 + (Real.sin θ_top : ℂ) ^ 2) *
              Q.eval (Complex.exp (I * x)) := by ring
        _ = Q.eval (Complex.exp (I * x)) := by rw [hcs, one_mul]

/-- **Motlagh–Wiebe Corollary 5** (`main.tex:566`): any polynomial `P : ℂ[X]` of degree `≤ d`
with `‖P(e^{ix})‖ ≤ 1` for all `x ∈ ℝ` is realized as the `(0, 0)` entry of a length-`d` GQSP
circuit. -/
theorem gqsp_arbitrary_poly (d : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ d)
    (hP1 : ∀ x : ℝ, ‖P.eval (Complex.exp (I * x))‖ ≤ 1) :
    ∃ (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), ∀ x : ℝ,
      (matProd d (fun j ↦ gqspGate (θ j.succ) (φ j.succ) x) *
        gqspGate (θ 0) (φ 0) lam) 0 0 = P.eval (Complex.exp (I * x)) := by
  obtain ⟨Q, hQ, hPQ⟩ := fejer_riesz hP hP1
  obtain ⟨θ, φ, lam, hW⟩ := gqsp_theorem d P Q hP hQ hPQ
  exact ⟨θ, φ, lam, fun x ↦ (hW x).1⟩

/-! ### `SU(2)` Euler Decomposition, 2-Layer `x`-Cancellation, and Laurent Synthesis -/

/-- Z-Y-Z Euler decomposition of every `U ∈ SU(2)` as `rotZ a * rotY b * rotZ c`. -/
theorem exists_euler_zyz_of_mem_su2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ a b c : ℝ, U = rotZ a * rotY b * rotZ c := by
  obtain ⟨h01, h11, hnorm⟩ := su2_entries hU
  have h00_le : ‖U 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (U 0 0), sq_nonneg ‖U 1 0‖]
  have hnorm01 : ‖U 0 1‖ = ‖U 1 0‖ := by rw [h01, norm_neg, Complex.norm_conj]
  let b : ℝ := Real.arccos ‖U 0 0‖
  let a : ℝ := ((U 0 0).arg + (U 0 1).arg) / 2
  let c : ℝ := ((U 0 0).arg - (U 0 1).arg) / 2
  have hcos : Real.cos b = ‖U 0 0‖ := Real.cos_arccos (by linarith [norm_nonneg (U 0 0)]) h00_le
  have hsin : Real.sin b = ‖U 0 1‖ := by
    rw [Real.sin_arccos, hnorm01]
    have hsq : 1 - ‖U 0 0‖ ^ 2 = ‖U 1 0‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg (U 1 0))]
  have h00_eq : Complex.exp (I * (a + c)) * Real.cos b = U 0 0 := by
    have harg : I * ((a : ℂ) + (c : ℂ)) = ((U 0 0).arg : ℂ) * I := by
      dsimp only [a, c]; push_cast; ring
    rw [harg, hcos, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (U 0 0)
  have h01_eq : Complex.exp (I * (a - c)) * Real.sin b = U 0 1 := by
    have harg : I * ((a : ℂ) - (c : ℂ)) = ((U 0 1).arg : ℂ) * I := by
      dsimp only [a, c]; push_cast; ring
    rw [harg, hsin, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (U 0 1)
  refine ⟨a, b, c, ?_⟩
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00, rotZ_apply_01, rotZ_apply_10,
      rotY_apply_00, zero_mul, mul_zero, add_zero]
    rw [← h00_eq, mul_add, Complex.exp_add]
    ring
  | 0, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00, rotZ_apply_01, rotZ_apply_11,
      rotY_apply_01, zero_mul, mul_zero, add_zero, zero_add]
    rw [← h01_eq, mul_sub, Complex.exp_sub, Complex.exp_neg]
    ring
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00, rotZ_apply_10, rotZ_apply_11,
      rotY_apply_10, zero_mul, mul_zero, add_zero, zero_add]
    have h10_eq : U 1 0 = -conj (U 0 1) := by
      rw [h01, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, neg_neg]
    rw [h10_eq, ← h01_eq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
    have hexp : Complex.exp (-(I * (a : ℂ))) * Complex.exp (I * (c : ℂ)) =
        Complex.exp (-I * ((a : ℂ) - (c : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    symm
    calc Complex.exp (-(I * ↑a)) * -↑(Real.sin b) * Complex.exp (I * ↑c)
        = -(Complex.exp (-(I * ↑a)) * Complex.exp (I * ↑c) * ↑(Real.sin b)) := by ring
      _ = -(Complex.exp (-I * (↑a - ↑c)) * ↑(Real.sin b)) := by rw [hexp]
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_01, rotZ_apply_10, rotZ_apply_11,
      rotY_apply_11, zero_mul, mul_zero, zero_add]
    rw [h11, ← h00_eq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
    have hexp : Complex.exp (-(I * (a : ℂ))) * Complex.exp (-(I * (c : ℂ))) =
        Complex.exp (-I * ((a : ℂ) + (c : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    symm
    calc Complex.exp (-(I * ↑a)) * ↑(Real.cos b) * Complex.exp (-(I * ↑c))
        = Complex.exp (-(I * ↑a)) * Complex.exp (-(I * ↑c)) * ↑(Real.cos b) := by ring
      _ = Complex.exp (-I * (↑a + ↑c)) * ↑(Real.cos b) := by rw [hexp]

/-- **2-layer `x`-cancellation**: every `U ∈ SU(2)` can be realized exactly (independent of `x`
and `α`) by a 2-layer `oneGateBlock α 2`. -/
theorem oneGateBlock_two_eq_su2 (α : ℝ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ θ φ : Fin 2 → ℝ, ∀ x : ℝ, oneGateBlock α 2 θ φ x = U := by
  have hV : U * rotY (-(Real.pi / 2)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    mul_mem hU (rotY_mem_specialUnitaryGroup _)
  obtain ⟨a, b, c, hV_eq⟩ := exists_euler_zyz_of_mem_su2 hV
  refine ⟨![c, a], ![Real.pi / 2, b], fun x ↦ ?_⟩
  rw [oneGateBlock_eq_matProd, matProd_succ, matProd_succ, matProd_zero, Matrix.mul_one]
  change (rotZ a * rotY b * rotZ (α * x)) * (rotZ c * rotY (Real.pi / 2) * rotZ (α * x)) = U
  calc (rotZ a * rotY b * rotZ (α * x)) * (rotZ c * rotY (Real.pi / 2) * rotZ (α * x))
      = rotZ a * rotY b * (rotZ (α * x) * rotZ c) * (rotY (Real.pi / 2) * rotZ (α * x)) := by
          simp only [Matrix.mul_assoc]
    _ = rotZ a * rotY b * rotZ (α * x + c) * (rotZ (-(α * x)) * rotY (Real.pi / 2)) := by
          rw [← rotZ_add, rotY_pi_div_two_mul_rotZ]
    _ = rotZ a * rotY b * (rotZ (α * x + c) * rotZ (-(α * x))) * rotY (Real.pi / 2) := by
          simp only [Matrix.mul_assoc]
    _ = rotZ a * rotY b * rotZ c * rotY (Real.pi / 2) := by
          rw [← rotZ_add, show α * x + c + -(α * x) = c by ring]
    _ = (U * rotY (-(Real.pi / 2))) * rotY (Real.pi / 2) := by rw [← hV_eq]
    _ = U := by rw [Matrix.mul_assoc, ← rotY_add, neg_add_cancel, rotY_zero, Matrix.mul_one]

/-- Exact 2-layer identity `oneGateBlock α 2` independent of `x` and `α`. -/
theorem oneGateBlock_two_eq_one (α : ℝ) :
    ∃ θ φ : Fin 2 → ℝ, ∀ x : ℝ, oneGateBlock α 2 θ φ x = 1 :=
  oneGateBlock_two_eq_su2 α (one_mem _)

/-- Concatenation of two `oneGateBlock`s of lengths `N₁` and `N₂`. -/
theorem oneGateBlock_append (α : ℝ) {N₁ N₂ : ℕ} (θ₁ φ₁ : Fin N₁ → ℝ) (θ₂ φ₂ : Fin N₂ → ℝ) :
    ∃ θ φ : Fin (N₁ + N₂) → ℝ, ∀ x : ℝ,
      oneGateBlock α (N₁ + N₂) θ φ x = oneGateBlock α N₂ θ₂ φ₂ x * oneGateBlock α N₁ θ₁ φ₁ x := by
  refine ⟨Fin.append θ₁ θ₂, Fin.append φ₁ φ₂, fun x ↦ ?_⟩
  simp only [oneGateBlock_eq_matProd, matProd_add, Fin.append_left, Fin.append_right]

/-- Padding any `oneGateBlock α N` by `2 * k` additional layers without changing its value. -/
theorem oneGateBlock_pad_even (α : ℝ) {N : ℕ} (k : ℕ) (θ φ : Fin N → ℝ) :
    ∃ θ' φ' : Fin (N + 2 * k) → ℝ, ∀ x : ℝ,
      oneGateBlock α (N + 2 * k) θ' φ' x = oneGateBlock α N θ φ x := by
  induction k with
  | zero => exact ⟨θ, φ, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨θk, φk, hk⟩ := ih
    obtain ⟨θid, φid, hid⟩ := oneGateBlock_two_eq_one α
    obtain ⟨θ', φ', h'⟩ := oneGateBlock_append α θk φk θid φid
    have heq : (N + 2 * k) + 2 = N + 2 * (k + 1) := by omega
    let e : Fin (N + 2 * (k + 1)) ≃ Fin ((N + 2 * k) + 2) := finCongr heq.symm
    refine ⟨fun i ↦ θ' (e i), fun i ↦ φ' (e i), fun x ↦ ?_⟩
    rw [oneGateBlock_eq_matProd,
      matProd_cast heq (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (α * x)),
      ← oneGateBlock_eq_matProd, h' x, hid x, one_mul, hk x]

/-- Absorbing the trailing `rotZ θ₀ * rotY φ₀ * rotZ lam` of a `univariateFixedCircuit α L` into
a pure `oneGateBlock α (L + 2)` of length `L + 2`. -/
theorem univariateFixedCircuit_eq_oneGateBlock (α : ℝ) (L : ℕ)
    (θ φ : Fin L → ℝ) (θ₀ φ₀ lam : ℝ) :
    ∃ θ' φ' : Fin (L + 2) → ℝ, ∀ x : ℝ,
      oneGateBlock α (L + 2) θ' φ' x = univariateFixedCircuit α L θ φ θ₀ φ₀ lam x := by
  have htrail : rotZ θ₀ * rotY φ₀ * rotZ lam ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup _) (rotY_mem_specialUnitaryGroup _))
      (rotZ_mem_specialUnitaryGroup _)
  obtain ⟨θ2, φ2, h2⟩ := oneGateBlock_two_eq_su2 α htrail
  obtain ⟨θ', φ', h'⟩ := oneGateBlock_append α θ2 φ2 θ φ
  have hcomm : 2 + L = L + 2 := Nat.add_comm 2 L
  let e : Fin (L + 2) ≃ Fin (2 + L) := finCongr hcomm.symm
  refine ⟨fun i ↦ θ' (e i), fun i ↦ φ' (e i), fun x ↦ ?_⟩
  rw [oneGateBlock_eq_matProd,
    matProd_cast hcomm (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (α * x)),
    ← oneGateBlock_eq_matProd, h' x, h2 x, univariateFixedCircuit_eq]

/-- **`SU(2)` Laurent-polynomial synthesis** (bridging GQSP Theorem A4 to `univariateFixedCircuit`):
for any frequency `α : ℝ`, degree `L : ℕ`, and symmetric Laurent polynomial
`P(x) = ∑_{n=-L}^L c_n e^{i (2α) n x}` bounded in modulus by `1` for all `x ∈ ℝ`, there exist
angles for `univariateFixedCircuit α (2 * L)` whose `(0, 0)` entry equals `P(x)` identically. -/
theorem su2_laurent_synthesis (α : ℝ) (L : ℕ) (c : ℤ → ℂ)
    (hbd : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc (-(L : ℤ)) L, c n * Complex.exp (I * n * t)‖ ≤ 1) :
    ∃ (θ φ : Fin (2 * L) → ℝ) (θ₀ φ₀ lam : ℝ), ∀ x : ℝ,
      circuitOutput (univariateFixedCircuit α (2 * L) θ φ θ₀ φ₀ lam x) =
        ∑ n ∈ Finset.Icc (-(L : ℤ)) L, c n * Complex.exp (I * (2 * α) * n * x) := by
  let P : ℂ[X] := ∑ k ∈ Finset.range (2 * L + 1), C (c ((k : ℤ) - L)) * X ^ k
  have hP_deg : P.natDegree ≤ 2 * L := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP_eval : ∀ t : ℝ,
      P.eval (Complex.exp (I * t)) =
        Complex.exp (I * L * t) *
          ∑ n ∈ Finset.Icc (-(L : ℤ)) L, c n * Complex.exp (I * n * t) := by
    intro t
    dsimp only [P]
    change Polynomial.evalRingHom (Complex.exp (I * t))
      (∑ k ∈ Finset.range (2 * L + 1), C (c ((k : ℤ) - L)) * X ^ k) = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - L) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro n hn
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      refine ⟨(n + L).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, ← Complex.exp_nat_mul]
      calc c ((k : ℤ) - L) * Complex.exp ((k : ℂ) * (I * t))
          = c ((k : ℤ) - L) *
              (Complex.exp (I * L * t) * Complex.exp (I * (((k : ℤ) - L : ℤ) : ℂ) * t)) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = Complex.exp (I * L * t) *
              (c ((k : ℤ) - L) * Complex.exp (I * (((k : ℤ) - L : ℤ) : ℂ) * t)) := by ring
  have hP1 : ∀ t : ℝ, ‖P.eval (Complex.exp (I * t))‖ ≤ 1 := by
    intro t
    rw [hP_eval t, norm_mul]
    have hnorm : ‖Complex.exp (I * L * t)‖ = 1 := by
      have : I * (L : ℂ) * (t : ℂ) = ((L * t : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, one_mul]
    exact hbd t
  obtain ⟨θg, φg, lamg, hWg⟩ := gqsp_arbitrary_poly (2 * L) P hP_deg hP1
  let θ_rot : Fin (2 * L) → ℝ := fun j ↦ φg j.succ / 2 - Real.pi / 2
  let φ_rot : Fin (2 * L) → ℝ := fun j ↦ θg j.succ
  let θ₀_base : ℝ := φg 0 / 2 - Real.pi / 2
  let φ₀_base : ℝ := θg 0
  let lam_base : ℝ := lamg / 2
  let ψ : ℝ :=
    (2 * L + 1 : ℕ) * (Real.pi / 2) + ((∑ j : Fin (2 * L), φg j.succ) + φg 0 + lamg) / 2
  have hphase_eq : ∀ t : ℝ,
      matProd (2 * L) (fun j ↦ gqspGate (θg j.succ) (φg j.succ) t) *
        gqspGate (θg 0) (φg 0) lamg =
      (Complex.exp (I * L * t) * Complex.exp (I * ψ)) •
        (matProd (2 * L) (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (t / 2)) *
          (rotZ θ₀_base * rotY φ₀_base * rotZ lam_base)) := by
    intro t
    have hstep : ∀ (n : ℕ) (a b : Fin n → ℝ),
        matProd n (fun j ↦ gqspGate (a j) (b j) t) =
          (I ^ n * Complex.exp (I * (((∑ j : Fin n, b j) + n * t) / 2))) •
            matProd n (fun j ↦ rotZ (b j / 2 - Real.pi / 2) * rotY (a j) * rotZ (t / 2)) := by
      intro n a b
      induction n with
      | zero => simp [matProd_zero]
      | succ n ih =>
        simp only [matProd_succ]
        rw [gqspGate_eq_phase_mul_rotZ_rotY_rotZ,
          ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc),
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [pow_succ', Fin.sum_univ_castSucc]
        have hexp_mul :
            Complex.exp (I * ((b (Fin.last n) + t) / 2)) *
              Complex.exp (I * (((∑ j : Fin n, b j.castSucc) + n * t) / 2)) =
            Complex.exp (I * (((((∑ j : Fin n, b j.castSucc) + b (Fin.last n) : ℝ) : ℂ) +
              ((n + 1 : ℕ) : ℂ) * t) / 2)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc I * Complex.exp (I * ((b (Fin.last n) + t) / 2)) *
              (I ^ n * Complex.exp (I * (((∑ j : Fin n, b j.castSucc) + n * t) / 2)))
            = (I * I ^ n) * (Complex.exp (I * ((b (Fin.last n) + t) / 2)) *
                Complex.exp (I * (((∑ j : Fin n, b j.castSucc) + n * t) / 2))) := by ring
          _ = (I * I ^ n) * Complex.exp (I * (((((∑ j : Fin n, b j.castSucc) +
                b (Fin.last n) : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ) * t) / 2)) := by rw [hexp_mul]
    rw [hstep (2 * L) (fun j ↦ θg j.succ) (fun j ↦ φg j.succ),
      gqspGate_eq_phase_mul_rotZ_rotY_rotZ (θg 0) (φg 0) lamg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hI : I = Complex.exp (I * (Real.pi / 2)) := by
      rw [mul_comm I, Complex.exp_mul_I]; simp
    have hIpow : I ^ (2 * L) * I =
        Complex.exp (I * (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2))) := by
      conv_lhs => rw [← pow_succ, hI, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    calc I ^ (2 * L) *
            Complex.exp (I * (((∑ j : Fin (2 * L), φg j.succ) + (2 * L : ℕ) * t) / 2)) *
          (I * Complex.exp (I * ((φg 0 + lamg) / 2)))
        = (I ^ (2 * L) * I) *
            (Complex.exp (I * (((∑ j : Fin (2 * L), φg j.succ) + (2 * L : ℕ) * t) / 2)) *
              Complex.exp (I * ((φg 0 + lamg) / 2))) := by ring
      _ = Complex.exp (I * (((2 * L + 1 : ℕ) : ℝ) * (Real.pi / 2))) *
            (Complex.exp (I * (((∑ j : Fin (2 * L), φg j.succ) + (2 * L : ℕ) * t) / 2)) *
              Complex.exp (I * ((φg 0 + lamg) / 2))) := by rw [hIpow]
      _ = Complex.exp (I * L * t) * Complex.exp (I * ψ) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            dsimp only [ψ]
            push_cast
            ring
  cases L with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, ψ + θ₀_base, φ₀_base, lam_base, fun x ↦ ?_⟩
    have hW := hWg (2 * α * x)
    rw [hphase_eq (2 * α * x), hP_eval (2 * α * x)] at hW
    simp only [Nat.mul_zero, CharP.cast_eq_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      matProd_zero, Matrix.smul_apply, smul_eq_mul] at hW
    rw [circuitOutput_eq, univariateFixedCircuit_eq, oneGateBlock_eq_matProd, matProd_zero,
      one_mul, rotZ_add, Matrix.mul_assoc, Matrix.mul_assoc]
    have hrot00 :
        (rotZ ψ * (rotZ θ₀_base * (rotY φ₀_base * rotZ lam_base))) 0 0 =
        Complex.exp (I * ψ) * (rotZ θ₀_base * rotY φ₀_base * rotZ lam_base) 0 0 := by
      rw [← Matrix.mul_assoc (rotZ θ₀_base)]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00, rotZ_apply_01, zero_mul,
        add_zero]
    rw [hrot00, hW]
    simp
  | succ L =>
    let K : ℕ := 2 * (L + 1)
    let lastIdx : Fin K := ⟨K - 1, by omega⟩
    let θ_final : Fin K → ℝ := fun j ↦ if j = lastIdx then ψ + θ_rot j else θ_rot j
    refine ⟨θ_final, φ_rot, θ₀_base, φ₀_base, lam_base, fun x ↦ ?_⟩
    have hcircuit_eq :
        univariateFixedCircuit α K θ_final φ_rot θ₀_base φ₀_base lam_base x =
        rotZ ψ *
          (matProd K (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (2 * α * x / 2)) *
            (rotZ θ₀_base * rotY φ₀_base * rotZ lam_base)) := by
      have hhalf : (2 * α * x) / 2 = α * x := by ring
      simp_rw [hhalf]
      have hprod_eq :
          matProd K (fun j ↦ rotZ (θ_final j) * rotY (φ_rot j) * rotZ (α * x)) =
          rotZ ψ * matProd K (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (α * x)) := by
        change matProd ((2 * L + 1) + 1)
            (fun j ↦ rotZ (θ_final j) * rotY (φ_rot j) * rotZ (α * x)) =
          rotZ ψ * matProd ((2 * L + 1) + 1)
            (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (α * x))
        conv_lhs => rw [matProd_succ]
        conv_rhs => rw [matProd_succ]
        have hlast_eq : Fin.last (2 * L + 1) = lastIdx := Fin.ext (by simp [lastIdx, K]; omega)
        have hne_cast : ∀ i : Fin (2 * L + 1), i.castSucc ≠ lastIdx := fun i h ↦ by
          have := congr_arg Fin.val h
          simp only [Fin.val_castSucc, lastIdx, K] at this
          omega
        have htail : matProd (2 * L + 1)
              (fun i ↦ rotZ (θ_final i.castSucc) * rotY (φ_rot i.castSucc) * rotZ (α * x)) =
            matProd (2 * L + 1)
              (fun i ↦ rotZ (θ_rot i.castSucc) * rotY (φ_rot i.castSucc) * rotZ (α * x)) := by
          congr 1
          funext i
          simp only [θ_final, hne_cast i, ↓reduceIte]
        rw [htail, hlast_eq]
        simp only [θ_final, ↓reduceIte, rotZ_add, Matrix.mul_assoc]
      rw [univariateFixedCircuit_eq, oneGateBlock_eq_matProd, hprod_eq, Matrix.mul_assoc]
    have hW := hWg (2 * α * x)
    rw [hphase_eq (2 * α * x), hP_eval (2 * α * x)] at hW
    simp only [Matrix.smul_apply, smul_eq_mul] at hW
    have h00_mul :
        (rotZ ψ * (matProd K (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (2 * α * x / 2)) *
          (rotZ θ₀_base * rotY φ₀_base * rotZ lam_base))) 0 0 =
        Complex.exp (I * ψ) *
          (matProd K (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (2 * α * x / 2)) *
            (rotZ θ₀_base * rotY φ₀_base * rotZ lam_base)) 0 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, rotZ_apply_00, rotZ_apply_01, zero_mul,
        add_zero]
    rw [circuitOutput_eq, hcircuit_eq, h00_mul]
    have hcancel : Complex.exp (I * ↑(L + 1) * ↑(2 * α * x)) ≠ 0 := Complex.exp_ne_zero _
    have heq : Complex.exp (I * ↑(L + 1) * ↑(2 * α * x)) *
        (Complex.exp (I * ψ) *
          (matProd K (fun j ↦ rotZ (θ_rot j) * rotY (φ_rot j) * rotZ (2 * α * x / 2)) *
            (rotZ θ₀_base * rotY φ₀_base * rotZ lam_base)) 0 0) =
        Complex.exp (I * ↑(L + 1) * ↑(2 * α * x)) *
          ∑ n ∈ Finset.Icc (-((L + 1 : ℕ) : ℤ)) (L + 1),
            c n * Complex.exp (I * n * ↑(2 * α * x)) := by
      rw [← mul_assoc]; exact hW
    have hres := mul_left_cancel₀ hcancel heq
    rw [hres]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2
    push_cast
    ring

/-! ### Theorem A3: Univariate Fixed Re-Uploading (`th.dru_fixed`, `main.tex:537-545`) -/

/-- Family of univariate circuit output functions `h_L(x) = ⟨0 | U_L^f(x) | 0⟩` with encoding
frequency `α` (`eq.dru_fixed`, `main.tex:540-544`). -/
def univariateFixedFamily (α : ℝ) (L : ℕ) : Set (ℝ → ℂ) :=
  {h | ∃ (θ φ : Fin L → ℝ) (θ₀ φ₀ lam : ℝ),
    h = fun x ↦ circuitOutput (univariateFixedCircuit α L θ φ θ₀ φ₀ lam x)}

/-- Public counterexample to the literal `2π`-encoding statement of Theorem A3
(`th.dru_fixed`, `main.tex:537-545`): the smooth function `f(x) = (1 + e^{2π i x}) / 2` satisfies
`|f(x)|² ≤ 1` everywhere, yet its `L²([0, 1])` distance from EVERY `univariateFixedCircuit (2 * π)`
of ANY depth `L` is at least `1 / 2`. -/
theorem not_universal_univariateFixed_twoPi :
    let f : ℝ → ℂ := fun x ↦ (1 + Complex.exp (2 * Real.pi * I * x)) / 2
    Continuous f ∧ (∀ x : ℝ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∀ (L : ℕ) (h : ℝ → ℂ), h ∈ univariateFixedFamily (2 * Real.pi) L →
        (1 / 2 : ℝ) ≤
          Real.sqrt (∫ x, ‖f x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  intro f
  have hf_cont : Continuous f := by fun_prop
  have hf_bd : ∀ x : ℝ, ‖f x‖ ^ 2 ≤ 1 := by
    intro x
    have hnorm : ‖f x‖ ≤ 1 := by
      dsimp only [f]
      rw [norm_div, Complex.norm_ofNat]
      have hexp : ‖Complex.exp (2 * Real.pi * I * x)‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have htri : ‖1 + Complex.exp (2 * Real.pi * I * x)‖ ≤ 2 := by
        calc ‖1 + Complex.exp (2 * Real.pi * I * x)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * Real.pi * I * x)‖ := norm_add_le _ _
          _ = 2 := by rw [norm_one, hexp]; norm_num
      linarith
    nlinarith [norm_nonneg (f x)]
  refine ⟨hf_cont, hf_bd, fun L h hh ↦ ?_⟩
  obtain ⟨θ, φ, θ₀, φ₀, lam, rfl⟩ := hh
  let hfun : ℝ → ℂ :=
    fun x ↦ circuitOutput (univariateFixedCircuit (2 * Real.pi) L θ φ θ₀ φ₀ lam x)
  have hh_cont : Continuous hfun := by
    have hmat : Continuous (univariateFixedCircuit (2 * Real.pi) L θ φ θ₀ φ₀ lam) := by
      have hmp : ∀ (n : ℕ) (M : Fin n → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
          (∀ j, Continuous (M j)) → Continuous (fun x ↦ matProd n (fun j ↦ M j x)) := by
        intro n M hM
        induction n with
        | zero => simp_rw [matProd_zero]; exact continuous_const
        | succ n ih =>
          simp_rw [matProd_succ]
          exact (hM (Fin.last n)).mul (ih (fun j ↦ M j.castSucc) (fun j ↦ hM j.castSucc))
      have heq : univariateFixedCircuit (2 * Real.pi) L θ φ θ₀ φ₀ lam = fun x ↦
          matProd L (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (2 * Real.pi * x)) *
            (rotZ θ₀ * rotY φ₀ * rotZ lam) := by
        funext x; rw [univariateFixedCircuit_eq, oneGateBlock_eq_matProd]
      rw [heq]
      refine (hmp L (fun j x ↦ rotZ (θ j) * rotY (φ j) * rotZ (2 * Real.pi * x))
        (fun j ↦ continuous_const.mul (continuous_rotZ.comp (continuous_const.mul continuous_id)))
        ).mul continuous_const
    have heq_out : hfun = fun x ↦ univariateFixedCircuit (2 * Real.pi) L θ φ θ₀ φ₀ lam x 0 0 :=
      funext fun x ↦ circuitOutput_eq _
    rw [heq_out]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hmat)
  have hh_half : ∀ x : ℝ, hfun (x + 1 / 2) = ((-1 : ℂ) ^ L) * hfun x := by
    intro x
    simp only [hfun, circuitOutput_eq, univariateFixedCircuit_twoPi_add_half, Matrix.smul_apply,
      smul_eq_mul]
  have hf_half : ∀ x : ℝ, f (x + 1 / 2) = (1 - Complex.exp (2 * Real.pi * I * x)) / 2 := by
    intro x
    dsimp only [f]
    have hexp : Complex.exp (2 * Real.pi * I * ↑(x + 1 / 2)) =
        -Complex.exp (2 * Real.pi * I * x) := by
      have harg : 2 * (Real.pi : ℂ) * I * ((x + 1 / 2 : ℝ) : ℂ) =
          2 * Real.pi * I * x + Real.pi * I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [hexp]
    ring
  have hpair_ge : ∀ x : ℝ,
      (1 / 2 : ℝ) ≤ ‖f x - hfun x‖ ^ 2 + ‖f (x + 1 / 2) - hfun (x + 1 / 2)‖ ^ 2 := by
    intro x
    have hsq_add : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
      have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
    have hsq_sub : ∀ u v : ℂ, ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
      have h := hsq_add u (-v)
      simpa [sub_eq_add_neg] using h
    rw [hh_half x]
    rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hpow : (-1 : ℂ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hpow, one_mul]
      have hsub := hsq_sub (f x - hfun x) (f (x + 1 / 2) - hfun x)
      have hdiff :
          (f x - hfun x) - (f (x + 1 / 2) - hfun x) = Complex.exp (2 * Real.pi * I * x) := by
        rw [hf_half x]; dsimp only [f]; ring
      rw [hdiff] at hsub
      have hexp : ‖Complex.exp (2 * Real.pi * I * x)‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp] at hsub
      linarith
    · have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow, neg_one_mul, sub_neg_eq_add]
      have hadd := hsq_add (f x - hfun x) (f (x + 1 / 2) + hfun x)
      have hsum : (f x - hfun x) + (f (x + 1 / 2) + hfun x) = 1 := by
        rw [hf_half x]; dsimp only [f]; ring
      rw [hsum, norm_one] at hadd
      linarith
  have hint_ge :
      (1 / 4 : ℝ) ≤ ∫ x, ‖f x - hfun x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hcont_g : Continuous (fun x : ℝ ↦ ‖f x - hfun x‖ ^ 2) := ((hf_cont.sub hh_cont).norm).pow 2
    have hIcc_eq : ∫ x in Set.Icc (0 : ℝ) 1, ‖f x - hfun x‖ ^ 2 =
        ∫ x in (0 : ℝ)..(1 : ℝ), ‖f x - hfun x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hIcc_eq, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable 0 (1 / 2)) (hcont_g.intervalIntegrable (1 / 2) 1)]
    have hshift : ∫ x in (1 / 2 : ℝ)..(1 : ℝ), ‖f x - hfun x‖ ^ 2 =
        ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ‖f (x + 1 / 2) - hfun (x + 1 / 2)‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_add_right (fun x ↦ ‖f x - hfun x‖ ^ 2) (1 / 2 : ℝ)
        (a := 0) (b := 1 / 2)
      norm_num at h
      exact h.symm
    have hcont_shift : Continuous (fun x : ℝ ↦ ‖f (x + 1 / 2) - hfun (x + 1 / 2)‖ ^ 2) :=
      hcont_g.comp (continuous_id.add continuous_const)
    rw [hshift, ← intervalIntegral.integral_add (hcont_g.intervalIntegrable 0 (1 / 2))
      (hcont_shift.intervalIntegrable 0 (1 / 2))]
    calc (1 / 4 : ℝ) = ∫ _x in (0 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ) := by simp; norm_num
      _ ≤ ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
            (‖f x - hfun x‖ ^ 2 + ‖f (x + 1 / 2) - hfun (x + 1 / 2)‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            ((hcont_g.add hcont_shift).intervalIntegrable 0 (1 / 2)) (fun x _ ↦ hpair_ge x)
  calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (∫ x, ‖f x - hfun x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) :=
        Real.sqrt_le_sqrt hint_ge

private noncomputable def projUnitDisk (z : ℂ) : ℂ :=
  z / ((max 1 ‖z‖ : ℝ) : ℂ)

private lemma continuous_projUnitDisk : Continuous projUnitDisk := by
  unfold projUnitDisk
  refine continuous_id.div (Complex.continuous_ofReal.comp
    (continuous_const.max continuous_norm)) fun z ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (by linarith [le_max_left (1 : ℝ) ‖z‖])

private lemma norm_projUnitDisk_le (z : ℂ) : ‖projUnitDisk z‖ ≤ 1 := by
  unfold projUnitDisk
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _)),
    div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right 1 ‖z‖

private lemma norm_sub_projUnitDisk_le {w z : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w - projUnitDisk z‖ ≤ ‖w - z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · have hmax : max 1 ‖z‖ = 1 := max_eq_left hz
    simp [projUnitDisk, hmax]
  · push Not at hz
    have hmax : max 1 ‖z‖ = ‖z‖ := max_eq_right hz.le
    have hr_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz
    let u : ℂ := z / (‖z‖ : ℂ)
    have hproj : projUnitDisk z = u := by simp [projUnitDisk, hmax, u]
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self hr_pos.ne']
    have hz_eq : z = (‖z‖ : ℂ) * u := by
      dsimp only [u]; exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos.ne')).symm
    have hre_le : (w * conj u).re ≤ 1 := by
      calc (w * conj u).re ≤ ‖w * conj u‖ := Complex.re_le_norm _
        _ = ‖w‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ 1 * 1 := mul_le_mul hw hu_norm.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsq_diff : ‖w - z‖ ^ 2 - ‖w - u‖ ^ 2 =
        (‖z‖ - 1) * (‖z‖ + 1 - 2 * (w * conj u).re) := by
      have hnorm_sq : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * conj b).re := by
        intro a b
        have h := Complex.mul_conj' (a - b)
        have hre := congr_arg Complex.re h
        simp only [← Complex.ofReal_pow, Complex.ofReal_re, map_sub, sub_mul, mul_sub,
          Complex.sub_re] at hre
        have hba : (b * conj a).re = (a * conj b).re := by
          have := Complex.conj_re (a * conj b)
          simp [mul_comm]
        have ha : (a * conj a).re = ‖a‖ ^ 2 := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hb : (b * conj b).re = ‖b‖ ^ 2 := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      rw [hnorm_sq w z, hnorm_sq w u, hu_norm, one_pow]
      have hwu : (w * conj z).re = ‖z‖ * (w * conj u).re := by
        conv_lhs => rw [hz_eq]
        rw [map_mul, Complex.conj_ofReal]
        have : w * ((‖z‖ : ℂ) * conj u) = (‖z‖ : ℂ) * (w * conj u) := by ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hwu]
      ring
    have hge : 0 ≤ ‖w - z‖ ^ 2 - ‖w - u‖ ^ 2 := by
      rw [hsq_diff]
      exact mul_nonneg (by linarith) (by linarith)
    rw [hproj]
    nlinarith [norm_nonneg (w - u), norm_nonneg (w - z)]

private lemma continuous_memLp_Icc {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hB x hx

private lemma l2_sqrt_triangle {μ : Measure ℝ} {f g h : ℝ → ℂ}
    (hfg : MemLp (fun x ↦ f x - g x) 2 μ) (hgh : MemLp (fun x ↦ g x - h x) 2 μ) :
    Real.sqrt (∫ x, ‖f x - h x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x - h x‖ ^ 2 ∂μ) := by
  let u : Lp ℂ 2 μ := hfg.toLp _
  let v : Lp ℂ 2 μ := hgh.toLp _
  have hnorm_eq : ∀ {w : ℝ → ℂ} (hw : MemLp w 2 μ),
      ‖hw.toLp w‖ = Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) := by
    intro w hw
    have h1 : ‖hw.toLp w‖ ^ 2 = RCLike.re (inner ℂ (hw.toLp w) (hw.toLp w)) :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (hw.toLp w)).symm
    rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)] at h1
    have h2 : ∫ x, RCLike.re (inner ℂ ((hw.toLp w) x) ((hw.toLp w) x)) ∂μ =
        ∫ x, ‖w x‖ ^ 2 ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with x hx
      rw [hx]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (w x)
    rw [h2] at h1
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hfh_mem : MemLp (fun x ↦ f x - h x) 2 μ := by
    have heq : (fun x ↦ f x - h x) = (fun x ↦ (f x - g x) + (g x - h x)) := by
      funext x; ring
    rw [heq]
    exact hfg.add hgh
  have huv : u + v = hfh_mem.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, hfg.coeFn_toLp, hgh.coeFn_toLp, hfh_mem.coeFn_toLp]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
    ring
  rw [← hnorm_eq hfh_mem, ← huv, ← hnorm_eq hfg, ← hnorm_eq hgh]
  exact norm_add_le u v

/-- Monotonicity of even-depth `univariateFixedFamily α (2 * L)` via exact 2-layer
`x`-cancellation. -/
theorem univariateFixedFamily_two_mono (α : ℝ) (L : ℕ) :
    univariateFixedFamily α (2 * L) ⊆ univariateFixedFamily α (2 * (L + 1)) := by
  rintro h ⟨θ, φ, θ₀, φ₀, lam, rfl⟩
  obtain ⟨θid, φid, hid⟩ := oneGateBlock_two_eq_one α
  obtain ⟨θ', φ', h'⟩ := oneGateBlock_append α θ φ θid φid
  have heq : 2 * L + 2 = 2 * (L + 1) := by omega
  let e : Fin (2 * (L + 1)) ≃ Fin (2 * L + 2) := finCongr heq.symm
  refine ⟨fun i ↦ θ' (e i), fun i ↦ φ' (e i), θ₀, φ₀, lam, funext fun x ↦ ?_⟩
  have hblk : oneGateBlock α (2 * (L + 1)) (fun i ↦ θ' (e i)) (fun i ↦ φ' (e i)) x =
      oneGateBlock α (2 * L) θ φ x := by
    rw [oneGateBlock_eq_matProd,
      matProd_cast heq (fun j ↦ rotZ (θ' j) * rotY (φ' j) * rotZ (α * x)),
      ← oneGateBlock_eq_matProd, h' x, hid x, one_mul]
  simp only [circuitOutput_eq, univariateFixedCircuit_eq, hblk]

/-- Sharp repair (a) of **Theorem A3** (`th.dru_fixed`, `main.tex:537-545`): replacing the
encoding frequency `2π` with `π` makes the even-depth sequence
`L ↦ univariateFixedFamily Real.pi (2 * L)` `L²([0, 1])`-universal for all square-integrable
`f : ℝ → ℂ` with `|f(x)|² ≤ 1` on `[0, 1]`. -/
theorem universal_univariateFixed_pi :
    IsUniversalL2 (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun L ↦ univariateFixedFamily Real.pi (2 * L))
      {f : ℝ → ℂ | MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalL2_iff]
  refine ⟨univariateFixedFamily_two_mono Real.pi, fun f ⟨hf_mem, hf_bd⟩ ε hε ↦ ?_⟩
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp_vol : MeasurePreserving e1 volume volume := MeasureTheory.volume_preserving_funUnique _ _
  have hpre_Icc : e1 ⁻¹' Set.Icc (0 : ℝ) 1 = unitCubeSet 1 := by
    ext x
    simp only [Set.mem_preimage, e1, MeasurableEquiv.funUnique_apply, unitCubeSet_eq_pi,
      Set.mem_univ_pi, Fin.forall_fin_one]
    rfl
  have hmp_cube :
      MeasurePreserving e1 (unitCubeMeasure 1) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [unitCubeMeasure_eq_restrict, ← hpre_Icc]
    exact hmp_vol.restrict_preimage measurableSet_Icc
  let f1 : (Fin 1 → ℝ) → ℂ := fun x ↦ f (e1 x)
  have hf1_mem : MemLp f1 2 (unitCubeMeasure 1) := hf_mem.comp_measurePreserving hmp_cube
  have hfour := isUniversalL2_iff.mp (fourier_universal_L2 1)
  obtain ⟨K, q1, ⟨c, rfl⟩, _, hfq1⟩ := hfour.2 f1 hf1_mem (ε / 2) (half_pos hε)
  let q : ℝ → ℂ := fun x ↦ fourierSumInt K c (fun _ ↦ x)
  have hq_cont : Continuous q := by
    have hq_eq : q = fun x : ℝ ↦
        ∑ n ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc (-(K : ℤ)) K),
          c n * Complex.exp (2 * Real.pi * I * ∑ k : Fin 1, (n k : ℂ) * (x : ℂ)) :=
      funext fun x ↦ fourierSumInt_eq K c (fun _ ↦ x)
    rw [hq_eq]
    fun_prop
  have hq_per : Function.Periodic q 1 := by
    intro x
    simp only [q, fourierSumInt_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    simp only [Fin.sum_univ_one]
    have harg : 2 * (Real.pi : ℂ) * I * ((n 0 : ℂ) * ((x + 1 : ℝ) : ℂ)) =
        2 * Real.pi * I * ((n 0 : ℂ) * (x : ℂ)) + (n 0 : ℤ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfq_eq :
      ∫ x, ‖f x - q x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫ x, ‖f1 x - fourierSumInt K c x‖ ^ 2 ∂unitCubeMeasure 1 := by
    symm
    have heq : (fun x : Fin 1 → ℝ ↦ ‖f1 x - fourierSumInt K c x‖ ^ 2) =
        fun x ↦ (fun y : ℝ ↦ ‖f y - q y‖ ^ 2) (e1 x) := by
      funext x
      have hx : (fun _ : Fin 1 ↦ e1 x) = x := funext fun i ↦ by fin_cases i; rfl
      simp [f1, q, hx]
    rw [heq]
    exact hmp_cube.integral_comp' (g := fun y : ℝ ↦ ‖f y - q y‖ ^ 2)
  let g_real : ℝ → ℂ := fun x ↦ projUnitDisk (q x)
  have hg_per : Function.Periodic g_real 1 := fun x ↦ by simp [g_real, hq_per x]
  have hg_real_cont : Continuous g_real := continuous_projUnitDisk.comp hq_cont
  let g : AddCircle (1 : ℝ) → ℂ := hg_per.lift
  have hg_cont : Continuous g := continuous_quot_lift _ hg_real_cont
  have hg_bd : ∀ t : AddCircle (1 : ℝ), ‖g t‖ ≤ 1 := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H x =>
      simp only [g, Function.Periodic.lift_coe, g_real]
      exact norm_projUnitDisk_le (q x)
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨N₀, hN₀⟩ := fejer_tendstoUniformly hg_cont (ε / 2) (half_pos hε)
  let N : ℕ := N₀
  let d : ℤ → ℂ := fun n ↦
    (((N + 1 - n.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourierCoeff g n
  have hces_eq : ∀ x : ℝ,
      cesaroMean N g (x : AddCircle (1 : ℝ)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * Complex.exp (I * (2 * Real.pi) * n * x) := by
    intro x
    rw [cesaroMean_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [d, fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 2
    ring
  have hd_bd : ∀ t : ℝ, ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * Complex.exp (I * n * t)‖ ≤ 1 := by
    intro t
    have hrew : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * Complex.exp (I * n * t) =
        cesaroMean N g ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hces_eq]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast
      field_simp [h2pi]
    rw [hrew]
    exact norm_cesaroMean_le N hg_cont hg_bd _
  obtain ⟨θ, φ, θ₀, φ₀, lam, hcirc⟩ := su2_laurent_synthesis Real.pi N d hd_bd
  let h : ℝ → ℂ := fun x ↦ circuitOutput (univariateFixedCircuit Real.pi (2 * N) θ φ θ₀ φ₀ lam x)
  have hh_eq : ∀ x : ℝ, h x = cesaroMean N g (x : AddCircle (1 : ℝ)) := fun x ↦ by
    dsimp only [h]
    rw [hcirc x, ← hces_eq x]
  have hh_cont : Continuous h := by
    have hfun : h = fun x : ℝ ↦
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, d n * Complex.exp (I * (2 * Real.pi) * n * x) :=
      funext fun x ↦ (hh_eq x).trans (hces_eq x)
    rw [hfun]
    fun_prop
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hg_mem : MemLp g_real 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    continuous_memLp_Icc hg_real_cont
  have hh_mem : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    continuous_memLp_Icc hh_cont
  have hq_mem : MemLp q 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    continuous_memLp_Icc hq_cont
  refine ⟨N, h, ⟨θ, φ, θ₀, φ₀, lam, rfl⟩,
    (hf_mem.sub hh_mem).integrable_norm_pow (by norm_num), ?_⟩
  have hfg_le : Real.sqrt (∫ x, ‖f x - g_real x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
      ε / 2 := by
    have hint_le :
        ∫ x, ‖f x - g_real x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
        ∫ x, ‖f x - q x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      refine MeasureTheory.integral_mono_ae ((hf_mem.sub hg_mem).integrable_norm_pow (by norm_num))
        ((hf_mem.sub hq_mem).integrable_norm_pow (by norm_num)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hfx : ‖f x‖ ≤ 1 := by
        have h1 := hf_bd x hx
        nlinarith [norm_nonneg (f x)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projUnitDisk_le (z := q x) hfx) 2
    calc Real.sqrt (∫ x, ‖f x - g_real x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
        ≤ Real.sqrt (∫ x, ‖f x - q x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) :=
          Real.sqrt_le_sqrt hint_le
      _ = Real.sqrt (∫ x, ‖f1 x - fourierSumInt K c x‖ ^ 2 ∂unitCubeMeasure 1) := by rw [hfq_eq]
      _ ≤ ε / 2 := hfq1
  have hgh_le : Real.sqrt (∫ x, ‖g_real x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
      ε / 2 := by
    have hint_le :
        ∫ x, ‖g_real x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ (ε / 2) ^ 2 := by
      calc ∫ x, ‖g_real x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))
          ≤ ∫ _x, (ε / 2) ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have h1 := hN₀ N le_rfl (x : AddCircle (1 : ℝ))
            rw [hh_eq x]
            have hgx : g (x : AddCircle (1 : ℝ)) = g_real x := by
              simp [g, Function.Periodic.lift_coe]
            rw [hgx, norm_sub_rev] at h1
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (ε / 2) ^ 2 := by
            simp [MeasureTheory.integral_const, Measure.real, Real.volume_Icc]
    calc Real.sqrt (∫ x, ‖g_real x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
        ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = ε / 2 := Real.sqrt_sq (half_pos hε).le
  calc Real.sqrt (∫ x, ‖f x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
      ≤ Real.sqrt (∫ x, ‖f x - g_real x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) +
        Real.sqrt (∫ x, ‖g_real x - h x‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) :=
        l2_sqrt_triangle (hf_mem.sub hg_mem) (hg_mem.sub hh_mem)
    _ ≤ ε / 2 + ε / 2 := add_le_add hfg_le hgh_le
    _ = ε := add_halves ε

/-- Sharp repair (b) of **Theorem A3** (`th.dru_fixed`, `main.tex:537-545`): keeping the literal
`2π` encoding frequency, the even-depth family `L ↦ univariateFixedFamily (2 * π) (2 * L)` is
`L²([0, 1/2])`-universal for all square-integrable `f : ℝ → ℂ` with `|f(x)|² ≤ 1` on `[0, 1/2]`. -/
theorem universal_univariateFixed_twoPi_halfInterval :
    IsUniversalL2 (volume.restrict (Set.Icc (0 : ℝ) (1 / 2)))
      (fun L ↦ univariateFixedFamily (2 * Real.pi) (2 * L))
      {f : ℝ → ℂ | MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalL2_iff]
  refine ⟨univariateFixedFamily_two_mono (2 * Real.pi), fun f ⟨hf_mem, hf_bd⟩ ε hε ↦ ?_⟩
  let f2 : ℝ → ℂ := fun y ↦ f (y / 2)
  have hscale : ∀ (g : ℝ → ℝ),
      ∫ x in Set.Icc (0 : ℝ) (1 / 2), g (2 * x) =
        (1 / 2 : ℝ) * ∫ y in Set.Icc (0 : ℝ) 1, g y := by
    intro g
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h := intervalIntegral.smul_integral_comp_mul_left (f := g) (a := (0 : ℝ)) (b := 1 / 2)
      (2 : ℝ)
    simp only [smul_eq_mul] at h
    have h0 : (2 : ℝ) * 0 = 0 := by norm_num
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h0, h1] at h
    linarith
  have hf2_mem : MemLp f2 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hm : Measurable (fun y : ℝ ↦ y / 2) := measurable_id.div_const 2
    have hmap : Measure.map (fun y : ℝ ↦ y / 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
        (2 : ENNReal) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) := by
      ext s hs
      rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
      have hpre : (fun y : ℝ ↦ y / 2) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
          (2 : ℝ) • (s ∩ Set.Icc (0 : ℝ) (1 / 2)) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_smul_set, smul_eq_mul]
        constructor
        · rintro ⟨hy, h0, h1⟩
          exact ⟨y / 2, ⟨hy, by linarith, by linarith⟩, by ring⟩
        · rintro ⟨z, ⟨hz, h0, h1⟩, rfl⟩
          exact ⟨by simpa using hz, by linarith, by linarith⟩
      rw [hpre, Measure.addHaar_smul]
      simp
    have hsm : MemLp f 2 ((2 : ENNReal) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) :=
      hf_mem.smul_measure (by simp)
    rw [← hmap] at hsm
    exact hsm.comp_of_map hm.aemeasurable
  have hf2_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f2 y‖ ^ 2 ≤ 1 := fun y hy ↦
    hf_bd (y / 2) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpi := isUniversalL2_iff.mp universal_univariateFixed_pi
  obtain ⟨L, h1, ⟨θ, φ, θ₀, φ₀, lam, rfl⟩, _, hf2h⟩ :=
    hpi.2 f2 ⟨hf2_mem, hf2_bd⟩ ε hε
  let h : ℝ → ℂ :=
    fun x ↦ circuitOutput (univariateFixedCircuit (2 * Real.pi) (2 * L) θ φ θ₀ φ₀ lam x)
  have hh_cont : Continuous h := by
    have hmp : ∀ (n : ℕ) (M : Fin n → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j, Continuous (M j)) → Continuous (fun x ↦ matProd n (fun j ↦ M j x)) := by
      intro n M hM
      induction n with
      | zero => simp_rw [matProd_zero]; exact continuous_const
      | succ n ih =>
        simp_rw [matProd_succ]
        exact (hM (Fin.last n)).mul (ih (fun j ↦ M j.castSucc) (fun j ↦ hM j.castSucc))
    have hmat : Continuous (univariateFixedCircuit (2 * Real.pi) (2 * L) θ φ θ₀ φ₀ lam) := by
      have heq : univariateFixedCircuit (2 * Real.pi) (2 * L) θ φ θ₀ φ₀ lam = fun x ↦
          matProd (2 * L) (fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (2 * Real.pi * x)) *
            (rotZ θ₀ * rotY φ₀ * rotZ lam) := by
        funext x; rw [univariateFixedCircuit_eq, oneGateBlock_eq_matProd]
      rw [heq]
      exact (hmp (2 * L) _ fun j ↦
        continuous_const.mul (continuous_rotZ.comp (continuous_const.mul continuous_id))).mul
        continuous_const
    have heq_out :
        h = fun x ↦ univariateFixedCircuit (2 * Real.pi) (2 * L) θ φ θ₀ φ₀ lam x 0 0 :=
      funext fun x ↦ circuitOutput_eq _
    rw [heq_out]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hmat)
  have hh_mem : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) (1 / 2))) :=
    continuous_memLp_Icc hh_cont
  refine ⟨L, h, ⟨θ, φ, θ₀, φ₀, lam, rfl⟩,
    (hf_mem.sub hh_mem).integrable_norm_pow (by norm_num), ?_⟩
  have hh_eq : ∀ x : ℝ,
      h x = circuitOutput (univariateFixedCircuit Real.pi (2 * L) θ φ θ₀ φ₀ lam (2 * x)) := by
    intro x
    simp only [h, circuitOutput_eq, univariateFixedCircuit_eq, oneGateBlock_eq_matProd]
    have hstep : (fun j : Fin (2 * L) ↦ rotZ (θ j) * rotY (φ j) * rotZ (2 * Real.pi * x)) =
        fun j ↦ rotZ (θ j) * rotY (φ j) * rotZ (Real.pi * (2 * x)) := by
      funext j
      congr 2
      ring
    rw [hstep]
  have hint_eq :
      ∫ x in Set.Icc (0 : ℝ) (1 / 2), ‖f x - h x‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ y in Set.Icc (0 : ℝ) 1,
        ‖f2 y - circuitOutput (univariateFixedCircuit Real.pi (2 * L) θ φ θ₀ φ₀ lam y)‖ ^ 2 := by
    let g_err : ℝ → ℝ := fun y ↦
      ‖f2 y - circuitOutput (univariateFixedCircuit Real.pi (2 * L) θ φ θ₀ φ₀ lam y)‖ ^ 2
    have hfun : (fun x : ℝ ↦ ‖f x - h x‖ ^ 2) = fun x ↦ g_err (2 * x) := by
      funext x
      have hdiv : (2 * x) / 2 = x := by ring
      simp only [g_err, f2, hdiv, hh_eq x]
    rw [hfun]
    exact hscale g_err
  rw [hint_eq]
  have hhalf_le : (1 / 2 : ℝ) * ∫ y in Set.Icc (0 : ℝ) 1,
      ‖f2 y - circuitOutput (univariateFixedCircuit Real.pi (2 * L) θ φ θ₀ φ₀ lam y)‖ ^ 2 ≤
      ∫ y in Set.Icc (0 : ℝ) 1,
        ‖f2 y - circuitOutput (univariateFixedCircuit Real.pi (2 * L) θ φ θ₀ φ₀ lam y)‖ ^ 2 := by
    have hnn : 0 ≤ ∫ y in Set.Icc (0 : ℝ) 1,
        ‖f2 y - circuitOutput (univariateFixedCircuit Real.pi (2 * L) θ φ θ₀ φ₀ lam y)‖ ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  exact (Real.sqrt_le_sqrt hhalf_le).trans hf2h

end Papers.arxiv_2411_19152
