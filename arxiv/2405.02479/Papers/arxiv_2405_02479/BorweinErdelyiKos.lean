module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2405_02479.PolynomialLowerBound

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borwein–Erdélyi–Kós (1999) Fixed-Order Root Lower Bound

Formalizes the lower-bound half of Theorem 4.1 (`borwein1999littlewood`, Section 4) of Asadi,
Chatterjee, Saona, and Svoboda (`arXiv:2405.02479`), proved unconditionally under standard Lean
axioms via Chebyshev polynomials of the second kind and the Mean Value Theorem.

## Main results

* `Papers.arxiv_2405_02479.borwein_erdelyi_kos_lower_bound` (`Theorem 4.1(1)`): for fixed
  `k : ℕ`, any nonzero polynomial `P ∈ ℤ[X]` of degree `≤ N` with `{-1, 0, +1}` coefficients and a
  root of order `k` at `1` satisfies
  `|1 - α| ≥ 4^(k+1) (k+1)! / (N+1)^(k+2) - c₁ / N^(k+3)` for all real roots `α ≠ 1`.
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators

/-! ### Part 1: Lower Bound via Chebyshev Polynomials of the Second Kind -/

/-- Sum of absolute coefficients of a real polynomial, bounding `|p.eval x|` on `[-1, 1]`. -/
private noncomputable def coeffL1Norm (p : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|

private lemma coeffL1Norm_nonneg (p : ℝ[X]) : 0 ≤ coeffL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_eval_le_coeffL1Norm (p : ℝ[X]) {x : ℝ} (hx : |x| ≤ 1) :
    |p.eval x| ≤ coeffL1Norm p := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_pow]
  have hpow : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  calc
    |p.coeff j| * |x| ^ j ≤ |p.coeff j| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = |p.coeff j| := mul_one _

/-- `|T_m(x)| ≤ 1` for all `x ∈ [-1, 1]`. -/
private lemma abs_chebyshev_T_le_one (m : ℕ) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- Breakpoints `z_r = cos((m - r) π / m)` partitioning `[-1, 1]` into `m` sign intervals of
`U_{m-1}`. -/
private noncomputable def chebyshevNode (m r : ℕ) : ℝ :=
  Real.cos (((m - r : ℕ) : ℝ) * Real.pi / (m : ℝ))

private lemma chebyshevNode_zero {m : ℕ} (hm : 0 < m) : chebyshevNode m 0 = -1 := by
  unfold chebyshevNode
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [mul_div_cancel_left₀ _ hm0]

private lemma chebyshevNode_end {m : ℕ} : chebyshevNode m m = 1 := by
  unfold chebyshevNode
  simp

private lemma chebyshevNode_strictMono {m : ℕ} (hm : 0 < m) {r₁ r₂ : ℕ}
    (hr : r₁ < r₂) (hr₂ : r₂ ≤ m) :
    chebyshevNode m r₁ < chebyshevNode m r₂ := by
  unfold chebyshevNode
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlt : ((m - r₂ : ℕ) : ℝ) * Real.pi / (m : ℝ) <
      ((m - r₁ : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
    apply div_lt_div_of_pos_right _ hm_pos
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast (show m - r₂ < m - r₁ by omega)
  have hmem₁ : ((m - r₁ : ℕ) : ℝ) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm_pos]
    have hle : ((m - r₁ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m r₁
    nlinarith [Real.pi_pos]
  have hmem₂ : ((m - r₂ : ℕ) : ℝ) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm_pos]
    have hle : ((m - r₂ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m r₂
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos hmem₂ hmem₁ hlt

/-- On each open interval `(z_r, z_{r+1})`, `U_{k+1}` has constant sign `(-1)^(k + 1 - r)`. -/
private lemma abs_chebyshev_U_eq_sign (k r : ℕ) (hr : r < k + 2) {x : ℝ}
    (hx1 : chebyshevNode (k + 2) r < x) (hx2 : x < chebyshevNode (k + 2) (r + 1)) :
    |(Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x| =
      (-1 : ℝ) ^ (k + 1 - r) * (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x := by
  set m := k + 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hz_lo : -1 ≤ chebyshevNode m r := Real.neg_one_le_cos _
  have hz_hi : chebyshevNode m (r + 1) ≤ 1 := Real.cos_le_one _
  have hx_lo : -1 < x := hz_lo.trans_lt hx1
  have hx_hi : x < 1 := hx2.trans_le hz_hi
  set φ := Real.arccos x
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hx_hi
  have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hx_lo
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hcos_φ : Real.cos φ = x := Real.cos_arccos hx_lo.le hx_hi.le
  -- Bound φ strictly between ((m - (r + 1)) π / m) and ((m - r) π / m)
  have hθ_hi_mem : ((m - r : ℕ) : ℝ) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm_pos]
    have hle : ((m - r : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m r
    nlinarith [Real.pi_pos]
  have hθ_lo_mem : ((m - (r + 1) : ℕ) : ℝ) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hm_pos]
    have hle : ((m - (r + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (r + 1)
    nlinarith [Real.pi_pos]
  have hφ_lt_hi : φ < ((m - r : ℕ) : ℝ) * Real.pi / (m : ℝ) := by
    have h1 : Real.arccos (chebyshevNode m r) = ((m - r : ℕ) : ℝ) * Real.pi / (m : ℝ) :=
      Real.arccos_cos hθ_hi_mem.1 hθ_hi_mem.2
    rw [← h1]
    exact Real.arccos_lt_arccos hz_lo hx1 hx_hi.le
  have hφ_gt_lo : ((m - (r + 1) : ℕ) : ℝ) * Real.pi / (m : ℝ) < φ := by
    have h1 : Real.arccos (chebyshevNode m (r + 1)) =
        ((m - (r + 1) : ℕ) : ℝ) * Real.pi / (m : ℝ) :=
      Real.arccos_cos hθ_lo_mem.1 hθ_lo_mem.2
    rw [← h1]
    exact Real.arccos_lt_arccos hx_lo.le hx2 hz_hi
  set q := k + 1 - r
  have hq1 : m - (r + 1) = q := by omega
  have hq2 : m - r = q + 1 := by omega
  have hmφ_gt : (q : ℝ) * Real.pi < (m : ℝ) * φ := by
    rw [hq1] at hφ_gt_lo
    have := (div_lt_iff₀ hm_pos).mp hφ_gt_lo
    linarith
  have hmφ_lt : (m : ℝ) * φ < ((q + 1 : ℕ) : ℝ) * Real.pi := by
    rw [hq2] at hφ_lt_hi
    have := (lt_div_iff₀ hm_pos).mp hφ_lt_hi
    linarith
  set t := (m : ℝ) * φ - (q : ℝ) * Real.pi
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt : t < Real.pi := by dsimp only [t]; push_cast at hmφ_lt; linarith
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt
  have hsin_eq : Real.sin ((m : ℝ) * φ) = (-1 : ℝ) ^ q * Real.sin t := by
    have hadd : (m : ℝ) * φ = t + (q : ℝ) * Real.pi := by dsimp only [t]; ring
    rw [hadd, Real.sin_add_nat_mul_pi]
  have hU_cos : (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x * Real.sin φ =
      Real.sin ((m : ℝ) * φ) := by
    have h := Polynomial.Chebyshev.U_real_cos (n := ((k + 1 : ℕ) : ℤ)) (θ := φ)
    rw [hcos_φ] at h
    have hcast : ((((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (m : ℝ) := by push_cast [m]; ring
    have hcast' : ((k : ℝ) + 1 + 1) = (m : ℝ) := by push_cast [m]; ring
    simpa [hcast'] using h
  have hprod_pos : 0 < (-1 : ℝ) ^ q * (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x := by
    have hmul : ((-1 : ℝ) ^ q * (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x) * Real.sin φ =
        Real.sin t := by
      calc
        ((-1 : ℝ) ^ q * (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x) * Real.sin φ
          = (-1 : ℝ) ^ q * ((Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x * Real.sin φ) := by ring
        _ = (-1 : ℝ) ^ q * ((-1 : ℝ) ^ q * Real.sin t) := by rw [hU_cos, hsin_eq]
        _ = ((-1 : ℝ) ^ q) ^ 2 * Real.sin t := by ring
        _ = Real.sin t := by rw [← pow_mul, mul_comm q 2, pow_mul]; norm_num
    nlinarith
  have habs : |(-1 : ℝ) ^ q * (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x| =
      (-1 : ℝ) ^ q * (Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval x :=
    abs_of_pos hprod_pos
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
  exact habs

/-- Elementary MVT Riemann-sum bound (zero measure theory):
`∑_{i=0}^N |U_{k+1}(2i/N - 1)| ≤ N + C_k` for a constant `C_k` depending only on `k`. -/
private lemma sum_abs_chebyshev_U_grid_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N →
        ∑ i ∈ Finset.range (N + 1),
          |(Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)).eval (2 * (i : ℝ) / (N : ℝ) - 1)| ≤
            (N : ℝ) + C := by
  set U := Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)
  set T := Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)
  set m := k + 2
  set M := coeffL1Norm U
  set L := coeffL1Norm U.derivative
  refine ⟨2 * L + (m : ℝ) * M, by
    have hM := coeffL1Norm_nonneg U
    have hL := coeffL1Norm_nonneg U.derivative
    positivity, fun {N} hN ↦ ?_⟩
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let x : ℕ → ℝ := fun i ↦ 2 * (i : ℝ) / (N : ℝ) - 1
  have hx_step : ∀ i : ℕ, x (i + 1) - x i = 2 / (N : ℝ) := by
    intro i
    dsimp only [x]
    push_cast
    ring
  have hx_mono : ∀ {i j : ℕ}, i ≤ j → x i ≤ x j := by
    intro i j hij
    dsimp only [x]
    have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have : 2 * (i : ℝ) / (N : ℝ) ≤ 2 * (j : ℝ) / (N : ℝ) := by gcongr
    linarith
  have hx_bounds : ∀ i ∈ Finset.range (N + 1), -1 ≤ x i ∧ x i ≤ 1 := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiN_r : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
    dsimp only [x]
    constructor
    · have : 0 ≤ 2 * (i : ℝ) / (N : ℝ) := by positivity
      linarith
    · have : 2 * (i : ℝ) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hNpos]; linarith
      linarith
  -- Derivative identity T_m' = m * U_{k+1}
  have hT_deriv : T.derivative = Polynomial.C (m : ℝ) * U := by
    have h := Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) (n := (m : ℤ))
    have hsub : ((m : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hsub] at h
    change (Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative =
      Polynomial.C (m : ℝ) * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)
    rw [h, Polynomial.C_eq_natCast]
    simp
  -- For each r < m, define I r = { i < N | z_r ≤ x i ∧ x (i+1) ≤ z_{r+1} }
  let I : ℕ → Finset ℕ := fun r ↦
    (Finset.range N).filter (fun i ↦ chebyshevNode m r ≤ x i ∧ x (i + 1) ≤ chebyshevNode m (r + 1))
  -- Step 1: On each I r, MVT + telescoping bounds ∑_{i ∈ I r} |U(x i)|
  have hI_bound : ∀ r ∈ Finset.range m,
      ∑ i ∈ I r, |U.eval (x i)| ≤ (N : ℝ) / (m : ℝ) + ((I r).card : ℝ) * (2 * L / (N : ℝ)) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp hr
    by_cases hne : (I r).Nonempty
    · have hterm : ∀ i ∈ I r,
          |U.eval (x i)| ≤
            ((N : ℝ) / (2 * (m : ℝ))) *
                ((-1 : ℝ) ^ (k + 1 - r) * (T.eval (x (i + 1)) - T.eval (x i))) +
              2 * L / (N : ℝ) := by
        intro i hi
        have hi_mem := Finset.mem_filter.mp hi
        have hiN : i < N := Finset.mem_range.mp hi_mem.1
        have hlt : x i < x (i + 1) := by
          linarith [hx_step i, show (0 : ℝ) < 2 / (N : ℝ) by positivity]
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ T.eval t)
          (fun t ↦ T.derivative.eval t) hlt T.continuous.continuousOn
          (fun t _ ↦ T.hasDerivAt t)
        have hξ_in : chebyshevNode m r < ξ ∧ ξ < chebyshevNode m (r + 1) :=
          ⟨hi_mem.2.1.trans_lt hξ.1, hξ.2.trans_le hi_mem.2.2⟩
        have hsign := abs_chebyshev_U_eq_sign k r hr_lt hξ_in.1 hξ_in.2
        have hTslope : (m : ℝ) * U.eval ξ =
            (T.eval (x (i + 1)) - T.eval (x i)) / (2 / (N : ℝ)) := by
          rw [← hx_step i, ← hslope, hT_deriv, Polynomial.eval_mul, Polynomial.eval_C]
        have hUξ : |U.eval ξ| =
            ((N : ℝ) / (2 * (m : ℝ))) *
              ((-1 : ℝ) ^ (k + 1 - r) * (T.eval (x (i + 1)) - T.eval (x i))) := by
          rw [hsign]
          have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
          have hUeval : U.eval ξ =
              ((N : ℝ) / (2 * (m : ℝ))) * (T.eval (x (i + 1)) - T.eval (x i)) := by
            have h1 := congrArg (· / (m : ℝ)) hTslope
            rw [mul_div_cancel_left₀ _ hm0] at h1
            rw [h1]
            field_simp [hNpos.ne', hm0]
          rw [hUeval]
          ring
        -- Lipchitz bound |U(x i) - U(ξ)| ≤ L * (2 / N) via MVT on U
        obtain ⟨η, hη, hUslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ U.eval t)
          (fun t ↦ U.derivative.eval t) hξ.1 U.continuous.continuousOn
          (fun t _ ↦ U.hasDerivAt t)
        have hη_abs : |η| ≤ 1 := by
          have hlo := (hx_bounds i (Finset.mem_range.mpr (by omega))).1
          have hhi := (hx_bounds (i + 1) (Finset.mem_range.mpr (by omega))).2
          exact abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2, hξ.2]⟩
        have hU'_le : |U.derivative.eval η| ≤ L := abs_eval_le_coeffL1Norm U.derivative hη_abs
        have hdiff_le : |U.eval ξ - U.eval (x i)| ≤ 2 * L / (N : ℝ) := by
          have hsub_pos : 0 < ξ - x i := sub_pos.mpr hξ.1
          have heq : U.eval ξ - U.eval (x i) = U.derivative.eval η * (ξ - x i) := by
            rw [hUslope, div_mul_cancel₀ _ hsub_pos.ne']
          rw [heq, abs_mul, abs_of_pos hsub_pos]
          have hξ_le : ξ - x i ≤ 2 / (N : ℝ) := by linarith [hξ.2, hx_step i]
          calc
            |U.derivative.eval η| * (ξ - x i) ≤ L * (2 / (N : ℝ)) :=
              mul_le_mul hU'_le hξ_le hsub_pos.le (coeffL1Norm_nonneg _)
            _ = 2 * L / (N : ℝ) := by ring
        have htri : |U.eval (x i)| ≤ |U.eval ξ| + |U.eval ξ - U.eval (x i)| := by
          have := abs_sub_abs_le_abs_sub (U.eval ξ) (U.eval (x i))
          have := abs_sub_abs_le_abs_sub (U.eval (x i)) (U.eval ξ)
          rw [abs_sub_comm] at this
          linarith
        linarith
      -- Show I r is a contiguous interval Icc a b so the T differences telescope
      set a := (I r).min' hne
      set b := (I r).max' hne
      have hab : a ≤ b := Finset.min'_le _ b (Finset.max'_mem _ hne)
      have hI_eq : I r = Finset.Icc a b := by
        ext i
        simp only [Finset.mem_Icc]
        constructor
        · intro hi
          exact ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
        · rintro ⟨hai, hib⟩
          have ha_mem := Finset.mem_filter.mp (Finset.min'_mem (I r) hne)
          have hb_mem := Finset.mem_filter.mp (Finset.max'_mem (I r) hne)
          have hbN : b < N := Finset.mem_range.mp hb_mem.1
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            ha_mem.2.1.trans (hx_mono hai), (hx_mono (by omega : i + 1 ≤ b + 1)).trans hb_mem.2.2⟩
      have htele : ∑ i ∈ I r, (T.eval (x (i + 1)) - T.eval (x i)) =
          T.eval (x (b + 1)) - T.eval (x a) := by
        rw [hI_eq]
        have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
        rw [hIcc]
        exact Finset.sum_Ico_sub (fun i ↦ T.eval (x i)) (by omega : a ≤ b + 1)
      have hT_bd : (-1 : ℝ) ^ (k + 1 - r) * (T.eval (x (b + 1)) - T.eval (x a)) ≤ 2 := by
        have ha_mem := Finset.mem_filter.mp (Finset.min'_mem (I r) hne)
        have hb_mem := Finset.mem_filter.mp (Finset.max'_mem (I r) hne)
        have haN := Finset.mem_range.mp ha_mem.1
        have hbN := Finset.mem_range.mp hb_mem.1
        have hTa := abs_chebyshev_T_le_one m
          (hx_bounds a (Finset.mem_range.mpr (by omega))).1
          (hx_bounds a (Finset.mem_range.mpr (by omega))).2
        have hTb := abs_chebyshev_T_le_one m
          (hx_bounds (b + 1) (Finset.mem_range.mpr (by omega))).1
          (hx_bounds (b + 1) (Finset.mem_range.mpr (by omega))).2
        have habs_le : |(-1 : ℝ) ^ (k + 1 - r) * (T.eval (x (b + 1)) - T.eval (x a))| ≤ 2 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact (abs_sub _ _).trans (by linarith)
        exact le_trans (le_abs_self _) habs_le
      calc
        ∑ i ∈ I r, |U.eval (x i)|
          ≤ ∑ i ∈ I r, (((N : ℝ) / (2 * (m : ℝ))) *
              ((-1 : ℝ) ^ (k + 1 - r) * (T.eval (x (i + 1)) - T.eval (x i))) +
              2 * L / (N : ℝ)) := Finset.sum_le_sum hterm
        _ = ((N : ℝ) / (2 * (m : ℝ))) *
              ((-1 : ℝ) ^ (k + 1 - r) * ∑ i ∈ I r, (T.eval (x (i + 1)) - T.eval (x i))) +
              ((I r).card : ℝ) * (2 * L / (N : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
              ← Finset.mul_sum]
        _ = ((N : ℝ) / (2 * (m : ℝ))) *
              ((-1 : ℝ) ^ (k + 1 - r) * (T.eval (x (b + 1)) - T.eval (x a))) +
              ((I r).card : ℝ) * (2 * L / (N : ℝ)) := by rw [htele]
        _ ≤ ((N : ℝ) / (2 * (m : ℝ))) * 2 + ((I r).card : ℝ) * (2 * L / (N : ℝ)) := by
            gcongr
        _ = (N : ℝ) / (m : ℝ) + ((I r).card : ℝ) * (2 * L / (N : ℝ)) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      positivity
  -- Step 2: Pairwise disjointness of I r for r < m
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) I := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (I r₁) (I r₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    have hstep_pos : x i < x (i + 1) := by
      linarith [hx_step i, show (0 : ℝ) < 2 / (N : ℝ) by positivity]
    have hr₁_lt : r₁ < m := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < m := Finset.mem_range.mp hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnode : chebyshevNode m (r₁ + 1) ≤ chebyshevNode m r₂ := by
        by_cases heq : r₁ + 1 = r₂
        · rw [heq]
        · exact (chebyshevNode_strictMono (by positivity : 0 < m) (by omega) (by omega)).le
      linarith
    · have hnode : chebyshevNode m (r₂ + 1) ≤ chebyshevNode m r₁ := by
        by_cases heq : r₂ + 1 = r₁
        · rw [heq]
        · exact (chebyshevNode_strictMono (by positivity : 0 < m) (by omega) (by omega)).le
      linarith
  set covered := (Finset.range m).biUnion I
  have hcov_sub : covered ⊆ Finset.range N := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨r, _, hir⟩
    exact (Finset.mem_filter.mp hir).1
  have hcov_card : covered.card ≤ N := by
    simpa using Finset.card_le_card hcov_sub
  have hsum_card : (∑ r ∈ Finset.range m, ((I r).card : ℝ)) ≤ (N : ℝ) := by
    have hnat : ∑ r ∈ Finset.range m, (I r).card = covered.card :=
      (Finset.card_biUnion hdisj).symm
    exact_mod_cast (hnat ▸ hcov_card)
  -- Step 3: Bound uncovered indices in range N by m - 1 via injection into Ico 1 m
  set uncovered := Finset.range N \ covered
  have hstraddle : ∀ i ∈ uncovered, ∃ r ∈ Finset.Ico 1 m, x i < chebyshevNode m r ∧
      chebyshevNode m r < x (i + 1) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
    have hnotcov : i ∉ covered := (Finset.mem_sdiff.mp hi).2
    -- Let S = { r ≤ m | chebyshevNode m r ≤ x i }; it's nonempty (0 ∈ S)
    let S := (Finset.range (m + 1)).filter (fun r ↦ chebyshevNode m r ≤ x i)
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [chebyshevNode_zero (by positivity)]
      exact (hx_bounds i (Finset.mem_range.mpr (by omega))).1
    set r₀ := S.max' ⟨0, h0S⟩
    have hr₀_mem : r₀ ∈ Finset.range (m + 1) ∧ chebyshevNode m r₀ ≤ x i :=
      Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    have hr₀_le : r₀ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀_mem.1)
    have hr₀_lt : r₀ < m := by
      by_contra hge
      have heq : r₀ = m := by omega
      rw [heq, chebyshevNode_end] at hr₀_mem
      have hlt : x i < x (i + 1) := by
        linarith [hx_step i, show (0 : ℝ) < 2 / (N : ℝ) by positivity]
      have hhi := (hx_bounds (i + 1) (Finset.mem_range.mpr (by omega))).2
      linarith
    have hnext_gt : x i < chebyshevNode m (r₀ + 1) := by
      by_contra hle
      push Not at hle
      have hmem : r₀ + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := Finset.le_max' S (r₀ + 1) hmem
      omega
    have hnext_lt : chebyshevNode m (r₀ + 1) < x (i + 1) := by
      by_contra hge
      push Not at hge
      apply hnotcov
      exact Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_range.mpr hr₀_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hr₀_mem.2, hge⟩⟩
    have hr1_lt : r₀ + 1 < m := by
      by_contra hge
      have heq : r₀ + 1 = m := by omega
      rw [heq, chebyshevNode_end] at hnext_lt
      have hhi := (hx_bounds (i + 1) (Finset.mem_range.mpr (by omega))).2
      linarith
    exact ⟨r₀ + 1, Finset.mem_Ico.mpr ⟨by omega, hr1_lt⟩, hnext_gt, hnext_lt⟩
  have huncov_card : uncovered.card ≤ m - 1 := by
    have hinj : Set.InjOn (fun i : ℕ ↦ if h : i ∈ uncovered then (hstraddle i h).choose else 0)
        ↑uncovered := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ∈ uncovered := hi₁
      have h2 : i₂ ∈ uncovered := hi₂
      simp only [dite_eq_left h1, dite_eq_left h2] at heq
      set r := (hstraddle i₁ h1).choose
      have hs1 := (hstraddle i₁ h1).choose_spec.2
      have hs2 := (hstraddle i₂ h2).choose_spec.2
      rw [← heq] at hs2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : x (i₁ + 1) ≤ x i₂ := hx_mono (by omega)
        linarith
      · have hle : x (i₂ + 1) ≤ x i₁ := hx_mono (by omega)
        linarith
    have hmaps : Set.MapsTo (fun i : ℕ ↦ if h : i ∈ uncovered then (hstraddle i h).choose else 0)
        ↑uncovered ↑(Finset.Ico 1 m) := by
      intro i hi
      have h1 : i ∈ uncovered := hi
      simp only [Finset.mem_coe, dite_eq_left h1]
      exact (hstraddle i h1).choose_spec.1
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa [Nat.card_Ico] using hle
  -- Step 4: Combine covered, uncovered, and i = N
  have hsplit : ∑ i ∈ Finset.range (N + 1), |U.eval (x i)| =
      (∑ i ∈ covered, |U.eval (x i)|) + (∑ i ∈ uncovered, |U.eval (x i)|) + |U.eval (x N)| := by
    rw [Finset.sum_range_succ, ← Finset.sum_sdiff hcov_sub, add_comm (∑ i ∈ uncovered, _)]
  have hcov_sum : ∑ i ∈ covered, |U.eval (x i)| ≤ (N : ℝ) + 2 * L := by
    rw [Finset.sum_biUnion hdisj]
    calc
      ∑ r ∈ Finset.range m, ∑ i ∈ I r, |U.eval (x i)|
        ≤ ∑ r ∈ Finset.range m, ((N : ℝ) / (m : ℝ) + ((I r).card : ℝ) * (2 * L / (N : ℝ))) :=
          Finset.sum_le_sum hI_bound
      _ = (m : ℝ) * ((N : ℝ) / (m : ℝ)) +
            (∑ r ∈ Finset.range m, ((I r).card : ℝ)) * (2 * L / (N : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul]
      _ = (N : ℝ) + (∑ r ∈ Finset.range m, ((I r).card : ℝ)) * (2 * L / (N : ℝ)) := by
          rw [mul_div_cancel₀ _ hm_pos.ne']
      _ ≤ (N : ℝ) + (N : ℝ) * (2 * L / (N : ℝ)) := by
          have hL0 : 0 ≤ 2 * L / (N : ℝ) := by
            have := coeffL1Norm_nonneg U.derivative; positivity
          gcongr
      _ = (N : ℝ) + 2 * L := by rw [mul_div_cancel₀ _ hNpos.ne']
  have huncov_sum : ∑ i ∈ uncovered, |U.eval (x i)| ≤ ((m - 1 : ℕ) : ℝ) * M := by
    calc
      ∑ i ∈ uncovered, |U.eval (x i)|
        ≤ ∑ _i ∈ uncovered, M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hiN : i < N := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
          have hb := hx_bounds i (Finset.mem_range.mpr (by omega))
          exact abs_eval_le_coeffL1Norm U (abs_le.mpr hb)
      _ = (uncovered.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m - 1 : ℕ) : ℝ) * M := by
          have hM0 := coeffL1Norm_nonneg U
          have hcard_r : (uncovered.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast huncov_card
          gcongr
  have hlast : |U.eval (x N)| ≤ M := by
    have hb := hx_bounds N (Finset.mem_range.mpr (Nat.lt_succ_self N))
    exact abs_eval_le_coeffL1Norm U (abs_le.mpr hb)
  have hm_cast : ((m - 1 : ℕ) : ℝ) * M + M = (m : ℝ) * M := by
    have : (m - 1 : ℕ) + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
    rw [← hcast]
    ring
  linarith

/-- Polynomial `choosePoly r = X(X-1)...(X-r+1) / r! ∈ ℝ[X]` satisfying `choosePoly r .eval i =
Nat.choose i r` for all `i : ℕ`. -/
private noncomputable def choosePoly (r : ℕ) : ℝ[X] :=
  Polynomial.C ((Nat.factorial r : ℝ)⁻¹) *
    ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ))

private lemma choosePoly_eval_nat (r i : ℕ) :
    (choosePoly r).eval (i : ℝ) = (Nat.choose i r : ℝ) := by
  unfold choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ)).eval (i : ℝ)) =
      (Nat.descFactorial i r : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hir : r ≤ i
      · rw [Nat.cast_mul, Nat.cast_sub hir, mul_comm]
      · have h0 : Nat.descFactorial i r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  rw [hprod, Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : r.factorial ∣ i.descFactorial r := Nat.factorial_dvd_descFactorial i r
  have hfac0 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [Nat.cast_div hdvd hfac0]
  field_simp [hfac0]

private lemma choosePoly_natDegree (r : ℕ) : (choosePoly r).natDegree = r := by
  unfold choosePoly
  have hfac0 : ((Nat.factorial r : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
  have hprod_deg : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ))).natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.range r)
      (f := fun j : ℕ ↦ Polynomial.X - Polynomial.C (j : ℝ))
      (fun j _ ↦ Polynomial.monic_X_sub_C (j : ℝ))]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  rw [Polynomial.natDegree_C_mul hfac0, hprod_deg]

private lemma choosePoly_leadingCoeff (r : ℕ) :
    (choosePoly r).coeff r = (Nat.factorial r : ℝ)⁻¹ := by
  have h1 : (choosePoly r).coeff r = (choosePoly r).leadingCoeff := by
    rw [Polynomial.leadingCoeff, choosePoly_natDegree]
  rw [h1]
  unfold choosePoly
  have hmonic : (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (j : ℝ)
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- Key approximation bound: for a polynomial `P ∈ ℤ[X]` with `deg P ≤ N`, `|coeff| ≤ 1`, and
root of order `k` at `1`, there exists `c : ℝ` with `|c| ≤ B_k * N` such that
`|h_{k+1} - c * h_k| ≤ (N / 4)^(k+1) / (k+1)! * (N + C_k)`. -/
private lemma hasseDeriv_sub_mul_bound (k : ℕ) :
    ∃ (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {P : ℤ[X]},
        P.natDegree ≤ N → IsCoeffBounded P 1 → P.rootMultiplicity 1 = k →
        ∃ c : ℝ, |c| ≤ B * (N : ℝ) ∧
          |(((Polynomial.hasseDeriv (k + 1) P).eval 1 : ℤ) : ℝ) -
              c * (((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ)| ≤
            ((N : ℝ) / 4) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) * ((N : ℝ) + C) := by
  obtain ⟨C, hC0, hUgrid⟩ := sum_abs_chebyshev_U_grid_le k
  set U := Polynomial.Chebyshev.U ℝ (k + 1 : ℕ)
  set B : ℝ := (Nat.factorial k : ℝ) *
    (|(choosePoly (k + 1)).coeff k| +
      (|U.coeff k| + ((k + 1 : ℕ) : ℝ) * |U.coeff (k + 1)|) /
        ((2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ)))
  refine ⟨B, C, by positivity, hC0, fun {N} hN {P} hdeg hP1 hmult ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set scale : ℝ := ((N : ℝ) / 4) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
  set lin : ℝ[X] := Polynomial.C (2 / (N : ℝ)) * Polynomial.X - Polynomial.C 1
  set S : ℝ[X] := Polynomial.C scale * U.comp lin
  have hU_deg : U.natDegree = k + 1 := Polynomial.Chebyshev.natDegree_U_natCast (R := ℝ) (k + 1)
  have hU_lead : U.coeff (k + 1) = (2 : ℝ) ^ (k + 1) := by
    have h := Polynomial.Chebyshev.leadingCoeff_U_natCast (R := ℝ) (k + 1)
    rwa [Polynomial.leadingCoeff, hU_deg] at h
  have hlin_deg : lin.natDegree = 1 := by
    have h2N : (2 / (N : ℝ)) ≠ 0 := by positivity
    dsimp only [lin]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ h2N
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ h2N]
      exact Nat.zero_lt_one
  have hlin_lead : lin.leadingCoeff = 2 / (N : ℝ) := by
    rw [Polynomial.leadingCoeff, hlin_deg]
    simp only [lin, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C]
    simp
  -- Compute degree and top two coefficients of U.comp lin
  have hUcomp_deg : (U.comp lin).natDegree = k + 1 := by
    rw [Polynomial.natDegree_comp, hU_deg, hlin_deg, mul_one]
  have hUcomp_lead : (U.comp lin).coeff (k + 1) = (4 / (N : ℝ)) ^ (k + 1) := by
    have h := Polynomial.leadingCoeff_comp (show lin.natDegree ≠ 0 by omega) (p := U)
    rw [Polynomial.leadingCoeff, hUcomp_deg, Polynomial.leadingCoeff, hU_deg, hU_lead,
      hlin_lead] at h
    rw [h, ← mul_pow]
    congr 1
    ring
  have hS_deg : S.natDegree ≤ k + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hUcomp_deg.le
  have hS_lead : S.coeff (k + 1) = (Nat.factorial (k + 1) : ℝ)⁻¹ := by
    simp only [S, Polynomial.coeff_C_mul, hUcomp_lead, scale]
    have hfac0 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
    rw [div_pow, div_pow]
    field_simp [hNpos.ne', hfac0]
  -- Compute coeff k of U.comp lin explicitly to bound |c|
  have hlin_pow_coeff : ∀ j : ℕ, j ≤ k + 1 →
      (lin ^ j).coeff k =
        if j = k then (2 / (N : ℝ)) ^ k
        else if j = k + 1 then -((k + 1 : ℕ) : ℝ) * (2 / (N : ℝ)) ^ k
        else 0 := by
    intro j hj
    have hlin_eq : lin = Polynomial.C (2 / (N : ℝ)) * Polynomial.X + Polynomial.C (-1 : ℝ) := by
      simp [lin, sub_eq_add_neg]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      have hdegj : (lin ^ j).natDegree = j := by rw [Polynomial.natDegree_pow, hlin_deg, mul_one]
      have hlead : (lin ^ j).leadingCoeff = (2 / (N : ℝ)) ^ j := by
        rw [Polynomial.leadingCoeff_pow, hlin_lead]
      rwa [Polynomial.leadingCoeff, hdegj] at hlead
    · rw [ite_eq_right hjk]
      by_cases hjk1 : j = k + 1
      · subst hjk1
        rw [ite_eq_left rfl, hlin_eq, add_pow]
        change (Polynomial.lcoeff ℝ k) _ = _
        rw [map_sum]
        rw [Finset.sum_eq_single k]
        · change ((Polynomial.C (2 / (N : ℝ)) * Polynomial.X) ^ k *
              Polynomial.C (-1 : ℝ) ^ (k + 1 - k) * ((k + 1).choose k : ℝ[X])).coeff k = _
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Nat.add_sub_cancel_left, pow_one,
            Nat.choose_succ_self_right]
          have hrearr :
              Polynomial.C ((2 / (N : ℝ)) ^ k) * Polynomial.X ^ k * Polynomial.C (-1 : ℝ) *
                  ((k + 1 : ℕ) : ℝ[X]) =
                Polynomial.C (-((k + 1 : ℕ) : ℝ) * (2 / (N : ℝ)) ^ k) * Polynomial.X ^ k := by
            rw [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_neg, Polynomial.C_1,
              Polynomial.C_eq_natCast]
            ring
          rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro m _ hmk
          change ((Polynomial.C (2 / (N : ℝ)) * Polynomial.X) ^ m *
              Polynomial.C (-1 : ℝ) ^ (k + 1 - m) * ((k + 1).choose m : ℝ[X])).coeff k = 0
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
          have hrearr : Polynomial.C ((2 / (N : ℝ)) ^ m) * Polynomial.X ^ m *
              Polynomial.C ((-1 : ℝ) ^ (k + 1 - m)) * ((k + 1).choose m : ℝ[X]) =
              Polynomial.C (((2 / (N : ℝ)) ^ m) * ((-1 : ℝ) ^ (k + 1 - m)) *
                ((k + 1).choose m : ℝ)) * Polynomial.X ^ m := by
            rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_eq_natCast]
            ring
          rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hmk),
            mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hjk1]
        have hlt : (lin ^ j).natDegree < k := by
          rw [Polynomial.natDegree_pow, hlin_deg, mul_one]
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hUcomp_k : (U.comp lin).coeff k =
      (U.coeff k - ((k + 1 : ℕ) : ℝ) * U.coeff (k + 1)) * (2 / (N : ℝ)) ^ k := by
    have hU_sum : U = ∑ j ∈ Finset.range (k + 2), Polynomial.C (U.coeff j) * Polynomial.X ^ j := by
      simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
        Polynomial.as_sum_range' U (k + 2) (by omega)
    conv_lhs => rw [hU_sum]
    rw [Polynomial.sum_comp]
    change (Polynomial.lcoeff ℝ k) _ = _
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (k + 2),
        (Polynomial.lcoeff ℝ k) ((Polynomial.C (U.coeff j) * Polynomial.X ^ j).comp lin) =
          if j = k then U.coeff k * (2 / (N : ℝ)) ^ k
          else if j = k + 1 then -((k + 1 : ℕ) : ℝ) * U.coeff (k + 1) * (2 / (N : ℝ)) ^ k
          else 0 := by
      intro j hj
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      change ((Polynomial.C (U.coeff j) * Polynomial.X ^ j).comp lin).coeff k = _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, hlin_pow_coeff j hjle]
      split_ifs with h1 h2
      · subst h1; ring
      · subst h2; ring
      · ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range k,
        (if x = k then U.coeff k * (2 / (N : ℝ)) ^ k
          else if x = k + 1 then -((k + 1 : ℕ) : ℝ) * U.coeff (k + 1) * (2 / (N : ℝ)) ^ k
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hprev]
    simp only [zero_add, ite_eq_right (by omega : k + 1 ≠ k), ↓reduceIte]
    ring
  -- Let R = choosePoly (k+1) - S; then deg R ≤ k, and define c = k! * R.coeff k
  set R : ℝ[X] := choosePoly (k + 1) - S
  have hR_deg : R.natDegree ≤ k := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    rw [Polynomial.coeff_sub]
    by_cases hdk : d = k + 1
    · rw [hdk, choosePoly_leadingCoeff, hS_lead, sub_self]
    · have hd1 : k + 1 < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [choosePoly_natDegree]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hS_deg.trans_lt hd1), sub_self]
  set c : ℝ := (Nat.factorial k : ℝ) * R.coeff k
  set Q : ℝ[X] := R - Polynomial.C c * choosePoly k
  have hQ_deg : Q.natDegree < k ∨ Q = 0 := by
    by_cases hQ0 : Q = 0
    · exact Or.inr hQ0
    · left
      by_cases hk0 : k = 0
      · exfalso
        apply hQ0
        ext d
        rw [Polynomial.coeff_zero]
        by_cases hd0 : d = 0
        · subst hd0
          simp only [Q, c, hk0, Nat.factorial_zero, Nat.cast_one, one_mul, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul]
          have h0 : (choosePoly 0).coeff 0 = 1 := by
            rw [choosePoly_leadingCoeff]; simp
          rw [h0, mul_one, sub_self]
        · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < d),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [choosePoly_natDegree]; omega)]
          ring
      · have hle : Q.natDegree ≤ k - 1 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hdk : d = k
          · rw [hdk, choosePoly_leadingCoeff]
            have hfac0 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
            dsimp only [c]
            field_simp [hfac0]
            ring
          · have hgt : k < d := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hR_deg.trans_lt hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [choosePoly_natDegree]; omega)]
            ring
        omega
  -- Show ∑_{i=0}^N a_i Q(i) = 0 using Equation (2)
  have hsumQ : ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * Q.eval (i : ℝ) = 0 := by
    rcases hQ_deg with hQlt | hQ0
    · have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P := by
        rw [← hmult]
        exact Polynomial.pow_rootMultiplicity_dvd P 1
      exact sum_coeff_mul_eval_eq_zero hdeg hdvd hQlt
    · rw [hQ0]; simp
  -- Relate ∑ a_i choosePoly r (i) to hasseDeriv r P .eval 1
  have hsum_choose : ∀ r : ℕ,
      ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * (choosePoly r).eval (i : ℝ) =
        (((Polynomial.hasseDeriv r P).eval 1 : ℤ) : ℝ) := by
    intro r
    rw [eval_one_hasseDeriv_eq_sum hdeg]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [choosePoly_eval_nat, mul_comm]
  have hsumS : ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * S.eval (i : ℝ) =
      (((Polynomial.hasseDeriv (k + 1) P).eval 1 : ℤ) : ℝ) -
        c * (((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ) := by
    have hSeq : S = choosePoly (k + 1) - Polynomial.C c * choosePoly k - Q := by
      dsimp only [Q, R]; ring
    have heval : ∀ i : ℕ, S.eval (i : ℝ) =
        (choosePoly (k + 1)).eval (i : ℝ) - c * (choosePoly k).eval (i : ℝ) - Q.eval (i : ℝ) := by
      intro i
      conv_lhs => rw [hSeq]
      simp
    calc
      ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * S.eval (i : ℝ)
        = (∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * (choosePoly (k + 1)).eval (i : ℝ)) -
            c * (∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * (choosePoly k).eval (i : ℝ)) -
            ∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * Q.eval (i : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [heval]; ring
      _ = (((Polynomial.hasseDeriv (k + 1) P).eval 1 : ℤ) : ℝ) -
            c * (((Polynomial.hasseDeriv k P).eval 1 : ℤ) : ℝ) := by
          rw [hsum_choose (k + 1), hsum_choose k, hsumQ, sub_zero]
  refine ⟨c, ?_, ?_⟩
  · -- Bound |c| ≤ B * N
    have hSk_eq : S.coeff k =
        (U.coeff k - ((k + 1 : ℕ) : ℝ) * U.coeff (k + 1)) /
          ((2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ)) * (N : ℝ) := by
      simp only [S, Polynomial.coeff_C_mul, hUcomp_k, scale]
      have hfac0 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (k + 1)
      have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ k := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1; omega
      rw [div_pow, div_pow, h4, pow_succ (N : ℝ) k]
      field_simp [hNpos.ne', hfac0]
    have hSk_abs : |S.coeff k| ≤
        (|U.coeff k| + ((k + 1 : ℕ) : ℝ) * |U.coeff (k + 1)|) /
          ((2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ)) * (N : ℝ) := by
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ) := by positivity
      rw [hSk_eq, abs_mul, abs_div, abs_of_pos hNpos, abs_of_pos hden_pos]
      gcongr
      calc
        |U.coeff k - ((k + 1 : ℕ) : ℝ) * U.coeff (k + 1)|
          ≤ |U.coeff k| + |((k + 1 : ℕ) : ℝ) * U.coeff (k + 1)| := abs_sub _ _
        _ = |U.coeff k| + ((k + 1 : ℕ) : ℝ) * |U.coeff (k + 1)| := by
            rw [abs_mul ((k + 1 : ℕ) : ℝ),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
    have hRk_abs : |R.coeff k| ≤
        (|(choosePoly (k + 1)).coeff k| +
          (|U.coeff k| + ((k + 1 : ℕ) : ℝ) * |U.coeff (k + 1)|) /
            ((2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ))) * (N : ℝ) := by
      have h1 : |R.coeff k| ≤ |(choosePoly (k + 1)).coeff k| + |S.coeff k| := by
        simpa [R, Polynomial.coeff_sub] using abs_sub ((choosePoly (k + 1)).coeff k) (S.coeff k)
      have h2 : |(choosePoly (k + 1)).coeff k| ≤ |(choosePoly (k + 1)).coeff k| * (N : ℝ) :=
        le_mul_of_one_le_right (abs_nonneg _) hN1
      linarith
    have hc_abs : |c| = (Nat.factorial k : ℝ) * |R.coeff k| := by
      dsimp only [c]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hc_abs]
    dsimp only [B]
    have hfac_nn : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    calc
      (Nat.factorial k : ℝ) * |R.coeff k|
        ≤ (Nat.factorial k : ℝ) *
            ((|(choosePoly (k + 1)).coeff k| +
              (|U.coeff k| + ((k + 1 : ℕ) : ℝ) * |U.coeff (k + 1)|) /
                ((2 : ℝ) ^ (k + 2) * (Nat.factorial (k + 1) : ℝ))) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hRk_abs hfac_nn
      _ = _ := by ring
  · -- Bound |h_{k+1} - c * h_k| = |∑ a_i S(i)| ≤ scale * (N + C)
    rw [← hsumS]
    have hscale_nn : 0 ≤ scale := by positivity
    calc
      |∑ i ∈ Finset.range (N + 1), (P.coeff i : ℝ) * S.eval (i : ℝ)|
        ≤ ∑ i ∈ Finset.range (N + 1), |(P.coeff i : ℝ) * S.eval (i : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (N + 1), (scale * |U.eval (2 * (i : ℝ) / (N : ℝ) - 1)|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have ha : |(P.coeff i : ℝ)| ≤ 1 := by
            have := (isCoeffBounded_iff P 1).mp hP1 i
            exact_mod_cast this
          have hSev : S.eval (i : ℝ) = scale * U.eval (2 * (i : ℝ) / (N : ℝ) - 1) := by
            simp only [S, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, lin,
              Polynomial.eval_sub, Polynomial.eval_X]
            congr 2; ring
          rw [abs_mul, hSev, abs_mul, abs_of_nonneg hscale_nn]
          calc
            |(P.coeff i : ℝ)| * (scale * |U.eval (2 * (i : ℝ) / (N : ℝ) - 1)|)
              ≤ 1 * (scale * |U.eval (2 * (i : ℝ) / (N : ℝ) - 1)|) :=
                mul_le_mul_of_nonneg_right ha (by positivity)
            _ = scale * |U.eval (2 * (i : ℝ) / (N : ℝ) - 1)| := one_mul _
      _ = scale * ∑ i ∈ Finset.range (N + 1), |U.eval (2 * (i : ℝ) / (N : ℝ) - 1)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ scale * ((N : ℝ) + C) := mul_le_mul_of_nonneg_left (hUgrid hN) hscale_nn

/-- Theorem 4.1(1) (Borwein–Erdélyi–Kós 1999, lower bound): for fixed `k : ℕ`, there exists
`c₁ ≥ 0` independent of `N` such that every nonzero polynomial `P ∈ ℤ[X]` of degree `≤ N` with
`{-1, 0, +1}` coefficients and a root of order `k` at `1` satisfies
`|1 - α| ≥ 4^(k+1) (k+1)! / (N+1)^(k+2) - c₁ / N^(k+3)` for every real root `α ≠ 1`. -/
theorem borwein_erdelyi_kos_lower_bound (k : ℕ) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {P : ℤ[X]},
        P ≠ 0 → P.natDegree ≤ N → IsCoeffBounded P 1 →
        P.rootMultiplicity 1 = k →
        ∀ {α : ℝ}, (P.map (Int.castRingHom ℝ)).eval α = 0 → α ≠ 1 →
          (4 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) / ((N : ℝ) + 1) ^ (k + 2) -
            c₁ / (N : ℝ) ^ (k + 3) ≤ |1 - α| := by
  obtain ⟨B, C, hB0, hC0, hbound⟩ := hasseDeriv_sub_mul_bound k
  set A : ℝ := (4 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)
  have hApos : 0 < A := by positivity
  -- Threshold N₀ large enough that A / (N + 1)^(k+1) ≤ 1/2
  set N₀ : ℕ := max 2 (Nat.ceil (2 * A) + 1)
  set K : ℝ := C / A + B + 2 * (2 : ℝ) ^ (k + 3) * A
  set c₁ : ℝ := max (A * (N₀ : ℝ)) (A ^ 2 * K)
  refine ⟨c₁, by positivity, fun {N} hN {P} hP0 hdeg hP1 hmult {α} hroot hα1 ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  by_cases hbig : A / ((N : ℝ) + 1) ^ (k + 2) ≤ |1 - α|
  · have hc₁_nn : 0 ≤ c₁ / (N : ℝ) ^ (k + 3) := by positivity
    linarith
  · push Not at hbig
    -- If N < N₀, then c₁ / N^(k+3) ≥ A / (N+1)^(k+2), so LHS ≤ 0 ≤ |1 - α|
    by_cases hsmall : N < N₀
    · have hNle : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hsmall.le
      have hpow_le : (N : ℝ) ^ (k + 2) ≤ ((N : ℝ) + 1) ^ (k + 2) :=
        pow_le_pow_left₀ hNpos.le (by linarith) (k + 2)
      have hge : A / ((N : ℝ) + 1) ^ (k + 2) ≤ c₁ / (N : ℝ) ^ (k + 3) := by
        calc
          A / ((N : ℝ) + 1) ^ (k + 2)
            ≤ A / (N : ℝ) ^ (k + 2) := div_le_div_of_nonneg_left hApos.le (by positivity) hpow_le
          _ = (A * (N : ℝ)) / (N : ℝ) ^ (k + 3) := by
              rw [pow_succ (N : ℝ) (k + 2)]
              field_simp [hNpos.ne']
          _ ≤ (A * (N₀ : ℝ)) / (N : ℝ) ^ (k + 3) := by gcongr
          _ ≤ c₁ / (N : ℝ) ^ (k + 3) := by gcongr; exact le_max_left _ _
      linarith [abs_nonneg (1 - α)]
    · push Not at hsmall
      set δ : ℝ := |1 - α|
      have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hα1.symm)
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by
        have : 2 ≤ N := (le_max_left _ _).trans hsmall
        exact_mod_cast this
      have h2A_le : 2 * A ≤ (N : ℝ) := by
        have h1 : Nat.ceil (2 * A) ≤ N := by
          have := (le_max_right 2 (Nat.ceil (2 * A) + 1)).trans hsmall
          omega
        exact (Nat.le_ceil (2 * A)).trans (by exact_mod_cast h1)
      have hN1δ_le : ((N : ℝ) + 1) * δ ≤ 1 / 2 := by
        have hpow_ge : ((N : ℝ) + 1) ^ (k + 1) ≥ (N : ℝ) + 1 := by
          have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
          calc
            (N : ℝ) + 1 = ((N : ℝ) + 1) ^ 1 := (pow_one _).symm
            _ ≤ ((N : ℝ) + 1) ^ (k + 1) := pow_le_pow_right₀ h1 (by omega)
        have h1 : ((N : ℝ) + 1) * δ < A / ((N : ℝ) + 1) ^ (k + 1) := by
          have hmul := mul_lt_mul_of_pos_left hbig hN1pos
          have heq : ((N : ℝ) + 1) * (A / ((N : ℝ) + 1) ^ (k + 2)) =
              A / ((N : ℝ) + 1) ^ (k + 1) := by
            rw [pow_succ ((N : ℝ) + 1) (k + 1)]
            field_simp [hN1pos.ne']
          linarith
        have h2 : A / ((N : ℝ) + 1) ^ (k + 1) ≤ A / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left hApos.le hN1pos hpow_ge
        have h3 : A / ((N : ℝ) + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN1pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      -- Taylor expansion of P at 1 evaluated at α
      let hd : ℕ → ℝ := fun j ↦ (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ)
      have hk_le_deg : k ≤ P.natDegree := by
        have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P := by
          rw [← hmult]; exact Polynomial.pow_rootMultiplicity_dvd P 1
        have hle := Polynomial.natDegree_le_of_dvd hdvd hP0
        rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
      have hP_tay : 0 = ∑ j ∈ Finset.Ico k (N + 1), hd j * (α - 1) ^ j := by
        have htay := Polynomial.taylor_eval_sub (1 : ℝ) (P.map (Int.castRingHom ℝ)) α
        rw [hroot] at htay
        have hdeg_tay : (Polynomial.taylor (1 : ℝ) (P.map (Int.castRingHom ℝ))).natDegree ≤ N := by
          have h1 : (P.map (Int.castRingHom ℝ)).natDegree ≤ N :=
            Polynomial.natDegree_map_le.trans hdeg
          rw [Polynomial.taylor_apply]
          exact Polynomial.natDegree_comp_le.trans (by
            have hlin : (Polynomial.X + Polynomial.C (1 : ℝ)).natDegree = 1 :=
              Polynomial.natDegree_X_add_C 1
            rw [hlin, mul_one]; exact h1)
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_tay)] at htay
        have hzero : ∀ j < k, hd j = 0 := by
          intro j hjk
          have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P := by
            rw [← hmult]; exact Polynomial.pow_rootMultiplicity_dvd P 1
          have hcoeff0 : (Polynomial.taylor 1 P).coeff j = 0 := by
            rcases hdvd with ⟨Q, rfl⟩
            rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C,
              Polynomial.coeff_X_pow_mul']
            rw [ite_eq_right (by omega : ¬k ≤ j)]
          rw [Polynomial.taylor_coeff] at hcoeff0
          dsimp only [hd]
          exact_mod_cast hcoeff0
        have hcoeff_map : ∀ j : ℕ,
            (Polynomial.taylor (1 : ℝ) (P.map (Int.castRingHom ℝ))).coeff j = hd j := by
          intro j
          rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map,
            show (1 : ℝ) = (Int.castRingHom ℝ) 1 by simp, Polynomial.eval_map_apply]
          simp [hd]
        have hsum_all :
            ∑ j ∈ Finset.range (N + 1), hd j * (α - 1) ^ j = 0 := by
          calc
            ∑ j ∈ Finset.range (N + 1), hd j * (α - 1) ^ j
              = ∑ j ∈ Finset.range (N + 1),
                  (Polynomial.taylor (1 : ℝ) (P.map (Int.castRingHom ℝ))).coeff j * (α - 1) ^ j :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_map]
            _ = 0 := htay
        have hkN : k ≤ N + 1 := by omega
        rw [← Finset.sum_range_add_sum_Ico _ hkN] at hsum_all
        have hlo : ∑ j ∈ Finset.range k, hd j * (α - 1) ^ j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (Finset.mem_range.mp hj), zero_mul]
        linarith
      -- Extract |h_k| ≥ 1
      have hhk_ne : (Polynomial.hasseDeriv k P).eval 1 ≠ 0 := by
        intro h0
        have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ (k + 1) ∣ P := by
          have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ P := by
            rw [← hmult]; exact Polynomial.pow_rootMultiplicity_dvd P 1
          rcases hdvd with ⟨Q, hQ⟩
          have hQ1 : Q.eval 1 = 0 := by
            have ht : Polynomial.taylor 1 P = Polynomial.X ^ k * Polynomial.taylor 1 Q := by
              rw [hQ, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C]
            have hc := congrArg (fun p : ℤ[X] ↦ p.coeff k) ht
            rw [Polynomial.taylor_coeff, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
              Nat.sub_self, Polynomial.taylor_coeff_zero] at hc
            omega
          rcases Polynomial.dvd_iff_isRoot.mpr hQ1 with ⟨R, hR⟩
          exact ⟨R, by rw [hQ, hR, pow_succ]; ring⟩
        have hle := (Polynomial.le_rootMultiplicity_iff hP0).mpr hdvd1
        omega
      have hhk_ge1 : (1 : ℝ) ≤ |hd k| := by
        have : (1 : ℤ) ≤ |(Polynomial.hasseDeriv k P).eval 1| := Int.one_le_abs hhk_ne
        dsimp only [hd]
        exact_mod_cast this
      -- Divide Taylor sum by (α - 1)^k and isolate h_k
      have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      have hdiv_sum :
          hd k + hd (k + 1) * (α - 1) +
              ∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k) = 0 := by
        have hkN : k ≤ N := by omega
        have hfactor :
            ∑ j ∈ Finset.Ico k (N + 1), hd j * (α - 1) ^ j =
              (α - 1) ^ k * ∑ j ∈ Finset.Ico k (N + 1), hd j * (α - 1) ^ (j - k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : k ≤ j := (Finset.mem_Ico.mp hj).1
          rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hjk]
        rw [hfactor] at hP_tay
        have hsum0 : ∑ j ∈ Finset.Ico k (N + 1), hd j * (α - 1) ^ (j - k) = 0 := by
          rcases mul_eq_zero.mp hP_tay.symm with hpow | hsum
          · exact absurd hpow (pow_ne_zero k hα1_ne)
          · exact hsum
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < N + 1)] at hsum0
        simp only [Nat.sub_self, pow_zero, mul_one] at hsum0
        by_cases hk1N : k + 1 < N + 1
        · rw [Finset.sum_eq_sum_Ico_succ_bot hk1N] at hsum0
          simp only [Nat.add_sub_cancel_left, pow_one] at hsum0
          linarith
        · have hdeg_lt : P.natDegree < k + 1 := by omega
          have hzero1 : hd (k + 1) = 0 := by
            dsimp only [hd]
            rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree P (k + 1) hdeg_lt,
              Polynomial.eval_zero, Int.cast_zero]
          have hemp1 : Finset.Ico (k + 1) (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          have hemp2 : Finset.Ico (k + 2) (N + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hemp1, Finset.sum_empty, add_zero] at hsum0
          rw [hzero1, hemp2, Finset.sum_empty]
          simp [hsum0]
      -- Apply Chebyshev bound to h_{k+1} - c * h_k
      obtain ⟨c, hc_le, hcheb⟩ := hbound hN hdeg hP1 hmult
      change |hd (k + 1) - c * hd k| ≤ _ at hcheb
      have hrearr :
          hd k * (1 + c * (α - 1)) =
            -(hd (k + 1) - c * hd k) * (α - 1) -
            ∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k) := by
        linarith
      -- Bound tail ∑_{j ≥ k+2} |h_j| δ^(j-k) ≤ 2 * (N+1)^(k+3) * δ^2
      have htail :
          |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)| ≤
            2 * ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 := by
        have hterm : ∀ j ∈ Finset.Ico (k + 2) (N + 1),
            |hd j * (α - 1) ^ (j - k)| ≤
              ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 * (1 / 2 : ℝ) ^ (j - (k + 2)) := by
          intro j hj
          have hjk2 : k + 2 ≤ j := (Finset.mem_Ico.mp hj).1
          have hhj : |hd j| ≤ ((N : ℝ) + 1) ^ (j + 1) := by
            have h1 := abs_eval_one_hasseDeriv_le hdeg hP1 j
            simp only [Nat.cast_one, one_mul] at h1
            have hfac_ge : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by
              exact_mod_cast Nat.factorial_pos j
            have hle : ((N : ℝ) + 1) ^ (j + 1) / (Nat.factorial j : ℝ) ≤
                ((N : ℝ) + 1) ^ (j + 1) :=
              div_le_self (by positivity) hfac_ge
            exact h1.trans hle
          rw [abs_mul, abs_pow, show |α - 1| = δ from abs_sub_comm α 1]
          have hsplit_pow : ((N : ℝ) + 1) ^ (j + 1) * δ ^ (j - k) =
              ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 * (((N : ℝ) + 1) * δ) ^ (j - (k + 2)) := by
            rw [mul_pow, show j + 1 = (k + 3) + (j - (k + 2)) by omega,
              show j - k = 2 + (j - (k + 2)) by omega, pow_add, pow_add]
            ring
          calc
            |hd j| * δ ^ (j - k)
              ≤ ((N : ℝ) + 1) ^ (j + 1) * δ ^ (j - k) :=
                mul_le_mul_of_nonneg_right hhj (pow_nonneg hδ_pos.le _)
            _ = ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 * (((N : ℝ) + 1) * δ) ^ (j - (k + 2)) := hsplit_pow
            _ ≤ ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 * (1 / 2 : ℝ) ^ (j - (k + 2)) := by
                gcongr
        calc
          |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)|
            ≤ ∑ j ∈ Finset.Ico (k + 2) (N + 1), |hd j * (α - 1) ^ (j - k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Ico (k + 2) (N + 1),
                ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 * (1 / 2 : ℝ) ^ (j - (k + 2)) :=
              Finset.sum_le_sum hterm
          _ = ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 *
                ∑ j ∈ Finset.Ico (k + 2) (N + 1), (1 / 2 : ℝ) ^ (j - (k + 2)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 * 2 := by
              gcongr
              have hshift :
                  ∑ j ∈ Finset.Ico (k + 2) (N + 1), (1 / 2 : ℝ) ^ (j - (k + 2)) =
                    ∑ t ∈ Finset.range (N + 1 - (k + 2)), (1 / 2 : ℝ) ^ t := by
                refine Finset.sum_bij (fun j _ ↦ j - (k + 2)) ?_ ?_ ?_ ?_
                · intro j hj
                  have := Finset.mem_Ico.mp hj
                  exact Finset.mem_range.mpr (by omega)
                · intro j₁ hj₁ j₂ hj₂ heq
                  have := Finset.mem_Ico.mp hj₁
                  have := Finset.mem_Ico.mp hj₂
                  omega
                · intro t ht
                  have := Finset.mem_range.mp ht
                  exact ⟨t + (k + 2), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro _ _; rfl
              rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1 - (k + 2)) := by positivity
              rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
              linarith
          _ = 2 * ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 := by ring
      -- Bound 2 * (N+1)^(k+3) * δ^2 ≤ 2 * 2^(k+3) * A * N^(k+1) * δ
      have htail_lin : 2 * ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 ≤
          2 * (2 : ℝ) ^ (k + 3) * A * (N : ℝ) ^ (k + 1) * δ := by
        have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
        have hpow_ratio :
            ((N : ℝ) + 1) ^ (k + 3) * δ ≤ (2 : ℝ) ^ (k + 3) * A * (N : ℝ) ^ (k + 1) := by
          have h1 : ((N : ℝ) + 1) ^ (k + 3) * δ < ((N : ℝ) + 1) * A := by
            have hmul := mul_lt_mul_of_pos_left hbig (by positivity : 0 < ((N : ℝ) + 1) ^ (k + 3))
            have heq : ((N : ℝ) + 1) ^ (k + 3) * (A / ((N : ℝ) + 1) ^ (k + 2)) =
                ((N : ℝ) + 1) * A := by
              rw [pow_succ ((N : ℝ) + 1) (k + 2)]
              field_simp [hN1pos.ne']
            linarith
          have h2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 3) * (N : ℝ) ^ (k + 1) := by
            have hpowN : (N : ℝ) ≤ (N : ℝ) ^ (k + 1) := by
              calc
                (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (N : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
            have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
              calc
                (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
                _ ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
            nlinarith
          nlinarith
        have hsq : 2 * ((N : ℝ) + 1) ^ (k + 3) * δ ^ 2 =
            2 * (((N : ℝ) + 1) ^ (k + 3) * δ) * δ := by ring
        rw [hsq]
        nlinarith
      -- Take absolute values of hrearr and combine: 1 ≤ (N^(k+2) / A + K * N^(k+1)) * δ
      have hhk_le : |hd k| ≤
          |hd k| * |c| * δ + |hd (k + 1) - c * hd k| * δ +
            |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)| := by
        have h1 : |hd k * (1 + c * (α - 1))| ≤
            |hd (k + 1) - c * hd k| * δ +
              |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)| := by
          rw [hrearr]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, show |α - 1| = δ from abs_sub_comm α 1]
        have h2 : |hd k| - |hd k| * |c| * δ ≤ |hd k * (1 + c * (α - 1))| := by
          rw [abs_mul]
          have h3 : 1 - |c| * δ ≤ |1 + c * (α - 1)| := by
            have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(c * (α - 1)))
            rw [sub_neg_eq_add, abs_one, abs_neg, abs_mul,
              show |α - 1| = δ from abs_sub_comm α 1] at this
            linarith
          have hnn : 0 ≤ |hd k| := abs_nonneg _
          have hmul := mul_le_mul_of_nonneg_left h3 hnn
          linarith
        linarith
      have hhk_pos : 0 < |hd k| := by linarith
      have hmain_ineq : 1 ≤ ((N : ℝ) ^ (k + 2) / A + K * (N : ℝ) ^ (k + 1)) * δ := by
        have hdiv : 1 ≤ |c| * δ +
            (|hd (k + 1) - c * hd k| * δ +
              |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)|) / |hd k| := by
          have h1 := (div_le_div_iff_of_pos_right hhk_pos).mpr hhk_le
          rw [div_self hhk_pos.ne'] at h1
          have h2 : (|hd k| * |c| * δ + |hd (k + 1) - c * hd k| * δ +
                |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)|) / |hd k| =
              |c| * δ + (|hd (k + 1) - c * hd k| * δ +
                |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)|) / |hd k| := by
            field_simp [hhk_pos.ne']
            ring
          linarith
        have hdiv_le :
            (|hd (k + 1) - c * hd k| * δ +
              |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)|) / |hd k| ≤
            |hd (k + 1) - c * hd k| * δ +
              |∑ j ∈ Finset.Ico (k + 2) (N + 1), hd j * (α - 1) ^ (j - k)| :=
          div_le_self (by positivity) hhk_ge1
        have hcheb_rw : ((N : ℝ) / 4) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) * ((N : ℝ) + C) =
            (N : ℝ) ^ (k + 2) / A + (C / A) * (N : ℝ) ^ (k + 1) := by
          dsimp only [A]
          rw [div_pow, pow_succ (N : ℝ) (k + 1)]
          have hfac0 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero (k + 1)
          field_simp [hfac0]
        have hc_pow : |c| ≤ B * (N : ℝ) ^ (k + 1) := by
          have hN_le_pow : (N : ℝ) ≤ (N : ℝ) ^ (k + 1) := by
            calc
              (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (N : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          exact hc_le.trans (mul_le_mul_of_nonneg_left hN_le_pow hB0)
        have hcheb_mul := mul_le_mul_of_nonneg_right (hcheb.trans hcheb_rw.le) hδ_pos.le
        have hc_mul := mul_le_mul_of_nonneg_right hc_pow hδ_pos.le
        dsimp only [K]
        linarith
      -- Conclude δ ≥ A / N^(k+2) - (A^2 * K) / N^(k+3) ≥ A / (N+1)^(k+2) - c₁ / N^(k+3)
      have hden_pos : 0 < (N : ℝ) ^ (k + 2) / A + K * (N : ℝ) ^ (k + 1) := by positivity
      have hδ_ge : 1 / ((N : ℝ) ^ (k + 2) / A + K * (N : ℝ) ^ (k + 1)) ≤ δ :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      have hdiff_ge :
          A / (N : ℝ) ^ (k + 2) - A ^ 2 * K / (N : ℝ) ^ (k + 3) ≤
            1 / ((N : ℝ) ^ (k + 2) / A + K * (N : ℝ) ^ (k + 1)) := by
        rw [le_div_iff₀ hden_pos]
        have hsimp :
            (A / (N : ℝ) ^ (k + 2) - A ^ 2 * K / (N : ℝ) ^ (k + 3)) *
                ((N : ℝ) ^ (k + 2) / A + K * (N : ℝ) ^ (k + 1)) =
              1 - (A * K / (N : ℝ)) ^ 2 := by
          rw [pow_succ (N : ℝ) (k + 2), pow_succ (N : ℝ) (k + 1)]
          field_simp [hNpos.ne', hApos.ne']
          ring
        rw [hsimp]
        have hsq_nn : 0 ≤ (A * K / (N : ℝ)) ^ 2 := sq_nonneg _
        linarith
      have hmono_A : A / ((N : ℝ) + 1) ^ (k + 2) ≤ A / (N : ℝ) ^ (k + 2) :=
        div_le_div_of_nonneg_left hApos.le (by positivity)
          (pow_le_pow_left₀ hNpos.le (by linarith) (k + 2))
      have hmono_c : A ^ 2 * K / (N : ℝ) ^ (k + 3) ≤ c₁ / (N : ℝ) ^ (k + 3) := by
        gcongr
        exact le_max_right _ _
      linarith


end Papers.arxiv_2405_02479

end
