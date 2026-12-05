module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11660.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperparameter Identities, Step-Size Estimates, and Tradeoff Scaling

Proves all parameter identities, adaptive step-size inequalities, telescoping reciprocal bounds,
harmonic cube-sum estimates, and batch-size / local-update tradeoff identities appearing in
Theorem 1 (`main.tex:1278-1295`, `1300`) and Theorem 2 (`main.tex:1332-1363`) of
`arXiv:2412.11660`.

## Main results

* `Papers.arxiv_2412_11660.paramC_eq`: exact identity
  `c = (8L)^2 / (bN) + σ^2 / (24 L E k^3) = L^2 (64 / (bN) + 1 / (24 (bN)^2 E))`
  (`main.tex:1280`, `1337`).
* `Papers.arxiv_2412_11660.stepSize_le`, `Papers.arxiv_2412_11660.momentumWeight_le_one`:
  `η_t ≤ 1 / (16 L E)` and `β_{t+1} = c η_t^2 ∈ (0, 1]`.
* `Papers.arxiv_2412_11660.inv_stepSize_sub_prev_le`:
  `1 / η_t - 1 / η_{t-1} ≤ (σ^2 / (24 L E k^3)) η_t`.
* `Papers.arxiv_2412_11660.sum_stepSize_cube_le`:
  `∑_{t < T} η_t^3 ≤ (k^3 / σ^2) log(T + 1)`.
* `Papers.arxiv_2412_11660.two_div_stepSize_mul_T_le`:
  `2 / (η_{T-1} T) ≤ 32 L E / T + 2 L / ((bN)^{2/3} T^{2/3})`.
* `Papers.arxiv_2412_11660.rate_term_E_div_T`,
  `Papers.arxiv_2412_11660.rate_term_bN_T`,
  `Papers.arxiv_2412_11660.complexity_scaling_identities`:
  exponent matching for `E = Θ((T/N^2)^{v/3})` and `b = Θ((T/N^2)^{(1-v)/2})` (`main.tex:1283-1285`,
  `1300`, `1354-1360`).
-/

public section

open Finset Real

namespace Papers.arxiv_2412_11660

/-! ### Adaptive step-size and momentum schedule (`main.tex:1278-1289, 1332-1347`) -/

/-- Hyperparameter `k = (b N)^{2/3} σ^{2/3} / L` (`main.tex:1280`, `1336`). -/
@[expose]
noncomputable def paramK (L σ : ℝ) (b N : ℕ) : ℝ :=
  (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3)) / L

/-- Hyperparameter `c = (8L)^2 / (bN) + σ^2 / (24 L E k^3)` (`main.tex:1280`, `1337`). -/
@[expose]
noncomputable def paramC (L σ : ℝ) (b N E : ℕ) : ℝ :=
  (8 * L) ^ 2 / ((b : ℝ) * (N : ℝ)) + σ ^ 2 / (24 * L * (E : ℝ) * paramK L σ b N ^ 3)

/-- Literal formula for `w` printed in `main.tex:1280, 1338`:
`max { (4 L k E)^3 - σ^2 t, 2 σ^2, (c k / (16 L E))^3 }`.
Retained for the counterexample in `Witnesses.lean` showing that `c η_1^2 > 1` at
`L = σ = b = N = E = t = 1`. -/
@[expose]
noncomputable def paramWLiteral (L σ : ℝ) (b N E t : ℕ) : ℝ :=
  max ((4 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 * (t : ℝ))
    (max (2 * σ ^ 2) ((paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3))

/-- Repaired constant `w = max { (16 L k E)^3 - σ^2, 2 σ^2, (c k / (16 L E))^3 }`,
ensuring both `η_t ≤ 1 / (16 L E)` and `β_{t+1} = c η_t^2 ∈ (0, 1]` for all `t ≥ 0`. -/
@[expose]
noncomputable def paramW (L σ : ℝ) (b N E : ℕ) : ℝ :=
  max ((16 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2)
    (max (2 * σ ^ 2) ((paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3))

/-- Adaptive step size `η_t = k / (w + σ^2 (t + 1))^{1/3}` for `t : ℕ` (`main.tex:1279`,
1-indexed as `t + 1 ≥ 1`). -/
@[expose]
noncomputable def stepSize (L σ : ℝ) (b N E : ℕ) (t : ℕ) : ℝ :=
  paramK L σ b N / (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)

/-- Step size using the literal `paramWLiteral` (`main.tex:1279-1280`) for counterexample
verification. -/
@[expose]
noncomputable def stepSizeLiteral (L σ : ℝ) (b N E t : ℕ) : ℝ :=
  paramK L σ b N / (paramWLiteral L σ b N E t + σ ^ 2 * (t : ℝ)) ^ ((1 : ℝ) / 3)

/-- Shifted step size `η_{t-1}` with `η_{-1} := η_0` used in the Lyapunov potential. -/
@[expose]
noncomputable def prevStepSize (L σ : ℝ) (b N E : ℕ) : ℕ → ℝ
  | 0 => stepSize L σ b N E 0
  | t + 1 => stepSize L σ b N E t

/-- Momentum parameter `β_{t+1} = c η_t^2` used in the two-sided momentum recursion. -/
@[expose]
noncomputable def momentumWeight (L σ : ℝ) (b N E : ℕ) (t : ℕ) : ℝ :=
  paramC L σ b N E * stepSize L σ b N E t ^ 2

/-- Closed-form expression for `paramK`. -/
theorem paramK_eq (L σ : ℝ) (b N : ℕ) :
    paramK L σ b N = (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3)) / L := rfl

/-- Closed-form expression for `paramWLiteral`. -/
theorem paramWLiteral_eq (L σ : ℝ) (b N E t : ℕ) :
    paramWLiteral L σ b N E t =
      max ((4 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 * (t : ℝ))
        (max (2 * σ ^ 2) ((paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3)) := rfl

/-- Closed-form expression for `stepSizeLiteral`. -/
theorem stepSizeLiteral_eq (L σ : ℝ) (b N E t : ℕ) :
    stepSizeLiteral L σ b N E t =
      paramK L σ b N / (paramWLiteral L σ b N E t + σ ^ 2 * (t : ℝ)) ^ ((1 : ℝ) / 3) := rfl

/-- Base case `prevStepSize ... 0 = stepSize ... 0`. -/
theorem prevStepSize_zero (L σ : ℝ) (b N E : ℕ) :
    prevStepSize L σ b N E 0 = stepSize L σ b N E 0 := rfl

/-- Successor case `prevStepSize ... (t + 1) = stepSize ... t`. -/
theorem prevStepSize_succ (L σ : ℝ) (b N E t : ℕ) :
    prevStepSize L σ b N E (t + 1) = stepSize L σ b N E t := rfl

/-- Closed-form expression `momentumWeight ... t = paramC ... * stepSize ... t ^ 2`. -/
theorem momentumWeight_eq (L σ : ℝ) (b N E t : ℕ) :
    momentumWeight L σ b N E t = paramC L σ b N E * stepSize L σ b N E t ^ 2 := rfl

/-! ### Elementary cube-root algebraic inequalities -/

/-- For `a, b ≥ 0`, `(a + b)^{1/3} ≤ a^{1/3} + b^{1/3}`. -/
private lemma rpow_one_third_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ ((1 : ℝ) / 3) ≤ a ^ ((1 : ℝ) / 3) + b ^ ((1 : ℝ) / 3) := by
  set u := a ^ ((1 : ℝ) / 3)
  set v := b ^ ((1 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg ha _
  have hv : 0 ≤ v := Real.rpow_nonneg hb _
  have hu3 : u ^ 3 = a := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul ha]; norm_num
  have hv3 : v ^ 3 = b := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hb]; norm_num
  have hle : a + b ≤ (u + v) ^ 3 := by
    have : (u + v) ^ 3 = u ^ 3 + v ^ 3 + 3 * u * v * (u + v) := by ring
    rw [this, hu3, hv3]
    nlinarith [mul_nonneg (mul_nonneg hu hv) (add_nonneg hu hv)]
  have huv : 0 ≤ u + v := add_nonneg hu hv
  calc
    (a + b) ^ ((1 : ℝ) / 3) ≤ ((u + v) ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (add_nonneg ha hb) hle (by norm_num)
    _ = u + v := by
      rw [← Real.rpow_natCast (u + v) 3, ← Real.rpow_mul huv]; norm_num

/-- Concavity inequality for cube root without calculus: for `0 < x ≤ y`,
`y^{1/3} - x^{1/3} ≤ (y - x) / (3 x^{2/3})`. -/
private lemma rpow_one_third_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3) ≤ (y - x) / (3 * x ^ ((2 : ℝ) / 3)) := by
  set u := y ^ ((1 : ℝ) / 3)
  set v := x ^ ((1 : ℝ) / 3)
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hv : 0 < v := Real.rpow_pos_of_pos hx _
  have huv : v ≤ u := Real.rpow_le_rpow hx.le hxy (by norm_num)
  have hu3 : u ^ 3 = y := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hy.le]; norm_num
  have hv3 : v ^ 3 = x := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hx.le]; norm_num
  have hv2 : v ^ 2 = x ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hx.le]; norm_num
  have hfact : (u - v) * (u ^ 2 + u * v + v ^ 2) = y - x := by
    calc
      (u - v) * (u ^ 2 + u * v + v ^ 2) = u ^ 3 - v ^ 3 := by ring
      _ = y - x := by rw [hu3, hv3]
  have hdenom : 3 * v ^ 2 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  rw [← hv2, ← hfact]
  exact mul_le_mul_of_nonneg_left hdenom (sub_nonneg.mpr huv)

/-- Telescoping harmonic-to-log upper bound: `∑_{t < T} 1 / (t + 2) ≤ log (T + 1)`. -/
private lemma sum_inv_add_two_le_log (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 2)⁻¹ ≤ Real.log ((T : ℝ) + 1) := by
  have hstep : ∀ t : ℕ,
      ((t : ℝ) + 2)⁻¹ ≤ Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1) := by
    intro t
    have h1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hratio : (0 : ℝ) < ((t : ℝ) + 2) / ((t : ℝ) + 1) := div_pos h2 h1
    have hlog := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div h2.ne' h1.ne'] at hlog
    have hEq : 1 - (((t : ℝ) + 2) / ((t : ℝ) + 1))⁻¹ = ((t : ℝ) + 2)⁻¹ := by
      field_simp [h1.ne', h2.ne']
      ring
    linarith
  calc
    ∑ t ∈ Finset.range T, ((t : ℝ) + 2)⁻¹
        ≤ ∑ t ∈ Finset.range T, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
    _ = ∑ t ∈ Finset.range T, (Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 2; push_cast; ring
    _ = Real.log ((T : ℝ) + 1) - Real.log ((0 : ℕ) + 1) :=
          Finset.sum_range_sub (fun t : ℕ ↦ Real.log ((t : ℝ) + 1)) T
    _ = Real.log ((T : ℝ) + 1) := by simp

/-! ### Identities and bounds for `paramK`, `paramC`, `paramW`, `stepSize`, `momentumWeight` -/

section Schedule

variable {L σ : ℝ} {b N E : ℕ}

/-- Strict positivity of `k = (b N)^{2/3} σ^{2/3} / L`. -/
theorem paramK_pos (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) :
    0 < paramK L σ b N := by
  unfold paramK
  have hbN : (0 : ℝ) < (b : ℝ) * (N : ℝ) := by positivity
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hbN _) (Real.rpow_pos_of_pos hσ _)) hL

/-- Exact cube `k^3 = (b N)^2 σ^2 / L^3`. -/
theorem paramK_cube (L : ℝ) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) :
    paramK L σ b N ^ 3 = ((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 / L ^ 3 := by
  unfold paramK
  have hbN : (0 : ℝ) ≤ (b : ℝ) * (N : ℝ) := by positivity
  rw [div_pow, mul_pow]
  have h1 : (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3)) ^ 3 = ((b : ℝ) * (N : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbN]
    norm_num
  have h2 : (σ ^ ((2 : ℝ) / 3)) ^ 3 = σ ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hσ.le]
    norm_num
  rw [h1, h2]

/-- Exact algebraic identity for `c` (`main.tex:1280`, `1337`):
`c = (8L)^2 / (bN) + σ^2 / (24 L E k^3) = L^2 (64 / (bN) + 1 / (24 (bN)^2 E))`. -/
theorem paramC_eq (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) :
    paramC L σ b N E =
      L ^ 2 * (64 / ((b : ℝ) * (N : ℝ)) + 1 / (24 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ))) := by
  unfold paramC
  rw [paramK_cube L hσ hb hN]
  have hbN : (b : ℝ) * (N : ℝ) ≠ 0 := by positivity
  have hEr : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.ne'
  field_simp [hL.ne', hσ.ne', hbN, hEr]
  ring

/-- Strict positivity of `c`. -/
theorem paramC_pos (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) :
    0 < paramC L σ b N E := by
  rw [paramC_eq hL hσ hb hN hE]
  positivity

/-- Convenient upper bound `c ≤ 65 L^2 / (b N)` for `b, N, E ≥ 1`. -/
theorem paramC_le (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) :
    paramC L σ b N E ≤ 65 * L ^ 2 / ((b : ℝ) * (N : ℝ)) := by
  rw [paramC_eq hL hσ hb hN hE]
  have hbN1 : (1 : ℝ) ≤ (b : ℝ) * (N : ℝ) := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hE1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hbN_pos : (0 : ℝ) < (b : ℝ) * (N : ℝ) := by linarith
  have hterm : 1 / (24 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ)) ≤ 1 / ((b : ℝ) * (N : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) hbN_pos]
    nlinarith
  have hsum :
      64 / ((b : ℝ) * (N : ℝ)) + 1 / (24 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ)) ≤
        65 / ((b : ℝ) * (N : ℝ)) := by
    linarith [show (64 : ℝ) / ((b : ℝ) * (N : ℝ)) + 1 / ((b : ℝ) * (N : ℝ)) =
      65 / ((b : ℝ) * (N : ℝ)) by ring]
  calc
    L ^ 2 * (64 / ((b : ℝ) * (N : ℝ)) + 1 / (24 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ)))
        ≤ L ^ 2 * (65 / ((b : ℝ) * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg L)
    _ = 65 * L ^ 2 / ((b : ℝ) * (N : ℝ)) := by ring

/-- Exact evaluation of the repaired `w`: for all `b, N, E ≥ 1` and `L, σ > 0`, the first
branch `(16 L k E)^3 - σ^2` always attains the maximum. -/
theorem paramW_eq (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) :
    paramW L σ b N E = (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 := by
  unfold paramW
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hbN1 : (1 : ℝ) ≤ (b : ℝ) * (N : ℝ) := by nlinarith
  have hkpos := paramK_pos hL hσ hb hN
  have h16cube :
      (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 =
        4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 * σ ^ 2 := by
    calc
      (16 * L * paramK L σ b N * (E : ℝ)) ^ 3
          = 4096 * L ^ 3 * (E : ℝ) ^ 3 * paramK L σ b N ^ 3 := by ring
      _ = 4096 * L ^ 3 * (E : ℝ) ^ 3 * (((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 / L ^ 3) := by
            rw [paramK_cube L hσ hb hN]
      _ = 4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 * σ ^ 2 := by
            field_simp [hL.ne']
  have hge1 : 2 * σ ^ 2 ≤ (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 := by
    rw [h16cube]
    have hprod : (1 : ℝ) ≤ ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ ((b : ℝ) * (N : ℝ)) ^ 2 := one_le_pow₀ hbN1
      have h2 : (1 : ℝ) ≤ (E : ℝ) ^ 3 := one_le_pow₀ hE1
      nlinarith
    nlinarith [sq_pos_of_pos hσ]
  have hge2 :
      (paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3 ≤
        (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 := by
    have hc_le := paramC_le hL hσ hb hN hE
    have hbase_le :
        paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ)) ≤
          (65 / 16) * (L * paramK L σ b N) := by
      have hnum : paramC L σ b N E * paramK L σ b N ≤
          (65 * L ^ 2 / ((b : ℝ) * (N : ℝ))) * paramK L σ b N :=
        mul_le_mul_of_nonneg_right hc_le hkpos.le
      calc
        paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))
            ≤ (65 * L ^ 2 / ((b : ℝ) * (N : ℝ))) * paramK L σ b N / (16 * L * (E : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = (65 / 16) * (L * paramK L σ b N) / (((b : ℝ) * (N : ℝ)) * (E : ℝ)) := by
              field_simp [hL.ne', hE1]
        _ ≤ (65 / 16) * (L * paramK L σ b N) := by
              refine div_le_self (by positivity) ?_
              nlinarith
    have hbase_nonneg : 0 ≤ paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ)) := by
      have := paramC_pos hL hσ hb hN hE; positivity
    have hcube1 :
        (paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3 ≤
          ((65 / 16 : ℝ) * (L * paramK L σ b N)) ^ 3 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 3
    have hLk3 : (L * paramK L σ b N) ^ 3 = ((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 := by
      rw [mul_pow, paramK_cube L hσ hb hN]
      field_simp [hL.ne']
    have hcube2 :
        ((65 / 16 : ℝ) * (L * paramK L σ b N)) ^ 3 =
          (65 / 16 : ℝ) ^ 3 * ((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 := by
      rw [mul_pow, hLk3]; ring
    rw [hcube2] at hcube1
    rw [h16cube]
    have hprod1 : (1 : ℝ) ≤ ((b : ℝ) * (N : ℝ)) ^ 2 := one_le_pow₀ hbN1
    have hE3 : (1 : ℝ) ≤ (E : ℝ) ^ 3 := one_le_pow₀ hE1
    have hcoeff : (65 / 16 : ℝ) ^ 3 + 1 ≤ 4096 := by norm_num
    have hstep1 :
        ((65 / 16 : ℝ) ^ 3 + 1) * ((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 ≤
          4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 * σ ^ 2 := by
      have hA : ((65 / 16 : ℝ) ^ 3 + 1) * ((b : ℝ) * (N : ℝ)) ^ 2 ≤
          4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 := by
        calc
          ((65 / 16 : ℝ) ^ 3 + 1) * ((b : ℝ) * (N : ℝ)) ^ 2
              ≤ 4096 * ((b : ℝ) * (N : ℝ)) ^ 2 := by nlinarith
          _ ≤ 4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 := by nlinarith
      nlinarith [sq_pos_of_pos hσ]
    nlinarith [sq_pos_of_pos hσ]
  exact max_eq_left (max_le hge1 hge2)

/-- Lower bound `2 σ^2 ≤ w`. -/
theorem two_sigma_sq_le_paramW (L σ : ℝ) (b N E : ℕ) :
    2 * σ ^ 2 ≤ paramW L σ b N E :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Lower bound `(16 L k E)^3 - σ^2 ≤ w`. -/
theorem cube_sub_sigma_sq_le_paramW (L σ : ℝ) (b N E : ℕ) :
    (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 ≤ paramW L σ b N E :=
  le_max_left _ _

/-- Lower bound `(c k / (16 L E))^3 ≤ w`. -/
theorem ck_div_cube_le_paramW (L σ : ℝ) (b N E : ℕ) :
    (paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3 ≤ paramW L σ b N E :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Strict positivity of `w`. -/
theorem paramW_pos (hσ : 0 < σ) (L : ℝ) (b N E : ℕ) :
    0 < paramW L σ b N E :=
  lt_of_lt_of_le (by positivity) (two_sigma_sq_le_paramW L σ b N E)

/-- Upper bound `w ≤ (16 L k E)^3`. -/
theorem paramW_le_cube (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) :
    paramW L σ b N E ≤ (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 := by
  rw [paramW_eq hL hσ hb hN hE]
  linarith [sq_nonneg σ]

/-- Strict positivity of `η_t`. -/
theorem stepSize_pos (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (E t : ℕ) :
    0 < stepSize L σ b N E t := by
  unfold stepSize
  have hw := paramW_pos hσ L b N E
  have hden : 0 < paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by positivity
  exact div_pos (paramK_pos hL hσ hb hN) (Real.rpow_pos_of_pos hden _)

/-- Strict positivity of `η_{t-1}`. -/
theorem prevStepSize_pos (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (E t : ℕ) :
    0 < prevStepSize L σ b N E t := by
  cases t with
  | zero => exact stepSize_pos hL hσ hb hN E 0
  | succ t => exact stepSize_pos hL hσ hb hN E t

/-- The adaptive step size `η_t` is antitone (non-increasing) in `t`. -/
theorem stepSize_antitone (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (E : ℕ) :
    Antitone (stepSize L σ b N E) := by
  intro s t hst
  unfold stepSize
  have hw := paramW_pos hσ L b N E
  have hs_pos : 0 < paramW L σ b N E + σ ^ 2 * ((s : ℝ) + 1) := by positivity
  have hle : paramW L σ b N E + σ ^ 2 * ((s : ℝ) + 1) ≤
      paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
    have : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst
    nlinarith [sq_nonneg σ]
  exact div_le_div_of_nonneg_left (paramK_pos hL hσ hb hN).le
    (Real.rpow_pos_of_pos hs_pos _)
    (Real.rpow_le_rpow hs_pos.le hle (by norm_num))

/-- Exact initial step size `η_0 = 1 / (16 L E)`. -/
theorem stepSize_zero_eq (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) :
    stepSize L σ b N E 0 = 1 / (16 * L * (E : ℝ)) := by
  unfold stepSize
  rw [paramW_eq hL hσ hb hN hE]
  have hkpos := paramK_pos hL hσ hb hN
  have hEr : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hbase : 0 ≤ 16 * L * paramK L σ b N * (E : ℝ) := by positivity
  have hsimp :
      (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 - σ ^ 2 + σ ^ 2 * ((0 : ℕ) + 1 : ℝ) =
        (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 := by ring
  rw [hsimp, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase]
  norm_num
  field_simp [hkpos.ne', hL.ne', hEr.ne']

/-- Uniform upper bound `η_t ≤ 1 / (16 L E)` for all `t`. -/
theorem stepSize_le (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) (t : ℕ) :
    stepSize L σ b N E t ≤ 1 / (16 * L * (E : ℝ)) := by
  calc
    stepSize L σ b N E t ≤ stepSize L σ b N E 0 :=
      stepSize_antitone hL hσ hb hN E (Nat.zero_le t)
    _ = 1 / (16 * L * (E : ℝ)) := stepSize_zero_eq hL hσ hb hN hE

/-- Strict positivity of `β_{t+1} = c η_t^2`. -/
theorem momentumWeight_pos (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N)
    (hE : 0 < E) (t : ℕ) :
    0 < momentumWeight L σ b N E t := by
  unfold momentumWeight
  exact mul_pos (paramC_pos hL hσ hb hN hE) (sq_pos_of_pos (stepSize_pos hL hσ hb hN E t))

/-- Upper bound `β_{t+1} = c η_t^2 ≤ 1` for all `t`. -/
theorem momentumWeight_le_one (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N)
    (hE : 0 < E) (t : ℕ) :
    momentumWeight L σ b N E t ≤ 1 := by
  unfold momentumWeight
  have hc_pos := paramC_pos hL hσ hb hN hE
  have hk_pos := paramK_pos hL hσ hb hN
  have hη_pos := stepSize_pos hL hσ hb hN E t
  have hη_le := stepSize_le hL hσ hb hN hE t
  have hEr : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hw_ge := ck_div_cube_le_paramW L σ b N E
  have hden_ge :
      (paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3 ≤
        paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
    have : 0 ≤ σ ^ 2 * ((t : ℝ) + 1) := by positivity
    linarith
  have hbase_pos : 0 < paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ)) := by positivity
  have hrpow_ge :
      paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ)) ≤
        (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by
    calc
      paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))
          = ((paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_pos.le]; norm_num
      _ ≤ (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hden_ge (by norm_num)
  have hcη_le : paramC L σ b N E * stepSize L σ b N E t ≤ 16 * L * (E : ℝ) := by
    unfold stepSize
    rw [mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos (by
      have := paramW_pos hσ L b N E; positivity) _)]
    have hmul := mul_le_mul_of_nonneg_left hrpow_ge (show (0 : ℝ) ≤ 16 * L * (E : ℝ) by positivity)
    have hsimp :
        16 * L * (E : ℝ) * (paramC L σ b N E * paramK L σ b N / (16 * L * (E : ℝ))) =
          paramC L σ b N E * paramK L σ b N := by
      field_simp [hL.ne', hEr.ne']
    linarith
  calc
    paramC L σ b N E * stepSize L σ b N E t ^ 2
        = (paramC L σ b N E * stepSize L σ b N E t) * stepSize L σ b N E t := by ring
    _ ≤ (16 * L * (E : ℝ)) * (1 / (16 * L * (E : ℝ))) :=
          mul_le_mul hcη_le hη_le hη_pos.le (by positivity)
    _ = 1 := by field_simp [hL.ne', hEr.ne']

/-- Consecutive step-size ratio bound: `η_t^2 ≤ 2 η_{t+1}^2`. -/
theorem stepSize_sq_le_two_mul_succ (L : ℝ) (hσ : 0 < σ) (b N E t : ℕ) :
    stepSize L σ b N E t ^ 2 ≤ 2 * stepSize L σ b N E (t + 1) ^ 2 := by
  unfold stepSize
  have hw := two_sigma_sq_le_paramW L σ b N E
  have h1 : 0 < paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
    have := paramW_pos hσ L b N E; positivity
  have h2 : 0 < paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1) := by
    have := paramW_pos hσ L b N E; positivity
  have hden : paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1) ≤
      2 * (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) := by
    push_cast
    nlinarith [sq_pos_of_pos hσ]
  have hpow :
      ((paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2 ≤
        2 * ((paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2 := by
    have hA :
        ((paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2 =
          (paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2.le]; norm_num
    have hB :
        ((paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2 =
          (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1.le]; norm_num
    rw [hA, hB]
    calc
      (paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1)) ^ ((2 : ℝ) / 3)
          ≤ (2 * (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1))) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow h2.le hden (by norm_num)
      _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((2 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) h1.le
      _ ≤ 2 * (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((2 : ℝ) / 3) := by
            gcongr
            calc
              (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := by norm_num
  rw [div_pow, div_pow, mul_div_assoc']
  have hk2 : 0 ≤ paramK L σ b N ^ 2 := sq_nonneg _
  rw [div_le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos h1 _) 2)
    (pow_pos (Real.rpow_pos_of_pos h2 _) 2)]
  calc
    paramK L σ b N ^ 2 *
        ((paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2
        ≤ paramK L σ b N ^ 2 *
          (2 * ((paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow hk2
    _ = 2 * paramK L σ b N ^ 2 *
          ((paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 2 := by ring

/-- Within-epoch step-size ratio bound: if `τ ≤ t` and `t - τ < E`, then `η_τ ≤ 2 η_t`. -/
theorem stepSize_le_two_mul_of_sub_lt (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N)
    (hE : 0 < E) {τ t : ℕ} (hτt : τ ≤ t) (hdiff : t - τ < E) :
    stepSize L σ b N E τ ≤ 2 * stepSize L σ b N E t := by
  unfold stepSize
  have hw := paramW_eq hL hσ hb hN hE
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have h16cube :
      (16 * L * paramK L σ b N * (E : ℝ)) ^ 3 =
        4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 * σ ^ 2 := by
    calc
      (16 * L * paramK L σ b N * (E : ℝ)) ^ 3
          = 4096 * L ^ 3 * (E : ℝ) ^ 3 * paramK L σ b N ^ 3 := by ring
      _ = 4096 * L ^ 3 * (E : ℝ) ^ 3 * (((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 / L ^ 3) := by
            rw [paramK_cube L hσ hb hN]
      _ = 4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 * σ ^ 2 := by
            field_simp [hL.ne']
  have hEσ : (E : ℝ) * σ ^ 2 ≤ paramW L σ b N E + σ ^ 2 := by
    rw [hw, h16cube]
    have hbN1 : (1 : ℝ) ≤ (b : ℝ) * (N : ℝ) := by nlinarith
    have hprod : (1 : ℝ) ≤ ((b : ℝ) * (N : ℝ)) ^ 2 := one_le_pow₀ hbN1
    have hE3 : (E : ℝ) ≤ (E : ℝ) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (E : ℝ) ^ 2 := one_le_pow₀ hE1
      nlinarith
    have hcomb : (E : ℝ) ≤ 4096 * ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 := by
      have : (E : ℝ) ≤ ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 := by
        calc
          (E : ℝ) = 1 * (E : ℝ) := (one_mul _).symm
          _ ≤ ((b : ℝ) * (N : ℝ)) ^ 2 * (E : ℝ) ^ 3 :=
            mul_le_mul hprod hE3 (by linarith) (by positivity)
      linarith
    nlinarith [sq_pos_of_pos hσ]
  have hden_le :
      paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) ≤
        8 * (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1)) := by
    have ht_le : (t : ℝ) ≤ (τ : ℝ) + (E : ℝ) := by
      have : t ≤ τ + E := by omega
      exact_mod_cast this
    have hwpos := paramW_pos hσ L b N E
    nlinarith [sq_pos_of_pos hσ]
  have hτ_pos : 0 < paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1) := by
    have := paramW_pos hσ L b N E; positivity
  have ht_pos : 0 < paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
    have := paramW_pos hσ L b N E; positivity
  have hpow :
      (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3) ≤
        2 * (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by
    calc
      (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)
          ≤ (8 * (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1))) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow ht_pos.le hden_le (by norm_num)
      _ = (8 : ℝ) ^ ((1 : ℝ) / 3) *
            (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1)) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) hτ_pos.le
      _ = 2 * (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by
            have h8 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
                ← Real.rpow_mul (by norm_num)]
              norm_num
            rw [h8]
  rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hτ_pos _)
    (Real.rpow_pos_of_pos ht_pos _)]
  have hk_pos := paramK_pos hL hσ hb hN
  calc
    paramK L σ b N * (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)
        ≤ paramK L σ b N *
          (2 * (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1)) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hpow hk_pos.le
    _ = 2 * paramK L σ b N *
          (paramW L σ b N E + σ ^ 2 * ((τ : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by ring

/-- Key telescoping reciprocal step-size inequality:
`1 / η_t - 1 / η_{t-1} ≤ (σ^2 / (24 L E k^3)) η_t`. -/
theorem inv_stepSize_sub_prev_le (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N)
    (hE : 0 < E) (t : ℕ) :
    (stepSize L σ b N E t)⁻¹ - (prevStepSize L σ b N E t)⁻¹ ≤
      σ ^ 2 / (24 * L * (E : ℝ) * paramK L σ b N ^ 3) * stepSize L σ b N E t := by
  cases t with
  | zero =>
    simp only [prevStepSize, sub_self]
    have hk := paramK_pos hL hσ hb hN
    have hη := stepSize_pos hL hσ hb hN E 0
    positivity
  | succ t =>
    simp only [prevStepSize]
    have hk := paramK_pos hL hσ hb hN
    have hw := paramW_pos hσ L b N E
    have hEr : (0 : ℝ) < E := Nat.cast_pos.mpr hE
    set x := paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)
    set y := paramW L σ b N E + σ ^ 2 * (((t + 1 : ℕ) : ℝ) + 1)
    have hx : 0 < x := by positivity
    have hxy : x ≤ y := by
      dsimp only [x, y]; push_cast; nlinarith [sq_nonneg σ]
    have hyx : y - x = σ ^ 2 := by dsimp only [x, y]; push_cast; ring
    have hinv_diff :
        (stepSize L σ b N E (t + 1))⁻¹ - (stepSize L σ b N E t)⁻¹ =
          (y ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3)) / paramK L σ b N := by
      unfold stepSize
      rw [inv_div, inv_div, sub_div]
    rw [hinv_diff]
    have hconc := rpow_one_third_sub_le hx hxy
    rw [hyx] at hconc
    have hηt_sq : stepSize L σ b N E t ^ 2 = paramK L σ b N ^ 2 / x ^ ((2 : ℝ) / 3) := by
      unfold stepSize
      rw [div_pow]
      have hden : (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hx.le]
        norm_num
      exact congrArg (paramK L σ b N ^ 2 / ·) hden
    have hstep1 :
        (y ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3)) / paramK L σ b N ≤
          σ ^ 2 / (3 * paramK L σ b N ^ 3) * stepSize L σ b N E t ^ 2 := by
      calc
        (y ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3)) / paramK L σ b N
            ≤ (σ ^ 2 / (3 * x ^ ((2 : ℝ) / 3))) / paramK L σ b N :=
              div_le_div_of_nonneg_right hconc hk.le
        _ = σ ^ 2 / (3 * paramK L σ b N ^ 3) * (paramK L σ b N ^ 2 / x ^ ((2 : ℝ) / 3)) := by
              have hx2 : (0 : ℝ) < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx _
              field_simp [hk.ne', hx2.ne']
        _ = σ ^ 2 / (3 * paramK L σ b N ^ 3) * stepSize L σ b N E t ^ 2 := by
              rw [hηt_sq]
    have hratio := stepSize_sq_le_two_mul_succ L hσ b N E t
    have hη_le := stepSize_le hL hσ hb hN hE (t + 1)
    have hη_pos := stepSize_pos hL hσ hb hN E (t + 1)
    calc
      (y ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3)) / paramK L σ b N
          ≤ σ ^ 2 / (3 * paramK L σ b N ^ 3) * stepSize L σ b N E t ^ 2 := hstep1
      _ ≤ σ ^ 2 / (3 * paramK L σ b N ^ 3) * (2 * stepSize L σ b N E (t + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 * σ ^ 2 / (3 * paramK L σ b N ^ 3)) *
            stepSize L σ b N E (t + 1) * stepSize L σ b N E (t + 1) := by ring
      _ ≤ (2 * σ ^ 2 / (3 * paramK L σ b N ^ 3)) *
            (1 / (16 * L * (E : ℝ))) * stepSize L σ b N E (t + 1) := by
            gcongr
      _ = σ ^ 2 / (24 * L * (E : ℝ) * paramK L σ b N ^ 3) * stepSize L σ b N E (t + 1) := by
            field_simp [hL.ne', hEr.ne', hk.ne']; ring

/-- Exact cancellation inequality for the gradient-error Lyapunov coefficient:
`(1 - β_{t+1})^2 / η_t - 1 / η_{t-1} ≤ -(64 L^2 / (b N)) η_t`. -/
theorem one_sub_momentumWeight_sq_div_stepSize_sub_le (hL : 0 < L) (hσ : 0 < σ)
    (hb : 0 < b) (hN : 0 < N) (hE : 0 < E) (t : ℕ) :
    (1 - momentumWeight L σ b N E t) ^ 2 / stepSize L σ b N E t -
        (prevStepSize L σ b N E t)⁻¹ ≤
      -(64 * L ^ 2 / ((b : ℝ) * (N : ℝ))) * stepSize L σ b N E t := by
  have hβpos := momentumWeight_pos hL hσ hb hN hE t
  have hβle := momentumWeight_le_one hL hσ hb hN hE t
  have hηpos := stepSize_pos hL hσ hb hN E t
  have hsq : (1 - momentumWeight L σ b N E t) ^ 2 ≤ 1 - momentumWeight L σ b N E t := by
    nlinarith
  have h1 :
      (1 - momentumWeight L σ b N E t) ^ 2 / stepSize L σ b N E t -
          (prevStepSize L σ b N E t)⁻¹ ≤
        ((stepSize L σ b N E t)⁻¹ - (prevStepSize L σ b N E t)⁻¹) -
          paramC L σ b N E * stepSize L σ b N E t := by
    have hdiv := div_le_div_of_nonneg_right hsq hηpos.le
    have hrewrite :
        (1 - momentumWeight L σ b N E t) / stepSize L σ b N E t =
          (stepSize L σ b N E t)⁻¹ - paramC L σ b N E * stepSize L σ b N E t := by
      unfold momentumWeight
      field_simp [hηpos.ne']
    linarith
  have h2 := inv_stepSize_sub_prev_le hL hσ hb hN hE t
  have hc_def :
      paramC L σ b N E =
        64 * L ^ 2 / ((b : ℝ) * (N : ℝ)) +
          σ ^ 2 / (24 * L * (E : ℝ) * paramK L σ b N ^ 3) := by
    unfold paramC; ring
  rw [hc_def] at h1
  linarith

/-- Sum of cubed step sizes: `∑_{t < T} η_t^3 ≤ (k^3 / σ^2) log (T + 1)`. -/
theorem sum_stepSize_cube_le (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N) (E T : ℕ) :
    ∑ t ∈ Finset.range T, stepSize L σ b N E t ^ 3 ≤
      paramK L σ b N ^ 3 / σ ^ 2 * Real.log ((T : ℝ) + 1) := by
  have hk := paramK_pos hL hσ hb hN
  have hw := two_sigma_sq_le_paramW L σ b N E
  have hterm : ∀ t : ℕ,
      stepSize L σ b N E t ^ 3 ≤ paramK L σ b N ^ 3 / σ ^ 2 * ((t : ℝ) + 2)⁻¹ := by
    intro t
    unfold stepSize
    have hden_pos : 0 < paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
      have := paramW_pos hσ L b N E; positivity
    have hden_cube :
        ((paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1)) ^ ((1 : ℝ) / 3)) ^ 3 =
          paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hden_pos.le]; norm_num
    rw [div_pow, hden_cube]
    have hge : σ ^ 2 * ((t : ℝ) + 2) ≤ paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1) := by
      nlinarith [sq_pos_of_pos hσ]
    calc
      paramK L σ b N ^ 3 / (paramW L σ b N E + σ ^ 2 * ((t : ℝ) + 1))
          ≤ paramK L σ b N ^ 3 / (σ ^ 2 * ((t : ℝ) + 2)) :=
            div_le_div_of_nonneg_left (pow_nonneg hk.le 3) (by positivity) hge
      _ = paramK L σ b N ^ 3 / σ ^ 2 * ((t : ℝ) + 2)⁻¹ := by
            have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
            field_simp [hσ.ne', ht2.ne']
  calc
    ∑ t ∈ Finset.range T, stepSize L σ b N E t ^ 3
        ≤ ∑ t ∈ Finset.range T, (paramK L σ b N ^ 3 / σ ^ 2 * ((t : ℝ) + 2)⁻¹) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
    _ = paramK L σ b N ^ 3 / σ ^ 2 * ∑ t ∈ Finset.range T, ((t : ℝ) + 2)⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ paramK L σ b N ^ 3 / σ ^ 2 * Real.log ((T : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_add_two_le_log T) (by positivity)

/-- Final scaling prefactor bound matching `main.tex:1351`:
`2 / (η_{T-1} T) ≤ 32 L E / T + 2 L / ((b N)^{2/3} T^{2/3})`. -/
theorem two_div_stepSize_mul_T_le (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b) (hN : 0 < N)
    (hE : 0 < E) {T : ℕ} (hT : 0 < T) :
    2 / (stepSize L σ b N E (T - 1) * (T : ℝ)) ≤
      32 * L * (E : ℝ) / (T : ℝ) +
        2 * L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hk := paramK_pos hL hσ hb hN
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw_pos := paramW_pos hσ L b N E
  have hTsub : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by
    have : T - 1 + 1 = T := Nat.sub_add_cancel hT
    exact_mod_cast this
  have hLHS :
      2 / (stepSize L σ b N E (T - 1) * (T : ℝ)) =
        2 * (paramW L σ b N E + σ ^ 2 * (T : ℝ)) ^ ((1 : ℝ) / 3) / (paramK L σ b N * (T : ℝ)) := by
    unfold stepSize
    rw [hTsub]
    have hden : 0 < (paramW L σ b N E + σ ^ 2 * (T : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    field_simp [hk.ne', hTr.ne', hden.ne']
  rw [hLHS]
  have hsplit := rpow_one_third_add_le hw_pos.le (show 0 ≤ σ ^ 2 * (T : ℝ) by positivity)
  have hw_le : paramW L σ b N E ^ ((1 : ℝ) / 3) ≤ 16 * L * paramK L σ b N * (E : ℝ) := by
    have hbase : 0 ≤ 16 * L * paramK L σ b N * (E : ℝ) := by positivity
    calc
      paramW L σ b N E ^ ((1 : ℝ) / 3)
          ≤ ((16 * L * paramK L σ b N * (E : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow hw_pos.le (paramW_le_cube hL hσ hb hN hE) (by norm_num)
      _ = 16 * L * paramK L σ b N * (E : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase]; norm_num
  have hσT : (σ ^ 2 * (T : ℝ)) ^ ((1 : ℝ) / 3) = σ ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (sq_nonneg σ) hTr.le, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    norm_num
  have hnum :
      (paramW L σ b N E + σ ^ 2 * (T : ℝ)) ^ ((1 : ℝ) / 3) ≤
        16 * L * paramK L σ b N * (E : ℝ) + σ ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by
    linarith [hsplit, hw_le, hσT]
  have hterm1 :
      2 * (16 * L * paramK L σ b N * (E : ℝ)) / (paramK L σ b N * (T : ℝ)) =
        32 * L * (E : ℝ) / (T : ℝ) := by
    field_simp [hk.ne', hTr.ne']; ring
  have hterm2 :
      2 * (σ ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) / (paramK L σ b N * (T : ℝ)) =
        2 * L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
    unfold paramK
    have hTsplit : (T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) = (T : ℝ) := by
      rw [← Real.rpow_add hTr]; norm_num
    have hσp : 0 < σ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hσ _
    have hbNp : 0 < ((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
    have hT13 : 0 < (T : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hTr _
    have hT23 : 0 < (T : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hTr _
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      2 * (σ ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) *
          (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3))
          = 2 * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3)) *
              ((T : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = 2 * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3)) * (T : ℝ) := by
            rw [hTsplit]
      _ = 2 * L * (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * σ ^ ((2 : ℝ) / 3) / L * (T : ℝ)) := by
            field_simp [hL.ne']
  calc
    2 * (paramW L σ b N E + σ ^ 2 * (T : ℝ)) ^ ((1 : ℝ) / 3) / (paramK L σ b N * (T : ℝ))
        ≤ 2 * (16 * L * paramK L σ b N * (E : ℝ) +
            σ ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) / (paramK L σ b N * (T : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
    _ = 2 * (16 * L * paramK L σ b N * (E : ℝ)) / (paramK L σ b N * (T : ℝ)) +
          2 * (σ ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3)) / (paramK L σ b N * (T : ℝ)) := by
          ring
    _ = 32 * L * (E : ℝ) / (T : ℝ) +
          2 * L / (((b : ℝ) * (N : ℝ)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [hterm1, hterm2]

/-- Numerical constant bound for the logarithmic variance/heterogeneity terms:
`c^2 k^3 / (16 L^2 σ^2) ≤ 2048 / L` (yielding `2048 * 32 = 256^2` and `2048 * 2 = 64^2`
as in `main.tex:1351`). -/
theorem paramC_sq_mul_paramK_cube_div_le (hL : 0 < L) (hσ : 0 < σ) (hb : 0 < b)
    (hN : 0 < N) (hE : 0 < E) :
    paramC L σ b N E ^ 2 * paramK L σ b N ^ 3 / (16 * L ^ 2 * σ ^ 2) ≤ 2048 / L := by
  have hc_pos := paramC_pos hL hσ hb hN hE
  have hc_le := paramC_le hL hσ hb hN hE
  have hbN_pos : (0 : ℝ) < (b : ℝ) * (N : ℝ) := by positivity
  rw [paramK_cube L hσ hb hN]
  have hsq : paramC L σ b N E ^ 2 ≤ (65 * L ^ 2 / ((b : ℝ) * (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hc_pos.le hc_le 2
  calc
    paramC L σ b N E ^ 2 * (((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 / L ^ 3) / (16 * L ^ 2 * σ ^ 2)
        ≤ (65 * L ^ 2 / ((b : ℝ) * (N : ℝ))) ^ 2 *
            (((b : ℝ) * (N : ℝ)) ^ 2 * σ ^ 2 / L ^ 3) / (16 * L ^ 2 * σ ^ 2) := by
          gcongr
    _ = (4225 / 16 : ℝ) / L := by
          field_simp [hL.ne', hσ.ne', hbN_pos.ne']
          ring
    _ ≤ 2048 / L := by
          gcongr; norm_num

end Schedule

/-! ### Batch-size / local-update tradeoff and scaling (`main.tex:1283-1300, 1340-1361`) -/

section TradeoffScaling

/-- First rate term matching (`main.tex:1283`, `1351-1353`):
if `E ≤ cE * (T / N^2)^{v/3}`, then `E / T ≤ cE / (N^{2v/3} T^{1 - v/3})`. -/
theorem rate_term_E_div_T {T N E cE v : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hE : E ≤ cE * (T / N ^ 2) ^ (v / 3)) :
    E / T ≤ cE / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by
  have hpow : (T / N ^ 2) ^ (v / 3) / T = 1 / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by
    rw [Real.div_rpow hT.le (sq_nonneg N), ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
    push_cast
    have hT1 : T ^ (v / 3) * T ^ (1 - v / 3) = T := by
      rw [← Real.rpow_add hT]; norm_num
    have h1 : (2 : ℝ) * (v / 3) = 2 * v / 3 := by ring
    rw [h1]
    have hNp : 0 < N ^ (2 * v / 3) := Real.rpow_pos_of_pos hN _
    have hTp : 0 < T ^ (1 - v / 3) := Real.rpow_pos_of_pos hT _
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    calc
      T ^ (v / 3) * (N ^ (2 * v / 3) * T ^ (1 - v / 3))
          = N ^ (2 * v / 3) * (T ^ (v / 3) * T ^ (1 - v / 3)) := by ring
      _ = N ^ (2 * v / 3) * T := by rw [hT1]
      _ = 1 * (N ^ (2 * v / 3) * T) := by ring
  calc
    E / T ≤ cE * (T / N ^ 2) ^ (v / 3) / T := div_le_div_of_nonneg_right hE hT.le
    _ = cE * ((T / N ^ 2) ^ (v / 3) / T) := by ring
    _ = cE / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by rw [hpow]; ring

/-- Second rate term matching (`main.tex:1284`, `1351-1353`):
if `cB * (T / N^2)^{(1 - v)/2} ≤ b` with `0 < cB`, then
`1 / ((b N)^{2/3} T^{2/3}) ≤ cB^{-2/3} / (N^{2v/3} T^{1 - v/3})`. -/
theorem rate_term_bN_T {T N b cB v : ℝ} (hT : 0 < T) (hN : 0 < N) (hcB : 0 < cB)
    (hb : cB * (T / N ^ 2) ^ ((1 - v) / 2) ≤ b) :
    1 / ((b * N) ^ ((2 : ℝ) / 3) * T ^ ((2 : ℝ) / 3)) ≤
      cB ^ (-(2 : ℝ) / 3) / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hcB (Real.rpow_pos_of_pos (by positivity) _)) hb
  have hcore :
      ((cB * (T / N ^ 2) ^ ((1 - v) / 2)) * N) ^ ((2 : ℝ) / 3) * T ^ ((2 : ℝ) / 3) =
        cB ^ ((2 : ℝ) / 3) * (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by
    have hTN : (T / N ^ 2) ^ ((1 - v) / 2) * N = T ^ ((1 - v) / 2) * N ^ v := by
      rw [Real.div_rpow hT.le (sq_nonneg N), ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
      push_cast
      have h2 : (2 : ℝ) * ((1 - v) / 2) = 1 - v := by ring
      rw [h2]
      have hNv : N ^ (1 - v) * N ^ v = N := by rw [← Real.rpow_add hN]; norm_num
      have hN1v : 0 < N ^ (1 - v) := Real.rpow_pos_of_pos hN _
      rw [div_mul_eq_mul_div, div_eq_iff hN1v.ne']
      calc
        T ^ ((1 - v) / 2) * N = T ^ ((1 - v) / 2) * (N ^ (1 - v) * N ^ v) := by rw [hNv]
        _ = T ^ ((1 - v) / 2) * N ^ v * N ^ (1 - v) := by ring
    rw [mul_assoc, hTN,
      Real.mul_rpow hcB.le (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hN.le _),
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hN.le]
    have hTexp :
        T ^ (((1 - v) / 2) * ((2 : ℝ) / 3)) * T ^ ((2 : ℝ) / 3) = T ^ (1 - v / 3) := by
      rw [← Real.rpow_add hT]
      congr 1; ring
    have hNexp : v * ((2 : ℝ) / 3) = 2 * v / 3 := by ring
    rw [hNexp]
    calc
      cB ^ ((2 : ℝ) / 3) * (T ^ (((1 - v) / 2) * ((2 : ℝ) / 3)) * N ^ (2 * v / 3)) *
          T ^ ((2 : ℝ) / 3)
          = cB ^ ((2 : ℝ) / 3) * (N ^ (2 * v / 3) *
              (T ^ (((1 - v) / 2) * ((2 : ℝ) / 3)) * T ^ ((2 : ℝ) / 3))) := by ring
      _ = cB ^ ((2 : ℝ) / 3) * (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by rw [hTexp]
  have hle_den :
      cB ^ ((2 : ℝ) / 3) * (N ^ (2 * v / 3) * T ^ (1 - v / 3)) ≤
        (b * N) ^ ((2 : ℝ) / 3) * T ^ ((2 : ℝ) / 3) := by
    rw [← hcore]
    gcongr
  have hneg : cB ^ (-(2 : ℝ) / 3) = (cB ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [neg_div, Real.rpow_neg hcB.le]
  calc
    1 / ((b * N) ^ ((2 : ℝ) / 3) * T ^ ((2 : ℝ) / 3))
        ≤ 1 / (cB ^ ((2 : ℝ) / 3) * (N ^ (2 * v / 3) * T ^ (1 - v / 3))) :=
          one_div_le_one_div_of_le (by positivity) hle_den
    _ = cB ^ (-(2 : ℝ) / 3) / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by
          rw [hneg]
          have h1 : 0 < cB ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hcB _
          have h2 : 0 < N ^ (2 * v / 3) * T ^ (1 - v / 3) := by positivity
          field_simp [h1.ne', h2.ne']

/-- Tradeoff endpoints (`main.tex:1300`):
at `v = 0`, `(T / N^2)^{v/3} = 1` and `(T / N^2)^{(1 - v)/2} = T^{1/2} / N`;
at `v = 1`, `(T / N^2)^{(1 - v)/2} = 1` and `(T / N^2)^{v/3} = T^{1/3} / N^{2/3}`. -/
theorem tradeoff_endpoints {T N : ℝ} (hT : 0 < T) (hN : 0 < N) :
    ((T / N ^ 2) ^ ((0 : ℝ) / 3) = 1 ∧
      (T / N ^ 2) ^ ((1 - (0 : ℝ)) / 2) = T ^ ((1 : ℝ) / 2) / N) ∧
    ((T / N ^ 2) ^ ((1 - (1 : ℝ)) / 2) = 1 ∧
      (T / N ^ 2) ^ ((1 : ℝ) / 3) = T ^ ((1 : ℝ) / 3) / N ^ ((2 : ℝ) / 3)) := by
  refine ⟨⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩
  · rw [sub_zero, Real.div_rpow hT.le (sq_nonneg N), ← Real.rpow_natCast N 2,
      ← Real.rpow_mul hN.le]
    norm_num
  · rw [Real.div_rpow hT.le (sq_nonneg N), ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
    norm_num

/-- Exact complexity scaling identities (`main.tex:1355-1360`):
for `v ≠ 3` (in particular `v ∈ [0, 1]`), `N > 0`, `δ > 0`, setting
`T = N^{-2v/(3-v)} δ^{-3/(3-v)}`, `E = (T / N^2)^{v/3}`, and `b = (T / N^2)^{(1 - v)/2}` yields:
1. `1 / (N^{2v/3} T^{1 - v/3}) = δ`,
2. `b * T = N^{-1} δ^{-3/2}`,
3. `N * (b * T) = δ^{-3/2}`,
4. `T / E = δ^{-1}`. -/
theorem complexity_scaling_identities {N δ v : ℝ} (hN : 0 < N) (hδ : 0 < δ)
    (hv : v ≠ 3) :
    let T := N ^ (-(2 * v / (3 - v))) * δ ^ (-(3 / (3 - v)))
    let E := (T / N ^ 2) ^ (v / 3)
    let b := (T / N ^ 2) ^ ((1 - v) / 2)
    1 / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) = δ ∧
      b * T = N⁻¹ * δ ^ (-(3 : ℝ) / 2) ∧
      N * (b * T) = δ ^ (-(3 : ℝ) / 2) ∧
      T / E = δ⁻¹ := by
  intro T E b
  have h3v : (3 - v : ℝ) ≠ 0 := sub_ne_zero.mpr hv.symm
  have hT_pos : 0 < T := by positivity
  have hNT : N ^ (2 * v / 3) * T ^ (1 - v / 3) = δ⁻¹ := by
    dsimp only [T]
    rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hδ.le]
    have hNexp : 2 * v / 3 + (-(2 * v / (3 - v))) * (1 - v / 3) = 0 := by
      field_simp [h3v]; ring
    have hδexp : (-(3 / (3 - v))) * (1 - v / 3) = -1 := by
      field_simp [h3v]
    rw [← mul_assoc, ← Real.rpow_add hN, hNexp, Real.rpow_zero, one_mul, hδexp,
      Real.rpow_neg_one]
  have h1 : 1 / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) = δ := by
    rw [hNT, one_div, inv_inv]
  have h2 : b * T = N⁻¹ * δ ^ (-(3 : ℝ) / 2) := by
    dsimp only [b]
    rw [Real.div_rpow hT_pos.le (sq_nonneg N), ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
    push_cast
    have h2v : (2 : ℝ) * ((1 - v) / 2) = 1 - v := by ring
    rw [h2v]
    have hmul : T ^ ((1 - v) / 2) / N ^ (1 - v) * T = T ^ ((3 - v) / 2) / N ^ (1 - v) := by
      rw [div_mul_eq_mul_div]
      congr 1
      conv_lhs => rhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos]
      congr 1; ring
    rw [hmul]
    dsimp only [T]
    rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hN.le, ← Real.rpow_mul hδ.le]
    have hNexp : (-(2 * v / (3 - v))) * ((3 - v) / 2) = -v := by
      field_simp [h3v]
    have hδexp : (-(3 / (3 - v))) * ((3 - v) / 2) = -(3 : ℝ) / 2 := by
      field_simp [h3v]
    rw [hNexp, hδexp, mul_div_right_comm, ← Real.rpow_sub hN]
    have hsub : -v - (1 - v) = -1 := by ring
    rw [hsub, Real.rpow_neg_one]
  have h3 : N * (b * T) = δ ^ (-(3 : ℝ) / 2) := by
    rw [h2, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have h4 : T / E = δ⁻¹ := by
    dsimp only [E]
    rw [Real.div_rpow hT_pos.le (sq_nonneg N), ← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
    push_cast
    have h23 : (2 : ℝ) * (v / 3) = 2 * v / 3 := by ring
    rw [h23, div_div_eq_mul_div, mul_div_right_comm]
    have hTsub : T / T ^ (v / 3) = T ^ (1 - v / 3) := by
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_sub hT_pos]
    rw [hTsub, mul_comm, hNT]
  exact ⟨h1, h2, h3, h4⟩

end TradeoffScaling

end Papers.arxiv_2412_11660
