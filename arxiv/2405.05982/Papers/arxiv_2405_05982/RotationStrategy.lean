module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihao Xu, Wenjie Shang, Seongmin Kim,
   Alexandria Bobbitt, Eungkyu Lee, Tengfei Luo, "Quantum-Inspired Genetic Algorithm for
   Designing Planar Multilayer Photonic Structure", arXiv:2405.05982,
   https://arxiv.org/abs/2405.05982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05982.PhotonicFOM
public import Papers.arxiv_2405_05982.QuantumGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Rotation Schedule, Table 1 Lookup Strategy, and Multi-Iteration Initialization

Formalizes the QGA update schedule, lookup-table rotation strategy, chromosome initialization,
and weighting factor of Xu–Shang–Kim–Bobbitt–Lee–Luo, *Quantum-Inspired Genetic Algorithm for
Designing Planar Multilayer Photonic Structure* (`arXiv:2405.05982`):

- **Eq. (3)** (`paper.md:62–66, 169`): adaptive linear decay of the rotating angle
  `θ_i = θ_max - ((θ_max - θ_min) / N) * i`, endpoint values, strict monotonicity, range bounds,
  and the `N = 6` benchmark schedule `[0.01π, 0.1π]`.
- **Table 1** (`paper.md:68–90`): exact 8-row rotation magnitude and direction lookup table,
  canonical reduction to the superior bit, fixed-point behavior at target basis states, strict
  monotonicity of target-bit measurement probability under `R_y(+s * θ_i)` within the
  non-overshoot regime, and a formal sign-convention analysis of Footnote `***` (`paper.md:89`).
- **Eq. (5)** (`paper.md:107–121`): iteration-0 initialization `R_y(θ_rand) H |0⟩` (exact
  probability formula `b² = (1 + sin θ_rand)/2` and `[1/2, 1]` bias for `θ_rand ∈ [0, π]`),
  exact norm-deficit identity for the literal `τ > 0` convex combination proving non-preservation
  of qubit normalization `a² + b² = 1` for `w_p ∈ (0, 1)` and `u ≠ v`, and the re-normalized
  repair.
- **Eq. (7)** (`paper.md:136–140`): weighting factor `w_p = (1/2) * (best_current / best_all)`,
  positive-fitness behavior (`w_p ∈ (0, 1/2]`), formal proof of sign reversal under the paper's
  negative fitness `f = -100 * FOM` (`paper.md:35`), and the inverse-FOM repair.

## Main definitions

- `adaptiveAngle`: Eq. (3) linear rotation-angle decay schedule.
- `table1Magnitude`, `table1Direction`, `table1Angle`, `targetBit`: Table 1 rotation rule.
- `initQubitZero`, `rawInitPair`, `normalizedInitQubit`: Eq. (5) chromosome initialization and
  norm-preserving repair.
- `weightFactor`, `weightFactorFromFOM`: Eq. (7) weighting factor and FOM-consistent repair.

## Main results

- `adaptiveAngle_strictAnti`, `adaptiveAngle_mem_Icc`: monotonicity and bounds for Eq. (3).
- `table1_increases_target_one_prob`, `table1_increases_target_zero_prob`,
  `table1_clockwise_discrepancy_witness`: convergence direction of Table 1 and sign-convention
  analysis of Footnote `***`.
- `initQubitZero_b_sq`, `rawInitPair_norm_sq_lt_one`, `rawInitPair_zero_witness`: exact
  probability formula for `q(τ = 0)` and norm non-preservation of literal Eq. (5) for `τ > 0`.
- `weightFactor_gt_half_of_neg_fitness`, `weightFactor_benchmark_discrepancy`,
  `weightFactorFromFOM_lt_half`: sign reversal of Eq. (7) under negative fitness and repair.
-/

public section

namespace Papers.arxiv_2405_05982

/-! ### Adaptive rotating angle schedule (Eq. 3) -/

/-- Eq. (3): adaptive rotating angle at generation `i` out of maximum generation `N`, decaying
linearly from `θ_max` to `θ_min` (`paper.md:62–66`). -/
noncomputable def adaptiveAngle (θ_max θ_min : ℝ) (N i : ℕ) : ℝ :=
  θ_max - ((θ_max - θ_min) / (N : ℝ)) * (i : ℝ)

/-- At generation `i = 0`, Eq. (3) equals `θ_max`. -/
@[simp]
theorem adaptiveAngle_zero (θ_max θ_min : ℝ) (N : ℕ) :
    adaptiveAngle θ_max θ_min N 0 = θ_max := by
  simp [adaptiveAngle]

/-- At the final generation `i = N` (with `N > 0`), Eq. (3) equals `θ_min`. -/
theorem adaptiveAngle_end (θ_max θ_min : ℝ) {N : ℕ} (hN : 0 < N) :
    adaptiveAngle θ_max θ_min N N = θ_min := by
  unfold adaptiveAngle
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN0]
  ring

/-- Constant per-generation decrement `(θ_max - θ_min) / N` in Eq. (3). -/
theorem adaptiveAngle_step (θ_max θ_min : ℝ) (N i : ℕ) :
    adaptiveAngle θ_max θ_min N i - adaptiveAngle θ_max θ_min N (i + 1) =
      (θ_max - θ_min) / (N : ℝ) := by
  unfold adaptiveAngle
  push_cast
  ring

/-- Eq. (3) is non-increasing in generation index `i` whenever `θ_min ≤ θ_max`. -/
theorem adaptiveAngle_antitone {θ_max θ_min : ℝ} (hθ : θ_min ≤ θ_max) (N : ℕ) {i j : ℕ}
    (hij : i ≤ j) :
    adaptiveAngle θ_max θ_min N j ≤ adaptiveAngle θ_max θ_min N i := by
  unfold adaptiveAngle
  have hslope : 0 ≤ (θ_max - θ_min) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hθ) (Nat.cast_nonneg N)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

/-- Eq. (3) is strictly decreasing in `i` whenever `θ_min < θ_max` and `N > 0`. -/
theorem adaptiveAngle_strictAnti {θ_max θ_min : ℝ} (hθ : θ_min < θ_max) {N : ℕ} (hN : 0 < N)
    {i j : ℕ} (hij : i < j) :
    adaptiveAngle θ_max θ_min N j < adaptiveAngle θ_max θ_min N i := by
  unfold adaptiveAngle
  have hslope : 0 < (θ_max - θ_min) / (N : ℝ) :=
    div_pos (sub_pos.mpr hθ) (Nat.cast_pos.mpr hN)
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  nlinarith

/-- For every generation `0 ≤ i ≤ N` (with `N > 0` and `θ_min ≤ θ_max`), the adaptive angle lies
within `[θ_min, θ_max]`. -/
theorem adaptiveAngle_mem_Icc {θ_max θ_min : ℝ} (hθ : θ_min ≤ θ_max) {N i : ℕ}
    (hN : 0 < N) (hi : i ≤ N) :
    θ_min ≤ adaptiveAngle θ_max θ_min N i ∧ adaptiveAngle θ_max θ_min N i ≤ θ_max := by
  constructor
  · calc
      θ_min = adaptiveAngle θ_max θ_min N N := (adaptiveAngle_end θ_max θ_min hN).symm
      _ ≤ adaptiveAngle θ_max θ_min N i := adaptiveAngle_antitone hθ N hi
  · calc
      adaptiveAngle θ_max θ_min N i ≤ adaptiveAngle θ_max θ_min N 0 :=
        adaptiveAngle_antitone hθ N (Nat.zero_le i)
      _ = θ_max := adaptiveAngle_zero θ_max θ_min N

/-- Benchmark specialization (`paper.md:169`): for `N = 100`, `θ_max = 0.1π`, `θ_min = 0.01π`,
every generation `i ≤ 100` has `θ_i ∈ [0.01π, 0.1π]` and lies strictly inside `(0, π)`. -/
theorem adaptiveAngle_benchmark6_bounds {i : ℕ} (hi : i ≤ 100) :
    0.01 * Real.pi ≤ adaptiveAngle (0.1 * Real.pi) (0.01 * Real.pi) 100 i ∧
    adaptiveAngle (0.1 * Real.pi) (0.01 * Real.pi) 100 i ≤ 0.1 * Real.pi ∧
    0 < adaptiveAngle (0.1 * Real.pi) (0.01 * Real.pi) 100 i ∧
    adaptiveAngle (0.1 * Real.pi) (0.01 * Real.pi) 100 i < Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ : (0.01 * Real.pi : ℝ) ≤ 0.1 * Real.pi := by linarith
  have hbounds := adaptiveAngle_mem_Icc hθ (by norm_num : 0 < 100) hi
  exact ⟨hbounds.1, hbounds.2, by linarith, by linarith⟩

/-! ### Exact probability-change identities for `R_y` rotation -/

/-- Exact change in `|1⟩`-measurement probability `b²` under `RealQubit.rotateY θ`. -/
theorem RealQubit.rotateY_b_sq_sub (θ : ℝ) (q : RealQubit) :
    (q.rotateY θ).b ^ 2 - q.b ^ 2 =
      (q.a ^ 2 - q.b ^ 2) * Real.sin (θ / 2) ^ 2 + q.a * q.b * Real.sin θ := by
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have hθ : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [hθ]
    exact Real.sin_two_mul (θ / 2)
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  rw [RealQubit.rotateY_b, hsin]
  linear_combination q.b ^ 2 * hcs

/-- Exact change in `|0⟩`-measurement probability `a²` under `RealQubit.rotateY θ`. -/
theorem RealQubit.rotateY_a_sq_sub (θ : ℝ) (q : RealQubit) :
    (q.rotateY θ).a ^ 2 - q.a ^ 2 =
      (q.b ^ 2 - q.a ^ 2) * Real.sin (θ / 2) ^ 2 - q.a * q.b * Real.sin θ := by
  have hb := q.rotateY_b_sq_sub θ
  have h1 := (q.rotateY θ).norm_sq_eq
  have h0 := q.norm_sq_eq
  linarith

/-! ### Table 1: Adjustment Strategy of Rotating Angle -/

/-- Target bit selected by comparing current measurement `x_i` with `best_i` according to
`better := (f(x) > f(best))`: `x_i` if `x` is strictly fitter, else `best_i`. -/
def targetBit (x_i best_i better : Bool) : Bool :=
  if better then x_i else best_i

/-- Rotation magnitude column `θ` of Table 1 (`paper.md:71–83`): `0` when `x_i = best_i`, and
`θ_i` when `x_i ≠ best_i`. -/
def table1Magnitude (x_i best_i : Bool) (θ_i : ℝ) : ℝ :=
  if x_i = best_i then 0 else θ_i

/-- Sign direction `s(a_i, b_i)` of Table 1 (`paper.md:71–83`), transcribed row by row.
The Boolean parameter `tie` resolves the `±1` cells on the opposite basis axis
(`true ↦ +1`, `false ↦ -1`). -/
noncomputable def table1Direction (x_i best_i better : Bool) (a b : ℝ) (tie : Bool) : ℝ :=
  match x_i, best_i, better with
  | false, false, _ => 0
  | true, true, _ => 0
  | false, true, false =>
      if 0 < a * b then 1
      else if a * b < 0 then -1
      else if a = 0 then 0
      else if tie then 1 else -1
  | false, true, true =>
      if 0 < a * b then -1
      else if a * b < 0 then 1
      else if b = 0 then 0
      else if tie then 1 else -1
  | true, false, false =>
      if 0 < a * b then -1
      else if a * b < 0 then 1
      else if b = 0 then 0
      else if tie then 1 else -1
  | true, false, true =>
      if 0 < a * b then 1
      else if a * b < 0 then -1
      else if a = 0 then 0
      else if tie then 1 else -1

/-- Signed rotation angle `s(a_i, b_i) * θ` from Table 1 applied inside `R_y` (Eq. (1)–(2)). -/
noncomputable def table1Angle (x_i best_i better : Bool) (θ_i a b : ℝ) (tie : Bool) : ℝ :=
  table1Direction x_i best_i better a b tie * table1Magnitude x_i best_i θ_i

/-- Canonical reduction of Table 1: whenever `x_i ≠ best_i`, the direction `s(a, b)` depends
solely on `targetBit x_i best_i better`. -/
theorem table1Direction_eq_of_ne {x_i best_i better : Bool} (hne : x_i ≠ best_i)
    (a b : ℝ) (tie : Bool) :
    table1Direction x_i best_i better a b tie =
      if targetBit x_i best_i better then
        (if 0 < a * b then 1
         else if a * b < 0 then -1
         else if a = 0 then 0
         else if tie then 1 else -1)
      else
        (if 0 < a * b then -1
         else if a * b < 0 then 1
         else if b = 0 then 0
         else if tie then 1 else -1) := by
  cases x_i <;> cases best_i <;> cases better <;> simp_all [table1Direction, targetBit]

/-- When `x_i = best_i` (Rows 1, 2, 7, 8 of Table 1), the qubit state is left unchanged. -/
theorem table1_fixed_of_eq (b better : Bool) (θ_i : ℝ) (q : RealQubit) (tie : Bool) :
    q.rotateY (table1Angle b b better θ_i q.a q.b tie) = q := by
  unfold table1Angle table1Magnitude
  simp

/-- When the qubit is already at `|1⟩` (`a = 0`) and the target bit is `1`, Table 1 keeps `q`
fixed. -/
theorem table1_fixed_at_ketOne {x_i best_i better : Bool}
    (ht : targetBit x_i best_i better = true) (θ_i : ℝ) {q : RealQubit} (ha : q.a = 0)
    (tie : Bool) :
    q.rotateY (table1Angle x_i best_i better θ_i q.a q.b tie) = q := by
  by_cases heq : x_i = best_i
  · subst heq; exact table1_fixed_of_eq _ _ _ _ _
  · have hdir : table1Direction x_i best_i better q.a q.b tie = 0 := by
      rw [table1Direction_eq_of_ne heq, ht]
      simp [ha]
    unfold table1Angle
    rw [hdir, zero_mul, RealQubit.rotateY_zero]

/-- When the qubit is already at `|0⟩` (`b = 0`) and the target bit is `0`, Table 1 keeps `q`
fixed. -/
theorem table1_fixed_at_ketZero {x_i best_i better : Bool}
    (ht : targetBit x_i best_i better = false) (θ_i : ℝ) {q : RealQubit} (hb : q.b = 0)
    (tie : Bool) :
    q.rotateY (table1Angle x_i best_i better θ_i q.a q.b tie) = q := by
  by_cases heq : x_i = best_i
  · subst heq; exact table1_fixed_of_eq _ _ _ _ _
  · have hdir : table1Direction x_i best_i better q.a q.b tie = 0 := by
      rw [table1Direction_eq_of_ne heq, ht]
      simp [hb]
    unfold table1Angle
    rw [hdir, zero_mul, RealQubit.rotateY_zero]

/-- **Table 1 Convergence Theorem (target bit `1`)**: when `x_i ≠ best_i`, the superior
individual has bit `1`, `0 < θ_i < π`, `q.a ≠ 0`, and the step does not overshoot the `|1⟩`-axis
(`|q.b| * sin(θ_i / 2) ≤ |q.a| * cos(θ_i / 2)`), applying `R_y(s * θ_i)` strictly increases the
measurement probability `b²` of state `|1⟩` for either choice of `tie`. -/
theorem table1_increases_target_one_prob {x_i best_i better : Bool} (hne : x_i ≠ best_i)
    (ht : targetBit x_i best_i better = true) {θ_i : ℝ} (hθ0 : 0 < θ_i) (hθpi : θ_i < Real.pi)
    {q : RealQubit} (ha : q.a ≠ 0)
    (hno : |q.b| * Real.sin (θ_i / 2) ≤ |q.a| * Real.cos (θ_i / 2)) (tie : Bool) :
    q.b ^ 2 < (q.rotateY (table1Angle x_i best_i better θ_i q.a q.b tie)).b ^ 2 := by
  have hs_pos : 0 < Real.sin (θ_i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_pos : 0 < Real.cos (θ_i / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_eq : Real.sin θ_i = 2 * Real.sin (θ_i / 2) * Real.cos (θ_i / 2) := by
    have hθ : θ_i = 2 * (θ_i / 2) := by ring
    conv_lhs => rw [hθ]
    exact Real.sin_two_mul (θ_i / 2)
  have hmag : table1Magnitude x_i best_i θ_i = θ_i := by
    simp [table1Magnitude, hne]
  have hdir := table1Direction_eq_of_ne (better := better) hne q.a q.b tie
  rw [ht] at hdir
  have ha2_pos : 0 < q.a ^ 2 := sq_pos_of_ne_zero ha
  have hstep_pos :
      0 < (q.a ^ 2 - q.b ^ 2) * Real.sin (θ_i / 2) ^ 2 + |q.a * q.b| * Real.sin θ_i := by
    have hmul : |q.b| ^ 2 * Real.sin (θ_i / 2) ^ 2 ≤
        |q.a| * |q.b| * Real.sin (θ_i / 2) * Real.cos (θ_i / 2) := by
      have h1 : |q.b| * Real.sin (θ_i / 2) ≥ 0 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hno h1
      nlinarith
    have hsqb : |q.b| ^ 2 = q.b ^ 2 := sq_abs q.b
    have habs : |q.a * q.b| = |q.a| * |q.b| := abs_mul q.a q.b
    rw [hsqb] at hmul
    rw [hsin_eq, habs]
    have ha_term : 0 < q.a ^ 2 * Real.sin (θ_i / 2) ^ 2 := by positivity
    have hab_term : 0 ≤ |q.a| * |q.b| * Real.sin (θ_i / 2) * Real.cos (θ_i / 2) := by positivity
    linarith
  unfold table1Angle
  rw [hmag, hdir]
  simp only [↓reduceIte]
  by_cases hpos : 0 < q.a * q.b
  · simp only [hpos, ↓reduceIte, one_mul]
    have hdiff := q.rotateY_b_sq_sub θ_i
    rw [abs_of_pos hpos] at hstep_pos
    linarith
  · by_cases hneg : q.a * q.b < 0
    · simp only [hpos, hneg, ↓reduceIte, neg_mul, one_mul]
      have hdiff := q.rotateY_b_sq_sub (-θ_i)
      have hsneg : Real.sin (-θ_i / 2) ^ 2 = Real.sin (θ_i / 2) ^ 2 := by
        rw [neg_div, Real.sin_neg, neg_sq]
      rw [hsneg, Real.sin_neg] at hdiff
      rw [abs_of_neg hneg] at hstep_pos
      linarith
    · have hzero : q.a * q.b = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hb0 : q.b = 0 := (mul_eq_zero.mp hzero).resolve_left ha
      simp only [hpos, hneg, ha, ↓reduceIte]
      cases tie
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        have hdiff := q.rotateY_b_sq_sub (-θ_i)
        have hsneg : Real.sin (-θ_i / 2) ^ 2 = Real.sin (θ_i / 2) ^ 2 := by
          rw [neg_div, Real.sin_neg, neg_sq]
        rw [hsneg, hb0] at hdiff
        rw [hb0]
        have : 0 < q.a ^ 2 * Real.sin (θ_i / 2) ^ 2 := by positivity
        linarith
      · simp only [↓reduceIte, one_mul]
        have hdiff := q.rotateY_b_sq_sub θ_i
        rw [hb0] at hdiff ⊢
        have : 0 < q.a ^ 2 * Real.sin (θ_i / 2) ^ 2 := by positivity
        linarith

/-- **Table 1 Convergence Theorem (target bit `0`)**: when `x_i ≠ best_i`, the superior
individual has bit `0`, `0 < θ_i < π`, `q.b ≠ 0`, and the step does not overshoot the `|0⟩`-axis
(`|q.a| * sin(θ_i / 2) ≤ |q.b| * cos(θ_i / 2)`), applying `R_y(s * θ_i)` strictly increases the
measurement probability `a²` of state `|0⟩` for either choice of `tie`. -/
theorem table1_increases_target_zero_prob {x_i best_i better : Bool} (hne : x_i ≠ best_i)
    (ht : targetBit x_i best_i better = false) {θ_i : ℝ} (hθ0 : 0 < θ_i) (hθpi : θ_i < Real.pi)
    {q : RealQubit} (hb : q.b ≠ 0)
    (hno : |q.a| * Real.sin (θ_i / 2) ≤ |q.b| * Real.cos (θ_i / 2)) (tie : Bool) :
    q.a ^ 2 < (q.rotateY (table1Angle x_i best_i better θ_i q.a q.b tie)).a ^ 2 := by
  have hs_pos : 0 < Real.sin (θ_i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc_pos : 0 < Real.cos (θ_i / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_eq : Real.sin θ_i = 2 * Real.sin (θ_i / 2) * Real.cos (θ_i / 2) := by
    have hθ : θ_i = 2 * (θ_i / 2) := by ring
    conv_lhs => rw [hθ]
    exact Real.sin_two_mul (θ_i / 2)
  have hmag : table1Magnitude x_i best_i θ_i = θ_i := by
    simp [table1Magnitude, hne]
  have hdir := table1Direction_eq_of_ne (better := better) hne q.a q.b tie
  rw [ht] at hdir
  have hb2_pos : 0 < q.b ^ 2 := sq_pos_of_ne_zero hb
  have hstep_pos :
      0 < (q.b ^ 2 - q.a ^ 2) * Real.sin (θ_i / 2) ^ 2 + |q.a * q.b| * Real.sin θ_i := by
    have hmul : |q.a| ^ 2 * Real.sin (θ_i / 2) ^ 2 ≤
        |q.a| * |q.b| * Real.sin (θ_i / 2) * Real.cos (θ_i / 2) := by
      have h1 : |q.a| * Real.sin (θ_i / 2) ≥ 0 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hno h1
      nlinarith
    have hsqa : |q.a| ^ 2 = q.a ^ 2 := sq_abs q.a
    have habs : |q.a * q.b| = |q.a| * |q.b| := abs_mul q.a q.b
    rw [hsqa] at hmul
    rw [hsin_eq, habs]
    have hb_term : 0 < q.b ^ 2 * Real.sin (θ_i / 2) ^ 2 := by positivity
    have hab_term : 0 ≤ |q.a| * |q.b| * Real.sin (θ_i / 2) * Real.cos (θ_i / 2) := by positivity
    linarith
  unfold table1Angle
  rw [hmag, hdir]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : 0 < q.a * q.b
  · simp only [hpos, ↓reduceIte, neg_mul, one_mul]
    have hdiff := q.rotateY_a_sq_sub (-θ_i)
    have hsneg : Real.sin (-θ_i / 2) ^ 2 = Real.sin (θ_i / 2) ^ 2 := by
      rw [neg_div, Real.sin_neg, neg_sq]
    rw [hsneg, Real.sin_neg] at hdiff
    rw [abs_of_pos hpos] at hstep_pos
    linarith
  · by_cases hneg : q.a * q.b < 0
    · simp only [hpos, hneg, ↓reduceIte, one_mul]
      have hdiff := q.rotateY_a_sq_sub θ_i
      rw [abs_of_neg hneg] at hstep_pos
      linarith
    · have hzero : q.a * q.b = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have ha0 : q.a = 0 := (mul_eq_zero.mp hzero).resolve_right hb
      simp only [hpos, hneg, hb, ↓reduceIte]
      cases tie
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        have hdiff := q.rotateY_a_sq_sub (-θ_i)
        have hsneg : Real.sin (-θ_i / 2) ^ 2 = Real.sin (θ_i / 2) ^ 2 := by
          rw [neg_div, Real.sin_neg, neg_sq]
        rw [hsneg, ha0] at hdiff
        rw [ha0]
        have : 0 < q.b ^ 2 * Real.sin (θ_i / 2) ^ 2 := by positivity
        linarith
      · simp only [↓reduceIte, one_mul]
        have hdiff := q.rotateY_a_sq_sub θ_i
        rw [ha0] at hdiff ⊢
        have : 0 < q.b ^ 2 * Real.sin (θ_i / 2) ^ 2 := by positivity
        linarith

/-- **Formalization Note (Table 1 Footnote `***` sign convention, `paper.md:89`)**:
On the benchmark state `q = H |0⟩ = (1/√2, 1/√2)` (`a * b = 1/2 > 0`) in Row 3
(`x_i = 0, best_i = 1, f(x) ≤ f(best)`) with `θ_i = 0.1π`, Table 1 assigns `s = +1`.
Under Eq. (1)'s matrix `R_y(+s * θ_i)` (counterclockwise in `(a, b)`-coordinates), the target-bit
probability `b²` strictly increases from `1/2`; under a literal clockwise rotation `R_y(-s * θ_i)`,
`b²` strictly decreases below `1/2`. -/
theorem table1_clockwise_discrepancy_witness :
    let θ := 0.1 * Real.pi
    let s := table1Direction false true false uniformRealQubit.a uniformRealQubit.b true
    s = 1 ∧
    uniformRealQubit.b ^ 2 < (uniformRealQubit.rotateY (s * θ)).b ^ 2 ∧
    (uniformRealQubit.rotateY (-(s * θ))).b ^ 2 < uniformRealQubit.b ^ 2 := by
  have hab_eq := uniformRealQubit_a_mul_b
  have hab : 0 < uniformRealQubit.a * uniformRealQubit.b := by linarith
  have hs : table1Direction false true false uniformRealQubit.a uniformRealQubit.b true = 1 := by
    simp [table1Direction, hab]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin (0.1 * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨hs, ?_, ?_⟩
  · rw [hs, one_mul, uniformRealQubit_b_sq]
    have hdiff := uniformRealQubit.rotateY_b_sq_sub (0.1 * Real.pi)
    rw [uniformRealQubit_a_sq, uniformRealQubit_b_sq, hab_eq] at hdiff
    linarith
  · rw [hs, one_mul, uniformRealQubit_b_sq]
    have hdiff := uniformRealQubit.rotateY_b_sq_sub (-(0.1 * Real.pi))
    rw [uniformRealQubit_a_sq, uniformRealQubit_b_sq, hab_eq, Real.sin_neg] at hdiff
    linarith

/-! ### Multi-iteration chromosome initialization (Eq. 5) -/

/-- Eq. (5) at iteration `τ = 0`: `q_k(0) = R_y(θ_rand) H |0⟩` (`paper.md:108–111`). -/
noncomputable def initQubitZero (θ_rand : ℝ) : RealQubit :=
  uniformRealQubit.rotateY θ_rand

/-- Closed-form `|1⟩`-measurement probability for `q_k(0) = R_y(θ_rand) H |0⟩`:
`b² = (1 + sin θ_rand) / 2`. -/
theorem initQubitZero_b_sq (θ_rand : ℝ) :
    (initQubitZero θ_rand).b ^ 2 = (1 + Real.sin θ_rand) / 2 := by
  have hdiff := uniformRealQubit.rotateY_b_sq_sub θ_rand
  change (uniformRealQubit.rotateY θ_rand).b ^ 2 = _
  rw [uniformRealQubit_a_sq, uniformRealQubit_b_sq, uniformRealQubit_a_mul_b] at hdiff
  linarith

/-- Closed-form `|0⟩`-measurement probability for `q_k(0) = R_y(θ_rand) H |0⟩`:
`a² = (1 - sin θ_rand) / 2`. -/
theorem initQubitZero_a_sq (θ_rand : ℝ) :
    (initQubitZero θ_rand).a ^ 2 = (1 - Real.sin θ_rand) / 2 := by
  have hb := initQubitZero_b_sq θ_rand
  have hnorm := (initQubitZero θ_rand).norm_sq_eq
  linarith

/-- For `θ_rand ∈ [0, π]` (`paper.md:121`), `q_k(0)` satisfies `b² ∈ [1/2, 1]` and
`a² ∈ [0, 1/2]`. -/
theorem initQubitZero_prob_bias {θ_rand : ℝ} (hlo : 0 ≤ θ_rand) (hhi : θ_rand ≤ Real.pi) :
    1 / 2 ≤ (initQubitZero θ_rand).b ^ 2 ∧ (initQubitZero θ_rand).a ^ 2 ≤ 1 / 2 := by
  have hsin : 0 ≤ Real.sin θ_rand := Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi
  rw [initQubitZero_b_sq, initQubitZero_a_sq]
  exact ⟨by linarith, by linarith⟩

/-- Literal `τ > 0` amplitude combination of Eq. (5) (`paper.md:112–119`):
`w_p * [a_k, b_k]ᵀ + (1 - w_p) * R_y(θ_rand) [1/√2, 1/√2]ᵀ`. -/
noncomputable def rawInitPair (w_p : ℝ) (prev : RealQubit) (θ_rand : ℝ) : ℝ × ℝ :=
  let v := initQubitZero θ_rand
  (w_p * prev.a + (1 - w_p) * v.a, w_p * prev.b + (1 - w_p) * v.b)

/-- Exact squared Euclidean norm of the literal Eq. (5) combination:
`a'² + b'² = 1 - 2 w_p (1 - w_p) (1 - ⟨prev, v⟩)`. -/
theorem rawInitPair_norm_sq (w_p : ℝ) (prev : RealQubit) (θ_rand : ℝ) :
    let p := rawInitPair w_p prev θ_rand
    let v := initQubitZero θ_rand
    p.1 ^ 2 + p.2 ^ 2 = 1 - 2 * w_p * (1 - w_p) * (1 - (prev.a * v.a + prev.b * v.b)) := by
  have hu := prev.norm_sq_eq
  have hv := (initQubitZero θ_rand).norm_sq_eq
  dsimp only [rawInitPair]
  linear_combination w_p ^ 2 * hu + (1 - w_p) ^ 2 * hv

/-- **Formalization Note (Eq. (5) norm non-preservation, `paper.md:112–119`)**:
For every interior weight `0 < w_p < 1`, whenever `prev ≠ initQubitZero θ_rand`, the literal
convex combination in Eq. (5) has strictly sub-unit squared norm `a'² + b'² < 1`, violating the
qubit normalization constraint `|a|² + |b|² = 1` of Eqs. (8) and (11). -/
theorem rawInitPair_norm_sq_lt_one {w_p : ℝ} (hw0 : 0 < w_p) (hw1 : w_p < 1)
    {prev : RealQubit} {θ_rand : ℝ} (hne : prev ≠ initQubitZero θ_rand) :
    let p := rawInitPair w_p prev θ_rand
    p.1 ^ 2 + p.2 ^ 2 < 1 := by
  set v := initQubitZero θ_rand
  have hdiff_sq : (prev.a - v.a) ^ 2 + (prev.b - v.b) ^ 2 > 0 := by
    by_contra hle
    push Not at hle
    have ha : prev.a = v.a := by nlinarith [sq_nonneg (prev.a - v.a), sq_nonneg (prev.b - v.b)]
    have hb : prev.b = v.b := by nlinarith [sq_nonneg (prev.a - v.a), sq_nonneg (prev.b - v.b)]
    exact hne (RealQubit.ext ha hb)
  have hdot : prev.a * v.a + prev.b * v.b < 1 := by
    have hu := prev.norm_sq_eq
    have hv := v.norm_sq_eq
    nlinarith
  have hnorm := rawInitPair_norm_sq w_p prev θ_rand
  have hprod : 0 < 2 * w_p * (1 - w_p) * (1 - (prev.a * v.a + prev.b * v.b)) := by
    have h1 : 0 < 1 - w_p := by linarith
    have h2 : 0 < 1 - (prev.a * v.a + prev.b * v.b) := by linarith
    positivity
  dsimp only at hnorm ⊢
  linarith

/-- Concrete degenerate witness for Eq. (5): at `w_p = 1/2` (the paper's convergence weight
from Eq. (7)) with antipodal states `prev = (-1/√2, -1/√2)` and `θ_rand = 0`, Eq. (5) produces
the zero vector `(0, 0)` with squared norm `0 ≠ 1`. -/
theorem rawInitPair_zero_witness :
    let prev : RealQubit :=
      ⟨-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, by
        have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (by norm_num)]
        nlinarith⟩
    rawInitPair (1 / 2) prev 0 = (0, 0) := by
  dsimp only [rawInitPair, initQubitZero]
  rw [RealQubit.rotateY_zero]
  ext
  · dsimp only
    rw [uniformRealQubit_a]
    ring
  · dsimp only
    rw [uniformRealQubit_b]
    ring

/-- Sharp repair for Eq. (5): whenever the linear combination `rawInitPair w_p prev θ_rand` has
strictly positive squared norm (in particular for all `w_p ∈ [0, 1]` and non-antipodal states),
normalizing by `√(a'² + b'²)` restores a valid `RealQubit`. -/
noncomputable def normalizedInitQubit (w_p : ℝ) (prev : RealQubit) (θ_rand : ℝ)
    (hpos : 0 < (rawInitPair w_p prev θ_rand).1 ^ 2 + (rawInitPair w_p prev θ_rand).2 ^ 2) :
    RealQubit where
  a := (rawInitPair w_p prev θ_rand).1 /
    Real.sqrt ((rawInitPair w_p prev θ_rand).1 ^ 2 + (rawInitPair w_p prev θ_rand).2 ^ 2)
  b := (rawInitPair w_p prev θ_rand).2 /
    Real.sqrt ((rawInitPair w_p prev θ_rand).1 ^ 2 + (rawInitPair w_p prev θ_rand).2 ^ 2)
  norm_sq_eq := by
    set p := rawInitPair w_p prev θ_rand
    set s := p.1 ^ 2 + p.2 ^ 2
    have hs : s ≠ 0 := ne_of_gt hpos
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (le_of_lt hpos)]
    exact div_self hs

/-- Any interior convex combination (`0 ≤ w_p ≤ 1`) of non-antipodal unit states
(`prev.a * v.a + prev.b * v.b > -1`) has strictly positive norm, so `normalizedInitQubit`
is well-defined. -/
theorem rawInitPair_norm_sq_pos {w_p : ℝ} (hw0 : 0 ≤ w_p) (hw1 : w_p ≤ 1)
    {prev : RealQubit} {θ_rand : ℝ}
    (hnonanti : -1 < prev.a * (initQubitZero θ_rand).a + prev.b * (initQubitZero θ_rand).b) :
    0 < (rawInitPair w_p prev θ_rand).1 ^ 2 + (rawInitPair w_p prev θ_rand).2 ^ 2 := by
  have hnorm := rawInitPair_norm_sq w_p prev θ_rand
  dsimp only at hnorm
  rw [hnorm]
  have hprod_le : 2 * w_p * (1 - w_p) ≤ 1 / 2 := by
    nlinarith [sq_nonneg (w_p - 1 / 2)]
  have hdot_le : prev.a * (initQubitZero θ_rand).a + prev.b * (initQubitZero θ_rand).b ≤ 1 := by
    have hu := prev.norm_sq_eq
    have hv := (initQubitZero θ_rand).norm_sq_eq
    nlinarith [sq_nonneg (prev.a - (initQubitZero θ_rand).a),
      sq_nonneg (prev.b - (initQubitZero θ_rand).b)]
  have hlt2 : 1 - (prev.a * (initQubitZero θ_rand).a + prev.b * (initQubitZero θ_rand).b) < 2 := by
    linarith
  have hnonneg_w : 0 ≤ 2 * w_p * (1 - w_p) := by nlinarith
  have hnonneg_d :
      0 ≤ 1 - (prev.a * (initQubitZero θ_rand).a + prev.b * (initQubitZero θ_rand).b) := by
    linarith
  nlinarith

/-! ### Weighting factor `w_p` (Eq. 7) -/

/-- Eq. (7): weighting factor `w_p = (1/2) * (best_current / best_all)` balancing prior-iteration
inheritance against random re-initialization (`paper.md:136–140`). -/
noncomputable def weightFactor (best_current best_all : ℝ) : ℝ :=
  (1 / 2) * (best_current / best_all)

/-- Eq. (7) equality case (`paper.md:140`): when `best_current = best_all ≠ 0`, `w_p = 1/2`. -/
theorem weightFactor_eq_half {best : ℝ} (hbest : best ≠ 0) :
    weightFactor best best = 1 / 2 := by
  unfold weightFactor
  rw [div_self hbest, mul_one]

/-- Positive-fitness behavior of Eq. (7): when `0 < best_current < best_all`, we have
`0 < w_p < 1/2` and therefore greater random weight `1 - w_p > 1/2`. -/
theorem weightFactor_lt_half_of_pos {best_current best_all : ℝ}
    (hcur : 0 < best_current) (hlt : best_current < best_all) :
    0 < weightFactor best_current best_all ∧
    weightFactor best_current best_all < 1 / 2 ∧
    1 / 2 < 1 - weightFactor best_current best_all := by
  have hall : 0 < best_all := lt_trans hcur hlt
  have hdiv0 : 0 < best_current / best_all := div_pos hcur hall
  have hdiv1 : best_current / best_all < 1 := (div_lt_one hall).mpr hlt
  unfold weightFactor
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Formalization Note (Eq. (7) sign reversal under negative fitness `f = -100 * FOM`,
`paper.md:35, 136–140`)**:
Because QGA fitness is defined as `f = -100 * FOM ≤ 0` (`paper.md:35`), whenever the current
iteration does not match the all-time best (`best_current < best_all < 0`), dividing by the
negative number `best_all` reverses the inequality: `w_p > 1/2` and `1 - w_p < 1/2`, reducing
rather than increasing randomness. Moreover, if `best_current < 2 * best_all`, then `w_p > 1`
and the random weight `1 - w_p` becomes strictly negative. -/
theorem weightFactor_gt_half_of_neg_fitness {best_current best_all : ℝ}
    (hall : best_all < 0) (hlt : best_current < best_all) :
    1 / 2 < weightFactor best_current best_all ∧
    1 - weightFactor best_current best_all < 1 / 2 := by
  have hdiv : 1 < best_current / best_all := by
    rw [one_lt_div_of_neg hall]
    exact hlt
  unfold weightFactor
  exact ⟨by linarith, by linarith⟩

/-- Concrete benchmark counterexample to line 140's randomness claim under `f = -100 * FOM`:
taking the paper's `N = 6` optimum `FOM_all = 1.7713` (`paper.md:169`) and a suboptimal
iteration `FOM_current = 4`, Eq. (7) yields `w_p > 1` and a negative random weight `1 - w_p < 0`. -/
theorem weightFactor_benchmark_discrepancy :
    let best_all := fitnessFromFOM (17713 / 10000)
    let best_current := fitnessFromFOM 4
    best_current < best_all ∧
    1 < weightFactor best_current best_all ∧
    1 - weightFactor best_current best_all < 0 := by
  dsimp only
  rw [fitnessFromFOM_eq, fitnessFromFOM_eq]
  unfold weightFactor
  norm_num

/-- Sharp FOM-consistent repair for Eq. (7): `w_p = (1/2) * (FOM_all / FOM_current)` (equivalently
`(1/2) * (best_all / best_current)` when fitnesses are negative). -/
noncomputable def weightFactorFromFOM (fom_all fom_current : ℝ) : ℝ :=
  (1 / 2) * (fom_all / fom_current)

/-- For strictly positive FOM values (`0 < FOM_all ≤ FOM_current`), `weightFactorFromFOM`
equals `1/2` at equality and lies strictly in `(0, 1/2)` (so random weight `1 - w_p > 1/2`)
whenever `FOM_all < FOM_current`. -/
theorem weightFactorFromFOM_bounds {fom_all fom_current : ℝ} (hall : 0 < fom_all)
    (hle : fom_all ≤ fom_current) :
    0 < weightFactorFromFOM fom_all fom_current ∧
    weightFactorFromFOM fom_all fom_current ≤ 1 / 2 ∧
    1 / 2 ≤ 1 - weightFactorFromFOM fom_all fom_current := by
  have hcur : 0 < fom_current := lt_of_lt_of_le hall hle
  have hdiv0 : 0 < fom_all / fom_current := div_pos hall hcur
  have hdiv1 : fom_all / fom_current ≤ 1 := (div_le_one hcur).mpr hle
  unfold weightFactorFromFOM
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict randomness increase for `weightFactorFromFOM` whenever the current iteration has
strictly worse FOM than the all-time best (`0 < FOM_all < FOM_current`). -/
theorem weightFactorFromFOM_lt_half {fom_all fom_current : ℝ} (hall : 0 < fom_all)
    (hlt : fom_all < fom_current) :
    weightFactorFromFOM fom_all fom_current < 1 / 2 ∧
    1 / 2 < 1 - weightFactorFromFOM fom_all fom_current := by
  have hcur : 0 < fom_current := lt_trans hall hlt
  have hdiv1 : fom_all / fom_current < 1 := (div_lt_one hcur).mpr hlt
  unfold weightFactorFromFOM
  exact ⟨by linarith, by linarith⟩

/-- Under `f = -100 * FOM`, `weightFactorFromFOM` equals the inverted fitness ratio
`(1/2) * (best_all / best_current)`. -/
theorem weightFactorFromFOM_eq_inverted_fitness (fom_all fom_current : ℝ) :
    weightFactorFromFOM fom_all fom_current =
      (1 / 2) * (fitnessFromFOM fom_all / fitnessFromFOM fom_current) := by
  rw [fitnessFromFOM_eq, fitnessFromFOM_eq]
  unfold weightFactorFromFOM
  have h : (-100 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_mul_left _ _ h]

end Papers.arxiv_2405_05982
