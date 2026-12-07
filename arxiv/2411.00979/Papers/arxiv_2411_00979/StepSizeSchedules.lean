module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.GapAnalysis

/-!
# Step-Size Schedules and Adaptive Growth Bounds (`arXiv:2411.00979`)

Formalizes the constant (`remConstStep`), geometric (`remGeomStep`), and adaptive
greedy (`remGreedyStep`) step-size schedules for Theorem 1 (`arXiv:2411.00979v2`), proving that each
satisfies all step-size growth and variance-cancellation hypotheses, establishing the simultaneous
linear-and-geometric cumulative weight lower bound `le_remA_remGreedyStep`, and constructing an
explicit crossover counterexample `exists_literal_max_stepSize_violation` for the literal `max`
formula at `main.tex:434`.

## Main declarations

- `remConstStep`, `remA_remConstStep`, `remConstStep_satisfies_conditions`: Case 2 (`γ = 0`)
  constant step size satisfying the `(75 / 2)` variance-cancellation condition.
- `remGeomStep`, `remA_remGeomStep`, `remGeomStep_satisfies_conditions`: Case 1 (`γ > 0`)
  geometric step size satisfying all Theorem 1 step-size hypotheses.
- `remGreedyStep`, `remGreedyStep_satisfies_conditions`, `le_remA_remGreedyStep`: repaired
  adaptive greedy schedule satisfying all Theorem 1 conditions for every `γ ≥ 0` and achieving
  `A_k ≥ A_1 * max (k : ℝ) ((1 + α) ^ (k - 1))`.
- `remLiteralMaxA`, `remLiteralMaxStep`, `exists_literal_max_stepSize_violation`: counterexample at
  `Lval = 1, γ = 1, qStar = 1 / 2, i = 106` showing the literal `max` cumulative-weight formula
  violates the Theorem 1 ratio bound.

## Source correspondence

Read against `main.tex` (`arXiv:2411.00979v2`):

- Theorem 1 Case 2 step size (`main.tex:545`): `remConstStep`, `remA_remConstStep`,
  `remConstStep_satisfies_conditions`.
- Theorem 1 Case 1 geometric step size (`main.tex:547–556`): `remGeomStep`, `remA_remGeomStep`,
  `remGeomStep_satisfies_conditions`.
- Repaired simultaneous `max` growth (`main.tex:434, 952–955`): `remGreedyStep`,
  `remGreedyStep_satisfies_conditions`, `le_remA_remGreedyStep`,
  `exists_literal_max_stepSize_violation`.

## Formalization notes

- The literal cumulative-weight formula `A_k = A_1 * max{k, (1 + α)^{k-1}}` (`main.tex:434`)
  violates the step-size ratio bound at the crossover index
  (`exists_literal_max_stepSize_violation`); the greedy rule `remGreedyStep` repairs this while
  retaining `A_k ≥ A_1 * max{k, (1 + α)^{k-1}}`.
- The display at `main.tex:555` omits the factor `√(2 / 3)` present in `remConstStep` and `a_1`.
-/

public section

namespace Papers.arxiv_2411_00979

section StepSizeSchedules

/-- Constant step size for Case 2 (`γ = 0`, `main.tex:545`): `a 0 = 0`,
`a (k + 1) = √(2 / 3) / (10 * Lval)`. -/
@[expose] noncomputable def remConstStep (Lval : ℝ) : ℕ → ℝ
  | 0 => 0
  | _ + 1 => Real.sqrt (2 / 3) / (10 * Lval)

@[simp, grind =]
theorem remConstStep_zero (Lval : ℝ) : remConstStep Lval 0 = 0 := rfl

@[simp, grind =]
theorem remConstStep_succ (Lval : ℝ) (k : ℕ) :
    remConstStep Lval (k + 1) = Real.sqrt (2 / 3) / (10 * Lval) := rfl

/-- Nonnegativity of `remConstStep` for `0 < Lval`. -/
theorem remConstStep_nonneg {Lval : ℝ} (hL : 0 < Lval) (i : ℕ) : 0 ≤ remConstStep Lval i := by
  cases i <;> [exact le_rfl; exact div_nonneg (Real.sqrt_nonneg _) (by positivity)]

/-- Positivity of `remConstStep` at `i ≥ 1` for `0 < Lval`. -/
theorem remConstStep_pos {Lval : ℝ} (hL : 0 < Lval) {i : ℕ} (hi : 1 ≤ i) :
    0 < remConstStep Lval i := by
  rcases i with _ | n
  · omega
  · exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)

/-- Cumulative sum `remA (remConstStep Lval) k = k * (√(2 / 3) / (10 * Lval))`. -/
theorem remA_remConstStep (Lval : ℝ) (k : ℕ) :
    remA (remConstStep Lval) k = (k : ℝ) * (Real.sqrt (2 / 3) / (10 * Lval)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [remA_succ, ih, remConstStep_succ]; push_cast; ring

private lemma step_one_lpq {Lval s : ℝ} (hL : 0 < Lval)
    (hs : s = Real.sqrt (2 / 3) / (10 * Lval)) : 25 * Lval ^ 2 * s ^ 2 = 1 / 6 := by
  rw [hs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  field_simp [hL.ne']; norm_num

private lemma step_lpq_from_lin {Lval γ a_curr A_prev A_curr : ℝ} (hL : 0 < Lval) (hγ : 0 ≤ γ)
    (ha_curr : 0 ≤ a_curr) (hA_prev : 0 ≤ A_prev) (hA_le : A_prev ≤ A_curr)
    (hlin : a_curr ≤ (A_prev * γ + 1) / (10 * Lval)) :
    25 * Lval ^ 2 * a_curr ^ 2 / (A_curr * γ + 1) ≤ (A_prev * γ + 1) / 4 := by
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) ha_curr)
    ((le_div_iff₀' (by positivity : 0 < 10 * Lval)).mp hlin) 2
  have hsq : 25 * Lval ^ 2 * a_curr ^ 2 ≤ (A_prev * γ + 1) ^ 2 / 4 := by
    linarith [show (10 * Lval * a_curr) ^ 2 = 100 * Lval ^ 2 * a_curr ^ 2 by ring]
  have hprod : (A_prev * γ + 1) ^ 2 ≤ (A_prev * γ + 1) * (A_curr * γ + 1) :=
    (sq (A_prev * γ + 1)).symm ▸ mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  rw [div_le_iff₀ (by nlinarith : 0 < A_curr * γ + 1)]; linarith

private lemma ratio_le_of_a_sq_le {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {γ qj : ℝ} (hγ : 0 ≤ γ)
    {k : ℕ} (hsq_le : a (k + 2) ^ 2 ≤ (1 + qj / 5) * a (k + 1) ^ 2) :
    a (k + 2) ^ 2 / (remA a (k + 2) * γ + 1) ≤
      (1 + qj / 5) * (a (k + 1) ^ 2 / (remA a (k + 1) * γ + 1)) := by
  have hd1 : 0 < remA a (k + 1) * γ + 1 := by have := remA_nonneg ha_nn (k + 1); nlinarith
  have hd2 : remA a (k + 1) * γ + 1 ≤ remA a (k + 2) * γ + 1 := by
    have := remA_mono ha_nn (Nat.le_succ (k + 1)); nlinarith
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hd1 hd2).trans
    ((div_le_div_of_nonneg_right hsq_le hd1.le).trans_eq (by ring))

/-- Constant step size `remConstStep Lval` satisfies all Theorem 1 step-size hypotheses for all
`γ ≥ 0`, including the exact `(75 / 2)` Case 2 condition (`main.tex:545`). -/
theorem remConstStep_satisfies_conditions {Lval γ qj : ℝ} (hL : 0 < Lval) (hγ : 0 ≤ γ)
    (hq_nn : 0 ≤ qj) :
    let a := remConstStep Lval
    (∀ i, 2 ≤ i → a i ^ 2 / (remA a i * γ + 1) ≤
        (1 + qj / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1))) ∧
      (∀ i, 1 ≤ i → 25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤
        (remA a (i - 1) * γ + 1) / 4) ∧
      (∀ i, 1 ≤ i → (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) := by
  intro a; have ha_nn := remConstStep_nonneg hL
  have hsq : ∀ {i : ℕ}, 1 ≤ i → 25 * Lval ^ 2 * a i ^ 2 = 1 / 6 := fun {i} hi ↦ by
    rcases i with _ | n
    · omega
    · exact step_one_lpq hL (remConstStep_succ Lval n)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ by linarith [hsq hi]⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact ratio_le_of_a_sq_le ha_nn hγ (by
      simp only [remConstStep_succ]; exact le_mul_of_one_le_left (sq_nonneg _) (by linarith))
  · have hA1 := mul_nonneg (remA_nonneg ha_nn i) hγ
    have hA0 := mul_nonneg (remA_nonneg ha_nn (i - 1)) hγ
    rw [hsq hi, div_le_iff₀ (by linarith)]; nlinarith

/-- Geometric step size for Case 1 (`γ > 0`, `main.tex:547–556`):
`a 0 = 0`, `a 1 = √(2 / 3) / (10 * Lval)`, `a (k + 2) = a 1 * α * (1 + α)^k` where
`α = min (qStar / 11) (γ / (10 * Lval))`. -/
@[expose] noncomputable def remGeomStep (Lval γ qStar : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => Real.sqrt (2 / 3) / (10 * Lval)
  | k + 2 =>
    let α := min (qStar / 11) (γ / (10 * Lval))
    (Real.sqrt (2 / 3) / (10 * Lval)) * α * (1 + α) ^ k

@[simp, grind =]
theorem remGeomStep_zero (Lval γ qStar : ℝ) : remGeomStep Lval γ qStar 0 = 0 := rfl

@[simp, grind =]
theorem remGeomStep_one (Lval γ qStar : ℝ) :
    remGeomStep Lval γ qStar 1 = Real.sqrt (2 / 3) / (10 * Lval) := rfl

/-- Value of `remGeomStep` at index `k + 2`. -/
theorem remGeomStep_succ_succ (Lval γ qStar : ℝ) (k : ℕ) :
    remGeomStep Lval γ qStar (k + 2) =
      let α := min (qStar / 11) (γ / (10 * Lval))
      (Real.sqrt (2 / 3) / (10 * Lval)) * α * (1 + α) ^ k := rfl

/-- Nonnegativity of `remGeomStep` for `0 < Lval`, `0 ≤ γ`, `0 ≤ qStar`. -/
theorem remGeomStep_nonneg {Lval γ qStar : ℝ} (hL : 0 < Lval) (hγ : 0 ≤ γ) (hq : 0 ≤ qStar)
    (i : ℕ) : 0 ≤ remGeomStep Lval γ qStar i := by
  have hα : 0 ≤ min (qStar / 11) (γ / (10 * Lval)) := le_min (by positivity) (by positivity)
  rcases i with _ | _ | k
  · exact le_rfl
  · exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
  · exact mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity)) hα)
      (pow_nonneg (by linarith) _)

/-- Positivity of `remGeomStep` at `i ≥ 1` for `0 < Lval`, `0 < γ`, `0 < qStar`. -/
theorem remGeomStep_pos {Lval γ qStar : ℝ} (hL : 0 < Lval) (hγ : 0 < γ) (hq : 0 < qStar)
    {i : ℕ} (hi : 1 ≤ i) : 0 < remGeomStep Lval γ qStar i := by
  have hα : 0 < min (qStar / 11) (γ / (10 * Lval)) := lt_min (by positivity) (by positivity)
  rcases i with _ | _ | k
  · omega
  · exact div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  · exact mul_pos (mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)) hα)
      (pow_pos (by linarith) _)

/-- Cumulative sum of `remGeomStep` (`1 ≤ k`): `A_k = A_1 * (1 + α)^{k - 1}` (`main.tex:547`). -/
theorem remA_remGeomStep (Lval γ qStar : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    remA (remGeomStep Lval γ qStar) k = (Real.sqrt (2 / 3) / (10 * Lval)) *
      (1 + min (qStar / 11) (γ / (10 * Lval))) ^ (k - 1) := by
  rcases k with _ | n
  · omega
  induction n with
  | zero => simp [remA_succ, remA_zero]
  | succ n ih =>
    rw [remA_succ, ih (by omega), remGeomStep_succ_succ]
    simp only [Nat.add_sub_cancel, pow_succ']; ring

/-- Geometric step size `remGeomStep Lval γ qStar` satisfies all Case 1 step-size hypotheses of
Theorem 1 (`main.tex:547–556`) whenever `0 < qStar ≤ qj ≤ 1`, `0 < γ`, `0 < Lval`. -/
theorem remGeomStep_satisfies_conditions {Lval γ qStar qj : ℝ} (hL : 0 < Lval) (hγ : 0 < γ)
    (hqStar : 0 < qStar) (hqStar_le : qStar ≤ qj) (hq_le : qj ≤ 1) :
    let a := remGeomStep Lval γ qStar
    (∀ i, 2 ≤ i → a i ^ 2 / (remA a i * γ + 1) ≤
        (1 + qj / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1))) ∧
      (∀ i, 1 ≤ i → 25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤
        (remA a (i - 1) * γ + 1) / 4) := by
  intro a; set α := min (qStar / 11) (γ / (10 * Lval))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le_q : α ≤ qStar / 11 := min_le_left _ _
  have hα_lt1 : α < 1 := hα_le_q.trans_lt (by linarith [hqStar_le.trans hq_le])
  have ha_nn := remGeomStep_nonneg hL hγ.le hqStar.le
  have hα_sq : (1 + α) ^ 2 ≤ 1 + qj / 5 := by
    have := hqStar_le.trans hq_le; nlinarith [mul_le_mul_of_nonneg_left hα_le_q hα_pos.le]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi; apply ratio_le_of_a_sq_le ha_nn hγ.le
    rcases r with _ | k
    · have hle : a 2 ≤ a 1 := by
        simp only [a, remGeomStep_succ_succ, remGeomStep_one, pow_zero, mul_one]
        exact mul_le_of_le_one_right (div_nonneg (Real.sqrt_nonneg _) (by positivity)) hα_lt1.le
      exact (pow_le_pow_left₀ (ha_nn 2) hle 2).trans (le_mul_of_one_le_left (sq_nonneg _)
        (by linarith))
    · change a (k + 1 + 2) ^ 2 ≤ _
      rw [show a (k + 1 + 2) = (1 + α) * a (k + 1 + 1) by
        simp only [a, remGeomStep_succ_succ, pow_succ']; ring, mul_pow]
      exact mul_le_mul_of_nonneg_right hα_sq (sq_nonneg _)
  · rcases i with _ | _ | k
    · omega
    · have := remA_nonneg ha_nn 1
      rw [show a 1 = Real.sqrt (2 / 3) / (10 * Lval) from remGeomStep_one ..,
        step_one_lpq hL rfl, Nat.sub_self, remA_zero, zero_mul, zero_add,
        div_le_iff₀ (by nlinarith)]
      nlinarith
    · simp only [Nat.add_sub_cancel]
      have ha_eq : a (k + 2) = α * remA a (k + 1) := by
        dsimp only [a]; rw [remGeomStep_succ_succ, remA_remGeomStep Lval γ qStar (by omega),
          Nat.add_sub_cancel]; ring
      have hlin : a (k + 2) ≤ (remA a (k + 1) * γ + 1) / (10 * Lval) := by
        refine ha_eq ▸ (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (remA_nonneg ha_nn _)).trans ((le_div_iff₀ (by positivity)).mpr ?_)
        have : (γ / (10 * Lval) * remA a (k + 1)) * (10 * Lval) = remA a (k + 1) * γ := by
          field_simp [hL.ne']
        linarith
      exact step_lpq_from_lin hL hγ.le (ha_nn _) (remA_nonneg ha_nn _)
        (remA_mono ha_nn (Nat.le_succ _)) hlin

private noncomputable def remGreedyRec (Lval γ qStar : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let p := remGreedyRec Lval γ qStar k
    let s := if k = 0 then Real.sqrt (2 / 3) / (10 * Lval)
      else min (Real.sqrt (1 + qStar / 5) * p.1) ((p.2 * γ + 1) / (10 * Lval))
    (s, p.2 + s)

/-- Repaired adaptive greedy step size (`alg:lazy`, `main.tex:952–955`) with `a 1 = A_1`:
returns `remConstStep Lval` when `γ = 0`, and otherwise chooses
`min (√(1 + qStar / 5) * a_k) ((A_k * γ + 1) / (10 * Lval))` at `k + 1` (`k ≥ 1`). -/
noncomputable def remGreedyStep (Lval γ qStar : ℝ) (i : ℕ) : ℝ :=
  if γ = 0 then remConstStep Lval i else (remGreedyRec Lval γ qStar i).1

/-- Definitional recurrence for `remGreedyStep`. -/
theorem remGreedyStep_def (Lval γ qStar : ℝ) (i : ℕ) :
    remGreedyStep Lval γ qStar i = if γ = 0 then remConstStep Lval i else match i with
      | 0 => 0
      | 1 => Real.sqrt (2 / 3) / (10 * Lval)
      | k + 2 => min (Real.sqrt (1 + qStar / 5) * remGreedyStep Lval γ qStar (k + 1))
          ((remA (remGreedyStep Lval γ qStar) (k + 1) * γ + 1) / (10 * Lval)) := by
  by_cases hγ : γ = 0
  · simp [remGreedyStep, hγ]
  have hsnd (n : ℕ) : (remGreedyRec Lval γ qStar n).2 = remA (remGreedyStep Lval γ qStar) n := by
    induction n with
    | zero => simp [remGreedyRec]
    | succ n ih => simp only [remA_succ, ← ih, remGreedyRec, remGreedyStep, hγ, ↓reduceIte]
  rcases i with _ | _ | k <;> simp [remGreedyStep, hγ, remGreedyRec, hsnd]

@[simp, grind =]
theorem remGreedyStep_zero (Lval γ qStar : ℝ) : remGreedyStep Lval γ qStar 0 = 0 := by
  by_cases hγ : γ = 0 <;> simp [remGreedyStep, hγ, remGreedyRec]

@[simp, grind =]
theorem remGreedyStep_one (Lval γ qStar : ℝ) :
    remGreedyStep Lval γ qStar 1 = Real.sqrt (2 / 3) / (10 * Lval) := by
  by_cases hγ : γ = 0 <;> simp [remGreedyStep, hγ, remGreedyRec]

/-- At `γ = 0`, `remGreedyStep` coincides with `remConstStep`. -/
theorem remGreedyStep_eq_remConstStep_of_zero (Lval qStar : ℝ) :
    remGreedyStep Lval 0 qStar = remConstStep Lval := by
  funext i; simp [remGreedyStep]

/-- Recursive step equation for `remGreedyStep` at `k + 2` when `γ ≠ 0`. -/
theorem remGreedyStep_succ_succ (Lval γ qStar : ℝ) (hγ : γ ≠ 0) (k : ℕ) :
    remGreedyStep Lval γ qStar (k + 2) =
      min (Real.sqrt (1 + qStar / 5) * remGreedyStep Lval γ qStar (k + 1))
        ((remA (remGreedyStep Lval γ qStar) (k + 1) * γ + 1) / (10 * Lval)) := by
  rw [remGreedyStep_def, ite_eq_right (fun h ↦ absurd h hγ)]

/-- Nonnegativity of `remGreedyStep` for `0 < Lval`, `0 ≤ γ`. -/
theorem remGreedyStep_nonneg {Lval γ : ℝ} (qStar : ℝ) (hL : 0 < Lval) (hγ : 0 ≤ γ) (i : ℕ) :
    0 ≤ remGreedyStep Lval γ qStar i := by
  by_cases h0 : γ = 0
  · subst h0; rw [remGreedyStep_eq_remConstStep_of_zero]; exact remConstStep_nonneg hL i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | k
    · simp
    · rw [remGreedyStep_one]; exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
    · rw [remGreedyStep_succ_succ Lval γ qStar h0]
      have hA_nn (n : ℕ) (hn : n ≤ k + 1) : 0 ≤ remA (remGreedyStep Lval γ qStar) n := by
        induction n with
        | zero => simp
        | succ n ihA =>
          rw [remA_succ]; exact add_nonneg (ihA (by omega)) (ih (n + 1) (by omega))
      exact le_min (mul_nonneg (Real.sqrt_nonneg _) (ih (k + 1) (by omega)))
        (div_nonneg (by have := hA_nn _ le_rfl; nlinarith) (by positivity))

/-- `remGreedyStep` satisfies all Theorem 1 step-size conditions simultaneously for all `γ ≥ 0`,
including the `(75 / 2)` Case 2 condition when `γ = 0` (`main.tex:952–955`). -/
theorem remGreedyStep_satisfies_conditions {Lval γ qStar qj : ℝ} (hL : 0 < Lval) (hγ : 0 ≤ γ)
    (hqStar : 0 ≤ qStar) (hqStar_le : qStar ≤ qj) :
    let a := remGreedyStep Lval γ qStar
    (∀ i, 2 ≤ i → a i ^ 2 / (remA a i * γ + 1) ≤
        (1 + qj / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1))) ∧
      (∀ i, 1 ≤ i → 25 * Lval ^ 2 * a i ^ 2 / (remA a i * γ + 1) ≤
        (remA a (i - 1) * γ + 1) / 4) ∧
      (γ = 0 → ∀ i, 1 ≤ i → (75 / 2 : ℝ) * Lval ^ 2 * a i ^ 2 - 1 / 4 ≤ 0) := by
  by_cases h0 : γ = 0
  · subst h0
    have h := remConstStep_satisfies_conditions (Lval := Lval) (γ := 0) (qj := qj) hL le_rfl
      (hqStar.trans hqStar_le)
    simpa only [remGreedyStep_eq_remConstStep_of_zero] using ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
  intro a; have ha_nn := remGreedyStep_nonneg qStar hL hγ
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun hbad ↦ absurd hbad h0⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; apply ratio_le_of_a_sq_le ha_nn hγ
    have hle : a (k + 2) ≤ Real.sqrt (1 + qStar / 5) * a (k + 1) := by
      dsimp only [a]; rw [remGreedyStep_succ_succ Lval γ qStar h0]; exact min_le_left _ _
    have h1 := pow_le_pow_left₀ (ha_nn (k + 2)) hle 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · rcases i with _ | _ | k
    · omega
    · have := remA_nonneg ha_nn 1
      rw [show a 1 = Real.sqrt (2 / 3) / (10 * Lval) from remGreedyStep_one ..,
        step_one_lpq hL rfl, Nat.sub_self, remA_zero, zero_mul, zero_add,
        div_le_iff₀ (by nlinarith)]
      nlinarith
    · simp only [Nat.add_sub_cancel]
      refine step_lpq_from_lin hL hγ (ha_nn _) (remA_nonneg ha_nn _)
        (remA_mono ha_nn (Nat.le_succ _)) ?_
      dsimp only [a]; rw [remGreedyStep_succ_succ Lval γ qStar h0]; exact min_le_right _ _

/-- **Simultaneous Growth Bound for `remGreedyStep`**: for `0 < Lval`, `0 < γ`, `0 < qStar ≤ 1`,
and `k ≥ 1`, `remA (remGreedyStep Lval γ qStar) k ≥ A_1 * max (k : ℝ) ((1 + α) ^ (k - 1))`
where `A_1 = √(2 / 3) / (10 * Lval)` and `α = min (qStar / 11) (γ / (10 * Lval))`. -/
theorem le_remA_remGreedyStep {Lval γ qStar : ℝ} (hL : 0 < Lval) (hγ : 0 < γ)
    (hqStar : 0 < qStar) (hq_le : qStar ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (Real.sqrt (2 / 3) / (10 * Lval)) *
        max (k : ℝ) ((1 + min (qStar / 11) (γ / (10 * Lval))) ^ (k - 1)) ≤
      remA (remGreedyStep Lval γ qStar) k := by
  set a := remGreedyStep Lval γ qStar; set α := min (qStar / 11) (γ / (10 * Lval))
  set A₁ := Real.sqrt (2 / 3) / (10 * Lval)
  have hA₁ : 0 < A₁ := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le_q : α ≤ qStar / 11 := min_le_left _ _
  have hα_lt1 : α < 1 := hα_le_q.trans_lt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt (1 + qStar / 5) := Real.le_sqrt_of_sq_le (by linarith)
  have h1α_le_sqrt : 1 + α ≤ Real.sqrt (1 + qStar / 5) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hα_le_q hα_pos.le])
  have ha_ge_A1 (r : ℕ) (hr : 1 ≤ r) : A₁ ≤ a r := by
    rcases r with _ | n
    · omega
    induction n with
    | zero => simp [a, A₁]
    | succ n ih =>
      have := remA_nonneg (remGreedyStep_nonneg qStar hL hγ.le) (n + 1)
      dsimp only [a]; rw [remGreedyStep_succ_succ Lval γ qStar hγ.ne']
      exact le_min (by nlinarith [ih (by omega)]) ((div_le_div_of_nonneg_right
        (Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩) (by positivity)).trans
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity)))
  have hlin : (k : ℝ) * A₁ ≤ remA a k := by
    induction k with
    | zero => omega
    | succ n ih =>
      rw [remA_succ, Nat.cast_succ, add_mul, one_mul]
      rcases n with _ | m
      · simp [a, A₁]
      · exact add_le_add (ih (by omega)) (ha_ge_A1 (m + 2) (by omega))
  have ha_ge_αA (n : ℕ) : α * remA a (n + 1) ≤ a (n + 2) := by
    have hbr2 (A : ℝ) (hA : 0 ≤ A) : α * A ≤ (A * γ + 1) / (10 * Lval) := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA).trans
        ((le_div_iff₀ (by positivity)).mpr ?_)
      have : (γ / (10 * Lval) * A) * (10 * Lval) = A * γ := by field_simp [hL.ne']
      linarith
    induction n with
    | zero =>
      dsimp only [a]
      rw [remGreedyStep_succ_succ Lval γ qStar hγ.ne', remA_succ, remA_zero, zero_add,
        show remGreedyStep Lval γ qStar 1 = A₁ from remGreedyStep_one ..]
      exact le_min ((mul_le_mul_of_nonneg_right hα_lt1.le hA₁.le).trans
        (mul_le_mul_of_nonneg_right hsq1 hA₁.le)) (hbr2 A₁ hA₁.le)
    | succ n ih =>
      dsimp only [a]
      rw [remGreedyStep_succ_succ Lval γ qStar hγ.ne']
      have hle1 : α * remA a (n + 2) ≤ (1 + α) * a (n + 2) := by
        rw [show n + 2 = n + 1 + 1 by rfl, remA_succ]
        nlinarith
      exact le_min (hle1.trans (mul_le_mul_of_nonneg_right h1α_le_sqrt
        (remGreedyStep_nonneg qStar hL hγ.le _)))
        (hbr2 _ (remA_nonneg (remGreedyStep_nonneg qStar hL hγ.le) (n + 2)))
  have hgeom (n : ℕ) : A₁ * (1 + α) ^ n ≤ remA a (n + 1) := by
    induction n with
    | zero => simp [a, A₁, remA_succ, remA_zero]
    | succ n ih => have := ha_ge_αA n; rw [remA_succ, pow_succ, ← mul_assoc]; nlinarith
  rcases k with _ | n
  · omega
  rw [mul_max_of_nonneg _ _ hA₁.le]
  exact max_le (hlin.trans_eq' (mul_comm _ _)) (by simpa only [Nat.add_sub_cancel] using hgeom n)

/-- Literal cumulative weight formula written at `main.tex:434`:
`A_k = A_1 * max (k : ℝ) ((1 + α)^{k - 1})` for `k ≥ 1`, `A_0 = 0`. -/
@[expose] noncomputable def remLiteralMaxA (Lval γ qStar : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let α := min (qStar / 11) (γ / (10 * Lval))
    (Real.sqrt (2 / 3) / (10 * Lval)) * max ((k + 1 : ℕ) : ℝ) ((1 + α) ^ k)

/-- Step sizes `a_i = A_i - A_{i-1}` corresponding to `remLiteralMaxA` (`main.tex:434`). -/
@[expose] noncomputable def remLiteralMaxStep (Lval γ qStar : ℝ) (i : ℕ) : ℝ :=
  remLiteralMaxA Lval γ qStar i - remLiteralMaxA Lval γ qStar (i - 1)

/-- Evaluation of `remLiteralMaxStep` at index `i`. -/
theorem remLiteralMaxStep_apply (Lval γ qStar : ℝ) (i : ℕ) :
    remLiteralMaxStep Lval γ qStar i =
      remLiteralMaxA Lval γ qStar i - remLiteralMaxA Lval γ qStar (i - 1) := rfl

/-- Cumulative sum `remA (remLiteralMaxStep Lval γ qStar) k = remLiteralMaxA Lval γ qStar k`. -/
theorem remA_remLiteralMaxStep (Lval γ qStar : ℝ) (k : ℕ) :
    remA (remLiteralMaxStep Lval γ qStar) k = remLiteralMaxA Lval γ qStar k := by
  induction k with
  | zero => simp [remLiteralMaxA]
  | succ k ih => rw [remA_succ, ih, remLiteralMaxStep_apply, Nat.add_sub_cancel]; ring

/-- **Discrepancy counterexample for the literal `max` schedule (`main.tex:434`)**: for `Lval = 1`,
`γ = 1`, `qStar = 1 / 2`, the literal step sizes `remLiteralMaxStep 1 1 (1 / 2)` violate the
Theorem 1 step-size ratio condition at crossover index `i = 106`. -/
theorem exists_literal_max_stepSize_violation :
    ∃ (Lval γ qStar : ℝ) (i : ℕ), 0 < Lval ∧ 0 < γ ∧ 0 < qStar ∧ qStar ≤ 1 ∧ 2 ≤ i ∧
      let a := remLiteralMaxStep Lval γ qStar
      (1 + qStar / 5) * (a (i - 1) ^ 2 / (remA a (i - 1) * γ + 1)) <
        a i ^ 2 / (remA a i * γ + 1) := by
  refine ⟨1, 1, 1 / 2, 106, one_pos, one_pos, by norm_num, by norm_num, by omega, ?_⟩
  dsimp only; set a := remLiteralMaxStep 1 1 (1 / 2); set A₁ : ℝ := Real.sqrt (2 / 3) / 10
  have hA₁_pos : 0 < A₁ := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hA₁_lt : A₁ < 1 / 10 := by
    have : Real.sqrt (2 / 3) < 1 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    dsimp only [A₁]; linarith
  have hα : min ((1 / 2 : ℝ) / 11) ((1 : ℝ) / (10 * 1)) = 1 / 22 := by norm_num
  have h104 : (23 / 22 : ℝ) ^ 103 < 104 := by norm_num
  have h105 : (23 / 22 : ℝ) ^ 104 < 105 := by norm_num
  have h106_lo : (532 / 5 : ℝ) < (23 / 22 : ℝ) ^ 105 := by norm_num
  have h106_hi : (23 / 22 : ℝ) ^ 105 < 107 := by norm_num
  have hA104 : remA a 104 = 104 * A₁ := by
    rw [remA_remLiteralMaxStep, remLiteralMaxA, hα]; norm_num [A₁, max_eq_left h104.le]; ring
  have hA105 : remA a 105 = 105 * A₁ := by
    rw [remA_remLiteralMaxStep, remLiteralMaxA, hα]; norm_num [A₁, max_eq_left h105.le]; ring
  have hA106 : remA a 106 = ((23 / 22 : ℝ) ^ 105) * A₁ := by
    rw [remA_remLiteralMaxStep, remLiteralMaxA, hα]
    norm_num [A₁, max_eq_right (by linarith : (106 : ℝ) ≤ (23 / 22 : ℝ) ^ 105)]; ring
  have ha105 : a 105 = A₁ := by
    simp only [a, remLiteralMaxStep_apply, ← remA_remLiteralMaxStep,
      show (105 - 1 : ℕ) = 104 by rfl, hA105, hA104]; ring
  have ha106 : (7 / 5 : ℝ) * A₁ < a 106 := by
    simp only [a, remLiteralMaxStep_apply, ← remA_remLiteralMaxStep,
      show (106 - 1 : ℕ) = 105 by rfl, hA106, hA105]; nlinarith
  have hd105 : 0 < remA a 105 + 1 := by rw [hA105]; positivity
  have hd106 : 0 < remA a 106 + 1 := by rw [hA106]; positivity
  have hratio_den : remA a 106 + 1 < (11 / 10 : ℝ) * (remA a 105 + 1) := by
    rw [hA106, hA105]; nlinarith
  have hnum_lt : (11 / 10 : ℝ) * ((11 / 10 : ℝ) * a 105 ^ 2) < a 106 ^ 2 := by
    rw [ha105]; have hsq := pow_lt_pow_left₀ ha106 (by positivity) two_ne_zero
    nlinarith [sq_pos_of_pos hA₁_pos]
  simp only [show (106 - 1 : ℕ) = 105 by rfl, mul_one]
  rw [show (1 + (1 / 2 : ℝ) / 5) * (a 105 ^ 2 / (remA a 105 + 1)) =
    (11 / 10 : ℝ) * a 105 ^ 2 / (remA a 105 + 1) by ring, div_lt_div_iff₀ hd105 hd106]
  have h105_pos : 0 < (11 / 10 : ℝ) * a 105 ^ 2 := by rw [ha105]; positivity
  linarith [mul_lt_mul_of_pos_left hratio_den h105_pos, mul_lt_mul_of_pos_right hnum_lt hd105]

end StepSizeSchedules

end Papers.arxiv_2411_00979
