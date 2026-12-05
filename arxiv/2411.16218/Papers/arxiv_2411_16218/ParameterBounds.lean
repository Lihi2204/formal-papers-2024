module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Section 3 Parameter Hierarchies and Algebraic Bounds

Numerical and asymptotic parameter estimates justifying applications of the unbalanced extremal
and bounded-colouring rainbow propositions for `k = 2`, `k = 3`, and general `k ≥ 4`, formalized
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.ineq0`, `Papers.arxiv_2411_16218.ineq1`,
  `Papers.arxiv_2411_16218.ineqJExt`, `Papers.arxiv_2411_16218.ineqBdd`,
  `Papers.arxiv_2411_16218.ineqJRainbow`, `Papers.arxiv_2411_16218.IsValidParamSystem`:
  the five families of Section 3 parameter inequalities and their monotonicity helpers for
  unbalanced partite hypergraph applications (`ineq0_forall_partite_cond`,
  `ineq1_forall_partite_cond`, `ineqJExt_forall_partite_cond`, and `IsValidParamSystem`
  projections).
- `Papers.arxiv_2411_16218.twoDelta`,
  `Papers.arxiv_2411_16218.exists_threshold_two_rpow`,
  `Papers.arxiv_2411_16218.two_pow_four_mul`: sharp graph (`k = 2`) parameters for
  `n ≥ t ^ ((3 + ε) * t)` and `n = t ^ (4 * t)`.
- `Papers.arxiv_2411_16218.threeDelta`, `Papers.arxiv_2411_16218.threeM2`,
  `Papers.arxiv_2411_16218.threeN`, `Papers.arxiv_2411_16218.isValidParamSystem_three`:
  sharp 3-graph (`k = 3`) parameters with `m₂ = t ^ (7 * t)` valid for all `t ≥ 2 ^ 20`.
- `Papers.arxiv_2411_16218.genC`, `Papers.arxiv_2411_16218.genDelta`,
  `Papers.arxiv_2411_16218.genM`, `Papers.arxiv_2411_16218.genN`,
  `Papers.arxiv_2411_16218.genM_cast_eq_inv_genDelta_pow`,
  `Papers.arxiv_2411_16218.exists_threshold_general`: general `k ≥ 4` parameter hierarchy
  with explicit threshold `T = 2 ^ (2 * k + 1)`.

## Source correspondence

Corresponds to `canonical-partite.tex`, Section 3 (lines
736–823 and 929–940):
- Inequality (3.1) (`\label{eq:0bdd}`, line 785): `ineq0`.
- Inequality (3.2) (`\label{eq:1bdd}`, line 788): `ineq1`.
- Inequality (3.3) (`\label{eq:jbddE64}`, line 798): `ineqJExt`.
- Inequality (3.4) (`\label{eq:bdd}`, line 808): `ineqBdd`.
- Inequality (3.5) (`\label{eq:jbdd-rainbow}`, line 816): `ineqJRainbow`.
- General constants (`k ≥ 4`, lines 737–759): `genC`, `genDelta`, `genM`, `genN`,
  `isValidParamSystem_general`, `exists_threshold_general`.
- Case `k = 2` (lines 929–932): `twoDelta`, `isValidParamSystem_two_of_rpow_le`,
  `exists_threshold_two_rpow`, `two_pow_four_mul`.
- Case `k = 3` (lines 934–939): `threeDelta`, `threeM2`, `threeN`,
  `isValidParamSystem_three`.

## Formalization Notes

None. In particular, all printed constants in the source paper for `k = 3` (including
`m₂ = t ^ (7 * t)`), `k = 2`, and `k ≥ 4` satisfy (3.1)–(3.5) for sufficiently large `t`
(explicitly `t ≥ 2 ^ 20` for `k = 3`, `t ≥ max (2 ^ 24) (⌈2 ^ (9 / ε)⌉₊ + 2)` for `k = 2`,
and `t ≥ 2 ^ (2 * k + 1)` for `k ≥ 4`).
-/

@[expose] public section

namespace Papers.arxiv_2411_16218

/-! ### 1. Section 3 Inequality Predicates and Monotonicity Helpers -/

/-- Extremal density-size condition for the zero-tuple (`j* = 0`) case. -/
def ineq0 (k t n : ℕ) (δ₀ : ℝ) : Prop :=
  (δ₀ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ)

/-- Definitional unfolding of `ineq0`. -/
lemma ineq0_def (k t n : ℕ) (δ₀ : ℝ) :
    ineq0 k t n δ₀ =
      ((δ₀ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ)) := by rfl

/-- Characterization of `ineq0`. -/
@[simp, grind =] lemma ineq0_iff (k t n : ℕ) (δ₀ : ℝ) :
    ineq0 k t n δ₀ ↔
      (δ₀ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ) := by rfl

/-- Extremal density-size conditions for the single-vertex (`j* = 1`) case. -/
def ineq1 (k t n : ℕ) (δ₁ : ℝ) : Prop :=
  (δ₁ / (4 : ℝ) ^ (k - 1)) * Real.sqrt (δ₁ * (n : ℝ)) ≥ 2 * (t : ℝ) ∧
    (δ₁ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ)

/-- Definitional unfolding of `ineq1`. -/
lemma ineq1_def (k t n : ℕ) (δ₁ : ℝ) :
    ineq1 k t n δ₁ =
      ((δ₁ / (4 : ℝ) ^ (k - 1)) * Real.sqrt (δ₁ * (n : ℝ)) ≥ 2 * (t : ℝ) ∧
        (δ₁ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ)) := by rfl

/-- Characterization of `ineq1`. -/
@[simp, grind =] lemma ineq1_iff (k t n : ℕ) (δ₁ : ℝ) :
    ineq1 k t n δ₁ ↔
      (δ₁ / (4 : ℝ) ^ (k - 1)) * Real.sqrt (δ₁ * (n : ℝ)) ≥ 2 * (t : ℝ) ∧
        (δ₁ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ) := by rfl

/-- Extremal density-size conditions for the extension hypergraph (`2 ≤ j ≤ k - 1`). -/
def ineqJExt (k t n : ℕ) (j : ℕ) (δj : ℝ) (mj : ℕ) : Prop :=
  (δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (j - 1)) * (mj : ℝ) ≥ 2 * (t : ℝ) ∧
    (δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ)

/-- Definitional unfolding of `ineqJExt`. -/
lemma ineqJExt_def (k t n : ℕ) (j : ℕ) (δj : ℝ) (mj : ℕ) :
    ineqJExt k t n j δj mj =
      ((δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (j - 1)) * (mj : ℝ) ≥ 2 * (t : ℝ) ∧
        (δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ)) := by rfl

/-- Characterization of `ineqJExt`. -/
@[simp, grind =] lemma ineqJExt_iff (k t n : ℕ) (j : ℕ) (δj : ℝ) (mj : ℕ) :
    ineqJExt k t n j δj mj ↔
      (δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (j - 1)) * (mj : ℝ) ≥ 2 * (t : ℝ) ∧
        (δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (n : ℝ) ≥ 2 * (t : ℝ) := by rfl

/-- Upper-bound condition on `δ` ensuring a bounded colouring contains a rainbow `K^k_{t,…,t}`. -/
def ineqBdd (k t : ℕ) (δ : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, δ j ≤ 1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1))

/-- Definitional unfolding of `ineqBdd`. -/
lemma ineqBdd_def (k t : ℕ) (δ : Fin k → ℝ) :
    ineqBdd k t δ =
      (∀ j : Fin k, δ j ≤ 1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1))) := by
  rfl

/-- Characterization of `ineqBdd`. -/
@[simp, grind =] lemma ineqBdd_iff (k t : ℕ) (δ : Fin k → ℝ) :
    ineqBdd k t δ ↔
      ∀ j : Fin k, δ j ≤ 1 / ((2 : ℝ) ^ (3 * k - j.1) * (t : ℝ) ^ (2 * k - j.1 - 1)) := by rfl

/-- Rainbow-extraction bounds for `j < js` with `2 ≤ js ≤ k - 1`. -/
def ineqJRainbow (j js : ℕ) (δj δjs : ℝ) (mjs : ℕ) : Prop :=
  (2 : ℝ) ^ (js + 3) < δjs * (mjs : ℝ) ∧
    δj / δjs < 1 / ((2 : ℝ) ^ (js + 1) * (mjs : ℝ) ^ (2 * js - j))

/-- Definitional unfolding of `ineqJRainbow`. -/
lemma ineqJRainbow_def (j js : ℕ) (δj δjs : ℝ) (mjs : ℕ) :
    ineqJRainbow j js δj δjs mjs =
      ((2 : ℝ) ^ (js + 3) < δjs * (mjs : ℝ) ∧
        δj / δjs < 1 / ((2 : ℝ) ^ (js + 1) * (mjs : ℝ) ^ (2 * js - j))) := by rfl

/-- Characterization of `ineqJRainbow`. -/
@[simp, grind =] lemma ineqJRainbow_iff (j js : ℕ) (δj δjs : ℝ) (mjs : ℕ) :
    ineqJRainbow j js δj δjs mjs ↔
      (2 : ℝ) ^ (js + 3) < δjs * (mjs : ℝ) ∧
        δj / δjs < 1 / ((2 : ℝ) ^ (js + 1) * (mjs : ℝ) ^ (2 * js - j)) := by rfl

/-- Combined validity predicate for a parameter tuple `(k, t, n, δ, m)` satisfying all
hierarchy, range, and extremal/rainbow inequalities. -/
def IsValidParamSystem (k t n : ℕ) (δ : Fin k → ℝ) (m : ℕ → ℕ) : Prop :=
  2 ≤ k ∧ 2 ≤ t ∧ (∀ j : Fin k, 0 < δ j ∧ δ j ≤ 1) ∧
    (∀ j, 2 ≤ j → j < k → m j ≤ n) ∧
    (∀ h0 : 0 < k, ineq0 k t n (δ ⟨0, h0⟩)) ∧
    (∀ h1 : 1 < k, ineq1 k t n (δ ⟨1, h1⟩)) ∧
    (∀ j, 2 ≤ j → ∀ hj : j < k, ineqJExt k t n j (δ ⟨j, hj⟩) (m j)) ∧
    ineqBdd k t δ ∧
    (∀ j js, ∀ hlt : j < js, 2 ≤ js → ∀ hjs : js < k,
      ineqJRainbow j js (δ ⟨j, lt_trans hlt hjs⟩) (δ ⟨js, hjs⟩) (m js))

/-- Definitional unfolding of `IsValidParamSystem`. -/
lemma isValidParamSystem_def (k t n : ℕ) (δ : Fin k → ℝ) (m : ℕ → ℕ) :
    IsValidParamSystem k t n δ m =
      (2 ≤ k ∧ 2 ≤ t ∧ (∀ j : Fin k, 0 < δ j ∧ δ j ≤ 1) ∧
        (∀ j, 2 ≤ j → j < k → m j ≤ n) ∧
        (∀ h0 : 0 < k, ineq0 k t n (δ ⟨0, h0⟩)) ∧
        (∀ h1 : 1 < k, ineq1 k t n (δ ⟨1, h1⟩)) ∧
        (∀ j, 2 ≤ j → ∀ hj : j < k, ineqJExt k t n j (δ ⟨j, hj⟩) (m j)) ∧
        ineqBdd k t δ ∧
        (∀ j js, ∀ hlt : j < js, 2 ≤ js → ∀ hjs : js < k,
          ineqJRainbow j js (δ ⟨j, lt_trans hlt hjs⟩) (δ ⟨js, hjs⟩) (m js))) := by rfl

/-- Characterization of `IsValidParamSystem`. -/
lemma isValidParamSystem_iff (k t n : ℕ) (δ : Fin k → ℝ) (m : ℕ → ℕ) :
    IsValidParamSystem k t n δ m ↔
      2 ≤ k ∧ 2 ≤ t ∧ (∀ j : Fin k, 0 < δ j ∧ δ j ≤ 1) ∧
        (∀ j, 2 ≤ j → j < k → m j ≤ n) ∧
        (∀ h0 : 0 < k, ineq0 k t n (δ ⟨0, h0⟩)) ∧
        (∀ h1 : 1 < k, ineq1 k t n (δ ⟨1, h1⟩)) ∧
        (∀ j, 2 ≤ j → ∀ hj : j < k, ineqJExt k t n j (δ ⟨j, hj⟩) (m j)) ∧
        ineqBdd k t δ ∧
        (∀ j js, ∀ hlt : j < js, 2 ≤ js → ∀ hjs : js < k,
          ineqJRainbow j js (δ ⟨j, lt_trans hlt hjs⟩) (δ ⟨js, hjs⟩) (m js)) := by rfl

namespace IsValidParamSystem

lemma two_le_k {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) : 2 ≤ k := h.1

lemma two_le_t {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) : 2 ≤ t := h.2.1

lemma delta_pos {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) (j : Fin k) : 0 < δ j := (h.2.2.1 j).1

lemma delta_le_one {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) (j : Fin k) : δ j ≤ 1 := (h.2.2.1 j).2

lemma m_le_n {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {j : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) : m j ≤ n :=
  h.2.2.2.1 j hj2 hjk

lemma ineq0 {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) (h0 : 0 < k) :
    Papers.arxiv_2411_16218.ineq0 k t n (δ ⟨0, h0⟩) := h.2.2.2.2.1 h0

lemma ineq1 {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) (h1 : 1 < k) :
    Papers.arxiv_2411_16218.ineq1 k t n (δ ⟨1, h1⟩) := h.2.2.2.2.2.1 h1

lemma ineqJExt {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {j : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) :
    Papers.arxiv_2411_16218.ineqJExt k t n j (δ ⟨j, hjk⟩) (m j) :=
  h.2.2.2.2.2.2.1 j hj2 hjk

lemma ineqBdd {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) : Papers.arxiv_2411_16218.ineqBdd k t δ :=
  h.2.2.2.2.2.2.2.1

lemma ineqJRainbow {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {j js : ℕ} (hlt : j < js) (hjs2 : 2 ≤ js)
    (hjsk : js < k) :
    Papers.arxiv_2411_16218.ineqJRainbow j js (δ ⟨j, lt_trans hlt hjsk⟩) (δ ⟨js, hjsk⟩)
      (m js) :=
  h.2.2.2.2.2.2.2.2 j js hlt hjs2 hjsk

/-- From `ineq0` and `δ₀ ≤ 1` we obtain `2 * t ≤ n`. -/
theorem two_mul_le_n {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) : 2 * t ≤ n := by
  have hk0 : 0 < k := lt_of_lt_of_le (by omega) h.two_le_k
  have h0 := (ineq0_iff _ _ _ _).mp (h.ineq0 hk0)
  have hδ0 : 0 ≤ δ ⟨0, hk0⟩ := (h.delta_pos ⟨0, hk0⟩).le
  have hδ1 : δ ⟨0, hk0⟩ ≤ 1 := h.delta_le_one ⟨0, hk0⟩
  have hq : (δ ⟨0, hk0⟩ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    exact div_le_one_of_le₀ (hδ1.trans (one_le_pow₀ (by norm_num))) (by positivity)
  have hle : (2 * t : ℝ) ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg n)
    linarith
  exact_mod_cast hle

/-- Rainbow-extraction hypotheses needed for the `js`-uniform reduction (`2 ≤ js < k`). -/
theorem rainbow_density_cond {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {js : ℕ} (hjs2 : 2 ≤ js) (hjsk : js < k) :
    (2 : ℝ) ^ (js + 3) / δ ⟨js, hjsk⟩ ≤ (m js : ℝ) ∧
      ∀ j : Fin js, δ ⟨j.1, lt_trans j.2 hjsk⟩ / δ ⟨js, hjsk⟩ <
        1 / ((2 : ℝ) ^ (js + 1) * (m js : ℝ) ^ (2 * js - j.1)) := by
  have hδpos : 0 < δ ⟨js, hjsk⟩ := h.delta_pos ⟨js, hjsk⟩
  refine ⟨?_, fun j ↦ ((ineqJRainbow_iff _ _ _ _ _).mp (h.ineqJRainbow j.2 hjs2 hjsk)).2⟩
  have h0 := ((ineqJRainbow_iff _ _ _ _ _).mp
    (h.ineqJRainbow (by omega : 0 < js) hjs2 hjsk)).1
  exact (div_le_iff₀ hδpos).mpr (by linarith)

end IsValidParamSystem

private lemma pow_le_pow_of_nonneg_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : q ^ b ≤ q ^ a :=
  pow_le_pow_of_le_one hq0 hq1 hab

private lemma mono_pow_mul {q q' x x' c : ℝ} {t a b : ℕ} (ht : 1 ≤ t) (hab : a ≤ b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqq' : q ≤ q') (hx0 : 0 ≤ x) (hxx' : x ≤ x')
    (hc : q ^ (t ^ b) * x ≥ c) : q' ^ (t ^ a) * x' ≥ c := by
  have hexp : t ^ a ≤ t ^ b := Nat.pow_le_pow_right ht hab
  have h1 : q ^ (t ^ b) ≤ q ^ (t ^ a) := pow_le_pow_of_nonneg_le_one hq0 hq1 hexp
  have h2 : q ^ (t ^ a) ≤ q' ^ (t ^ a) := pow_le_pow_left₀ hq0 hqq' _
  have h3 : q ^ (t ^ b) * x ≤ q' ^ (t ^ a) * x' :=
    mul_le_mul (h1.trans h2) hxx' hx0 (pow_nonneg (hq0.trans hqq') _)
  linarith

/-- Derive the unbalanced partite condition for all `i : Fin k` from `ineq0`. -/
theorem ineq0_forall_partite_cond {k t n : ℕ} {δ₀ d : ℝ} {sz : Fin k → ℝ}
    (ht : 1 ≤ t) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) (h0 : ineq0 k t n δ₀)
    (hd : δ₀ ≤ d) (hsz : ∀ i : Fin k, (n : ℝ) ≤ sz i) :
    ∀ i : Fin k, (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) * sz i ≥ 2 * (t : ℝ) := by
  intro i
  refine mono_pow_mul ht (by omega : i.1 ≤ k - 1) (by positivity) ?_ ?_
    (Nat.cast_nonneg n) (hsz i) ((ineq0_iff _ _ _ _).mp h0)
  · exact div_le_one_of_le₀ (hδ₁.trans (one_le_pow₀ (by norm_num))) (by positivity)
  · exact div_le_div_of_nonneg_right hd (by positivity)

/-- Derive the unbalanced partite condition for all `i : Fin k` from `ineq1`. -/
theorem ineq1_forall_partite_cond {k t n : ℕ} {δ₁ d : ℝ} {sz : Fin k → ℝ}
    (ht : 1 ≤ t) (hδ₀ : 0 < δ₁) (hδ₁ : δ₁ ≤ 1) (h1 : ineq1 k t n δ₁)
    (hd : δ₁ ≤ d)
    (hsz0 : ∀ i : Fin k, i.1 = 0 → Real.sqrt (δ₁ * (n : ℝ)) ≤ sz i)
    (hszpos : ∀ i : Fin k, 1 ≤ i.1 → (n : ℝ) ≤ sz i) :
    ∀ i : Fin k, (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) * sz i ≥ 2 * (t : ℝ) := by
  intro i
  rcases (ineq1_iff _ _ _ _).mp h1 with ⟨ha, hb⟩
  by_cases hi0 : i.1 = 0
  · have hpow : (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) = d / (4 : ℝ) ^ (k - 1) := by
      simp [hi0]
    rw [hpow]
    have hq : δ₁ / (4 : ℝ) ^ (k - 1) ≤ d / (4 : ℝ) ^ (k - 1) :=
      div_le_div_of_nonneg_right hd (by positivity)
    have hmul : (δ₁ / (4 : ℝ) ^ (k - 1)) * Real.sqrt (δ₁ * (n : ℝ)) ≤
        (d / (4 : ℝ) ^ (k - 1)) * sz i :=
      mul_le_mul hq (hsz0 i hi0) (Real.sqrt_nonneg _) (div_nonneg (hδ₀.le.trans hd) (by positivity))
    linarith
  · refine mono_pow_mul ht (by omega : i.1 ≤ k - 1) (by positivity) ?_ ?_
      (Nat.cast_nonneg n) (hszpos i (by omega)) hb
    · exact div_le_one_of_le₀ (hδ₁.trans (one_le_pow₀ (by norm_num))) (by positivity)
    · exact div_le_div_of_nonneg_right hd (by positivity)

/-- Derive the unbalanced partite condition for all `i : Fin k` from `ineqJExt`. -/
theorem ineqJExt_forall_partite_cond {k t n js mj : ℕ} {δj d : ℝ} {sz : Fin k → ℝ}
    (ht : 1 ≤ t) (hδ₀ : 0 < δj) (hδ₁ : δj ≤ 1)
    (hj : ineqJExt k t n js δj mj) (hd : δj ^ 2 / 2 ≤ d)
    (hszlt : ∀ i : Fin k, i.1 < js → (mj : ℝ) ≤ sz i)
    (hszge : ∀ i : Fin k, js ≤ i.1 → (n : ℝ) ≤ sz i) :
    ∀ i : Fin k, (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) * sz i ≥ 2 * (t : ℝ) := by
  intro i
  rcases (ineqJExt_iff _ _ _ _ _ _).mp hj with ⟨ha, hb⟩
  have hq0 : 0 ≤ δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1) := by positivity
  have hq1 : δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    have hsq : δj ^ 2 ≤ 1 := by nlinarith
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hqq' : δj ^ 2 / 2 / (4 : ℝ) ^ (k - 1) ≤ d / (4 : ℝ) ^ (k - 1) :=
    div_le_div_of_nonneg_right hd (by positivity)
  by_cases hilt : i.1 < js
  · exact mono_pow_mul ht (by omega : i.1 ≤ js - 1) hq0 hq1 hqq'
      (Nat.cast_nonneg mj) (hszlt i hilt) ha
  · exact mono_pow_mul ht (by omega : i.1 ≤ k - 1) hq0 hq1 hqq'
      (Nat.cast_nonneg n) (hszge i (by omega)) hb

namespace IsValidParamSystem

/-- Extremal condition for `j* = 0` derived from `IsValidParamSystem`. -/
theorem prop21_cond_zero {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {d : ℝ} {sz : Fin k → ℝ}
    (h0 : 0 < k) (hd : δ ⟨0, h0⟩ ≤ d) (hsz : ∀ i : Fin k, (n : ℝ) ≤ sz i) :
    ∀ i : Fin k, (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) * sz i ≥ 2 * (t : ℝ) :=
  ineq0_forall_partite_cond (Nat.le_of_succ_le h.two_le_t) (h.delta_pos ⟨0, h0⟩)
    (h.delta_le_one ⟨0, h0⟩) (h.ineq0 h0) hd hsz

/-- Extremal condition for `j* = 1` derived from `IsValidParamSystem`. -/
theorem prop21_cond_one {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {d : ℝ} {sz : Fin k → ℝ}
    (h1 : 1 < k) (hd : δ ⟨1, h1⟩ ≤ d)
    (hsz0 : ∀ i : Fin k, i.1 = 0 → Real.sqrt (δ ⟨1, h1⟩ * (n : ℝ)) ≤ sz i)
    (hszpos : ∀ i : Fin k, 1 ≤ i.1 → (n : ℝ) ≤ sz i) :
    ∀ i : Fin k, (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) * sz i ≥ 2 * (t : ℝ) :=
  ineq1_forall_partite_cond (Nat.le_of_succ_le h.two_le_t) (h.delta_pos ⟨1, h1⟩)
    (h.delta_le_one ⟨1, h1⟩) (h.ineq1 h1) hd hsz0 hszpos

/-- Extremal condition for `2 ≤ j* < k` derived from `IsValidParamSystem`. -/
theorem prop21_cond_ge_two {k t n : ℕ} {δ : Fin k → ℝ} {m : ℕ → ℕ}
    (h : IsValidParamSystem k t n δ m) {js : ℕ} (hjs2 : 2 ≤ js) (hjsk : js < k)
    {d : ℝ} {sz : Fin k → ℝ} (hd : δ ⟨js, hjsk⟩ ^ 2 / 2 ≤ d)
    (hszlt : ∀ i : Fin k, i.1 < js → (m js : ℝ) ≤ sz i)
    (hszge : ∀ i : Fin k, js ≤ i.1 → (n : ℝ) ≤ sz i) :
    ∀ i : Fin k, (d / (4 : ℝ) ^ (k - 1)) ^ (t ^ i.1) * sz i ≥ 2 * (t : ℝ) :=
  ineqJExt_forall_partite_cond (Nat.le_of_succ_le h.two_le_t) (h.delta_pos ⟨js, hjsk⟩)
    (h.delta_le_one ⟨js, hjsk⟩) (h.ineqJExt hjs2 hjsk) hd hszlt hszge

end IsValidParamSystem

/-! ### 2. Elementary Power Helpers -/

private lemma two_mul_le_two_pow : ∀ t : ℕ, 2 * t ≤ 2 ^ t
  | 0 => by simp
  | 1 => by simp
  | t + 2 => by
      have ih := two_mul_le_two_pow (t + 1)
      rw [pow_succ']
      omega

private lemma two_mul_le_sq {t : ℕ} (ht : 2 ≤ t) : 2 * t ≤ t ^ 2 := by
  nlinarith

private lemma two_mul_lt_two_pow_two_mul_add_one : ∀ k : ℕ, 2 * k < 2 ^ (2 * k + 1)
  | 0 => by norm_num
  | k + 1 => by
      have ih := two_mul_lt_two_pow_two_mul_add_one k
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega

private lemma three_mul_succ_le_two_pow {k : ℕ} (hk : 4 ≤ k) :
    3 * (k + 1) ≤ 2 ^ (2 * k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
      omega

private lemma nat_le_of_div_le {a b c : ℝ} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b :=
  (le_div_iff₀ hb).mpr h

private lemma nat_inv_pow_mul_ge {d e n c : ℕ} (hd : 0 < d) (h : c * d ^ e ≤ n) :
    ((1 : ℝ) / (d : ℝ)) ^ e * (n : ℝ) ≥ (c : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) ^ e := by positivity
  have hcast : (c : ℝ) * (d : ℝ) ^ e ≤ (n : ℝ) := by exact_mod_cast h
  have hrw : ((1 : ℝ) / (d : ℝ)) ^ e * (n : ℝ) = (n : ℝ) / (d : ℝ) ^ e := by
    rw [one_div, inv_pow, inv_mul_eq_div]
  rw [ge_iff_le, hrw, le_div_iff₀ hdR]
  exact hcast

/-! ### 3. Case `k = 2` -/

/-- Density parameters `δ₁ = δ₀ = 1 / (2 ^ 6 * t ^ 3)` for the `k = 2` graph bound. -/
noncomputable def twoDelta (t : ℕ) : Fin 2 → ℝ := fun _ ↦ 1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3)

/-- Definitional unfolding of `twoDelta`. -/
lemma twoDelta_def (t : ℕ) :
    twoDelta t = fun _ ↦ 1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3) := by rfl

/-- Evaluation of `twoDelta`. -/
@[simp, grind =] lemma twoDelta_apply (t : ℕ) (j : Fin 2) :
    twoDelta t j = 1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3) := by rfl

/-- Explicit validity theorem for `k = 2` and any `ε > 0` once `t ≥ 2 ^ 24`,
`2 ^ (9 / ε) ≤ t`, and `t ^ ((3 + ε) * t) ≤ n`. -/
theorem isValidParamSystem_two_of_rpow_le {ε : ℝ} (hε : 0 < ε) {t n : ℕ}
    (ht24 : 2 ^ 24 ≤ t) (ht_eps : (2 : ℝ) ^ (9 / ε) ≤ (t : ℝ))
    (hn : (t : ℝ) ^ ((3 + ε) * (t : ℝ)) ≤ (n : ℝ)) :
    IsValidParamSystem 2 t n (twoDelta t) (fun _ ↦ 0) := by
  have ht2 : 2 ≤ t := le_trans (by norm_num) ht24
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht24R : (2 : ℝ) ^ 24 ≤ (t : ℝ) := by exact_mod_cast ht24
  have htpos : (0 : ℝ) < (t : ℝ) := by linarith
  have hδpos : ∀ j : Fin 2, 0 < twoDelta t j := fun _ ↦ by
    rw [twoDelta_apply]
    positivity
  have hδle1 : ∀ j : Fin 2, twoDelta t j ≤ 1 := fun _ ↦ by
    rw [twoDelta_apply]
    have ht3 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hineq0 : ineq0 2 t n (twoDelta t ⟨0, by omega⟩) := by
    rw [ineq0_iff, twoDelta_apply]
    have hpow2 : (2 * (t : ℝ)) ≤ (2 : ℝ) ^ t := by exact_mod_cast two_mul_le_two_pow t
    have hteps : (2 : ℝ) ^ 9 ≤ (t : ℝ) ^ ε := by
      have h9 := Real.rpow_le_rpow (by positivity) ht_eps hε.le
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hε.ne'] at h9
      simpa using h9
    have hbase : (2 : ℝ) * (t : ℝ) * ((2 : ℝ) ^ 8 * (t : ℝ) ^ 3) ^ t ≤ (n : ℝ) := by
      calc (2 : ℝ) * (t : ℝ) * ((2 : ℝ) ^ 8 * (t : ℝ) ^ 3) ^ t
          ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ 8 * (t : ℝ) ^ 3) ^ t := by gcongr
        _ = ((2 : ℝ) * (2 : ℝ) ^ 8) ^ t * ((t : ℝ) ^ 3) ^ t := by
            rw [mul_pow, mul_pow]
            ring
        _ = ((2 : ℝ) ^ 9) ^ t * ((t : ℝ) ^ (3 * t : ℕ)) := by
            rw [show (2 : ℝ) * (2 : ℝ) ^ 8 = (2 : ℝ) ^ 9 by norm_num, ← pow_mul, ← pow_mul]
        _ ≤ ((t : ℝ) ^ ε) ^ t * (t : ℝ) ^ (3 * t : ℕ) := by gcongr
        _ = (t : ℝ) ^ (ε * (t : ℝ)) * (t : ℝ) ^ ((3 : ℝ) * (t : ℝ)) := by
            rw [← Real.rpow_natCast ((t : ℝ) ^ ε) t, ← Real.rpow_mul htpos.le,
              ← Real.rpow_natCast (t : ℝ) (3 * t), Nat.cast_mul, Nat.cast_ofNat]
        _ = (t : ℝ) ^ ((3 + ε) * (t : ℝ)) := by
            rw [← Real.rpow_add htpos]
            ring_nf
        _ ≤ (n : ℝ) := hn
    simp only [Nat.add_one_sub_one, pow_one]
    have hrw : (1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3) / 4) ^ t * (n : ℝ) =
        (n : ℝ) / ((2 : ℝ) ^ 8 * (t : ℝ) ^ 3) ^ t := by
      have hsub : 1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3) / (4 : ℝ) =
          ((2 : ℝ) ^ 8 * (t : ℝ) ^ 3)⁻¹ := by ring
      rw [hsub, inv_pow, inv_mul_eq_div]
    rw [ge_iff_le, hrw, le_div_iff₀ (by positivity)]
    exact hbase
  have hineq1 : ineq1 2 t n (twoDelta t ⟨1, by omega⟩) := by
    refine (ineq1_iff _ _ _ _).mpr ⟨?_, ?_⟩
    · have h3t : 12 ≤ 3 * t := by omega
      have h3tR : (12 : ℝ) ≤ (3 + ε) * (t : ℝ) := by
        have : (12 : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast h3t
        nlinarith
      have hn_lb : (2 : ℝ) ^ 24 * (t : ℝ) ^ 11 ≤ (n : ℝ) := by
        calc (2 : ℝ) ^ 24 * (t : ℝ) ^ 11 ≤ (t : ℝ) * (t : ℝ) ^ 11 := by gcongr
          _ = (t : ℝ) ^ (12 : ℝ) := by
              rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              ring
          _ ≤ (t : ℝ) ^ ((3 + ε) * (t : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) h3tR
          _ ≤ (n : ℝ) := hn
      have hsq : (2 * (t : ℝ)) ^ 2 ≤
          ((twoDelta t ⟨1, by omega⟩ / (4 : ℝ) ^ (2 - 1)) ^ 2 *
            (twoDelta t ⟨1, by omega⟩ * (n : ℝ))) := by
        rw [twoDelta_apply]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ 22 * (t : ℝ) ^ 9 := by positivity
        have hlhs : (2 * (t : ℝ)) ^ 2 =
            (2 ^ 24 * (t : ℝ) ^ 11) / ((2 : ℝ) ^ 22 * (t : ℝ) ^ 9) := by
          field_simp
        have hrhs : (1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3) / (4 : ℝ) ^ (2 - 1)) ^ 2 *
            (1 / ((2 : ℝ) ^ 6 * (t : ℝ) ^ 3) * (n : ℝ)) =
            (n : ℝ) / ((2 : ℝ) ^ 22 * (t : ℝ) ^ 9) := by
          norm_num
          ring
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right hn_lb hpos.le
      have hsqrt := Real.le_sqrt_of_sq_le hsq
      have hrw : Real.sqrt ((twoDelta t ⟨1, by omega⟩ / (4 : ℝ) ^ (2 - 1)) ^ 2 *
          (twoDelta t ⟨1, by omega⟩ * (n : ℝ))) =
          (twoDelta t ⟨1, by omega⟩ / (4 : ℝ) ^ (2 - 1)) *
            Real.sqrt (twoDelta t ⟨1, by omega⟩ * (n : ℝ)) := by
        have hpos1 := hδpos ⟨1, by omega⟩
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      linarith
    · exact (ineq0_iff _ _ _ _).mp hineq0
  have hbdd : ineqBdd 2 t (twoDelta t) := by
    intro j
    rw [twoDelta_apply]
    fin_cases j
    · norm_num
    · refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
      norm_num
      nlinarith [sq_nonneg (t : ℝ)]
  refine ⟨le_refl 2, ht2, fun j ↦ ⟨hδpos j, hδle1 j⟩, fun j hj2 hj ↦ by omega,
    fun _ ↦ hineq0, fun _ ↦ hineq1, fun j hj2 hj ↦ by omega, hbdd,
    fun j js hlt hjs2 hjs ↦ by omega⟩

/-- For every `ε > 0`, `twoDelta` satisfies all `k = 2` parameter inequalities once
`(t : ℝ) ^ ((3 + ε) * t) ≤ n` and `t` is sufficiently large. -/
theorem exists_threshold_two_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t ≥ T, ∀ n : ℕ, (t : ℝ) ^ ((3 + ε) * (t : ℝ)) ≤ (n : ℝ) →
      IsValidParamSystem 2 t n (twoDelta t) (fun _ ↦ 0) := by
  refine ⟨max (2 ^ 24) (Nat.ceil ((2 : ℝ) ^ (9 / ε)) + 2), le_trans (by norm_num) (le_max_left _ _),
    fun t ht n hn ↦ ?_⟩
  have ht24 : 2 ^ 24 ≤ t := le_trans (le_max_left _ _) ht
  have ht_ceil : Nat.ceil ((2 : ℝ) ^ (9 / ε)) ≤ t :=
    le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) ht)
  have ht_eps : (2 : ℝ) ^ (9 / ε) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ht_ceil)
  exact isValidParamSystem_two_of_rpow_le hε ht24 ht_eps hn

/-- Explicit `k = 2` parameter validity for `n = t ^ (4 * t)` and all `t ≥ 2 ^ 24`. -/
theorem two_pow_four_mul {t : ℕ} (ht : 2 ^ 24 ≤ t) :
    IsValidParamSystem 2 t (t ^ (4 * t)) (twoDelta t) (fun _ ↦ 0) := by
  have ht_eps : (2 : ℝ) ^ ((9 : ℝ) / 1) ≤ (t : ℝ) := by
    have : (2 : ℕ) ^ 9 ≤ t := le_trans (by norm_num) ht
    have hR : (2 : ℝ) ^ 9 ≤ (t : ℝ) := by exact_mod_cast this
    simpa [div_one] using hR
  have hn : (t : ℝ) ^ ((3 + (1 : ℝ)) * (t : ℝ)) ≤ ((t ^ (4 * t) : ℕ) : ℝ) := by
    have heq : (3 + (1 : ℝ)) * (t : ℝ) = ((4 * t : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq, Real.rpow_natCast]
    push_cast
    exact le_rfl
  exact isValidParamSystem_two_of_rpow_le zero_lt_one ht ht_eps hn

/-! ### 4. Case `k = 3` -/

/-- Density parameters `δ₀ = δ₁ = 1 / (2 ^ 10 * t ^ (29 * t))` and
`δ₂ = 1 / (2 ^ 7 * t ^ 3)` for the `k = 3` 3-graph bound. -/
noncomputable def threeDelta (t : ℕ) : Fin 3 → ℝ :=
  ![1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)),
    1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)),
    1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3)]

/-- Definitional unfolding of `threeDelta`. -/
lemma threeDelta_def (t : ℕ) :
    threeDelta t =
      ![1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)),
        1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)),
        1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3)] := by rfl

/-- Evaluation of `threeDelta` at index `0`. -/
@[simp, grind =] lemma threeDelta_zero (t : ℕ) :
    threeDelta t 0 = 1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)) := by rfl

/-- Evaluation of `threeDelta` at index `1`. -/
@[simp, grind =] lemma threeDelta_one (t : ℕ) :
    threeDelta t 1 = 1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)) := by rfl

/-- Evaluation of `threeDelta` at index `2`. -/
@[simp, grind =] lemma threeDelta_two (t : ℕ) :
    threeDelta t 2 = 1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3) := by rfl

/-- Intermediate part size `m₂ = t ^ (7 * t)` for the `k = 3` 3-graph bound. -/
def threeM2 (t : ℕ) : ℕ := t ^ (7 * t)

/-- Definitional unfolding of `threeM2`. -/
lemma threeM2_def (t : ℕ) : threeM2 t = t ^ (7 * t) := by rfl

/-- Evaluation of `threeM2`. -/
@[simp, grind =] lemma threeM2_apply (t : ℕ) : threeM2 t = t ^ (7 * t) := by rfl

/-- Ambient part size `n = t ^ (30 * t ^ 3)` for the `k = 3` 3-graph bound. -/
def threeN (t : ℕ) : ℕ := t ^ (30 * t ^ 3)

/-- Definitional unfolding of `threeN`. -/
lemma threeN_def (t : ℕ) : threeN t = t ^ (30 * t ^ 3) := by rfl

/-- Evaluation of `threeN`. -/
@[simp, grind =] lemma threeN_apply (t : ℕ) : threeN t = t ^ (30 * t ^ 3) := by rfl

/-- All `k = 3` inequalities hold with the exact constants `(threeDelta, threeM2, threeN)`
for every `t ≥ 2 ^ 20`. -/
theorem isValidParamSystem_three {t : ℕ} (ht : 2 ^ 20 ≤ t) :
    IsValidParamSystem 3 t (threeN t) (threeDelta t) (fun _ ↦ threeM2 t) := by
  have ht2 : 2 ≤ t := le_trans (by norm_num) ht
  have htpos : 0 < t := by omega
  have ht1 : 1 ≤ t := by omega
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht14 : 2 ^ 14 ≤ t := le_trans (by norm_num) ht
  have ht19 : 2 ^ 19 ≤ t := le_trans (by norm_num) ht
  have hδpos : ∀ j : Fin 3, 0 < threeDelta t j := fun j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, threeDelta_zero]
      positivity
    · simp only [Fin.isValue, Fin.mk_one, threeDelta_one]
      positivity
    · simp only [Fin.reduceFinMk, threeDelta_two]
      positivity
  have hδle1 : ∀ j : Fin 3, threeDelta t j ≤ 1 := fun j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, threeDelta_zero]
      exact div_le_one_of_le₀ (by
        have : (1 : ℝ) ≤ (t : ℝ) ^ (29 * t) := one_le_pow₀ (by linarith)
        nlinarith) (by positivity)
    · simp only [Fin.isValue, Fin.mk_one, threeDelta_one]
      exact div_le_one_of_le₀ (by
        have : (1 : ℝ) ≤ (t : ℝ) ^ (29 * t) := one_le_pow₀ (by linarith)
        nlinarith) (by positivity)
    · simp only [Fin.reduceFinMk, threeDelta_two]
      exact div_le_one_of_le₀ (by
        have : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith) (by positivity)
  have hm_le_n : threeM2 t ≤ threeN t := by
    rw [threeM2_apply, threeN_apply]
    refine Nat.pow_le_pow_right ht1 ?_
    have : t ≤ t ^ 3 := Nat.le_self_pow (by omega) t
    omega
  have hineq0 : ineq0 3 t (threeN t) (threeDelta t ⟨0, by omega⟩) := by
    rw [ineq0_iff, show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, threeDelta_zero, threeN_apply]
    have hnat : 2 * t * (2 ^ 14 * t ^ (29 * t)) ^ (t ^ 2) ≤ t ^ (30 * t ^ 3) := by
      have h2t : 2 * t ≤ t ^ (t ^ 2) :=
        (two_mul_le_sq ht2).trans (Nat.pow_le_pow_right ht1 (by nlinarith : 2 ≤ t ^ 2))
      have h2_14 : (2 ^ 14) ^ (t ^ 2) ≤ t ^ (t ^ 2) := Nat.pow_le_pow_left ht14 _
      have hexp : 2 * t ^ 2 + 29 * t ^ 3 ≤ 30 * t ^ 3 := by
        have : 2 * t ^ 2 ≤ t ^ 3 := by
          calc 2 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ ht2
            _ = t ^ 3 := by ring
        omega
      calc 2 * t * (2 ^ 14 * t ^ (29 * t)) ^ (t ^ 2)
          = (2 * t) * (2 ^ 14) ^ (t ^ 2) * t ^ (29 * t ^ 3) := by
            rw [mul_pow, ← pow_mul]
            ring
        _ ≤ t ^ (t ^ 2) * t ^ (t ^ 2) * t ^ (29 * t ^ 3) := by gcongr
        _ = t ^ (2 * t ^ 2 + 29 * t ^ 3) := by ring
        _ ≤ t ^ (30 * t ^ 3) := Nat.pow_le_pow_right ht1 hexp
    have hrw : (1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)) / (4 : ℝ) ^ (3 - 1)) ^ (t ^ (3 - 1)) *
        ((t ^ (30 * t ^ 3) : ℕ) : ℝ) =
        ((1 : ℝ) / ((2 ^ 14 * t ^ (29 * t) : ℕ) : ℝ)) ^ (t ^ 2) *
          ((t ^ (30 * t ^ 3) : ℕ) : ℝ) := by
      push_cast
      norm_num
      ring
    rw [hrw]
    simpa using nat_inv_pow_mul_ge (by positivity) hnat
  have hineq1 : ineq1 3 t (threeN t) (threeDelta t ⟨1, by omega⟩) := by
    refine (ineq1_iff _ _ _ _).mpr ⟨?_, ?_⟩
    · have hnat : 4 * t ^ 2 * (2 ^ 38 * t ^ (87 * t)) ≤ t ^ (30 * t ^ 3) := by
        have h40 : 2 ^ 40 ≤ t ^ 2 := by
          calc 2 ^ 40 = (2 ^ 20) ^ 2 := by norm_num
            _ ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
        have hexp : 87 * t + 4 ≤ 30 * t ^ 3 := by
          have hsq : 91 ≤ t ^ 2 := by
            have := Nat.pow_le_pow_left ht 2
            omega
          nlinarith
        calc 4 * t ^ 2 * (2 ^ 38 * t ^ (87 * t))
            = 2 ^ 40 * t ^ (87 * t + 2) := by ring
          _ ≤ t ^ 2 * t ^ (87 * t + 2) := by gcongr
          _ = t ^ (87 * t + 4) := by ring
          _ ≤ t ^ (30 * t ^ 3) := Nat.pow_le_pow_right ht1 hexp
      have hsq : (2 * (t : ℝ)) ^ 2 ≤
          ((threeDelta t ⟨1, by omega⟩ / (4 : ℝ) ^ (3 - 1)) ^ 2 *
            (threeDelta t ⟨1, by omega⟩ * (threeN t : ℝ))) := by
        rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, threeDelta_one, threeN_apply]
        have hrw : (1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)) / (4 : ℝ) ^ (3 - 1)) ^ 2 *
            (1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)) * ((t ^ (30 * t ^ 3) : ℕ) : ℝ)) =
            ((t ^ (30 * t ^ 3) : ℕ) : ℝ) / ((2 : ℝ) ^ 38 * (t : ℝ) ^ (87 * t)) := by
          push_cast
          norm_num
          ring
        rw [hrw, le_div_iff₀ (by positivity)]
        have hcast : (4 * (t : ℝ) ^ 2) * ((2 : ℝ) ^ 38 * (t : ℝ) ^ (87 * t)) ≤
            ((t ^ (30 * t ^ 3) : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hsqrt := Real.le_sqrt_of_sq_le hsq
      have hrw : Real.sqrt ((threeDelta t ⟨1, by omega⟩ / (4 : ℝ) ^ (3 - 1)) ^ 2 *
          (threeDelta t ⟨1, by omega⟩ * (threeN t : ℝ))) =
          (threeDelta t ⟨1, by omega⟩ / (4 : ℝ) ^ (3 - 1)) *
            Real.sqrt (threeDelta t ⟨1, by omega⟩ * (threeN t : ℝ)) := by
        have hpos1 := hδpos ⟨1, by omega⟩
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      linarith
    · exact (ineq0_iff _ _ _ _).mp hineq0
  have hineq2 : ineqJExt 3 t (threeN t) 2 (threeDelta t ⟨2, by omega⟩) (threeM2 t) := by
    refine (ineqJExt_iff _ _ _ _ _ _).mpr ⟨?_, ?_⟩
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, threeDelta_two, threeM2_apply]
      have hnat : 2 * t * (2 ^ 19 * t ^ 6) ^ t ≤ t ^ (7 * t) := by
        have h2t : 2 * t ≤ 2 ^ t := two_mul_le_two_pow t
        have h20 : (2 ^ 20) ^ t ≤ t ^ t := Nat.pow_le_pow_left ht t
        calc 2 * t * (2 ^ 19 * t ^ 6) ^ t
            ≤ 2 ^ t * (2 ^ 19 * t ^ 6) ^ t := by gcongr
          _ = (2 * 2 ^ 19) ^ t * (t ^ 6) ^ t := by
              rw [mul_pow, mul_pow]
              ring
          _ = (2 ^ 20) ^ t * t ^ (6 * t) := by
              rw [show 2 * 2 ^ 19 = 2 ^ 20 by norm_num, ← pow_mul, ← pow_mul]
          _ ≤ t ^ t * t ^ (6 * t) := by gcongr
          _ = t ^ (7 * t) := by ring
      have hrw : ((1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3)) ^ 2 / 2 / (4 : ℝ) ^ (3 - 1)) ^ (t ^ (2 - 1)) *
          ((t ^ (7 * t) : ℕ) : ℝ) =
          ((1 : ℝ) / ((2 ^ 19 * t ^ 6 : ℕ) : ℝ)) ^ t * ((t ^ (7 * t) : ℕ) : ℝ) := by
        push_cast
        norm_num
        ring
      rw [hrw]
      simpa using nat_inv_pow_mul_ge (by positivity) hnat
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, threeDelta_two, threeN_apply]
      have hnat : 2 * t * (2 ^ 19 * t ^ 6) ^ (t ^ 2) ≤ t ^ (30 * t ^ 3) := by
        have h2t : 2 * t ≤ t ^ (t ^ 2) :=
          (two_mul_le_sq ht2).trans (Nat.pow_le_pow_right ht1 (by nlinarith : 2 ≤ t ^ 2))
        have h19 : (2 ^ 19) ^ (t ^ 2) ≤ t ^ (t ^ 2) := Nat.pow_le_pow_left ht19 _
        have hexp : 8 * t ^ 2 ≤ 30 * t ^ 3 := by
          have : t ^ 2 ≤ t ^ 3 := by
            calc t ^ 2 ≤ t * t ^ 2 := Nat.le_mul_of_pos_left _ htpos
              _ = t ^ 3 := by ring
          omega
        calc 2 * t * (2 ^ 19 * t ^ 6) ^ (t ^ 2)
            = (2 * t) * (2 ^ 19) ^ (t ^ 2) * t ^ (6 * t ^ 2) := by
              rw [mul_pow, ← pow_mul]
              ring
          _ ≤ t ^ (t ^ 2) * t ^ (t ^ 2) * t ^ (6 * t ^ 2) := by gcongr
          _ = t ^ (8 * t ^ 2) := by ring
          _ ≤ t ^ (30 * t ^ 3) := Nat.pow_le_pow_right ht1 hexp
      have hrw : ((1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3)) ^ 2 / 2 / (4 : ℝ) ^ (3 - 1)) ^ (t ^ (3 - 1)) *
          ((t ^ (30 * t ^ 3) : ℕ) : ℝ) =
          ((1 : ℝ) / ((2 ^ 19 * t ^ 6 : ℕ) : ℝ)) ^ (t ^ 2) * ((t ^ (30 * t ^ 3) : ℕ) : ℝ) := by
        push_cast
        norm_num
        ring
      rw [hrw]
      simpa using nat_inv_pow_mul_ge (by positivity) hnat
  have hbdd : ineqBdd 3 t (threeDelta t) := by
    intro j
    have ht1R : (1 : ℝ) ≤ (t : ℝ) := by linarith
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, threeDelta_zero, Nat.reduceMul, Nat.sub_zero,
        Nat.reduceSub]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ ht1R (by omega))
        (by positivity) (by positivity)
    · simp only [Fin.isValue, Fin.mk_one, threeDelta_one, Nat.reduceMul, Nat.reduceSub]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ ht1R (by omega))
        (by positivity) (by positivity)
    · simp only [Fin.reduceFinMk, threeDelta_two, Nat.reduceMul, Nat.reduceSub]
      exact le_rfl
  have hrain : ∀ j js, ∀ hlt : j < js, 2 ≤ js → ∀ hjs : js < 3,
      ineqJRainbow j js (threeDelta t ⟨j, lt_trans hlt hjs⟩) (threeDelta t ⟨js, hjs⟩)
        (threeM2 t) := by
    intro j js hlt hjs2 hjs
    have hjs_eq : js = 2 := by omega
    subst hjs_eq
    have hj_cases : j = 0 ∨ j = 1 := by omega
    refine (ineqJRainbow_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, threeDelta_two, threeM2_apply]
      have hnat : 2 ^ 12 * t ^ 3 < t ^ (7 * t) := by
        have h12 : 2 ^ 12 < t := lt_of_lt_of_le (by norm_num) ht
        calc 2 ^ 12 * t ^ 3 < t * t ^ 3 := Nat.mul_lt_mul_of_pos_right h12 (by positivity)
          _ = t ^ 4 := by ring
          _ ≤ t ^ (7 * t) := Nat.pow_le_pow_right ht1 (by omega)
      have hcast : ((2 : ℝ) ^ 12 * (t : ℝ) ^ 3) < ((t ^ (7 * t) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hrw : (1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3)) * ((t ^ (7 * t) : ℕ) : ℝ) =
          ((t ^ (7 * t) : ℕ) : ℝ) / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3) := by ring
      rw [hrw, lt_div_iff₀ (by positivity)]
      have h212 : (2 : ℝ) ^ (2 + 3) * ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3) = (2 : ℝ) ^ 12 * (t : ℝ) ^ 3 := by
        ring
      linarith
    · have hδj_eq : threeDelta t ⟨j, lt_trans hlt hjs⟩ =
          1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t)) := by
        rcases hj_cases with rfl | rfl
        · rfl
        · rfl
      rw [hδj_eq, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, threeDelta_two, threeM2_apply]
      have hexp : 3 + (4 - j) * (7 * t) < 29 * t := by
        rcases hj_cases with rfl | rfl
        · omega
        · omega
      have hnat : t ^ 3 * (t ^ (7 * t)) ^ (4 - j) < t ^ (29 * t) := by
        have hpow : t ^ 3 * (t ^ (7 * t)) ^ (4 - j) = t ^ (3 + (4 - j) * (7 * t)) := by
          rw [← pow_mul, ← pow_add, mul_comm (7 * t)]
        rw [hpow]
        exact Nat.pow_lt_pow_right (by omega) hexp
      have hcast : (t : ℝ) ^ 3 * ((t ^ (7 * t) : ℕ) : ℝ) ^ (4 - j) <
          (t : ℝ) ^ (29 * t) := by exact_mod_cast hnat
      have hlhs : (1 / ((2 : ℝ) ^ 10 * (t : ℝ) ^ (29 * t))) /
          (1 / ((2 : ℝ) ^ 7 * (t : ℝ) ^ 3)) =
          (t : ℝ) ^ 3 / ((2 : ℝ) ^ 3 * (t : ℝ) ^ (29 * t)) := by
        field_simp
      rw [hlhs, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hmul : (t : ℝ) ^ 3 * ((2 : ℝ) ^ (2 + 1) * ((t ^ (7 * t) : ℕ) : ℝ) ^ (2 * 2 - j)) =
          (2 : ℝ) ^ 3 * ((t : ℝ) ^ 3 * ((t ^ (7 * t) : ℕ) : ℝ) ^ (4 - j)) := by
        ring_nf
      nlinarith
  refine ⟨by norm_num, ht2, fun j ↦ ⟨hδpos j, hδle1 j⟩, ?_, fun _ ↦ hineq0, fun _ ↦ hineq1,
    ?_, hbdd, hrain⟩
  · intro j hj2 hj3
    rw [show j = 2 by omega]
    exact hm_le_n
  · intro j hj2 hj3
    have hjeq : j = 2 := by omega
    have hfin : (⟨j, hj3⟩ : Fin 3) = ⟨2, by omega⟩ := Fin.ext hjeq
    rw [hfin]
    clear hfin hj2 hj3
    subst hjeq
    exact hineq2

/-! ### 5. General Case `k ≥ 4` -/

/-- Auxiliary constant `c = 1 / 2 ^ (2 * k + 1)` for `k ≥ 4`. -/
noncomputable def genC (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (2 * k + 1)

/-- Definitional unfolding of `genC`. -/
lemma genC_def (k : ℕ) : genC k = 1 / (2 : ℝ) ^ (2 * k + 1) := by rfl

lemma genC_pos (k : ℕ) : 0 < genC k := by
  rw [genC_def]
  positivity

lemma genC_le_one (k : ℕ) : genC k ≤ 1 := by
  rw [genC_def]
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

/-- Boundedness threshold `δ_j` for `k ≥ 4` and `j : Fin k`. -/
noncomputable def genDelta (k t : ℕ) (j : Fin k) : ℝ :=
  (genC k / (t : ℝ) ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - max j.1 1))

/-- Definitional unfolding of `genDelta`. -/
lemma genDelta_def (k t : ℕ) (j : Fin k) :
    genDelta k t j = (genC k / (t : ℝ) ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - max j.1 1)) := by rfl

/-- Evaluation of `genDelta`. -/
@[simp, grind =] lemma genDelta_apply (k t : ℕ) (j : Fin k) :
    genDelta k t j = (genC k / (t : ℝ) ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - max j.1 1)) := by rfl

/-- Intermediate part size `m_j` for `k ≥ 4` and `2 ≤ j < k`. -/
def genM (k t j : ℕ) : ℕ :=
  (2 ^ (2 * k + 1) * t ^ k) ^ ((2 * k) ^ (k - 1 - j) * t ^ (k * (k - j)))

/-- Definitional unfolding of `genM`. -/
lemma genM_def (k t j : ℕ) :
    genM k t j = (2 ^ (2 * k + 1) * t ^ k) ^ ((2 * k) ^ (k - 1 - j) * t ^ (k * (k - j))) := by
  rfl

/-- Evaluation of `genM`. -/
@[simp, grind =] lemma genM_apply (k t j : ℕ) :
    genM k t j = (2 ^ (2 * k + 1) * t ^ k) ^ ((2 * k) ^ (k - 1 - j) * t ^ (k * (k - j))) := by
  rfl

/-- Ambient part size `n = t ^ (t ^ (k ^ 2))` for `k ≥ 4`. -/
def genN (k t : ℕ) : ℕ := t ^ (t ^ (k ^ 2))

/-- Definitional unfolding of `genN`. -/
lemma genN_def (k t : ℕ) : genN k t = t ^ (t ^ (k ^ 2)) := by rfl

/-- Evaluation of `genN`. -/
@[simp, grind =] lemma genN_apply (k t : ℕ) : genN k t = t ^ (t ^ (k ^ 2)) := by rfl

lemma genDelta_pos {k t : ℕ} (ht : 1 ≤ t) (j : Fin k) : 0 < genDelta k t j := by
  rw [genDelta_apply]
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hc := genC_pos k
  positivity

lemma genDelta_le_one {k t : ℕ} (ht : 1 ≤ t) (j : Fin k) : genDelta k t j ≤ 1 := by
  have hc := genC_pos k
  rw [genDelta_apply]
  refine pow_le_one₀ (by positivity) ?_
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast ht)
  exact div_le_one_of_le₀ ((genC_le_one k).trans ht1) (by positivity)

/-- `genDelta` satisfies `δ₀ = δ₁`. -/
theorem genDelta_zero_eq_one {k t : ℕ} (hk : 2 ≤ k) :
    genDelta k t ⟨0, by omega⟩ = genDelta k t ⟨1, by omega⟩ := by
  simp [genDelta_apply]

/-- Closed-form identity `(genM k t j : ℝ) = (1 / genDelta k t ⟨j, hj⟩) ^ (t ^ k)` for
`2 ≤ j < k`. -/
theorem genM_cast_eq_inv_genDelta_pow {k t j : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) (ht : 1 ≤ t) :
    (genM k t j : ℝ) = (1 / genDelta k t ⟨j, hjk⟩) ^ (t ^ k) := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmax : max j 1 = j := Nat.max_eq_left (by omega)
  have hexp : k * (k - 1 - j) + k = k * (k - j) := by
    have : k - 1 - j + 1 = k - j := by omega
    calc k * (k - 1 - j) + k = k * (k - 1 - j + 1) := by ring
      _ = k * (k - j) := by rw [this]
  have hrw : (1 / genDelta k t ⟨j, hjk⟩) ^ (t ^ k) =
      ((2 : ℝ) ^ (2 * k + 1) * (t : ℝ) ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - j) * t ^ k) := by
    rw [genDelta_apply, hmax, genC_def]
    have hinv :
        1 / ((1 / (2 : ℝ) ^ (2 * k + 1) / (t : ℝ) ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - j))) =
        ((2 : ℝ) ^ (2 * k + 1) * (t : ℝ) ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - j)) := by
      rw [one_div, ← inv_pow]
      congr 1
      field_simp
    rw [hinv, ← pow_mul]
  rw [hrw, genM_apply]
  push_cast
  congr 1
  calc (2 * k) ^ (k - 1 - j) * t ^ (k * (k - j))
      = (2 * k) ^ (k - 1 - j) * (t ^ k) ^ (k - 1 - j) * t ^ k := by
        rw [← pow_mul, mul_assoc, ← pow_add, hexp]
    _ = (2 * k * t ^ k) ^ (k - 1 - j) * t ^ k := by rw [← mul_pow]

/-- Recurrence `δ_{j-1} = δ_j ^ (2 * k * t ^ k)` for `2 ≤ j < k`. -/
theorem genDelta_pred_eq {k t j : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) :
    genDelta k t ⟨j - 1, by omega⟩ = (genDelta k t ⟨j, hjk⟩) ^ (2 * k * t ^ k) := by
  have h1 : max (j - 1) 1 = j - 1 := Nat.max_eq_left (by omega)
  have h2 : max j 1 = j := Nat.max_eq_left (by omega)
  have hsub : k - 1 - (j - 1) = (k - 1 - j) + 1 := by omega
  rw [genDelta_apply, genDelta_apply, h1, h2, hsub, pow_succ, ← pow_mul]

private lemma genDelta_mono {k t : ℕ} (ht : 1 ≤ t) {i j : Fin k} (hij : i.1 ≤ j.1) :
    genDelta k t i ≤ genDelta k t j := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast ht)
  have hc := genC_pos k
  have hq0 : 0 ≤ genC k / (t : ℝ) ^ k := by positivity
  have hq1 : genC k / (t : ℝ) ^ k ≤ 1 :=
    div_le_one_of_le₀ ((genC_le_one k).trans ht1) (by positivity)
  have hexp : k - 1 - max j.1 1 ≤ k - 1 - max i.1 1 := by omega
  have hpow : (2 * k * t ^ k) ^ (k - 1 - max j.1 1) ≤ (2 * k * t ^ k) ^ (k - 1 - max i.1 1) := by
    by_cases hk : k = 0
    · omega
    · exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.pow_pos ht)) hexp
  exact pow_le_pow_of_nonneg_le_one hq0 hq1 hpow

/-- Explicit validity theorem for general `k ≥ 4` and all `t ≥ 2 ^ (2 * k + 1)`. -/
theorem isValidParamSystem_general {k t : ℕ} (hk : 4 ≤ k) (ht : 2 ^ (2 * k + 1) ≤ t) :
    IsValidParamSystem k t (genN k t) (genDelta k t) (genM k t) := by
  have h2k_lt : 2 * k < t := lt_of_lt_of_le (two_mul_lt_two_pow_two_mul_add_one k) ht
  have h3k_le : 3 * (k + 1) ≤ t := le_trans (three_mul_succ_le_two_pow hk) ht
  have ht512 : 512 ≤ t := le_trans
    (le_trans (by norm_num : 512 ≤ 2 ^ 9)
      (Nat.pow_le_pow_right (by norm_num) (by omega : 9 ≤ 2 * k + 1))) ht
  have ht2 : 2 ≤ t := le_trans (by norm_num) ht512
  have ht1 : 1 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht2R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hbase_le : 2 ^ (2 * k + 1) * t ^ k ≤ t ^ (k + 1) := by
    calc 2 ^ (2 * k + 1) * t ^ k ≤ t * t ^ k := Nat.mul_le_mul_right _ ht
      _ = t ^ (k + 1) := by ring
  let invD (j : Fin k) : ℕ := (2 ^ (2 * k + 1) * t ^ k) ^ ((2 * k * t ^ k) ^ (k - 1 - max j.1 1))
  have hinvD_cast : ∀ j : Fin k, (invD j : ℝ) = 1 / genDelta k t j := fun j ↦ by
    simp only [invD, genDelta_apply, genC_def]
    push_cast
    rw [one_div, ← inv_pow]
    congr 1
    field_simp
  have hinvD_pos : ∀ j : Fin k, 0 < invD j := fun j ↦ by positivity
  have hinvD_ge_base : ∀ j : Fin k, 2 ^ (2 * k + 1) * t ^ k ≤ invD j := fun j ↦
    Nat.le_self_pow (Nat.pow_pos (by positivity)).ne' _
  have hinvD_ge_zero : ∀ j : Fin k, invD j ≤ invD ⟨0, by omega⟩ := fun j ↦
    Nat.pow_le_pow_right (by positivity)
      (Nat.pow_le_pow_right (by positivity) (Nat.sub_le_sub_left (le_max_right j.1 1) (k - 1)))
  have hinvD0_ub : invD ⟨0, by omega⟩ ≤ t ^ ((k + 1) * t ^ (k ^ 2 - k - 2)) := by
    have hE0 : (2 * k * t ^ k) ^ (k - 1 - max 0 1) ≤ t ^ (k ^ 2 - k - 2) := by
      have hmax0 : max 0 1 = 1 := by norm_num
      have hsub : k - 1 - 1 = k - 2 := by omega
      have hmul : (k + 1) * (k - 2) = k ^ 2 - k - 2 := by
        have hplus : (k + 1) * (k - 2) + k + 2 = k ^ 2 := by
          zify [show 2 ≤ k by omega]
          ring
        omega
      rw [hmax0, hsub]
      calc (2 * k * t ^ k) ^ (k - 2) ≤ (t * t ^ k) ^ (k - 2) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2k_lt.le) _
        _ = (t ^ (k + 1)) ^ (k - 2) := by ring_nf
        _ = t ^ ((k + 1) * (k - 2)) := by rw [← pow_mul]
        _ = t ^ (k ^ 2 - k - 2) := by rw [hmul]
    calc invD ⟨0, by omega⟩
        ≤ (t ^ (k + 1)) ^ ((2 * k * t ^ k) ^ (k - 1 - max 0 1)) :=
          Nat.pow_le_pow_left hbase_le _
      _ = t ^ ((k + 1) * (2 * k * t ^ k) ^ (k - 1 - max 0 1)) := by rw [← pow_mul]
      _ ≤ t ^ ((k + 1) * t ^ (k ^ 2 - k - 2)) :=
          Nat.pow_le_pow_right ht1 (Nat.mul_le_mul_left _ hE0)
  have hmain_nat : t ^ 3 * (invD ⟨0, by omega⟩) ^ (3 * t ^ (k - 1)) ≤ genN k t := by
    have hexp1 : (k + 1) * t ^ (k ^ 2 - k - 2) * (3 * t ^ (k - 1)) ≤ t ^ (k ^ 2 - 2) := by
      have hadd : k ^ 2 - k - 2 + (k - 1) = k ^ 2 - 3 := by
        have : 3 ≤ k ^ 2 := by nlinarith
        have : k + 2 ≤ k ^ 2 := by nlinarith
        omega
      calc (k + 1) * t ^ (k ^ 2 - k - 2) * (3 * t ^ (k - 1))
          = 3 * (k + 1) * (t ^ (k ^ 2 - k - 2) * t ^ (k - 1)) := by ring
        _ = 3 * (k + 1) * t ^ (k ^ 2 - 3) := by rw [← pow_add, hadd]
        _ ≤ t * t ^ (k ^ 2 - 3) := Nat.mul_le_mul_right _ h3k_le
        _ = t ^ (k ^ 2 - 2) := by
            have : k ^ 2 - 2 = k ^ 2 - 3 + 1 := by
              have : 3 ≤ k ^ 2 := by nlinarith
              omega
            rw [this, pow_succ' t]
    have hexp2 : 3 + t ^ (k ^ 2 - 2) ≤ t ^ (k ^ 2) := by
      have h16 : 16 ≤ k ^ 2 := by nlinarith
      have h3 : 3 ≤ t ^ (k ^ 2 - 2) := le_trans (by omega)
        (Nat.le_self_pow (by omega) t)
      have h2 : 2 ≤ t ^ 2 := by nlinarith
      calc 3 + t ^ (k ^ 2 - 2) ≤ t ^ (k ^ 2 - 2) + t ^ (k ^ 2 - 2) := by omega
        _ = 2 * t ^ (k ^ 2 - 2) := by ring
        _ ≤ t ^ 2 * t ^ (k ^ 2 - 2) := Nat.mul_le_mul_right _ h2
        _ = t ^ (k ^ 2) := by
            rw [← pow_add]
            congr 1
            have : 2 ≤ k ^ 2 := by nlinarith
            omega
    calc t ^ 3 * (invD ⟨0, by omega⟩) ^ (3 * t ^ (k - 1))
        ≤ t ^ 3 * (t ^ ((k + 1) * t ^ (k ^ 2 - k - 2))) ^ (3 * t ^ (k - 1)) := by gcongr
      _ = t ^ (3 + (k + 1) * t ^ (k ^ 2 - k - 2) * (3 * t ^ (k - 1))) := by
          rw [← pow_mul, ← pow_add]
      _ ≤ t ^ (3 + t ^ (k ^ 2 - 2)) := Nat.pow_le_pow_right ht1 (Nat.add_le_add_left hexp1 3)
      _ ≤ genN k t := by
          rw [genN_apply]
          exact Nat.pow_le_pow_right ht1 hexp2
  have hmain_real :
      (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) * (genN k t : ℝ) ≥ (t : ℝ) ^ 3 := by
    have hinv_eq : ((invD ⟨0, by omega⟩ : ℝ)⁻¹) = genDelta k t ⟨0, by omega⟩ := by
      rw [hinvD_cast, one_div, inv_inv]
    have hrw : (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) * (genN k t : ℝ) =
        ((1 : ℝ) / (invD ⟨0, by omega⟩ : ℝ)) ^ (3 * t ^ (k - 1)) * (genN k t : ℝ) := by
      rw [one_div, hinv_eq, ← pow_mul]
    rw [hrw]
    exact_mod_cast nat_inv_pow_mul_ge (hinvD_pos ⟨0, by omega⟩) hmain_nat
  have h24_le_invD : ∀ j : Fin k, 2 * 4 ^ (k - 1) ≤ invD j := fun j ↦ by
    have hpow : 2 * 4 ^ (k - 1) ≤ 2 ^ (2 * k + 1) := by
      have h4 : 2 * 4 ^ (k - 1) = 2 ^ (2 * k - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
        congr 1
        omega
      rw [h4]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hpow.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans (hinvD_ge_base j))
  have hδ0_le_24 : genDelta k t ⟨0, by omega⟩ ≤ 1 / (2 * (4 : ℝ) ^ (k - 1)) := by
    rw [← one_div_one_div (genDelta k t ⟨0, by omega⟩), ← hinvD_cast ⟨0, by omega⟩]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast h24_le_invD ⟨0, by omega⟩
  have hδ_le_24 : ∀ j : Fin k, genDelta k t j ≤ 1 / (2 * (4 : ℝ) ^ (k - 1)) := fun j ↦ by
    rw [← one_div_one_div (genDelta k t j), ← hinvD_cast j]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast h24_le_invD j
  have hm_le_n : ∀ j, 2 ≤ j → j < k → genM k t j ≤ genN k t := fun j hj2 hjk ↦ by
    rw [genM_apply, genN_apply]
    have hle1 : (k + 1) * (2 * k) ^ (k - 1 - j) * t ^ (k * (k - j)) ≤ t ^ (k ^ 2) := by
      have hk1 : k + 1 ≤ t := le_trans (by omega) h3k_le
      have hsub1 : k - 1 - j ≤ k - 3 := by omega
      have hsub2 : k - j ≤ k - 2 := by omega
      have hexp : 1 + (k - 3) + k * (k - 2) ≤ k ^ 2 := by
        zify [show 3 ≤ k by omega, show 2 ≤ k by omega]
        nlinarith
      calc (k + 1) * (2 * k) ^ (k - 1 - j) * t ^ (k * (k - j))
          ≤ t * t ^ (k - 1 - j) * t ^ (k * (k - j)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hk1 (Nat.pow_le_pow_left h2k_lt.le _)) le_rfl
        _ ≤ t * t ^ (k - 3) * t ^ (k * (k - 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right ht1 hsub1))
              (Nat.pow_le_pow_right ht1 (Nat.mul_le_mul_left k hsub2))
        _ = t ^ (1 + (k - 3) + k * (k - 2)) := by ring
        _ ≤ t ^ (k ^ 2) := Nat.pow_le_pow_right ht1 hexp
    calc (2 ^ (2 * k + 1) * t ^ k) ^ ((2 * k) ^ (k - 1 - j) * t ^ (k * (k - j)))
        ≤ (t ^ (k + 1)) ^ ((2 * k) ^ (k - 1 - j) * t ^ (k * (k - j))) :=
          Nat.pow_le_pow_left hbase_le _
      _ = t ^ ((k + 1) * (2 * k) ^ (k - 1 - j) * t ^ (k * (k - j))) := by
          rw [← pow_mul]
          ring_nf
      _ ≤ t ^ (t ^ (k ^ 2)) := Nat.pow_le_pow_right ht1 hle1
  have hδ0_pos : 0 < genDelta k t ⟨0, by omega⟩ := genDelta_pos ht1 ⟨0, by omega⟩
  have hδ0_le1 : genDelta k t ⟨0, by omega⟩ ≤ 1 := genDelta_le_one ht1 ⟨0, by omega⟩
  have hineq0 : ineq0 k t (genN k t) (genDelta k t ⟨0, by omega⟩) := by
    rw [ineq0_iff]
    have hbase :
        genDelta k t ⟨0, by omega⟩ ^ 3 ≤ genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1) := by
      have h1 : genDelta k t ⟨0, by omega⟩ ≤ 1 / (4 : ℝ) ^ (k - 1) := by
        linarith [show (0 : ℝ) < (4 : ℝ) ^ (k - 1) by positivity,
          show 1 / (2 * (4 : ℝ) ^ (k - 1)) ≤ 1 / (4 : ℝ) ^ (k - 1) by
            exact one_div_le_one_div_of_le (by positivity)
              (by linarith [show (0 : ℝ) < (4 : ℝ) ^ (k - 1) by positivity])]
      have h2 : genDelta k t ⟨0, by omega⟩ ^ 2 ≤ 1 / (4 : ℝ) ^ (k - 1) :=
        (sq_le hδ0_pos.le hδ0_le1).trans h1
      calc genDelta k t ⟨0, by omega⟩ ^ 3
          = genDelta k t ⟨0, by omega⟩ * genDelta k t ⟨0, by omega⟩ ^ 2 := by ring
        _ ≤ genDelta k t ⟨0, by omega⟩ * (1 / (4 : ℝ) ^ (k - 1)) := by gcongr
        _ = genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1) := by ring
    have hpow : (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) * (genN k t : ℝ) ≤
        (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (genN k t : ℝ) := by
      gcongr
    have ht_sq : 2 * (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have ht_cub : 2 * (t : ℝ) ≤ (t : ℝ) ^ 3 := by nlinarith
    linarith
  have hineq1 : ineq1 k t (genN k t) (genDelta k t ⟨1, by omega⟩) := by
    have h01 := genDelta_zero_eq_one (t := t) (by omega : 2 ≤ k)
    refine (ineq1_iff _ _ _ _).mpr ⟨?_, ?_⟩
    · rw [← h01]
      have h1 : genDelta k t ⟨0, by omega⟩ ≤ 1 / (4 : ℝ) ^ (k - 1) := by
        have : 1 / (2 * (4 : ℝ) ^ (k - 1)) ≤ 1 / (4 : ℝ) ^ (k - 1) :=
          one_div_le_one_div_of_le (by positivity)
            (by linarith [show (0 : ℝ) < (4 : ℝ) ^ (k - 1) by positivity])
        exact hδ0_le_24.trans this
      have h5 :
          (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) ≤
            genDelta k t ⟨0, by omega⟩ ^ 5 := by
        rw [← pow_mul]
        refine pow_le_pow_of_nonneg_le_one hδ0_pos.le hδ0_le1 ?_
        have htk : 2 ≤ t ^ (k - 1) := le_trans (by omega) (Nat.le_self_pow (by omega) t)
        omega
      have hsq : (2 * (t : ℝ)) ^ 2 ≤
          ((genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 *
            (genDelta k t ⟨0, by omega⟩ * (genN k t : ℝ))) := by
        have hpow5 : genDelta k t ⟨0, by omega⟩ ^ 5 ≤
            (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 * genDelta k t ⟨0, by omega⟩ := by
          have :
              genDelta k t ⟨0, by omega⟩ ^ 4 ≤
                (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 := by
            have h2 :
                genDelta k t ⟨0, by omega⟩ ^ 2 ≤
                  genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1) := by
              calc genDelta k t ⟨0, by omega⟩ ^ 2
                  = genDelta k t ⟨0, by omega⟩ * genDelta k t ⟨0, by omega⟩ := by ring
                _ ≤ genDelta k t ⟨0, by omega⟩ * (1 / (4 : ℝ) ^ (k - 1)) := by gcongr
                _ = genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1) := by ring
            calc genDelta k t ⟨0, by omega⟩ ^ 4
                = (genDelta k t ⟨0, by omega⟩ ^ 2) ^ 2 := by ring
              _ ≤ (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 := by gcongr
          calc genDelta k t ⟨0, by omega⟩ ^ 5
              = genDelta k t ⟨0, by omega⟩ ^ 4 * genDelta k t ⟨0, by omega⟩ := by ring
            _ ≤ ((genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2) *
                  genDelta k t ⟨0, by omega⟩ := by gcongr
        have hmul : (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) * (genN k t : ℝ) ≤
            (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 *
              (genDelta k t ⟨0, by omega⟩ * (genN k t : ℝ)) := by
          calc (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) * (genN k t : ℝ)
              ≤ genDelta k t ⟨0, by omega⟩ ^ 5 * (genN k t : ℝ) := by gcongr
            _ ≤ ((genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 *
                  genDelta k t ⟨0, by omega⟩) * (genN k t : ℝ) := by gcongr
            _ = (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 *
                  (genDelta k t ⟨0, by omega⟩ * (genN k t : ℝ)) := by ring
        have h4t : (2 * (t : ℝ)) ^ 2 ≤ (t : ℝ) ^ 3 := by
          have ht4R : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (by norm_num) ht512
          nlinarith [sq_nonneg (t : ℝ)]
        linarith
      have hsqrt := Real.le_sqrt_of_sq_le hsq
      have hrw : Real.sqrt ((genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) ^ 2 *
          (genDelta k t ⟨0, by omega⟩ * (genN k t : ℝ))) =
          (genDelta k t ⟨0, by omega⟩ / (4 : ℝ) ^ (k - 1)) *
            Real.sqrt (genDelta k t ⟨0, by omega⟩ * (genN k t : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      linarith
    · rw [← h01]
      exact (ineq0_iff _ _ _ _).mp hineq0
  have hineqJExt : ∀ j, 2 ≤ j → ∀ hj : j < k,
      ineqJExt k t (genN k t) j (genDelta k t ⟨j, hj⟩) (genM k t j) := by
    intro j hj2 hj
    refine (ineqJExt_iff _ _ _ _ _ _).mpr ⟨?_, ?_⟩
    · have hpow_exp : 3 * t ^ (j - 1) + 1 ≤ t ^ k := by
        have hjm1 : j - 1 ≤ k - 2 := by omega
        have h1 : t ^ (j - 1) ≤ t ^ (k - 2) := Nat.pow_le_pow_right ht1 hjm1
        have h2 : 3 * t ^ (k - 2) + 1 ≤ 4 * t ^ (k - 2) := by
          have : 1 ≤ t ^ (k - 2) := Nat.one_le_pow _ _ ht1
          omega
        have h3 : 4 * t ^ (k - 2) ≤ t * t ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
        have h4 : t * t ^ (k - 2) = t ^ (k - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have h5 : t ^ (k - 1) ≤ t ^ k := Nat.pow_le_pow_right ht1 (by omega)
        omega
      have h2t_invD : 2 * t ≤ invD ⟨j, hj⟩ := by
        have h2t_le : 2 * t ≤ 2 ^ (2 * k + 1) * t ^ k := by
          have h2 : 2 ≤ 2 ^ (2 * k + 1) := Nat.le_self_pow (by omega) 2
          have ht_tk : t ≤ t ^ k := Nat.le_self_pow (by omega) t
          exact Nat.mul_le_mul h2 ht_tk
        exact h2t_le.trans (hinvD_ge_base ⟨j, hj⟩)
      have hnat : 2 * t * (invD ⟨j, hj⟩) ^ (3 * t ^ (j - 1)) ≤ genM k t j := by
        have hm_eq : genM k t j = (invD ⟨j, hj⟩) ^ (t ^ k) := by
          have hcast : (genM k t j : ℝ) = ((invD ⟨j, hj⟩ ^ (t ^ k) : ℕ) : ℝ) := by
            rw [genM_cast_eq_inv_genDelta_pow hj2 hj ht1, ← hinvD_cast ⟨j, hj⟩]
            push_cast
            rfl
          exact_mod_cast hcast
        rw [hm_eq]
        calc 2 * t * (invD ⟨j, hj⟩) ^ (3 * t ^ (j - 1))
            ≤ invD ⟨j, hj⟩ * (invD ⟨j, hj⟩) ^ (3 * t ^ (j - 1)) := by gcongr
          _ = (invD ⟨j, hj⟩) ^ (3 * t ^ (j - 1) + 1) := by ring
          _ ≤ (invD ⟨j, hj⟩) ^ (t ^ k) := Nat.pow_le_pow_right (hinvD_pos _) hpow_exp
      have hδj_pos : 0 < genDelta k t ⟨j, hj⟩ := genDelta_pos ht1 ⟨j, hj⟩
      have hbase_j :
          genDelta k t ⟨j, hj⟩ ^ 3 ≤ genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1) := by
        have h1 := hδ_le_24 ⟨j, hj⟩
        calc genDelta k t ⟨j, hj⟩ ^ 3
            = genDelta k t ⟨j, hj⟩ ^ 2 * genDelta k t ⟨j, hj⟩ := by ring
          _ ≤ genDelta k t ⟨j, hj⟩ ^ 2 * (1 / (2 * (4 : ℝ) ^ (k - 1))) := by gcongr
          _ = genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1) := by ring
      have hinv_eq : ((invD ⟨j, hj⟩ : ℝ)⁻¹) = genDelta k t ⟨j, hj⟩ := by
        rw [hinvD_cast, one_div, inv_inv]
      have hstep :
          2 * (t : ℝ) ≤ (genDelta k t ⟨j, hj⟩ ^ 3) ^ (t ^ (j - 1)) * (genM k t j : ℝ) := by
        have hrw : (genDelta k t ⟨j, hj⟩ ^ 3) ^ (t ^ (j - 1)) * (genM k t j : ℝ) =
            ((1 : ℝ) / (invD ⟨j, hj⟩ : ℝ)) ^ (3 * t ^ (j - 1)) * (genM k t j : ℝ) := by
          rw [one_div, hinv_eq, ← pow_mul]
        rw [hrw]
        exact_mod_cast nat_inv_pow_mul_ge (hinvD_pos _) hnat
      have hmono : (genDelta k t ⟨j, hj⟩ ^ 3) ^ (t ^ (j - 1)) * (genM k t j : ℝ) ≤
          (genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (j - 1)) *
            (genM k t j : ℝ) := by
        gcongr
      linarith
    · have h0j : genDelta k t ⟨0, by omega⟩ ≤ genDelta k t ⟨j, hj⟩ :=
        genDelta_mono ht1 (by simp)
      have hbase_j : genDelta k t ⟨0, by omega⟩ ^ 3 ≤
          genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1) := by
        have h1 := hδ_le_24 ⟨j, hj⟩
        have h2 : genDelta k t ⟨j, hj⟩ ^ 3 ≤ genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1) := by
          calc genDelta k t ⟨j, hj⟩ ^ 3 = genDelta k t ⟨j, hj⟩ ^ 2 * genDelta k t ⟨j, hj⟩ := by ring
            _ ≤ genDelta k t ⟨j, hj⟩ ^ 2 * (1 / (2 * (4 : ℝ) ^ (k - 1))) := by gcongr
            _ = genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1) := by ring
        exact (pow_le_pow_left₀ hδ0_pos.le h0j 3).trans h2
      have hmono : (genDelta k t ⟨0, by omega⟩ ^ 3) ^ (t ^ (k - 1)) * (genN k t : ℝ) ≤
          (genDelta k t ⟨j, hj⟩ ^ 2 / 2 / (4 : ℝ) ^ (k - 1)) ^ (t ^ (k - 1)) * (genN k t : ℝ) := by
        gcongr
      have ht_sq : 2 * (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      have ht_cub : 2 * (t : ℝ) ≤ (t : ℝ) ^ 3 := by nlinarith
      linarith
  have hbdd : ineqBdd k t (genDelta k t) := by
    intro j
    rw [← one_div_one_div (genDelta k t j), ← hinvD_cast j]
    refine one_div_le_one_div_of_le (by positivity) ?_
    by_cases hlast : j.1 = k - 1
    · have hmax : max j.1 1 = k - 1 := by omega
      have heq : invD j = 2 ^ (2 * k + 1) * t ^ k := by
        simp [invD, hmax]
      rw [heq]
      have h3k : 3 * k - j.1 = 2 * k + 1 := by omega
      have h2k : 2 * k - j.1 - 1 = k := by omega
      rw [h3k, h2k]
      exact_mod_cast le_rfl
    · have hjle : j.1 ≤ k - 2 := by omega
      have hE : 2 ≤ (2 * k * t ^ k) ^ (k - 1 - max j.1 1) := by
        have hexp : 1 ≤ k - 1 - max j.1 1 := by omega
        have hbase : 2 ≤ 2 * k * t ^ k := by
          have : 1 ≤ t ^ k := Nat.one_le_pow _ _ ht1
          nlinarith
        exact hbase.trans (Nat.le_self_pow (by omega) _)
      have hnat : 2 ^ (3 * k - j.1) * t ^ (2 * k - j.1 - 1) ≤ invD j := by
        calc 2 ^ (3 * k - j.1) * t ^ (2 * k - j.1 - 1)
            ≤ 2 ^ (4 * k + 2) * t ^ (2 * k) :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
                (Nat.pow_le_pow_right ht1 (by omega))
          _ = (2 ^ (2 * k + 1) * t ^ k) ^ 2 := by ring
          _ ≤ invD j := Nat.pow_le_pow_right (by positivity) hE
      exact_mod_cast hnat
  have hrain : ∀ j js, ∀ hlt : j < js, 2 ≤ js → ∀ hjs : js < k,
      ineqJRainbow j js (genDelta k t ⟨j, lt_trans hlt hjs⟩) (genDelta k t ⟨js, hjs⟩)
        (genM k t js) := by
    intro j js hlt hjs2 hjs
    have hm_eq : (genM k t js : ℝ) = (invD ⟨js, hjs⟩ : ℝ) ^ (t ^ k) := by
      rw [genM_cast_eq_inv_genDelta_pow hjs2 hjs ht1, ← hinvD_cast ⟨js, hjs⟩]
    refine (ineqJRainbow_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
    · have h2_lt_invD : 2 ^ (js + 3) < invD ⟨js, hjs⟩ := by
        have hlt1 : 2 ^ (js + 3) < 2 ^ (2 * k + 1) * t ^ k := by
          have h1 : 2 ^ (js + 3) ≤ 2 ^ (2 * k + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 1 < t ^ k := Nat.one_lt_pow (by omega) (by omega)
          calc 2 ^ (js + 3) ≤ 2 ^ (2 * k + 1) := h1
            _ < 2 ^ (2 * k + 1) * t ^ k := lt_mul_of_one_lt_right (by positivity) h2
        exact lt_of_lt_of_le hlt1 (hinvD_ge_base ⟨js, hjs⟩)
      have hnat : 2 ^ (js + 3) * invD ⟨js, hjs⟩ < (invD ⟨js, hjs⟩) ^ (t ^ k) := by
        have htk2 : 2 ≤ t ^ k := le_trans (by omega) (Nat.le_self_pow (by omega) t)
        calc 2 ^ (js + 3) * invD ⟨js, hjs⟩
            < invD ⟨js, hjs⟩ * invD ⟨js, hjs⟩ :=
              Nat.mul_lt_mul_of_pos_right h2_lt_invD (hinvD_pos _)
          _ = (invD ⟨js, hjs⟩) ^ 2 := by ring
          _ ≤ (invD ⟨js, hjs⟩) ^ (t ^ k) := Nat.pow_le_pow_right (hinvD_pos _) htk2
      have hcast : ((2 : ℝ) ^ (js + 3)) * (invD ⟨js, hjs⟩ : ℝ) < (genM k t js : ℝ) := by
        rw [hm_eq]
        exact_mod_cast hnat
      have hrw : genDelta k t ⟨js, hjs⟩ * (genM k t js : ℝ) =
          (genM k t js : ℝ) / (invD ⟨js, hjs⟩ : ℝ) := by
        rw [← one_div_one_div (genDelta k t ⟨js, hjs⟩), ← hinvD_cast ⟨js, hjs⟩]
        ring
      rw [hrw, lt_div_iff₀ (by exact_mod_cast hinvD_pos ⟨js, hjs⟩)]
      exact hcast
    · have hinv_rel : (invD ⟨js, hjs⟩) ^ (2 * k * t ^ k) ≤ invD ⟨j, lt_trans hlt hjs⟩ := by
        have hE : (2 * k * t ^ k) ^ (k - 1 - max js 1) * (2 * k * t ^ k) ≤
            (2 * k * t ^ k) ^ (k - 1 - max j 1) := by
          have hmax_js : max js 1 = js := Nat.max_eq_left (by omega)
          have hmax_j : max j 1 ≤ js - 1 := by omega
          have hsub : k - 1 - js + 1 ≤ k - 1 - max j 1 := by omega
          calc (2 * k * t ^ k) ^ (k - 1 - max js 1) * (2 * k * t ^ k)
              = (2 * k * t ^ k) ^ (k - 1 - js + 1) := by rw [hmax_js, pow_succ]
            _ ≤ (2 * k * t ^ k) ^ (k - 1 - max j 1) :=
                Nat.pow_le_pow_right (by positivity) hsub
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by positivity) hE
      have h2_lt_invD : 2 ^ (js + 1) < invD ⟨js, hjs⟩ := by
        have hlt1 : 2 ^ (js + 1) < 2 ^ (2 * k + 1) * t ^ k := by
          have h1 : 2 ^ (js + 1) ≤ 2 ^ (2 * k + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2 : 1 < t ^ k := Nat.one_lt_pow (by omega) (by omega)
          exact lt_of_le_of_lt h1 (lt_mul_of_one_lt_right (by positivity) h2)
        exact lt_of_lt_of_le hlt1 (hinvD_ge_base ⟨js, hjs⟩)
      have hnat : 2 ^ (js + 1) * ((invD ⟨js, hjs⟩) ^ (t ^ k)) ^ (2 * js - j) * invD ⟨js, hjs⟩ <
          invD ⟨j, lt_trans hlt hjs⟩ := by
        have hexp : (2 * js - j) * t ^ k + 2 ≤ 2 * k * t ^ k := by
          have h2js : 2 * js - j ≤ 2 * k - 2 := by omega
          have htk1 := Nat.one_le_pow k t ht1
          have htk2 : 2 ≤ 2 * t ^ k := by omega
          calc (2 * js - j) * t ^ k + 2 ≤ (2 * k - 2) * t ^ k + 2 * t ^ k := by gcongr
            _ = (2 * k - 2 + 2) * t ^ k := by ring
            _ = 2 * k * t ^ k := by
                congr 1
                omega
        calc 2 ^ (js + 1) * ((invD ⟨js, hjs⟩) ^ (t ^ k)) ^ (2 * js - j) * invD ⟨js, hjs⟩
            < invD ⟨js, hjs⟩ * ((invD ⟨js, hjs⟩) ^ (t ^ k)) ^ (2 * js - j) * invD ⟨js, hjs⟩ := by
              gcongr
          _ = (invD ⟨js, hjs⟩) ^ ((2 * js - j) * t ^ k + 2) := by
              rw [← pow_mul]
              ring
          _ ≤ (invD ⟨js, hjs⟩) ^ (2 * k * t ^ k) :=
              Nat.pow_le_pow_right (hinvD_pos _) hexp
          _ ≤ invD ⟨j, lt_trans hlt hjs⟩ := hinv_rel
      have hcast : (2 : ℝ) ^ (js + 1) * (genM k t js : ℝ) ^ (2 * js - j) *
          (invD ⟨js, hjs⟩ : ℝ) < (invD ⟨j, lt_trans hlt hjs⟩ : ℝ) := by
        rw [hm_eq]
        exact_mod_cast hnat
      have hrw : genDelta k t ⟨j, lt_trans hlt hjs⟩ / genDelta k t ⟨js, hjs⟩ =
          (invD ⟨js, hjs⟩ : ℝ) / (invD ⟨j, lt_trans hlt hjs⟩ : ℝ) := by
        rw [← one_div_one_div (genDelta k t ⟨j, lt_trans hlt hjs⟩),
          ← one_div_one_div (genDelta k t ⟨js, hjs⟩), ← hinvD_cast, ← hinvD_cast]
        field_simp
      have hmpos : (0 : ℝ) < (genM k t js : ℝ) := by
        rw [hm_eq]
        exact pow_pos (by exact_mod_cast hinvD_pos _) _
      rw [hrw, div_lt_div_iff₀ (by exact_mod_cast hinvD_pos ⟨j, lt_trans hlt hjs⟩)
        (mul_pos (by positivity) (pow_pos hmpos _))]
      linarith
  exact ⟨by omega, ht2, fun j ↦ ⟨genDelta_pos ht1 j, genDelta_le_one ht1 j⟩, hm_le_n,
    fun _ ↦ hineq0, fun _ ↦ hineq1, hineqJExt, hbdd, hrain⟩

/-- For every `k ≥ 4`, there exists an explicit threshold `T ≥ 2` such that `IsValidParamSystem`
holds for `genN k t`, `genDelta k t`, and `genM k t` for every `t ≥ T`. -/
theorem exists_threshold_general (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t ≥ T,
      IsValidParamSystem k t (genN k t) (genDelta k t) (genM k t) :=
  ⟨2 ^ (2 * k + 1),
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * k + 1)),
    fun _ ht ↦ isValidParamSystem_general hk ht⟩

end Papers.arxiv_2411_16218
