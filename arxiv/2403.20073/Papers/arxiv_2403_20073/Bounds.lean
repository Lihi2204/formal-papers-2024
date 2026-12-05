module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A binary version of the
   Mahler-Popken complexity function", arXiv:2403.20073, https://arxiv.org/abs/2403.20073.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20073.Defs
public import Papers.arxiv_2403_20073.AdditionChainBounds

/-!
# Explicit Bounds, Binary Defect, and Brauer-Type Conjecture for Binary Complexity

This module formalizes Sections 2.1 and 3.1 and the binary-defect definition from Section 4 of
John M. Campbell, *"A binary version of the Mahler–Popken complexity function"*
(`arXiv:2403.20073`):

* Theorem 1: exponential and logarithmic lower bounds
  `n ≤ 2 ^ binaryComplexity n`, `Real.logb 2 n ≤ binaryComplexity n`, and
  `Nat.log 2 n ≤ binaryComplexity n` for `1 ≤ n`, together with the exact evaluation
  `binaryComplexity (2 ^ k) = k` for `1 ≤ k`.
* Binary defect (Section 4): `binaryDefect n = binaryComplexity n - Real.logb 2 n`, nonnegativity
  for `1 ≤ n`, subadditivity under multiplication, and the exact zero-defect characterization
  `binaryDefect n = 0 ↔ ∃ k ≥ 1, n = 2 ^ k`.
* Arias de Reyna comparison (L280–282): exact characterization
  `Real.logb 2 (n + 1) ≤ binaryComplexity n ↔ ¬ ∃ m ≥ 1, n = 2 ^ m` for `1 ≤ n`, resolving the
  paper's prose remark by showing that counterexamples are precisely positive powers of `2`
  (`n = 2 ^ m`) rather than `n = 2 ^ m - 1`.
* Theorem 2: binary-method upper bounds
  `binaryComplexity n ≤ Nat.log 2 n + n.popcount - 1`,
  `binaryComplexity n ≤ ⌊Real.logb 2 n⌋₊ + n.popcount - 1`, and
  `binaryComplexity n ≤ Real.logb 2 n + n.popcount - 1` for `2 ≤ n`, plus sharpness at `n = 1`.
* Conjecture 1 and Section 3.1: `BrauerAnalogueConjecture`,
  the verified `r = 1` case (correcting the `r = 0` typo in the prose), `r = 0` vacuity and
  formula mismatch lemmas, `(r, s) = (1, 0)` exclusion sharpness, the `s = 0` base case for
  `2 ≤ r`, Figure 1 separation (`binaryComplexity_lt_integerComplexity`,
  `not_three_mul_logb_three_le_binaryComplexity_two`), and the non-vacuous eventual Brauer
  asymptotic criterion (`tendsto_binaryComplexity_div_logb_two_of_asymptotic_brauer`).

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `le_two_pow_binaryComplexity`, `logb_two_le_binaryComplexity`,
  `natLog_two_le_binaryComplexity`, `binaryComplexity_two_pow`: logarithmic lower bounds and
  exact value on positive powers of `2`.
- `binaryDefect`, `binaryDefect_def`, `binaryDefect_zero`, `binaryDefect_one`,
  `binaryDefect_nonneg`, `binaryDefect_mul_le`, `binaryDefect_two_pow`,
  `binaryDefect_eq_zero_iff`: binary defect and zero-defect classification.
- `logb_two_succ_le_binaryComplexity_iff`, `not_logb_two_succ_le_binaryComplexity_two_pow`,
  `logb_two_succ_le_binaryComplexity_two_pow_sub_one`: exact characterization of the shifted
  logarithmic lower bound `Real.logb 2 (n + 1) ≤ binaryComplexity n`.
- `binaryComplexity_le_natLog_add_popcount_sub_one`,
  `binaryComplexity_le_floor_logb_add_popcount_sub_one`,
  `binaryComplexity_le_logb_add_popcount_sub_one`,
  `not_binaryComplexity_one_le_floor_logb_add_popcount_sub_one`,
  `not_binaryComplexity_one_le_logb_add_popcount_sub_one`: binary-method upper bounds for `2 ≤ n`
  and sharpness at `n = 1`.
- `BrauerAnalogueConjecture`, `brauerAnalogueConjecture_def`, `brauerAnalogueConjecture_iff`,
  `brauerAnalogue_of_r_eq_one`, `brauerAnalogue_r_zero_vacuous`,
  `not_brauerAnalogue_r_zero_formula`, `not_brauerAnalogue_at_r_one_s_zero`,
  `brauerAnalogue_of_s_eq_zero`, `binaryComplexity_lt_integerComplexity`,
  `not_three_mul_logb_three_le_binaryComplexity_two`,
  `tendsto_binaryComplexity_div_logb_two_of_asymptotic_brauer`:
  Brauer-type conjecture, verified special cases, Figure 1 separation, and non-vacuous
  asymptotic reduction.
-/

public section

namespace Papers.arxiv_2403_20073

open _root_.Nat

/-! ### 1. Logarithmic Lower Bound and Powers of Two -/

private lemma two_pow_add_two_pow_le_two_pow_add {c₁ c₂ : ℕ} (h₁ : 1 ≤ c₁) (h₂ : 1 ≤ c₂) :
    2 ^ c₁ + 2 ^ c₂ ≤ 2 ^ (c₁ + c₂) := by
  have hx : 2 ≤ 2 ^ c₁ := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h₁
  have hy : 2 ≤ 2 ^ c₂ := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h₂
  rw [pow_add]
  rcases le_total (2 ^ c₁) (2 ^ c₂) with hxy | hyx
  · have hmul : 2 * 2 ^ c₂ ≤ 2 ^ c₁ * 2 ^ c₂ := Nat.mul_le_mul_right (2 ^ c₂) hx
    omega
  · have hmul : 2 ^ c₁ * 2 ≤ 2 ^ c₁ * 2 ^ c₂ := Nat.mul_le_mul_left (2 ^ c₁) hy
    rw [Nat.mul_comm (2 ^ c₁) 2] at hmul
    omega

/-- Exponential lower bound for binary complexity: `n ≤ 2 ^ binaryComplexity n` for every
positive integer `1 ≤ n`. -/
theorem le_two_pow_binaryComplexity {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ binaryComplexity n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 3 with hn_lt | rfl | hn_gt
    · have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl
      · simp
      · simp
    · rw [binaryComplexity_three]
      decide
    · have hn3 : 3 ≤ n := by omega
      rw [binaryComplexity_eq_sInf_proper hn3]
      set S := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
          k = binaryComplexity d + binaryComplexity (n / d)} ∪
        {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧
          k = binaryComplexity η + binaryComplexity (n - η)}
      have hS_ne : S.Nonempty :=
        ⟨binaryComplexity 1 + binaryComplexity (n - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
      rcases Nat.sInf_mem hS_ne with ⟨d, hd, hd1, hdn, hk⟩ | ⟨η, hη1, hηn, hk⟩
      · have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
        have hq_lt : n / d < n := Nat.div_lt_self (by omega) hd1
        have ihd := ih d hdn (by omega)
        have ihq := ih (n / d) hq_lt hq1
        calc n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
          _ ≤ 2 ^ binaryComplexity d * 2 ^ binaryComplexity (n / d) := Nat.mul_le_mul ihd ihq
          _ = 2 ^ (binaryComplexity d + binaryComplexity (n / d)) := (pow_add 2 _ _).symm
          _ = 2 ^ sInf S := by rw [← hk]
      · have ih₁ := ih η hηn hη1
        have ih₂ := ih (n - η) (by omega) (by omega)
        have hc₁ : 1 ≤ binaryComplexity η := one_le_binaryComplexity_iff.mpr hη1
        have hc₂ : 1 ≤ binaryComplexity (n - η) := one_le_binaryComplexity_iff.mpr (by omega)
        calc n = η + (n - η) := (Nat.add_sub_of_le (by omega)).symm
          _ ≤ 2 ^ binaryComplexity η + 2 ^ binaryComplexity (n - η) := Nat.add_le_add ih₁ ih₂
          _ ≤ 2 ^ (binaryComplexity η + binaryComplexity (n - η)) :=
            two_pow_add_two_pow_le_two_pow_add hc₁ hc₂
          _ = 2 ^ sInf S := by rw [← hk]

/-- Logarithmic lower bound for binary complexity: `Real.logb 2 n ≤ binaryComplexity n` for every
positive integer `1 ≤ n`. -/
theorem logb_two_le_binaryComplexity {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (binaryComplexity n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ binaryComplexity n := by
    exact_mod_cast le_two_pow_binaryComplexity hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hpow
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

/-- Discrete logarithmic lower bound for binary complexity: `Nat.log 2 n ≤ binaryComplexity n` for
every positive integer `1 ≤ n`. -/
theorem natLog_two_le_binaryComplexity {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n ≤ binaryComplexity n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n ≤ 2 ^ binaryComplexity n := le_two_pow_binaryComplexity hn
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (h1.trans h2)

/-- Exact binary complexity of every positive power of `2`: `binaryComplexity (2 ^ k) = k` for
`1 ≤ k`. -/
@[simp, grind =]
theorem binaryComplexity_two_pow {k : ℕ} (hk : 1 ≤ k) : binaryComplexity (2 ^ k) = k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlo : k ≤ binaryComplexity (2 ^ k) := by
    simpa [Nat.log_pow (by omega : 1 < 2)] using natLog_two_le_binaryComplexity hpos
  have hup : binaryComplexity (2 ^ k) ≤ k := binaryComplexity_two_pow_le hk
  omega

/-! ### 2. Binary Defect -/

/-- The **binary defect** `binaryComplexity n - Real.logb 2 n` of a natural number `n`. -/
noncomputable def binaryDefect (n : ℕ) : ℝ :=
  (binaryComplexity n : ℝ) - Real.logb 2 (n : ℝ)

/-- Definitional formula for `binaryDefect`. -/
theorem binaryDefect_def (n : ℕ) :
    binaryDefect n = (binaryComplexity n : ℝ) - Real.logb 2 (n : ℝ) := by
  rfl

/-- By totalization at `0`, `binaryDefect 0 = 0`. -/
@[simp, grind =]
theorem binaryDefect_zero : binaryDefect 0 = 0 := by
  simp [binaryDefect_def]

/-- At `n = 1`, `binaryDefect 1 = 1`. -/
@[simp, grind =]
theorem binaryDefect_one : binaryDefect 1 = 1 := by
  simp [binaryDefect_def]

/-- Nonnegativity of the binary defect for every positive integer `1 ≤ n`. -/
theorem binaryDefect_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ binaryDefect n := by
  rw [binaryDefect_def]
  linarith [logb_two_le_binaryComplexity hn]

/-- Multiplicative subadditivity of the binary defect on positive integers. -/
theorem binaryDefect_mul_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    binaryDefect (n * m) ≤ binaryDefect n + binaryDefect m := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmul : (binaryComplexity (n * m) : ℝ) ≤
      (binaryComplexity n : ℝ) + (binaryComplexity m : ℝ) := by
    exact_mod_cast binaryComplexity_mul_le hn hm
  rw [binaryDefect_def, binaryDefect_def, binaryDefect_def, Nat.cast_mul, Real.logb_mul hn0 hm0]
  linarith

/-- Every positive power `2 ^ k` (`1 ≤ k`) has zero binary defect. -/
@[simp, grind =]
theorem binaryDefect_two_pow {k : ℕ} (hk : 1 ≤ k) : binaryDefect (2 ^ k) = 0 := by
  rw [binaryDefect_def, binaryComplexity_two_pow hk, Nat.cast_pow, Real.logb_pow]
  push_cast
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Zero-defect characterization for binary complexity: for every positive integer `1 ≤ n`,
`binaryDefect n = 0` if and only if `n = 2 ^ k` for some `1 ≤ k`. -/
theorem binaryDefect_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    binaryDefect n = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  constructor
  · intro h0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_eq : Real.logb 2 (n : ℝ) = Real.logb 2 ((2 : ℝ) ^ binaryComplexity n) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      rw [binaryDefect_def] at h0
      linarith
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ binaryComplexity n := by positivity
    have hpow_real : (n : ℝ) = (2 : ℝ) ^ binaryComplexity n := by
      have h12 : (1 : ℝ) < 2 := by norm_num
      exact le_antisymm
        ((Real.logb_le_logb h12 hn_pos h2_pos).mp hlog_eq.le)
        ((Real.logb_le_logb h12 h2_pos hn_pos).mp hlog_eq.ge)
    have hpow_nat : n = 2 ^ binaryComplexity n := by exact_mod_cast hpow_real
    exact ⟨binaryComplexity n, one_le_binaryComplexity_iff.mpr hn, hpow_nat⟩
  · rintro ⟨k, hk1, rfl⟩
    exact binaryDefect_two_pow hk1

/-! ### 3. Shifted Logarithmic Lower Bound and Powers of Two -/

/-- Exact locus of Arias de Reyna's shifted lower bound for binary complexity: for every `1 ≤ n`,
`Real.logb 2 (n + 1) ≤ binaryComplexity n` holds if and only if `n` is not a positive power
`2 ^ m` (`1 ≤ m`). -/
theorem logb_two_succ_le_binaryComplexity_iff {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 ((n : ℝ) + 1) ≤ (binaryComplexity n : ℝ) ↔ ¬ ∃ m : ℕ, 1 ≤ m ∧ n = 2 ^ m := by
  constructor
  · rintro hle ⟨m, hm, rfl⟩
    have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hlt : ((2 ^ m : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) + 1 := lt_add_one _
    have hlog_lt : Real.logb 2 ((2 ^ m : ℕ) : ℝ) < Real.logb 2 (((2 ^ m : ℕ) : ℝ) + 1) :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpow_pos hlt
    have hlog_eq : Real.logb 2 ((2 ^ m : ℕ) : ℝ) = (m : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow]
      push_cast
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      ring
    rw [binaryComplexity_two_pow hm] at hle
    linarith
  · intro hnot
    have hle : n ≤ 2 ^ binaryComplexity n := le_two_pow_binaryComplexity hn
    have hne : n ≠ 2 ^ binaryComplexity n := by
      intro heq
      exact hnot ⟨binaryComplexity n, one_le_binaryComplexity_iff.mpr hn, heq⟩
    have hsucc : n + 1 ≤ 2 ^ binaryComplexity n := by omega
    have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ binaryComplexity n := by exact_mod_cast hsucc
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

/-- Every positive power of `2` violates the shifted lower bound
`Real.logb 2 (n + 1) ≤ binaryComplexity n`. -/
theorem not_logb_two_succ_le_binaryComplexity_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ¬ (Real.logb 2 (((2 ^ m : ℕ) : ℝ) + 1) ≤ (binaryComplexity (2 ^ m) : ℝ)) := by
  rw [logb_two_succ_le_binaryComplexity_iff Nat.one_le_two_pow, not_not]
  exact ⟨m, hm, rfl⟩

/-- Every integer of the form `2 ^ m - 1` (`1 ≤ m`) satisfies the shifted lower bound
`Real.logb 2 ((2 ^ m - 1) + 1) ≤ binaryComplexity (2 ^ m - 1)`. -/
theorem logb_two_succ_le_binaryComplexity_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (((2 ^ m - 1 : ℕ) : ℝ) + 1) ≤ (binaryComplexity (2 ^ m - 1) : ℝ) := by
  have hge : 1 ≤ 2 ^ m - 1 := by
    have h2 : 2 ≤ 2 ^ m := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    omega
  rw [logb_two_succ_le_binaryComplexity_iff hge]
  rintro ⟨k, hk, heq⟩
  have hm_pow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.pow_succ']
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.pow_succ']
  have hpm : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hpk : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  omega

/-! ### 4. Binary-Method Upper Bound -/

/-- Binary-method upper bound for binary complexity: for every integer `2 ≤ n`,
`binaryComplexity n ≤ Nat.log 2 n + n.popcount - 1`. -/
theorem binaryComplexity_le_natLog_add_popcount_sub_one {n : ℕ} (hn : 2 ≤ n) :
    binaryComplexity n ≤ Nat.log 2 n + n.popcount - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 3 with hn2 | rfl | hn4
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      have hlog : Nat.log 2 2 = 1 :=
        (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)
      have hpop : (2 : ℕ).popcount = 1 := by simpa using popcount_two_pow 1
      rw [binaryComplexity_two, hlog, hpop]
    · have hlog : Nat.log 2 3 = 1 :=
        (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)
      have hpop : (3 : ℕ).popcount = 2 := by simpa using popcount_two_pow_sub_one 2
      rw [binaryComplexity_three, hlog, hpop]
    · set m := n / 2
      have hm2 : 2 ≤ m := by omega
      have hm_lt : m < n := by omega
      have ihm := ih m hm_lt hm2
      have hlog : Nat.log 2 n = Nat.log 2 m + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      have hm_pop : 1 ≤ m.popcount := popcount_pos_iff.mpr (by omega)
      rcases (by omega : n = 2 * m ∨ n = 2 * m + 1) with hn_eq | hn_eq
      · have hpop : n.popcount = m.popcount := by rw [hn_eq, popcount_two_mul]
        have hcomp : binaryComplexity n ≤ 1 + binaryComplexity m := by
          rw [hn_eq]
          simpa [binaryComplexity_two] using
            binaryComplexity_mul_le (n := 2) (k := m) (by decide) (by omega)
        omega
      · have hpop : n.popcount = m.popcount + 1 := by rw [hn_eq, popcount_two_mul_add_one]
        have hcomp : binaryComplexity n ≤ 2 + binaryComplexity m := by
          rw [hn_eq]
          calc binaryComplexity (2 * m + 1)
              ≤ binaryComplexity (2 * m) + binaryComplexity 1 :=
                binaryComplexity_add_le (by omega) le_rfl
            _ ≤ (binaryComplexity 2 + binaryComplexity m) + binaryComplexity 1 :=
                Nat.add_le_add_right
                  (binaryComplexity_mul_le (n := 2) (k := m) (by decide) (by omega)) _
            _ = 2 + binaryComplexity m := by
                rw [binaryComplexity_two, binaryComplexity_one]
                omega
        omega

/-- Binary-method upper bound in floor-logarithm form: for every integer `2 ≤ n`,
`binaryComplexity n ≤ ⌊Real.logb 2 n⌋₊ + n.popcount - 1`. -/
theorem binaryComplexity_le_floor_logb_add_popcount_sub_one {n : ℕ} (hn : 2 ≤ n) :
    binaryComplexity n ≤ ⌊Real.logb 2 (n : ℝ)⌋₊ + n.popcount - 1 := by
  rw [← natLog_two_eq_floor_logb_two (by omega)]
  exact binaryComplexity_le_natLog_add_popcount_sub_one hn

/-- Real logarithmic upper bound for binary complexity: for every integer `2 ≤ n`,
`binaryComplexity n ≤ Real.logb 2 n + n.popcount - 1`. -/
theorem binaryComplexity_le_logb_add_popcount_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (binaryComplexity n : ℝ) ≤ Real.logb 2 (n : ℝ) + (n.popcount : ℝ) - 1 := by
  have hnat := binaryComplexity_le_floor_logb_add_popcount_sub_one hn
  have hpop : 1 ≤ n.popcount := popcount_pos_iff.mpr (by omega)
  have hle : binaryComplexity n + 1 ≤ ⌊Real.logb 2 (n : ℝ)⌋₊ + n.popcount := by omega
  have hreal : (binaryComplexity n : ℝ) + 1 ≤
      ((⌊Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) + (n.popcount : ℝ) := by
    exact_mod_cast hle
  have hnonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 ≤ n))
  have hfloor : (⌊Real.logb 2 (n : ℝ)⌋₊ : ℝ) ≤ Real.logb 2 (n : ℝ) := Nat.floor_le hnonneg
  linarith

/-- Sharpness of `2 ≤ n` in the floor-logarithm upper bound: at `n = 1`, the left-hand side is
`1` while the right-hand side is `0`. -/
theorem not_binaryComplexity_one_le_floor_logb_add_popcount_sub_one :
    ¬ (binaryComplexity 1 ≤ ⌊Real.logb 2 (1 : ℝ)⌋₊ + (1 : ℕ).popcount - 1) := by
  simp [popcount_one]

/-- Sharpness of `2 ≤ n` in the real logarithmic upper bound: at `n = 1`, the left-hand side is
`1` while the right-hand side is `0`. -/
theorem not_binaryComplexity_one_le_logb_add_popcount_sub_one :
    ¬ ((binaryComplexity 1 : ℝ) ≤ Real.logb 2 (1 : ℝ) + ((1 : ℕ).popcount : ℝ) - 1) := by
  simp [popcount_one]

/-! ### 5. Brauer-Type Conjecture and Conditional Asymptotics -/

/-- **Brauer-analogue conjecture for binary complexity**: for every `1 ≤ r` and `s : ℕ` with
`(r, s) ≠ (1, 0)`, every integer `n` satisfying `2 ^ (r * s) ≤ n < 2 ^ (r * (s + 1))` satisfies
`binaryComplexity n ≤ (r + 1) * s + 2 ^ r - 2`. -/
def BrauerAnalogueConjecture : Prop :=
  ∀ r s n : ℕ, 1 ≤ r → ¬ (r = 1 ∧ s = 0) → 2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) →
    binaryComplexity n ≤ (r + 1) * s + 2 ^ r - 2

/-- Definitional equality for `BrauerAnalogueConjecture`. -/
theorem brauerAnalogueConjecture_def :
    BrauerAnalogueConjecture =
      (∀ r s n : ℕ, 1 ≤ r → ¬ (r = 1 ∧ s = 0) → 2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) →
        binaryComplexity n ≤ (r + 1) * s + 2 ^ r - 2) := by
  rfl

/-- Characterization of `BrauerAnalogueConjecture`. -/
@[simp]
theorem brauerAnalogueConjecture_iff :
    BrauerAnalogueConjecture ↔
      ∀ r s n : ℕ, 1 ≤ r → ¬ (r = 1 ∧ s = 0) → 2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) →
        binaryComplexity n ≤ (r + 1) * s + 2 ^ r - 2 :=
  Iff.rfl

/-- Verified `r = 1` case of the Brauer-analogue conjecture: for `1 ≤ s` and
`2 ^ s ≤ n < 2 ^ (s + 1)`, we have `binaryComplexity n ≤ 2 * s`. -/
theorem brauerAnalogue_of_r_eq_one {s n : ℕ} (hs : 1 ≤ s) (hlo : 2 ^ s ≤ n)
    (hhi : n < 2 ^ (s + 1)) : binaryComplexity n ≤ 2 * s := by
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
      _ ≤ n := hlo
  have hlog_eq : Nat.log 2 n = s :=
    (Nat.log_eq_iff (Or.inl (by omega))).mpr ⟨hlo, hhi⟩
  have hpop : n.popcount ≤ s + 1 := by
    simpa [hlog_eq] using popcount_le_log_succ n
  have hup := binaryComplexity_le_natLog_add_popcount_sub_one hn2
  rw [hlog_eq] at hup
  omega

/-- At `r = 0`, the dyadic interval `2 ^ (0 * s) ≤ n < 2 ^ (0 * (s + 1))` collapses to
`1 ≤ n < 1` and is empty. -/
theorem brauerAnalogue_r_zero_vacuous {s n : ℕ} :
    ¬ (2 ^ (0 * s) ≤ n ∧ n < 2 ^ (0 * (s + 1))) := by
  simp
  omega

/-- At `r = 0` and `1 ≤ s`, the Brauer upper-bound formula `(0 + 1) * s + 2 ^ 0 - 2` evaluates to
`s - 1`, which differs from `2 * s`. -/
theorem not_brauerAnalogue_r_zero_formula {s : ℕ} (hs : 1 ≤ s) :
    (0 + 1) * s + 2 ^ 0 - 2 ≠ 2 * s := by
  omega

/-- Sharpness of excluding `(r, s) = (1, 0)` in the Brauer-analogue conjecture: `n = 1` lies in
`[2 ^ 0, 2 ^ 1)`, yet `binaryComplexity 1 = 1 > 0 = (1 + 1) * 0 + 2 ^ 1 - 2`. -/
theorem not_brauerAnalogue_at_r_one_s_zero :
    2 ^ (1 * 0) ≤ 1 ∧ 1 < 2 ^ (1 * (0 + 1)) ∧
      ¬ (binaryComplexity 1 ≤ (1 + 1) * 0 + 2 ^ 1 - 2) := by
  simp

/-- Verified `s = 0` base case of the Brauer-analogue conjecture: for `2 ≤ r` and `1 ≤ n < 2 ^ r`,
we have `binaryComplexity n ≤ 2 ^ r - 2`. -/
theorem brauerAnalogue_of_s_eq_zero {r n : ℕ} (hr : 2 ≤ r) (hn1 : 1 ≤ n) (hn2 : n < 2 ^ r) :
    binaryComplexity n ≤ 2 ^ r - 2 := by
  rcases eq_or_lt_of_le (show n ≤ 2 ^ r - 1 by omega) with rfl | hlt
  · have h4 : 4 ≤ 2 ^ r := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    have hsplit : 2 ^ r - 1 = 2 + (2 ^ r - 3) := by omega
    have hpos : 1 ≤ 2 ^ r - 3 := by omega
    have hcomp := binaryComplexity_add_le (by decide : 1 ≤ 2) hpos
    rw [← hsplit, binaryComplexity_two] at hcomp
    have hself := binaryComplexity_le_self (2 ^ r - 3)
    omega
  · exact (binaryComplexity_le_self n).trans (by omega)

/-- Strict separation between binary complexity and Mahler–Popken integer complexity for every
`2 ≤ n` (as illustrated in Figure 1): `‖n‖₂ < ‖n‖`. -/
theorem binaryComplexity_lt_integerComplexity {n : ℕ} (hn : 2 ≤ n) :
    binaryComplexity n < Nat.integerComplexity n := by
  have htree : ∀ e : Nat.AddMulExpr, e.IsUnary → 2 ≤ e.eval →
      ∃ e' : Nat.AddMulExpr, IsMAry 2 e' ∧ e'.eval = e.eval ∧ e'.leafCount < e.leafCount := by
    intro e he heval
    induction e with
    | leaf val =>
      rw [Nat.AddMulExpr.isUnary_leaf] at he
      subst he
      simp only [Nat.AddMulExpr.eval_leaf] at heval
      omega
    | add e₁ e₂ ih₁ ih₂ =>
      obtain ⟨he₁, he₂⟩ := (Nat.AddMulExpr.isUnary_add e₁ e₂).mp he
      rcases le_or_gt 2 e₁.eval with h1 | h1
      · obtain ⟨e₁', hm₁, hv₁, hl₁⟩ := ih₁ he₁ h1
        exact ⟨.add e₁' e₂,
          by simp [hm₁, (isMAry_one_iff_isUnary.mpr he₂).mono (by decide : 1 ≤ 2)],
          by simp [hv₁], by simp only [Nat.AddMulExpr.leafCount_add]; omega⟩
      · rcases le_or_gt 2 e₂.eval with h2 | h2
        · obtain ⟨e₂', hm₂, hv₂, hl₂⟩ := ih₂ he₂ h2
          exact ⟨.add e₁ e₂',
            by simp [hm₂, (isMAry_one_iff_isUnary.mpr he₁).mono (by decide : 1 ≤ 2)],
            by simp [hv₂], by simp only [Nat.AddMulExpr.leafCount_add]; omega⟩
        · have hev₁ : e₁.eval = 1 := by have := he₁.one_le_eval; omega
          have hev₂ : e₂.eval = 1 := by have := he₂.one_le_eval; omega
          have hl₁ := e₁.one_le_leafCount
          have hl₂ := e₂.one_le_leafCount
          exact ⟨.leaf 2, by simp, by simp [hev₁, hev₂],
            by simp only [Nat.AddMulExpr.leafCount_leaf, Nat.AddMulExpr.leafCount_add]; omega⟩
    | mul e₁ e₂ ih₁ ih₂ =>
      obtain ⟨he₁, he₂⟩ := (Nat.AddMulExpr.isUnary_mul e₁ e₂).mp he
      have hne1 : 2 ≤ e₁.eval ∨ 2 ≤ e₂.eval := by
        by_contra h
        push Not at h
        have hv₁ : e₁.eval = 1 := by have := he₁.one_le_eval; omega
        have hv₂ : e₂.eval = 1 := by have := he₂.one_le_eval; omega
        simp only [Nat.AddMulExpr.eval_mul, hv₁, hv₂, mul_one] at heval
        omega
      rcases hne1 with h1 | h2
      · obtain ⟨e₁', hm₁, hv₁, hl₁⟩ := ih₁ he₁ h1
        exact ⟨.mul e₁' e₂,
          by simp [hm₁, (isMAry_one_iff_isUnary.mpr he₂).mono (by decide : 1 ≤ 2)],
          by simp [hv₁], by simp only [Nat.AddMulExpr.leafCount_mul]; omega⟩
      · obtain ⟨e₂', hm₂, hv₂, hl₂⟩ := ih₂ he₂ h2
        exact ⟨.mul e₁ e₂',
          by simp [hm₂, (isMAry_one_iff_isUnary.mpr he₁).mono (by decide : 1 ≤ 2)],
          by simp [hv₂], by simp only [Nat.AddMulExpr.leafCount_mul]; omega⟩
  obtain ⟨e, he, heval, hleaf⟩ := Nat.exists_isUnary_eval_eq_and_leafCount_eq (by omega : 1 ≤ n)
  obtain ⟨e', hm', hv', hl'⟩ := htree e he (by omega)
  have hle := binaryComplexity_le_of_isMAry hm'
  rw [hv', heval] at hle
  omega

/-- Selfridge's lower bound `3 * Real.logb 3 n ≤ ‖n‖` does not hold for `‖n‖₂`: already at
`n = 2`, `3 * Real.logb 3 2 > 1 = binaryComplexity 2`. -/
theorem not_three_mul_logb_three_le_binaryComplexity_two :
    ¬ (3 * Real.logb 3 (2 : ℝ) ≤ (binaryComplexity 2 : ℝ)) := by
  have hpow : (3 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (by norm_num) hpow
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3), Real.logb_pow] at hlog
  push_cast at hlog
  rw [binaryComplexity_two, Nat.cast_one]
  linarith

/-- Non-vacuous Brauer-type asymptotic reduction for binary complexity: if `binaryComplexity`
satisfies an eventual base-`2^r` Brauer upper bound `(r + 1) * s + C` for arbitrarily large `r`
and sufficiently large `s`, then `binaryComplexity n / Real.logb 2 n → 1` as `n → ∞`. -/
theorem tendsto_binaryComplexity_div_logb_two_of_asymptotic_brauer :
    (∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ S C : ℕ, ∀ s ≥ S, ∀ n : ℕ,
      2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) → binaryComplexity n ≤ (r + 1) * s + C) →
      Filter.Tendsto (fun n : ℕ ↦ (binaryComplexity n : ℝ) / Real.logb 2 (n : ℝ))
        Filter.atTop (nhds 1) :=
  tendsto_div_logb_two_of_asymptotic_brauer_bound (fun _ hn ↦ logb_two_le_binaryComplexity hn)

end Papers.arxiv_2403_20073

end
