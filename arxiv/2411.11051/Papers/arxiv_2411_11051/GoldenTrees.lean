module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berry Schoenmakers, "Amortized Analysis of
   Leftist Heaps", arXiv:2411.11051, https://arxiv.org/abs/2411.11051, DOI:
   https://doi.org/10.1007/978-3-031-75783-9_3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2411_11051.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hofstadter's G-Sequence and Golden Trees (Section 6)

This module formalizes the combinatorial and analytic foundations of Section 6 of Berry
Schoenmakers, *Amortized Analysis of Leftist Heaps*
(`arXiv:2411.11051`), including self-contained proofs of the cited golden-tree lemmas from
Schoenmakers (1997):

- Hofstadter's G-sequence `L(n)` (`hofstadterL`) and `R(n) = n - L(n)` (`hofstadterR`), their
  exact floor formulas `L(n) = ⌊(n + 1) / φ⌋` and `R(n) = ⌊(n + 1) / φ^2⌋`, monotonicity,
  `L(n) ≥ R(n)`, and asymptotic ratio `L(n) / R(n) → φ`.
- Golden trees `G_n` (`goldenTree`), their correspondence with Fibonacci trees at `n = F_{k+2} - 1`,
  weight-biasedness and rank-biasedness, and the self-recreating identity
  `G_{L(n)} ⋈_u G_{R(n)} = G_n` (`umeld_goldenTree`).
- Exact Fibonacci characterizations of `†G_n` and `†G_{L(n)} + †G_{R(n)}`, together with the sharp
  `c = 3 / 2 < 2` lower bounds `rank_goldenTree_meld_lower` and `rank_goldenTree_delmin_lower`.
-/

public section

namespace Papers.arxiv_2411_11051

/-! ## Hofstadter's G-sequence `L(n)` and `R(n) = n - L(n)` -/

/-- Auxiliary computable recursion for Hofstadter's G-sequence carrying the invariant `L(n) ≤ n`. -/
private def hofstadterLAux : (n : ℕ) → {k : ℕ // k ≤ n}
  | 0 => ⟨0, le_rfl⟩
  | n + 1 =>
    let a := hofstadterLAux n
    let b := hofstadterLAux a.1
    ⟨n + 1 - b.1, Nat.sub_le _ _⟩
termination_by n => n
decreasing_by
  all_goals first | exact Nat.lt_succ_self _ | exact Nat.lt_succ_of_le a.2

/-- Hofstadter's G-sequence `L(0) = 0`, `L(n) = n - L(L(n - 1))` (OEIS A005206, Section 6). -/
def hofstadterL (n : ℕ) : ℕ :=
  (hofstadterLAux n).1

/-- Complementary sequence `R(n) = n - L(n)` (Section 6). -/
def hofstadterR (n : ℕ) : ℕ :=
  n - hofstadterL n

@[simp] theorem hofstadterL_zero : hofstadterL 0 = 0 := by
  rw [hofstadterL, hofstadterLAux]

theorem hofstadterL_succ (n : ℕ) :
    hofstadterL (n + 1) = n + 1 - hofstadterL (hofstadterL n) := by
  rw [hofstadterL]
  conv_lhs => rw [hofstadterLAux]
  simp only [hofstadterL]

theorem hofstadterL_le (n : ℕ) : hofstadterL n ≤ n :=
  (hofstadterLAux n).2

theorem hofstadterR_le (n : ℕ) : hofstadterR n ≤ n :=
  Nat.sub_le _ _

theorem hofstadterL_add_hofstadterR (n : ℕ) : hofstadterL n + hofstadterR n = n :=
  Nat.add_sub_of_le (hofstadterL_le n)

@[simp] theorem hofstadterR_zero : hofstadterR 0 = 0 := by
  simp [hofstadterR]

/-- For every `n ≥ 1`, `L(L(n - 1)) = R(n)`. -/
theorem hofstadterL_hofstadterL_pred {n : ℕ} (hn : 1 ≤ n) :
    hofstadterL (hofstadterL (n - 1)) = hofstadterR n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have h1 := hofstadterL_succ m
  have h2 := hofstadterL_le (hofstadterL m)
  have h3 := hofstadterL_le m
  rw [show 1 + m = m + 1 by omega, hofstadterR, h1]
  omega

/-- No positive integer multiple of `φ⁻¹` is a natural number. -/
private theorem nat_div_goldenRatio_ne_nat {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m : ℝ) / Real.goldenRatio ≠ (k : ℝ) := by
  intro heq
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hmk : (m : ℝ) = (k : ℝ) * Real.goldenRatio := (div_eq_iff hφ).mp heq
  have hk0 : k ≠ 0 := by
    intro hk
    subst hk
    simp only [Nat.cast_zero, zero_mul] at hmk
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    linarith
  have hrat : Real.goldenRatio = ((m : ℚ) / (k : ℚ) : ℝ) := by
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hmul : Real.goldenRatio * (k : ℝ) = (m : ℝ) := by linarith
    push_cast
    exact (eq_div_iff hk).mpr hmul
  exact Real.goldenRatio_irrational ⟨(m : ℚ) / (k : ℚ), by simpa using hrat.symm⟩

/-- Closed-form floor identity for Hofstadter's G-sequence: `L(n) = ⌊(n + 1) / φ⌋`. -/
theorem hofstadterL_eq_floor (n : ℕ) :
    hofstadterL n = Nat.floor (((n : ℝ) + 1) / Real.goldenRatio) := by
  let f : ℕ → ℕ := fun m => Nat.floor (((m : ℝ) + 1) / Real.goldenRatio)
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv_sum : 1 / Real.goldenRatio + 1 / Real.goldenRatio ^ 2 = 1 := by
    field_simp [ne_of_gt hφpos]
    ring_nf
    rw [h5]
    ring
  have hf0 : f 0 = 0 := by
    simp only [f, Nat.cast_zero, zero_add]
    exact Nat.floor_eq_zero.mpr ((div_lt_one hφpos).mpr hφ1)
  have hf_le : ∀ m, f m ≤ m := by
    intro m
    have hlt : ((m : ℝ) + 1) / Real.goldenRatio < (m : ℝ) + 1 := by
      rw [div_lt_iff₀ hφpos]
      nlinarith
    have hfl : f m < m + 1 := (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
    omega
  have hf_rec : ∀ m, f (m + 1) = m + 1 - f (f m) := by
    intro m
    set k : ℕ := f m
    set x : ℝ := ((m : ℝ) + 1) / Real.goldenRatio
    have hx_pos : 0 < x := div_pos (by positivity) hφpos
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
    have hk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hk_ne : x ≠ (k : ℝ) := by
      have := nat_div_goldenRatio_ne_nat (Nat.succ_pos m) k
      simpa [x, Nat.cast_succ] using this
    set α : ℝ := x - (k : ℝ)
    have hα_pos : 0 < α := sub_pos.mpr (lt_of_le_of_ne hk_le hk_ne.symm)
    have hα_lt : α < 1 := by linarith
    have hx1 : (((m + 1 : ℕ) : ℝ) + 1) / Real.goldenRatio =
        (k : ℝ) + (α + 1 / Real.goldenRatio) := by
      simp only [α, x, Nat.cast_succ]
      ring
    have hne1 : α + 1 / Real.goldenRatio ≠ 1 := by
      intro h1
      have hne := nat_div_goldenRatio_ne_nat (Nat.succ_pos (m + 1)) (k + 1)
      have heq : (((m + 1).succ : ℕ) : ℝ) / Real.goldenRatio = ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_succ, hx1, h1, Nat.cast_succ]
      exact hne heq
    have hkx : ((k : ℝ) + 1) / Real.goldenRatio =
        ((m + 1 : ℝ) - (k : ℝ)) + (1 / Real.goldenRatio - α * Real.goldenRatio) := by
      have h1 : (k : ℝ) = ((m : ℝ) + 1) / Real.goldenRatio - α := by simp only [α, x]; ring
      have h53 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
      rw [h1]
      field_simp [ne_of_gt hφpos]
      ring_nf
      rw [h5, h53]
      ring
    have hkm : k ≤ m + 1 := le_trans (hf_le m) (Nat.le_succ m)
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · -- Case 1: `α + 1 / φ < 1`, so `f (m + 1) = k` and `f k = m + 1 - k`.
      have hfm1 : f (m + 1) = k := by
        change Nat.floor ((((m + 1 : ℕ) : ℝ) + 1) / Real.goldenRatio) = k
        rw [Nat.floor_eq_iff (by positivity), hx1]
        have hinv_pos : 0 < 1 / Real.goldenRatio := div_pos zero_lt_one hφpos
        constructor <;> linarith
      have hαφ : α * Real.goldenRatio < 1 / Real.goldenRatio := by
        have : α < 1 / Real.goldenRatio ^ 2 := by linarith [hinv_sum]
        have hmul := mul_lt_mul_of_pos_right this hφpos
        have hsimp : 1 / Real.goldenRatio ^ 2 * Real.goldenRatio = 1 / Real.goldenRatio := by
          field_simp [ne_of_gt hφpos]
        linarith
      have hfk : f k = m + 1 - k := by
        change Nat.floor (((k : ℝ) + 1) / Real.goldenRatio) = m + 1 - k
        rw [Nat.floor_eq_iff (by positivity), hkx, Nat.cast_sub hkm, Nat.cast_add, Nat.cast_one]
        have hinv_lt : 1 / Real.goldenRatio < 1 := (div_lt_one hφpos).mpr hφ1
        have hαφ_pos : 0 < α * Real.goldenRatio := mul_pos hα_pos hφpos
        constructor <;> linarith
      rw [hfm1, hfk]
      omega
    · -- Case 2: `1 < α + 1 / φ`, so `f (m + 1) = k + 1` and `f k = m - k`.
      have hinv_lt : 1 / Real.goldenRatio < 1 := (div_lt_one hφpos).mpr hφ1
      have hfm1 : f (m + 1) = k + 1 := by
        change Nat.floor ((((m + 1 : ℕ) : ℝ) + 1) / Real.goldenRatio) = k + 1
        rw [Nat.floor_eq_iff (by positivity), hx1]
        push_cast
        constructor <;> linarith
      have hk_le_m : k ≤ m := hf_le m
      have hfk : f k = m - k := by
        change Nat.floor (((k : ℝ) + 1) / Real.goldenRatio) = m - k
        rw [Nat.floor_eq_iff (by positivity), hkx, Nat.cast_sub hk_le_m]
        have h1 : 1 + 1 / Real.goldenRatio = Real.goldenRatio := by
          field_simp [ne_of_gt hφpos]
          ring_nf
          rw [h5]
          ring
        have hrew : ((m : ℝ) + 1 - (k : ℝ)) + (1 / Real.goldenRatio - α * Real.goldenRatio) =
            ((m : ℝ) - (k : ℝ)) + Real.goldenRatio * (1 - α) := by
          linarith [h1]
        have hlow : 0 < Real.goldenRatio * (1 - α) := mul_pos hφpos (by linarith)
        have hhigh : Real.goldenRatio * (1 - α) < 1 := by
          have : 1 - α < 1 / Real.goldenRatio := by linarith
          have hmul := mul_lt_mul_of_pos_left this hφpos
          have hsimp : Real.goldenRatio * (1 / Real.goldenRatio) = 1 := by
            field_simp [ne_of_gt hφpos]
          linarith
        constructor <;> linarith
      rw [hfm1, hfk]
      omega
  change hofstadterL n = f n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hofstadterL_zero, hf0]
    | succ m =>
      rw [hofstadterL_succ, hf_rec]
      have h1 : hofstadterL m = f m := ih m (Nat.lt_succ_self m)
      have h2 : hofstadterL (f m) = f (f m) := ih (f m) (Nat.lt_succ_of_le (hf_le m))
      rw [h1, h2]

/-- Closed-form floor identity for `R(n)`: `R(n) = ⌊(n + 1) / φ^2⌋`. -/
theorem hofstadterR_eq_floor (n : ℕ) :
    hofstadterR n = Nat.floor (((n : ℝ) + 1) / Real.goldenRatio ^ 2) := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : ((n : ℝ) + 1) / Real.goldenRatio + ((n : ℝ) + 1) / Real.goldenRatio ^ 2 =
      (n : ℝ) + 1 := by
    field_simp [ne_of_gt hφpos]
    ring_nf
    rw [h5]
    ring
  set a : ℕ := Nat.floor (((n : ℝ) + 1) / Real.goldenRatio)
  have ha_le : (a : ℝ) ≤ ((n : ℝ) + 1) / Real.goldenRatio := Nat.floor_le (by positivity)
  have ha_lt : ((n : ℝ) + 1) / Real.goldenRatio < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha_ne : ((n : ℝ) + 1) / Real.goldenRatio ≠ (a : ℝ) := by
    have := nat_div_goldenRatio_ne_nat (Nat.succ_pos n) a
    simpa [Nat.cast_succ] using this
  have ha_lt' : (a : ℝ) < ((n : ℝ) + 1) / Real.goldenRatio := lt_of_le_of_ne ha_le ha_ne.symm
  have hL : hofstadterL n = a := hofstadterL_eq_floor n
  have ha_len : a ≤ n := hL ▸ hofstadterL_le n
  rw [hofstadterR, hL]
  symm
  rw [Nat.floor_eq_iff (by positivity), Nat.cast_sub ha_len]
  constructor <;> linarith

/-- `L(n)` is nondecreasing. -/
theorem hofstadterL_mono : Monotone hofstadterL := by
  intro m n hmn
  rw [hofstadterL_eq_floor, hofstadterL_eq_floor]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    (le_of_lt Real.goldenRatio_pos))

/-- `R(n)` is nondecreasing (Section 6, `[Sch97tight, Lemma 3]`). -/
theorem hofstadterR_mono : Monotone hofstadterR := by
  intro m n hmn
  rw [hofstadterR_eq_floor, hofstadterR_eq_floor]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    (le_of_lt (pow_pos Real.goldenRatio_pos 2)))

/-- `R(n) ≤ L(n)` for all `n` (Section 6, `[Sch97tight, Lemma 3]`). -/
theorem hofstadterR_le_hofstadterL (n : ℕ) : hofstadterR n ≤ hofstadterL n := by
  rw [hofstadterR_eq_floor, hofstadterL_eq_floor]
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  refine Nat.floor_mono ?_
  exact div_le_div_of_nonneg_left (by positivity) hφpos (by nlinarith)

/-- `L(n) ≥ 1` for all `n ≥ 1`. -/
theorem one_le_hofstadterL {n : ℕ} (hn : 1 ≤ n) : 1 ≤ hofstadterL n := by
  have h1 : hofstadterL 1 = 1 := by rw [hofstadterL_succ, hofstadterL_zero, hofstadterL_zero]
  exact h1 ▸ hofstadterL_mono hn

/-- `L(n) < n` for all `n ≥ 2`. -/
theorem hofstadterL_lt {n : ℕ} (hn : 2 ≤ n) : hofstadterL n < n := by
  have h2 : hofstadterR 2 = 1 := by
    have hL1 : hofstadterL 1 = 1 := by rw [hofstadterL_succ, hofstadterL_zero, hofstadterL_zero]
    have hL2 : hofstadterL 2 = 1 := by rw [hofstadterL_succ, hL1, hL1]
    simp [hofstadterR, hL2]
  have hR : 1 ≤ hofstadterR n := h2 ▸ hofstadterR_mono hn
  have := hofstadterL_add_hofstadterR n
  omega

/-- `R(n) < n` for all `n ≥ 1`. -/
theorem hofstadterR_lt {n : ℕ} (hn : 1 ≤ n) : hofstadterR n < n := by
  have h1 := one_le_hofstadterL hn
  have h2 := hofstadterL_add_hofstadterR n
  omega

/-- Step-1 bound: `L(n + 1) ≤ L(n) + 1`. -/
theorem hofstadterL_succ_le (n : ℕ) : hofstadterL (n + 1) ≤ hofstadterL n + 1 := by
  have hR : hofstadterR n ≤ hofstadterR (n + 1) := hofstadterR_mono (by omega)
  have h1 := hofstadterL_add_hofstadterR n
  have h2 := hofstadterL_add_hofstadterR (n + 1)
  omega

/-- Step-2 lower bound: `L(n) + 1 ≤ L(n + 2)` (since `2 / φ > 1`). -/
theorem hofstadterL_add_one_le_add_two (n : ℕ) : hofstadterL n + 1 ≤ hofstadterL (n + 2) := by
  rw [hofstadterL_eq_floor, hofstadterL_eq_floor]
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have h1 : (Nat.floor (((n : ℝ) + 1) / Real.goldenRatio) : ℝ) + 1 ≤
      (((n + 2 : ℕ) : ℝ) + 1) / Real.goldenRatio := by
    have hle : (Nat.floor (((n : ℝ) + 1) / Real.goldenRatio) : ℝ) ≤
        ((n : ℝ) + 1) / Real.goldenRatio := Nat.floor_le (by positivity)
    have hgap : 1 < (2 : ℝ) / Real.goldenRatio := (one_lt_div hφpos).mpr hφ2
    push_cast
    have hsplit : ((n : ℝ) + 2 + 1) / Real.goldenRatio =
        ((n : ℝ) + 1) / Real.goldenRatio + 2 / Real.goldenRatio := by ring
    linarith
  exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast h1)

/-- Key Hofstadter identity for golden-tree melding: `L(L(n) - 1) = R(n - 1)` for `n ≥ 1`. -/
theorem hofstadterL_hofstadterL_sub_one {n : ℕ} (hn : 1 ≤ n) :
    hofstadterL (hofstadterL n - 1) = hofstadterR (n - 1) := by
  have hmono : hofstadterL (n - 1) ≤ hofstadterL n := hofstadterL_mono (Nat.sub_le n 1)
  have hstep : hofstadterL n ≤ hofstadterL (n - 1) + 1 := by
    have := hofstadterL_succ_le (n - 1)
    rwa [Nat.sub_add_cancel hn] at this
  have hcases :
      hofstadterL n = hofstadterL (n - 1) + 1 ∨ hofstadterL n = hofstadterL (n - 1) := by
    omega
  rcases hcases with heq | heq
  · have hReq : hofstadterR n = hofstadterR (n - 1) := by
      have h1 := hofstadterL_add_hofstadterR n
      have h2 := hofstadterL_add_hofstadterR (n - 1)
      omega
    rw [heq, Nat.add_sub_cancel, hofstadterL_hofstadterL_pred hn, hReq]
  · have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have hL1 : hofstadterL 1 = 1 := by
        rw [hofstadterL_succ, hofstadterL_zero, hofstadterL_zero]
      rw [hL1, Nat.sub_self, hofstadterL_zero] at heq
      omega
    have hgap := hofstadterL_add_one_le_add_two (n - 2)
    rw [show n - 2 + 2 = n by omega] at hgap
    have hstep2 := hofstadterL_succ_le (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega] at hstep2
    have heq2 : hofstadterL n - 1 = hofstadterL (n - 2) := by omega
    rw [heq2, show n - 2 = (n - 1) - 1 by omega]
    exact hofstadterL_hofstadterL_pred (by omega)

/-- Companion Hofstadter identity: `R(L(n) - 1) = R(L(n - 1))` for `n ≥ 1`. -/
theorem hofstadterR_hofstadterL_sub_one {n : ℕ} (hn : 1 ≤ n) :
    hofstadterR (hofstadterL n - 1) = hofstadterR (hofstadterL (n - 1)) := by
  have h1 := hofstadterL_add_hofstadterR (hofstadterL n - 1)
  have h2 := hofstadterL_add_hofstadterR (hofstadterL (n - 1))
  have h3 := hofstadterL_hofstadterL_sub_one hn
  have h4 := hofstadterL_hofstadterL_pred hn
  have h5 := hofstadterL_add_hofstadterR n
  have h6 := hofstadterL_add_hofstadterR (n - 1)
  have hpos := one_le_hofstadterL hn
  omega

/-- Section 6 remark (`main.tex:576`): `L(n) / R(n) → φ` as `n → ∞`. -/
theorem tendsto_hofstadterL_div_hofstadterR :
    Filter.Tendsto (fun n : ℕ => (hofstadterL n : ℝ) / (hofstadterR n : ℝ))
      Filter.atTop (nhds Real.goldenRatio) := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ2pos : 0 < Real.goldenRatio ^ 2 := pow_pos hφpos 2
  have hL_lim : Filter.Tendsto (fun n : ℕ => (hofstadterL n : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (1 / Real.goldenRatio)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => 1 / Real.goldenRatio - 1 / ((n : ℝ) + 1))
      (h := fun _ => 1 / Real.goldenRatio) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    · refine Filter.Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : ((n : ℝ) + 1) / Real.goldenRatio - 1 < (hofstadterL n : ℝ) := by
        rw [hofstadterL_eq_floor]
        linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) / Real.goldenRatio)]
      have hrew : (1 / Real.goldenRatio - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
          ((n : ℝ) + 1) / Real.goldenRatio - 1 := by
        field_simp [ne_of_gt hpos]
      exact (le_div_iff₀ hpos).mpr (by linarith)
    · refine Filter.Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (hofstadterL n : ℝ) ≤ ((n : ℝ) + 1) / Real.goldenRatio := by
        rw [hofstadterL_eq_floor]; exact Nat.floor_le (by positivity)
      rw [div_le_iff₀ hpos]
      linarith [show 1 / Real.goldenRatio * ((n : ℝ) + 1) =
        ((n : ℝ) + 1) / Real.goldenRatio by ring]
  have hR_lim : Filter.Tendsto (fun n : ℕ => (hofstadterR n : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (1 / Real.goldenRatio ^ 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => 1 / Real.goldenRatio ^ 2 - 1 / ((n : ℝ) + 1))
      (h := fun _ => 1 / Real.goldenRatio ^ 2) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    · refine Filter.Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : ((n : ℝ) + 1) / Real.goldenRatio ^ 2 - 1 < (hofstadterR n : ℝ) := by
        rw [hofstadterR_eq_floor]
        linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) / Real.goldenRatio ^ 2)]
      have hrew : (1 / Real.goldenRatio ^ 2 - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
          ((n : ℝ) + 1) / Real.goldenRatio ^ 2 - 1 := by
        field_simp [ne_of_gt hpos]
      exact (le_div_iff₀ hpos).mpr (by linarith)
    · refine Filter.Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (hofstadterR n : ℝ) ≤ ((n : ℝ) + 1) / Real.goldenRatio ^ 2 := by
        rw [hofstadterR_eq_floor]; exact Nat.floor_le (by positivity)
      rw [div_le_iff₀ hpos]
      linarith [show 1 / Real.goldenRatio ^ 2 * ((n : ℝ) + 1) =
        ((n : ℝ) + 1) / Real.goldenRatio ^ 2 by ring]
  have hdiv := hL_lim.div hR_lim (ne_of_gt (div_pos zero_lt_one hφ2pos))
  have hval : (1 / Real.goldenRatio) / (1 / Real.goldenRatio ^ 2) = Real.goldenRatio := by
    field_simp [ne_of_gt hφpos]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  refine Filter.Eventually.of_forall fun n => ?_
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  change ((hofstadterL n : ℝ) / ((n : ℝ) + 1)) / ((hofstadterR n : ℝ) / ((n : ℝ) + 1)) =
    (hofstadterL n : ℝ) / (hofstadterR n : ℝ)
  exact div_div_div_cancel_right₀ hpos _ _

/-! ## Golden trees `G_n`, Fibonacci trees, and unlabeled meld (Section 6) -/

/-- Golden tree `G_n` of order `n` (Section 6, `[Sch97tight]`): `G_0 = ⟨⟩`,
`G_n = ⟨G_{L(n-1)}, G_{R(n-1)}⟩` for `n ≥ 1`. -/
def goldenTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () (goldenTree (hofstadterL n)) (goldenTree (hofstadterR n))
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (hofstadterL_le _)
    | exact Nat.lt_succ_of_le (hofstadterR_le _)

@[simp] theorem goldenTree_zero : goldenTree 0 = .nil := by
  rw [goldenTree]

theorem goldenTree_succ (n : ℕ) :
    goldenTree (n + 1) = .node () (goldenTree (hofstadterL n)) (goldenTree (hofstadterR n)) := by
  rw [goldenTree]

/-- `#G_n = n` for all `n` (Section 6). -/
@[simp] theorem numNodes_goldenTree (n : ℕ) : (goldenTree n).numNodes = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [goldenTree_succ, BinaryTree.numNodes,
        ih _ (Nat.lt_succ_of_le (hofstadterL_le m)),
        ih _ (Nat.lt_succ_of_le (hofstadterR_le m)),
        hofstadterL_add_hofstadterR]

/-- `|G_n| = n + 1` for all `n`. -/
@[simp] theorem numLeaves_goldenTree (n : ℕ) : (goldenTree n).numLeaves = n + 1 := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ, numNodes_goldenTree]

/-- Section 6: Every golden tree `G_n` is weight-biased. -/
theorem isWeightBiased_goldenTree (n : ℕ) : IsWeightBiased (goldenTree n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [goldenTree_succ]
      refine isWeightBiased_node_iff.mpr ⟨?_,
        ih _ (Nat.lt_succ_of_le (hofstadterL_le m)),
        ih _ (Nat.lt_succ_of_le (hofstadterR_le m))⟩
      rw [numNodes_goldenTree, numNodes_goldenTree]
      exact hofstadterR_le_hofstadterL m

/-- Section 6: `†G_n` is nondecreasing in `n`. -/
theorem rank_goldenTree_mono : Monotone (fun n => rank (goldenTree n)) := by
  suffices ∀ N : ℕ, ∀ m n : ℕ, m ≤ n → n ≤ N → rank (goldenTree m) ≤ rank (goldenTree n) from
    fun m n hmn => this n m n hmn le_rfl
  intro N
  induction N with
  | zero =>
    intro m n hmn hn
    have hm : m = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hm; subst hn0; exact le_rfl
  | succ N ih =>
    intro m n hmn hn
    cases m with
    | zero => simp
    | succ m' =>
      cases n with
      | zero => omega
      | succ n' =>
        rw [goldenTree_succ, goldenTree_succ, rank_node, rank_node]
        have hR : hofstadterR m' ≤ hofstadterR n' := hofstadterR_mono (by omega)
        have hRn : hofstadterR n' ≤ N := le_trans (hofstadterR_le n') (by omega)
        exact Nat.add_le_add_right (ih _ _ hR hRn) 1

/-- Section 6: Every golden tree `G_n` is rank-biased. -/
theorem isRankBiased_goldenTree (n : ℕ) : IsRankBiased (goldenTree n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [goldenTree_succ]
      refine isRankBiased_node_iff.mpr ⟨rank_goldenTree_mono (hofstadterR_le_hofstadterL m),
        ih _ (Nat.lt_succ_of_le (hofstadterL_le m)),
        ih _ (Nat.lt_succ_of_le (hofstadterR_le m))⟩

/-- Unlabeled Fibonacci tree of order `k` (Section 6, Knuth Section 6.2.1). -/
def fibTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | 1 => .node () .nil .nil
  | k + 2 => .node () (fibTree (k + 1)) (fibTree k)

/-- Helper: `L(F_{k+2} - 2) = F_{k+1} - 1` for `k ≥ 1`. -/
private theorem hofstadterL_fib_sub_two {k : ℕ} (hk : 1 ≤ k) :
    hofstadterL (Nat.fib (k + 2) - 2) = Nat.fib (k + 1) - 1 := by
  have hfib_ge : 2 ≤ Nat.fib (k + 2) := by
    calc 2 = Nat.fib 3 := by decide
      _ ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
  have hfib1_ge : 1 ≤ Nat.fib (k + 1) := by
    calc 1 = Nat.fib 2 := by decide
      _ ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
  rw [hofstadterL_eq_floor]
  have hnum : ((Nat.fib (k + 2) - 2 : ℕ) : ℝ) + 1 = (Nat.fib (k + 2) : ℝ) - 1 := by
    rw [Nat.cast_sub hfib_ge]; push_cast; ring
  rw [hnum]
  have hrec := Real.fib_succ_sub_goldenRatio_mul_fib (k + 1)
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hψneg : Real.goldenConj < 0 := Real.goldenConj_neg
  have hψgt : -1 < Real.goldenConj := Real.neg_one_lt_goldenConj
  have hψ_abs : |Real.goldenConj| < 1 := abs_lt.mpr ⟨hψgt, lt_trans hψneg zero_lt_one⟩
  have hψpow_abs : |Real.goldenConj ^ (k + 1)| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hψ_abs (by omega)
  have hψpow_lt1 : Real.goldenConj ^ (k + 1) < 1 := (abs_lt.mp hψpow_abs).2
  have hψ2 : Real.goldenConj ^ (k + 1) > 1 - Real.goldenRatio := by
    have hsum := Real.goldenRatio_add_goldenConj
    have hψle : Real.goldenConj ≤ Real.goldenConj ^ (k + 1) := by
      have habs : |Real.goldenConj ^ (k + 1)| ≤ |Real.goldenConj| := by
        rw [abs_pow]
        exact pow_le_of_le_one (abs_nonneg _) (le_of_lt hψ_abs) (by omega)
      rw [abs_of_neg hψneg] at habs
      linarith [(abs_le.mp habs).1]
    have hneq : Real.goldenConj ^ (k + 1) ≠ Real.goldenConj := by
      intro heq
      have hsq_lt : |Real.goldenConj ^ (k + 1)| < |Real.goldenConj| := by
        rw [abs_pow]
        have hpos_abs : 0 < |Real.goldenConj| := abs_pos.mpr Real.goldenConj_ne_zero
        calc |Real.goldenConj| ^ (k + 1)
            = |Real.goldenConj| ^ k * |Real.goldenConj| := pow_succ _ k
          _ < 1 * |Real.goldenConj| :=
              mul_lt_mul_of_pos_right (pow_lt_one₀ (abs_nonneg _) hψ_abs (by omega)) hpos_abs
          _ = |Real.goldenConj| := one_mul _
      rw [heq] at hsq_lt
      exact lt_irrefl _ hsq_lt
    linarith [lt_of_le_of_ne hψle hneq.symm]
  have hrew : ((Nat.fib (k + 2) : ℝ) - 1) / Real.goldenRatio =
      ((Nat.fib (k + 1) - 1 : ℕ) : ℝ) +
        (Real.goldenRatio + Real.goldenConj ^ (k + 1) - 1) / Real.goldenRatio := by
    rw [Nat.cast_sub hfib1_ge, Nat.cast_one]
    have hfib_eq : (Nat.fib (k + 2) : ℝ) =
        Real.goldenRatio * (Nat.fib (k + 1) : ℝ) + Real.goldenConj ^ (k + 1) := by
      linarith [hrec]
    rw [hfib_eq]
    have hne : Real.goldenRatio ≠ 0 := ne_of_gt hφpos
    calc (Real.goldenRatio * (Nat.fib (k + 1) : ℝ) + Real.goldenConj ^ (k + 1) - 1) /
          Real.goldenRatio
        = (Real.goldenRatio * ((Nat.fib (k + 1) : ℝ) - 1) +
            (Real.goldenRatio + Real.goldenConj ^ (k + 1) - 1)) / Real.goldenRatio := by ring
      _ = ((Nat.fib (k + 1) : ℝ) - 1) +
            (Real.goldenRatio + Real.goldenConj ^ (k + 1) - 1) / Real.goldenRatio := by
          rw [add_div, mul_div_cancel_left₀ _ hne]
  rw [Nat.floor_eq_iff (by
    have : (1 : ℝ) ≤ (Nat.fib (k + 2) : ℝ) := by exact_mod_cast le_trans (by norm_num) hfib_ge
    exact div_nonneg (by linarith) (le_of_lt hφpos)), hrew]
  constructor
  · have hpos_num : 0 ≤ Real.goldenRatio + Real.goldenConj ^ (k + 1) - 1 := by linarith
    linarith [div_nonneg hpos_num (le_of_lt hφpos)]
  · have hlt_num : Real.goldenRatio + Real.goldenConj ^ (k + 1) - 1 < Real.goldenRatio := by
      linarith
    have hlt_div : (Real.goldenRatio + Real.goldenConj ^ (k + 1) - 1) / Real.goldenRatio < 1 :=
      (div_lt_one hφpos).mpr hlt_num
    linarith

/-- Section 6 (`main.tex:571–573`): Golden trees form a supersequence of Fibonacci trees:
`G_{F_{k+2} - 1} = fibTree k` for all `k ≥ 0`. -/
theorem goldenTree_fib (k : ℕ) : goldenTree (Nat.fib (k + 2) - 1) = fibTree k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [fibTree]
    | 1 =>
      rw [show Nat.fib 3 - 1 = 1 by decide, goldenTree_succ, hofstadterL_zero, hofstadterR_zero,
        goldenTree_zero, fibTree]
    | k + 2 =>
      have hge : 2 ≤ Nat.fib (k + 4) := by
        calc 2 = Nat.fib 3 := by decide
          _ ≤ Nat.fib (k + 4) := Nat.fib_mono (by omega)
      have hL : hofstadterL (Nat.fib (k + 4) - 2) = Nat.fib (k + 3) - 1 := by
        simpa [Nat.add_assoc] using hofstadterL_fib_sub_two (k := k + 2) (by omega)
      have hR : hofstadterR (Nat.fib (k + 4) - 2) = Nat.fib (k + 2) - 1 := by
        have hsum := hofstadterL_add_hofstadterR (Nat.fib (k + 4) - 2)
        have hfib : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
        have h1 : 1 ≤ Nat.fib (k + 2) := by
          calc 1 = Nat.fib 2 := by decide
            _ ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
        have h2 : 1 ≤ Nat.fib (k + 3) := by
          calc 1 = Nat.fib 2 := by decide
            _ ≤ Nat.fib (k + 3) := Nat.fib_mono (by omega)
        omega
      have heq4 : k + 2 + 2 = k + 4 := by omega
      have heq3 : k + 1 + 2 = k + 3 := by omega
      rw [heq4, show Nat.fib (k + 4) - 1 = (Nat.fib (k + 4) - 2) + 1 by omega, goldenTree_succ,
        hL, hR, fibTree, ← heq3, ih (k + 1) (by omega), ih k (by omega)]

/-- Unlabeled meld `⋈_u` from Section 6 (`main.tex:584–587`):
`⟨⟩ ⋈_u ⟨⟩ = ⟨⟩`, `⟨t, u⟩ ⋈_u y = ⟨y ⋈_u u, t⟩`. -/
def umeld : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .nil, .nil => .nil
  | .node () t u, y => .node () (umeld y u) t
  | .nil, .node () t u => .node () (umeld .nil u) t
termination_by x y => x.numNodes + y.numNodes

/-- Section 6 (`[Sch97tight, Lemma 7]`, `main.tex:590`): Self-recreating property of golden trees:
`G_{L(n)} ⋈_u G_{R(n)} = G_n` for all `n`. -/
theorem umeld_goldenTree (n : ℕ) :
    umeld (goldenTree (hofstadterL n)) (goldenTree (hofstadterR n)) = goldenTree n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [hofstadterL_zero, hofstadterR_zero, goldenTree_zero, umeld]
    | succ m =>
      have hpos : 1 ≤ hofstadterL (m + 1) := one_le_hofstadterL (Nat.succ_pos m)
      have hL_eq : hofstadterL (m + 1) = (hofstadterL (m + 1) - 1) + 1 := by omega
      have hL1 := hofstadterL_hofstadterL_sub_one (n := m + 1) (Nat.succ_pos m)
      have hR1 := hofstadterR_hofstadterL_sub_one (n := m + 1) (Nat.succ_pos m)
      have hP := hofstadterL_hofstadterL_pred (n := m + 1) (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hL1 hR1 hP
      rw [hL_eq, goldenTree_succ, umeld, hL1, hR1, ← hP,
        ih (hofstadterL m) (Nat.lt_succ_of_le (hofstadterL_le m)), goldenTree_succ]

/-! ## Exact Fibonacci rank characterization and `c = 3 / 2` lower bounds -/

/-- Identity `F_{n+2} - φ^2 F_n = ψ^n` derived from Mathlib's `fib_succ_sub_goldenRatio_mul_fib`. -/
private theorem fib_add_two_sub_goldenRatio_sq_mul_fib (n : ℕ) :
    (Nat.fib (n + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib n : ℝ) = Real.goldenConj ^ n := by
  have h1 := Real.fib_succ_sub_goldenRatio_mul_fib n
  have h2 : (Nat.fib (n + 2) : ℝ) = (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_add_two
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  nlinarith

/-- For `m ≥ 1`, `0 < ψ^(2m) < 1`. -/
private theorem goldenConj_pow_two_mul_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 < Real.goldenConj ^ (2 * m) ∧ Real.goldenConj ^ (2 * m) < 1 := by
  have hψneg : Real.goldenConj < 0 := Real.goldenConj_neg
  have hψgt : -1 < Real.goldenConj := Real.neg_one_lt_goldenConj
  have hsq_pos : 0 < Real.goldenConj ^ 2 := sq_pos_of_neg hψneg
  have hsq_lt : Real.goldenConj ^ 2 < 1 := by nlinarith
  rw [pow_mul]
  exact ⟨pow_pos hsq_pos m, pow_lt_one₀ (le_of_lt hsq_pos) hsq_lt (by omega)⟩

/-- Exact Fibonacci characterization of `†G_n`: for all `n, k : ℕ`,
`†G_n = k ↔ F_{2k} ≤ n ∧ n < F_{2k+2}`. -/
theorem rank_goldenTree_eq_iff (n k : ℕ) :
    rank (goldenTree n) = k ↔ Nat.fib (2 * k) ≤ n ∧ n < Nat.fib (2 * k + 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => rw [goldenTree_zero, rank_nil]; decide
      | succ k' =>
        have hfib : 1 ≤ Nat.fib (2 * (k' + 1)) := by
          calc 1 = Nat.fib 2 := by decide
            _ ≤ Nat.fib (2 * (k' + 1)) := Nat.fib_mono (by omega)
        simp only [goldenTree_zero, rank_nil]
        constructor <;> intro h <;> omega
    | succ m =>
      cases k with
      | zero =>
        simp only [goldenTree_succ, rank_node, Nat.mul_zero, zero_add, Nat.fib_zero, Nat.fib_two]
        constructor <;> intro h <;> omega
      | succ k' =>
        rw [goldenTree_succ, rank_node, Nat.add_right_cancel_iff,
          ih (hofstadterR m) (Nat.lt_succ_of_le (hofstadterR_le m)) k', hofstadterR_eq_floor]
        have hφ2pos : 0 < Real.goldenRatio ^ 2 := pow_pos Real.goldenRatio_pos 2
        have hleft : Nat.fib (2 * k') ≤ Nat.floor (((m : ℝ) + 1) / Real.goldenRatio ^ 2) ↔
            Nat.fib (2 * (k' + 1)) ≤ m + 1 := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hφ2pos]
          cases k' with
          | zero =>
            simp only [Nat.mul_zero, zero_add, Nat.mul_one, Nat.fib_zero, Nat.fib_two,
              Nat.cast_zero, zero_mul]
            constructor <;> intro _
            · omega
            · positivity
          | succ j =>
            have hident := fib_add_two_sub_goldenRatio_sq_mul_fib (2 * (j + 1))
            have hψ := goldenConj_pow_two_mul_bounds (m := j + 1) (by omega)
            rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by omega]
            constructor
            · intro hle
              by_contra hlt
              have hle' : (m + 1 : ℝ) ≤ (Nat.fib (2 * (j + 1) + 2) : ℝ) - 1 := by
                have : m + 1 + 1 ≤ Nat.fib (2 * (j + 1) + 2) := by omega
                have hcast : ((m + 1 + 1 : ℕ) : ℝ) ≤ (Nat.fib (2 * (j + 1) + 2) : ℝ) := by
                  exact_mod_cast this
                push_cast at hcast; linarith
              linarith
            · intro hle
              have hcast : (Nat.fib (2 * (j + 1) + 2) : ℝ) ≤ (m : ℝ) + 1 := by
                exact_mod_cast hle
              linarith
        have hright : Nat.floor (((m : ℝ) + 1) / Real.goldenRatio ^ 2) < Nat.fib (2 * k' + 2) ↔
            m + 1 < Nat.fib (2 * (k' + 1) + 2) := by
          rw [Nat.floor_lt (by positivity), div_lt_iff₀ hφ2pos]
          have hident := fib_add_two_sub_goldenRatio_sq_mul_fib (2 * (k' + 1))
          have hψ := goldenConj_pow_two_mul_bounds (m := k' + 1) (by omega)
          rw [show 2 * k' + 2 = 2 * (k' + 1) by omega]
          constructor
          · intro hlt
            by_contra hge
            have hcast : (Nat.fib (2 * (k' + 1) + 2) : ℝ) ≤ (m : ℝ) + 1 := by
              exact_mod_cast (show Nat.fib (2 * (k' + 1) + 2) ≤ m + 1 by omega)
            linarith
          · intro hlt
            have hle' : (m : ℝ) + 1 ≤ (Nat.fib (2 * (k' + 1) + 2) : ℝ) - 1 := by
              have : m + 1 + 1 ≤ Nat.fib (2 * (k' + 1) + 2) := by omega
              have hcast : ((m + 1 + 1 : ℕ) : ℝ) ≤ (Nat.fib (2 * (k' + 1) + 2) : ℝ) := by
                exact_mod_cast this
              push_cast at hcast; linarith
            linarith
        exact and_congr hleft hright

/-- Forward half of the exact Fibonacci characterization of `†G_{L(n)} + †G_{R(n)}`. -/
private theorem rank_goldenTree_L_add_R_of_fib {n k : ℕ}
    (hlo : Nat.fib (k + 2) - 1 ≤ n) (hhi : n < Nat.fib (k + 3) - 1) :
    rank (goldenTree (hofstadterL n)) + rank (goldenTree (hofstadterR n)) = k := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ2pos : 0 < Real.goldenRatio ^ 2 := pow_pos hφpos 2
  have hψneg : Real.goldenConj < 0 := Real.goldenConj_neg
  have hψgt : -1 < Real.goldenConj := Real.neg_one_lt_goldenConj
  have hfib_pos : ∀ j, 2 ≤ j → 1 ≤ Nat.fib j := fun j hj =>
    le_trans (show 1 = Nat.fib 2 by decide).le (Nat.fib_mono hj)
  have hlo' : Nat.fib (k + 2) ≤ n + 1 := by
    have := hfib_pos (k + 2) (by omega); omega
  have hhi' : n + 1 < Nat.fib (k + 3) := by
    have := hfib_pos (k + 3) (by omega); omega
  have hloR : (Nat.fib (k + 2) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hlo'
  have hhiR : (n : ℝ) + 1 ≤ (Nat.fib (k + 3) : ℝ) - 1 := by
    have : n + 2 ≤ Nat.fib (k + 3) := by omega
    have hc : ((n + 2 : ℕ) : ℝ) ≤ (Nat.fib (k + 3) : ℝ) := by exact_mod_cast this
    push_cast at hc; linarith
  have hψ_odd : ∀ j : ℕ, -1 < Real.goldenConj ^ (2 * j + 1) ∧
      Real.goldenConj ^ (2 * j + 1) < 0 := by
    intro j
    have hpow : Real.goldenConj ^ (2 * j + 1) = Real.goldenConj ^ (2 * j) * Real.goldenConj :=
      pow_succ _ _
    have hev : 0 < Real.goldenConj ^ (2 * j) ∧ Real.goldenConj ^ (2 * j) ≤ 1 := by
      cases j with
      | zero => simp
      | succ j' =>
        have hb := goldenConj_pow_two_mul_bounds (m := j' + 1) (by omega)
        exact ⟨hb.1, le_of_lt hb.2⟩
    constructor <;> nlinarith [hpow, hev.1, hev.2, hψneg, hψgt]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · -- Even case: `k = 2 * m`.
    cases m with
    | zero =>
      have hn0 : n = 0 := by
        simp only [Nat.mul_zero, zero_add, Nat.fib_two, show Nat.fib 3 = 2 by decide] at hlo' hhi'
        omega
      subst hn0; simp
    | succ m' =>
      set m := m' + 1
      have hm : 1 ≤ m := Nat.succ_pos m'
      have hL_rk : rank (goldenTree (hofstadterL n)) = m := by
        rw [rank_goldenTree_eq_iff, hofstadterL_eq_floor]
        constructor
        · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hφpos]
          have h1 := Real.fib_succ_sub_goldenRatio_mul_fib (2 * m + 1)
          have hodd := hψ_odd m
          have hfib_step : (Nat.fib (2 * m) : ℝ) + 1 ≤ (Nat.fib (2 * m + 1) : ℝ) := by
            have hfm : 1 ≤ Nat.fib (2 * m - 1) := by
              calc 1 = Nat.fib 1 := by decide
                _ ≤ Nat.fib (2 * m - 1) := Nat.fib_mono (by omega)
            have hadd : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
              rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, Nat.fib_add_two,
                show 2 * m - 1 + 1 = 2 * m by omega]
            exact_mod_cast (by omega : Nat.fib (2 * m) + 1 ≤ Nat.fib (2 * m + 1))
          have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
          nlinarith [h1, hodd.1, hfib_step, hloR]
        · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hφpos]
          have h1 := Real.fib_succ_sub_goldenRatio_mul_fib (2 * m + 2)
          have hev := goldenConj_pow_two_mul_bounds (m := m + 1) (by omega)
          rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hev
          nlinarith [h1, hev.2, hhiR]
      have hR_rk : rank (goldenTree (hofstadterR n)) = m := by
        rw [rank_goldenTree_eq_iff, hofstadterR_eq_floor]
        constructor
        · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hφ2pos]
          have h1 := fib_add_two_sub_goldenRatio_sq_mul_fib (2 * m)
          have hev := goldenConj_pow_two_mul_bounds hm
          linarith
        · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hφ2pos]
          have h1 := fib_add_two_sub_goldenRatio_sq_mul_fib (2 * m + 1)
          have hodd := hψ_odd m
          have hfm : (Nat.fib (2 * m + 1) : ℝ) ≤ (Nat.fib (2 * m + 2) : ℝ) := by
            exact_mod_cast Nat.fib_mono (by omega)
          nlinarith [h1, hodd.2, hhiR, hφ2pos, hfm]
      omega
  · -- Odd case: `k = 2 * m + 1`.
    cases m with
    | zero =>
      have hn1 : n = 1 := by
        simp only [Nat.mul_zero, zero_add, show Nat.fib 3 = 2 by decide,
          show Nat.fib 4 = 3 by decide] at hlo' hhi'
        omega
      subst hn1
      have hL1 : hofstadterL 1 = 1 := by
        rw [hofstadterL_succ, hofstadterL_zero, hofstadterL_zero]
      have hR1 : hofstadterR 1 = 0 := by simp [hofstadterR, hL1]
      rw [hL1, hR1, goldenTree_succ, hofstadterL_zero, hofstadterR_zero, goldenTree_zero]
      rfl
    | succ m' =>
      set m := m' + 1
      have hm : 1 ≤ m := Nat.succ_pos m'
      have hL_rk : rank (goldenTree (hofstadterL n)) = m + 1 := by
        rw [rank_goldenTree_eq_iff, hofstadterL_eq_floor]
        constructor
        · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hφpos]
          have h1 := Real.fib_succ_sub_goldenRatio_mul_fib (2 * m + 2)
          have hev := goldenConj_pow_two_mul_bounds (m := m + 1) (by omega)
          rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hev ⊢
          linarith [h1, hev.1, hloR]
        · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hφpos]
          have h1 := Real.fib_succ_sub_goldenRatio_mul_fib (2 * m + 3)
          have hodd := hψ_odd (m + 1)
          rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at hodd
          have hfm : (Nat.fib (2 * m + 3) : ℝ) ≤ (Nat.fib (2 * (m + 1) + 2) : ℝ) := by
            exact_mod_cast Nat.fib_mono (by omega)
          nlinarith [h1, hodd.2, hhiR, hφpos, hfm]
      have hR_rk : rank (goldenTree (hofstadterR n)) = m := by
        rw [rank_goldenTree_eq_iff, hofstadterR_eq_floor]
        constructor
        · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hφ2pos]
          have h1 := fib_add_two_sub_goldenRatio_sq_mul_fib (2 * m + 1)
          have hodd := hψ_odd m
          have hfib_step : (Nat.fib (2 * m) : ℝ) + 1 ≤ (Nat.fib (2 * m + 1) : ℝ) := by
            have hfm : 1 ≤ Nat.fib (2 * m - 1) := by
              calc 1 = Nat.fib 1 := by decide
                _ ≤ Nat.fib (2 * m - 1) := Nat.fib_mono (by omega)
            have hadd : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
              rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, Nat.fib_add_two,
                show 2 * m - 1 + 1 = 2 * m by omega]
            exact_mod_cast (by omega : Nat.fib (2 * m) + 1 ≤ Nat.fib (2 * m + 1))
          have hφ2gt : 1 < Real.goldenRatio ^ 2 := by nlinarith [Real.one_lt_goldenRatio]
          nlinarith [h1, hodd.1, hfib_step, hloR]
        · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hφ2pos]
          have h1 := fib_add_two_sub_goldenRatio_sq_mul_fib (2 * m + 2)
          have hev := goldenConj_pow_two_mul_bounds (m := m + 1) (by omega)
          rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hev
          linarith [h1, hev.2, hhiR]
      omega

/-- Every `n : ℕ` belongs to a Fibonacci interval `[F_{k+2} - 1, F_{k+3} - 1)`. -/
private theorem exists_fib_interval (n : ℕ) :
    ∃ k : ℕ, Nat.fib (k + 2) - 1 ≤ n ∧ n < Nat.fib (k + 3) - 1 := by
  have hgrow : ∀ m : ℕ, m < Nat.fib (m + 3) - 1 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      have h1 : 1 ≤ Nat.fib (m + 2) := by
        calc 1 = Nat.fib 2 := by decide
          _ ≤ Nat.fib (m + 2) := Nat.fib_mono (by omega)
      have hadd : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      rw [show m + 1 + 3 = m + 4 by omega]
      omega
  have hex : ∃ k, n < Nat.fib (k + 3) - 1 := ⟨n, hgrow n⟩
  classical
  have hk : n < Nat.fib (Nat.find hex + 3) - 1 := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hk⟩
  cases hfind : Nat.find hex with
  | zero => simp
  | succ k' =>
    have hlt : k' < Nat.find hex := by omega
    have hnot := Nat.find_min hex hlt
    rw [show k' + 1 + 2 = k' + 3 by omega]
    omega

/-- Exact Fibonacci characterization of `†G_{L(n)} + †G_{R(n)}` for all `n, k : ℕ`. -/
theorem rank_goldenTree_L_add_R_eq_iff (n k : ℕ) :
    rank (goldenTree (hofstadterL n)) + rank (goldenTree (hofstadterR n)) = k ↔
      Nat.fib (k + 2) - 1 ≤ n ∧ n < Nat.fib (k + 3) - 1 := by
  constructor
  · intro heq
    obtain ⟨k', hlo, hhi⟩ := exists_fib_interval n
    have hk' := rank_goldenTree_L_add_R_of_fib hlo hhi
    have : k' = k := by omega
    subst this
    exact ⟨hlo, hhi⟩
  · intro ⟨hlo, hhi⟩
    exact rank_goldenTree_L_add_R_of_fib hlo hhi

/-- Elementary Fibonacci upper bound `F_{k+3} ≤ φ^(k + 3 / 2)` for all `k : ℕ`. -/
theorem fib_add_three_le_goldenRatio_rpow (k : ℕ) :
    (Nat.fib (k + 3) : ℝ) ≤ Real.goldenRatio ^ ((k : ℝ) + 3 / 2) := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hsqrt5 : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφgt : (1.6 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [zero_add, show Nat.fib 3 = 2 by decide, Nat.cast_ofNat, Nat.cast_zero]
      have hsq_le : (2 : ℝ) ^ (2 : ℕ) ≤ (Real.goldenRatio ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) := by
        have hrhs : (Real.goldenRatio ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = Real.goldenRatio ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hφpos)]
          norm_num
        rw [hrhs]
        have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
          calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
            _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [hsq]
            _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
            _ = 2 * Real.goldenRatio + 1 := by rw [hsq]; ring
        norm_num
        linarith
      nlinarith [Real.rpow_pos_of_pos hφpos ((3 : ℝ) / 2)]
    | 1 =>
      simp only [show 1 + 3 = 4 by omega, show Nat.fib 4 = 3 by decide, Nat.cast_ofNat,
        Nat.cast_one]
      have hsq_le : (3 : ℝ) ^ (2 : ℕ) ≤ (Real.goldenRatio ^ ((1 : ℝ) + 3 / 2)) ^ (2 : ℕ) := by
        have hrhs : (Real.goldenRatio ^ ((1 : ℝ) + 3 / 2)) ^ (2 : ℕ) =
            Real.goldenRatio ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hφpos)]
          norm_num
        rw [hrhs]
        have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
          calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
            _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [hsq]
            _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
            _ = 2 * Real.goldenRatio + 1 := by rw [hsq]; ring
        have h5 : Real.goldenRatio ^ 5 = 5 * Real.goldenRatio + 3 := by
          calc Real.goldenRatio ^ 5 = Real.goldenRatio ^ 2 * Real.goldenRatio ^ 3 := by ring
            _ = (Real.goldenRatio + 1) * (2 * Real.goldenRatio + 1) := by rw [hsq, h3]
            _ = 2 * Real.goldenRatio ^ 2 + 3 * Real.goldenRatio + 1 := by ring
            _ = 5 * Real.goldenRatio + 3 := by rw [hsq]; ring
        norm_num
        linarith
      nlinarith [Real.rpow_pos_of_pos hφpos ((1 : ℝ) + 3 / 2)]
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hfib : (Nat.fib (k + 2 + 3) : ℝ) =
          (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 1 + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      have hrpow : Real.goldenRatio ^ ((k : ℝ) + 3 / 2) +
          Real.goldenRatio ^ (((k + 1 : ℕ) : ℝ) + 3 / 2) =
          Real.goldenRatio ^ (((k + 2 : ℕ) : ℝ) + 3 / 2) := by
        have ha : Real.goldenRatio ^ (((k + 1 : ℕ) : ℝ) + 3 / 2) =
            Real.goldenRatio ^ ((k : ℝ) + 3 / 2) * Real.goldenRatio := by
          rw [← Real.rpow_add_one (ne_of_gt hφpos)]
          congr 1; push_cast; ring
        have hb : Real.goldenRatio ^ (((k + 2 : ℕ) : ℝ) + 3 / 2) =
            Real.goldenRatio ^ ((k : ℝ) + 3 / 2) * Real.goldenRatio ^ 2 := by
          rw [show Real.goldenRatio ^ 2 = Real.goldenRatio ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hφpos]
          congr 1; push_cast; ring
        rw [ha, hb, hsq]
        ring
      linarith

/-- Lower bound for melding `G_{L(n)}` and `G_{R(n)}` with constant `c = 3 / 2 < 2`. -/
theorem rank_goldenTree_meld_lower (n : ℕ) :
    Real.logb Real.goldenRatio
        (((goldenTree (hofstadterL n)).numLeaves : ℝ) +
          ((goldenTree (hofstadterR n)).numLeaves : ℝ)) - 3 / 2 ≤
      (rank (goldenTree (hofstadterL n)) + rank (goldenTree (hofstadterR n)) : ℝ) := by
  set k := rank (goldenTree (hofstadterL n)) + rank (goldenTree (hofstadterR n))
  have hlt := ((rank_goldenTree_L_add_R_eq_iff n k).mp rfl).2
  have hfib_pos : 1 ≤ Nat.fib (k + 3) := by
    calc 1 = Nat.fib 2 := by decide
      _ ≤ Nat.fib (k + 3) := Nat.fib_mono (by omega)
  have hle_fib : n + 2 ≤ Nat.fib (k + 3) := by omega
  have hsum_lv :
      ((goldenTree (hofstadterL n)).numLeaves : ℝ) +
        ((goldenTree (hofstadterR n)).numLeaves : ℝ) = (n : ℝ) + 2 := by
    rw [numLeaves_goldenTree, numLeaves_goldenTree]
    have hLR : (hofstadterL n : ℝ) + (hofstadterR n : ℝ) = (n : ℝ) := by
      exact_mod_cast hofstadterL_add_hofstadterR n
    push_cast; linarith
  rw [hsum_lv]
  have hbound : (n : ℝ) + 2 ≤ Real.goldenRatio ^ ((k : ℝ) + 3 / 2) :=
    le_trans (by exact_mod_cast hle_fib) (fib_add_three_le_goldenRatio_rpow k)
  have hlog : Real.logb Real.goldenRatio ((n : ℝ) + 2) ≤
      Real.logb Real.goldenRatio (Real.goldenRatio ^ ((k : ℝ) + 3 / 2)) :=
    Real.logb_le_logb_of_le Real.one_lt_goldenRatio (by positivity) hbound
  rw [Real.logb_rpow Real.goldenRatio_pos (ne_of_gt Real.one_lt_goldenRatio)] at hlog
  have hk_cast : (k : ℝ) = (rank (goldenTree (hofstadterL n)) : ℝ) +
      (rank (goldenTree (hofstadterR n)) : ℝ) := by
    simp only [k, Nat.cast_add]
  linarith

/-- Lower bound for `delmin` on `G_n` (`n ≥ 1`) with constant `c = 3 / 2 < 2`. -/
theorem rank_goldenTree_delmin_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.logb Real.goldenRatio ((goldenTree n).numLeaves : ℝ) - 3 / 2 ≤
      (rank (goldenTree (hofstadterL (n - 1))) + rank (goldenTree (hofstadterR (n - 1))) : ℝ) := by
  have hm := rank_goldenTree_meld_lower (n - 1)
  have hlv : ((goldenTree n).numLeaves : ℝ) =
      ((goldenTree (hofstadterL (n - 1))).numLeaves : ℝ) +
        ((goldenTree (hofstadterR (n - 1))).numLeaves : ℝ) := by
    rw [numLeaves_goldenTree, numLeaves_goldenTree, numLeaves_goldenTree]
    have hLR : (hofstadterL (n - 1) : ℝ) + (hofstadterR (n - 1) : ℝ) = (n : ℝ) - 1 := by
      have := hofstadterL_add_hofstadterR (n - 1)
      have hcast : ((hofstadterL (n - 1) + hofstadterR (n - 1) : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub hn] at hcast
      push_cast at hcast
      linarith
    push_cast; linarith
  rw [hlv]
  exact hm

end Papers.arxiv_2411_11051
