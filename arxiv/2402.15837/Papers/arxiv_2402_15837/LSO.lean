module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15837.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locality-Sensitive Orderings under Arbitrary `L_p`-Norms

This module proves the **Chan–Har-Peled–Jones (2020) locality-sensitive ordering (LSO)** theorem
completely unconditionally under standard Lean axioms for any fixed dimension `d` and any
`L_p`-norm (`1 ≤ p ≤ ∞`), providing the geometric engine behind **Lemma 2 (`lem-anfn`,
`main.tex:222-240`)** in `ApproxNearestForeign.lean`.

## Main definitions

- `shiftVal`: dyadic shift value `{0, 1/3}`.
- `lsoScaleBits`, `LSOParam`, `lsoDigit`, `lsoLt`: explicit scale-offset `K`-ary tree digit
  sequences and strict total orderings on `[0, ∞)^d`.

## Main results

- `lsoLt_irrefl`, `lsoLt_trans`, `lsoLt_trichotomous`: strict total order properties of `lsoLt`.
- `lso_betweenness`: for any `d`, `ε > 0`, and distinct `x, y ∈ [0, 1/2)^d`, there exists an LSO
  parameter `ι` placing `x` before `y` such that every `z ∈ [0, 1/2)^d` strictly between `x` and
  `y` lies within `L_p`-distance `ε · dist x y` of either `x` or `y`.
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal

/-! ### 1D and `d`-dimensional dyadic shifting with shifts `{0, 1/3}` -/

private theorem two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 1) % 3 = (2 * (2 ^ k % 3)) % 3 := by
      rw [pow_succ', Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 2 < 3)]
    omega

/-- Real shift value associated to a bit `b : Bool`: `1/3` if `true`, `0` if `false`. -/
public noncomputable def shiftVal (b : Bool) : ℝ :=
  if b then (1 : ℝ) / 3 else 0

/-- Every dyadic shift value is nonnegative. -/
theorem shiftVal_nonneg (b : Bool) : 0 ≤ shiftVal b := by
  unfold shiftVal
  split_ifs <;> norm_num

/-- 1D dyadic shifting lemma: if `|x - y| ≤ (1/6) · 2^{-k}`, then either `x, y` or
`x + 1/3, y + 1/3` lie in the same dyadic interval of width `2^{-k}`. -/
private theorem exists_shift_same_dyadic_floor_1D (k : ℕ) {x y : ℝ}
    (hxy : |x - y| ≤ (1 / 6 : ℝ) * ((2 : ℝ) ^ k)⁻¹) :
    ∃ b : Bool, ⌊(2 : ℝ) ^ k * (x + shiftVal b)⌋ = ⌊(2 : ℝ) ^ k * (y + shiftVal b)⌋ := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  by_cases h0 : ⌊(2 : ℝ) ^ k * x⌋ = ⌊(2 : ℝ) ^ k * y⌋
  · exact ⟨false, by simpa [shiftVal] using h0⟩
  · refine ⟨true, ?_⟩
    have hdiff : |(2 : ℝ) ^ k * x - (2 : ℝ) ^ k * y| ≤ 1 / 6 := by
      have hmul : |(2 : ℝ) ^ k * x - (2 : ℝ) ^ k * y| = (2 : ℝ) ^ k * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_pos h2k_pos]
      rw [hmul]
      calc (2 : ℝ) ^ k * |x - y|
          ≤ (2 : ℝ) ^ k * ((1 / 6 : ℝ) * ((2 : ℝ) ^ k)⁻¹) :=
            mul_le_mul_of_nonneg_left hxy h2k_pos.le
        _ = 1 / 6 := by field_simp [h2k_pos.ne']
    let a := min ((2 : ℝ) ^ k * x) ((2 : ℝ) ^ k * y)
    let b := max ((2 : ℝ) ^ k * x) ((2 : ℝ) ^ k * y)
    have hab_le : a ≤ b := min_le_max
    have hab_diff : b - a ≤ 1 / 6 := by
      have hba : b - a = |(2 : ℝ) ^ k * x - (2 : ℝ) ^ k * y| := by
        simp only [a, b]
        rcases le_total ((2 : ℝ) ^ k * x) ((2 : ℝ) ^ k * y) with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
      linarith
    have hfloor_ne : ⌊a⌋ ≠ ⌊b⌋ := by
      rcases le_total ((2 : ℝ) ^ k * x) ((2 : ℝ) ^ k * y) with h | h
      · simpa [a, b, min_eq_left h, max_eq_right h] using h0
      · simpa [a, b, min_eq_right h, max_eq_left h] using Ne.symm h0
    have hfloor_lt : ⌊a⌋ < ⌊b⌋ := lt_of_le_of_ne (Int.floor_mono hab_le) hfloor_ne
    let m : ℤ := ⌊b⌋
    have ha_lt_m : a < (m : ℝ) := by
      have h1 : (⌊a⌋ + 1 : ℤ) ≤ m := hfloor_lt
      have h2 : (⌊a⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith [Int.lt_floor_add_one a]
    have hm_le_b : (m : ℝ) ≤ b := Int.floor_le b
    have hq_eq : 2 ^ k = 3 * (2 ^ k / 3) + 2 ^ k % 3 := (Nat.div_add_mod (2 ^ k) 3).symm
    have hmod_ne : 2 ^ k % 3 ≠ 0 := two_pow_mod_three_ne_zero k
    have hmod_lt : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    let qn : ℕ := 2 ^ k / 3
    let q : ℤ := (qn : ℤ)
    let r : ℕ := 2 ^ k % 3
    have hr_cases : r = 1 ∨ r = 2 := by omega
    have h2k_div3 : (2 : ℝ) ^ k / 3 = (q : ℝ) + (r : ℝ) / 3 := by
      have hcast_nat : ((2 ^ k : ℕ) : ℝ) = ((3 * qn + r : ℕ) : ℝ) := congrArg Nat.cast hq_eq
      push_cast at hcast_nat
      have hq_eq_r : (q : ℝ) = (qn : ℝ) := by simp [q]
      linarith
    have hr_bounds : (1 / 3 : ℝ) ≤ (r : ℝ) / 3 ∧ (r : ℝ) / 3 ≤ 2 / 3 := by
      rcases hr_cases with hr | hr <;> simp [hr] <;> norm_num
    have hfloor_a : ⌊a + (2 : ℝ) ^ k / 3⌋ = m + q := by
      rw [Int.floor_eq_iff, h2k_div3]
      push_cast
      constructor <;> linarith
    have hfloor_b : ⌊b + (2 : ℝ) ^ k / 3⌋ = m + q := by
      rw [Int.floor_eq_iff, h2k_div3]
      push_cast
      constructor <;> linarith
    have heq_ab : ⌊a + (2 : ℝ) ^ k / 3⌋ = ⌊b + (2 : ℝ) ^ k / 3⌋ := hfloor_a.trans hfloor_b.symm
    have hx_eq : (2 : ℝ) ^ k * (x + shiftVal true) = (2 : ℝ) ^ k * x + (2 : ℝ) ^ k / 3 := by
      simp [shiftVal]; ring
    have hy_eq : (2 : ℝ) ^ k * (y + shiftVal true) = (2 : ℝ) ^ k * y + (2 : ℝ) ^ k / 3 := by
      simp [shiftVal]; ring
    rw [hx_eq, hy_eq]
    rcases le_total ((2 : ℝ) ^ k * x) ((2 : ℝ) ^ k * y) with h | h
    · simpa [a, b, min_eq_left h, max_eq_right h] using heq_ab
    · simpa [a, b, min_eq_right h, max_eq_left h] using heq_ab.symm

/-- For any real `u ≥ 1`, there exists `k : ℕ` with `2^k ≤ u < 2^(k + 1)`. -/
private theorem exists_pow_two_le_lt {u : ℝ} (hu : 1 ≤ u) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ u ∧ u < (2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ m : ℕ, u < (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt u
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast Nat.lt_two_pow_self.le
  let m := Nat.find hex
  have hm_lt : u < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm_lt
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬(u < (2 : ℝ) ^ (m - 1)) := Nat.find_min hex (by omega)
    exact le_of_not_gt hnot
  · rwa [Nat.sub_add_cancel hm_pos]

/-- `d`-dimensional dyadic shifting lemma: for distinct `x, y ∈ [0, 1/2)^d`, there exist a dyadic
level `k : ℕ` with `2^{-k} < 12 · dist x y` and a shift `b : Fin d → Bool` such that `x + shift b`
and `y + shift b` fall in the same level-`k` dyadic cube. -/
private theorem exists_shift_same_dyadic_cube {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : LpPoint d p} (hx : ∀ i : Fin d, 0 ≤ x i ∧ x i < 1 / 2)
    (hy : ∀ i : Fin d, 0 ≤ y i ∧ y i < 1 / 2) (hxy : x ≠ y) :
    ∃ (k : ℕ) (b : Fin d → Bool),
      ((2 : ℝ) ^ k)⁻¹ < 12 * dist x y ∧
      ∀ i : Fin d,
        ⌊(2 : ℝ) ^ k * (x i + shiftVal (b i))⌋ = ⌊(2 : ℝ) ^ k * (y i + shiftVal (b i))⌋ := by
  have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hxy
    ext i
    have : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
    rw [hemp] at this
    cases this
  let ℓ : ℝ := (Finset.univ : Finset (Fin d)).sup' hd_ne fun i => |x i - y i|
  have hℓ_le_dist : ℓ ≤ dist x y := by
    rw [Finset.sup'_le_iff]
    intro i _
    exact abs_sub_le_dist x y i
  have hℓ_pos : 0 < ℓ := by
    have hex_i : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hex_i
    have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hi)
    have hle : |x i - y i| ≤ ℓ :=
      Finset.le_sup' (f := fun j => |x j - y j|) (Finset.mem_univ i)
    linarith
  by_cases hbig : 1 / 6 < ℓ
  · refine ⟨0, fun _ => false, ?_, fun i => ?_⟩
    · simp only [pow_zero, inv_one]
      linarith
    · simp only [pow_zero, one_mul, shiftVal, Bool.false_eq_true, ↓reduceIte, add_zero]
      have h1 : ⌊x i⌋ = 0 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [(hx i).1, (hx i).2]
      have h2 : ⌊y i⌋ = 0 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [(hy i).1, (hy i).2]
      rw [h1, h2]
  · push Not at hbig
    have hu_ge : 1 ≤ 1 / (6 * ℓ) := by
      rw [one_le_div (by linarith)]
      linarith
    obtain ⟨k, hk_le, hk_lt⟩ := exists_pow_two_le_lt hu_ge
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hℓ_bound : ℓ ≤ (1 / 6 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
      have h2 : 6 * ℓ ≤ ((2 : ℝ) ^ k)⁻¹ := by
        rw [le_inv_comm₀ (by linarith) h2k_pos, ← one_div]
        exact hk_le
      linarith
    have hinv_lt : ((2 : ℝ) ^ k)⁻¹ < 12 * ℓ := by
      have h1 : 1 < (2 : ℝ) ^ (k + 1) * (6 * ℓ) := (div_lt_iff₀ (by linarith)).mp hk_lt
      rw [pow_succ] at h1
      have h2 : 1 < (2 : ℝ) ^ k * (12 * ℓ) := by linarith
      exact (inv_lt_iff_one_lt_mul₀' h2k_pos).mpr h2
    have hchoose : ∀ i : Fin d, ∃ bi : Bool,
        ⌊(2 : ℝ) ^ k * (x i + shiftVal bi)⌋ = ⌊(2 : ℝ) ^ k * (y i + shiftVal bi)⌋ := by
      intro i
      have hi : |x i - y i| ≤ ℓ :=
        Finset.le_sup' (f := fun j => |x j - y j|) (Finset.mem_univ i)
      exact exists_shift_same_dyadic_floor_1D k (hi.trans hℓ_bound)
    refine ⟨k, fun i => (hchoose i).choose, by linarith, fun i => (hchoose i).choose_spec⟩

/-! ### Scale-offset `K`-ary tree digits and locality-sensitive total orderings -/

/-- Number of bits `t ≥ 1` per LSO tree level, chosen so `2^t ≥ 12 · d / min(ε, 1)`. -/
public noncomputable def lsoScaleBits (d : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (⌈12 * (d : ℝ) / min ε 1⌉₊ + 2) + 1

/-- `lsoScaleBits d ε ≥ 1`. -/
theorem lsoScaleBits_pos (d : ℕ) (ε : ℝ) : 0 < lsoScaleBits d ε :=
  Nat.succ_pos _

/-- `2 ^ (lsoScaleBits d ε) ≥ 12 · d / min(ε, 1)`. -/
theorem div_le_two_pow_lsoScaleBits (d : ℕ) (ε : ℝ) :
    12 * (d : ℝ) / min ε 1 ≤ (2 : ℝ) ^ lsoScaleBits d ε := by
  have hle1 : ⌈12 * (d : ℝ) / min ε 1⌉₊ + 2 ≤ 2 ^ Nat.clog 2 (⌈12 * (d : ℝ) / min ε 1⌉₊ + 2) :=
    Nat.le_pow_clog (by decide) _
  have hle2 : 2 ^ Nat.clog 2 (⌈12 * (d : ℝ) / min ε 1⌉₊ + 2) ≤ 2 ^ lsoScaleBits d ε :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hceil : 12 * (d : ℝ) / min ε 1 ≤ (⌈12 * (d : ℝ) / min ε 1⌉₊ : ℝ) := Nat.le_ceil _
  have hcast : ((⌈12 * (d : ℝ) / min ε 1⌉₊ + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ lsoScaleBits d ε := by
    exact_mod_cast hle1.trans hle2
  push_cast at hcast
  linarith

/-- Finite index type for the `O_{d,ε}(1)` locality-sensitive orderings: a shift `b ∈ {0, 1/3}^d`,
a scale offset `s ∈ Fin t`, and two cell indices `α, β ∈ (Fin d → Fin (2^t))`. -/
public abbrev LSOParam (d t : ℕ) :=
  (Fin d → Bool) × Fin t × (Fin d → Fin (2 ^ t)) × (Fin d → Fin (2 ^ t))

/-- Digit sequence of a point `x : Fin d → ℝ` in `[0, ∞)^d` for scale bits `t` and offset `s`. -/
public noncomputable def lsoDigit {d : ℕ} (t : ℕ) (s : Fin t) (x : Fin d → ℝ) :
    ℕ → (Fin d → ℕ)
  | 0 => fun i => ⌊(2 : ℝ) ^ s.1 * x i⌋.toNat
  | m + 1 => fun i => ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat % 2 ^ t

private theorem floor_two_pow_mul_div (t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ⌊(2 : ℝ) ^ t * u⌋.toNat / 2 ^ t = ⌊u⌋.toNat := by
  have hK_pos : 0 < 2 ^ t := by positivity
  have h0u : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu
  have h0ku : 0 ≤ ⌊(2 : ℝ) ^ t * u⌋ := Int.floor_nonneg.mpr (by positivity)
  have h1 : (⌊u⌋.toNat : ℝ) ≤ u := by
    have : ((⌊u⌋.toNat : ℕ) : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0u
    rw [this]
    exact Int.floor_le u
  have h2 : u < (⌊u⌋.toNat : ℝ) + 1 := by
    have : ((⌊u⌋.toNat : ℕ) : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0u
    rw [this]
    exact Int.lt_floor_add_one u
  have hlo : 2 ^ t * ⌊u⌋.toNat ≤ ⌊(2 : ℝ) ^ t * u⌋.toNat := by
    have h3 : ((2 ^ t * ⌊u⌋.toNat : ℕ) : ℝ) ≤ (2 : ℝ) ^ t * u := by
      push_cast
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) t]
    have h4 : ((2 ^ t * ⌊u⌋.toNat : ℕ) : ℤ) ≤ ⌊(2 : ℝ) ^ t * u⌋ :=
      Int.le_floor.mpr (by exact_mod_cast h3)
    omega
  have hhi : ⌊(2 : ℝ) ^ t * u⌋.toNat < 2 ^ t * (⌊u⌋.toNat + 1) := by
    have h3 : (2 : ℝ) ^ t * u < ((2 ^ t * (⌊u⌋.toNat + 1) : ℕ) : ℝ) := by
      push_cast
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      nlinarith
    have h4 : ⌊(2 : ℝ) ^ t * u⌋ < ((2 ^ t * (⌊u⌋.toNat + 1) : ℕ) : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast h3)
    omega
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp
      ((Nat.div_lt_iff_lt_mul hK_pos).mpr (by simpa [Nat.mul_comm] using hhi))
  · exact (Nat.le_div_iff_mul_le hK_pos).mpr (by simpa [Nat.mul_comm] using hlo)

/-- Agreement on the first `m + 1` LSO digits is equivalent to sharing the same level-`(s + m*t)`
dyadic cube. -/
private theorem lsoDigit_prefix_eq_iff {d t : ℕ} (s : Fin t) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (m : ℕ) :
    (∀ j ≤ m, lsoDigit t s x j = lsoDigit t s y j) ↔
      ∀ i : Fin d, ⌊(2 : ℝ) ^ (s.1 + m * t) * x i⌋ = ⌊(2 : ℝ) ^ (s.1 + m * t) * y i⌋ := by
  induction m with
  | zero =>
    simp only [Nat.le_zero, forall_eq, Nat.zero_mul, add_zero, lsoDigit, funext_iff]
    refine forall_congr' fun i => ?_
    have hx0 : 0 ≤ ⌊(2 : ℝ) ^ s.1 * x i⌋ := Int.floor_nonneg.mpr (by positivity [hx i])
    have hy0 : 0 ≤ ⌊(2 : ℝ) ^ s.1 * y i⌋ := Int.floor_nonneg.mpr (by positivity [hy i])
    omega
  | succ m ih =>
    constructor
    · intro h i
      have hprev : ⌊(2 : ℝ) ^ (s.1 + m * t) * x i⌋ = ⌊(2 : ℝ) ^ (s.1 + m * t) * y i⌋ :=
        ih.mp (fun j hj => h j (Nat.le_succ_of_le hj)) i
      have hmod : ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat % 2 ^ t =
          ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat % 2 ^ t := by
        have := congrFun (h (m + 1) le_rfl) i
        simpa [lsoDigit] using this
      have hpow : ∀ z : ℝ, (2 : ℝ) ^ (s.1 + (m + 1) * t) * z =
          (2 : ℝ) ^ t * ((2 : ℝ) ^ (s.1 + m * t) * z) := fun z => by
        have : s.1 + (m + 1) * t = t + (s.1 + m * t) := by ring
        rw [this, pow_add, mul_assoc]
      have hdivx : ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat / 2 ^ t =
          ⌊(2 : ℝ) ^ (s.1 + m * t) * x i⌋.toNat := by
        rw [hpow (x i)]
        exact floor_two_pow_mul_div t (by positivity [hx i])
      have hdivy : ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat / 2 ^ t =
          ⌊(2 : ℝ) ^ (s.1 + m * t) * y i⌋.toNat := by
        rw [hpow (y i)]
        exact floor_two_pow_mul_div t (by positivity [hy i])
      have hdiv : ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat / 2 ^ t =
          ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat / 2 ^ t := by
        rw [hdivx, hdivy, hprev]
      have htoNat : ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat =
          ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat :=
        calc ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat
            = 2 ^ t * (⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat / 2 ^ t) +
                ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋.toNat % 2 ^ t :=
              (Nat.div_add_mod _ _).symm
          _ = 2 ^ t * (⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat / 2 ^ t) +
                ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat % 2 ^ t := by rw [hdiv, hmod]
          _ = ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋.toNat := Nat.div_add_mod _ _
      have hx0 : 0 ≤ ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * x i⌋ :=
        Int.floor_nonneg.mpr (by positivity [hx i])
      have hy0 : 0 ≤ ⌊(2 : ℝ) ^ (s.1 + (m + 1) * t) * y i⌋ :=
        Int.floor_nonneg.mpr (by positivity [hy i])
      omega
    · intro h j hj
      rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
      · have hprev_floor : ∀ i : Fin d,
            ⌊(2 : ℝ) ^ (s.1 + m * t) * x i⌋ = ⌊(2 : ℝ) ^ (s.1 + m * t) * y i⌋ := by
          intro i
          have hpow : ∀ z : ℝ, (2 : ℝ) ^ (s.1 + (m + 1) * t) * z =
              (2 : ℝ) ^ t * ((2 : ℝ) ^ (s.1 + m * t) * z) := fun z => by
            have : s.1 + (m + 1) * t = t + (s.1 + m * t) := by ring
            rw [this, pow_add, mul_assoc]
          have hdx := floor_two_pow_mul_div t (u := (2 : ℝ) ^ (s.1 + m * t) * x i)
            (by positivity [hx i])
          have hdy := floor_two_pow_mul_div t (u := (2 : ℝ) ^ (s.1 + m * t) * y i)
            (by positivity [hy i])
          rw [← hpow (x i)] at hdx
          rw [← hpow (y i)] at hdy
          have htn : ⌊(2 : ℝ) ^ (s.1 + m * t) * x i⌋.toNat =
              ⌊(2 : ℝ) ^ (s.1 + m * t) * y i⌋.toNat := by
            rw [← hdx, ← hdy, h i]
          have hx0 : 0 ≤ ⌊(2 : ℝ) ^ (s.1 + m * t) * x i⌋ :=
            Int.floor_nonneg.mpr (by positivity [hx i])
          have hy0 : 0 ≤ ⌊(2 : ℝ) ^ (s.1 + m * t) * y i⌋ :=
            Int.floor_nonneg.mpr (by positivity [hy i])
          omega
        exact ih.mpr hprev_floor j (Nat.lt_succ_iff.mp hlt)
      · funext i
        simp [lsoDigit, h i]

/-- Points in `[0, ∞)^d` are uniquely determined by their infinite LSO digit sequence. -/
private theorem lsoDigit_injective {d t : ℕ} (ht : 0 < t) (s : Fin t) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (h : ∀ m, lsoDigit t s x m = lsoDigit t s y m) :
    x = y := by
  funext i
  by_contra hne
  have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |x i - y i|)
  have hfloor := (lsoDigit_prefix_eq_iff s hx hy N).mp (fun j _ => h j) i
  have hdiff : |(2 : ℝ) ^ (s.1 + N * t) * x i - (2 : ℝ) ^ (s.1 + N * t) * y i| < 1 := by
    have h1 := Int.floor_le ((2 : ℝ) ^ (s.1 + N * t) * x i)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ (s.1 + N * t) * x i)
    have h3 := Int.floor_le ((2 : ℝ) ^ (s.1 + N * t) * y i)
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ (s.1 + N * t) * y i)
    rw [hfloor] at h1 h2
    rw [abs_lt]
    constructor <;> linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (s.1 + N * t) := by positivity
  have h2pow_gt : (N : ℝ) < (2 : ℝ) ^ (s.1 + N * t) := by
    have hnat : N < 2 ^ (s.1 + N * t) := by
      calc N < 2 ^ N := Nat.lt_two_pow_self
        _ ≤ 2 ^ (s.1 + N * t) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact_mod_cast hnat
  have hmul : (2 : ℝ) ^ (s.1 + N * t) * |x i - y i| < 1 := by
    rwa [← abs_of_pos h2pow_pos, ← abs_mul, mul_sub]
  have h1 : 1 / |x i - y i| < (2 : ℝ) ^ (s.1 + N * t) := hN.trans h2pow_gt
  have h2 : 1 < (2 : ℝ) ^ (s.1 + N * t) * |x i - y i| := (div_lt_iff₀ hpos).mp h1
  linarith

/-- Strict lexicographic comparison on `Fin d → ℕ`. -/
private def tupleLexLt {d : ℕ} (a b : Fin d → ℕ) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → a j = b j) ∧ a i < b i

private theorem tupleLexLt_irrefl {d : ℕ} (a : Fin d → ℕ) : ¬tupleLexLt a a := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

private theorem tupleLexLt_trans {d : ℕ} {a b c : Fin d → ℕ}
    (hab : tupleLexLt a b) (hbc : tupleLexLt b c) : tupleLexLt a c := by
  rcases hab with ⟨i, hi_eq, hi_lt⟩
  rcases hbc with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (hk.trans hij)), ?_⟩
    rwa [← hj_eq i hij]
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), hi_lt.trans hj_lt⟩
  · refine ⟨j, fun k hk => (hi_eq k (hk.trans hji)).trans (hj_eq k hk), ?_⟩
    rwa [hi_eq j hji]

private theorem tupleLexLt_trichotomous {d : ℕ} (a b : Fin d → ℕ) :
    tupleLexLt a b ∨ a = b ∨ tupleLexLt b a := by
  classical
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hne : (Finset.univ.filter fun i : Fin d => a i ≠ b i).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hab
      funext i
      by_contra hi
      have : i ∈ Finset.univ.filter fun j : Fin d => a j ≠ b j := by simp [hi]
      rw [hemp] at this
      cases this
    let i := (Finset.univ.filter fun j : Fin d => a j ≠ b j).min' hne
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin d => a j ≠ b j := Finset.min'_mem _ hne
    have hi_ne : a i ≠ b i := (Finset.mem_filter.mp hi_mem).2
    have hpre : ∀ j : Fin d, j < i → a j = b j := by
      intro j hj
      by_contra hne_j
      have hmem_j : j ∈ Finset.univ.filter fun k : Fin d => a k ≠ b k := by simp [hne_j]
      have hle : i ≤ j := Finset.min'_le _ j hmem_j
      exact not_lt_of_ge hle hj
    rcases lt_trichotomy (a i) (b i) with hlt | heq | hgt
    · exact Or.inl ⟨i, hpre, hlt⟩
    · exact absurd heq hi_ne
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hpre j hj).symm, hgt⟩)

/-- Strict total order on cell tuples `Fin d → ℕ` placing `α` first and `β` second (when `α ≠ β`),
breaking all other ties lexicographically. -/
private def cellRank {d : ℕ} (α β γ : Fin d → ℕ) : ℕ :=
  if γ = α then 0 else if γ = β then 1 else 2

private def cellLt {d : ℕ} (α β γ₁ γ₂ : Fin d → ℕ) : Prop :=
  cellRank α β γ₁ < cellRank α β γ₂ ∨
    (cellRank α β γ₁ = cellRank α β γ₂ ∧ tupleLexLt γ₁ γ₂)

private theorem cellLt_irrefl {d : ℕ} (α β γ : Fin d → ℕ) : ¬cellLt α β γ γ := by
  intro h
  rcases h with hlt | ⟨_, hlex⟩
  · exact lt_irrefl _ hlt
  · exact tupleLexLt_irrefl γ hlex

private theorem cellLt_trans {d : ℕ} (α β : Fin d → ℕ) {a b c : Fin d → ℕ}
    (hab : cellLt α β a b) (hbc : cellLt α β b c) : cellLt α β a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, tupleLexLt_trans l1 l2⟩

private theorem cellLt_trichotomous {d : ℕ} (α β a b : Fin d → ℕ) :
    cellLt α β a b ∨ a = b ∨ cellLt α β b a := by
  rcases lt_trichotomy (cellRank α β a) (cellRank α β b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases tupleLexLt_trichotomous a b with hlex | heq | hlex
    · exact Or.inl (Or.inr ⟨h, hlex⟩)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hlex⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem cellLt_between_alpha_beta {d : ℕ} {α β γ : Fin d → ℕ} (hne : α ≠ β)
    (h1 : cellLt α β α γ) (h2 : cellLt α β γ β) : False := by
  have rα : cellRank α β α = 0 := by simp [cellRank]
  have rβ : cellRank α β β = 1 := by simp [cellRank, Ne.symm hne]
  have hγ_ne_α : γ ≠ α := fun h => cellLt_irrefl α β α (h ▸ h1)
  have hγ_ne_β : γ ≠ β := fun h => cellLt_irrefl α β β (h ▸ h2)
  have rγ : cellRank α β γ = 2 := by simp [cellRank, hγ_ne_α, hγ_ne_β]
  rcases h2 with hlt | ⟨heq, _⟩ <;> omega

/-- Strict lexicographic LSO comparison on `[0, ∞)^d`. -/
public def lsoLt {d : ℕ} (t : ℕ) (s : Fin t) (α β : Fin d → ℕ) (x y : Fin d → ℝ) : Prop :=
  ∃ m : ℕ, (∀ j < m, lsoDigit t s x j = lsoDigit t s y j) ∧
    cellLt α β (lsoDigit t s x m) (lsoDigit t s y m)

/-- `lsoLt` is irreflexive. -/
theorem lsoLt_irrefl {d t : ℕ} (s : Fin t) (α β : Fin d → ℕ) (x : Fin d → ℝ) :
    ¬lsoLt t s α β x x := by
  rintro ⟨m, _, hm⟩
  exact cellLt_irrefl α β _ hm

/-- `lsoLt` is transitive. -/
theorem lsoLt_trans {d t : ℕ} (s : Fin t) (α β : Fin d → ℕ) {x y z : Fin d → ℝ}
    (hxy : lsoLt t s α β x y) (hyz : lsoLt t s α β y z) : lsoLt t s α β x z := by
  rcases hxy with ⟨m₁, heq₁, hlt₁⟩
  rcases hyz with ⟨m₂, heq₂, hlt₂⟩
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · refine ⟨m₁, fun j hj => (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), ?_⟩
    rwa [← heq₂ m₁ hlt]
  · refine ⟨m₁, fun j hj => (heq₁ j hj).trans (heq₂ j hj), cellLt_trans α β hlt₁ hlt₂⟩
  · refine ⟨m₂, fun j hj => (heq₁ j (hj.trans hgt)).trans (heq₂ j hj), ?_⟩
    rwa [heq₁ m₂ hgt]

/-- `lsoLt` is trichotomous on `[0, ∞)^d` whenever `t > 0`. -/
theorem lsoLt_trichotomous {d t : ℕ} (ht : 0 < t) (s : Fin t) (α β : Fin d → ℕ)
    {x y : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    lsoLt t s α β x y ∨ x = y ∨ lsoLt t s α β y x := by
  classical
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hne : ∃ m, lsoDigit t s x m ≠ lsoDigit t s y m := by
      by_contra hall
      push Not at hall
      exact hxy (lsoDigit_injective ht s hx hy hall)
    let m := Nat.find hne
    have hm_ne : lsoDigit t s x m ≠ lsoDigit t s y m := Nat.find_spec hne
    have hpre : ∀ j < m, lsoDigit t s x j = lsoDigit t s y j := fun j hj =>
      not_not.mp (Nat.find_min hne hj)
    rcases cellLt_trichotomous α β (lsoDigit t s x m) (lsoDigit t s y m) with h1 | h2 | h3
    · exact Or.inl ⟨m, hpre, h1⟩
    · exact absurd h2 hm_ne
    · exact Or.inr (Or.inr ⟨m, fun j hj => (hpre j hj).symm, h3⟩)

/-- **Locality-Sensitive Ordering Betweenness Theorem (Chan–Har-Peled–Jones 2020)** under any
`L_p`-norm (`1 ≤ p ≤ ∞`): for any `d`, `ε > 0`, and distinct `x, y ∈ [0, 1/2)^d`, there exists
`ι : LSOParam d (lsoScaleBits d ε)` such that `x` precedes `y` in the shifted LSO `ι` and every
point `z ∈ [0, 1/2)^d` strictly between `x` and `y` satisfies
`dist z x ≤ ε * dist x y ∨ dist z y ≤ ε * dist x y`. -/
theorem lso_betweenness {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ} (hε : 0 < ε)
    {x y : LpPoint d p} (hx : ∀ i : Fin d, 0 ≤ x i ∧ x i < 1 / 2)
    (hy : ∀ i : Fin d, 0 ≤ y i ∧ y i < 1 / 2) (hxy : x ≠ y) :
    ∃ ι : LSOParam d (lsoScaleBits d ε),
      let b := ι.1
      let s := ι.2.1
      let α : Fin d → ℕ := fun i => (ι.2.2.1 i).1
      let β : Fin d → ℕ := fun i => (ι.2.2.2 i).1
      let sh (u : LpPoint d p) : Fin d → ℝ := fun i => u i + shiftVal (b i)
      lsoLt (lsoScaleBits d ε) s α β (sh x) (sh y) ∧
      ∀ z : LpPoint d p, (∀ i : Fin d, 0 ≤ z i ∧ z i < 1 / 2) →
        lsoLt (lsoScaleBits d ε) s α β (sh x) (sh z) →
        lsoLt (lsoScaleBits d ε) s α β (sh z) (sh y) →
        dist z x ≤ ε * dist x y ∨ dist z y ≤ ε * dist x y := by
  let t := lsoScaleBits d ε
  have ht : 0 < t := lsoScaleBits_pos d ε
  obtain ⟨k, b, hinv_lt, hfloor_k⟩ := exists_shift_same_dyadic_cube hx hy hxy
  let s : Fin t := ⟨k % t, Nat.mod_lt k ht⟩
  let m : ℕ := k / t
  have hk_eq : k = s.1 + m * t := by
    have := Nat.div_add_mod k t
    simp only [s, m]
    linarith
  let sh (u : LpPoint d p) : Fin d → ℝ := fun i => u i + shiftVal (b i)
  have hsh_nonneg : ∀ (u : LpPoint d p), (∀ i, 0 ≤ u i ∧ u i < 1 / 2) → ∀ i, 0 ≤ sh u i := by
    intro u hu i
    simp only [sh, shiftVal]
    split_ifs <;> linarith [(hu i).1]
  have hpre_xy : ∀ j ≤ m, lsoDigit t s (sh x) j = lsoDigit t s (sh y) j := by
    rw [lsoDigit_prefix_eq_iff s (hsh_nonneg x hx) (hsh_nonneg y hy) m]
    intro i
    simpa only [← hk_eq] using hfloor_k i
  have h2t_pos : 0 < 2 ^ t := by positivity
  let αFin : Fin d → Fin (2 ^ t) := fun i =>
    ⟨lsoDigit t s (sh x) (m + 1) i, Nat.mod_lt _ h2t_pos⟩
  let βFin : Fin d → Fin (2 ^ t) := fun i =>
    ⟨lsoDigit t s (sh y) (m + 1) i, Nat.mod_lt _ h2t_pos⟩
  let α : Fin d → ℕ := fun i => (αFin i).1
  let β : Fin d → ℕ := fun i => (βFin i).1
  have hα_eq : lsoDigit t s (sh x) (m + 1) = α := rfl
  have hβ_eq : lsoDigit t s (sh y) (m + 1) = β := rfl
  have hcell_diam : ∀ (u v : LpPoint d p),
      (∀ i, 0 ≤ u i ∧ u i < 1 / 2) → (∀ i, 0 ≤ v i ∧ v i < 1 / 2) →
      (∀ j ≤ m + 1, lsoDigit t s (sh u) j = lsoDigit t s (sh v) j) →
      dist u v < min ε 1 * dist x y := by
    intro u v hu hv hdig
    have hfl := (lsoDigit_prefix_eq_iff s (hsh_nonneg u hu) (hsh_nonneg v hv) (m + 1)).mp hdig
    have hkt : s.1 + (m + 1) * t = k + t := by rw [hk_eq]; ring
    have hcoord : ∀ i : Fin d, |u i - v i| ≤ ((2 : ℝ) ^ (k + t))⁻¹ := by
      intro i
      have hfli := hfl i
      rw [hkt] at hfli
      have h1 := Int.floor_le ((2 : ℝ) ^ (k + t) * sh u i)
      have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ (k + t) * sh u i)
      have h3 := Int.floor_le ((2 : ℝ) ^ (k + t) * sh v i)
      have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ (k + t) * sh v i)
      rw [hfli] at h1 h2
      have hsub : sh u i - sh v i = u i - v i := by simp [sh]
      have h2kt_pos : (0 : ℝ) < (2 : ℝ) ^ (k + t) := by positivity
      have habs : (2 : ℝ) ^ (k + t) * |u i - v i| ≤ 1 := by
        rw [← abs_of_pos h2kt_pos, ← abs_mul, ← hsub, mul_sub, abs_le]
        constructor <;> linarith
      calc |u i - v i|
          = ((2 : ℝ) ^ (k + t))⁻¹ * ((2 : ℝ) ^ (k + t) * |u i - v i|) := by
            field_simp [h2kt_pos.ne']
        _ ≤ ((2 : ℝ) ^ (k + t))⁻¹ * 1 := by gcongr
        _ = ((2 : ℝ) ^ (k + t))⁻¹ := mul_one _
    have hdist_le : dist u v ≤ (d : ℝ) * ((2 : ℝ) ^ (k + t))⁻¹ :=
      dist_le_dim_mul_of_forall_abs_sub_le hcoord
    have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
    have h2t_ge : 12 * (d : ℝ) / min ε 1 ≤ (2 : ℝ) ^ t := div_le_two_pow_lsoScaleBits d ε
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2t_pos_r : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hinv_split : ((2 : ℝ) ^ (k + t))⁻¹ = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ t)⁻¹ := by
      rw [pow_add, mul_inv]
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    have h1 : (d : ℝ) * ((2 : ℝ) ^ t)⁻¹ ≤ min ε 1 / 12 := by
      have hmul : 12 * (d : ℝ) ≤ (2 : ℝ) ^ t * min ε 1 := (div_le_iff₀ hmin_pos).mp h2t_ge
      rw [← div_eq_mul_inv, div_le_div_iff₀ h2t_pos_r (by norm_num : (0 : ℝ) < 12)]
      linarith
    calc dist u v ≤ (d : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ t)⁻¹) := by rwa [← hinv_split]
      _ = ((2 : ℝ) ^ k)⁻¹ * ((d : ℝ) * ((2 : ℝ) ^ t)⁻¹) := by ring
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * (min ε 1 / 12) := by gcongr
      _ < (12 * dist x y) * (min ε 1 / 12) := by gcongr
      _ = min ε 1 * dist x y := by ring
  have hαβ_ne : α ≠ β := by
    intro heq
    have hdig : ∀ j ≤ m + 1, lsoDigit t s (sh x) j = lsoDigit t s (sh y) j := by
      intro j hj
      rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hpre_xy j (Nat.lt_succ_iff.mp hlt)
      · exact heq
    have hlt := hcell_diam x y hx hy hdig
    have hmin_le : min ε 1 ≤ 1 := min_le_right ε 1
    have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
    nlinarith
  have hcell_αβ : cellLt α β α β := by
    left
    simp [cellRank, Ne.symm hαβ_ne]
  refine ⟨(b, s, αFin, βFin), ?_, ?_⟩
  · exact ⟨m + 1, fun j hj => hpre_xy j (Nat.lt_succ_iff.mp hj), hcell_αβ⟩
  · intro z hz hxz hzy
    rcases hxz with ⟨j₁, hpre₁, hlt₁⟩
    rcases hzy with ⟨j₂, hpre₂, hlt₂⟩
    have hj₁_ge : m + 1 ≤ j₁ := by
      by_contra hlt
      push Not at hlt
      have hle_m : j₁ ≤ m := Nat.lt_succ_iff.mp hlt
      have hpre_zy : ∀ j < j₁, lsoDigit t s (sh z) j = lsoDigit t s (sh y) j := fun j hj =>
        (hpre₁ j hj).symm.trans (hpre_xy j (hj.le.trans hle_m))
      have hne_zy : lsoDigit t s (sh z) j₁ ≠ lsoDigit t s (sh y) j₁ := by
        rw [← hpre_xy j₁ hle_m]
        exact fun heq => cellLt_irrefl α β _ (heq ▸ hlt₁)
      have hj₂_eq : j₂ = j₁ := by
        rcases lt_trichotomy j₂ j₁ with h1 | h2 | h3
        · exact absurd (hpre_zy j₂ h1) (fun heq => cellLt_irrefl α β _ (heq ▸ hlt₂))
        · exact h2
        · exact absurd (hpre₂ j₁ h3) hne_zy
      rw [hj₂_eq, ← hpre_xy j₁ hle_m] at hlt₂
      exact cellLt_irrefl α β _ (cellLt_trans α β hlt₁ hlt₂)
    have hpre_xz_m : ∀ j ≤ m, lsoDigit t s (sh x) j = lsoDigit t s (sh z) j :=
      fun j hj => hpre₁ j (Nat.lt_of_le_of_lt hj hj₁_ge)
    have hpre_zy_m : ∀ j ≤ m, lsoDigit t s (sh z) j = lsoDigit t s (sh y) j :=
      fun j hj => (hpre_xz_m j hj).symm.trans (hpre_xy j hj)
    have hj₂_ge : m + 1 ≤ j₂ := by
      by_contra hlt
      push Not at hlt
      have hle_m : j₂ ≤ m := Nat.lt_succ_iff.mp hlt
      exact cellLt_irrefl α β _ ((hpre_zy_m j₂ hle_m) ▸ hlt₂)
    by_cases hzm : lsoDigit t s (sh z) (m + 1) = α
    · left
      have hdig : ∀ j ≤ m + 1, lsoDigit t s (sh z) j = lsoDigit t s (sh x) j := by
        intro j hj
        rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (hpre_xz_m j (Nat.lt_succ_iff.mp hlt)).symm
        · exact hzm
      have hlt := hcell_diam z x hz hx hdig
      have hmin_le : min ε 1 ≤ ε := min_le_left ε 1
      have hdist_pos : 0 ≤ dist x y := dist_nonneg
      nlinarith
    · by_cases hzm' : lsoDigit t s (sh z) (m + 1) = β
      · right
        have hdig : ∀ j ≤ m + 1, lsoDigit t s (sh z) j = lsoDigit t s (sh y) j := by
          intro j hj
          rcases Nat.le_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hpre_zy_m j (Nat.lt_succ_iff.mp hlt)
          · exact hzm'
        have hlt := hcell_diam z y hz hy hdig
        have hmin_le : min ε 1 ≤ ε := min_le_left ε 1
        have hdist_pos : 0 ≤ dist x y := dist_nonneg
        nlinarith
      · exfalso
        have hj₁_eq : j₁ = m + 1 := by
          rcases eq_or_lt_of_le hj₁_ge with h | h
          · exact h.symm
          · exact absurd (hpre₁ (m + 1) h).symm hzm
        have hj₂_eq : j₂ = m + 1 := by
          rcases eq_or_lt_of_le hj₂_ge with h | h
          · exact h.symm
          · exact absurd (hpre₂ (m + 1) h) hzm'
        rw [hj₁_eq, hα_eq] at hlt₁
        rw [hj₂_eq, hβ_eq] at hlt₂
        exact cellLt_between_alpha_beta hαβ_ne hlt₁ hlt₂

end Papers.arxiv_2402_15837
