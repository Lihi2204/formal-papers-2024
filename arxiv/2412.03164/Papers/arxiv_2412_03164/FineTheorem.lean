module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.FineFormula
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine's Theorem Items 2–5 and Faure's Dyadic Extremizers

Formalizes Items 2, 3, 4, and 5 of Fine's Theorem 1 (`thm:fine`) together with the sharp
Béjian–Faure logarithmic bound and Faure's dyadic-block maximum (`lem 4.1`):

- **Item 2 & Béjian–Faure bound**: `walshLebesgueConst_le_log_div_add_one`
  (`L_n ≤ log n / (3 log 2) + 1`) and `walshLebesgueConst_isBigO_log` (`L_n = O(log n)`).
- **Item 3 (Cesàro average)**: `walshLebesgueConst_cesaro_sub_abs_le` and
  `walshLebesgueConst_cesaro_isBigO_one` (`(1/n) ∑_{k=1}^n L_k = log n / (4 log 2) + O(1)`).
- **Faure's extremizer & Item 4 (`limsup`)**: `faureExtremizer`,
  `walshLebesgueConst_le_faure_max`, `walshLebesgueConst_faureExtremizer`, and
  `walshLebesgueConst_limsup`.
- **Item 5 (Generating function)**: `walshLebesgueConst_genFun_complex`,
  `walshLebesgueConst_genFun_complex_from_zero`, `walshLebesgueConst_genFun_real`, and
  `walshLebesgueConst_genFun_real_from_zero`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), Theorem 1 Items 2–5
  (L83-96) and "Applications" (L137, L158).
-/

public section

namespace Papers.arxiv_2412_03164

open Filter Topology
open scoped BigOperators

/-! ### 1. Item 2 (`L_n = O(log n)`) and the Béjian–Faure Bound -/

/-- Coarse linear upper bound `L_n ≤ n` for every `n : ℕ`. -/
theorem walshLebesgueConst_le_self (n : ℕ) : walshLebesgueConst n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [walshLebesgueConst_one]; norm_num
    | k + 2 =>
      rcases Nat.even_or_odd' (k + 2) with ⟨m, hm | hm⟩
      · rw [hm, walshLebesgueConst_two_mul]
        exact (ih m (by omega)).trans (by exact_mod_cast (by omega : m ≤ 2 * m))
      · rw [hm, walshLebesgueConst_two_mul_add_one]
        have hm1 := ih m (by omega)
        have hm2 := ih (m + 1) (by omega)
        push_cast at hm2 ⊢
        linarith [show (m : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 by linarith]

private lemma walshLebesgueConst_two : walshLebesgueConst 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 by norm_num, walshLebesgueConst_two_mul, walshLebesgueConst_one]

private lemma walshLebesgueConst_three : walshLebesgueConst 3 = 3 / 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, walshLebesgueConst_two_mul_add_one,
    walshLebesgueConst_one, show (1 + 1 : ℕ) = 2 by norm_num, walshLebesgueConst_two]
  norm_num

private lemma walshLebesgueConst_four_mul_add_one (j : ℕ) :
    walshLebesgueConst (4 * j + 1) =
      (1 + walshLebesgueConst j + walshLebesgueConst (2 * j + 1)) / 2 := by
  rw [show 4 * j + 1 = 2 * (2 * j) + 1 by ring, walshLebesgueConst_two_mul_add_one,
    walshLebesgueConst_two_mul]

private lemma walshLebesgueConst_four_mul_add_three (j : ℕ) :
    walshLebesgueConst (4 * j + 3) =
      (1 + walshLebesgueConst (2 * j + 1) + walshLebesgueConst (j + 1)) / 2 := by
  rw [show 4 * j + 3 = 2 * (2 * j + 1) + 1 by ring, walshLebesgueConst_two_mul_add_one,
    show 2 * j + 1 + 1 = 2 * (j + 1) by ring, walshLebesgueConst_two_mul]

private lemma half_add_log_div_lt {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 8 * a * b < c ^ 2) :
    1 / 2 + (Real.log (a : ℝ) / (3 * Real.log 2) + Real.log (b : ℝ) / (3 * Real.log 2)) / 2 <
      Real.log (c : ℝ) / (3 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have h1 : 3 * Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ) =
      Real.log (8 * (a : ℝ) * (b : ℝ)) := by
    rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
      Real.log_mul (by positivity) hb0, Real.log_mul (by norm_num) ha0]
    norm_num
  have h2 : 2 * Real.log (c : ℝ) = Real.log ((c : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
  have hlt : 3 * Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ) < 2 * Real.log (c : ℝ) := by
    rw [h1, h2]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast h)
  have hdiv : (3 * Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ)) / (6 * Real.log 2) <
      Real.log (c : ℝ) / (3 * Real.log 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have heq : (3 * Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ)) / (6 * Real.log 2) =
      1 / 2 + (Real.log (a : ℝ) / (3 * Real.log 2) +
        Real.log (b : ℝ) / (3 * Real.log 2)) / 2 := by
    field_simp; ring
  linarith

/-- Sharp Béjian–Faure bound (`main.tex` L137, Théorème 3):
`L_n ≤ log n / (3 log 2) + 1` for every `n ≥ 1`. -/
theorem walshLebesgueConst_le_log_div_add_one {n : ℕ} (hn : 1 ≤ n) :
    walshLebesgueConst n ≤ Real.log (n : ℝ) / (3 * Real.log 2) + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [walshLebesgueConst_one]
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [walshLebesgueConst_two_mul]
        have hm1 : 1 ≤ m := by omega
        have ihm := ih m (by omega) hm1
        have hle : Real.log (m : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m ≤ 2 * m))
        calc walshLebesgueConst m ≤ Real.log (m : ℝ) / (3 * Real.log 2) + 1 := ihm
          _ ≤ Real.log ((2 * m : ℕ) : ℝ) / (3 * Real.log 2) + 1 := by gcongr
      · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · have hj1 : 1 ≤ j := by omega
          rw [show 2 * (2 * j) + 1 = 4 * j + 1 by ring, walshLebesgueConst_four_mul_add_one]
          have ihj := ih j (by omega) hj1
          have ih2 := ih (2 * j + 1) (by omega) (by omega)
          have hlt := half_add_log_div_lt hj1 (by omega : 0 < 2 * j + 1)
            (by nlinarith : 8 * j * (2 * j + 1) < (4 * j + 1) ^ 2)
          linarith
        · rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring, walshLebesgueConst_four_mul_add_three]
          have ih1 := ih (2 * j + 1) (by omega) (by omega)
          have ih2 := ih (j + 1) (by omega) (by omega)
          have hlt := half_add_log_div_lt (by omega : 0 < 2 * j + 1) (by omega : 0 < j + 1)
            (by nlinarith : 8 * (2 * j + 1) * (j + 1) < (4 * j + 3) ^ 2)
          linarith

/-- Fine's Theorem 1 Item 2 (`thm:fine`, L91): `L_n = O(log n)` as `n → ∞`. -/
theorem walshLebesgueConst_isBigO_log :
    (fun n : ℕ ↦ walshLebesgueConst n) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (4 / (3 * Real.log 2)) ?_
  rw [eventually_atTop]
  refine ⟨2, fun n hn ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1 : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).2 hlogn
  have hbd := walshLebesgueConst_le_log_div_add_one (by omega : 1 ≤ n)
  rw [Real.norm_of_nonneg (walshLebesgueConst_nonneg n),
    Real.norm_of_nonneg (hlog2.le.trans hlogn)]
  calc walshLebesgueConst n ≤ Real.log (n : ℝ) / (3 * Real.log 2) + 1 := hbd
    _ ≤ Real.log (n : ℝ) / (3 * Real.log 2) + Real.log (n : ℝ) / Real.log 2 := by linarith
    _ = 4 / (3 * Real.log 2) * Real.log (n : ℝ) := by ring

/-! ### 2. Item 3 (`(1/n) ∑_{k=1}^n L_k = log n / (4 log 2) + O(1)`) -/

private lemma distInt_eq_self_of_nonneg_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.distInt x = x := by
  refine le_antisymm (by simpa [abs_of_nonneg hx0] using Real.distInt_le_abs_sub_int x 0) ?_
  rw [Real.distInt_def]
  rcases le_or_gt (round x) 0 with hz | hz
  · have : (round x : ℝ) ≤ 0 := by exact_mod_cast hz
    exact (le_sub_self_iff x |>.mpr this).trans (le_abs_self _)
  · have : (1 : ℝ) ≤ round x := by exact_mod_cast hz
    exact le_trans (by linarith) (neg_le_abs (x - round x))

private lemma distInt_eq_one_sub_of_half_le_of_le_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Real.distInt x = 1 - x := by
  rw [← Real.distInt_sub_one, ← Real.distInt_neg, neg_sub]
  exact distInt_eq_self_of_nonneg_of_le_half (by linarith) (by linarith)

private lemma sum_distInt_div_two_pow_period (d : ℕ) (hd : 1 ≤ d) :
    ∑ s ∈ Finset.range (2 ^ d), Real.distInt ((s : ℝ) / (2 : ℝ) ^ d) = (2 : ℝ) ^ d / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set H : ℕ := 2 ^ k
  have h2d : 2 ^ (k + 1) = H + H := by simp only [H, pow_succ', two_mul]
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  rw [h2d, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hpair : ∀ s ∈ Finset.range H,
      Real.distInt ((s : ℝ) / (2 : ℝ) ^ (k + 1)) +
        Real.distInt (((H + s : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = 1 / 2 := by
    intro s hs
    have hsH : s < H := Finset.mem_range.1 hs
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (H : ℝ) := by push_cast [H]; rw [pow_succ']
    have h1 : Real.distInt ((s : ℝ) / (2 : ℝ) ^ (k + 1)) = (s : ℝ) / (2 * (H : ℝ)) := by
      rw [hpow]
      refine distInt_eq_self_of_nonneg_of_le_half (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (by omega : s * 2 ≤ 1 * (2 * H))
    have h2 : Real.distInt (((H + s : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
        1 - ((H + s : ℕ) : ℝ) / (2 * (H : ℝ)) := by
      rw [hpow]
      refine distInt_eq_one_sub_of_half_le_of_le_one ?_ ?_
      · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        exact_mod_cast (by omega : 1 * (2 * H) ≤ (H + s) * 2)
      · rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : H + s ≤ 2 * H)
    rw [h1, h2]; push_cast; field_simp; ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast [H]; rw [pow_succ']; ring

private lemma sum_Icc_one_eq_sum_range_add (g : ℕ → ℝ) (hg0 : g 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k = ∑ k ∈ Finset.range n, g k + g n := by
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]

private lemma sum_Icc_distInt_div_two_pow_sub_abs_le (n d : ℕ) (hd : 1 ≤ d) :
    |(∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ d)) - (n : ℝ) / 4| ≤
      (2 : ℝ) ^ d / 4 + 1 / 2 := by
  let f : ℕ → ℝ := fun k ↦ Real.distInt ((k : ℝ) / (2 : ℝ) ^ d)
  have hf_per : ∀ k : ℕ, f (k + 2 ^ d) = f k := fun k ↦ by
    dsimp [f]
    have hD : (2 : ℝ) ^ d ≠ 0 := by positivity
    rw [show ((k + 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ d =
      (k : ℝ) / (2 : ℝ) ^ d + ((1 : ℤ) : ℝ) by push_cast; field_simp]
    exact Real.distInt_add_intCast _ 1
  have hf_per_mul : ∀ q k : ℕ, f (q * 2 ^ d + k) = f k := fun q k ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * 2 ^ d + k = (q * 2 ^ d + k) + 2 ^ d by ring, hf_per, ih]
  have hIcc_range : ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f k + f n :=
    sum_Icc_one_eq_sum_range_add f (by simp [f]) n
  set D : ℕ := 2 ^ d
  set q : ℕ := n / D
  set r : ℕ := n % D
  have hn_eq : n = q * D + r := by rw [mul_comm]; exact (Nat.div_add_mod n D).symm
  have hr_lt : r < D := Nat.mod_lt n (by positivity)
  have hblock : ∑ k ∈ Finset.range (q * D), f k = (q : ℝ) * ((D : ℝ) / 4) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * D = q * D + D by ring, Finset.sum_range_add, ih]
      have htail : ∑ s ∈ Finset.range D, f (q * D + s) = (D : ℝ) / 4 := by
        rw [Finset.sum_congr rfl fun s _ ↦ hf_per_mul q s]
        simpa [f, D] using sum_distInt_div_two_pow_period d hd
      rw [htail]; push_cast; ring
  have hsplit : ∑ k ∈ Finset.range n, f k =
      (q : ℝ) * ((D : ℝ) / 4) + ∑ s ∈ Finset.range r, f s := by
    conv_lhs => rw [hn_eq, Finset.sum_range_add, hblock]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ hf_per_mul q s
  have hr_sum_nonneg : 0 ≤ ∑ s ∈ Finset.range r, f s :=
    Finset.sum_nonneg fun s _ ↦ Real.distInt_nonneg _
  have hr_sum_le : ∑ s ∈ Finset.range r, f s ≤ (D : ℝ) / 4 := by
    calc ∑ s ∈ Finset.range r, f s
        ≤ ∑ s ∈ Finset.range D, f s := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hr_lt.le) (fun s _ _ ↦ Real.distInt_nonneg _)
      _ = (D : ℝ) / 4 := by simpa [f, D] using sum_distInt_div_two_pow_period d hd
  have hr_diff : |∑ s ∈ Finset.range r, f s - (r : ℝ) / 4| ≤ (D : ℝ) / 4 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [show (0 : ℝ) ≤ (r : ℝ) / 4 by positivity,
      show (r : ℝ) / 4 ≤ (D : ℝ) / 4 by gcongr]
  have hn_cast : (n : ℝ) / 4 = (q : ℝ) * ((D : ℝ) / 4) + (r : ℝ) / 4 := by
    rw [hn_eq]; push_cast; ring
  have hrew : ∑ k ∈ Finset.Icc 1 n, f k - (n : ℝ) / 4 =
      (∑ s ∈ Finset.range r, f s - (r : ℝ) / 4) + f n := by
    rw [hIcc_range, hsplit, hn_cast]; ring
  have hfn : |f n| ≤ 1 / 2 := by
    dsimp [f]; rw [abs_of_nonneg (Real.distInt_nonneg _)]; exact Real.distInt_le_half _
  calc |∑ k ∈ Finset.Icc 1 n, f k - (n : ℝ) / 4|
      = |(∑ s ∈ Finset.range r, f s - (r : ℝ) / 4) + f n| := by rw [hrew]
    _ ≤ |∑ s ∈ Finset.range r, f s - (r : ℝ) / 4| + |f n| := abs_add_le _ _
    _ ≤ (D : ℝ) / 4 + 1 / 2 := add_le_add hr_diff hfn
    _ = (2 : ℝ) ^ d / 4 + 1 / 2 := by push_cast [D]; rfl

private lemma nat_le_two_pow_pred {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hk
    · norm_num
    · have ihk := ih (by omega)
      rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega, pow_succ']; omega

private lemma two_mul_sum_Icc_one (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]; ring

/-- Explicit Cesàro error bound for Fine's Theorem 1 Item 3 (`thm:fine`, L92):
`|(1/n) ∑_{k=1}^n L_k - log n / (4 log 2)| ≤ 3` for all `n ≥ 1`. -/
theorem walshLebesgueConst_cesaro_sub_abs_le {n : ℕ} (hn : 1 ≤ n) :
    |(∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) -
        Real.log (n : ℝ) / (4 * Real.log 2)| ≤ 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [walshLebesgueConst_one]
  · set m : ℕ := Nat.clog 2 n
    have hm_le : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num : 1 < 2) n
    have hm_gt : 2 ^ (m - 1) < n := Nat.pow_pred_clog_lt_self 2 hn2
    have hm1 : 1 ≤ m := by
      by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm_le; omega
    have hm_lt_n : m < n := (nat_le_two_pow_pred hm1).trans_lt hm_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_L : ∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k =
        (∑ r ∈ Finset.range m,
          ∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) +
          (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / (2 : ℝ) ^ m := by
      have hterm : ∀ k ∈ Finset.Icc 1 n, walshLebesgueConst k =
          (∑ r ∈ Finset.range m, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) +
            (k : ℝ) / (2 : ℝ) ^ m := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [walshLebesgueConst_eq_nearestIntDyadicSum,
          nearestIntDyadicSum_eq_finset hk.1 (hk.2.trans hm_le)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_div]
    have hmain_err : |∑ r ∈ Finset.range m,
        ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) - (n : ℝ) / 4)| ≤
        ((2 : ℝ) ^ m - 1) / 2 + (m : ℝ) / 2 := by
      calc |∑ r ∈ Finset.range m,
              ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) - (n : ℝ) / 4)|
          ≤ ∑ r ∈ Finset.range m,
              |(∑ k ∈ Finset.Icc 1 n,
                Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) - (n : ℝ) / 4| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range m, ((2 : ℝ) ^ (r + 1) / 4 + 1 / 2) :=
            Finset.sum_le_sum fun r _ ↦
              sum_Icc_distInt_div_two_pow_sub_abs_le n (r + 1) (by omega)
        _ = ((2 : ℝ) ^ m - 1) / 2 + (m : ℝ) / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hgp : ∑ r ∈ Finset.range m, (2 : ℝ) ^ r = (2 : ℝ) ^ m - 1 := by
              clear hm_le hm_gt hm1 hm_lt_n hsum_L
              induction m with
              | zero => simp
              | succ k ihk => rw [Finset.sum_range_succ, ihk, pow_succ']; ring
            have hgeom : ∑ r ∈ Finset.range m, (2 : ℝ) ^ (r + 1) / 4 = ((2 : ℝ) ^ m - 1) / 2 := by
              calc ∑ r ∈ Finset.range m, (2 : ℝ) ^ (r + 1) / 4
                  = (1 / 2 : ℝ) * ∑ r ∈ Finset.range m, (2 : ℝ) ^ r := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']; ring
                _ = ((2 : ℝ) ^ m - 1) / 2 := by rw [hgp]; ring
            rw [hgeom]; ring
    have hrem_bd : (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ m) ≤ 1 := by
      have hcast : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
        have hnat := congrArg (Nat.cast (R := ℝ)) (two_mul_sum_Icc_one n)
        push_cast at hnat
        exact hnat
      rw [show (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 by linarith,
        div_le_one (by positivity)]
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ m := by
        exact_mod_cast (by have := Nat.one_le_two_pow (n := m); omega : n + 1 ≤ 2 * 2 ^ m)
      nlinarith
    have hlog_err : |(m : ℝ) / 4 - Real.log (n : ℝ) / (4 * Real.log 2)| ≤ 1 / 4 := by
      have hlo : ((m : ℝ) - 1) * Real.log 2 < Real.log (n : ℝ) := by
        calc ((m : ℝ) - 1) * Real.log 2
            = ((m - 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pred hm1]
          _ = Real.log ((2 : ℝ) ^ (m - 1)) := by rw [Real.log_pow]
          _ < Real.log (n : ℝ) := Real.log_lt_log (by positivity) (by exact_mod_cast hm_gt)
      have hhi : Real.log (n : ℝ) ≤ (m : ℝ) * Real.log 2 := by
        calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ m) :=
              Real.log_le_log hn_pos (by exact_mod_cast hm_le)
          _ = (m : ℝ) * Real.log 2 := by rw [Real.log_pow]
      rw [abs_sub_le_iff]
      constructor
      · have hsub : (m : ℝ) / 4 - 1 / 4 < Real.log (n : ℝ) / (4 * Real.log 2) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      · have hdiv_le : Real.log (n : ℝ) / (4 * Real.log 2) ≤ (m : ℝ) / 4 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
    have h2m_lt_2n : (2 : ℝ) ^ m < 2 * (n : ℝ) := by
      have : 2 ^ m < 2 * n := by
        calc 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          _ < 2 * n := by omega
      exact_mod_cast this
    have hmain_div : |∑ r ∈ Finset.range m,
        ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) - (n : ℝ) / 4)| /
          (n : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have hm_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm_lt_n
      linarith
    have hsum_div_rew : (∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) - (m : ℝ) / 4 =
        (∑ r ∈ Finset.range m,
          ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) - (n : ℝ) / 4)) /
          (n : ℝ) +
          (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ m) := by
      rw [hsum_L, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    have hces_m : |(∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) - (m : ℝ) / 4| ≤
        5 / 2 := by
      rw [hsum_div_rew]
      have hrem_nonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ m) := by
        positivity
      calc |(∑ r ∈ Finset.range m,
                ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) -
                  (n : ℝ) / 4)) / (n : ℝ) +
              (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ m)|
          ≤ |(∑ r ∈ Finset.range m,
                ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) -
                  (n : ℝ) / 4)) / (n : ℝ)| +
              |(∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ m)| := abs_add_le _ _
        _ = |∑ r ∈ Finset.range m,
                ((∑ k ∈ Finset.Icc 1 n, Real.distInt ((k : ℝ) / (2 : ℝ) ^ (r + 1))) -
                  (n : ℝ) / 4)| / (n : ℝ) +
              (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / ((n : ℝ) * (2 : ℝ) ^ m) := by
            rw [abs_div, abs_of_pos hn_pos, abs_of_nonneg hrem_nonneg]
        _ ≤ 3 / 2 + 1 := add_le_add hmain_div hrem_bd
        _ = 5 / 2 := by norm_num
    calc |(∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) -
            Real.log (n : ℝ) / (4 * Real.log 2)|
        = |((∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) - (m : ℝ) / 4) +
            ((m : ℝ) / 4 - Real.log (n : ℝ) / (4 * Real.log 2))| := by ring_nf
      _ ≤ |(∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) - (m : ℝ) / 4| +
            |(m : ℝ) / 4 - Real.log (n : ℝ) / (4 * Real.log 2)| := abs_add_le _ _
      _ ≤ 5 / 2 + 1 / 4 := add_le_add hces_m hlog_err
      _ ≤ 3 := by norm_num

/-- Fine's Theorem 1 Item 3 (`thm:fine`, L92):
`(1/n) ∑_{k=1}^n L_k = log n / (4 log 2) + O(1)` as `n → ∞`. -/
theorem walshLebesgueConst_cesaro_isBigO_one :
    (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, walshLebesgueConst k) / (n : ℝ) -
          Real.log (n : ℝ) / (4 * Real.log 2)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  rw [eventually_atTop]
  exact ⟨1, fun n hn ↦ by simpa [Real.norm_eq_abs] using walshLebesgueConst_cesaro_sub_abs_le hn⟩

/-! ### 3. Faure's Extremizers (`Lemme 4.1`) and Fine's Theorem 1 Item 4 (`limsup`) -/

/-- Faure's extremizer sequence `n_r = (2^(r+1) + (-1)^r) / 3` (`main.tex` L137, Lemme 4.1). -/
def faureExtremizer (r : ℕ) : ℕ :=
  (((2 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r) / 3).toNat

/-- Definitional equality for `faureExtremizer`. -/
theorem faureExtremizer_def (r : ℕ) :
    faureExtremizer r = (((2 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r) / 3).toNat := by rfl

/-- Evaluation `faureExtremizer 0 = 1`. -/
@[simp]
theorem faureExtremizer_zero : faureExtremizer 0 = 1 := by
  norm_num [faureExtremizer_def]

/-- Evaluation `faureExtremizer 1 = 1`. -/
@[simp]
theorem faureExtremizer_one : faureExtremizer 1 = 1 := by
  norm_num [faureExtremizer_def]

/-- Exact divisibility identity `3 * faureExtremizer r = 2^(r+1) + (-1)^r` in `ℤ`. -/
theorem three_mul_faureExtremizer (r : ℕ) :
    3 * (faureExtremizer r : ℤ) = (2 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r := by
  have hdvd : (3 : ℤ) ∣ (2 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      have hid : (2 : ℤ) ^ (r + 2) + (-1 : ℤ) ^ (r + 1) =
          2 * ((2 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r) - 3 * (-1 : ℤ) ^ r := by
        rw [pow_succ, pow_succ]; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right ih 2) (dvd_mul_right 3 _)
  have hpos : (0 : ℤ) ≤ ((2 : ℤ) ^ (r + 1) + (-1 : ℤ) ^ r) / 3 := by
    refine Int.ediv_nonneg ?_ (by norm_num)
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (r + 1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ r + 1) :
        (2 : ℕ) ^ 1 ≤ 2 ^ (r + 1))
    rcases neg_one_pow_eq_or ℤ r with h | h <;> linarith
  rw [faureExtremizer_def, Int.toNat_of_nonneg hpos]
  exact Int.mul_ediv_cancel' hdvd

/-- Positivity `1 ≤ faureExtremizer r` for all `r : ℕ`. -/
theorem faureExtremizer_pos (r : ℕ) : 1 ≤ faureExtremizer r := by
  have h3 := three_mul_faureExtremizer r
  have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (r + 1) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ r + 1) :
      (2 : ℕ) ^ 1 ≤ 2 ^ (r + 1))
  rcases neg_one_pow_eq_or ℤ r with h | h <;> omega

/-- Every `faureExtremizer r` is odd. -/
theorem faureExtremizer_odd (r : ℕ) : Odd (faureExtremizer r) := by
  have h3 := three_mul_faureExtremizer r
  have hmod : (2 : ℤ) ^ (r + 1) % 2 = 0 := by rw [pow_succ']; omega
  rcases neg_one_pow_eq_or ℤ r with h | h <;> rw [Nat.odd_iff] <;> omega

private lemma faureExtremizer_succ_even {r : ℕ} (hr : Even r) :
    faureExtremizer (r + 1) = 2 * faureExtremizer r - 1 := by
  have h1 := three_mul_faureExtremizer r
  have h2 := three_mul_faureExtremizer (r + 1)
  have hneg : (-1 : ℤ) ^ r = 1 := hr.neg_one_pow
  have hneg1 : (-1 : ℤ) ^ (r + 1) = -1 := by rw [pow_succ, hneg]; ring
  have hpos := faureExtremizer_pos r
  rw [pow_succ'] at h2; omega

private lemma faureExtremizer_succ_odd {r : ℕ} (hr : Odd r) :
    faureExtremizer (r + 1) = 2 * faureExtremizer r + 1 := by
  have h1 := three_mul_faureExtremizer r
  have h2 := three_mul_faureExtremizer (r + 1)
  have hneg : (-1 : ℤ) ^ r = -1 := hr.neg_one_pow
  have hneg1 : (-1 : ℤ) ^ (r + 1) = 1 := by rw [pow_succ, hneg]; ring
  rw [pow_succ'] at h2; omega

/-- Dyadic-block containment `2 ^ (r - 1) ≤ faureExtremizer r ≤ 2 ^ r` for `r ≥ 1`. -/
theorem faureExtremizer_mem_Icc {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (r - 1) ≤ faureExtremizer r ∧ faureExtremizer r ≤ 2 ^ r := by
  have h3 := three_mul_faureExtremizer r
  have hpow1 : (2 : ℤ) ^ (r + 1) = 4 * (2 : ℤ) ^ (r - 1) := by
    conv_lhs => rw [show r + 1 = (r - 1) + 2 by omega, pow_add]
    ring
  have hpow2 : (2 : ℕ) ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast Nat.one_le_two_pow
  rw [hpow1] at h3
  rw [hpow2]
  zify
  rcases neg_one_pow_eq_or ℤ r with h | h <;> constructor <;> omega

private noncomputable def faureBound (r : ℕ) : ℝ :=
  (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1))

private lemma faureBound_mono {r : ℕ} (hr : 1 ≤ r) : faureBound r ≤ faureBound (r + 1) := by
  dsimp [faureBound]
  have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_add]
    ring
  have hdiff : ((r + 1 : ℕ) : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ (r + 1) / (9 * (2 : ℝ) ^ r) -
      ((r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1))) =
      1 / 3 - (-1 : ℝ) ^ r / (3 * (2 : ℝ) ^ r) := by
    rw [pow_succ (-1 : ℝ) r, hpow]; push_cast; field_simp; ring
  rw [← sub_nonneg, hdiff]
  have hbd : (-1 : ℝ) ^ r / (3 * (2 : ℝ) ^ r) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rcases neg_one_pow_eq_or ℝ r with h | h <;>
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ r by exact_mod_cast Nat.one_le_two_pow]
  linarith

private lemma faureBound_avg {r : ℕ} (hr : 2 ≤ r) :
    (1 + faureBound (r - 1) + faureBound r) / 2 = faureBound (r + 1) := by
  dsimp [faureBound]
  have hpow1 : (2 : ℝ) ^ (r - 1) = 2 * (2 : ℝ) ^ (r - 2) := by
    conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_add]
    ring
  have hpow2 : (2 : ℝ) ^ r = 4 * (2 : ℝ) ^ (r - 2) := by
    conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
    ring
  have hneg1 : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hneg2 : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r + 1 = (r - 1) + 2 by omega, pow_add]
    ring
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    exact_mod_cast Nat.cast_pred (by omega : 1 ≤ r)
  rw [show (r - 1) - 1 = r - 2 by omega, hpow1, hpow2, hneg1, hneg2, hcast]
  push_cast; field_simp; ring

private lemma odd_lt_two_pow_bounds {r n : ℕ} (hr : 2 ≤ r) (hn1 : 2 ^ (r - 1) ≤ n)
    (hn2 : n ≤ 2 ^ r) (hodd : Odd n) : 2 ^ (r - 1) < n ∧ n < 2 ^ r := by
  have hev1 : Even (2 ^ (r - 1)) := Nat.even_pow.2 ⟨by decide, by omega⟩
  have hev2 : Even (2 ^ r) := Nat.even_pow.2 ⟨by decide, by omega⟩
  refine ⟨lt_of_le_of_ne hn1 (fun h ↦ (Nat.not_odd_iff_even.2 hev1) (h ▸ hodd)),
    lt_of_le_of_ne hn2 (fun h ↦ (Nat.not_odd_iff_even.2 hev2) (h ▸ hodd))⟩

private lemma two_pow_succ_eq_two_mul (k : ℕ) (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma two_pow_add_two_eq_four_mul (k : ℕ) (hk : 2 ≤ k) :
    2 ^ k = 4 * 2 ^ (k - 2) := by
  conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
  ring

/-- Upper bound half of Faure's Lemme 4.1 (`main.tex` L137): for `r ≥ 1` and `2^(r-1) ≤ n ≤ 2^r`,
`L_n ≤ r/3 + 7/9 + (-1)^r / (9 * 2^(r-1))`. -/
theorem walshLebesgueConst_le_faure_max {r n : ℕ} (hr : 1 ≤ r) (hn1 : 2 ^ (r - 1) ≤ n)
    (hn2 : n ≤ 2 ^ r) :
    walshLebesgueConst n ≤
      (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) := by
  change walshLebesgueConst n ≤ faureBound r
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases lt_or_ge r 3 with hr3 | hr3
    · interval_cases r
      · norm_num at hn1 hn2
        interval_cases n
        · rw [walshLebesgueConst_one]; norm_num [faureBound]
        · rw [walshLebesgueConst_two]; norm_num [faureBound]
      · norm_num at hn1 hn2
        interval_cases n
        · rw [walshLebesgueConst_two]; norm_num [faureBound]
        · rw [walshLebesgueConst_three]; norm_num [faureBound]
        · rw [show (4 : ℕ) = 2 * 2 by norm_num, walshLebesgueConst_two_mul,
            walshLebesgueConst_two]
          norm_num [faureBound]
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
          rw [Nat.add_sub_cancel]; exact two_pow_succ_eq_two_mul k (by omega)
        have hm1 : 2 ^ (k - 1) ≤ m := by rw [hpow] at hn1; omega
        have hm2 : m ≤ 2 ^ k := by rw [pow_succ'] at hn2; omega
        rw [walshLebesgueConst_two_mul]
        exact (ih k (by omega) (by omega) hm1 hm2).trans (faureBound_mono (by omega))
      · obtain ⟨hlt_lo, hlt_hi⟩ := odd_lt_two_pow_bounds (by omega) hn1 hn2 ⟨m, rfl⟩
        rw [Nat.add_sub_cancel] at hlt_lo
        have hpk := two_pow_add_two_eq_four_mul k hk2
        have hpk1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
          rw [pow_succ', two_pow_succ_eq_two_mul k (by omega)]; ring
        have hpks := two_pow_succ_eq_two_mul k (by omega)
        rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · have hj1 : 2 ^ (k - 2) ≤ j := by omega
          have hj2 : j ≤ 2 ^ (k - 1) := by omega
          have h2j1 : 2 ^ (k - 1) ≤ 2 * j + 1 := by omega
          have h2j2 : 2 * j + 1 ≤ 2 ^ k := by rw [pow_succ'] at hlt_hi; omega
          rw [show 2 * (2 * j) + 1 = 4 * j + 1 by ring, walshLebesgueConst_four_mul_add_one]
          have hLj := ih (k - 1) (by omega) (by omega) hj1 hj2
          have hL2j := ih k (by omega) (by omega) h2j1 h2j2
          rw [← faureBound_avg hk2]; linarith
        · have hj1 : 2 ^ (k - 2) ≤ j + 1 := by omega
          have hj2 : j + 1 ≤ 2 ^ (k - 1) := by omega
          have h2j1 : 2 ^ (k - 1) ≤ 2 * j + 1 := by omega
          have h2j2 : 2 * j + 1 ≤ 2 ^ k := by rw [pow_succ'] at hlt_hi; omega
          rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring, walshLebesgueConst_four_mul_add_three]
          have hLj := ih (k - 1) (by omega) (by omega) hj1 hj2
          have hL2j := ih k (by omega) (by omega) h2j1 h2j2
          rw [← faureBound_avg hk2]; linarith

/-- Attainment half of Faure's Lemme 4.1 (`main.tex` L137): for every `r ≥ 1`,
`L_{faureExtremizer r} = r/3 + 7/9 + (-1)^r / (9 * 2^(r-1))`. -/
theorem walshLebesgueConst_faureExtremizer {r : ℕ} (hr : 1 ≤ r) :
    walshLebesgueConst (faureExtremizer r) =
      (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) := by
  change walshLebesgueConst (faureExtremizer r) = faureBound r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases lt_or_ge r 3 with hr3 | hr3
    · interval_cases r
      · rw [faureExtremizer_one, walshLebesgueConst_one]; norm_num [faureBound]
      · rw [faureExtremizer_succ_odd (by decide : Odd 1), faureExtremizer_one,
          show 2 * 1 + 1 = 3 by norm_num, walshLebesgueConst_three]
        norm_num [faureBound]
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have ih_k := ih k (by omega) (by omega)
      have ih_prev := ih (k - 1) (by omega) (by omega)
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · have hk1_odd : Odd (k - 1) := by obtain ⟨t, ht⟩ := hk_even; refine ⟨t - 1, ?_⟩; omega
        have hstep : faureExtremizer k = 2 * faureExtremizer (k - 1) + 1 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          exact faureExtremizer_succ_odd hk1_odd
        have hsucc := faureExtremizer_succ_even hk_even
        have hpos := faureExtremizer_pos k
        rw [hsucc, show 2 * faureExtremizer k - 1 = 2 * (faureExtremizer k - 1) + 1 by omega,
          walshLebesgueConst_two_mul_add_one,
          show faureExtremizer k - 1 + 1 = faureExtremizer k by omega,
          show faureExtremizer k - 1 = 2 * faureExtremizer (k - 1) by omega,
          walshLebesgueConst_two_mul, ih_prev, ih_k, faureBound_avg hk2]
      · have hk1_even : Even (k - 1) := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t, by omega⟩
        have hstep : faureExtremizer k = 2 * faureExtremizer (k - 1) - 1 := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          exact faureExtremizer_succ_even hk1_even
        have hsucc := faureExtremizer_succ_odd hk_odd
        have hpos := faureExtremizer_pos (k - 1)
        rw [hsucc, walshLebesgueConst_two_mul_add_one,
          show faureExtremizer k + 1 = 2 * faureExtremizer (k - 1) by omega,
          walshLebesgueConst_two_mul, ih_k, ih_prev, ← faureBound_avg hk2]
        ring

private noncomputable def excessB (n : ℕ) : ℝ :=
  walshLebesgueConst n -
    (4 / 9 + Real.log 3 / (3 * Real.log 2) + Real.log (n : ℝ) / (3 * Real.log 2))

private lemma log_two_lt_log_three_bound : (19 : ℝ) / 12 < Real.log 3 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2]
  have hpow : (19 : ℝ) * Real.log 2 < 12 * Real.log 3 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      ← Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
    exact Real.log_lt_log (by positivity) (by norm_num)
  linarith

private lemma nineteen_div_thirtySix_lt_log_div :
    (19 : ℝ) / 36 < Real.log 3 / (3 * Real.log 2) := by
  have h := log_two_lt_log_three_bound
  rw [mul_comm 3, ← div_div]
  linarith

private lemma excessB_le_one_div_thirtySix {n : ℕ} (hn : 1 ≤ n) : excessB n ≤ 1 / 36 := by
  have hbd := walshLebesgueConst_le_log_div_add_one hn
  dsimp [excessB]
  linarith [nineteen_div_thirtySix_lt_log_div]

private lemma excessB_two_mul {n : ℕ} (hn : 1 ≤ n) : excessB (2 * n) = excessB n - 1 / 3 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  dsimp [excessB]
  rw [walshLebesgueConst_two_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity), add_div,
    show Real.log 2 / (3 * Real.log 2) = 1 / 3 by field_simp]
  ring

private lemma excessB_two_mul_le {n : ℕ} (hn : 1 ≤ n) : excessB (2 * n) ≤ -11 / 36 := by
  rw [excessB_two_mul hn]; linarith [excessB_le_one_div_thirtySix hn]

private lemma excessB_four_mul_add_one_lt {j : ℕ} (hj : 1 ≤ j) :
    excessB (4 * j + 1) < (excessB j + excessB (2 * j + 1)) / 2 := by
  have hlt := half_add_log_div_lt hj (by omega : 0 < 2 * j + 1)
    (by nlinarith : 8 * j * (2 * j + 1) < (4 * j + 1) ^ 2)
  dsimp [excessB]; rw [walshLebesgueConst_four_mul_add_one]; linarith

private lemma excessB_four_mul_add_three_lt (j : ℕ) :
    excessB (4 * j + 3) < (excessB (2 * j + 1) + excessB (j + 1)) / 2 := by
  have hlt := half_add_log_div_lt (by omega : 0 < 2 * j + 1) (by omega : 0 < j + 1)
    (by nlinarith : 8 * (2 * j + 1) * (j + 1) < (4 * j + 3) ^ 2)
  dsimp [excessB]; rw [walshLebesgueConst_four_mul_add_three]; linarith

private lemma excessB_three_lt_zero : excessB 3 < 0 := by
  dsimp [excessB]; rw [walshLebesgueConst_three]; linarith [nineteen_div_thirtySix_lt_log_div]

private lemma faureExtremizer_pred_succ {k : ℕ} (hk : 1 ≤ k) :
    (Even k → faureExtremizer k = 2 * faureExtremizer (k - 1) + 1) ∧
      (Odd k → faureExtremizer k = 2 * faureExtremizer (k - 1) - 1) := by
  refine ⟨fun hk_even ↦ ?_, fun hk_odd ↦ ?_⟩
  · have hk1_odd : Odd (k - 1) := by obtain ⟨t, ht⟩ := hk_even; refine ⟨t - 1, ?_⟩; omega
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact faureExtremizer_succ_odd hk1_odd
  · have hk1_even : Even (k - 1) := by obtain ⟨t, ht⟩ := hk_odd; exact ⟨t, by omega⟩
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact faureExtremizer_succ_even hk1_even

private lemma excessB_le_neg_one_div_twenty {r n : ℕ} (hr : 2 ≤ r) (hn1 : 2 ^ (r - 1) ≤ n)
    (hn2 : n ≤ 2 ^ r) (hne : n ≠ faureExtremizer r) :
    excessB n ≤ -(1 / 20) := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    rcases lt_or_ge r 4 with hr4 | hr4
    · interval_cases r
      · norm_num at hn1 hn2
        have hf2 : faureExtremizer 2 = 3 := by
          rw [faureExtremizer_succ_odd (by decide : Odd 1), faureExtremizer_one]
        interval_cases n
        · exact (excessB_two_mul_le (n := 1) (by norm_num)).trans (by norm_num)
        · exact absurd hf2.symm hne
        · exact (excessB_two_mul_le (n := 2) (by norm_num)).trans (by norm_num)
      · norm_num at hn1 hn2
        have hf3 : faureExtremizer 3 = 5 := by
          have hf2 : faureExtremizer 2 = 3 := by
            rw [faureExtremizer_succ_odd (by decide : Odd 1), faureExtremizer_one]
          rw [faureExtremizer_succ_even (by decide : Even 2), hf2]
        interval_cases n
        · exact (excessB_two_mul_le (n := 2) (by norm_num)).trans (by norm_num)
        · exact absurd hf3.symm hne
        · exact (excessB_two_mul_le (n := 3) (by norm_num)).trans (by norm_num)
        · have h7 : excessB 7 < (excessB 3 + excessB 2) / 2 := by
            simpa using excessB_four_mul_add_three_lt 1
          have h2 : excessB 2 ≤ -11 / 36 := by
            simpa using excessB_two_mul_le (n := 1) (by norm_num)
          linarith [excessB_three_lt_zero]
        · exact (excessB_two_mul_le (n := 4) (by norm_num)).trans (by norm_num)
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      have hk3 : 3 ≤ k := by omega
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hpow : 0 < 2 ^ k := by positivity
        rw [Nat.add_sub_cancel] at hn1
        exact (excessB_two_mul_le (by omega : 1 ≤ m)).trans (by norm_num)
      · obtain ⟨hlt_lo, hlt_hi⟩ := odd_lt_two_pow_bounds (by omega) hn1 hn2 ⟨m, rfl⟩
        rw [Nat.add_sub_cancel] at hlt_lo
        have hpk := two_pow_add_two_eq_four_mul k (by omega)
        have hpk1 : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
          rw [pow_succ', two_pow_succ_eq_two_mul k (by omega)]; ring
        have hpks := two_pow_succ_eq_two_mul k (by omega)
        rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · have hj1 : 2 ^ (k - 2) ≤ j := by omega
          have hj2 : j ≤ 2 ^ (k - 1) := by omega
          have h2j1 : 2 ^ (k - 1) ≤ 2 * j + 1 := by omega
          have h2j2 : 2 * j + 1 ≤ 2 ^ k := by rw [pow_succ'] at hlt_hi; omega
          have hj_pos : 1 ≤ j := by have := Nat.one_le_two_pow (n := k - 2); omega
          have hlt := excessB_four_mul_add_one_lt hj_pos
          rw [show 2 * (2 * j) + 1 = 4 * j + 1 by ring] at hne ⊢
          by_cases hja : j = faureExtremizer (k - 1)
          · by_cases hjb : 2 * j + 1 = faureExtremizer k
            · exfalso
              rcases Nat.even_or_odd k with hk_even | hk_odd
              · rw [faureExtremizer_succ_even hk_even, ← hjb] at hne; exact hne (by omega)
              · have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).2 hk_odd; omega
            · have hk_odd : Odd k := by
                by_contra h; rw [Nat.not_odd_iff_even] at h
                have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).1 h
                rw [faureExtremizer_succ_even h, hfk, ← hja] at hne; exact hne (by omega)
              have hk1_even : Even (k - 1) := by
                obtain ⟨t, ht⟩ := hk_odd; exact ⟨t, by omega⟩
              have hfk1 := (faureExtremizer_pred_succ (k := k - 1) (by omega)).1 hk1_even
              rw [show k - 1 - 1 = k - 2 by omega] at hfk1
              have hb_lt : excessB (2 * j + 1) <
                  (excessB (2 * faureExtremizer (k - 2) + 1) +
                    excessB (faureExtremizer (k - 2) + 1)) / 2 := by
                rw [show 2 * j + 1 = 4 * faureExtremizer (k - 2) + 3 by omega]
                exact excessB_four_mul_add_three_lt _
              have h_ev : excessB (faureExtremizer (k - 2) + 1) ≤ -11 / 36 := by
                obtain ⟨t, ht⟩ := faureExtremizer_odd (k - 2)
                rw [show faureExtremizer (k - 2) + 1 = 2 * (t + 1) by omega]
                exact excessB_two_mul_le (by omega)
              have h_p1 := excessB_le_one_div_thirtySix (n := 2 * faureExtremizer (k - 2) + 1)
                (by omega)
              have h_a := excessB_le_one_div_thirtySix hj_pos
              linarith
          · by_cases hjb : 2 * j + 1 = faureExtremizer k
            · have hk_odd : Odd k := by
                by_contra h; rw [Nat.not_odd_iff_even] at h
                have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).1 h; omega
              have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).2 hk_odd
              have h_a : excessB j ≤ -11 / 36 := by
                obtain ⟨t, ht⟩ := faureExtremizer_odd (k - 1)
                have hpos := faureExtremizer_pos (k - 1)
                rw [show j = 2 * t by omega]; exact excessB_two_mul_le (by omega)
              have h_b := excessB_le_one_div_thirtySix (n := 2 * j + 1) (by omega)
              linarith
            · have h_a := ih (k - 1) (by omega) (by omega) hj1 hj2 hja
              have h_b := ih k (by omega) (by omega) h2j1 h2j2 hjb
              linarith
        · have hj1 : 2 ^ (k - 2) ≤ j + 1 := by omega
          have hj2 : j + 1 ≤ 2 ^ (k - 1) := by omega
          have h2j1 : 2 ^ (k - 1) ≤ 2 * j + 1 := by omega
          have h2j2 : 2 * j + 1 ≤ 2 ^ k := by rw [pow_succ'] at hlt_hi; omega
          have hlt := excessB_four_mul_add_three_lt j
          rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring] at hne ⊢
          by_cases hja : j + 1 = faureExtremizer (k - 1)
          · by_cases hjb : 2 * j + 1 = faureExtremizer k
            · exfalso
              rcases Nat.even_or_odd k with hk_even | hk_odd
              · have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).1 hk_even; omega
              · rw [faureExtremizer_succ_odd hk_odd, ← hjb] at hne; exact hne (by omega)
            · have hk_even : Even k := by
                by_contra h; rw [Nat.not_even_iff_odd] at h
                have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).2 h
                have := faureExtremizer_pos (k - 1)
                rw [faureExtremizer_succ_odd h, hfk, ← hja] at hne; exact hne (by omega)
              have hk4_le : 4 ≤ k := by obtain ⟨t, ht⟩ := hk_even; omega
              have hk1_odd : Odd (k - 1) := by
                obtain ⟨t, ht⟩ := hk_even; refine ⟨t - 1, ?_⟩; omega
              have hfk1 := (faureExtremizer_pred_succ (k := k - 1) (by omega)).2 hk1_odd
              rw [show k - 1 - 1 = k - 2 by omega] at hfk1
              have hpos_k2 : 3 ≤ faureExtremizer (k - 2) := by
                have hm := (faureExtremizer_mem_Icc (r := k - 2) (by omega)).1
                have hpow : 2 ≤ 2 ^ (k - 2 - 1) := by
                  exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k - 2 - 1) :
                    (2 : ℕ) ^ 1 ≤ 2 ^ (k - 2 - 1))
                obtain ⟨t, ht⟩ := faureExtremizer_odd (k - 2)
                omega
              have hb_lt : excessB (2 * j + 1) <
                  (excessB (faureExtremizer (k - 2) - 1) +
                    excessB (2 * (faureExtremizer (k - 2) - 1) + 1)) / 2 := by
                rw [show 2 * j + 1 = 4 * (faureExtremizer (k - 2) - 1) + 1 by omega]
                exact excessB_four_mul_add_one_lt (by omega)
              have h_ev : excessB (faureExtremizer (k - 2) - 1) ≤ -11 / 36 := by
                obtain ⟨t, ht⟩ := faureExtremizer_odd (k - 2)
                rw [show faureExtremizer (k - 2) - 1 = 2 * t by omega]
                exact excessB_two_mul_le (by omega)
              have h_p1 := excessB_le_one_div_thirtySix
                (n := 2 * (faureExtremizer (k - 2) - 1) + 1) (by omega)
              have h_a := excessB_le_one_div_thirtySix (n := j + 1) (by omega)
              linarith
          · by_cases hjb : 2 * j + 1 = faureExtremizer k
            · have hk_even : Even k := by
                by_contra h; rw [Nat.not_even_iff_odd] at h
                have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).2 h; omega
              have hfk := (faureExtremizer_pred_succ (k := k) (by omega)).1 hk_even
              have h_a : excessB (j + 1) ≤ -11 / 36 := by
                obtain ⟨t, ht⟩ := faureExtremizer_odd (k - 1)
                rw [show j + 1 = 2 * (t + 1) by omega]
                exact excessB_two_mul_le (by omega)
              have h_b := excessB_le_one_div_thirtySix (n := 2 * j + 1) (by omega)
              linarith
            · have h_a := ih (k - 1) (by omega) (by omega) hj1 hj2 hja
              have h_b := ih k (by omega) (by omega) h2j1 h2j2 hjb
              linarith

/-- Convergence of the excess `L_{f_r} - (4/9 + log 3/(3 log 2) + log f_r/(3 log 2)) → 0`
along Faure's extremizer sequence `f_r = faureExtremizer r` (`main.tex` L137). -/
theorem walshLebesgueConst_faureExtremizer_sub_tendsto :
    Tendsto (fun r : ℕ ↦
        walshLebesgueConst (faureExtremizer r) -
          (4 / 9 + Real.log 3 / (3 * Real.log 2) +
            Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2)))
      atTop (𝓝 0) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hEq : ∀ᶠ r : ℕ in atTop,
      walshLebesgueConst (faureExtremizer r) -
        (4 / 9 + Real.log 3 / (3 * Real.log 2) +
          Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2)) =
      (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) -
        Real.log (1 + (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)) / (3 * Real.log 2) := by
    rw [eventually_atTop]
    refine ⟨1, fun r hr ↦ ?_⟩
    have hL := walshLebesgueConst_faureExtremizer hr
    have h3 := three_mul_faureExtremizer r
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := by positivity
    have h3f : (faureExtremizer r : ℝ) =
        ((2 : ℝ) ^ (r + 1) / 3) * (1 + (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)) := by
      have h3r : 3 * (faureExtremizer r : ℝ) = (2 : ℝ) ^ (r + 1) + (-1 : ℝ) ^ r := by
        exact_mod_cast h3
      field_simp; linarith
    have hpos_fac : 0 < 1 + (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ r + 1) :
          (2 : ℕ) ^ 1 ≤ 2 ^ (r + 1))
      have hle : |(-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hpow_pos,
          show |(-1 : ℝ) ^ r| = 1 by rcases neg_one_pow_eq_or ℝ r with h | h <;> simp [h]]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
      linarith [(abs_le.1 hle).1]
    have hlog_f : Real.log (faureExtremizer r : ℝ) =
        ((r : ℝ) + 1) * Real.log 2 - Real.log 3 +
          Real.log (1 + (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)) := by
      rw [h3f, Real.log_mul (by positivity) hpos_fac.ne',
        Real.log_div (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    rw [hL, hlog_f]; field_simp; ring
  have h1 : Tendsto (fun r : ℕ ↦ (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hbd : ∀ᶠ r : ℕ in atTop,
        ‖(-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1))‖ = (1 / 9 : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
      rw [eventually_atTop]
      refine ⟨1, fun r _ ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_div,
        show |(-1 : ℝ) ^ r| = 1 by rcases neg_one_pow_eq_or ℝ r with h | h <;> simp [h],
        abs_of_pos (by positivity : (0 : ℝ) < 9 * (2 : ℝ) ^ (r - 1)), one_div, mul_inv,
        ← inv_pow]
      ring
    rw [tendsto_congr' hbd]
    have hhalf : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_sub_atTop_nat 1)
    simpa using hhalf.const_mul (1 / 9 : ℝ)
  have h2_arg : Tendsto (fun r : ℕ ↦ 1 + (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)) atTop (𝓝 1) := by
    have hterm : Tendsto (fun r : ℕ ↦ (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have hbd : ∀ r : ℕ, ‖(-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)‖ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r :=
        fun r ↦ by
          rw [Real.norm_eq_abs, abs_div,
            show |(-1 : ℝ) ^ r| = 1 by rcases neg_one_pow_eq_or ℝ r with h | h <;> simp [h],
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r + 1)), pow_succ', one_div,
            mul_inv, ← inv_pow]
          ring
      simp_rw [hbd]
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using hg.const_mul (1 / 2 : ℝ)
    simpa using tendsto_const_nhds.add hterm
  have h2 : Tendsto
      (fun r : ℕ ↦ Real.log (1 + (-1 : ℝ) ^ r / (2 : ℝ) ^ (r + 1)) / (3 * Real.log 2))
      atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h2_arg
    rw [Real.log_one] at hlog
    simpa using hlog.div_const (3 * Real.log 2)
  refine (tendsto_congr' hEq).2 ?_
  simpa using h1.sub h2

/-- Fine's Theorem 1 Item 4 (`thm:fine`, L93):
`limsup_{n → ∞} [L_n - (4/9 + log 3/(3 log 2) + log n/(3 log 2))] = 0`. -/
theorem walshLebesgueConst_limsup :
    limsup (fun n : ℕ ↦
        walshLebesgueConst n -
          (4 / 9 + Real.log 3 / (3 * Real.log 2) + Real.log (n : ℝ) / (3 * Real.log 2)))
      atTop = 0 := by
  change limsup excessB atTop = 0
  have htf : Tendsto faureExtremizer atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun r hr ↦ ?_⟩
    have hm := (faureExtremizer_mem_Icc (by omega : 1 ≤ r)).1
    have hpow : b ≤ 2 ^ (r - 1) := le_trans (by omega) Nat.lt_two_pow_self.le
    omega
  have hBdd : IsBoundedUnder (· ≤ ·) atTop excessB := by
    refine ⟨1 / 36, eventually_map.2 ?_⟩
    rw [eventually_atTop]
    exact ⟨1, fun n hn ↦ excessB_le_one_div_thirtySix hn⟩
  have hCob : IsCoboundedUnder (· ≤ ·) atTop excessB := by
    refine ⟨-1, fun b hb ↦ ?_⟩
    rw [eventually_map, eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 walshLebesgueConst_faureExtremizer_sub_tendsto
      1 one_pos
    obtain ⟨R', hR'⟩ := eventually_atTop.1 (tendsto_atTop.1 htf N)
    set r : ℕ := max R R'
    have hdist := hR r (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    have hb_r := hN (faureExtremizer r) (hR' r (le_max_right _ _))
    change -1 < excessB (faureExtremizer r) ∧ excessB (faureExtremizer r) < 1 at hdist
    linarith [hdist.1]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine limsup_le_of_le hCob ?_
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 walshLebesgueConst_faureExtremizer_sub_tendsto ε hε
    rw [eventually_atTop]
    refine ⟨2 ^ (max R 2) + 1, fun n hn ↦ ?_⟩
    set r : ℕ := Nat.clog 2 n
    have hn_le_r : n ≤ 2 ^ r := Nat.le_pow_clog (by norm_num : 1 < 2) n
    have hr_ge : max R 2 + 1 ≤ r := by
      by_contra hlt
      have hle : n ≤ 2 ^ max R 2 := hn_le_r.trans
        (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : r ≤ max R 2))
      omega
    have h2pow : 1 ≤ 2 ^ max R 2 := Nat.one_le_two_pow
    have hn1 : 2 ^ (r - 1) ≤ n := (Nat.pow_pred_clog_lt_self 2 (by omega)).le
    by_cases hne : n = faureExtremizer r
    · rw [hne]
      have hdist := hR r (by omega)
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      exact hdist.2.le
    · exact (excessB_le_neg_one_div_twenty (by omega) hn1 hn_le_r hne).trans (by linarith)
  · refine le_limsup_of_le hBdd ?_
    intro y hy
    by_contra hy_lt
    have hy_neg : 0 < -y := by linarith
    rw [eventually_atTop] at hy
    obtain ⟨N, hN⟩ := hy
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 walshLebesgueConst_faureExtremizer_sub_tendsto
      (-y) hy_neg
    obtain ⟨R', hR'⟩ := eventually_atTop.1 (tendsto_atTop.1 htf N)
    set r : ℕ := max R R'
    have hdist := hR r (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    have hbn := hN (faureExtremizer r) (hR' r (le_max_right _ _))
    change -(-y) < excessB (faureExtremizer r) ∧ excessB (faureExtremizer r) < -y at hdist
    linarith [hdist.1]

/-! ### 4. Item 5 (Generating Function for `L_n`) -/

private lemma summable_walshLebesgueConst_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (walshLebesgueConst (n + 1) : ℂ) * z ^ n) := by
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖z‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa using hz)
  have hs1 : Summable (fun n : ℕ ↦ ‖z‖ ^ n) :=
    summable_geometric_of_norm_lt_one (by simpa using hz)
  have hmaj : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖z‖ ^ n) := by
    simpa [add_mul, one_mul] using hs0.add hs1
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (walshLebesgueConst_nonneg (n + 1)),
    norm_pow]
  have hL : walshLebesgueConst (n + 1) ≤ ((n + 1 : ℕ) : ℝ) := walshLebesgueConst_le_self (n + 1)
  push_cast at hL
  gcongr

private lemma summable_walshLebesgueConst_from_zero {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (walshLebesgueConst n : ℂ) * z ^ n) := by
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖z‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa using hz)
  refine Summable.of_norm_bounded hs0 fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (walshLebesgueConst_nonneg n), norm_pow]
  exact mul_le_mul_of_nonneg_right (walshLebesgueConst_le_self n) (by positivity)

private lemma summable_genFun_rhs {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  have h1z : 0 < 1 - ‖z‖ := sub_pos.2 hz
  have hmaj : Summable (fun k : ℕ ↦ (2 / (1 - ‖z‖)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  have hzk : ‖z ^ (2 ^ k)‖ ≤ ‖z‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg z) hz.le (pow_ne_zero k (by norm_num))
  have hden : 1 - ‖z‖ ≤ ‖1 + z ^ (2 ^ k)‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-(z ^ (2 ^ k)))
    simp only [norm_one, norm_neg, sub_neg_eq_add] at hrev
    linarith
  have hnum : ‖1 - z ^ (2 ^ k)‖ ≤ 2 := by
    calc ‖1 - z ^ (2 ^ k)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (2 ^ k)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖z‖ := by rw [norm_one]; linarith
      _ ≤ 2 := by linarith
  rw [norm_mul, norm_div, norm_div, norm_one, norm_pow,
    show ‖(2 : ℂ)‖ = 2 by norm_num, one_div, ← inv_pow, ← one_div]
  have hfrac : ‖1 - z ^ (2 ^ k)‖ / ‖1 + z ^ (2 ^ k)‖ ≤ 2 / (1 - ‖z‖) :=
    div_le_div₀ zero_le_two hnum h1z hden
  calc (1 / 2 : ℝ) ^ k * (‖1 - z ^ (2 ^ k)‖ / ‖1 + z ^ (2 ^ k)‖)
      ≤ (1 / 2 : ℝ) ^ k * (2 / (1 - ‖z‖)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (2 / (1 - ‖z‖)) * (1 / 2 : ℝ) ^ k := mul_comm _ _

private lemma tsum_even_add_odd_of_summable {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n : ℕ, f n = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have hf_even := hf.comp_injective
    (fun a b h ↦ by dsimp at h; omega : Function.Injective (2 * ·))
  have hf_odd := hf.comp_injective
    (fun a b h ↦ by dsimp at h; omega : Function.Injective (fun k ↦ 2 * k + 1))
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range (2 * N), f n =
        (∑ k ∈ Finset.range N, f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ by omega⟩)
  have ht2 : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1))
      atTop (𝓝 ((∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1))) :=
    hf_even.hasSum.tendsto_sum_nat.add hf_odd.hasSum.tendsto_sum_nat
  simp_rw [hpart] at ht1
  exact tendsto_nhds_unique ht1 ht2

private noncomputable def genFunShift (z : ℂ) : ℂ :=
  ∑' n : ℕ, (walshLebesgueConst (n + 1) : ℂ) * z ^ n

private noncomputable def genFunScaled (z : ℂ) : ℂ :=
  (1 - z) ^ 2 * genFunShift z

private lemma genFunScaled_functional_eq {z : ℂ} (hz : ‖z‖ < 1) :
    genFunScaled z = (1 / 2 : ℂ) * ((1 - z) / (1 + z)) + (1 / 2 : ℂ) * genFunScaled (z ^ 2) := by
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have hs := summable_walshLebesgueConst_mul_pow hz
  have hs_z2 := summable_walshLebesgueConst_mul_pow hz2
  have hs_z2_0 := summable_walshLebesgueConst_from_zero hz2
  have hs_geom : Summable (fun m : ℕ ↦ (z ^ 2) ^ m) := summable_geometric_of_norm_lt_one hz2
  have hshift_sum : ∑' m : ℕ, (walshLebesgueConst m : ℂ) * (z ^ 2) ^ m =
      z ^ 2 * genFunShift (z ^ 2) := by
    rw [hs_z2_0.tsum_eq_zero_add]
    simp only [walshLebesgueConst_zero, Complex.ofReal_zero, zero_mul, zero_add]
    have hmul : (fun m : ℕ ↦ (walshLebesgueConst (m + 1) : ℂ) * (z ^ 2) ^ (m + 1)) =
        fun m : ℕ ↦ z ^ 2 * ((walshLebesgueConst (m + 1) : ℂ) * (z ^ 2) ^ m) := by
      ext m; rw [pow_succ]; ring
    rw [hmul, tsum_mul_left, genFunShift]
  have heven_term : (fun m : ℕ ↦ (walshLebesgueConst (2 * m + 1) : ℂ) * z ^ (2 * m)) =
      fun m : ℕ ↦ ((1 / 2 : ℂ) * (z ^ 2) ^ m +
        (1 / 2 : ℂ) * ((walshLebesgueConst m : ℂ) * (z ^ 2) ^ m)) +
        (1 / 2 : ℂ) * ((walshLebesgueConst (m + 1) : ℂ) * (z ^ 2) ^ m) := by
    ext m; rw [walshLebesgueConst_two_mul_add_one, pow_mul]; push_cast; ring
  have hodd_term : (fun m : ℕ ↦ (walshLebesgueConst (2 * m + 1 + 1) : ℂ) * z ^ (2 * m + 1)) =
      fun m : ℕ ↦ z * ((walshLebesgueConst (m + 1) : ℂ) * (z ^ 2) ^ m) := by
    ext m
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, walshLebesgueConst_two_mul, pow_succ', pow_mul]
    ring
  have heven_sum : ∑' m : ℕ, (walshLebesgueConst (2 * m + 1) : ℂ) * z ^ (2 * m) =
      (1 / 2 : ℂ) * (1 - z ^ 2)⁻¹ +
        (1 / 2 : ℂ) * (z ^ 2 * genFunShift (z ^ 2)) +
        (1 / 2 : ℂ) * genFunShift (z ^ 2) := by
    rw [heven_term,
      ((hs_geom.mul_left _).add (hs_z2_0.mul_left _)).tsum_add (hs_z2.mul_left _),
      (hs_geom.mul_left _).tsum_add (hs_z2_0.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_norm_lt_one hz2, hshift_sum, genFunShift]
  have hodd_sum : ∑' m : ℕ, (walshLebesgueConst (2 * m + 1 + 1) : ℂ) * z ^ (2 * m + 1) =
      z * genFunShift (z ^ 2) := by
    rw [hodd_term, tsum_mul_left, genFunShift]
  have hsplit : genFunShift z =
      (∑' k : ℕ, (walshLebesgueConst (2 * k + 1) : ℂ) * z ^ (2 * k)) +
        ∑' k : ℕ, (walshLebesgueConst (2 * k + 1 + 1) : ℂ) * z ^ (2 * k + 1) :=
    tsum_even_add_odd_of_summable hs
  have hshift_eq : genFunShift z = (1 / 2 : ℂ) * (1 - z ^ 2)⁻¹ +
      ((1 + z) ^ 2 / 2 : ℂ) * genFunShift (z ^ 2) := by
    rw [hsplit, heven_sum, hodd_sum]; ring
  have h1pz : 1 + z ≠ 0 := by
    intro h
    have hrev := norm_sub_norm_le (1 : ℂ) (-z)
    simp only [sub_neg_eq_add, h, norm_zero, norm_one, norm_neg] at hrev
    linarith
  have h1mz : 1 - z ≠ 0 :=
    sub_ne_zero.2 (fun h ↦ by rw [← h, norm_one] at hz; exact lt_irrefl 1 hz)
  have h1mz2 : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; exact mul_ne_zero h1mz h1pz
  dsimp [genFunScaled]
  rw [hshift_eq, mul_add,
    show (1 - z) ^ 2 * ((1 / 2 : ℂ) * (1 - z ^ 2)⁻¹) = (1 / 2 : ℂ) * ((1 - z) / (1 + z)) by
      have : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
      rw [this]; field_simp]
  congr 1; ring

private lemma genFunScaled_iterate {z : ℂ} (hz : ‖z‖ < 1) (N : ℕ) :
    genFunScaled z =
      (1 / 2 : ℂ) * ∑ k ∈ Finset.range N,
        (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) +
        (1 / (2 : ℂ) ^ N) * genFunScaled (z ^ (2 ^ N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hzk : ‖z ^ (2 ^ N)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (pow_ne_zero N (by norm_num))
    have hstep := genFunScaled_functional_eq hzk
    rw [show (z ^ (2 ^ N)) ^ 2 = z ^ (2 ^ (N + 1)) by rw [← pow_mul, pow_succ]] at hstep
    rw [ih, Finset.sum_range_succ, hstep, pow_succ']; ring

private lemma norm_genFunScaled_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ ‖z‖) :
    ‖genFunScaled w‖ ≤ 4 * ∑' n : ℕ, ((n : ℝ) + 1) * ‖z‖ ^ n := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt hz
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖z‖ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa using hz)
  have hs1 : Summable (fun n : ℕ ↦ ‖z‖ ^ n) :=
    summable_geometric_of_norm_lt_one (by simpa using hz)
  have hmaj : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖z‖ ^ n) := by
    simpa [add_mul, one_mul] using hs0.add hs1
  have hsn : Summable (fun n : ℕ ↦ ‖(walshLebesgueConst (n + 1) : ℂ) * w ^ n‖) :=
    (summable_walshLebesgueConst_mul_pow hw1).norm
  have hshift_bd : ‖genFunShift w‖ ≤ ∑' n : ℕ, ((n : ℝ) + 1) * ‖z‖ ^ n := by
    calc ‖genFunShift w‖
        ≤ ∑' n : ℕ, ‖(walshLebesgueConst (n + 1) : ℂ) * w ^ n‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) * ‖z‖ ^ n := by
          refine hsn.tsum_le_tsum (fun n ↦ ?_) hmaj
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (walshLebesgueConst_nonneg (n + 1)), norm_pow]
          have hL : walshLebesgueConst (n + 1) ≤ ((n + 1 : ℕ) : ℝ) :=
            walshLebesgueConst_le_self (n + 1)
          push_cast at hL
          exact mul_le_mul hL (pow_le_pow_left₀ (norm_nonneg w) hw n)
            (by positivity) (by positivity)
  have h1w : ‖(1 - w) ^ 2‖ ≤ 4 := by
    rw [norm_pow]
    have h : ‖1 - w‖ ≤ 2 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (1 - w)]
  rw [genFunScaled, norm_mul]
  exact mul_le_mul h1w hshift_bd (norm_nonneg _) (by norm_num)

/-- Fine's Theorem 1 Item 5 (`thm:fine`, L94), complex disc form starting at `n = 1`:
`∑_{n=1}^∞ L_n z^n = (1/2) (z/(1-z)^2) ∑_{k=0}^∞ (1/2^k) (1 - z^(2^k))/(1 + z^(2^k))`
for all `z : ℂ` with `‖z‖ < 1`. -/
theorem walshLebesgueConst_genFun_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (walshLebesgueConst (n + 1) : ℂ) * z ^ (n + 1))
      ((1 / 2 : ℂ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  let H : ℂ := ∑' k : ℕ, (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))
  let C : ℝ := 4 * ∑' n : ℕ, ((n : ℝ) + 1) * ‖z‖ ^ n
  have htail_lim : Tendsto (fun N : ℕ ↦ (1 / (2 : ℂ) ^ N) * genFunScaled (z ^ (2 ^ N)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hbd : ∀ N : ℕ, ‖(1 / (2 : ℂ) ^ N) * genFunScaled (z ^ (2 ^ N))‖ ≤
        C * (1 / 2 : ℝ) ^ N := fun N ↦ by
      have hzk : ‖z ^ (2 ^ N)‖ ≤ ‖z‖ := by
        rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg z) hz.le (pow_ne_zero N (by norm_num))
      rw [norm_mul, norm_div, norm_one, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
        one_div, ← inv_pow, ← one_div]
      calc (1 / 2 : ℝ) ^ N * ‖genFunScaled (z ^ (2 ^ N))‖
          ≤ (1 / 2 : ℝ) ^ N * C := mul_le_mul_of_nonneg_left (norm_genFunScaled_le hz hzk)
            (by positivity)
        _ = C * (1 / 2 : ℝ) ^ N := mul_comm _ _
    have hzero : Tendsto (fun N : ℕ ↦ C * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ norm_nonneg _) hbd
  have hsum_lim : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℂ) * ∑ k ∈ Finset.range N,
        (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))))
      atTop (𝓝 ((1 / 2 : ℂ) * H)) :=
    (summable_genFun_rhs hz).hasSum.tendsto_sum_nat.const_mul (1 / 2 : ℂ)
  have h_scaled : genFunScaled z = (1 / 2 : ℂ) * H := by
    have hconst : Tendsto (fun _ : ℕ ↦ genFunScaled z) atTop (𝓝 (genFunScaled z)) :=
      tendsto_const_nhds
    have hsum_eq : (fun N : ℕ ↦ genFunScaled z) = fun N : ℕ ↦
        (1 / 2 : ℂ) * ∑ k ∈ Finset.range N,
          (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) +
          (1 / (2 : ℂ) ^ N) * genFunScaled (z ^ (2 ^ N)) :=
      funext (genFunScaled_iterate hz)
    rw [hsum_eq] at hconst
    simpa using tendsto_nhds_unique hconst (hsum_lim.add htail_lim)
  have h1mz : (1 - z) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 fun h ↦ by
    rw [← h, norm_one] at hz; exact lt_irrefl 1 hz)
  have hshift_val : genFunShift z = (1 / 2 : ℂ) * (1 / (1 - z) ^ 2) * H := by
    calc genFunShift z = ((1 - z) ^ 2)⁻¹ * ((1 - z) ^ 2 * genFunShift z) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1mz, one_mul]
      _ = ((1 - z) ^ 2)⁻¹ * ((1 / 2 : ℂ) * H) := by rw [← genFunScaled, h_scaled]
      _ = (1 / 2 : ℂ) * (1 / (1 - z) ^ 2) * H := by ring
  have hhas : HasSum (fun n : ℕ ↦ (walshLebesgueConst (n + 1) : ℂ) * z ^ n) (genFunShift z) :=
    (summable_walshLebesgueConst_mul_pow hz).hasSum
  have hmul : HasSum (fun n : ℕ ↦ ((walshLebesgueConst (n + 1) : ℂ) * z ^ n) * z)
      (genFunShift z * z) := hhas.mul_right z
  have hfun : (fun n : ℕ ↦ ((walshLebesgueConst (n + 1) : ℂ) * z ^ n) * z) =
      fun n : ℕ ↦ (walshLebesgueConst (n + 1) : ℂ) * z ^ (n + 1) := by
    ext n; rw [pow_succ]; ring
  have hval : genFunShift z * z = (1 / 2 : ℂ) * (z / (1 - z) ^ 2) * H := by
    rw [hshift_val]; ring
  rwa [hfun, hval] at hmul

/-- Generating function for `L_n` on the unit disc starting at `n = 0` (`L_0 = 0`). -/
theorem walshLebesgueConst_genFun_complex_from_zero {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (walshLebesgueConst n : ℂ) * z ^ n)
      ((1 / 2 : ℂ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  have hs0 := summable_walshLebesgueConst_from_zero hz
  have htsum : ∑' n : ℕ, (walshLebesgueConst n : ℂ) * z ^ n =
      (1 / 2 : ℂ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) := by
    rw [hs0.tsum_eq_zero_add]
    simp only [walshLebesgueConst_zero, Complex.ofReal_zero, zero_mul, zero_add]
    exact (walshLebesgueConst_genFun_complex hz).tsum_eq
  exact htsum ▸ hs0.hasSum

/-- Real-variable version of Fine's Theorem 1 Item 5 (`thm:fine`, L94) for `|z| < 1`. -/
theorem walshLebesgueConst_genFun_real {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ walshLebesgueConst (n + 1) * z ^ (n + 1))
      ((1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  have hC := Complex.reCLM.hasSum
    (walshLebesgueConst_genFun_complex (z := (z : ℂ)) (by simpa [Complex.norm_real] using hz))
  have hlhs : (fun n : ℕ ↦ Complex.reCLM ((walshLebesgueConst (n + 1) : ℂ) *
      (z : ℂ) ^ (n + 1))) = fun n : ℕ ↦ walshLebesgueConst (n + 1) * z ^ (n + 1) := by
    ext n
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  have hrhs_cast : (∑' k : ℕ, (1 / (2 : ℂ) ^ k) *
      ((1 - (z : ℂ) ^ (2 ^ k)) / (1 + (z : ℂ) ^ (2 ^ k)))) =
      (((∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext k; push_cast; rfl
  rw [hlhs, hrhs_cast] at hC
  have hrhs : Complex.reCLM ((1 / 2 : ℂ) * ((z : ℂ) / (1 - (z : ℂ)) ^ 2) *
      (((∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ))) =
      (1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) := by
    have : (1 / 2 : ℂ) * ((z : ℂ) / (1 - (z : ℂ)) ^ 2) *
        (((∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
          ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.reCLM_apply, Complex.ofReal_re]
  rwa [hrhs] at hC

/-- Real-variable generating function for `L_n` starting at `n = 0` (`|z| < 1`). -/
theorem walshLebesgueConst_genFun_real_from_zero {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ walshLebesgueConst n * z ^ n)
      ((1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  have hC := Complex.reCLM.hasSum
    (walshLebesgueConst_genFun_complex_from_zero (z := (z : ℂ))
      (by simpa [Complex.norm_real] using hz))
  have hlhs : (fun n : ℕ ↦ Complex.reCLM ((walshLebesgueConst n : ℂ) * (z : ℂ) ^ n)) =
      fun n : ℕ ↦ walshLebesgueConst n * z ^ n := by
    ext n
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  have hrhs_cast : (∑' k : ℕ, (1 / (2 : ℂ) ^ k) *
      ((1 - (z : ℂ) ^ (2 ^ k)) / (1 + (z : ℂ) ^ (2 ^ k)))) =
      (((∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext k; push_cast; rfl
  rw [hlhs, hrhs_cast] at hC
  have hrhs : Complex.reCLM ((1 / 2 : ℂ) * ((z : ℂ) / (1 - (z : ℂ)) ^ 2) *
      (((∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ))) =
      (1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) := by
    have : (1 / 2 : ℂ) * ((z : ℂ) / (1 - (z : ℂ)) ^ 2) *
        (((∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
          ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.reCLM_apply, Complex.ofReal_re]
  rwa [hrhs] at hC

end Papers.arxiv_2412_03164
