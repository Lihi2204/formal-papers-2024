module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, "Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random
   Function", arXiv:2410.10189, https://arxiv.org/abs/2410.10189. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10189.AndreevBound
public import Papers.arxiv_2410_10189.Defs
public import Papers.arxiv_2410_10189.GraphCleaning
public import Papers.arxiv_2410_10189.RandomFunction
public import CslibFrontier.Foundations.Data.BitString.Parity
import Papers.arxiv_2410_10189.Balancing
import Papers.arxiv_2410_10189.GraphLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Strong-Composition Lower Bounds and Non-Vacuity Witnesses

Formalizes the headline theorems (Section 1.1 and the end of Section 3.3) of Chukhin, Kulikov,
and Mihajlin (`arXiv:2410.10189`), combining `andreev_bound_l_k`, `protocol_balancing`
(Bonet–Buss 1994), and `balanced_hard_random_function`:

* `main_classes_eps` and `main_classes` (Theorem `theorem:main_classes`,
  `inverse-andreev.tex:172-174`, `861-871`).
* `main_eps`, `main`, and `main_depth` (Corollary `theorem:main`,
  `inverse-andreev.tex:167-169`, `527-531`).
* Unconditional non-degenerate joint-hypothesis witnesses (`witness_balanced_and_protocol`,
  `witness_bipartite_graph`, `witness_formal_complexity_measure`).
-/

public section

namespace Papers.arxiv_2410_10189

open Cslib Cslib.Circuits Cslib.Communication Finset Filter

/-! ### Main results: `theorem:main_classes` and `theorem:main` -/

/-- For `r ≥ 2`, `exp (-2 / r) ≤ 1 - 1 / r` (`inverse-andreev.tex:850`). -/
private theorem exp_neg_two_div_le_one_sub_inv {r : ℕ} (hr : 2 ≤ r) :
    Real.exp (-2 / (r : ℝ)) ≤ 1 - 1 / (r : ℝ) := by
  have hr_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h1mr_pos : 0 < 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hr_pos (by norm_num)).2 (by linarith)
    linarith
  have hinv_le : (1 - 1 / (r : ℝ))⁻¹ ≤ Real.exp (2 / (r : ℝ)) := by
    have h1 : (1 - 1 / (r : ℝ))⁻¹ ≤ 1 + 2 / (r : ℝ) := by
      rw [inv_le_iff_one_le_mul₀' h1mr_pos]
      have hmul : (1 - 1 / (r : ℝ)) * (1 + 2 / (r : ℝ)) =
          1 + (1 / (r : ℝ)) * (1 - 2 / (r : ℝ)) := by ring
      have h2r : 2 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).2 hr_R
      nlinarith [show 0 ≤ 1 / (r : ℝ) by positivity]
    exact h1.trans (by linarith [Real.add_one_le_exp (2 / (r : ℝ))])
  have := inv_anti₀ (inv_pos.2 h1mr_pos) hinv_le
  rwa [inv_inv, ← Real.exp_neg, ← neg_div] at this

/-- For any fixed `c > 0` and `δ > 0`, eventually `(2^r)^δ ≥ c * r^2`. -/
private theorem eventually_const_mul_sq_le_two_rpow {c δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, c * (r : ℝ) ^ 2 ≤ ((2 ^ r : ℕ) : ℝ) ^ δ := by
  have hbase : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hlog_pos : 0 < Real.log ((2 : ℝ) ^ δ) := Real.log_pos hbase
  set a := Real.log ((2 : ℝ) ^ δ)
  -- For all `r : ℕ`, `exp (a * r) ≥ (a * r)^3 / 6`, so `(2^r)^δ = exp(a * r) ≥ (a^3 / 6) * r^3`.
  refine eventually_atTop.2 ⟨Nat.ceil (6 * max c 1 / a ^ 3) + 1, fun r hr => ?_⟩
  have hpow_eq : ((2 ^ r : ℕ) : ℝ) ^ δ = Real.exp (a * (r : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (r : ℝ) δ,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by positivity)]
  rw [hpow_eq]
  have har_nn : 0 ≤ a * (r : ℝ) := mul_nonneg hlog_pos.le (Nat.cast_nonneg r)
  have hexp_ge : (a * (r : ℝ)) ^ 3 / 6 ≤ Real.exp (a * (r : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg har_nn 4
    have hterm : (a * (r : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ range 4, (a * (r : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
      single_le_sum (f := fun i => (a * (r : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (mem_range.2 (by norm_num : 3 < 4))
    have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3] at hterm
    exact hterm.trans hsum
  have hr_ge : 6 * max c 1 / a ^ 3 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (6 * max c 1 / a ^ 3) ≤ r))
  have ha3_pos : 0 < a ^ 3 := pow_pos hlog_pos 3
  have hcr : 6 * max c 1 ≤ a ^ 3 * (r : ℝ) := by
    have := (div_le_iff₀ ha3_pos).1 hr_ge
    linarith
  have hc_le : c ≤ max c 1 := le_max_left c 1
  have hsq_nn : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
  have hstep : c * (r : ℝ) ^ 2 ≤ (a * (r : ℝ)) ^ 3 / 6 := by
    have h1 : (a * (r : ℝ)) ^ 3 / 6 = (a ^ 3 * (r : ℝ)) / 6 * (r : ℝ) ^ 2 := by ring
    rw [h1]
    nlinarith
  exact hstep.trans hexp_ge

/-- **Theorem `theorem:main_classes` (`inverse-andreev.tex:172-174`, `861-871`)** (`∀ ε > 0`
form): for every `ε > 0`, for all sufficiently large `r` (`m = 2^r`, `n = m * r`), and
every `0.49`-balanced `f ∈ B_r`, every protocol `p` solving `KW_{XOR_m} ⊛ KW_f` has at least
`n ^ (2 - ε) * L_{3/4}(f)` leaves. -/
theorem main_classes_eps {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      ∀ (f : BooleanFunction r), IsAlphaBalanced (49 / 100) f →
        ∀ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
            (Fin (2 ^ r) × Fin r),
          SolvesStrongKW (parity (2 ^ r)) f p →
          (((2 ^ r * r : ℕ) : ℝ) ^ (2 - ε)) * (approxFormulaSize (3 / 4) f : ℝ) ≤
            (p.leafCount : ℝ) := by
  set ε₀ : ℝ := min (ε / 2) 1
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
  set k : ℝ := 1 + (2 : ℝ) ^ (8 / ε₀)
  have hk2 : 2 ≤ k := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (8 / ε₀) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  set γ : ℝ := bonetBussGamma k
  have hγ_sub : γ - 1 ≤ ε₀ / 8 := by
    rw [show γ - 1 = 1 / (1 + Real.logb 2 (k - 1)) from bonetBussGamma_sub_one k]
    have hkm1 : k - 1 = (2 : ℝ) ^ (8 / ε₀) := by simp [k]
    rw [hkm1, Real.logb_rpow (by norm_num) (by norm_num)]
    have hpos : 0 < 1 + 8 / ε₀ := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have h8 : 8 * (1 : ℝ) ≤ ε₀ * (8 / ε₀) := by field_simp [hε₀_pos.ne']; linarith
    nlinarith
  set α : ℝ := 12 * Real.log 2 * k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by positivity
  have hev1 := eventually_const_mul_sq_le_two_rpow (c := 12 * α * Real.exp (2 * α))
    (δ := ε₀ / 2) (by positivity)
  have hev2 := eventually_const_mul_sq_le_two_rpow (c := 1) (δ := ε / 2) (by positivity)
  have hev_αr : ∀ᶠ r : ℕ in atTop, 1 ≤ 12 * α * (r : ℝ) ^ 2 := by
    refine eventually_atTop.2 ⟨Nat.ceil (1 / (12 * α)) + 1, fun r hr => ?_⟩
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hr_c : 1 / (12 * α) ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ r))
    have : 1 ≤ 12 * α * (r : ℝ) := (div_le_iff₀' (by positivity)).1 hr_c
    nlinarith
  filter_upwards [eventually_ge_atTop 2, hev_αr, hev1, hev2] with r hr2 hαr hbig1 hbig2
  intro f hf p hp
  let m := 2 ^ r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hL34_pos : 1 ≤ approxFormulaSize (3 / 4) f := one_le_approxFormulaSize_of_alphaBalanced hf
  have hL34_posR : (0 : ℝ) < (approxFormulaSize (3 / 4) f : ℝ) := Nat.cast_pos.2 hL34_pos
  have hL34_le : (approxFormulaSize (3 / 4) f : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 := approxFormulaSize_le_two_pow_mul (q := 3 / 4) (by norm_num) f
    have h2 : r ≤ m := Nat.lt_two_pow_self.le
    have h3 : m * r ≤ m * m := Nat.mul_le_mul_left m h2
    have h4 : approxFormulaSize (3 / 4) f ≤ m ^ 2 := by rw [sq]; exact h1.trans h3
    exact_mod_cast h4
  have hm_bound :
      ((m : ℝ) ^ (2 - ε₀)) * (approxFormulaSize (3 / 4) f : ℝ) ≤ (p.leafCount : ℝ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨p', hp'_run, hp'_depth, hp'_leaf⟩ := protocol_balancing hk2 p
    have hp'_solves : SolvesStrongKW (parity m) f p' := by
      intro X hX Y hY
      rw [hp'_run]
      exact hp X hX Y hY
    have hp_le_m4 : (p.leafCount : ℝ) ≤ (m : ℝ) ^ (4 : ℕ) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
      have h2m : (m : ℝ) ^ (2 - ε₀) ≤ (m : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      calc (p.leafCount : ℝ) ≤ (m : ℝ) ^ (2 - ε₀) * (approxFormulaSize (3 / 4) f : ℝ) := hlt.le
        _ ≤ (m : ℝ) ^ (2 : ℝ) * (m : ℝ) ^ (2 : ℕ) :=
            mul_le_mul h2m hL34_le hL34_posR.le (by positivity)
        _ = (m : ℝ) ^ (4 : ℕ) := by rw [Real.rpow_two]; ring
    have hlog_p : Real.logb 2 (p.leafCount : ℝ) ≤ 4 * (r : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Nat.cast_pos.2 p.leafCount_pos) hp_le_m4
      have h2 : Real.logb 2 ((m : ℝ) ^ (4 : ℕ)) = 4 * (r : ℝ) := by
        rw [Real.logb_pow, show (m : ℝ) = (2 : ℝ) ^ r by simp [m], Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      linarith
    have hp'_depth_le : (p'.depth : ℝ) ≤ α * (r : ℝ) := by
      calc (p'.depth : ℝ) ≤ 3 * Real.log 2 * k * Real.logb 2 p.leafCount := hp'_depth
        _ ≤ 3 * Real.log 2 * k * (4 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_p (by positivity)
        _ = α * (r : ℝ) := by simp only [α]; ring
    have hp'_leaf_lt :
        (p'.leafCount : ℝ) < (m : ℝ) ^ (2 - ε₀ / 2) * (approxFormulaSize (3 / 4) f : ℝ) := by
      have hγ_pos : 0 < γ := by linarith [one_lt_bonetBussGamma hk2]
      have h1 : (p'.leafCount : ℝ) < ((m : ℝ) ^ (2 - ε₀) * (approxFormulaSize (3 / 4) f : ℝ)) ^ γ :=
        hp'_leaf.trans_lt (Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt hγ_pos)
      have h2 : ((m : ℝ) ^ (2 - ε₀) * (approxFormulaSize (3 / 4) f : ℝ)) ^ γ ≤
          (m : ℝ) ^ (2 - ε₀ / 2) * (approxFormulaSize (3 / 4) f : ℝ) := by
        rw [Real.mul_rpow (by positivity) hL34_posR.le, ← Real.rpow_mul hm_pos.le]
        have hL_split : (approxFormulaSize (3 / 4) f : ℝ) ^ γ =
            (approxFormulaSize (3 / 4) f : ℝ) ^ (γ - 1) * (approxFormulaSize (3 / 4) f : ℝ) := by
          rw [← Real.rpow_add_one hL34_posR.ne', sub_add_cancel]
        rw [hL_split, ← mul_assoc]
        have hL_pow :
            (approxFormulaSize (3 / 4) f : ℝ) ^ (γ - 1) ≤ (m : ℝ) ^ (2 * (γ - 1)) := by
          calc (approxFormulaSize (3 / 4) f : ℝ) ^ (γ - 1)
              ≤ ((m : ℝ) ^ (2 : ℕ)) ^ (γ - 1) :=
                Real.rpow_le_rpow hL34_posR.le hL34_le (by linarith [one_lt_bonetBussGamma hk2])
            _ = (m : ℝ) ^ (2 * (γ - 1)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, Nat.cast_ofNat]
        have hcomb : (m : ℝ) ^ ((2 - ε₀) * γ) * (approxFormulaSize (3 / 4) f : ℝ) ^ (γ - 1) ≤
            (m : ℝ) ^ (2 - ε₀ / 2) := by
          calc (m : ℝ) ^ ((2 - ε₀) * γ) * (approxFormulaSize (3 / 4) f : ℝ) ^ (γ - 1)
              ≤ (m : ℝ) ^ ((2 - ε₀) * γ) * (m : ℝ) ^ (2 * (γ - 1)) :=
                mul_le_mul_of_nonneg_left hL_pow (by positivity)
            _ = (m : ℝ) ^ ((2 - ε₀) * γ + 2 * (γ - 1)) := (Real.rpow_add hm_pos _ _).symm
            _ ≤ (m : ℝ) ^ (2 - ε₀ / 2) := by
                refine Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)) ?_
                have hγ1 : 0 ≤ γ - 1 := by linarith [one_lt_bonetBussGamma hk2]
                nlinarith
        exact mul_le_mul_of_nonneg_right hcomb hL34_posR.le
      exact h1.trans_le h2
    have hand := andreev_bound_l_k hr2 hα_pos hαr hf hp'_solves hp'_depth_le
    have hexp_lb : Real.exp (-2 * α) ≤ (1 - 1 / (r : ℝ)) ^ (α * (r : ℝ)) := by
      have h1 := exp_neg_two_div_le_one_sub_inv hr2
      have h2 := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by positivity : 0 ≤ α * (r : ℝ))
      rw [← Real.exp_mul] at h2
      have hmul : -2 / (r : ℝ) * (α * (r : ℝ)) = -2 * α := by field_simp [hr_pos.ne']
      rwa [hmul] at h2
    have hlow :
        (m : ℝ) ^ (2 - ε₀ / 2) * (approxFormulaSize (3 / 4) f : ℝ) ≤ (p'.leafCount : ℝ) := by
      have hratio : (m : ℝ) ^ (2 - ε₀ / 2) ≤
          (m : ℝ) ^ 2 / (12 * α * (r : ℝ) ^ 2) * Real.exp (-2 * α) := by
        rw [show (-2 : ℝ) * α = -(2 * α) by ring, Real.exp_neg, ← div_eq_mul_inv, div_div,
          le_div_iff₀ (by positivity)]
        have hsplit : (m : ℝ) ^ (2 : ℕ) = (m : ℝ) ^ (2 - ε₀ / 2) * (m : ℝ) ^ (ε₀ / 2) := by
          rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_two]
        rw [hsplit]
        have hbig1' : 12 * α * (r : ℝ) ^ 2 * Real.exp (2 * α) ≤ (m : ℝ) ^ (ε₀ / 2) := by
          simpa [m, mul_assoc, mul_comm, mul_left_comm] using hbig1
        exact mul_le_mul_of_nonneg_left hbig1' (by positivity)
      calc (m : ℝ) ^ (2 - ε₀ / 2) * (approxFormulaSize (3 / 4) f : ℝ)
          ≤ ((m : ℝ) ^ 2 / (12 * α * (r : ℝ) ^ 2) * Real.exp (-2 * α)) *
              (approxFormulaSize (3 / 4) f : ℝ) :=
            mul_le_mul_of_nonneg_right hratio hL34_posR.le
        _ = (m : ℝ) ^ 2 * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              Real.exp (-2 * α) := by ring
        _ ≤ (m : ℝ) ^ 2 * (approxFormulaSize (3 / 4) f : ℝ) / (12 * α * (r : ℝ) ^ 2) *
              (1 - 1 / (r : ℝ)) ^ (α * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_lb (by positivity)
        _ ≤ (p'.leafCount : ℝ) := hand
    linarith
  have hn_le_m : (((2 ^ r * r : ℕ) : ℝ) ^ (2 - ε)) ≤ (m : ℝ) ^ (2 - ε₀) := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) hr_pos.le]
    have hsplit : (m : ℝ) ^ (2 - ε₀) = (m : ℝ) ^ (2 - ε) * (m : ℝ) ^ (ε - ε₀) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
    calc (r : ℝ) ^ (2 - ε) ≤ (r : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith)
      _ = (r : ℝ) ^ (2 : ℕ) := Real.rpow_two _
      _ ≤ (m : ℝ) ^ (ε / 2) := by simpa [m] using hbig2
      _ ≤ (m : ℝ) ^ (ε - ε₀) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  exact (mul_le_mul_of_nonneg_right hn_le_m hL34_posR.le).trans hm_bound

/-- **Theorem `theorem:main_classes` (`inverse-andreev.tex:172-174`, `861-871`)** (single
explicit `o(1)` exponent form): there exists `δ : ℕ → ℝ` with `δ(r) → 0` such that for all
sufficiently large `r` (`m = 2^r`, `n = m * r`), every `0.49`-balanced `f ∈ B_r`, and every
protocol `p` solving `KW_{XOR_m} ⊛ KW_f`, `p.leafCount ≥ n ^ (2 - δ(r)) * L_{3/4}(f)`. -/
theorem main_classes :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop,
        ∀ (f : BooleanFunction r), IsAlphaBalanced (49 / 100) f →
          ∀ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
              (Fin (2 ^ r) × Fin r),
            SolvesStrongKW (parity (2 ^ r)) f p →
            (((2 ^ r * r : ℕ) : ℝ) ^ (2 - δ r)) * (approxFormulaSize (3 / 4) f : ℝ) ≤
              (p.leafCount : ℝ) := by
  classical
  have hN : ∀ j : ℕ, ∃ N : ℕ, ∀ r ≥ N,
      ∀ (f : BooleanFunction r), IsAlphaBalanced (49 / 100) f →
        ∀ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
            (Fin (2 ^ r) × Fin r),
          SolvesStrongKW (parity (2 ^ r)) f p →
          (((2 ^ r * r : ℕ) : ℝ) ^ (2 - 1 / ((j + 1 : ℕ) : ℝ))) *
            (approxFormulaSize (3 / 4) f : ℝ) ≤ (p.leafCount : ℝ) := fun j =>
    eventually_atTop.1 (main_classes_eps (ε := 1 / ((j + 1 : ℕ) : ℝ)) (by positivity))
  choose N₀ hN₀ using hN
  let R : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N₀ 0) fun j prev => max (prev + 1) (N₀ (j + 1))
  have hR_strict : StrictMono R := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (R j)) (le_max_left _ _)
  have hR_ge : ∀ j, N₀ j ≤ R j := by
    intro j; cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hR_ge_id : ∀ j, j ≤ R j := fun j => hR_strict.id_le j
  have hex : ∀ r : ℕ, ∃ j : ℕ, r < R (j + 1) := fun r =>
    ⟨r, lt_of_le_of_lt (hR_ge_id r) (hR_strict (Nat.lt_succ_self r))⟩
  let δ : ℕ → ℝ := fun r => 1 / ((Nat.find (hex r) + 1 : ℕ) : ℝ)
  refine ⟨δ, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
    refine ⟨R J, fun r hr => ?_⟩
    simp only [δ, Real.dist_eq, sub_zero]
    set j := Nat.find (hex r)
    have hj_ge : J ≤ j := by
      by_contra hlt
      push Not at hlt
      have hspec : r < R (j + 1) := Nat.find_spec (hex r)
      have hle : R (j + 1) ≤ R J := hR_strict.monotone (by omega : j + 1 ≤ J)
      omega
    rw [abs_of_pos (by positivity)]
    calc 1 / ((j + 1 : ℕ) : ℝ) ≤ 1 / ((J + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hj_ge 1)
      _ < ε := by simpa [Nat.cast_add, Nat.cast_one] using hJ
  · refine eventually_atTop.2 ⟨R 0, fun r hr => ?_⟩
    simp only [δ]
    set j := Nat.find (hex r)
    have hRj_le : R j ≤ r := by
      cases hj : j with
      | zero => exact hr
      | succ j' =>
        have hmin := Nat.find_min (hex r) (show j' < Nat.find (hex r) by omega)
        exact not_lt.1 hmin
    exact hN₀ j r ((hR_ge j).trans hRj_le)

/-- **Corollary `theorem:main` (`inverse-andreev.tex:167-169`, `527-531`)** (single explicit
`o(1)` exponent form): there exists `δ : ℕ → ℝ` with `δ(r) → 0` such that with probability
`1 - o(1)` over a uniformly random `f ∈ B_r`, every protocol solving `KW_{XOR_{2^r}} ⊛ KW_f`
has at least `n ^ (3 - δ(r))` leaves, where `n = 2^r * r`. -/
theorem main :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      Tendsto
        (fun r : ℕ =>
          uniformProb (n := r) fun f =>
            ∀ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
                (Fin (2 ^ r) × Fin r),
              SolvesStrongKW (parity (2 ^ r)) f p →
              ((2 ^ r * r : ℕ) : ℝ) ^ (3 - δ r) ≤ (p.leafCount : ℝ))
        atTop (nhds 1) := by
  classical
  obtain ⟨δ₀, hδ₀_tend, hδ₀_ev⟩ := main_classes
  let err : ℕ → ℝ := fun r => Real.logb 2 (10 * (r : ℝ) ^ 2) / (r : ℝ)
  let δ : ℕ → ℝ := fun r => δ₀ r + err r
  have herr_tend : Tendsto err atTop (nhds 0) := by
    -- Elementary squeeze: for `r ≥ 1`, `0 ≤ log (10 * r^2) / r ≤ 20 / √r`? Even simpler:
    -- `log r = 2 * log √r ≤ 2 * √r`, so `0 ≤ log r / r ≤ 2 / √r → 0`!
    have hlog_div : Tendsto (fun r : ℕ => Real.log (r : ℝ) / (r : ℝ)) atTop (nhds 0) := by
      have hsq : Tendsto (fun r : ℕ => 2 / Real.sqrt (r : ℝ)) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨Nat.ceil ((2 / ε) ^ 2) + 1, fun r hr => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hr_gt : (2 / ε) ^ 2 < (r : ℝ) := by
          have h1 : (2 / ε) ^ 2 ≤ (Nat.ceil ((2 / ε) ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ((2 / ε) ^ 2) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        have hsqrt_gt : 2 / ε < Real.sqrt (r : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
          exact Real.sqrt_lt_sqrt (by positivity) hr_gt
        have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := by
          have : 0 < 2 / ε := by positivity
          linarith
        rw [div_lt_iff₀ hsqrt_pos]
        have := (div_lt_iff₀ hε).1 hsqrt_gt
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with r hr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        exact div_nonneg (Real.log_nonneg hr1) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
        have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hr_pos
        have hlog_sq : Real.log (r : ℝ) = 2 * Real.log (Real.sqrt (r : ℝ)) := by
          have := Real.log_pow (Real.sqrt (r : ℝ)) 2
          rw [Real.sq_sqrt hr_pos.le] at this
          simpa using this
        have hle : Real.log (Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        rw [hlog_sq, div_le_div_iff₀ hr_pos hsqrt_pos]
        have hmul_sq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
          Real.mul_self_sqrt hr_pos.le
        nlinarith
    have hmul : Tendsto (fun r : ℕ => Real.log (10 * (r : ℝ) ^ 2) / (r : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun r : ℕ => Real.log 10 / (r : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Tendsto (fun r : ℕ => 2 * (Real.log (r : ℝ) / (r : ℝ))) atTop (nhds 0) := by
        simpa using hlog_div.const_mul 2
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat,
        add_div, mul_div_assoc]
    have hdiv := hmul.div_const (Real.log 2)
    rw [zero_div] at hdiv
    refine hdiv.congr' (Eventually.of_forall fun r => ?_)
    simp only [err, Real.logb, div_div, mul_comm (Real.log 2)]
  refine ⟨δ, by simpa using hδ₀_tend.add herr_tend, ?_⟩
  have hbh := balanced_hard_random_function (α := 49 / 100) (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbh tendsto_const_nhds ?_ ?_
  · filter_upwards [hδ₀_ev, eventually_ge_atTop 2] with r hmc hr2
    refine uniformProb_mono fun f ⟨hbal, hhard⟩ => ?_
    intro p hp
    have hlow := hmc f hbal p hp
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
    have hn_pos : (0 : ℝ) < ((2 ^ r * r : ℕ) : ℝ) := by positivity
    have hlog_r : Real.logb 2 (r : ℝ) ≤ (r : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hr_pos, Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self.le
    have hlog_r_pos : 0 < Real.logb 2 (r : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < r))
    have hL34_ge : ((2 ^ r * r : ℕ) : ℝ) / (10 * (r : ℝ) ^ 2) ≤
        (approxFormulaSize (3 / 4) f : ℝ) := by
      have h1 : (2 ^ r : ℝ) / (r : ℝ) ≤ (2 ^ r : ℝ) / Real.logb 2 (r : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlog_r_pos hlog_r
      have h2 : ((2 ^ r * r : ℕ) : ℝ) / (10 * (r : ℝ) ^ 2) =
          (1 / 10 : ℝ) * ((2 ^ r : ℝ) / (r : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hr_pos.ne']
      linarith
    have h10r2_le : 10 * (r : ℝ) ^ 2 ≤ ((2 ^ r * r : ℕ) : ℝ) ^ (err r) := by
      have hn_ge : (2 : ℝ) ^ r ≤ ((2 ^ r * r : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
      have herr_nn : 0 ≤ err r := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        exact div_nonneg (Real.logb_nonneg (by norm_num) (by nlinarith)) hr_pos.le
      calc 10 * (r : ℝ) ^ 2 = (2 : ℝ) ^ Real.logb 2 (10 * (r : ℝ) ^ 2) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ = ((2 : ℝ) ^ r) ^ (err r) := by
            rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; simp only [err]; field_simp [hr_pos.ne']
        _ ≤ ((2 ^ r * r : ℕ) : ℝ) ^ (err r) := Real.rpow_le_rpow (by positivity) hn_ge herr_nn
    calc ((2 ^ r * r : ℕ) : ℝ) ^ (3 - δ r)
        = ((2 ^ r * r : ℕ) : ℝ) ^ (2 - δ₀ r) *
            (((2 ^ r * r : ℕ) : ℝ) / ((2 ^ r * r : ℕ) : ℝ) ^ (err r)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← mul_assoc,
            ← Real.rpow_add_one hn_pos.ne', ← Real.rpow_add hn_pos]
          congr 1; simp only [δ]; ring
      _ ≤ ((2 ^ r * r : ℕ) : ℝ) ^ (2 - δ₀ r) *
            (((2 ^ r * r : ℕ) : ℝ) / (10 * (r : ℝ) ^ 2)) := by
          gcongr
      _ ≤ ((2 ^ r * r : ℕ) : ℝ) ^ (2 - δ₀ r) * (approxFormulaSize (3 / 4) f : ℝ) :=
          mul_le_mul_of_nonneg_left hL34_ge (by positivity)
      _ ≤ (p.leafCount : ℝ) := hlow
  · exact Eventually.of_forall fun r => uniformProb_le_one _

/-- **Corollary `theorem:main` (`∀ ε > 0` form)**: for every `ε > 0`, with probability
`1 - o(1)` over a uniformly random `f ∈ B_r`, every protocol solving `KW_{XOR_{2^r}} ⊛ KW_f`
has at least `n ^ (3 - ε)` leaves (`n = 2^r * r`). -/
theorem main_eps {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun r : ℕ =>
        uniformProb (n := r) fun f =>
          ∀ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
              (Fin (2 ^ r) × Fin r),
            SolvesStrongKW (parity (2 ^ r)) f p →
            ((2 ^ r * r : ℕ) : ℝ) ^ (3 - ε) ≤ (p.leafCount : ℝ))
      atTop (nhds 1) := by
  obtain ⟨δ, hδ_tend, hmain⟩ := main
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds ?_ ?_
  · have hev : ∀ᶠ r : ℕ in atTop, δ r ≤ ε :=
      (hδ_tend.eventually (gt_mem_nhds hε)).mono fun _ h => h.le
    filter_upwards [hev, eventually_ge_atTop 1] with r hδr hr1
    refine uniformProb_mono fun f hf p hp => ?_
    have hn1 : (1 : ℝ) ≤ ((2 ^ r * r : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ r * r := Nat.mul_pos (Nat.pow_pos (by norm_num)) hr1
      exact_mod_cast this
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans (hf p hp)
  · exact Eventually.of_forall fun r => uniformProb_le_one _

/-- **Depth lower bound corollary (`inverse-andreev.tex:164-165`)**:
With probability `1 - o(1)`, any protocol solving `KW_{XOR_{2^r}} ⊛ KW_f` has depth at least
`(3 - o(1)) * log₂ n` where `n = 2^r * r`. -/
theorem main_depth :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
      Tendsto
        (fun r : ℕ =>
          uniformProb (n := r) fun f =>
            ∀ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
                (Fin (2 ^ r) × Fin r),
              SolvesStrongKW (parity (2 ^ r)) f p →
              (3 - δ r) * Real.logb 2 ((2 ^ r * r : ℕ) : ℝ) ≤ (p.depth : ℝ))
        atTop (nhds 1) := by
  obtain ⟨δ, hδ_tend, hmain⟩ := main
  refine ⟨δ, hδ_tend, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr1
    refine uniformProb_mono fun f hf p hp => ?_
    have hn_pos : (0 : ℝ) < ((2 ^ r * r : ℕ) : ℝ) := by positivity
    have hleaf := hf p hp
    have hpow : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ p.depth := by
      exact_mod_cast p.leafCount_le_two_pow_depth
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hn_pos _)
      (hleaf.trans hpow)
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h1
    exact h1
  · exact Eventually.of_forall fun r => uniformProb_le_one _

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate witness for `theorem:main_classes` and `theorem:andreev_bound_l_k`:
for every `r ≥ 2`, `f = parity r` is `0.49`-balanced and there exists an explicit
deterministic protocol solving `KW_{XOR_{2^r}} ⊛ KW_f`. -/
theorem witness_balanced_and_protocol {r : ℕ} (hr : 2 ≤ r) :
    IsAlphaBalanced (49 / 100) (parity r) ∧
      ∃ p : Protocol (Fin (2 ^ r) → BitString r) (Fin (2 ^ r) → BitString r)
          (Fin (2 ^ r) × Fin r),
        SolvesStrongKW (parity (2 ^ r)) (parity r) p := by
  classical
  refine ⟨?_, ?_⟩
  · rw [isAlphaBalanced_iff, card_filter_parity_eq_false (by omega),
      card_filter_parity_eq_true (by omega)]
    have hpow : (2 ^ (r - 1) : ℝ) * 2 = (2 ^ r : ℝ) := by
      exact_mod_cast Nat.two_pow_pred_mul_two (by omega : 0 < r)
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by positivity
    push_cast
    constructor <;> linarith
  · let m := 2 ^ r
    have hm_pos : 0 < m := Nat.pow_pos (by norm_num)
    let enc : (Fin m → BitString r) → BitString (m * r) := fun X k =>
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    let dec : BitString (m * r) → Fin m → BitString r := fun w i j =>
      w (finProdFinEquiv (i, j))
    have hdec_enc : ∀ X, dec (enc X) = X := fun X => by
      funext i j; simp only [dec, enc, Equiv.symm_apply_apply]
    let bobOut (X Y : Fin m → BitString r) : Fin m × Fin r :=
      if h : ∃ ij : Fin m × Fin r, StrongCompRel (parity r) X Y ij then h.choose
      else (⟨0, hm_pos⟩, ⟨0, by omega⟩)
    let p : Protocol (Fin m → BitString r) (Fin m → BitString r) (Fin m × Fin r) :=
      Protocol.aliceSend (m * r) enc fun wX =>
        Protocol.bobSend (m * r) enc fun wY =>
          Protocol.output (bobOut (dec wX) (dec wY))
    refine ⟨p, fun X hX Y hY => ?_⟩
    simp only [p, Protocol.run_aliceSend, Protocol.run_bobSend, Protocol.run_output, hdec_enc,
      bobOut]
    have hex : ∃ ij : Fin m × Fin r, StrongCompRel (parity r) X Y ij := by
      have hne_comp :
          blockCompose (parity m) (parity r) X ≠ blockCompose (parity m) (parity r) Y := by
        rw [show blockCompose (parity m) (parity r) X = true from hX,
          show blockCompose (parity m) (parity r) Y = false from hY]
        decide
      have hne_row : rowApply (parity r) X ≠ rowApply (parity r) Y := fun h => by
        rw [blockCompose_apply, blockCompose_apply] at hne_comp
        exact hne_comp (congrArg (parity m) h)
      obtain ⟨i, hi⟩ : ∃ i : Fin m, parity r (X i) ≠ parity r (Y i) := by
        by_contra hall
        push Not at hall
        exact hne_row (funext fun i => by simp only [rowApply_apply, hall i])
      obtain ⟨j, hj⟩ : ∃ j : Fin r, X i j ≠ Y i j := by
        by_contra hall; push Not at hall; exact hi (congrArg (parity r) (funext hall))
      exact ⟨(i, j), hj, hi⟩
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec

/-- Non-degenerate witness for the bipartite graph lemmas (`khrapchenko_subadditive`,
`minimal_degree_balancing`): `hypercubeGraph 4` has `8` left vertices, `8` right vertices,
and `ψ = 16`. -/
theorem witness_bipartite_graph :
    (hypercubeGraph 4).left.card = 8 ∧
      (hypercubeGraph 4).right.card = 8 ∧
      (hypercubeGraph 4).graphMeasure = 16 := by
  have h1 := block_graph_properties (r := 2) (s := 2) (by norm_num)
    (parity 2) (univ.filter fun x => parity 2 x = true)
    (univ.filter fun x => parity 2 x = false)
    (fun _ hx => (mem_filter.1 hx).2) (fun _ hy => (mem_filter.1 hy).2)
    (card_filter_parity_eq_true (by norm_num))
    (card_filter_parity_eq_false (by norm_num))
  have hL : (hypercubeGraph 4).left = univ.filter fun u : BitString 4 => parity 4 u = true := by
    ext u; simp [mem_hypercubeGraph_left]
  have hR : (hypercubeGraph 4).right = univ.filter fun v : BitString 4 => parity 4 v = false := by
    ext v; simp [mem_hypercubeGraph_right]
  refine ⟨by rw [hL, card_filter_parity_eq_true (by norm_num)]; norm_num,
    by rw [hR, card_filter_parity_eq_false (by norm_num)]; norm_num, ?_⟩
  have hpsi := h1.2.2.1
  norm_num at hpsi
  exact hpsi

/-- Non-degenerate witness for `RealFormalComplexityMeasure`: unit formal complexity measure
`0` on constant functions and `1` on non-constant functions, applied to `parity n`. -/
theorem witness_formal_complexity_measure (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : RealFormalComplexityMeasure n,
      μ.measure (parity n) = 1 ∧
      μ.measure (fun _ => false) = 0 ∧
      μ.measure (parity n) ≤ (deMorganFormulaSize (parity n) : ℝ) := by
  classical
  let μ : RealFormalComplexityMeasure n :=
    { measure := fun f => if ∀ x y, f x = f y then 0 else 1
      input_le := fun i => by split_ifs <;> norm_num
      not_input_le := fun i => by split_ifs <;> norm_num
      and_le := fun f g => by
        dsimp only
        split_ifs <;> first
          | (norm_num; done)
          | (rename_i hfg hf hg; exact absurd (fun x y => by rw [hf x y, hg x y]) hfg)
      or_le := fun f g => by
        dsimp only
        split_ifs <;> first
          | (norm_num; done)
          | (rename_i hfg hf hg; exact absurd (fun x y => by rw [hf x y, hg x y]) hfg) }
  have hnc : ¬∀ x y, parity n x = parity n y := by
    intro h
    have h0 := h (fun _ => false) (Function.update (fun _ => false) ⟨0, hn⟩ true)
    have hflip := parity_update_not (fun _ : Fin n => false) ⟨0, hn⟩
    simp only [Bool.not_false] at hflip
    rw [hflip] at h0
    cases parity n (fun _ => false) <;> simp at h0
  refine ⟨μ, by simp [μ, hnc], by simp [μ],
    formal_complexity_measure_le_formulaSize hn μ (parity n)⟩

end Papers.arxiv_2410_10189
