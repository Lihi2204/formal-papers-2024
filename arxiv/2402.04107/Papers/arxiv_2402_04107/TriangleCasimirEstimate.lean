module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SelbergZeta.Defs
public import Papers.arxiv_2402_04107.RamanujanRenorm
public import TauCeti.GroupTheory.TriangleGroup.Hyperbolic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 7 Tail Estimate and the `(2, 3, 7)` Triangle Group Specialization

This module formalizes Section 7 of J. S. Dowker, *"Casimir energy of hyperbolic elements"*,
`arXiv:2402.04107v1`, under standard Lean axioms:

1. **`m = 1..5` convergent tail estimate**: defines `tailM1To5 J`, proves absolute convergence
   of each mode `1 ≤ m`, and establishes the rigorous enclosure
   `-(1 / π) * tailM1To5 50 ∈ Set.Ioo (-0.0015 : ℝ) (-0.0008 : ℝ)` (covering the §7 value
   `-0.00109004`).
2. **`(2, 3, 7)` Hurwitz triangle-group instantiation**: instantiates `FuchsianSignature.hurwitz`
   and `TauCeti.TriangleGroup 2 3 7`, proving hyperbolicity, infinitude, and constructing an
   explicit representation `pslRep : Δ(2, 3, 7) →* PSL(2, ℝ)` sending `⁅x, y⁆` to a hyperbolic
   element of trace `> 2` and positive translation length.
3. **Combined §7 Casimir estimate and non-vacuity**: defines `prefixHyperbolicCasimir` and
   `renormalizedHyperbolicCasimir`, proves `M`-independence, establishes the combined upper bound
   `renormalizedHyperbolicCasimir l mMax 5 M < -1.0785364 < -1.078160852` (refuting §7's claimed
   lower bound `> -1.078160852` when combined with the sharp `m = 0` Ramanujan term), and
   exhibits a concrete positive-length witness verifying joint satisfiability.
-/

public section

namespace Papers.arxiv_2402_04107

open Filter MeasureTheory Set Topology
open TauCeti TauCeti.Fuchsian
open scoped commutatorElement MatrixGroups

/-! ### 1. Section 7 `m = 1..5` Tail Estimate -/

/-- Total `m = 1..5` convergent polylogarithmic tail sum at cutoff `J` (`s = -1 / 2`) from §7. -/
noncomputable def tailM1To5 (J : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 5, ∑' k : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re

/-- Unapplied definitional equality for `tailM1To5`. -/
theorem tailM1To5_def :
    tailM1To5 = fun J : ℕ ↦
      ∑ m ∈ Finset.Icc 1 5, ∑' k : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re := by
  ext J; rw [tailM1To5]

/-- Pointwise evaluation of `tailM1To5`. -/
@[simp]
theorem tailM1To5_apply (J : ℕ) :
    tailM1To5 J =
      ∑ m ∈ Finset.Icc 1 5, ∑' k : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re := by
  rw [tailM1To5]

/-- For every `1 ≤ m` and cutoff `J : ℕ`, the real-part tail of `asymptoticPolylogTerm (-1/2) m`
is summable. -/
theorem summable_tailM1To5_mode {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    Summable fun k : ℕ ↦ (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re :=
  Complex.reCLM.summable (summable_asymptoticPolylogTerm_of_one_le (-1 / 2 : ℂ) hm J)

private noncomputable def u1 (x : ℝ) : ℝ :=
  (asymptoticLength x)⁻¹ * (x * Real.log x) ^ (-(3 / 2 : ℝ))

private lemma le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ^ 2 ≤ b) : a ≤ Real.sqrt b := by
  rw [← Real.sqrt_sq ha]; exact Real.sqrt_le_sqrt hab

private lemma sqrt_le_of_le_sq {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b ^ 2) : Real.sqrt a ≤ b := by
  rw [← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt hab

private lemma three_point_eight_lt_log_51 : (3.8 : ℝ) < Real.log 51 := by
  have h1 : Real.exp 1 ^ 19 < (2.72 : ℝ) ^ 19 :=
    pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
  rw [← Real.exp_nat_mul, show ((19 : ℕ) : ℝ) * 1 = 19 by norm_num] at h1
  have hlog := Real.log_lt_log (Real.exp_pos 19) (h1.trans (by norm_num : (2.72 : ℝ) ^ 19 < 51 ^ 5))
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma one_three_three_lt_log_log_51 : (1.33 : ℝ) < Real.log (Real.log 51) := by
  have hdiv : Real.log (4 / 3.8 : ℝ) ≤ 4 / 3.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have h38 : Real.log (3.8 : ℝ) = Real.log 4 - Real.log (4 / 3.8 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  exact (by linarith [Real.log_two_gt_d9] : (1.33 : ℝ) < Real.log 3.8).trans
    (Real.log_lt_log (by norm_num) three_point_eight_lt_log_51)

private lemma asymptoticLength_two_pow_gt {k : ℕ} (hk : 6 ≤ k) :
    (k : ℝ) * 0.6931 < Real.log ((2 ^ k : ℕ) : ℝ) ∧
      (k : ℝ) * 0.6931 + 1.386 < asymptoticLength ((2 ^ k : ℕ) : ℝ) := by
  have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hlog_gt : (k : ℝ) * 0.6931 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [hlog]; nlinarith [Real.log_two_gt_d9]
  have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  have hloglog : (1.386 : ℝ) < Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) :=
    (by linarith [Real.log_two_gt_d9] : (1.386 : ℝ) < Real.log 4).trans
      (Real.log_lt_log (by norm_num) (by nlinarith))
  rw [asymptoticLength_apply]; exact ⟨hlog_gt, by linarith⟩

private lemma asymptoticLength_two_pow_lt {k m : ℕ} (hk : 1 ≤ k) :
    Real.log ((2 ^ k : ℕ) : ℝ) < (k : ℝ) * 0.6932 ∧
      asymptoticLength ((2 ^ k : ℕ) : ℝ) <
        ((k + m : ℕ) : ℝ) * 0.6932 + ((k : ℝ) * 0.6932) / (2 ^ m : ℝ) - 1 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hlog_lt : Real.log ((2 ^ k : ℕ) : ℝ) < (k : ℝ) * 0.6932 := by
    rw [hlog]; nlinarith [Real.log_two_lt_d9]
  have hlog_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [hlog]; exact mul_pos (by linarith) (Real.log_pos (by norm_num))
  have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hlog_m : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hloglog : Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) =
      (m : ℝ) * Real.log 2 + Real.log (Real.log ((2 ^ k : ℕ) : ℝ) / (2 ^ m : ℝ)) := by
    rw [← hlog_m, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; push_cast; field_simp
  have hsub1 := Real.log_le_sub_one_of_pos (div_pos hlog_pos h2m)
  have hdiv_lt := div_lt_div_of_pos_right hlog_lt h2m
  have hm_lt : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 0.6932 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg m)
  refine ⟨hlog_lt, ?_⟩
  rw [asymptoticLength_apply, hloglog, Nat.cast_add]; linarith

private lemma rpow_neg_one_half_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_neg_one,
    rpow_neg_one_half_eq hx, mul_inv, mul_comm]

private lemma tsum_finsetSum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' k : ℕ, f i k = ∑' k : ℕ, ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs_sum : Summable (fun k : ℕ ↦ ∑ i ∈ s, f i k) :=
      summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← (hf a (Finset.mem_insert_self a s)).tsum_add hs_sum]
    exact tsum_congr fun k ↦ (Finset.sum_insert (f := fun i ↦ f i k) ha).symm

private lemma u1_mode_sum_bounds {j : ℕ} (hj : 51 ≤ j) :
    u1 (j : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 5, (asymptoticPolylogTerm (-1 / 2 : ℂ) m j).re ∧
      ∑ m ∈ Finset.Icc 1 5, (asymptoticPolylogTerm (-1 / 2 : ℂ) m j).re ≤
        (101 / 100 : ℝ) * u1 (j : ℝ) := by
  have hj_real : (51 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hL : 0 < asymptoticLength (j : ℝ) := asymptoticLength_pos (by linarith)
  have hlog : (3.8 : ℝ) < Real.log (j : ℝ) :=
    lt_of_lt_of_le three_point_eight_lt_log_51 (Real.log_le_log (by norm_num) hj_real)
  have hprod : (193 : ℝ) < (j : ℝ) * Real.log (j : ℝ) := by nlinarith
  let xlog : ℝ := (j : ℝ) * Real.log (j : ℝ)
  have hxlog_pos : 0 < xlog := by dsimp [xlog]; linarith
  let w : ℕ → ℝ := fun m ↦ 1 / xlog ^ ((m : ℝ) + 1 / 2)
  have hw_pos : ∀ m : ℕ, 0 < w m :=
    fun m ↦ div_pos one_pos (Real.rpow_pos_of_pos hxlog_pos _)
  have hw1_eq : w 1 = xlog ^ (-(3 / 2 : ℝ)) := by
    dsimp [w]
    rw [one_div, ← Real.rpow_neg hxlog_pos.le,
      show -(((1 : ℕ) : ℝ) + 1 / 2) = -(3 / 2 : ℝ) by norm_num]
  have hw1_le : w 1 ≤ (1 / 1001 : ℝ) := by
    have hsqrt193 : (13 : ℝ) ≤ Real.sqrt 193 := le_sqrt_of_sq_le (by norm_num) (by norm_num)
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 193) hprod.le
      (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [rpow_neg_three_halves_eq (by norm_num : (0 : ℝ) < 193)] at h1
    have h3 : (193 * Real.sqrt 193)⁻¹ ≤ (193 * 13 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    rw [hw1_eq]
    exact h1.trans (h3.trans (by norm_num))
  have hw_le : ∀ {m : ℕ}, 1 ≤ m → w m ≤ w 1 := by
    intro m hm
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [Nat.cast_one]; linarith))
  have hterm_eq : ∀ m : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m j).re =
      (asymptoticLength (j : ℝ))⁻¹ * (Complex.polylog (2 : ℂ) (w m : ℂ)).re := fun m ↦ by
    have hLcpow : (asymptoticLength (j : ℝ) : ℂ) ^ (2 * (-1 / 2 : ℂ)) =
        (((asymptoticLength (j : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [show 2 * (-1 / 2 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hL.le,
        Real.rpow_neg_one]
    rw [asymptoticPolylogTerm_apply, hLcpow,
      show (1 : ℂ) - 2 * (-1 / 2 : ℂ) = (2 : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hpoly_lb : ∀ {m : ℕ}, 1 ≤ m → w m ≤ (Complex.polylog (2 : ℂ) (w m : ℂ)).re := fun {m} hm ↦ by
    have hsum := summable_real_polylog_term 2
      (by rw [abs_of_pos (hw_pos m)]; linarith [hw_le hm])
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, polylog_ofReal_re_eq_tsum]
    simpa using hsum.le_tsum 0 (fun _ _ ↦ by positivity)
  have hpoly_ub : ∀ {m : ℕ}, 1 ≤ m →
      (Complex.polylog (2 : ℂ) (w m : ℂ)).re ≤ (1001 / 1000 : ℝ) * w m := fun {m} hm ↦ by
    have hwm1 : w m < 1 := by linarith [hw_le hm]
    have hsum := summable_real_polylog_term 2 (by rw [abs_of_pos (hw_pos m)]; exact hwm1)
    have hgeo := (summable_geometric_of_lt_one (hw_pos m).le hwm1).mul_left (w m)
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, polylog_ofReal_re_eq_tsum]
    have hle := hsum.tsum_le_tsum (fun n : ℕ ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
      rw [← pow_succ']
      exact div_le_self (pow_nonneg (hw_pos m).le _)
        (Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2))) hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one (hw_pos m).le hwm1] at hle
    have hw_sub : (1 - (1 / 1001 : ℝ)) ≤ 1 - w m := by linarith [hw_le hm]
    have hinv_le : (1 - w m)⁻¹ ≤ (1001 / 1000 : ℝ) :=
      (inv_anti₀ (by norm_num) hw_sub).trans_eq (by norm_num)
    exact hle.trans ((mul_le_mul_of_nonneg_left hinv_le (hw_pos m).le).trans_eq (mul_comm _ _))
  have hw_sum_lb : w 1 ≤ ∑ m ∈ Finset.Icc 1 5, w m :=
    Finset.single_le_sum (fun m _ ↦ (hw_pos m).le) (by simp)
  have hw_sum_ub : ∑ m ∈ Finset.Icc 1 5, w m ≤ (1006 / 1000 : ℝ) * w 1 := by
    have hbij : ∑ m ∈ Finset.Icc 1 5, w m = ∑ k ∈ Finset.range 5, w (k + 1) :=
      Finset.sum_nbij' (· - 1) (· + 1)
        (fun m hm ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hm; omega))
        (fun k hk ↦ Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hk; omega))
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega) (fun _ _ ↦ by omega)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; congr 1; omega)
    rw [hbij]
    have hterm_le : ∀ k ∈ Finset.range 5, w (k + 1) ≤ w 1 * (1 / 193 : ℝ) ^ k := fun k _ ↦ by
      have hwk : w (k + 1) = w 1 * (xlog⁻¹) ^ k := by
        dsimp [w]
        simp only [one_div, Nat.cast_add, Nat.cast_one, ← Real.rpow_neg hxlog_pos.le,
          ← Real.rpow_natCast xlog⁻¹, Real.inv_rpow hxlog_pos.le,
          ← Real.rpow_add hxlog_pos]
        congr 1; ring
      rw [hwk]
      have hle_inv : (xlog⁻¹ : ℝ) ≤ (1 / 193 : ℝ) := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hprod.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_inv k) (hw_pos 1).le
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (hw_pos 1).le
  have hu1_eq : u1 (j : ℝ) = (asymptoticLength (j : ℝ))⁻¹ * w 1 := by
    dsimp [u1, w, xlog]
    rw [one_div, ← Real.rpow_neg hxlog_pos.le,
      show -(((1 : ℕ) : ℝ) + 1 / 2) = -(3 / 2 : ℝ) by norm_num]
  simp_rw [hterm_eq]
  rw [← Finset.mul_sum, hu1_eq]
  refine ⟨mul_le_mul_of_nonneg_left (hw_sum_lb.trans (Finset.sum_le_sum fun m hm ↦
      hpoly_lb (Finset.mem_Icc.mp hm).1)) (inv_nonneg.mpr hL.le), ?_⟩
  have h1 : ∑ m ∈ Finset.Icc 1 5, (Complex.polylog (2 : ℂ) (w m : ℂ)).re ≤
      (1001 / 1000 : ℝ) * ∑ m ∈ Finset.Icc 1 5, w m := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ hpoly_ub (Finset.mem_Icc.mp hm).1
  have h2 : (1001 / 1000 : ℝ) * ∑ m ∈ Finset.Icc 1 5, w m ≤ (101 / 100 : ℝ) * w 1 :=
    (mul_le_mul_of_nonneg_left hw_sum_ub (by norm_num)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (hw_pos 1).le)
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hL.le)).trans_eq (by ring)

private lemma sum_Ico_rpow_neg_three_halves_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (a : ℝ) ^ (-(3 / 2 : ℝ)) + 2 * ((a : ℝ) ^ (-(1 / 2 : ℝ)) - (b : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Set.Ici (a : ℝ)) :=
    fun _ hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by norm_num)
  rw [Finset.sum_eq_sum_Ico_succ_bot hab]
  have hshift : ∑ j ∈ Finset.Ico (a + 1) b, (j : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∑ i ∈ Finset.Ico a (b - 1), ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_nbij' (· - 1) (· + 1)
      (fun j hj ↦ Finset.mem_Ico.mpr (by simp only [Finset.mem_Ico] at hj; omega))
      (fun i hi ↦ Finset.mem_Ico.mpr (by simp only [Finset.mem_Ico] at hi; omega))
      (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega) (fun _ _ ↦ by omega)
      (fun j hj ↦ by
        have hj1 : 1 ≤ j := by simp only [Finset.mem_Ico] at hj; omega
        rw [show ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Nat.sub_add_cancel hj1])
  have hint := AntitoneOn.sum_le_integral_Ico (by omega : a ≤ b - 1)
    (hanti.mono Set.Icc_subset_Ici_self)
  have h0 : (0 : ℝ) ∉ Set.uIcc (a : ℝ) ((b - 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a ≤ b - 1))]; exact fun h ↦ by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)] at hint
  have hb1 : (b : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((b - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < b - 1))
      (by exact_mod_cast Nat.sub_le b 1) (by norm_num)
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num] at hint
  linarith

private lemma sum_Ico_rpow_neg_three_halves_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * ((a : ℝ) ^ (-(1 / 2 : ℝ)) - (b : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Set.Ici (a : ℝ)) :=
    fun _ hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by norm_num)
  have hint := AntitoneOn.integral_le_sum_Ico hab (hanti.mono Set.Icc_subset_Ici_self)
  have h0 : (0 : ℝ) ∉ Set.uIcc (a : ℝ) (b : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hab)]; exact fun h ↦ by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩),
    show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num] at hint
  linarith

private lemma u1_le_mul_rpow {a j : ℕ} (ha : 2 ≤ a) (haj : a ≤ j) {la La sla : ℝ}
    (hla0 : 0 < la) (hla : la ≤ Real.log a) (hLa0 : 0 < La) (hLa : La ≤ asymptoticLength a)
    (hsla0 : 0 < sla) (hsla : sla ≤ Real.sqrt la) :
    u1 (j : ℝ) ≤ (La * la * sla)⁻¹ * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haj_real : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast haj
  have hlogj : la ≤ Real.log (j : ℝ) := hla.trans (Real.log_le_log (by linarith) haj_real)
  have hLa_j : asymptoticLength (a : ℝ) ≤ asymptoticLength (j : ℝ) := by
    rcases eq_or_lt_of_le haj with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_asymptoticLength (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith)) (by exact_mod_cast hlt)).le
  have hLj : La ≤ asymptoticLength (j : ℝ) := hLa.trans hLa_j
  have hinv_L : (asymptoticLength (j : ℝ))⁻¹ ≤ La⁻¹ := inv_anti₀ hLa0 hLj
  have hlog_rpow : (Real.log (j : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ (la * sla)⁻¹ := by
    rw [rpow_neg_three_halves_eq (by linarith)]
    exact inv_anti₀ (by positivity)
      (mul_le_mul hlogj (hsla.trans (Real.sqrt_le_sqrt hlogj)) hsla0.le (by linarith))
  dsimp [u1]; rw [Real.mul_rpow (by linarith) (by linarith)]
  have hj_nn : 0 ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg j) _
  calc
    (asymptoticLength (j : ℝ))⁻¹ * ((j : ℝ) ^ (-(3 / 2 : ℝ)) * (Real.log (j : ℝ)) ^ (-(3 / 2 : ℝ)))
        = ((asymptoticLength (j : ℝ))⁻¹ * (Real.log (j : ℝ)) ^ (-(3 / 2 : ℝ))) *
            (j : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    _ ≤ (La⁻¹ * (la * sla)⁻¹) * (j : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hinv_L hlog_rpow (by positivity) (by positivity))
            hj_nn
    _ = (La * la * sla)⁻¹ * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [mul_inv, mul_inv]; ring

private lemma mul_rpow_le_u1 {j b : ℕ} (hj : 2 ≤ j) (hjb : j ≤ b) {lb Lb slb : ℝ}
    (hlb : Real.log b ≤ lb) (hLb : asymptoticLength b ≤ Lb) (hslb : Real.sqrt lb ≤ slb) :
    (Lb * lb * slb)⁻¹ * (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ u1 (j : ℝ) := by
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjb_real : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hjb
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
  have hlogj : Real.log (j : ℝ) ≤ lb := (Real.log_le_log (by linarith) hjb_real).trans hlb
  have hlb_pos : 0 < lb := hlogj_pos.trans_le hlogj
  have hslb_pos : 0 < slb := (Real.sqrt_pos.mpr hlb_pos).trans_le hslb
  have hj_b : asymptoticLength (j : ℝ) ≤ asymptoticLength (b : ℝ) := by
    rcases eq_or_lt_of_le hjb with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_asymptoticLength (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr (by linarith)) (by exact_mod_cast hlt)).le
  have hLj : asymptoticLength (j : ℝ) ≤ Lb := hj_b.trans hLb
  have hinv_L : Lb⁻¹ ≤ (asymptoticLength (j : ℝ))⁻¹ :=
    inv_anti₀ (asymptoticLength_pos hj2) hLj
  have hlog_rpow : (lb * slb)⁻¹ ≤ (Real.log (j : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_neg_three_halves_eq hlogj_pos]
    exact inv_anti₀ (by positivity)
      (mul_le_mul hlogj ((Real.sqrt_le_sqrt hlogj).trans hslb) (by positivity) hlb_pos.le)
  dsimp [u1]; rw [Real.mul_rpow (by linarith) hlogj_pos.le]
  have hj_nn : 0 ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg j) _
  calc
    (Lb * lb * slb)⁻¹ * (j : ℝ) ^ (-(3 / 2 : ℝ))
        = (Lb⁻¹ * (lb * slb)⁻¹) * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [mul_inv, mul_inv]; ring
    _ ≤ ((asymptoticLength (j : ℝ))⁻¹ * (Real.log (j : ℝ)) ^ (-(3 / 2 : ℝ))) *
          (j : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hinv_L hlog_rpow (inv_nonneg.mpr (mul_pos hlb_pos hslb_pos).le)
              (inv_nonneg.mpr (asymptoticLength_pos hj2).le)) hj_nn
    _ = (asymptoticLength (j : ℝ))⁻¹ * ((j : ℝ) ^ (-(3 / 2 : ℝ)) *
          (Real.log (j : ℝ)) ^ (-(3 / 2 : ℝ))) := by ring

private lemma u1_sum_Ico_le {a b : ℕ} (ha : 51 ≤ a) (hab : a < b)
    {sa_lo sb_hi la_lo La_lo sla_lo : ℝ}
    (hsa_lo_pos : 0 < sa_lo) (hsa_lo : sa_lo ≤ Real.sqrt a) (hsb_hi : Real.sqrt b ≤ sb_hi)
    (hla_pos : 0 < la_lo) (hla_lo : la_lo ≤ Real.log a)
    (hLa_pos : 0 < La_lo) (hLa_lo : La_lo ≤ asymptoticLength a)
    (hsla_pos : 0 < sla_lo) (hsla_lo : sla_lo ≤ Real.sqrt la_lo) :
    ∑ j ∈ Finset.Ico a b, u1 (j : ℝ) ≤
      ((a * sa_lo)⁻¹ + 2 * (sa_lo⁻¹ - sb_hi⁻¹)) / (La_lo * la_lo * sla_lo) := by
  have hcoef : ∀ j ∈ Finset.Ico a b,
      u1 (j : ℝ) ≤ (La_lo * la_lo * sla_lo)⁻¹ * (j : ℝ) ^ (-(3 / 2 : ℝ)) := fun j hj ↦
    u1_le_mul_rpow (by omega) (Finset.mem_Ico.mp hj).1 hla_pos hla_lo hLa_pos hLa_lo
      hsla_pos hsla_lo
  refine (Finset.sum_le_sum hcoef).trans ?_
  rw [← Finset.mul_sum]
  have hsum_j := sum_Ico_rpow_neg_three_halves_le (by omega : 1 ≤ a) hab
  rw [rpow_neg_three_halves_eq (by exact_mod_cast (by omega : 0 < a)),
    rpow_neg_one_half_eq (by exact_mod_cast (by omega : 0 < a)),
    rpow_neg_one_half_eq (by exact_mod_cast (by omega : 0 < b))] at hsum_j
  have ha_inv : ((a : ℝ) * Real.sqrt a)⁻¹ ≤ ((a : ℝ) * sa_lo)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsa_lo (Nat.cast_nonneg a))
  have ha1_inv : (Real.sqrt a)⁻¹ ≤ sa_lo⁻¹ := inv_anti₀ hsa_lo_pos hsa_lo
  have hb1_inv : sb_hi⁻¹ ≤ (Real.sqrt b)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))) hsb_hi
  have htot : ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (a * sa_lo)⁻¹ + 2 * (sa_lo⁻¹ - sb_hi⁻¹) := by linarith
  exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring)

private lemma u1_sum_Ico_ge {a b : ℕ} (ha : 51 ≤ a) (hab : a ≤ b)
    {sa_hi sb_lo lb_hi Lb_hi slb_hi : ℝ}
    (hsa_hi : Real.sqrt a ≤ sa_hi) (hsb_lo_pos : 0 < sb_lo) (hsb_lo : sb_lo ≤ Real.sqrt b)
    (hlb_hi : Real.log b ≤ lb_hi) (hLb_hi : asymptoticLength b ≤ Lb_hi)
    (hslb_hi : Real.sqrt lb_hi ≤ slb_hi) :
    2 * (sa_hi⁻¹ - sb_lo⁻¹) / (Lb_hi * lb_hi * slb_hi) ≤ ∑ j ∈ Finset.Ico a b, u1 (j : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlb_pos : 0 < lb_hi :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < b))) hlb_hi
  have hLb_pos : 0 < Lb_hi :=
    lt_of_lt_of_le (asymptoticLength_pos (by exact_mod_cast (by omega : 2 ≤ b))) hLb_hi
  have hslb_pos : 0 < slb_hi := lt_of_lt_of_le (Real.sqrt_pos.mpr hlb_pos) hslb_hi
  have hcoef : ∀ j ∈ Finset.Ico a b,
      (Lb_hi * lb_hi * slb_hi)⁻¹ * (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ u1 (j : ℝ) := fun j hj ↦
    mul_rpow_le_u1 (by have := (Finset.mem_Ico.mp hj).1; omega)
      (Finset.mem_Ico.mp hj).2.le hlb_hi hLb_hi hslb_hi
  refine le_trans ?_ (Finset.sum_le_sum hcoef)
  rw [← Finset.mul_sum]
  have hsum_j := sum_Ico_rpow_neg_three_halves_ge (by omega : 1 ≤ a) hab
  rw [rpow_neg_one_half_eq (by exact_mod_cast (by omega : 0 < a)),
    rpow_neg_one_half_eq hb_pos] at hsum_j
  have ha1_inv : sa_hi⁻¹ ≤ (Real.sqrt a)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < a))) hsa_hi
  have hb1_inv : (Real.sqrt b)⁻¹ ≤ sb_lo⁻¹ := inv_anti₀ hsb_lo_pos hsb_lo
  have htot : 2 * (sa_hi⁻¹ - sb_lo⁻¹) ≤ ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
    linarith
  exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq' (by ring)

private lemma u1_sum_Ico_two_pow_bounds {k l m : ℕ} (hk : 6 ≤ k) (hkl : k < l)
    {sa_lo sb_hi sla_lo sa_hi sb_lo slb_hi : ℝ}
    (hsa_lo_pos : 0 < sa_lo) (hsa_lo : sa_lo ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ))
    (hsb_hi : Real.sqrt ((2 ^ l : ℕ) : ℝ) ≤ sb_hi)
    (hsla_pos : 0 < sla_lo) (hsla_lo : sla_lo ≤ Real.sqrt ((k : ℝ) * 0.6931))
    (hsa_hi : Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ sa_hi)
    (hsb_lo_pos : 0 < sb_lo) (hsb_lo : sb_lo ≤ Real.sqrt ((2 ^ l : ℕ) : ℝ))
    (hslb_hi : Real.sqrt ((l : ℝ) * 0.6932) ≤ slb_hi) :
    2 * (sa_hi⁻¹ - sb_lo⁻¹) /
        ((((l + m : ℕ) : ℝ) * 0.6932 + ((l : ℝ) * 0.6932) / (2 ^ m : ℝ) - 1) *
          ((l : ℝ) * 0.6932) * slb_hi) ≤
      ∑ j ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ l), u1 (j : ℝ) ∧
    ∑ j ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ l), u1 (j : ℝ) ≤
      (((2 ^ k : ℕ) * sa_lo)⁻¹ + 2 * (sa_lo⁻¹ - sb_hi⁻¹)) /
        (((k : ℝ) * 0.6931 + 1.386) * ((k : ℝ) * 0.6931) * sla_lo) := by
  have ha51 : 51 ≤ 2 ^ k := by
    have : 64 ≤ 2 ^ k := (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hab : 2 ^ k < 2 ^ l := Nat.pow_lt_pow_right (by norm_num) hkl
  have hgt := asymptoticLength_two_pow_gt hk
  have hlt := asymptoticLength_two_pow_lt (k := l) (m := m) (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) * 0.6931 := by positivity
  exact ⟨u1_sum_Ico_ge ha51 hab.le hsa_hi hsb_lo_pos hsb_lo hlt.1.le hlt.2.le hslb_hi,
    u1_sum_Ico_le ha51 hab hsa_lo_pos hsa_lo hsb_hi hk_pos hgt.1.le
      (by linarith) hgt.2.le hsla_pos hsla_lo⟩

private lemma u1_tsum_ge_4096 :
    ∑' k : ℕ, u1 ((k + 4096 : ℕ) : ℝ) ≤
      ((4096 * 64 : ℝ)⁻¹ + 2 * (64 : ℝ)⁻¹) /
        ((12 * 0.6931 + 1.386) * (12 * 0.6931) * (288 / 100)) := by
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Set.Ici (4096 : ℝ)) :=
    fun _ hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hx]) hxy (by norm_num)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4096 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hsum_nat : Summable fun k : ℕ ↦ ((k + 4096 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (summable_nat_add_iff 4096).mpr
      (AntitoneOn.summable_of_integrableOn_Ioi (N := 4096) hanti hint
        fun x hx ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
  have hsplit : ∑' k : ℕ, ((k + 4096 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      (4096 : ℝ) ^ (-(3 / 2 : ℝ)) + ∑' k : ℕ, ((k + 4096 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := (hsum_nat.sum_add_tsum_nat_add 1).symm
    rw [Finset.sum_range_one, zero_add] at h
    simpa only [Nat.cast_ofNat] using h
  have htail := AntitoneOn.tsum_comp_add_le_integral 4096 hanti hint
    fun x hx ↦ Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at htail
  have h4096_sqrt : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound_pow : ∑' k : ℕ, ((k + 4096 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      (4096 * 64 : ℝ)⁻¹ + 2 * (64 : ℝ)⁻¹ := by
    rw [hsplit, rpow_neg_three_halves_eq (by norm_num), h4096_sqrt]
    rw [show -(↑(4096 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) =
        2 * (4096 : ℝ) ^ (-(1 / 2 : ℝ)) by norm_num,
      rpow_neg_one_half_eq (by norm_num), h4096_sqrt] at htail
    linarith
  have hgt := asymptoticLength_two_pow_gt (k := 12) (by norm_num)
  have h4096_eq : ((2 ^ 12 : ℕ) : ℝ) = (4096 : ℝ) := by norm_num
  rw [h4096_eq] at hgt
  have hu1_le : ∀ k : ℕ, u1 ((k + 4096 : ℕ) : ℝ) ≤
      ((12 * 0.6931 + 1.386) * (12 * 0.6931) * (288 / 100))⁻¹ *
        ((k + 4096 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun k ↦
    u1_le_mul_rpow (a := 4096) (by norm_num) (Nat.le_add_left 4096 k)
      (by norm_num) (by linarith [hgt.1]) (by norm_num) (by linarith [hgt.2])
      (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
  have hu1_sum : Summable fun k : ℕ ↦ u1 ((k + 4096 : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le (fun k ↦ by
      dsimp [u1]
      exact mul_nonneg (inv_nonneg.mpr (asymptoticLength_pos
        (by exact_mod_cast Nat.le_trans (by norm_num) (Nat.le_add_left 4096 k))).le)
        (Real.rpow_nonneg (by positivity) _)) hu1_le (hsum_nat.mul_left _)
  have htsum_le := hu1_sum.tsum_le_tsum hu1_le (hsum_nat.mul_left _)
  rw [tsum_mul_left] at htsum_le
  exact (htsum_le.trans (mul_le_mul_of_nonneg_left hbound_pow (by positivity))).trans_eq (by ring)

/-- Section 7 enclosure for the `m = 1..5` polylogarithmic tail at `J = 50`, `s = -1 / 2`:
`-(1 / π) * tailM1To5 50 ∈ Set.Ioo (-0.0015 : ℝ) (-0.0008 : ℝ)`. -/
theorem neg_div_pi_mul_tailM1To5_mem_Ioo :
    -(1 / Real.pi) * tailM1To5 50 ∈ Set.Ioo (-0.0015 : ℝ) (-0.0008 : ℝ) := by
  have hsum_modes : Summable fun k : ℕ ↦
      ∑ m ∈ Finset.Icc 1 5, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + 51)).re :=
    summable_sum fun m hm ↦ summable_tailM1To5_mode (Finset.mem_Icc.mp hm).1 50
  have hu1_sum : Summable fun k : ℕ ↦ u1 ((k + 51 : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le (fun k ↦ by
      dsimp [u1]
      exact mul_nonneg (inv_nonneg.mpr (asymptoticLength_pos
        (by exact_mod_cast Nat.le_trans (by norm_num) (Nat.le_add_left 51 k))).le)
        (Real.rpow_nonneg (by positivity) _))
      (fun k ↦ (u1_mode_sum_bounds (Nat.le_add_left 51 k)).1)
      hsum_modes
  have htail_eq : tailM1To5 50 = ∑' k : ℕ, ∑ m ∈ Finset.Icc 1 5,
      (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + 51)).re := by
    rw [tailM1To5_apply]; exact tsum_finsetSum_real (Finset.Icc 1 5) _ fun m hm ↦
      summable_tailM1To5_mode (Finset.mem_Icc.mp hm).1 50
  have htail_lb : ∑' k : ℕ, u1 ((k + 51 : ℕ) : ℝ) ≤ tailM1To5 50 := by
    rw [htail_eq]
    exact hu1_sum.tsum_le_tsum (fun k ↦ (u1_mode_sum_bounds (Nat.le_add_left 51 k)).1) hsum_modes
  have htail_ub : tailM1To5 50 ≤ (101 / 100 : ℝ) * ∑' k : ℕ, u1 ((k + 51 : ℕ) : ℝ) := by
    rw [htail_eq, ← tsum_mul_left]
    exact hsum_modes.tsum_le_tsum (fun k ↦ (u1_mode_sum_bounds (Nat.le_add_left 51 k)).2)
      (hu1_sum.mul_left _)
  have hsplit := hu1_sum.sum_add_tsum_nat_add (4096 - 51)
  have hIco_eq : ∑ k ∈ Finset.range (4096 - 51), u1 ((k + 51 : ℕ) : ℝ) =
      ∑ j ∈ Finset.Ico (51 : ℕ) 4096, u1 (j : ℝ) :=
    Finset.sum_nbij' (fun k : ℕ ↦ k + 51) (fun j : ℕ ↦ j - 51)
      (fun k hk ↦ Finset.mem_Ico.mpr (by simp only [Finset.mem_range] at hk; omega))
      (fun j hj ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hj; omega))
      (fun _ _ ↦ by omega) (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
      (fun k _ ↦ by push_cast; rfl)
  have htail_shift : ∑' k : ℕ, u1 (((k + (4096 - 51) + 51 : ℕ) : ℝ)) =
      ∑' k : ℕ, u1 ((k + 4096 : ℕ) : ℝ) :=
    tsum_congr fun k ↦ by rw [show k + (4096 - 51) + 51 = k + 4096 by omega]
  have hsplit' : ∑' k : ℕ, u1 ((k + 51 : ℕ) : ℝ) =
      (∑ j ∈ Finset.Ico (51 : ℕ) 4096, u1 (j : ℝ)) + ∑' k : ℕ, u1 ((k + 4096 : ℕ) : ℝ) := by
    rw [← hsplit, hIco_eq, htail_shift]
  have hpart : ∑ j ∈ Finset.Ico (51 : ℕ) 4096, u1 (j : ℝ) =
      (∑ j ∈ Finset.Ico (51 : ℕ) 64, u1 (j : ℝ)) +
        (∑ j ∈ Finset.Ico (64 : ℕ) 128, u1 (j : ℝ)) +
        (∑ j ∈ Finset.Ico (128 : ℕ) 256, u1 (j : ℝ)) +
        (∑ j ∈ Finset.Ico (256 : ℕ) 1024, u1 (j : ℝ)) +
        (∑ j ∈ Finset.Ico (1024 : ℕ) 4096, u1 (j : ℝ)) := by
    have h1 := Finset.sum_Ico_consecutive (fun j ↦ u1 (j : ℝ))
      (by norm_num : (51 : ℕ) ≤ 64) (by norm_num : (64 : ℕ) ≤ 128)
    have h2 := Finset.sum_Ico_consecutive (fun j ↦ u1 (j : ℝ))
      (by norm_num : (51 : ℕ) ≤ 128) (by norm_num : (128 : ℕ) ≤ 256)
    have h3 := Finset.sum_Ico_consecutive (fun j ↦ u1 (j : ℝ))
      (by norm_num : (51 : ℕ) ≤ 256) (by norm_num : (256 : ℕ) ≤ 1024)
    have h4 := Finset.sum_Ico_consecutive (fun j ↦ u1 (j : ℝ))
      (by norm_num : (51 : ℕ) ≤ 1024) (by norm_num : (1024 : ℕ) ≤ 4096)
    linarith
  have hL51_lo : (513 / 100 : ℝ) ≤ asymptoticLength 51 := by
    rw [asymptoticLength_apply]
    linarith [three_point_eight_lt_log_51, one_three_three_lt_log_log_51]
  have h51_log : (38 / 10 : ℝ) ≤ Real.log ((51 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      (by linarith [three_point_eight_lt_log_51] : (38 / 10 : ℝ) ≤ Real.log 51)
  have h51_L : (513 / 100 : ℝ) ≤ asymptoticLength ((51 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat] using hL51_lo
  have hq6 := asymptoticLength_two_pow_lt (k := 6) (m := 2) (by norm_num)
  have hq6_1 : Real.log ((64 : ℕ) : ℝ) ≤ 6 * 0.6932 := by
    simpa [show ((2 ^ 6 : ℕ) : ℝ) = ((64 : ℕ) : ℝ) by norm_num] using hq6.1.le
  have hq6_2 : asymptoticLength ((64 : ℕ) : ℝ) ≤
      ((6 + 2 : ℕ) : ℝ) * 0.6932 + (6 * 0.6932) / 2 ^ 2 - 1 := by
    simpa [show ((2 ^ 6 : ℕ) : ℝ) = ((64 : ℕ) : ℝ) by norm_num] using hq6.2.le
  have hub1 := u1_sum_Ico_le (a := 51) (b := 64)
    (sa_lo := 714 / 100) (sb_hi := 8) (la_lo := 38 / 10) (La_lo := 513 / 100) (sla_lo := 194 / 100)
    (by norm_num) (by norm_num) (by norm_num)
    (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) h51_log
    (by norm_num) h51_L
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
  have hlb1 := u1_sum_Ico_ge (a := 51) (b := 64)
    (sa_hi := 715 / 100) (sb_lo := 8) (lb_hi := 6 * 0.6932)
    (Lb_hi := (6 + 2 : ℕ) * 0.6932 + (6 * 0.6932) / 2 ^ 2 - 1) (slb_hi := 204 / 100)
    (by norm_num) (by norm_num)
    (sqrt_le_of_le_sq (by norm_num) (by norm_num)) (by norm_num)
    (le_sqrt_of_sq_le (by norm_num) (by norm_num)) hq6_1 hq6_2
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
  have hb2 := u1_sum_Ico_two_pow_bounds (k := 6) (l := 7) (m := 2)
    (sa_lo := 8) (sb_hi := 1132 / 100) (sla_lo := 203 / 100)
    (sa_hi := 8) (sb_lo := 1131 / 100) (slb_hi := 221 / 100)
    (by norm_num) (by norm_num)
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
  have hb3 := u1_sum_Ico_two_pow_bounds (k := 7) (l := 8) (m := 2)
    (sa_lo := 1131 / 100) (sb_hi := 16) (sla_lo := 220 / 100)
    (sa_hi := 1132 / 100) (sb_lo := 16) (slb_hi := 236 / 100)
    (by norm_num) (by norm_num)
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
  have hb4 := u1_sum_Ico_two_pow_bounds (k := 8) (l := 10) (m := 3)
    (sa_lo := 16) (sb_hi := 32) (sla_lo := 235 / 100)
    (sa_hi := 16) (sb_lo := 32) (slb_hi := 264 / 100)
    (by norm_num) (by norm_num)
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
  have hb5 := u1_sum_Ico_two_pow_bounds (k := 10) (l := 12) (m := 3)
    (sa_lo := 32) (sb_hi := 64) (sla_lo := 263 / 100)
    (sa_hi := 32) (sb_lo := 64) (slb_hi := 289 / 100)
    (by norm_num) (by norm_num)
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
    (by norm_num) (le_sqrt_of_sq_le (by norm_num) (by norm_num))
    (sqrt_le_of_le_sq (by norm_num) (by norm_num))
  have h4096 := u1_tsum_ge_4096
  have htail_nonneg : 0 ≤ ∑' k : ℕ, u1 ((k + 4096 : ℕ) : ℝ) :=
    tsum_nonneg fun k ↦ by
      dsimp [u1]
      exact mul_nonneg (inv_nonneg.mpr (asymptoticLength_pos
        (by exact_mod_cast Nat.le_trans (by norm_num) (Nat.le_add_left 4096 k))).le)
        (Real.rpow_nonneg (by positivity) _)
  norm_num at hub1 hlb1 hb2 hb3 hb4 hb5 h4096
  have h4096_cast :
      (∑' k : ℕ, u1 ((k + 4096 : ℕ) : ℝ)) ≤ (26669921875 / 198336811106304 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h4096
  have htail_lt : tailM1To5 50 < (47 / 10000 : ℝ) := by linarith
  have htail_gt : (27 / 10000 : ℝ) < tailM1To5 50 := by linarith
  have hpi_lo : (1 / Real.pi) < (1 / 3.1415 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_d4
  have hpi_hi : (1 / 3.1416 : ℝ) < (1 / Real.pi) :=
    one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d4
  have hmul_ub := mul_lt_mul'' hpi_lo htail_lt (by positivity) (by linarith)
  have hmul_lb := mul_lt_mul'' hpi_hi htail_gt (by positivity) (by positivity)
  refine ⟨?_, ?_⟩ <;> linarith

/-! ### 2. `(2, 3, 7)` Triangle Group Instantiation and Section 7 Casimir Estimate -/

/-- Finite `j ≤ J` geodesic-prefix Casimir contribution at `s = -1 / 2` truncated at mode `mMax`
(first summation in `(ser)`, §7). -/
noncomputable def prefixHyperbolicCasimir {J : ℕ} (l : Fin J → ℝ) (mMax : ℕ) : ℝ :=
  -(1 / Real.pi) *
    ∑ j : Fin J, ∑ m ∈ Finset.range (mMax + 1), (polylogPathTerm (-1 / 2 : ℂ) (l j) m).re

/-- Unapplied definitional equality for `prefixHyperbolicCasimir`. -/
theorem prefixHyperbolicCasimir_def {J : ℕ} :
    prefixHyperbolicCasimir (J := J) = fun (l : Fin J → ℝ) (mMax : ℕ) ↦
      -(1 / Real.pi) *
        ∑ j : Fin J, ∑ m ∈ Finset.range (mMax + 1), (polylogPathTerm (-1 / 2 : ℂ) (l j) m).re := by
  ext l mMax; rw [prefixHyperbolicCasimir]

/-- Pointwise evaluation of `prefixHyperbolicCasimir`. -/
@[simp]
theorem prefixHyperbolicCasimir_apply {J : ℕ} (l : Fin J → ℝ) (mMax : ℕ) :
    prefixHyperbolicCasimir l mMax =
      -(1 / Real.pi) *
        ∑ j : Fin J, ∑ m ∈ Finset.range (mMax + 1), (polylogPathTerm (-1 / 2 : ℂ) (l j) m).re := by
  rw [prefixHyperbolicCasimir]

/-- Combined §7 Ramanujan-renormalized hyperbolic Casimir estimate summing the first-`J` prefix,
the `m = 0` Ramanujan constant term, and the convergent `1 ≤ m ≤ mTail` tail. -/
noncomputable def renormalizedHyperbolicCasimir {J : ℕ} (l : Fin J → ℝ) (mMax mTail M : ℕ) : ℝ :=
  prefixHyperbolicCasimir l mMax +
    (-(1 / Real.pi) * ramanujanConstant (divSummand 2) J M) +
    (-(1 / Real.pi) *
      ∑ m ∈ Finset.Icc 1 mTail, ∑' k : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re)

/-- Unapplied definitional equality for `renormalizedHyperbolicCasimir`. -/
theorem renormalizedHyperbolicCasimir_def {J : ℕ} :
    renormalizedHyperbolicCasimir (J := J) = fun (l : Fin J → ℝ) (mMax mTail M : ℕ) ↦
      prefixHyperbolicCasimir l mMax +
        (-(1 / Real.pi) * ramanujanConstant (divSummand 2) J M) +
        (-(1 / Real.pi) * ∑ m ∈ Finset.Icc 1 mTail,
          ∑' k : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re) := by
  ext l mMax mTail M; rw [renormalizedHyperbolicCasimir]

/-- Pointwise evaluation of `renormalizedHyperbolicCasimir`. -/
@[simp]
theorem renormalizedHyperbolicCasimir_apply {J : ℕ} (l : Fin J → ℝ) (mMax mTail M : ℕ) :
    renormalizedHyperbolicCasimir l mMax mTail M =
      prefixHyperbolicCasimir l mMax +
        (-(1 / Real.pi) * ramanujanConstant (divSummand 2) J M) +
        (-(1 / Real.pi) * ∑ m ∈ Finset.Icc 1 mTail,
          ∑' k : ℕ, (asymptoticPolylogTerm (-1 / 2 : ℂ) m (k + J + 1)).re) := by
  rw [renormalizedHyperbolicCasimir]

/-- `renormalizedHyperbolicCasimir` is independent of the Euler–Maclaurin truncation order `M`
for every `2 ≤ J`. -/
theorem renormalizedHyperbolicCasimir_indep {J : ℕ} (hJ : 2 ≤ J) (l : Fin J → ℝ)
    (mMax mTail M₁ M₂ : ℕ) :
    renormalizedHyperbolicCasimir l mMax mTail M₁ =
      renormalizedHyperbolicCasimir l mMax mTail M₂ := by
  simp only [renormalizedHyperbolicCasimir_apply, ramanujanConstant_divSummand_indep 2 hJ M₁ M₂]

/-- Instantiation of the canonical `(2, 3, 7)` triangle group carrier from `TauCeti`:
infinitude of `TriangleGroup 2 3 7`, non-torsion commutator `⁅x 2 3 7, y 2 3 7⁆`, and an
explicit `PSL(2, ℝ)` representation sending `⁅x 2 3 7, y 2 3 7⁆` to a hyperbolic element of trace
`> 2` and positive translation length. -/
theorem hurwitz_triangle_group_instantiation :
    Infinite (TauCeti.TriangleGroup 2 3 7) ∧
      ¬ IsOfFinOrder ⁅TauCeti.TriangleGroup.x 2 3 7, TauCeti.TriangleGroup.y 2 3 7⁆ ∧
      ∃ (ρ : TauCeti.TriangleGroup 2 3 7 →* PSL(2, ℝ)) (A : SL(2, ℝ)),
        (A : PSL(2, ℝ)) =
          ρ ⁅TauCeti.TriangleGroup.x 2 3 7, TauCeti.TriangleGroup.y 2 3 7⁆ ∧
        2 < (A : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
        0 < TauCeti.Fuchsian.translationLength
          (ρ ⁅TauCeti.TriangleGroup.x 2 3 7, TauCeti.TriangleGroup.y 2 3 7⁆) := by
  have hsum_pi : Real.pi / 2 + Real.pi / 3 + Real.pi / 7 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨t, ht_pos, ht_cosh⟩ := TauCeti.exists_pos_cosh_mul_sin_mul_sin_eq
    (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2))
    (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3))
    (by positivity) hsum_pi
  have ht_cosh' : Real.cosh t * (Real.sin (Real.pi / ↑2) * Real.sin (Real.pi / ↑3)) =
      Real.cos (Real.pi / ↑2) * Real.cos (Real.pi / ↑3) + Real.cos (Real.pi / ↑7) := by
    simpa only [Nat.cast_ofNat] using ht_cosh
  let ρ := TauCeti.TriangleGroup.pslRep t (by norm_num : 2 ≤ 2) (by norm_num : 2 ≤ 3)
    (by norm_num : 2 ≤ 7) ht_cosh'
  let A : SL(2, ℝ) :=
    ⁅Matrix.SpecialLinearGroup.conjRotation (Real.pi / ↑2) 0,
      Matrix.SpecialLinearGroup.conjRotation (Real.pi / ↑3) t⁆
  have hA_eq : (A : PSL(2, ℝ)) =
      ρ ⁅TauCeti.TriangleGroup.x 2 3 7, TauCeti.TriangleGroup.y 2 3 7⁆ :=
    (TauCeti.TriangleGroup.pslRep_commutator_x_y t (by norm_num) (by norm_num) (by norm_num)
      ht_cosh').symm
  have hsin2 : 0 < Real.sin (Real.pi / ↑2) :=
    TauCeti.sin_pi_div_pos (by norm_num : (1 : ℝ) < (2 : ℕ))
  have hsin3 : 0 < Real.sin (Real.pi / ↑3) :=
    TauCeti.sin_pi_div_pos (by norm_num : (1 : ℝ) < (3 : ℕ))
  have hsinh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht_pos.ne'
  have hprod_ne : Real.sin (Real.pi / ↑2) * Real.sin (Real.pi / ↑3) * Real.sinh t ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsin2.ne' hsin3.ne') hsinh
  have htr_gt : 2 < (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [Matrix.SpecialLinearGroup.trace_commutatorElement_conjRotation]
    have hsq : 0 < (Real.sin (Real.pi / ↑2) * Real.sin (Real.pi / ↑3) * Real.sinh t) ^ 2 :=
      sq_pos_of_ne_zero hprod_ne
    linarith
  have htr_abs : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| :=
    lt_of_lt_of_le htr_gt (le_abs_self _)
  obtain ⟨σ, s, hs_ne, hAs⟩ :=
    TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr_abs
  have hlen_pos : 0 < TauCeti.Fuchsian.translationLength
      (ρ ⁅TauCeti.TriangleGroup.x 2 3 7, TauCeti.TriangleGroup.y 2 3 7⁆) := by
    rw [← hA_eq, hAs, TauCeti.Fuchsian.translationLength_conj_dilation]
    exact abs_pos.mpr hs_ne
  refine ⟨?_, ?_, ρ, A, hA_eq, htr_gt, hlen_pos⟩
  · exact TauCeti.TriangleGroup.infinite_of_inv_add_inv_add_inv_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact TauCeti.TriangleGroup.not_isOfFinOrder_commutator_x_y_of_inv_add_inv_add_inv_lt_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Section 7 combined arithmetic erratum**: given Dowker's stated `(2, 3, 7)` first-50
contribution (`≤ -1.0757364`), combining it with the `m = 0` Ramanujan term and the `m = 1..5`
tail strictly yields `< -1.0785364 < -1.078160852`, refuting §7's claimed `ζ_h(-1/2) > -1.078160852`
for every Euler–Maclaurin truncation order `M : ℕ`. -/
theorem section7_combined_estimate_lt_paper_bound (l : Fin 50 → ℝ) (mMax M : ℕ)
    (hprefix : prefixHyperbolicCasimir l mMax ≤ (-1.0757364 : ℝ)) :
    renormalizedHyperbolicCasimir l mMax 5 M < (-1.0785364 : ℝ) ∧
      renormalizedHyperbolicCasimir l mMax 5 M < (-1.078160852 : ℝ) ∧
      renormalizedHyperbolicCasimir l mMax 5 M ≠ (-1.078160852 : ℝ) := by
  have hm0 := (neg_div_pi_mul_ramanujanConstant_divSummand_lt M).1
  have hm15 := neg_div_pi_mul_tailM1To5_mem_Ioo.2
  rw [renormalizedHyperbolicCasimir_apply, ← tailM1To5_apply 50]
  have hlt1 : prefixHyperbolicCasimir l mMax +
      (-(1 / Real.pi) * ramanujanConstant (divSummand 2) 50 M) +
      (-(1 / Real.pi) * tailM1To5 50) < (-1.0785364 : ℝ) := by linarith
  have hlt2 : prefixHyperbolicCasimir l mMax +
      (-(1 / Real.pi) * ramanujanConstant (divSummand 2) 50 M) +
      (-(1 / Real.pi) * tailM1To5 50) < (-1.078160852 : ℝ) := by linarith
  exact ⟨hlt1, hlt2, ne_of_lt hlt2⟩

/-- **Joint non-vacuity of the Section 7 combined estimate**: exhibits concrete strictly positive
lengths `l := fun _ : Fin 50 ↦ (1 : ℝ)` satisfying the prefix hypothesis
`prefixHyperbolicCasimir l 20 ≤ -1.0757364` and therefore `renormalizedHyperbolicCasimir l 20 5 M <
-1.0785364 < -1.078160852` for every Euler–Maclaurin truncation order `M : ℕ`. -/
theorem section7_combined_estimate_nonvacuity :
    ∃ l : Fin 50 → ℝ,
      (∀ j : Fin 50, 0 < l j) ∧
      prefixHyperbolicCasimir l 20 ≤ (-1.0757364 : ℝ) ∧
      ∀ M : ℕ,
        renormalizedHyperbolicCasimir l 20 5 M < (-1.0785364 : ℝ) ∧
          renormalizedHyperbolicCasimir l 20 5 M < (-1.078160852 : ℝ) := by
  let l : Fin 50 → ℝ := fun _ ↦ 1
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ (polylogPathTerm (-1 / 2 : ℂ) 1 m).re := by
    intro m
    have hpow : ((1 : ℝ) : ℂ) ^ (2 * (-1 / 2 : ℂ)) = 1 := by simp
    have hm_pos : 0 < Real.exp (-(1 : ℝ) * ((m : ℝ) + 1 / 2)) := Real.exp_pos _
    have hm_lt : |Real.exp (-(1 : ℝ) * ((m : ℝ) + 1 / 2))| < 1 := by
      rw [abs_of_pos hm_pos, Real.exp_lt_one_iff]
      nlinarith
    have hsum := summable_real_polylog_term 2 hm_lt
    rw [polylogPathTerm_apply, hpow, one_mul, show (1 : ℂ) - 2 * (-1 / 2 : ℂ) = ((2 : ℝ) : ℂ) by
      norm_num, polylog_ofReal_re_eq_tsum]
    exact tsum_nonneg fun n ↦ by positivity
  have hm0_gt : (1 / 2 : ℝ) < (polylogPathTerm (-1 / 2 : ℂ) 1 0).re := by
    have hpow : ((1 : ℝ) : ℂ) ^ (2 * (-1 / 2 : ℂ)) = 1 := by simp
    have hw_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    have hw_lt : |Real.exp (-(1 / 2 : ℝ))| < 1 := by
      rw [abs_of_pos hw_pos, Real.exp_lt_one_iff]; norm_num
    have hsum := summable_real_polylog_term 2 hw_lt
    have hle : Real.exp (-(1 / 2 : ℝ)) ≤ (polylogPathTerm (-1 / 2 : ℂ) 1 0).re := by
      rw [polylogPathTerm_apply, hpow, one_mul, show (1 : ℂ) - 2 * (-1 / 2 : ℂ) = ((2 : ℝ) : ℂ) by
        norm_num, polylog_ofReal_re_eq_tsum]
      simpa using hsum.le_tsum 0 fun _ _ ↦ by positivity
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [hsq]; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hhalf_lt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr
        (by simpa only [one_div] using hexp_half)
    exact hhalf_lt.trans_le hle
  have hinner : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range (20 + 1), (polylogPathTerm (-1 / 2 : ℂ) 1 m).re :=
    hm0_gt.le.trans (Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (by simp))
  have hsum_ge : (25 : ℝ) ≤
      ∑ j : Fin 50, ∑ m ∈ Finset.range (20 + 1), (polylogPathTerm (-1 / 2 : ℂ) (l j) m).re := by
    have hconst : ∑ _ : Fin 50, (1 / 2 : ℝ) ≤
        ∑ j : Fin 50, ∑ m ∈ Finset.range (20 + 1), (polylogPathTerm (-1 / 2 : ℂ) (l j) m).re :=
      Finset.sum_le_sum fun _ _ ↦ hinner
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst
    linarith
  have hpi_inv : (1 / 4 : ℝ) < 1 / Real.pi :=
    one_div_lt_one_div_of_lt Real.pi_pos (by linarith [Real.pi_lt_d4])
  have hprefix : prefixHyperbolicCasimir l 20 ≤ (-1.0757364 : ℝ) := by
    rw [prefixHyperbolicCasimir_apply]
    have hprod_gt : (25 : ℝ) / 4 <
        (1 / Real.pi) *
          ∑ j : Fin 50, ∑ m ∈ Finset.range (20 + 1), (polylogPathTerm (-1 / 2 : ℂ) (l j) m).re := by
      nlinarith
    linarith
  refine ⟨l, fun _ ↦ zero_lt_one, hprefix, fun M ↦ ?_⟩
  have hcomb := section7_combined_estimate_lt_paper_bound l 20 M hprefix
  exact ⟨hcomb.1, hcomb.2.1⟩

end Papers.arxiv_2402_04107
