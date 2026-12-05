module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Knapp, Chi Hoi Yip, "Upper Bounds on
   Polynomial Root Separation", arXiv:2410.01126, https://arxiv.org/abs/2410.01126, DOI:
   https://doi.org/10.1017/S0004972724001199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01126.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Separable
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# Optimal Root Separation Exponent and Lehmer's Conjecture Reduction

Formalizes Section 2 (`\label{thm:optimalExponent}` and `\label{eq:numSmallRoots}`) and the
Section 1 Lehmer's Conjecture separation-window reduction from `arXiv:2410.01126` (Knapp and Yip,
*Upper Bounds on Polynomial Root Separation*).

## Main declarations

* `sep_le_two_mul_mahler_rpow`, `sep_le_two_mul_mahler_rpow_real_nonreal_min`:
  two-factor elementary upper bounds on `sep(f)` (Section 2, lines 140–150).
* `ncard_rootSet_norm_lt_lt`:
  disjoint-ball packing bound `\label{eq:numSmallRoots}` (lines 155–160).
* `sep_le_34_div_sqrt_mul_mahler_rpow`, `sep_le_34_div_sqrt_mul_mahler_rpow_real_nonreal_min`:
  asymptotic `34 / √n` upper bounds on `sep(f)` (Section 2, lines 152–191).
* `optimalExponent_complex`, `optimalExponent_real_nonreal_min`,
  `optimalExponent_real_no_real_roots`:
  Theorem 1.2 (`\label{thm:optimalExponent}`, line 101) over `ℂ[X]` and `ℝ[X]`.
* `mahlerMeasure_gt_of_mahlerLowerBound_int`, `mahlerMeasure_ge_of_mahlerLowerBound_int`,
  `mahlerMeasure_ge_of_optimalExponent`, `sep_mem_window_of_mahlerMeasure_lt`,
  `lehmerMahlerConjecture_iff_sep_window`:
  Section 1 Lehmer's Conjecture separation-window reduction (lines 125–127).

-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2410_01126

/-! ### Private root-enumeration, conjugation, and numerical helpers -/

private lemma star_mem_rootSet_complex {f : ℝ[X]} {z : ℂ}
    (hz : z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ) :
    star z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ := by
  rw [mem_rootSet] at hz ⊢
  refine ⟨hz.1, ?_⟩
  have hstar : star (eval₂ (algebraMap ℝ ℂ) z f) = eval₂ (algebraMap ℝ ℂ) (star z) f := by
    rw [eval₂_eq_sum_range, eval₂_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_mul, star_pow, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal,
      mul_comm]
  have hzero : eval₂ (algebraMap ℝ ℂ) (star z) f = 0 := by
    rw [← hstar, show eval₂ (algebraMap ℝ ℂ) z f = 0 by simpa [aeval_def] using hz.2, star_zero]
  simpa [aeval_def] using hzero

private lemma mahlerMeasure_eq_prod_of_isRootEnumeration {f : ℂ[X]} (hf : f.Monic) {n : ℕ}
    {α : Fin n → ℂ} (hα : f.IsRootEnumeration α) :
    mahlerMeasure f = ∏ i : Fin n, max 1 ‖α i‖ := by
  have hroots : f.roots = Finset.univ.val.map α := by simpa using isRootEnumeration_iff.mp hα
  rw [mahlerMeasure_def, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hf.leadingCoeff, norm_one,
    one_mul, hroots, Multiset.map_map]
  rfl

private lemma exists_sorted_isRootEnumeration {f : ℂ[X]} (hsep : f.Separable) :
    ∃ α : Fin f.natDegree → ℂ, f.IsRootEnumeration α ∧ Function.Injective α ∧
      Monotone (fun i : Fin f.natDegree ↦ ‖α i‖) := by
  set n := f.natDegree
  have hcard : (f.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin n) := by simp [n]
  obtain ⟨r₀, hr₀⟩ := (exists_isRootEnumeration_iff_splits hcard).mpr
    (by simpa using IsAlgClosed.splits f)
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i : Fin n ↦ ‖r₀ i‖
  have hα : f.IsRootEnumeration (r₀ ∘ σ) := (isRootEnumeration_comp_equiv_iff σ).mpr hr₀
  exact ⟨r₀ ∘ σ, hα, (hα.injective_iff_separable (by simp [n]) hsep.ne_zero).mpr hsep,
    Tuple.monotone_sort fun i : Fin n ↦ ‖r₀ i‖⟩

private lemma isRoot_of_isRootEnumeration {f : ℂ[X]} {n : ℕ} {α : Fin n → ℂ}
    (hα : f.IsRootEnumeration α) (hf : f ≠ 0) (i : Fin n) : f.IsRoot (α i) :=
  (mem_rootSet_of_ne hf).mp (hα.range_eq_rootSet ▸ Set.mem_range_self i)

private lemma le_of_pow_le_rpow_inv {a b c : ℝ} {k : ℕ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 < k)
    (hpow : a ^ k ≤ c ^ k * b) : a ≤ c * b ^ (1 / (k : ℝ)) := by
  refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
  rw [mul_pow, ← Real.rpow_natCast (b ^ (1 / (k : ℝ))) k, ← Real.rpow_mul hb,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  exact hpow

private lemma rpow_one_div_nat_sub_one_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 2 ≤ n) :
    (x ^ (1 / ((n : ℝ) - 1))) ^ (n - 1) = x := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rw [← Real.rpow_natCast _ (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← Real.rpow_mul hx, one_div_mul_cancel hpos.ne', Real.rpow_one]

private lemma rpow_nat_sub_one_one_div {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 2 ≤ n) :
    (x ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = x := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  rw [← Real.rpow_natCast x (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← Real.rpow_mul hx, mul_one_div_cancel hpos.ne', Real.rpow_one]

private lemma sqrt_div_three_pow_le_sqrt_factorial (n : ℕ) :
    Real.sqrt ((n : ℝ) / 3) ^ n ≤ Real.sqrt (n.factorial : ℝ) := by
  have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    (Finset.single_le_sum (f := fun i ↦ (n : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1))
  have hexp : Real.exp n ≤ (3 : ℝ) ^ n := by
    rw [show (n : ℝ) = (n : ℕ) * 1 by rw [mul_one], Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hdiv : ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ hfac_pos).mp hsingle).trans
      (by rw [mul_comm (n.factorial : ℝ)]; exact mul_le_mul_of_nonneg_right hexp hfac_pos.le)
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _) ?_
  rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hdiv

private lemma prod_sqrt_fin_succ (n : ℕ) :
    ∏ k : Fin n, Real.sqrt ((k : ℕ) + 1) = Real.sqrt (n.factorial : ℝ) := by
  rw [← Real.sqrt_prod _ fun _ _ ↦ by positivity]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.prod_univ_castSucc]; simp [ih, Nat.factorial_succ, mul_comm]

private lemma one_half_le_prod_ite_eq {n : ℕ} (s : Finset (Fin n)) (m : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ k ∈ s, if (k : ℕ) = m then (1 / 2 : ℝ) else 1 := by
  by_cases h : ∃ k ∈ s, (k : ℕ) = m
  · obtain ⟨k₀, hk₀, hval⟩ := h
    have hrest : ∏ k ∈ s.erase k₀, (if (k : ℕ) = m then (1 / 2 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun k hk ↦ ite_eq_right_iff.mpr fun heq ↦
        ((Finset.mem_erase.mp hk).1 (Fin.ext (heq.trans hval.symm))).elim
    rw [← Finset.mul_prod_erase s _ hk₀, ite_eq_left_iff.mpr fun hne ↦ (hne hval).elim,
      hrest, mul_one]
  · push Not at h
    rw [Finset.prod_eq_one fun k hk ↦ ite_eq_right_iff.mpr fun heq ↦ (h k hk heq).elim]
    norm_num

private lemma min_two_34_div_sqrt_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < min (2 : ℝ) (34 / Real.sqrt n) :=
  lt_min (by norm_num) (div_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))

private lemma sep_le_34_div_sqrt_of_pow_sqrt_div_three {f : ℂ[X]} {n k : ℕ}
    (hn : 2 ≤ n) (hk : 0 < k)
    (hpow : (sep f / 4 * Real.sqrt ((n : ℝ) / 3)) ^ k ≤ mahlerMeasure f) :
    sep f ≤ (34 / Real.sqrt n) * mahlerMeasure f ^ (1 / (k : ℝ)) := by
  have hc_pos : 0 < 4 * Real.sqrt 3 / Real.sqrt n := by positivity
  have hpow_eq :
      sep f / 4 * Real.sqrt ((n : ℝ) / 3) = sep f / (4 * Real.sqrt 3 / Real.sqrt n) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqn, hsq3]
  have hle : sep f ^ k ≤ (4 * Real.sqrt 3 / Real.sqrt n) ^ k * mahlerMeasure f := by
    rw [hpow_eq, div_pow, div_le_iff₀ (pow_pos hc_pos k)] at hpow; linarith [hpow]
  have h4sqrt3 : 4 * Real.sqrt 3 ≤ 34 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
    (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  exact (le_of_pow_le_rpow_inv (mahlerMeasure_nonneg f) hc_pos.le hk hle).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4sqrt3 (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (mahlerMeasure_nonneg f) _))

private lemma sep_le_two_mul_norm_of_nonreal_min {f : ℝ[X]} (hf : f ≠ 0)
    (hmin : ∃ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ,
      z.im ≠ 0 ∧ ∀ w ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, ‖z‖ ≤ ‖w‖)
    {w : ℂ} (hw : w ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ) :
    sep (f.map (algebraMap ℝ ℂ)) ≤ 2 * ‖w‖ := by
  set fC := f.map (algebraMap ℝ ℂ)
  rcases hmin with ⟨z, hz_mem, hz_im, hz_min⟩
  have hne : z ≠ star z := fun h ↦ by
    have := congrArg Complex.im h; simp only [Complex.star_def, Complex.conj_im] at this
    exact hz_im (by linarith)
  calc
    sep fC ≤ ‖z - star z‖ := rootSeparation_le_norm_sub (map_ne_zero hf)
      (mem_rootSet.mp hz_mem).2 (mem_rootSet.mp (star_mem_rootSet_complex hz_mem)).2 hne
    _ ≤ ‖z‖ + ‖star z‖ := norm_sub_le _ _
    _ = 2 * ‖z‖ := by rw [norm_star]; ring
    _ ≤ 2 * ‖w‖ := by gcongr; exact hz_min w hw

/-! ### Elementary two-factor upper bounds (Section 2) -/

/-- Two-factor elementary upper bound on `sep(f)` for monic separable `f : ℂ[X]` of degree
`n ≥ 2`: `sep(f) ≤ 2 * M(f) ^ (1 / (n - 1))`. -/
theorem sep_le_two_mul_mahler_rpow {f : ℂ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) :
    sep f ≤ 2 * mahlerMeasure f ^ (1 / ((f.natDegree : ℝ) - 1)) := by
  set n := f.natDegree
  obtain ⟨α, hα, hα_inj, hα_mono⟩ := exists_sorted_isRootEnumeration hsep
  let i0 : Fin n := ⟨0, by omega⟩
  have hterm : ∀ j ∈ Finset.univ.erase i0, sep f ≤ 2 * max 1 ‖α j‖ := fun j hj ↦ by
    calc
      sep f ≤ ‖α j - α i0‖ := rootSeparation_le_norm_sub hf.ne_zero
        (isRoot_of_isRootEnumeration hα hf.ne_zero j)
        (isRoot_of_isRootEnumeration hα hf.ne_zero i0) (hα_inj.ne (Finset.mem_erase.mp hj).1)
      _ ≤ ‖α j‖ + ‖α i0‖ := norm_sub_le _ _
      _ ≤ ‖α j‖ + ‖α j‖ := add_le_add_right (hα_mono (Nat.zero_le _)) _
      _ = 2 * ‖α j‖ := by ring
      _ ≤ 2 * max 1 ‖α j‖ := by gcongr; exact le_max_right _ _
  have hcard : (Finset.univ.erase i0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
  have hprod : sep f ^ (n - 1) ≤ 2 ^ (n - 1) * mahlerMeasure f := by
    calc
      sep f ^ (n - 1)
        = ∏ _j ∈ Finset.univ.erase i0, sep f := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ Finset.univ.erase i0, (2 * max 1 ‖α j‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ rootSeparation_nonneg f) hterm
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.univ.erase i0, max 1 ‖α j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      _ ≤ 2 ^ (n - 1) * (max 1 ‖α i0‖ * ∏ j ∈ Finset.univ.erase i0, max 1 ‖α j‖) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (le_max_left _ _)) (by positivity)
      _ = 2 ^ (n - 1) * mahlerMeasure f := by
          rw [Finset.mul_prod_erase Finset.univ (fun j ↦ max 1 ‖α j‖) (Finset.mem_univ i0),
            mahlerMeasure_eq_prod_of_isRootEnumeration hf hα]
  rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
  exact le_of_pow_le_rpow_inv (mahlerMeasure_nonneg f) (by norm_num) (by omega) hprod

/-- Two-factor elementary upper bound on `sep(f)` for monic separable `f : ℝ[X]` of degree
`n ≥ 2` having a nonreal root of minimum modulus: `sep(f) ≤ 2 * M(f) ^ (1 / n)`. -/
theorem sep_le_two_mul_mahler_rpow_real_nonreal_min {f : ℝ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 2 ≤ f.natDegree)
    (hmin : ∃ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ,
      z.im ≠ 0 ∧ ∀ w ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, ‖z‖ ≤ ‖w‖) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      2 * mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / (f.natDegree : ℝ)) := by
  set fC := f.map (algebraMap ℝ ℂ)
  have hfC_monic : fC.Monic := hf.map (algebraMap ℝ ℂ)
  have hdeg : fC.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective f
  obtain ⟨α, hα, -, -⟩ := exists_sorted_isRootEnumeration hsep.map
  have hterm : ∀ k : Fin fC.natDegree, sep fC ≤ 2 * max 1 ‖α k‖ := fun k ↦
    (sep_le_two_mul_norm_of_nonreal_min hf.ne_zero hmin
      (hα.range_eq_rootSet ▸ Set.mem_range_self k)).trans (by gcongr; exact le_max_right _ _)
  have hprod : sep fC ^ f.natDegree ≤ 2 ^ f.natDegree * mahlerMeasure fC := by
    rw [← hdeg]
    calc
      sep fC ^ fC.natDegree
        = ∏ _k : Fin fC.natDegree, sep fC := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ k : Fin fC.natDegree, (2 * max 1 ‖α k‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ rootSeparation_nonneg fC) (fun k _ ↦ hterm k)
      _ = 2 ^ fC.natDegree * mahlerMeasure fC := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            mahlerMeasure_eq_prod_of_isRootEnumeration hfC_monic hα]
  exact le_of_pow_le_rpow_inv (mahlerMeasure_nonneg fC) (by norm_num) (by omega) hprod

/-! ### Disjoint-ball packing bound (`\label{eq:numSmallRoots}`, Section 2) -/

/-- **Disjoint-ball packing bound** (`\label{eq:numSmallRoots}`, Section 2): for separable
`f : ℂ[X]` of degree `n ≥ 2` and `R > 0`, the number `N(R)` of roots of `f` of modulus
strictly less than `R` satisfies `N(R) < (R / (sep(f) / 2) + 1) ^ 2`. -/
theorem ncard_rootSet_norm_lt_lt {f : ℂ[X]} (hsep : f.Separable) (hn : 2 ≤ f.natDegree)
    {R : ℝ} (hR : 0 < R) :
    ({z ∈ f.rootSet ℂ | ‖z‖ < R}.ncard : ℝ) < (R / (sep f / 2) + 1) ^ 2 := by
  set r := sep f / 2
  have hr : 0 < r := half_pos (hsep.rootSeparation_pos hn)
  set S : Set ℂ := {z ∈ f.rootSet ℂ | ‖z‖ < R}
  by_cases hS : S.Nonempty
  · have hfin : S.Finite := (f.rootSet ℂ).toFinite.subset fun _ h ↦ h.1
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
      hfin.toFinset.exists_max_image norm (hfin.toFinset_nonempty.mpr hS)
    set R' := ‖z₀‖
    have hR'_lt : R' < R := (hfin.mem_toFinset.mp hz₀_mem).2
    have hR'r : 0 ≤ R' + r := add_nonneg (norm_nonneg z₀) hr.le
    have hdisj : (hfin.toFinset : Set ℂ).PairwiseDisjoint fun z ↦ Metric.ball z r :=
      fun z₁ hz₁ z₂ hz₂ hne ↦ Metric.ball_disjoint_ball <| by
        rw [dist_eq_norm, show r + r = sep f by ring]
        exact rootSeparation_le_norm_sub hsep.ne_zero
          (mem_rootSet.mp (hfin.mem_toFinset.mp (Finset.mem_coe.mp hz₁)).1).2
          (mem_rootSet.mp (hfin.mem_toFinset.mp (Finset.mem_coe.mp hz₂)).1).2 hne
    have hsub : ∀ z ∈ hfin.toFinset, Metric.ball z r ⊆ Metric.ball (0 : ℂ) (R' + r) := by
      intro z hz w hw
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < r + R' := add_lt_add_of_lt_of_le hw (hz₀_max z hz)
        _ = R' + r := add_comm _ _
    have hvol_le :
        ∑ z ∈ hfin.toFinset, MeasureTheory.volume (Metric.ball z r) ≤
          MeasureTheory.volume (Metric.ball (0 : ℂ) (R' + r)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      exact MeasureTheory.measure_mono (Set.iUnion₂_subset hsub)
    simp_rw [Complex.volume_ball, Finset.sum_const, nsmul_eq_mul] at hvol_le
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) hvol_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal hR'r, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      NNReal.coe_real_pi] at hreal
    have hpi_le : (S.ncard : ℝ) * r ^ 2 ≤ (R' + r) ^ 2 := by
      rw [Set.ncard_eq_toFinset_card S hfin]
      exact le_of_mul_le_mul_right (by linarith) Real.pi_pos
    have hsq_lt : (R' + r) ^ 2 < (R + r) ^ 2 := by gcongr
    calc
      (S.ncard : ℝ) < (R + r) ^ 2 / r ^ 2 :=
        (lt_div_iff₀ (pow_pos hr 2)).mpr (hpi_le.trans_lt hsq_lt)
      _ = (R / r + 1) ^ 2 := by field_simp [hr.ne']
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Nat.cast_zero]; positivity

/-! ### Asymptotic `34 / √n` upper bounds (Section 2) -/

private lemma r_mul_sqrt_sub_one_le_norm_sorted {f : ℂ[X]} (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) {α : Fin f.natDegree → ℂ} (hα : f.IsRootEnumeration α)
    (hα_inj : Function.Injective α) (hα_mono : Monotone fun i ↦ ‖α i‖)
    {k : Fin f.natDegree} (hk : 1 ≤ (k : ℕ)) :
    (sep f / 2) * (Real.sqrt ((k : ℕ) + 1) - 1) ≤ ‖α k‖ := by
  set r := sep f / 2
  have hr : 0 < r := half_pos (hsep.rootSeparation_pos hn)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt ((k : ℕ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((k : ℕ) + 1) :=
          Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < (k : ℕ) + 1))
  set R := r * (Real.sqrt ((k : ℕ) + 1) - 1)
  have hpack := ncard_rootSet_norm_lt_lt hsep hn (mul_pos hr (sub_pos.mpr hsqrt_gt))
  have hpack_rhs : (R / (sep f / 2) + 1) ^ 2 = (((k : ℕ) + 1 : ℕ) : ℝ) := by
    have hdiv : R / (sep f / 2) + 1 = Real.sqrt ((k : ℕ) + 1) := by
      dsimp only [R, r]; rw [mul_div_cancel_left₀ _ hr.ne']; ring
    rw [hdiv, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  rw [show r * (Real.sqrt ((k : ℕ) + 1) - 1) = R by rfl, hpack_rhs] at hpack
  have hncard_le : {z ∈ f.rootSet ℂ | ‖z‖ < R}.ncard ≤ (k : ℕ) :=
    Nat.lt_succ_iff.mp (by exact_mod_cast hpack)
  by_contra hlt
  push Not at hlt
  have hfin : {z ∈ f.rootSet ℂ | ‖z‖ < R}.Finite := (f.rootSet ℂ).toFinite.subset fun _ h ↦ h.1
  have himg_sub : (Finset.Iic k).image α ⊆ hfin.toFinset := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact hfin.mem_toFinset.mpr ⟨hα.range_eq_rootSet ▸ Set.mem_range_self j,
      (hα_mono (Finset.mem_Iic.mp hj)).trans_lt hlt⟩
  have hcard_le : (k : ℕ) + 1 ≤ {z ∈ f.rootSet ℂ | ‖z‖ < R}.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, ← Fin.card_Iic k,
      ← Finset.card_image_of_injective _ hα_inj]
    exact Finset.card_le_card himg_sub
  omega

private lemma factor_le_norm_sorted {f : ℂ[X]} (hsep : f.Separable) (hn : 2 ≤ f.natDegree)
    {α : Fin f.natDegree → ℂ} (hα : f.IsRootEnumeration α) (hα_inj : Function.Injective α)
    (hα_mono : Monotone fun i ↦ ‖α i‖) {k : Fin f.natDegree} (hk : 1 ≤ (k : ℕ)) :
    (if (k : ℕ) = 1 then (1 / 2 : ℝ) else 1) * (if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1) *
        ((sep f / 4) * Real.sqrt ((k : ℕ) + 1)) ≤ ‖α k‖ := by
  have hbase := r_mul_sqrt_sub_one_le_norm_sorted hsep hn hα hα_inj hα_mono hk
  have hr_nonneg : 0 ≤ sep f / 2 := div_nonneg (rootSeparation_nonneg f) (by norm_num)
  have hnum : (if (k : ℕ) = 1 then (1 / 2 : ℝ) else 1) *
      (if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1) * (Real.sqrt ((k : ℕ) + 1) / 2) ≤
      Real.sqrt ((k : ℕ) + 1) - 1 := by
    by_cases hk1 : (k : ℕ) = 1
    · have h4 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
        (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk1).elim,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hk1]
      norm_num; linarith
    · by_cases hk2 : (k : ℕ) = 2
      · have h4 : (4 : ℝ) ≤ 3 * Real.sqrt 3 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
          (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
        rw [ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hk2).elim, hk2]
        norm_num; linarith
      · have hsqk : (2 : ℝ) ≤ Real.sqrt ((k : ℕ) + 1) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ (k : ℕ) + 1))
        rw [ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hk2 h).elim]
        linarith
  calc
    (if (k : ℕ) = 1 then (1 / 2 : ℝ) else 1) * (if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1) *
        ((sep f / 4) * Real.sqrt ((k : ℕ) + 1))
      = (sep f / 2) * ((if (k : ℕ) = 1 then (1 / 2 : ℝ) else 1) *
          (if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1) * (Real.sqrt ((k : ℕ) + 1) / 2)) := by ring
    _ ≤ (sep f / 2) * (Real.sqrt ((k : ℕ) + 1) - 1) := mul_le_mul_of_nonneg_left hnum hr_nonneg
    _ ≤ ‖α k‖ := hbase

/-- Asymptotic `34 / √n` upper bound on `sep(f)` for monic separable `f : ℂ[X]` of degree
`n ≥ 2`. -/
theorem sep_le_34_div_sqrt_mul_mahler_rpow {f : ℂ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) :
    sep f ≤ (34 / Real.sqrt f.natDegree) * mahlerMeasure f ^ (1 / ((f.natDegree : ℝ) - 1)) := by
  by_cases hn289 : f.natDegree ≤ 289
  · have hsqrt_le : Real.sqrt f.natDegree ≤ 17 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : f.natDegree ≤ 289))
    have hcoeff : (2 : ℝ) ≤ 34 / Real.sqrt f.natDegree :=
      (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).mpr (by linarith)
    exact (sep_le_two_mul_mahler_rpow hf hsep hn).trans
      (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (mahlerMeasure_nonneg f) _))
  · set n := f.natDegree
    have hn290 : 290 ≤ n := by omega
    obtain ⟨α, hα, hα_inj, hα_mono⟩ := exists_sorted_isRootEnumeration hsep
    let i0 : Fin n := ⟨0, by omega⟩
    let s : Finset (Fin n) := Finset.univ.erase i0
    have hs_card : s.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    have hprod_sqrt : ∏ k ∈ s, Real.sqrt ((k : ℕ) + 1) = Real.sqrt (n.factorial : ℝ) := by
      have h0 : Real.sqrt ((i0 : ℕ) + 1) = 1 := by simp [i0]
      rw [← prod_sqrt_fin_succ n, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), h0,
        one_mul]
    have hsep_nonneg : 0 ≤ sep f := rootSeparation_nonneg f
    have hprod_mahler :
        (1 / 4 : ℝ) * (sep f / 4) ^ (n - 1) * Real.sqrt (n.factorial : ℝ) ≤ mahlerMeasure f := by
      have hc1 := one_half_le_prod_ite_eq s 1
      have hc2 := one_half_le_prod_ite_eq s 2
      calc
        (1 / 4 : ℝ) * (sep f / 4) ^ (n - 1) * Real.sqrt (n.factorial : ℝ)
          = (1 / 4 : ℝ) * ((sep f / 4) ^ (n - 1) * Real.sqrt (n.factorial : ℝ)) := by ring
        _ ≤ (∏ k ∈ s, if (k : ℕ) = 1 then (1 / 2 : ℝ) else 1) *
              (∏ k ∈ s, if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1) *
              ((sep f / 4) ^ (n - 1) * Real.sqrt (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = ∏ k ∈ s, ((if (k : ℕ) = 1 then (1 / 2 : ℝ) else 1) *
              (if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1) *
              ((sep f / 4) * Real.sqrt ((k : ℕ) + 1))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_const, hs_card, hprod_sqrt]
        _ ≤ ∏ k ∈ s, max 1 ‖α k‖ :=
            Finset.prod_le_prod₀ (fun k _ ↦ by split_ifs <;> positivity) fun k hk ↦
              (factor_le_norm_sorted hsep hn hα hα_inj hα_mono (by
                have hval : (k : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
                omega)).trans (le_max_right _ _)
        _ ≤ max 1 ‖α i0‖ * ∏ k ∈ s, max 1 ‖α k‖ :=
            le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) (le_max_left _ _)
        _ = mahlerMeasure f := by
            rw [Finset.mul_prod_erase Finset.univ (fun k ↦ max 1 ‖α k‖) (Finset.mem_univ i0),
              mahlerMeasure_eq_prod_of_isRootEnumeration hf hα]
    have hquarter_ge : (1 : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / 3) := by
      have hn_ge : (48 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 48 ≤ n)
      have h4 : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) / 3) := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
        (by positivity) (by rw [Real.sq_sqrt (by positivity)]; linarith)
      linarith
    have hpow_le : (sep f / 4 * Real.sqrt ((n : ℝ) / 3)) ^ (n - 1) ≤ mahlerMeasure f := by
      have hpow_n : Real.sqrt ((n : ℝ) / 3) ^ n =
          Real.sqrt ((n : ℝ) / 3) * Real.sqrt ((n : ℝ) / 3) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      calc
        (sep f / 4 * Real.sqrt ((n : ℝ) / 3)) ^ (n - 1)
          = 1 * ((sep f / 4) ^ (n - 1) * Real.sqrt ((n : ℝ) / 3) ^ (n - 1)) := by
            rw [mul_pow, one_mul]
        _ ≤ ((1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / 3)) *
              ((sep f / 4) ^ (n - 1) * Real.sqrt ((n : ℝ) / 3) ^ (n - 1)) :=
            mul_le_mul_of_nonneg_right hquarter_ge (by positivity)
        _ = (1 / 4 : ℝ) * (sep f / 4) ^ (n - 1) * Real.sqrt ((n : ℝ) / 3) ^ n := by
            rw [hpow_n]; ring
        _ ≤ (1 / 4 : ℝ) * (sep f / 4) ^ (n - 1) * Real.sqrt (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (sqrt_div_three_pow_le_sqrt_factorial n) (by positivity)
        _ ≤ mahlerMeasure f := hprod_mahler
    rw [← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
    exact sep_le_34_div_sqrt_of_pow_sqrt_div_three hn (by omega) hpow_le

/-- Asymptotic `34 / √n` upper bound on `sep(f)` for monic separable `f : ℝ[X]` of degree
`n ≥ 2` having a nonreal root of minimum modulus. -/
theorem sep_le_34_div_sqrt_mul_mahler_rpow_real_nonreal_min {f : ℝ[X]} (hf : f.Monic)
    (hsep : f.Separable) (hn : 2 ≤ f.natDegree)
    (hmin : ∃ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ,
      z.im ≠ 0 ∧ ∀ w ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, ‖z‖ ≤ ‖w‖) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      (34 / Real.sqrt f.natDegree) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / (f.natDegree : ℝ)) := by
  set fC := f.map (algebraMap ℝ ℂ)
  have hfC_monic : fC.Monic := hf.map (algebraMap ℝ ℂ)
  have hdeg : fC.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective f
  set n := fC.natDegree
  have hnC : 2 ≤ n := hdeg.symm ▸ hn
  obtain ⟨α, hα, hα_inj, hα_mono⟩ := exists_sorted_isRootEnumeration hsep.map
  have hnorm_ge_r : ∀ k : Fin n, sep fC / 2 ≤ ‖α k‖ := fun k ↦ by
    have hle := sep_le_two_mul_norm_of_nonreal_min hf.ne_zero hmin
      (hα.range_eq_rootSet ▸ Set.mem_range_self k)
    linarith
  have hsep_nonneg : 0 ≤ sep fC := rootSeparation_nonneg fC
  let w : Fin n → ℝ := fun k ↦
    (if (k : ℕ) = 0 then (2 : ℝ) else 1) * (if (k : ℕ) = 2 then (1 / 2 : ℝ) else 1)
  have hw_factor : ∀ k : Fin n, w k * ((sep fC / 4) * Real.sqrt ((k : ℕ) + 1)) ≤ max 1 ‖α k‖ := by
    intro k
    by_cases hk0 : (k : ℕ) = 0
    · have h0 : w k * ((sep fC / 4) * Real.sqrt ((k : ℕ) + 1)) = sep fC / 2 := by
        simp [w, hk0]; ring
      exact (h0 ▸ hnorm_ge_r k).trans (le_max_right _ _)
    · by_cases hk1 : (k : ℕ) = 1
      · have hsq2 : Real.sqrt 2 ≤ 2 := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
          (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
        have h1 : w k * ((sep fC / 4) * Real.sqrt ((k : ℕ) + 1)) ≤ sep fC / 2 := by
          dsimp only [w]
          rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            one_mul, one_mul, hk1, Nat.cast_one]
          calc
            (sep fC / 4) * Real.sqrt (1 + 1) = (sep fC / 4) * Real.sqrt 2 := by norm_num
            _ ≤ (sep fC / 4) * 2 := mul_le_mul_of_nonneg_left hsq2 (by positivity)
            _ = sep fC / 2 := by ring
        exact (h1.trans (hnorm_ge_r k)).trans (le_max_right _ _)
      · have hfac := factor_le_norm_sorted hsep.map hnC hα hα_inj hα_mono (by omega : 1 ≤ (k : ℕ))
        rw [ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim, one_mul] at hfac
        dsimp only [w]
        rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, one_mul]
        exact hfac.trans (le_max_right _ _)
  have hprod_w : (1 : ℝ) ≤ ∏ k : Fin n, w k := by
    have h0 : ∏ k : Fin n, (if (k : ℕ) = 0 then (2 : ℝ) else 1) = 2 := by
      rw [Finset.prod_eq_single ⟨0, by omega⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk (Fin.ext h)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have h2 := one_half_le_prod_ite_eq (Finset.univ : Finset (Fin n)) 2
    rw [Finset.prod_mul_distrib, h0]
    linarith
  have hpow_le : (sep fC / 4 * Real.sqrt ((n : ℝ) / 3)) ^ n ≤ mahlerMeasure fC := by
    calc
      (sep fC / 4 * Real.sqrt ((n : ℝ) / 3)) ^ n
        = (sep fC / 4) ^ n * Real.sqrt ((n : ℝ) / 3) ^ n := mul_pow _ _ _
      _ ≤ (sep fC / 4) ^ n * Real.sqrt (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (sqrt_div_three_pow_le_sqrt_factorial n) (by positivity)
      _ ≤ (∏ k : Fin n, w k) * ((sep fC / 4) ^ n * Real.sqrt (n.factorial : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hprod_w
      _ = (∏ k : Fin n, w k) * ∏ k : Fin n, ((sep fC / 4) * Real.sqrt ((k : ℕ) + 1)) := by
          congr 1
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, prod_sqrt_fin_succ n]
      _ = ∏ k : Fin n, (w k * ((sep fC / 4) * Real.sqrt ((k : ℕ) + 1))) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ k : Fin n, max 1 ‖α k‖ :=
          Finset.prod_le_prod₀ (fun k _ ↦ by dsimp only [w]; split_ifs <;> positivity)
            (fun k _ ↦ hw_factor k)
      _ = mahlerMeasure fC := (mahlerMeasure_eq_prod_of_isRootEnumeration hfC_monic hα).symm
  rw [← hdeg]
  exact sep_le_34_div_sqrt_of_pow_sqrt_div_three hnC (by omega) hpow_le

/-! ### Theorem 1.2 (`\label{thm:optimalExponent}`) -/

/-- **Theorem 1.2 (`\label{thm:optimalExponent}`, complex case)**: for monic separable
`f : ℂ[X]` of degree `n ≥ 2`, `sep(f) ≤ min 2 (34 / √n) * M(f) ^ (1 / (n - 1))`. -/
theorem optimalExponent_complex {f : ℂ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) :
    sep f ≤
      min 2 (34 / Real.sqrt f.natDegree) * mahlerMeasure f ^ (1 / ((f.natDegree : ℝ) - 1)) := by
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg (mahlerMeasure_nonneg f) _)]
  exact le_min (sep_le_two_mul_mahler_rpow hf hsep hn)
    (sep_le_34_div_sqrt_mul_mahler_rpow hf hsep hn)

/-- **Theorem 1.2 (`\label{thm:optimalExponent}`, real polynomial with nonreal minimal root)**:
for monic separable `f : ℝ[X]` of degree `n ≥ 2` having a nonreal root of minimum modulus,
`sep(f) ≤ min 2 (34 / √n) * M(f) ^ (1 / n)`. -/
theorem optimalExponent_real_nonreal_min {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree)
    (hmin : ∃ z ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ,
      z.im ≠ 0 ∧ ∀ w ∈ (f.map (algebraMap ℝ ℂ)).rootSet ℂ, ‖z‖ ≤ ‖w‖) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      min 2 (34 / Real.sqrt f.natDegree) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / (f.natDegree : ℝ)) := by
  rw [min_mul_of_nonneg _ _ (Real.rpow_nonneg (mahlerMeasure_nonneg _) _)]
  exact le_min (sep_le_two_mul_mahler_rpow_real_nonreal_min hf hsep hn hmin)
    (sep_le_34_div_sqrt_mul_mahler_rpow_real_nonreal_min hf hsep hn hmin)

/-- **Theorem 1.2 (`\label{thm:optimalExponent}`, real polynomial with no real roots)**:
for monic separable `f : ℝ[X]` of degree `n ≥ 2` with `f.rootSet ℝ = ∅`,
`sep(f) ≤ min 2 (34 / √n) * M(f) ^ (1 / n)`. -/
theorem optimalExponent_real_no_real_roots {f : ℝ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) (hno : f.rootSet ℝ = ∅) :
    sep (f.map (algebraMap ℝ ℂ)) ≤
      min 2 (34 / Real.sqrt f.natDegree) *
        mahlerMeasure (f.map (algebraMap ℝ ℂ)) ^ (1 / (f.natDegree : ℝ)) := by
  set fC := f.map (algebraMap ℝ ℂ)
  have hdeg : fC.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective f
  have hpos : 0 < (fC.rootSet ℂ).ncard := by
    have hcard : Fintype.card (fC.rootSet ℂ) = fC.natDegree :=
      Polynomial.card_rootSet_eq_natDegree hsep.map (IsAlgClosed.splits _)
    rw [Set.ncard_eq_toFinset_card' (fC.rootSet ℂ), Set.toFinset_card]
    omega
  have hfin : (fC.rootSet ℂ).Finite := (fC.rootSet ℂ).toFinite
  obtain ⟨z, hz_fin, hz_min⟩ :=
    hfin.toFinset.exists_min_image norm (hfin.toFinset_nonempty.mpr ((Set.ncard_pos hfin).mp hpos))
  have hz_mem : z ∈ fC.rootSet ℂ := hfin.mem_toFinset.mp hz_fin
  have hz_im : z.im ≠ 0 := fun him ↦ by
    have hz_rootC : fC.IsRoot (z.re : ℂ) :=
      (Complex.ext rfl him.symm : (z.re : ℂ) = z) ▸ (mem_rootSet.mp hz_mem).2
    have hz_rootR : f.IsRoot z.re := by
      simpa [Complex.coe_algebraMap] using
        (Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective (x := z.re) (p := f)).mp hz_rootC
    have hmemR : z.re ∈ f.rootSet ℝ := mem_rootSet.mpr ⟨hf.ne_zero, hz_rootR⟩
    rw [hno] at hmemR
    exact hmemR
  exact optimalExponent_real_nonreal_min hf hsep hn
    ⟨z, hz_mem, hz_im, fun w hw ↦ hz_min w (hfin.mem_toFinset.mpr hw)⟩

/-! ### Lehmer's Conjecture separation-window reduction (Section 1) -/

/-- Strict Mahler lower bound inverted for `M(f)` (Section 1): for `f : ℤ[X]` of degree
`n ≥ 2` with separable complexification,
`(√3 / (n ^ ((n + 2) / 2) * sep(f_ℂ))) ^ (1 / (n - 1)) < M(f_ℂ)`. -/
theorem mahlerMeasure_gt_of_mahlerLowerBound_int {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℂ)).Separable) (hn : 2 ≤ f.natDegree) :
    (Real.sqrt 3 /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          sep (f.map (Int.castRingHom ℂ)))) ^ (1 / ((f.natDegree : ℝ) - 1)) <
      mahlerMeasure (f.map (Int.castRingHom ℂ)) := by
  set fC := f.map (Int.castRingHom ℂ)
  have hdeg : fC.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  have hsep_pos : 0 < sep fC := hsep.rootSeparation_pos (hdeg.symm ▸ hn)
  have hM_pos : 0 < mahlerMeasure fC := mahlerMeasure_pos_of_ne_zero hsep.ne_zero
  have hn_pos : (0 : ℝ) < (f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hlb := mahlerLowerBound_int hsep hn
  have hpow_lt :
      Real.sqrt 3 / ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) * sep fC) <
        mahlerMeasure fC ^ (f.natDegree - 1) := by
    rw [div_lt_iff₀ (mul_pos hn_pos hsep_pos)]
    rw [div_lt_iff₀ (mul_pos hn_pos (pow_pos hM_pos _))] at hlb
    calc
      Real.sqrt 3 < sep fC * ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          mahlerMeasure fC ^ (f.natDegree - 1)) := by simpa [mahlerMeasure_def] using hlb
      _ = mahlerMeasure fC ^ (f.natDegree - 1) *
          ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) * sep fC) := by ring
  have hnm1_pos : (0 : ℝ) < (f.natDegree : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 1 < f.natDegree))
  calc
    (Real.sqrt 3 / ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) * sep fC)) ^
        (1 / ((f.natDegree : ℝ) - 1))
      < (mahlerMeasure fC ^ (f.natDegree - 1)) ^ (1 / ((f.natDegree : ℝ) - 1)) :=
        Real.rpow_lt_rpow (by positivity) hpow_lt (one_div_pos.mpr hnm1_pos)
    _ = mahlerMeasure fC := rpow_nat_sub_one_one_div hM_pos.le hn

/-- Mahler lower bound inverted for `M(f)` (Section 1): for `f : ℤ[X]` of degree `n ≥ 2`
with separable complexification,
`(√3 / (n ^ ((n + 2) / 2) * sep(f_ℂ))) ^ (1 / (n - 1)) ≤ M(f_ℂ)`. -/
theorem mahlerMeasure_ge_of_mahlerLowerBound_int {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℂ)).Separable) (hn : 2 ≤ f.natDegree) :
    (Real.sqrt 3 /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
          sep (f.map (Int.castRingHom ℂ)))) ^ (1 / ((f.natDegree : ℝ) - 1)) ≤
      mahlerMeasure (f.map (Int.castRingHom ℂ)) :=
  (mahlerMeasure_gt_of_mahlerLowerBound_int hsep hn).le

/-- Theorem 1.2 inverted as a lower bound on `M(f)` (Section 1): for monic separable
`f : ℂ[X]` of degree `n ≥ 2`, `(sep(f) / min 2 (34 / √n)) ^ (n - 1) ≤ M(f)`. -/
theorem mahlerMeasure_ge_of_optimalExponent {f : ℂ[X]} (hf : f.Monic) (hsep : f.Separable)
    (hn : 2 ≤ f.natDegree) :
    (sep f / min 2 (34 / Real.sqrt f.natDegree)) ^ (f.natDegree - 1) ≤ mahlerMeasure f := by
  have hc_pos : 0 < min (2 : ℝ) (34 / Real.sqrt f.natDegree) := min_two_34_div_sqrt_pos hn
  have hopt := optimalExponent_complex hf hsep hn
  rw [mul_comm] at hopt
  calc
    (sep f / min 2 (34 / Real.sqrt f.natDegree)) ^ (f.natDegree - 1)
      ≤ (mahlerMeasure f ^ (1 / ((f.natDegree : ℝ) - 1))) ^ (f.natDegree - 1) :=
        pow_le_pow_left₀ (div_nonneg (rootSeparation_nonneg f) hc_pos.le)
          ((div_le_iff₀ hc_pos).mpr hopt) _
    _ = mahlerMeasure f := rpow_one_div_nat_sub_one_pow (mahlerMeasure_nonneg f) hn

/-- Open separation-window membership when `M(f_ℂ) < μ` (Section 1): for monic `f : ℤ[X]`
of degree `n ≥ 2` with separable complexification, if `M(f_ℂ) < μ`, then
`√3 / (n ^ ((n + 2) / 2) * μ ^ (n - 1)) < sep(f_ℂ) < min 2 (34 / √n) * μ ^ (1 / (n - 1))`. -/
theorem sep_mem_window_of_mahlerMeasure_lt {f : ℤ[X]} (hf : f.Monic)
    (hsep : (f.map (Int.castRingHom ℂ)).Separable) (hn : 2 ≤ f.natDegree)
    {μ : ℝ} (hM : mahlerMeasure (f.map (Int.castRingHom ℂ)) < μ) :
    Real.sqrt 3 /
        ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) * μ ^ (f.natDegree - 1)) <
      sep (f.map (Int.castRingHom ℂ)) ∧
    sep (f.map (Int.castRingHom ℂ)) <
      min 2 (34 / Real.sqrt f.natDegree) * μ ^ (1 / ((f.natDegree : ℝ) - 1)) := by
  set fC := f.map (Int.castRingHom ℂ)
  have hfC_monic : fC.Monic := hf.map (Int.castRingHom ℂ)
  have hdeg : fC.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  have hM_pos : 0 < mahlerMeasure fC := mahlerMeasure_pos_of_ne_zero hfC_monic.ne_zero
  have hn_pos : (0 : ℝ) < (f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  constructor
  · have hpow : mahlerMeasure fC ^ (f.natDegree - 1) ≤ μ ^ (f.natDegree - 1) :=
      pow_le_pow_left₀ hM_pos.le hM.le (f.natDegree - 1)
    have hle :
        Real.sqrt 3 /
            ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) * μ ^ (f.natDegree - 1)) ≤
          Real.sqrt 3 /
            ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) *
              mahlerMeasure fC ^ (f.natDegree - 1)) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hn_pos (pow_pos hM_pos _)) (by gcongr)
    exact hle.trans_lt (by simpa [mahlerMeasure_def] using mahlerLowerBound_int hsep hn)
  · have hopt := optimalExponent_complex hfC_monic hsep (hdeg.symm ▸ hn)
    rw [hdeg] at hopt
    have hnm1_pos : (0 : ℝ) < (f.natDegree : ℝ) - 1 :=
      sub_pos.mpr (by exact_mod_cast (by omega : 1 < f.natDegree))
    exact hopt.trans_lt (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hM_pos.le hM (one_div_pos.mpr hnm1_pos)) (min_two_34_div_sqrt_pos hn))

/-- **Lehmer's Conjecture separation-window reduction** (Section 1):
`Polynomial.LehmerMahlerConjecture` is equivalent to the existence of `μ > 1` such that every
monic irreducible noncyclotomic `f : ℤ[X]` of degree `n ≥ 2` whose complex root separation lies in
the open window `(√3 / (n ^ ((n + 2) / 2) * μ ^ (n - 1)), min 2 (34 / √n) * μ ^ (1 / (n - 1)))`
satisfies `μ ≤ M(f_ℂ)`. -/
theorem lehmerMahlerConjecture_iff_sep_window :
    Polynomial.LehmerMahlerConjecture ↔
      ∃ μ : ℝ, 1 < μ ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → 2 ≤ f.natDegree →
        (∀ m : ℕ, f ≠ cyclotomic m ℤ) →
        Real.sqrt 3 /
            ((f.natDegree : ℝ) ^ (((f.natDegree : ℝ) + 2) / 2) * μ ^ (f.natDegree - 1)) <
          sep (f.map (Int.castRingHom ℂ)) →
        sep (f.map (Int.castRingHom ℂ)) <
          min 2 (34 / Real.sqrt f.natDegree) * μ ^ (1 / ((f.natDegree : ℝ) - 1)) →
        μ ≤ mahlerMeasure (f.map (Int.castRingHom ℂ)) := by
  rw [Polynomial.lehmerMahlerConjecture_iff_monic]
  constructor
  · rintro ⟨μ, hμ, H⟩
    exact ⟨μ, hμ, fun f hf hirr hn hncyc _ _ ↦ H f hf hirr hn hncyc⟩
  · rintro ⟨μ, hμ, H⟩
    refine ⟨μ, hμ, fun f hf hirr hn hncyc ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirr
    have hmap : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    have hsep : (f.map (Int.castRingHom ℂ)).Separable := hmap ▸ hirrQ.separable.map
    obtain ⟨hlo, hhi⟩ := sep_mem_window_of_mahlerMeasure_lt hf hsep hn hlt
    exact (not_le_of_gt hlt) (H f hf hirr hn hncyc hlo hhi)

end Papers.arxiv_2410_01126

end
