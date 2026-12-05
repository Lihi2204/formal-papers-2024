module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v1),
   https://arxiv.org/abs/2410.07922v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.FussCatalanRoots

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Factorization of the Auxiliary Polynomial $A_k(x)$

This module establishes the completeness and simplicity of the $k$ Fuss-Catalan roots
$\zeta_0, \dots, \zeta_{k-1}$ (`fibRoot k`) of the auxiliary polynomial $A_k(x)$ from Section 2
of S. R. Mane, *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*
(`arXiv:2410.07922v1`):

* Pairwise distinctness `fibRoot_injective` via functional inversion of the Lagrange series.
* Complete linear factorization $A_k(x) = \prod_{j=0}^{k-1} (x - \zeta_j)$ over $\mathbb{C}$
  (`auxPoly_eq_prod_fibRoot`).
* Root characterization `isRoot_auxPoly_iff`.

## Source correspondence

* `\label{eq:aux_eq}`: `fibRoot_injective`, `auxPoly_eq_prod_fibRoot`, `isRoot_auxPoly_iff`
-/

public section

open Finset Filter Polynomial PowerSeries
open scoped Topology

namespace Papers.arxiv_2410_07922

section AuxPolyFactorization

private lemma cpow_two_succ_div_aux (k : ℕ) :
    (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ)) =
      (((2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) : ℝ) : ℂ) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hexp : (((k : ℂ) + 1) / (k : ℂ)) = ((((k : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h2, hexp, ← Complex.ofReal_cpow zero_le_two]

private lemma principal_norm_gt_one {k : ℕ} (hk : 2 ≤ k) :
    1 < ‖(principalRoot k : ℂ)‖ := by
  have hgt := (principalRoot_bounds hk).1
  have hge1 : (3 / 2 : ℝ) ≤ principalRoot k := by
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hpow_ge
    linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- Pairwise distinctness of the $k$ Fuss-Catalan roots `fibRoot k : Fin k → ℂ` for $k \ge 2$. -/
theorem fibRoot_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fibRoot k) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos <;>
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · exact Fin.ext (hi0.trans hj0.symm)
  · exfalso
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, fibRoot_zero (by omega), fibRoot_of_pos hjpos] at hij
    have hlt := norm_secondaryRoot_lt_one hk hjpos j.isLt
    have hgt := principal_norm_gt_one hk
    rw [hij] at hgt
    linarith
  · exfalso
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq, fibRoot_of_pos hipos, fibRoot_zero (by omega)] at hij
    have hlt := norm_secondaryRoot_lt_one hk hipos i.isLt
    have hgt := principal_norm_gt_one hk
    rw [← hij] at hgt
    linarith
  · rw [fibRoot_of_pos hipos, fibRoot_of_pos hjpos] at hij
    let Φ := invOneSubSeries (1 / (k : ℚ))
    let Z : PowerSeries ℚ := PowerSeries.lagrangeSeries Φ
      (isUnit_constantCoeff_invOneSubSeries _)
    let a : ℕ → ℚ := fun n ↦ PowerSeries.coeff n Z
    have ha0 : a 0 = 0 := by
      dsimp [a]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_lagrangeSeries]
    have hmk_Z : PowerSeries.mk a = Z := by ext; simp [a]
    let t : ℕ → ℂ := fun m ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) /
      (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))
    have ht_norm : ∀ m : ℕ, ‖t m‖ = (2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ))) := by
      intro m
      dsimp [t]
      rw [norm_div, cpow_two_succ_div_aux, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have harg : (2 * Real.pi * Complex.I * (m : ℂ) / (k : ℂ)) =
          ((2 * Real.pi * (m : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_div, ← Real.rpow_neg zero_le_two]
    have hΦ_le : ∀ m : ℕ, |(Φ.coeff m : ℝ)| ≤ 1 := by
      intro m
      dsimp [Φ]
      rw [coeff_invOneSubSeries]
      push_cast
      rw [abs_div, Nat.abs_cast]
      have hnum_le : |∏ j ∈ Finset.range m, (1 / (k : ℝ) + (j : ℝ))| ≤
          (Nat.factorial m : ℝ) := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun r _ ↦ by positivity)]
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
            mul_comm ((m + 1 : ℕ) : ℝ)]
          have hfac_lt : 1 / (k : ℝ) + (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge (by positivity)
            push_cast; linarith
          exact mul_le_mul ihm hfac_lt (by positivity) (Nat.cast_nonneg _)
      exact div_le_one_of_le₀ hnum_le (Nat.cast_nonneg _)
    have hw_eq : ∀ m : ℕ, secondaryRoot k m = 2 * ∑' n : ℕ, (a n : ℂ) * (t m) ^ n := by
      intro m
      obtain ⟨hnorm, _⟩ := secondary_series_rel hk (t m) (ht_norm m).le
      have hsum_a : Summable (fun n : ℕ ↦ (a n : ℂ) * (t m) ^ n) := by
        have h := hnorm.of_norm
        dsimp only at h
        exact h
      rw [Summable.tsum_eq_zero_add hsum_a, secondaryRoot_def, ha0, Rat.cast_zero, zero_mul,
        zero_add]
      refine congrArg (2 * ·) (tsum_congr fun n ↦ ?_)
      dsimp [a, Z, Φ, t]
      rw [← Complex.ofReal_ratCast,
        coeff_lagrangeSeries_invOneSub_eq_fussCatalan (Nat.succ_pos n) (by omega)]
    set w : ℂ := secondaryRoot k i / 2
    have hw_norm : ‖w‖ < 1 / 2 := by
      dsimp [w]
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_secondaryRoot_lt_one hk hipos i.isLt]
    have hsum_Φ : Summable (fun n : ℕ ↦ ‖((Φ.coeff n : ℚ) : ℂ) * w ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (norm_nonneg w) (by linarith))
      rw [norm_mul, norm_pow, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      calc
        |(Φ.coeff n : ℝ)| * ‖w‖ ^ n ≤ 1 * ‖w‖ ^ n :=
          mul_le_mul_of_nonneg_right (hΦ_le n) (pow_nonneg (norm_nonneg w) n)
        _ = ‖w‖ ^ n := one_mul _
    obtain ⟨hΦ_pow, hΦk_sum⟩ := eval_formal_series_pow (fun n ↦ Φ.coeff n) w hsum_Φ k
    have hΦ_pow_eval : (∑' n : ℕ, ((Φ.coeff n : ℚ) : ℂ) * w ^ n) ^ k * (1 - w) = 1 := by
      have hps : Φ ^ k * (1 - PowerSeries.X) = 1 := by
        dsimp [Φ]
        rw [invOneSubSeries_pow, ← invOneSubSeries_neg_one, ← invOneSubSeries_add]
        have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hz : (k : ℚ) * (1 / (k : ℚ)) + (-1) = 0 := by field_simp [hk_ne]; ring
        rw [hz, invOneSubSeries_zero]
      have h1w :
          (∑' n : ℕ, ((PowerSeries.coeff n (1 - PowerSeries.X) : ℚ) : ℂ) * w ^ n) = 1 - w := by
        have hterm : (fun n : ℕ ↦ ((PowerSeries.coeff n (1 - PowerSeries.X) : ℚ) : ℂ) * w ^ n) =
            fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) + (if n = 1 then -w else 0) := by
          ext n; rcases n with _ | _ | m <;> simp [PowerSeries.coeff_X]
        have hs0 : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
            simp [Finset.notMem_singleton.mp hn]
        have hs1 : Summable (fun n : ℕ ↦ if n = 1 then -w else 0) :=
          summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
            simp [Finset.notMem_singleton.mp hn]
        rw [hterm, Summable.tsum_add hs0 hs1, tsum_ite_eq, tsum_ite_eq]
        ring
      have hsum_1w : Summable (fun n : ℕ ↦
          ‖((PowerSeries.coeff n (1 - PowerSeries.X) : ℚ) : ℂ) * w ^ n‖) := by
        refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rcases n with _ | _ | m
        · exact absurd rfl hn.1
        · exact absurd rfl hn.2
        · simp [PowerSeries.coeff_X]
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hΦk_sum hsum_1w
      have hanti :
          (fun n : ℕ ↦ ∑ ij ∈ Finset.antidiagonal n,
            (((PowerSeries.coeff ij.1 (Φ ^ k) : ℚ) : ℂ) * w ^ ij.1) *
              (((PowerSeries.coeff ij.2 (1 - PowerSeries.X) : ℚ) : ℂ) * w ^ ij.2)) =
            fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
        ext n
        have hcoeff_n : ((PowerSeries.coeff n (Φ ^ k * (1 - PowerSeries.X)) : ℚ) : ℂ) * w ^ n =
            if n = 0 then (1 : ℂ) else 0 := by
          rw [hps]; cases n <;> simp
        rw [← hcoeff_n, PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        push_cast; rw [← hij_eq, pow_add]; ring
      have hmk_eq : PowerSeries.mk (fun n ↦ PowerSeries.coeff n Φ) = Φ := by ext; simp
      rw [hΦ_pow, ← h1w, hprod, hmk_eq, hanti, tsum_ite_eq]
    have hU_ne : (∑' n : ℕ, ((Φ.coeff n : ℚ) : ℂ) * w ^ n) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega), zero_mul] at hΦ_pow_eval
      exact zero_ne_one hΦ_pow_eval
    have hw_rel : ∀ m : ℕ, secondaryRoot k m / 2 =
        t m * ∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) * (secondaryRoot k m / 2) ^ r := by
      intro m
      let wm := secondaryRoot k m / 2
      have hwm : wm = ∑' n : ℕ, (a n : ℂ) * (t m) ^ n := by dsimp [wm]; rw [hw_eq m]; ring
      obtain ⟨hnorm_a, _⟩ := secondary_series_rel hk (t m) (ht_norm m).le
      have hnonneg_a : ∀ n, 0 ≤ (a n : ℝ) := fun n ↦ by
        cases n with
        | zero => simp [ha0]
        | succ d =>
          dsimp [a, Z, Φ]
          rw [coeff_lagrangeSeries_invOneSub_eq_fussCatalan (Nat.succ_pos d) (by omega)]
          exact (fussCatalanCoeff_pos (by omega) (by omega)).le
      have hbase_le : ∑' n : ℕ, (a n : ℝ) * ‖t m‖ ^ n ≤ 1 / 2 := by
        have hcast : ((∑' n : ℕ, (a n : ℝ) * ‖t m‖ ^ n : ℝ) : ℂ) = secondaryRoot k 0 / 2 := by
          rw [hw_eq 0, Complex.ofReal_tsum]
          have hmul2 : (2 * ∑' n : ℕ, (a n : ℂ) * (t 0) ^ n) / 2 =
              ∑' n : ℕ, (a n : ℂ) * (t 0) ^ n := by ring
          rw [hmul2]
          refine tsum_congr fun n ↦ ?_
          rw [Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_pow]
          congr 1
          rw [ht_norm m]
          dsimp [t]
          simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_div]
          rw [Real.rpow_neg zero_le_two, Complex.ofReal_inv, cpow_two_succ_div_aux]
        rw [secondaryRoot_zero_eq_one hk] at hcast
        have hre := congrArg Complex.re hcast
        norm_num at hre
        linarith
      have hsummable_prod :
          Summable (fun p : ℕ × ℕ ↦
            ((Φ.coeff p.1 : ℚ) : ℂ) *
              (((PowerSeries.coeff p.2 ((PowerSeries.mk a) ^ p.1) : ℚ) : ℂ) * (t m) ^ p.2)) := by
        refine Summable.of_norm ?_
        have hgeom : Summable (fun r : ℕ ↦ (1 : ℝ) * (1 / 2 : ℝ) ^ r) :=
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 1
        have h1 : Summable (fun r : ℕ ↦ |(Φ.coeff r : ℝ)| * (1 / 2 : ℝ) ^ r) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun r ↦ mul_le_mul_of_nonneg_right (hΦ_le r) (by positivity)) hgeom
        let g : ℕ × ℕ → ℝ := fun p ↦
          ‖((Φ.coeff p.1 : ℚ) : ℂ) *
            (((PowerSeries.coeff p.2 ((PowerSeries.mk a) ^ p.1) : ℚ) : ℂ) * (t m) ^ p.2)‖
        change Summable g
        refine (summable_prod_of_nonneg (f := g) fun _ ↦ norm_nonneg _).mpr ⟨fun r ↦ ?_, ?_⟩
        · obtain ⟨_, hsr⟩ := eval_formal_series_pow a (t m) hnorm_a r
          simpa [g, norm_mul] using hsr.mul_left ‖((Φ.coeff r : ℚ) : ℂ)‖
        · refine h1.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
          dsimp [g]
          simp only [norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
          rw [tsum_mul_left]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          obtain ⟨_, hsr⟩ := eval_formal_series_pow a (t m) hnorm_a r
          have hnonneg_pow : ∀ d n : ℕ,
              0 ≤ ((PowerSeries.coeff n ((PowerSeries.mk a : PowerSeries ℚ) ^ d) : ℚ) : ℝ) := by
            intro d
            induction d with
            | zero => intro n; cases n <;> simp
            | succ d ihd =>
              intro n
              rw [pow_succ', PowerSeries.coeff_mul, Rat.cast_sum]
              refine Finset.sum_nonneg fun ij _ ↦ ?_
              push_cast; simp only [PowerSeries.coeff_mk]
              exact mul_nonneg (hnonneg_a ij.1) (ihd ij.2)
          have hnorm_real : Summable (fun n : ℕ ↦ ‖(a n : ℝ) * ‖t m‖ ^ n‖) :=
            hnorm_a.congr fun n ↦ by
              dsimp [a, Z, Φ]
              rw [norm_mul, norm_pow, ← Complex.ofReal_ratCast, Complex.norm_real]
              simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) n)]
          obtain ⟨heq_real, hsr_real⟩ := eval_formal_series_pow a ‖t m‖ hnorm_real r
          have hsr' : Summable (fun n : ℕ ↦
              |((PowerSeries.coeff n ((PowerSeries.mk a) ^ r) : ℚ) : ℝ)| * ‖(t m) ^ n‖) :=
            hsr.congr fun n ↦ by rw [norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real,
              Real.norm_eq_abs]
          calc
            ∑' n : ℕ, |((PowerSeries.coeff n ((PowerSeries.mk a) ^ r) : ℚ) : ℝ)| * ‖(t m) ^ n‖
              ≤ ∑' n : ℕ, ((PowerSeries.coeff n ((PowerSeries.mk a) ^ r) : ℚ) : ℝ) * ‖t m‖ ^ n :=
                hsr'.tsum_le_tsum (fun n ↦ by rw [abs_of_nonneg (hnonneg_pow r n), norm_pow])
                  (hsr_real.congr fun n ↦ by
                    rw [Real.norm_of_nonneg
                      (mul_nonneg (hnonneg_pow r n) (pow_nonneg (norm_nonneg _) n))])
            _ = (∑' n : ℕ, (a n : ℝ) * ‖t m‖ ^ n) ^ r := heq_real.symm
            _ ≤ (1 / 2 : ℝ) ^ r :=
                pow_le_pow_left₀ (tsum_nonneg fun n ↦ mul_nonneg (hnonneg_a n) (by positivity))
                  hbase_le r
      have hswap :
          (∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) * wm ^ r) =
            ∑' n : ℕ, ((PowerSeries.coeff n (Φ.subst (PowerSeries.mk a)) : ℚ) : ℂ) * (t m) ^ n := by
        have hlhs :
            (∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) * wm ^ r) =
              ∑' p : ℕ × ℕ, ((Φ.coeff p.1 : ℚ) : ℂ) *
                (((PowerSeries.coeff p.2 ((PowerSeries.mk a) ^ p.1) : ℚ) : ℂ) * (t m) ^ p.2) := by
          rw [hsummable_prod.tsum_prod]
          refine tsum_congr fun r ↦ ?_
          obtain ⟨heq_r, _⟩ := eval_formal_series_pow a (t m) hnorm_a r
          rw [hwm, heq_r, ← tsum_mul_left]
        have hswap_prod :
            (∑' p : ℕ × ℕ, ((Φ.coeff p.1 : ℚ) : ℂ) *
                (((PowerSeries.coeff p.2 ((PowerSeries.mk a) ^ p.1) : ℚ) : ℂ) * (t m) ^ p.2)) =
              ∑' n : ℕ, ∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) *
                (((PowerSeries.coeff n ((PowerSeries.mk a) ^ r) : ℚ) : ℂ) * (t m) ^ n) := by
          let F : ℕ → ℕ → ℂ := fun r n ↦
            ((Φ.coeff r : ℚ) : ℂ) *
              (((PowerSeries.coeff n ((PowerSeries.mk a) ^ r) : ℚ) : ℂ) * (t m) ^ n)
          have hF : Summable (Function.uncurry F) := hsummable_prod
          calc
            ∑' p : ℕ × ℕ, F p.1 p.2 = ∑' r : ℕ, ∑' n : ℕ, F r n := hF.tsum_prod
            _ = ∑' n : ℕ, ∑' r : ℕ, F r n := hF.tsum_comm.symm
        rw [hlhs, hswap_prod]
        refine tsum_congr fun n ↦ ?_
        have hZ_subst : PowerSeries.HasSubst (PowerSeries.mk a) :=
          hmk_Z ▸ PowerSeries.hasSubst_lagrangeSeries Φ _
        rw [PowerSeries.coeff_subst' hZ_subst]
        simp only [smul_eq_mul]
        have hfin_supp : ∀ d ∉ Finset.range (n + 1),
            Φ.coeff d * PowerSeries.coeff n ((PowerSeries.mk a) ^ d) = 0 := by
          intro d hd
          rw [Finset.mem_range, not_lt] at hd
          have hord : ∀ r : ℕ, ∀ s < r, PowerSeries.coeff s ((PowerSeries.mk a) ^ r) = 0 := by
            intro r
            induction r with
            | zero => intro s hs; omega
            | succ r ihr =>
              intro s hs
              rw [pow_succ', PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun uv huv ↦ ?_
              have huv_eq : uv.1 + uv.2 = s := Finset.mem_antidiagonal.mp huv
              rcases Nat.eq_zero_or_pos uv.1 with h0 | hpos
              · simp [h0, ha0]
              · rw [ihr uv.2 (by omega), mul_zero]
          simp [hord d n hd]
        have hfin : (finsum fun d : ℕ ↦ Φ.coeff d * PowerSeries.coeff n ((PowerSeries.mk a) ^ d)) =
            ∑' d : ℕ, Φ.coeff d * PowerSeries.coeff n ((PowerSeries.mk a) ^ d) := by
          rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)),
            tsum_eq_sum hfin_supp]
          intro d hd
          by_contra hnot
          exact hd (hfin_supp d hnot)
        rw [hfin]
        have hcast_tsum :
            ((∑' d : ℕ, Φ.coeff d * PowerSeries.coeff n ((PowerSeries.mk a) ^ d) : ℚ) : ℂ) =
              ∑' d : ℕ, ((Φ.coeff d : ℚ) : ℂ) *
                ((PowerSeries.coeff n ((PowerSeries.mk a) ^ d) : ℚ) : ℂ) := by
          have hfin_supp_c : ∀ d ∉ Finset.range (n + 1),
              ((Φ.coeff d : ℚ) : ℂ) *
                ((PowerSeries.coeff n ((PowerSeries.mk a) ^ d) : ℚ) : ℂ) = 0 := by
            intro d hd
            have h0 := hfin_supp d hd
            rw [mul_eq_zero] at h0
            rcases h0 with h1 | h2
            · simp only [h1, Rat.cast_zero, zero_mul]
            · simp only [h2, Rat.cast_zero, mul_zero]
          rw [tsum_eq_sum hfin_supp, tsum_eq_sum hfin_supp_c, Rat.cast_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by push_cast; ring
        rw [hcast_tsum, ← tsum_mul_right]
        refine tsum_congr fun r ↦ by ring
      change wm = t m * ∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) * wm ^ r
      have hsum' : Summable (fun n : ℕ ↦ (a n : ℂ) * (t m) ^ n) := hnorm_a.of_norm
      rw [hswap, ← tsum_mul_left, hwm, Summable.tsum_eq_zero_add hsum']
      simp only [ha0, Rat.cast_zero, zero_mul, zero_add]
      refine tsum_congr fun n ↦ ?_
      have hZ_ps : PowerSeries.mk a = PowerSeries.X * Φ.subst (PowerSeries.mk a) := by
        rw [hmk_Z]
        exact PowerSeries.lagrangeSeries_eq_X_mul_subst Φ _
      have ha_succ : a (n + 1) = PowerSeries.coeff n (Φ.subst (PowerSeries.mk a)) := by
        have h := congrArg (PowerSeries.coeff (n + 1)) hZ_ps
        simpa [PowerSeries.coeff_succ_X_mul] using h
      change ((a (n + 1) : ℚ) : ℂ) * (t m) ^ (n + 1) =
        t m * (((PowerSeries.coeff n (Φ.subst (PowerSeries.mk a)) : ℚ) : ℂ) * (t m) ^ n)
      rw [ha_succ]
      ring
    have hrel_i := hw_rel i
    have hrel_j := hw_rel j
    rw [← hij] at hrel_j
    change w = t i * ∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) * w ^ r at hrel_i
    change w = t j * ∑' r : ℕ, ((Φ.coeff r : ℚ) : ℂ) * w ^ r at hrel_j
    have ht_eq : t i = t j := mul_right_cancel₀ hU_ne (hrel_i.symm.trans hrel_j)
    dsimp [t] at ht_eq
    have hden_ne : (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      exact Complex.exp_ne_zero _
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (k : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) := by
      rw [div_eq_div_iff hden_ne hden_ne] at ht_eq
      exact mul_right_cancel₀ hden_ne ht_eq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨m, hm⟩ := hexp_eq
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm_c : ((i : ℂ) - (j : ℂ)) = (m : ℂ) * (k : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ))) / (k : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hm
      rw [div_eq_iff hk_ne] at h1
      exact mul_left_cancel₀ h2pi_ne (by linear_combination h1)
    have hm_re := congrArg Complex.re hm_c
    simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im] at hm_re
    have hij_int : (i : ℤ) - (j : ℤ) = m * (k : ℤ) := by
      have hcast : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) = ((m * (k : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith
      exact Int.cast_injective hcast
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have : m * (k : ℤ) ≤ -1 * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega : m ≤ -1) (by omega : (0 : ℤ) ≤ (k : ℤ))
      omega
    · simp at hij_int
      exact Fin.ext (by omega)
    · have : 1 * (k : ℤ) ≤ m * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega : 1 ≤ m) (by omega : (0 : ℤ) ≤ (k : ℤ))
      omega

/-- Complete factorization of `auxPoly k ℂ` into linear factors over the $k$ Fuss-Catalan roots
for every $k \ge 2$: $A_k(x) = \prod_{j=0}^{k-1} (x - \zeta_j)$. -/
theorem auxPoly_eq_prod_fibRoot {k : ℕ} (hk : 2 ≤ k) :
    auxPoly k ℂ = ∏ j : Fin k, (Polynomial.X - Polynomial.C (fibRoot k j)) := by
  have hdvd : ∀ s : Finset (Fin k),
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (fibRoot k j))) ∣ auxPoly k ℂ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨Q, hQ⟩ := ih
      have ha_root : (auxPoly k ℂ).IsRoot (fibRoot k a) := isRoot_fibRoot_auxPoly hk a
      rw [Polynomial.IsRoot.def, hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha_root
      have hprod_ne :
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (fibRoot k j)).eval (fibRoot k a)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        intro heq
        exact ha (fibRoot_injective hk heq ▸ hj)
      have hQ_root : Q.IsRoot (fibRoot k a) :=
        (mul_eq_zero.mp ha_root).resolve_left hprod_ne
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
      refine ⟨R, ?_⟩
      rw [Finset.prod_insert ha, hQ, hR]
      ring
  have hdvd_univ := hdvd Finset.univ
  have hmonic_prod : (∏ j : Fin k, (Polynomial.X - Polynomial.C (fibRoot k j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hdeg_prod : (∏ j : Fin k, (Polynomial.X - Polynomial.C (fibRoot k j))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hdeg_le : (auxPoly k ℂ).natDegree ≤ k := by
    rw [auxPoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_monomial_le (1 : ℂ)) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le k, fun j _ ↦
      (Polynomial.natDegree_monomial_le (1 : ℂ)).trans (Nat.le_of_lt j.isLt)⟩
  have hcoeff_k : (auxPoly k ℂ).coeff k = 1 := by
    simp [auxPoly_def, Polynomial.coeff_monomial, ne_of_lt]
  have hmonic_aux : (auxPoly k ℂ).Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one k hdeg_le hcoeff_k
  have hdeg_aux : (auxPoly k ℂ).natDegree = k :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by simp [hcoeff_k])
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic_prod hmonic_aux hdvd_univ
    (by omega)

/-- Over $\mathbb{C}$, the roots of $A_k(x)$ ($k \ge 2$) are precisely the $k$ Fuss-Catalan roots
`fibRoot k j` ($j \in \mathrm{Fin}\,k$). -/
theorem isRoot_auxPoly_iff {k : ℕ} (hk : 2 ≤ k) (z : ℂ) :
    (auxPoly k ℂ).IsRoot z ↔ ∃ j : Fin k, z = fibRoot k j := by
  rw [auxPoly_eq_prod_fibRoot hk, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end AuxPolyFactorization

end Papers.arxiv_2410_07922
