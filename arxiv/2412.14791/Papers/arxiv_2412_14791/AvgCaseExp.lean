module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14791.Basic
public import Papers.arxiv_2412_14791.Tractability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2412_14791.AvgCaseAlg
import Papers.arxiv_2412_14791.LatticeCount
import Papers.arxiv_2412_14791.WorstCase

/-!
# Average-Case Exponential Convergence and Exponential Tractability

Establishes the complete average-case exponential convergence and exponential tractability
classification (Theorem 2.3) for the periodic Gevrey spectral error sequence `spectralAvgErr`:

- Comparison inequalities relating average-case and worst-case information complexities;
- Fixed-dimension stretched-exponential error upper bound, exponential convergence (`EXP`) with
  exact exponent `α / d`, and failure of uniform exponential convergence (`¬ UEXP`);
- Universal `EXP-(s, t)-WT` for `s > 0` and `t > 1`;
- Characterization of `EXP-(s, t)-WT` for `0 < s ≤ 1` and `0 < t ≤ 1` (`p / α < s`);
- Characterization of `EXP-WT` and `EXP-(s, t)-WT` for `1 < s`, `0 < t ≤ 1` (`p < α`);
- Failure of `EXP-UWT`, `EXP-QPT`, `EXP-PT`, and `EXP-SPT` for all `α, β, p > 0`.

All proofs rely solely on standard Lean axioms.

## Main declarations

- `infoComplexity_spectralAvgErr_abs_le_wor`, `infoComplexity_spectralWorErr_le_spectralAvgErr_nor`
- `spectralAvgErr_le_exp_neg_rpow`, `isExpConv_spectralAvgErr`,
  `expConvExponent_spectralAvgErr`, `not_isUExpConv_spectralAvgErr`
- `isExpWeaklyTractableST_spectralAvgErr_of_one_lt_t`,
  `isExpWeaklyTractableST_spectralAvgErr_iff_of_s_le_one`,
  `isExpWT_spectralAvgErr_iff`, `isExpWeaklyTractableST_spectralAvgErr_iff_of_one_lt_s`
- `not_isExpUWT_spectralAvgErr`, `not_isExpQPT_spectralAvgErr`,
  `not_isExpPT_spectralAvgErr`, `not_isExpSPT_spectralAvgErr`

## Source correspondence

Section 2 Theorem 2.3 and Section 3 Proof of Theorem 2.3 in
`main.tex` (`arXiv:2412.14791`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2412_14791

/-! ### Private auxiliary lemmas -/

private lemma summable_exp_neg_mul_nat_rpow_aux {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Summable fun m : ℕ ↦ Real.exp (-c * (m : ℝ) ^ γ) := by
  have h1 := summable_exp_neg_mul_lpNorm_rpow (d := 1) hγ hc hγ
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have hint : Summable fun h : ℤ ↦ Real.exp (-c * (|(h : ℝ)|) ^ γ) := by
    refine (h1.comp_injective e.injective).congr fun h ↦ ?_
    dsimp [Function.comp_def]
    rw [lpNorm_rpow_p hγ, lpPowSum_def, Fin.sum_univ_one]
    rfl
  refine (hint.comp_injective Int.ofNat_injective).congr fun m ↦ ?_
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]

private lemma tendsto_log_rpow_div_rpow_zero' {k δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ k / u ^ δ) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop k hδ).tendsto_div_nhds_zero

private lemma tendsto_log_two_mul_rpow_div_rpow_nat {k δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun d : ℕ ↦ (Real.log (2 * (d : ℝ))) ^ k / (d : ℝ) ^ δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ ↦
      (2 : ℝ) ^ δ * ((Real.log (2 * (d : ℝ))) ^ k / (2 * (d : ℝ)) ^ δ)) atTop (𝓝 0) := by
    have hcomp := (tendsto_log_rpow_div_rpow_zero' (k := k) hδ).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [mul_zero] using hcomp.const_mul ((2 : ℝ) ^ δ)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d _
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg d), ← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) δ).ne']

private lemma log_two_le_one' : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
    _ = 1 := Real.log_exp 1

private lemma exp_denom_ge_of_sum_ge' {U s t ε : ℝ} {d : ℕ}
    (hU : 0 < U) (hs : 0 < s) (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hge : 2 * max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)) ≤ ε⁻¹ + (d : ℝ)) :
    U ≤ (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
  have hL1 : 0 ≤ 1 + Real.log ε⁻¹ := by
    linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
  have hmax : max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)) ≤ ε⁻¹ ∨
      max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)) ≤ (d : ℝ) := by
    by_contra hboth
    push Not at hboth
    linarith
  rcases hmax with h1 | h2
  · have h1' : Real.exp (U ^ (1 / s)) ≤ ε⁻¹ := (le_max_left _ _).trans h1
    have hlog : U ^ (1 / s) ≤ 1 + Real.log ε⁻¹ := by
      have := Real.log_le_log (Real.exp_pos _) h1'
      rw [Real.log_exp] at this
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hlog hs.le
    rw [← Real.rpow_mul hU.le, one_div_mul_cancel hs.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) t))
  · have h2' : U ^ (1 / t) ≤ (d : ℝ) := (le_max_right _ _).trans h2
    have hpow := Real.rpow_le_rpow (by positivity) h2' ht.le
    rw [← Real.rpow_mul hU.le, one_div_mul_cancel ht.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hL1 s))

private lemma add_rpow_le_two_rpow_mul_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (add_nonneg ha hb) h1 hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
        · rw [max_eq_left hba]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)

private lemma exists_spectralAvgErr_le {d : ℕ} (hd : 1 ≤ d) {α β p η : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hη : 0 < η) :
    ∃ n : ℕ, spectralAvgErr α β p n d ≤ η := by
  have hsum := summable_gevreyEig hd hα hβ hp
  have htend : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, gevreyEig d α β p (n + j)) atTop (𝓝 0) := by
    have hsplit : ∀ n : ℕ, (∑' j : ℕ, gevreyEig d α β p (n + j)) =
        (∑' j : ℕ, gevreyEig d α β p j) - ∑ j ∈ Finset.range n, gevreyEig d α β p j := by
      intro n
      have h1 := hsum.sum_add_tsum_nat_add n
      have hcomm : (∑' j : ℕ, gevreyEig d α β p (n + j)) =
          ∑' j : ℕ, gevreyEig d α β p (j + n) := tsum_congr fun j ↦ by rw [add_comm]
      linarith
    simp_rw [hsplit]
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, gevreyEig d α β p j)).sub
      hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend (η ^ 2) (sq_pos_of_pos hη))
  refine ⟨N, ?_⟩
  have hle := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ gevreyEig_nonneg d hβ.le _)] at hle
  rw [spectralAvgErr_def, Real.sqrt_le_left hη.le]
  exact hle.le

/-! ### Comparison inequalities between average-case and worst-case complexities -/

/-- Absolute average-case information complexity is bounded above by worst-case information
complexity at threshold `ε ^ 2 / gevreyHalfTrace d α β p`. -/
theorem infoComplexity_spectralAvgErr_abs_le_wor {d : ℕ} (hd : 1 ≤ d) {α β p ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hε : 0 < ε) :
    infoComplexity (spectralAvgErr α β p) .abs ε d ≤
      infoComplexity (spectralWorErr α β p) .abs (ε ^ 2 / gevreyHalfTrace d α β p) d := by
  set S : ℝ := gevreyHalfTrace d α β p
  have hS_ge1 : 1 ≤ S := one_le_gevreyHalfTrace hα hβ hp
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  set ε' : ℝ := ε ^ 2 / S
  have hε'_pos : 0 < ε' := div_pos (sq_pos_of_pos hε) hS_pos
  have hne : {n : ℕ | spectralWorErr α β p n d ≤
      ε' * criValue (spectralWorErr α β p 0 d) .abs}.Nonempty := by
    obtain ⟨N, hN⟩ := exists_spectralAvgErr_le hd hα hβ hp hε'_pos
    refine ⟨N, ?_⟩
    rw [Set.mem_ofPred_eq, criValue_abs, mul_one]
    exact (spectralWorErr_le_spectralAvgErr hd hα hβ hp N).trans hN
  set n : ℕ := infoComplexity (spectralWorErr α β p) .abs ε' d
  have hn_mem : spectralWorErr α β p n d ≤ ε' := by
    have hm := Nat.sInf_mem hne
    have hn_eq : n = sInf {m : ℕ | spectralWorErr α β p m d ≤
        ε' * criValue (spectralWorErr α β p 0 d) .abs} :=
      infoComplexity_def (spectralWorErr α β p) .abs ε' d
    rw [hn_eq]
    simpa only [Set.mem_ofPred_eq, criValue_abs, mul_one] using hm
  have hsqrt_n : Real.sqrt (gevreyEig d α β p n) ≤ ε' := by
    rwa [spectralWorErr_def] at hn_mem
  have hsum_tail : Summable fun j : ℕ ↦ gevreyEig d α β p (n + j) :=
    (summable_gevreyEig hd hα hβ hp).comp_injective (add_right_injective n)
  have hsum_half : Summable fun j : ℕ ↦ (gevreyEig d α β p j) ^ (1 / 2 : ℝ) :=
    summable_gevreyEig_rpow hd hα hβ hp (by norm_num)
  have hsum_half_tail : Summable fun j : ℕ ↦ (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ) :=
    hsum_half.comp_injective (add_right_injective n)
  have hpoint : ∀ j : ℕ, gevreyEig d α β p (n + j) ≤
      ε' * (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ) := by
    intro j
    have hnn : 0 ≤ gevreyEig d α β p (n + j) := gevreyEig_nonneg d hβ.le (n + j)
    have hanti : Real.sqrt (gevreyEig d α β p (n + j)) ≤ Real.sqrt (gevreyEig d α β p n) :=
      Real.sqrt_le_sqrt (gevreyEig_antitone d hβ.le (Nat.le_add_right n j))
    have hle_ε' : Real.sqrt (gevreyEig d α β p (n + j)) ≤ ε' := hanti.trans hsqrt_n
    calc gevreyEig d α β p (n + j)
        = Real.sqrt (gevreyEig d α β p (n + j)) * Real.sqrt (gevreyEig d α β p (n + j)) :=
          (Real.mul_self_sqrt hnn).symm
      _ ≤ ε' * Real.sqrt (gevreyEig d α β p (n + j)) :=
          mul_le_mul_of_nonneg_right hle_ε' (Real.sqrt_nonneg _)
      _ = ε' * (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  have htail_le_S : (∑' j : ℕ, (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ)) ≤ S := by
    have hsplit := hsum_half.sum_add_tsum_nat_add n
    have hcomm : (∑' j : ℕ, (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ)) =
        ∑' j : ℕ, (gevreyEig d α β p (j + n)) ^ (1 / 2 : ℝ) :=
      tsum_congr fun j ↦ by rw [add_comm]
    have hfin_nn : 0 ≤ ∑ j ∈ Finset.range n, (gevreyEig d α β p j) ^ (1 / 2 : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (gevreyEig_nonneg d hβ.le j) _
    have htsum_eq : (∑' j : ℕ, (gevreyEig d α β p j) ^ (1 / 2 : ℝ)) = S :=
      tsum_gevreyEig_rpow_half_eq hd hα hβ hp
    linarith
  have hsum_le : (∑' j : ℕ, gevreyEig d α β p (n + j)) ≤ ε ^ 2 := by
    calc (∑' j : ℕ, gevreyEig d α β p (n + j))
        ≤ ∑' j : ℕ, ε' * (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ) :=
          hsum_tail.tsum_le_tsum hpoint (hsum_half_tail.mul_left ε')
      _ = ε' * ∑' j : ℕ, (gevreyEig d α β p (n + j)) ^ (1 / 2 : ℝ) := tsum_mul_left
      _ ≤ ε' * S := mul_le_mul_of_nonneg_left htail_le_S hε'_pos.le
      _ = ε ^ 2 := div_mul_cancel₀ (ε ^ 2) hS_pos.ne'
  rw [infoComplexity_def]
  apply Nat.sInf_le
  rw [Set.mem_ofPred_eq, criValue_abs, mul_one, spectralAvgErr_def, Real.sqrt_le_left hε.le]
  exact hsum_le

/-- Normalized average-case information complexity is bounded below by worst-case information
complexity at threshold `ε * spectralAvgErr α β p 0 d`. -/
theorem infoComplexity_spectralWorErr_le_spectralAvgErr_nor {d : ℕ} (hd : 1 ≤ d) {α β p ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hε : 0 < ε) :
    infoComplexity (spectralWorErr α β p) .abs (ε * spectralAvgErr α β p 0 d) d ≤
      infoComplexity (spectralAvgErr α β p) .nor ε d := by
  have h0_pos : 0 < spectralAvgErr α β p 0 d :=
    lt_of_lt_of_le zero_lt_one (one_le_spectralAvgErr_zero hd hα hβ hp)
  have hne : {n : ℕ | spectralAvgErr α β p n d ≤
      ε * criValue (spectralAvgErr α β p 0 d) .nor}.Nonempty := by
    obtain ⟨N, hN⟩ := exists_spectralAvgErr_le hd hα hβ hp (mul_pos hε h0_pos)
    exact ⟨N, by simpa only [Set.mem_ofPred_eq, criValue_nor] using hN⟩
  set n : ℕ := infoComplexity (spectralAvgErr α β p) .nor ε d
  have hn_mem : spectralAvgErr α β p n d ≤ ε * spectralAvgErr α β p 0 d := by
    have hm := Nat.sInf_mem hne
    have hn_eq : n = sInf {m : ℕ | spectralAvgErr α β p m d ≤
        ε * criValue (spectralAvgErr α β p 0 d) .nor} :=
      infoComplexity_def (spectralAvgErr α β p) .nor ε d
    rw [hn_eq]
    simpa only [Set.mem_ofPred_eq, criValue_nor] using hm
  rw [infoComplexity_def]
  apply Nat.sInf_le
  rw [Set.mem_ofPred_eq, criValue_abs, mul_one]
  exact (spectralWorErr_le_spectralAvgErr hd hα hβ hp n).trans hn_mem

/-! ### Part (i): Fixed-dimension exponential convergence, exponent `α / d`, and `¬ UEXP` -/

/-- Fixed-dimension stretched-exponential upper bound on the average-case error:
`spectralAvgErr α β p n d ≤ C * exp (-c * n^(α / d))`. -/
theorem spectralAvgErr_le_exp_neg_rpow {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ C > 0, ∃ c > 0, ∀ n : ℕ,
      spectralAvgErr α β p n d ≤ C * Real.exp (-c * (n : ℝ) ^ (α / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hγ : 0 < α / (d : ℝ) := div_pos hα hd_pos
  obtain ⟨c_w, hc_w, hwor⟩ := spectralWorErr_le_exp_neg_rpow hd hα hβ hp
  have hsum_exp : Summable fun j : ℕ ↦ Real.exp (-c_w * (j : ℝ) ^ (α / (d : ℝ))) :=
    summable_exp_neg_mul_nat_rpow_aux hc_w hγ
  set S : ℝ := ∑' j : ℕ, Real.exp (-c_w * (j : ℝ) ^ (α / (d : ℝ)))
  have hS_pos : 0 < S := lt_of_lt_of_le (Real.exp_pos _)
    (hsum_exp.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨Real.sqrt S, Real.sqrt_pos.mpr hS_pos, c_w / 2, by positivity, fun n ↦ ?_⟩
  have hsum_tail : Summable fun j : ℕ ↦ gevreyEig d α β p (n + j) :=
    (summable_gevreyEig hd hα hβ hp).comp_injective (add_right_injective n)
  have hpoint : ∀ j : ℕ, gevreyEig d α β p (n + j) ≤
      Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ))) *
        Real.exp (-c_w * (j : ℝ) ^ (α / (d : ℝ))) := by
    intro j
    have hwk := hwor (n + j)
    rw [spectralWorErr_def] at hwk
    have hnn : 0 ≤ gevreyEig d α β p (n + j) := gevreyEig_nonneg d hβ.le (n + j)
    have hsq : gevreyEig d α β p (n + j) ≤
        Real.exp (-c_w * ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ))) *
          Real.exp (-c_w * ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ))) := by
      calc gevreyEig d α β p (n + j)
          = Real.sqrt (gevreyEig d α β p (n + j)) * Real.sqrt (gevreyEig d α β p (n + j)) :=
            (Real.mul_self_sqrt hnn).symm
        _ ≤ Real.exp (-c_w * ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ))) *
              Real.exp (-c_w * ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ))) :=
            mul_le_mul hwk hwk (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hn_le : Real.exp (-c_w * ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ))) ≤
        Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hpow : (n : ℝ) ^ (α / (d : ℝ)) ≤ ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_add_right n j) hγ.le
      nlinarith
    have hj_le : Real.exp (-c_w * ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ))) ≤
        Real.exp (-c_w * (j : ℝ) ^ (α / (d : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hpow : (j : ℝ) ^ (α / (d : ℝ)) ≤ ((n + j : ℕ) : ℝ) ^ (α / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast Nat.le_add_left j n) hγ.le
      nlinarith
    exact hsq.trans (mul_le_mul hn_le hj_le (Real.exp_pos _).le (Real.exp_pos _).le)
  have htsum_le : (∑' j : ℕ, gevreyEig d α β p (n + j)) ≤
      S * Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ))) := by
    calc (∑' j : ℕ, gevreyEig d α β p (n + j))
        ≤ ∑' j : ℕ, Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ))) *
            Real.exp (-c_w * (j : ℝ) ^ (α / (d : ℝ))) :=
          hsum_tail.tsum_le_tsum hpoint (hsum_exp.mul_left _)
      _ = Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ))) * S := tsum_mul_left
      _ = S * Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ))) := mul_comm _ _
  rw [spectralAvgErr_def]
  calc Real.sqrt (∑' j : ℕ, gevreyEig d α β p (n + j))
      ≤ Real.sqrt (S * Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ)))) := Real.sqrt_le_sqrt htsum_le
    _ = Real.sqrt S * Real.sqrt (Real.exp (-c_w * (n : ℝ) ^ (α / (d : ℝ)))) :=
        Real.sqrt_mul hS_pos.le _
    _ = Real.sqrt S * Real.exp (-(c_w / 2) * (n : ℝ) ^ (α / (d : ℝ))) := by
        congr 1
        have heq : -c_w * (n : ℝ) ^ (α / (d : ℝ)) =
            -(c_w / 2) * (n : ℝ) ^ (α / (d : ℝ)) + -(c_w / 2) * (n : ℝ) ^ (α / (d : ℝ)) := by
          ring
        rw [heq, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

/-- Average-case approximation with Gevrey kernels achieves exponential convergence (`EXP`). -/
theorem isExpConv_spectralAvgErr {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    IsExpConv (spectralAvgErr α β p) := by
  classical
  have hchoose : ∀ d ≥ 1, ∃ C > 0, ∃ c > 0, ∀ n : ℕ,
      spectralAvgErr α β p n d ≤ C * Real.exp (-c * (n : ℝ) ^ (α / (d : ℝ))) :=
    fun d hd ↦ spectralAvgErr_le_exp_neg_rpow hd hα hβ hp
  let C : ℕ → ℝ := fun d ↦ if hd : 1 ≤ d then (hchoose d hd).choose else 1
  let c : ℕ → ℝ := fun d ↦ if hd : 1 ≤ d then (hchoose d hd).choose_spec.2.choose else 1
  have hC_pos : ∀ d ≥ 1, 0 < C d := fun d hd ↦ by
    simp only [C, hd, ↓reduceDIte]
    exact (hchoose d hd).choose_spec.1
  have hc_pos : ∀ d ≥ 1, 0 < c d := fun d hd ↦ by
    simp only [c, hd, ↓reduceDIte]
    exact (hchoose d hd).choose_spec.2.choose_spec.1
  have hbound : ∀ d ≥ 1, ∀ n : ℕ,
      spectralAvgErr α β p n d ≤ C d * Real.exp (-c d * (n : ℝ) ^ (α / (d : ℝ))) := fun d hd n ↦ by
    simp only [C, c, hd, ↓reduceDIte]
    exact (hchoose d hd).choose_spec.2.choose_spec.2 n
  rw [isExpConv_iff]
  refine ⟨Real.exp (-1), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩,
    fun d ↦ α / (d : ℝ), C, fun d ↦ (c d) ^ (-(d : ℝ) / α), ?_, ?_⟩
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    exact ⟨div_pos hα hd_pos, hC_pos d hd, Real.rpow_pos_of_pos (hc_pos d hd) _⟩
  · intro d hd n
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hcd : 0 < c d := hc_pos d hd
    have hC1 : 0 < (c d) ^ (-(d : ℝ) / α) := Real.rpow_pos_of_pos hcd _
    rw [← Real.exp_mul]
    have hexp_eq : -1 * ((n : ℝ) / (c d) ^ (-(d : ℝ) / α)) ^ (α / (d : ℝ)) =
        -c d * (n : ℝ) ^ (α / (d : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) hC1.le, ← Real.rpow_mul hcd.le]
      have hmul : (-(d : ℝ) / α) * (α / (d : ℝ)) = -1 := by
        field_simp [hα.ne', hd_pos.ne']
      rw [hmul, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    rw [hexp_eq]
    exact hbound d hd n

/-- The exact exponent of exponential convergence for average-case Gevrey approximation is
`α / d`. -/
theorem expConvExponent_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d) :
    expConvExponent (spectralAvgErr α β p) d = α / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨C₀, hC₀, c₀, hc₀, hbound⟩ := spectralAvgErr_le_exp_neg_rpow hd hα hβ hp
  set S_avg : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ n : ℕ, spectralAvgErr α β p n d ≤ C * q ^ (((n : ℝ) / C₁) ^ r)}
  set S_wor : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ n : ℕ, spectralWorErr α β p n d ≤ C * q ^ (((n : ℝ) / C₁) ^ r)}
  have hmem : α / (d : ℝ) ∈ S_avg := by
    refine ⟨div_pos hα hd_pos, Real.exp (-1),
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩,
      C₀, hC₀, c₀ ^ (-(d : ℝ) / α), Real.rpow_pos_of_pos hc₀ _, fun n ↦ ?_⟩
    have hC1 : 0 < c₀ ^ (-(d : ℝ) / α) := Real.rpow_pos_of_pos hc₀ _
    rw [← Real.exp_mul]
    have hexp_eq : -1 * ((n : ℝ) / c₀ ^ (-(d : ℝ) / α)) ^ (α / (d : ℝ)) =
        -c₀ * (n : ℝ) ^ (α / (d : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) hC1.le, ← Real.rpow_mul hc₀.le]
      have hmul : (-(d : ℝ) / α) * (α / (d : ℝ)) = -1 := by
        field_simp [hα.ne', hd_pos.ne']
      rw [hmul, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    rw [hexp_eq]
    exact hbound n
  have hwor_eq : sSup S_wor = α / (d : ℝ) := by
    rw [← expConvExponent_def]
    exact expConvExponent_spectralWorErr hα hβ hp hd
  have hbdd_wor : BddAbove S_wor := by
    by_contra hnot
    have h0 : sSup S_wor = 0 := Real.sSup_of_not_bddAbove hnot
    have hpos : 0 < α / (d : ℝ) := div_pos hα hd_pos
    linarith
  have hub : ∀ r ∈ S_avg, r ≤ α / (d : ℝ) := by
    rintro r ⟨hr, q, hq, C, hC, C₁, hC₁, hb⟩
    have hr_wor : r ∈ S_wor :=
      ⟨hr, q, hq, C, hC, C₁, hC₁, fun n ↦
        (spectralWorErr_le_spectralAvgErr hd hα hβ hp n).trans (hb n)⟩
    rw [← hwor_eq]
    exact le_csSup hbdd_wor hr_wor
  rw [expConvExponent_def]
  exact le_antisymm (csSup_le ⟨α / (d : ℝ), hmem⟩ hub) (le_csSup ⟨α / (d : ℝ), hub⟩ hmem)

/-- Average-case approximation with Gevrey kernels does not achieve uniform exponential
convergence (`UEXP`). -/
theorem not_isUExpConv_spectralAvgErr {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ¬ IsUExpConv (spectralAvgErr α β p) := by
  intro h
  apply not_isUExpConv_spectralWorErr hα hβ hp
  rw [isUExpConv_iff] at h ⊢
  rcases h with ⟨q, hq, r, hr, C, C₁, hpos, hbound⟩
  exact ⟨q, hq, r, hr, C, C₁, hpos, fun d hd n ↦
    (spectralWorErr_le_spectralAvgErr hd hα hβ hp n).trans (hbound d hd n)⟩

/-! ### Complexity log upper bounds for absolute average-case error -/

private lemma log_infoComplexity_avg_abs_le_d_mul_log_max {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) ≤
        C * (d : ℝ) * Real.log (2 * max (d : ℝ)
          (((2 * Real.log ε⁻¹ + Real.log (gevreyHalfTrace d α β p)) / β) ^ (p / α))) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_log_lpLatticeCard_le_d_mul_log hp
  refine ⟨C, hC, fun d hd ε hε0 hε1 ↦ ?_⟩
  set S : ℝ := gevreyHalfTrace d α β p
  have hS_ge1 : 1 ≤ S := one_le_gevreyHalfTrace hα hβ hp
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  set ε' : ℝ := ε ^ 2 / S
  have hε'0 : 0 < ε' := div_pos (sq_pos_of_pos hε0) hS_pos
  have hε'1 : ε' < 1 := by
    rw [div_lt_one hS_pos]
    have : ε ^ 2 < 1 := by nlinarith
    linarith
  have hlogε' : Real.log ε'⁻¹ = 2 * Real.log ε⁻¹ + Real.log S := by
    have hinv : ε'⁻¹ = (ε⁻¹) ^ 2 * S := by simp only [ε']; field_simp [hε0.ne', hS_pos.ne']
    rw [hinv, Real.log_mul (pow_pos (inv_pos.mpr hε0) 2).ne' hS_pos.ne', Real.log_pow]
    push_cast; ring
  set R : ℝ := ((2 * Real.log ε⁻¹ + Real.log S) / β) ^ (p / α)
  have hlogε'_pos : 0 < 2 * Real.log ε⁻¹ + Real.log S := by
    have h1 : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
    have h2 : 0 ≤ Real.log S := Real.log_nonneg hS_ge1
    linarith
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hlogε'_pos hβ) _
  have hn_le : infoComplexity (spectralAvgErr α β p) .abs ε d ≤ lpLatticeCardLt d R p := by
    calc infoComplexity (spectralAvgErr α β p) .abs ε d
        ≤ infoComplexity (spectralWorErr α β p) .abs ε' d :=
          infoComplexity_spectralAvgErr_abs_le_wor hd hα hβ hp hε0
      _ = lpLatticeCardLt d R p := by
          rw [infoComplexity_spectralWorErr_eq_ncard hα hβ hp .abs hε'0 hε'1, hlogε']
  have hcard_ge1 : (1 : ℝ) ≤ (lpLatticeCardLt d R p : ℝ) :=
    Nat.one_le_cast.mpr (one_le_lpLatticeCardLt hR_pos hp)
  have hmax_le : max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ) ≤
      (lpLatticeCardLt d R p : ℝ) := max_le hcard_ge1 (Nat.cast_le.mpr hn_le)
  have hlog_step : Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) ≤
      Real.log (lpLatticeCardLt d R p : ℝ) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [lpLatticeCardLt_eq_one_of_le_one hR_pos hR1 hp, Nat.cast_one, Real.log_one] at hlog_step
    have hlogm : 0 ≤ Real.log (2 * max (d : ℝ) R) := by
      apply Real.log_nonneg
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith [le_max_left (d : ℝ) R]
    exact hlog_step.trans (by positivity)
  · have hlt_pos : (0 : ℝ) < (lpLatticeCardLt d R p : ℝ) :=
      lt_of_lt_of_le zero_lt_one hcard_ge1
    calc Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ))
        ≤ Real.log (lpLatticeCardLt d R p : ℝ) := hlog_step
      _ ≤ Real.log (lpLatticeCard d R p : ℝ) :=
          Real.log_le_log hlt_pos (Nat.cast_le.mpr (lpLatticeCardLt_le_lpLatticeCard hp))
      _ ≤ C * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := hbound d hd R hR1.le

private lemma log_infoComplexity_avg_abs_le_R_mul_log_d {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) ≤
        C * (((2 * Real.log ε⁻¹ + Real.log (gevreyHalfTrace d α β p)) / β) ^ (p / α)) *
          Real.log (2 * (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_log_lpLatticeCard_le_mul_log_d hp
  refine ⟨C, hC, fun d hd ε hε0 hε1 ↦ ?_⟩
  set S : ℝ := gevreyHalfTrace d α β p
  have hS_ge1 : 1 ≤ S := one_le_gevreyHalfTrace hα hβ hp
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  set ε' : ℝ := ε ^ 2 / S
  have hε'0 : 0 < ε' := div_pos (sq_pos_of_pos hε0) hS_pos
  have hε'1 : ε' < 1 := by
    rw [div_lt_one hS_pos]
    have : ε ^ 2 < 1 := by nlinarith
    linarith
  have hlogε' : Real.log ε'⁻¹ = 2 * Real.log ε⁻¹ + Real.log S := by
    have hinv : ε'⁻¹ = (ε⁻¹) ^ 2 * S := by simp only [ε']; field_simp [hε0.ne', hS_pos.ne']
    rw [hinv, Real.log_mul (pow_pos (inv_pos.mpr hε0) 2).ne' hS_pos.ne', Real.log_pow]
    push_cast; ring
  set R : ℝ := ((2 * Real.log ε⁻¹ + Real.log S) / β) ^ (p / α)
  have hlogε'_pos : 0 < 2 * Real.log ε⁻¹ + Real.log S := by
    have h1 : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
    have h2 : 0 ≤ Real.log S := Real.log_nonneg hS_ge1
    linarith
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hlogε'_pos hβ) _
  have hn_le : infoComplexity (spectralAvgErr α β p) .abs ε d ≤ lpLatticeCardLt d R p := by
    calc infoComplexity (spectralAvgErr α β p) .abs ε d
        ≤ infoComplexity (spectralWorErr α β p) .abs ε' d :=
          infoComplexity_spectralAvgErr_abs_le_wor hd hα hβ hp hε0
      _ = lpLatticeCardLt d R p := by
          rw [infoComplexity_spectralWorErr_eq_ncard hα hβ hp .abs hε'0 hε'1, hlogε']
  have hcard_ge1 : (1 : ℝ) ≤ (lpLatticeCardLt d R p : ℝ) :=
    Nat.one_le_cast.mpr (one_le_lpLatticeCardLt hR_pos hp)
  have hmax_le : max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ) ≤
      (lpLatticeCardLt d R p : ℝ) := max_le hcard_ge1 (Nat.cast_le.mpr hn_le)
  have hlog_step : Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) ≤
      Real.log (lpLatticeCardLt d R p : ℝ) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [lpLatticeCardLt_eq_one_of_le_one hR_pos hR1 hp, Nat.cast_one, Real.log_one] at hlog_step
    have hlogd : 0 ≤ Real.log (2 * (d : ℝ)) := by
      apply Real.log_nonneg
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    exact hlog_step.trans (by positivity)
  · have hlt_pos : (0 : ℝ) < (lpLatticeCardLt d R p : ℝ) :=
      lt_of_lt_of_le zero_lt_one hcard_ge1
    calc Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ))
        ≤ Real.log (lpLatticeCardLt d R p : ℝ) := hlog_step
      _ ≤ Real.log (lpLatticeCard d R p : ℝ) :=
          Real.log_le_log hlt_pos (Nat.cast_le.mpr (lpLatticeCardLt_le_lpLatticeCard hp))
      _ ≤ C * R * Real.log (2 * (d : ℝ)) := hbound d hd R hR1.le

/-! ### Part (iv): EXP-`(s, t)`-WT for `s > 0` and `t > 1` -/

/-- For all `α, β, p > 0`, `spectralAvgErr` is EXP-`(s, t)`-WT for every `s > 0` and `t > 1`,
under both `abs` and `nor` error criteria. -/
theorem isExpWeaklyTractableST_spectralAvgErr_of_one_lt_t {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  have habs : IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) .abs) s t := by
    obtain ⟨C_p, hC_p, hbound⟩ := log_infoComplexity_avg_abs_le_d_mul_log_max hα hβ hp
    obtain ⟨C_S, hC_S, C_S', hC_S', hS_bound⟩ := exists_const_gevreyHalfTrace_le_exp_d_log hα hβ hp
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    set C₀ : ℝ := max 0 (Real.log C_S)
    have hC₀ : 0 ≤ C₀ := le_max_left _ _
    set γ₀ : ℝ := max (1 / s) (2 / t)
    have hγ₀ : 0 < γ₀ := lt_max_of_lt_left (one_div_pos.mpr hs)
    set A : ℝ := ((2 + C₀ + 2 * C_S') / β) ^ (p / α)
    have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
    set K₁ : ℝ := max 1 A
    have hK₁ : 1 ≤ K₁ := le_max_left _ _
    set γ : ℝ := max (1 / t) (γ₀ * (p / α))
    have hγ : 0 < γ := lt_max_of_lt_left (one_div_pos.mpr ht0)
    set K₂ : ℝ := C_p * (Real.log (2 * K₁) + γ)
    have hlog2K₁ : 0 < Real.log (2 * K₁) := Real.log_pos (by linarith)
    have hK₂ : 0 < K₂ := by positivity
    have hη : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht)
    rw [isExpWeaklyTractableST_iff]
    intro δ hδ
    have hlim : Tendsto (fun u : ℝ ↦ K₂ * (Real.log u / u ^ (1 - 1 / t))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 - 1 / t)) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using
          tendsto_log_rpow_div_rpow_zero' (k := 1) (δ := 1 - 1 / t) hη
      simpa using h0.const_mul K₂
    obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
    set U : ℝ := max (Real.exp 1) U₀
    have hU_ge_e : Real.exp 1 ≤ U := le_max_left _ _
    have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 1) hU_ge_e
    refine ⟨2 * max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
    set L : ℝ := 1 + Real.log ε⁻¹
    set u : ℝ := L ^ s + (d : ℝ) ^ t
    have hu_ge : U ≤ u := exp_denom_ge_of_sum_ge' hU_pos hs ht0 hε0 hε1 hge
    have hu_ge1 : 1 ≤ u :=
      le_trans (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hU_ge_e) hu_ge
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
    have hlogu_ge1 : 1 ≤ Real.log u := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (hU_ge_e.trans hu_ge)
    have hL_ge1 : 1 ≤ L := by linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
    have hd_le_u : (d : ℝ) ≤ u ^ (1 / t) := by
      have h1 : (d : ℝ) ^ t ≤ u := le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) s)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) t) h1
        (one_div_pos.mpr ht0).le
      rwa [← Real.rpow_mul (Nat.cast_nonneg d), mul_one_div_cancel ht0.ne', Real.rpow_one] at h2
    have hL_le_u : L ≤ u ^ (1 / s) := by
      have h1 : L ^ s ≤ u := le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) t)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) s) h1 (one_div_pos.mpr hs).le
      rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hs.ne', Real.rpow_one] at h2
    set S : ℝ := gevreyHalfTrace d α β p
    have hS_ge1 : 1 ≤ S := one_le_gevreyHalfTrace hα hβ hp
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
    have hlogS_le : Real.log S ≤ C₀ + 2 * C_S' * u ^ (2 / t) := by
      have hlogS1 : Real.log S ≤ Real.log C_S + C_S' * (d : ℝ) * Real.log (2 * (d : ℝ)) := by
        calc Real.log S
            ≤ Real.log (C_S * Real.exp (C_S' * (d : ℝ) * Real.log (2 * (d : ℝ)))) :=
              Real.log_le_log hS_pos (hS_bound d hd)
          _ = Real.log C_S + C_S' * (d : ℝ) * Real.log (2 * (d : ℝ)) := by
              rw [Real.log_mul hC_S.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hlog2d_le : Real.log (2 * (d : ℝ)) ≤ 2 * (d : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ))
        linarith
      have hd2_le : (d : ℝ) * (d : ℝ) ≤ u ^ (2 / t) := by
        calc (d : ℝ) * (d : ℝ) ≤ u ^ (1 / t) * u ^ (1 / t) :=
              mul_le_mul hd_le_u hd_le_u (Nat.cast_nonneg d) (by positivity)
          _ = u ^ (2 / t) := by rw [← Real.rpow_add hu_pos]; congr 1; ring
      have hmul : C_S' * (d : ℝ) * Real.log (2 * (d : ℝ)) ≤ 2 * C_S' * u ^ (2 / t) := by
        calc C_S' * (d : ℝ) * Real.log (2 * (d : ℝ))
            ≤ C_S' * (d : ℝ) * (2 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog2d_le (by positivity)
          _ = 2 * C_S' * ((d : ℝ) * (d : ℝ)) := by ring
          _ ≤ 2 * C_S' * u ^ (2 / t) := mul_le_mul_of_nonneg_left hd2_le (by positivity)
      linarith [le_max_right (0 : ℝ) (Real.log C_S)]
    set R : ℝ := ((2 * Real.log ε⁻¹ + Real.log S) / β) ^ (p / α)
    have hR_le : R ≤ K₁ * u ^ γ := by
      have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
      have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg hS_ge1
      have h1_uγ0 : (1 : ℝ) ≤ u ^ γ₀ := Real.one_le_rpow hu_ge1 hγ₀.le
      have hu1s : u ^ (1 / s) ≤ u ^ γ₀ := Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_left _ _)
      have hu2t : u ^ (2 / t) ≤ u ^ γ₀ := Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_right _ _)
      have hsum_le : 2 * Real.log ε⁻¹ + Real.log S ≤ (2 + C₀ + 2 * C_S') * u ^ γ₀ := by
        have h1 : 2 * Real.log ε⁻¹ ≤ 2 * u ^ γ₀ := by linarith
        have h2 : C₀ ≤ C₀ * u ^ γ₀ := le_mul_of_one_le_right hC₀ h1_uγ0
        have h3 : 2 * C_S' * u ^ (2 / t) ≤ 2 * C_S' * u ^ γ₀ :=
          mul_le_mul_of_nonneg_left hu2t (by positivity)
        linarith
      calc R ≤ (((2 + C₀ + 2 * C_S') * u ^ γ₀) / β) ^ (p / α) :=
            Real.rpow_le_rpow (div_nonneg (add_nonneg (by positivity) hlogS_nn) hβ.le)
              (div_le_div_of_nonneg_right hsum_le hβ.le) (div_pos hp hα).le
        _ = (((2 + C₀ + 2 * C_S') / β) * u ^ γ₀) ^ (p / α) := by rw [mul_div_right_comm]
        _ = A * (u ^ γ₀) ^ (p / α) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le _)
        _ = A * u ^ (γ₀ * (p / α)) := by rw [← Real.rpow_mul hu_pos.le]
        _ ≤ K₁ * u ^ γ :=
            mul_le_mul (le_max_right 1 A)
              (Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_right _ _))
              (by positivity) (by positivity)
    have hd_le_K : (d : ℝ) ≤ K₁ * u ^ γ := by
      calc (d : ℝ) ≤ 1 * u ^ (1 / t) := by linarith
        _ ≤ K₁ * u ^ γ :=
            mul_le_mul hK₁ (Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_left _ _))
              (by positivity) (by positivity)
    have hlog_max : Real.log (2 * max (d : ℝ) R) ≤ (Real.log (2 * K₁) + γ) * Real.log u := by
      have hpos_m : 0 < 2 * max (d : ℝ) R := by
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        linarith [le_max_left (d : ℝ) R]
      calc Real.log (2 * max (d : ℝ) R)
          ≤ Real.log (2 * K₁ * u ^ γ) := by
            apply Real.log_le_log hpos_m
            have hmax_le : max (d : ℝ) R ≤ K₁ * u ^ γ := max_le hd_le_K hR_le
            linarith
        _ = Real.log (2 * K₁) + γ * Real.log u := by
            rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hu_pos γ).ne',
              Real.log_rpow hu_pos]
        _ ≤ (Real.log (2 * K₁) + γ) * Real.log u := by
            have h1 : Real.log (2 * K₁) ≤ Real.log (2 * K₁) * Real.log u :=
              le_mul_of_one_le_right hlog2K₁.le hlogu_ge1
            linarith
    have hnum : Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) ≤
        K₂ * (u ^ (1 / t) * Real.log u) := by
      have hb := hbound d hd ε hε0 hε1
      have hlogm_nn : 0 ≤ Real.log (2 * max (d : ℝ) R) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        linarith [le_max_left (d : ℝ) R]
      calc Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ))
          ≤ C_p * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := hb
        _ ≤ C_p * u ^ (1 / t) * ((Real.log (2 * K₁) + γ) * Real.log u) := by
            apply mul_le_mul _ hlog_max hlogm_nn (by positivity)
            exact mul_le_mul_of_nonneg_left hd_le_u hC_p.le
        _ = K₂ * (u ^ (1 / t) * Real.log u) := by simp only [K₂]; ring
    have hU := hU₀ u ((le_max_right (Real.exp 1) U₀).trans hu_ge)
    rw [Real.dist_eq, sub_zero] at hU
    have hdiv_eq : K₂ * (u ^ (1 / t) * Real.log u) / u =
        K₂ * (Real.log u / u ^ (1 - 1 / t)) := by
      have hmul_u : u ^ (1 / t) * u ^ (1 - 1 / t) = u := by
        rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
      have hpow_pos : 0 < u ^ (1 - 1 / t) := Real.rpow_pos_of_pos hu_pos _
      rw [mul_div_assoc]
      congr 1
      rw [div_eq_div_iff hu_pos.ne' hpow_pos.ne']
      nlinarith [hmul_u]
    calc Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) / u
        ≤ K₂ * (u ^ (1 / t) * Real.log u) / u := div_le_div_of_nonneg_right hnum hu_pos.le
      _ = K₂ * (Real.log u / u ^ (1 - 1 / t)) := hdiv_eq
      _ ≤ |K₂ * (Real.log u / u ^ (1 - 1 / t))| := le_abs_self _
      _ < δ := hU
  cases cri with
  | abs => exact habs
  | nor =>
    exact isExpWeaklyTractableST_of_le
      (fun d hd ε hε0 _ ↦ infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε0) habs

/-! ### Part (v): EXP-`(s, t)`-WT for `0 < s ≤ 1` and `0 < t ≤ 1` -/

private lemma isExpWeaklyTractableST_spectralAvgErr_of_div_lt_s {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (hdiv : p / α < s) :
    IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  have hpa : p < α := (div_lt_one hα).mp (lt_of_lt_of_le hdiv hs1)
  have hαp : 0 < α - p := sub_pos.mpr hpa
  have habs : IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) .abs) s t := by
    obtain ⟨C_p, hC_p, hbound⟩ := log_infoComplexity_avg_abs_le_R_mul_log_d hα hβ hp
    obtain ⟨C_S, hC_S, C₂, hC₂, hS_bound⟩ :=
      exists_const_gevreyHalfTrace_le_exp_log_rpow hα hβ hp hpa
    set C₀ : ℝ := max 0 (Real.log C_S)
    have hC₀ : 0 ≤ C₀ := le_max_left _ _
    set θ : ℝ := p / (α * s)
    have hθ1 : θ < 1 := by
      have h1 : p / α / s < 1 := (div_lt_one hs0).mpr hdiv
      have h2 : p / α / s = θ := by simp only [θ]; rw [div_div]
      linarith
    have hη : 0 < 1 - θ := sub_pos.mpr hθ1
    set c_d : ℝ := 1 + 1 / t
    have hc_d : 0 < c_d := by positivity
    set K₁ : ℝ := C_p * (2 : ℝ) ^ (p / α) * ((2 + C₀) / β) ^ (p / α) * c_d
    set K₂ : ℝ := C_p * (2 : ℝ) ^ (p / α) * (C₂ / β) ^ (p / α) * c_d ^ (α / (α - p))
    have hK₁ : 0 < K₁ := by positivity
    have hK₂ : 0 < K₂ := by positivity
    rw [isExpWeaklyTractableST_iff]
    intro δ hδ
    have hlim : Tendsto (fun u : ℝ ↦
        K₁ * (Real.log u / u ^ (1 - θ)) +
          K₂ * ((Real.log u) ^ (α / (α - p)) / u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ K₁ * (Real.log u / u ^ (1 - θ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 - θ)) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using
            tendsto_log_rpow_div_rpow_zero' (k := 1) (δ := 1 - θ) hη
        simpa using h0.const_mul K₁
      have h2 : Tendsto (fun u : ℝ ↦ K₂ * ((Real.log u) ^ (α / (α - p)) / u)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (α / (α - p)) / u) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using
            tendsto_log_rpow_div_rpow_zero' (k := α / (α - p)) (δ := 1) zero_lt_one
        simpa using h0.const_mul K₂
      simpa using h1.add h2
    obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
    set U : ℝ := max (Real.exp 1) U₀
    have hU_ge_e : Real.exp 1 ≤ U := le_max_left _ _
    have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 1) hU_ge_e
    refine ⟨2 * max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
    set L : ℝ := 1 + Real.log ε⁻¹
    set u : ℝ := L ^ s + (d : ℝ) ^ t
    have hu_ge : U ≤ u := exp_denom_ge_of_sum_ge' hU_pos hs0 ht0 hε0 hε1 hge
    have hu_pos : 0 < u := lt_of_lt_of_le hU_pos hu_ge
    have hlogu_ge1 : 1 ≤ Real.log u := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (hU_ge_e.trans hu_ge)
    have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le zero_lt_one hlogu_ge1
    have hL_ge1 : 1 ≤ L := by linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
    have hL_le_u : L ≤ u ^ (1 / s) := by
      have h1 : L ^ s ≤ u := le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) t)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) s) h1 (one_div_pos.mpr hs0).le
      rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hs0.ne', Real.rpow_one] at h2
    have hlogd : Real.log (d : ℝ) ≤ Real.log u / t := by
      rw [le_div_iff₀ ht0, mul_comm, ← Real.log_rpow (by positivity : (0 : ℝ) < d)]
      exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) t)
        (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) s))
    have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    have hlog2d_le : Real.log (2 * (d : ℝ)) ≤ c_d * Real.log u := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have h1 : Real.log 2 ≤ 1 * Real.log u := by linarith [log_two_le_one']
      have h2 : Real.log (d : ℝ) ≤ (1 / t) * Real.log u := by
        rw [one_div_mul_eq_div]; exact hlogd
      simp only [c_d]; linarith
    set S : ℝ := gevreyHalfTrace d α β p
    have hS_ge1 : 1 ≤ S := one_le_gevreyHalfTrace hα hβ hp
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
    have hlogS_le : Real.log S ≤ C₀ + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
      have h1 : Real.log S ≤ Real.log C_S + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
        calc Real.log S
            ≤ Real.log (C_S * Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)))) :=
              Real.log_le_log hS_pos (hS_bound d hd)
          _ = Real.log C_S + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
              rw [Real.log_mul hC_S.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith [le_max_right (0 : ℝ) (Real.log C_S)]
    set R : ℝ := ((2 * Real.log ε⁻¹ + Real.log S) / β) ^ (p / α)
    have hR_le : R ≤ (2 : ℝ) ^ (p / α) *
        (((2 + C₀) / β) ^ (p / α) * u ^ θ +
          (C₂ / β) ^ (p / α) * (Real.log (2 * (d : ℝ))) ^ (p / (α - p))) := by
      have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
      have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg hS_ge1
      have hinner : (2 * Real.log ε⁻¹ + Real.log S) / β ≤
          ((2 + C₀) / β) * L + (C₂ / β) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
        have hsum : 2 * Real.log ε⁻¹ + Real.log S ≤
            (2 + C₀) * L + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
          have hC₀_L : C₀ ≤ C₀ * L := le_mul_of_one_le_right hC₀ hL_ge1
          linarith
        calc (2 * Real.log ε⁻¹ + Real.log S) / β
            ≤ ((2 + C₀) * L + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) / β :=
              div_le_div_of_nonneg_right hsum hβ.le
          _ = ((2 + C₀) / β) * L + (C₂ / β) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
              ring
      have ha_nn : 0 ≤ ((2 + C₀) / β) * L := by positivity
      have hb_nn : 0 ≤ (C₂ / β) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by positivity
      have hL_pow : L ^ (p / α) ≤ u ^ θ := by
        calc L ^ (p / α) ≤ (u ^ (1 / s)) ^ (p / α) :=
              Real.rpow_le_rpow (by linarith) hL_le_u (div_pos hp hα).le
          _ = u ^ θ := by
              rw [← Real.rpow_mul hu_pos.le]
              congr 1; simp only [θ]; field_simp [hα.ne', hs0.ne']
      have hexp_mul : (α / (α - p)) * (p / α) = p / (α - p) := by
        field_simp [hα.ne', hαp.ne']
      calc R ≤ (((2 + C₀) / β) * L +
              (C₂ / β) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) ^ (p / α) :=
            Real.rpow_le_rpow (div_nonneg (add_nonneg (by positivity) hlogS_nn) hβ.le)
              hinner (div_pos hp hα).le
        _ ≤ (2 : ℝ) ^ (p / α) * ((((2 + C₀) / β) * L) ^ (p / α) +
              ((C₂ / β) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) ^ (p / α)) :=
            add_rpow_le_two_rpow_mul_add ha_nn hb_nn (div_pos hp hα)
        _ = (2 : ℝ) ^ (p / α) * (((2 + C₀) / β) ^ (p / α) * L ^ (p / α) +
              (C₂ / β) ^ (p / α) * (Real.log (2 * (d : ℝ))) ^ (p / (α - p))) := by
            rw [Real.mul_rpow (by positivity) (by linarith),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hlog2d_pos.le, hexp_mul]
        _ ≤ (2 : ℝ) ^ (p / α) * (((2 + C₀) / β) ^ (p / α) * u ^ θ +
              (C₂ / β) ^ (p / α) * (Real.log (2 * (d : ℝ))) ^ (p / (α - p))) := by
            gcongr
    have hlog2d_prod :
        (Real.log (2 * (d : ℝ))) ^ (p / (α - p)) * Real.log (2 * (d : ℝ)) ≤
          c_d ^ (α / (α - p)) * (Real.log u) ^ (α / (α - p)) := by
      have hexp : p / (α - p) + 1 = α / (α - p) := by field_simp [hαp.ne']; ring
      calc (Real.log (2 * (d : ℝ))) ^ (p / (α - p)) * Real.log (2 * (d : ℝ))
          = (Real.log (2 * (d : ℝ))) ^ (p / (α - p)) * (Real.log (2 * (d : ℝ))) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
            rw [← Real.rpow_add hlog2d_pos, hexp]
        _ ≤ (c_d * Real.log u) ^ (α / (α - p)) :=
            Real.rpow_le_rpow hlog2d_pos.le hlog2d_le (div_pos hα hαp).le
        _ = c_d ^ (α / (α - p)) * (Real.log u) ^ (α / (α - p)) :=
            Real.mul_rpow hc_d.le hlogu_pos.le
    have hnum : Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) ≤
        K₁ * (u ^ θ * Real.log u) + K₂ * (Real.log u) ^ (α / (α - p)) := by
      have hb := hbound d hd ε hε0 hε1
      calc Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ))
          ≤ C_p * R * Real.log (2 * (d : ℝ)) := hb
        _ ≤ C_p * ((2 : ℝ) ^ (p / α) *
              (((2 + C₀) / β) ^ (p / α) * u ^ θ +
                (C₂ / β) ^ (p / α) * (Real.log (2 * (d : ℝ))) ^ (p / (α - p)))) *
              Real.log (2 * (d : ℝ)) := by gcongr
        _ = C_p * (2 : ℝ) ^ (p / α) * ((2 + C₀) / β) ^ (p / α) * u ^ θ *
              Real.log (2 * (d : ℝ)) +
            C_p * (2 : ℝ) ^ (p / α) * (C₂ / β) ^ (p / α) *
              ((Real.log (2 * (d : ℝ))) ^ (p / (α - p)) * Real.log (2 * (d : ℝ))) := by ring
        _ ≤ C_p * (2 : ℝ) ^ (p / α) * ((2 + C₀) / β) ^ (p / α) * u ^ θ *
              (c_d * Real.log u) +
            C_p * (2 : ℝ) ^ (p / α) * (C₂ / β) ^ (p / α) *
              (c_d ^ (α / (α - p)) * (Real.log u) ^ (α / (α - p))) := by
            gcongr
        _ = K₁ * (u ^ θ * Real.log u) + K₂ * (Real.log u) ^ (α / (α - p)) := by
            simp only [K₁, K₂]; ring
    have hU := hU₀ u ((le_max_right (Real.exp 1) U₀).trans hu_ge)
    rw [Real.dist_eq, sub_zero] at hU
    have hdiv_eq : (K₁ * (u ^ θ * Real.log u) + K₂ * (Real.log u) ^ (α / (α - p))) / u =
        K₁ * (Real.log u / u ^ (1 - θ)) + K₂ * ((Real.log u) ^ (α / (α - p)) / u) := by
      have hmul_u : u ^ θ * u ^ (1 - θ) = u := by
        rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
      have hpow_pos : 0 < u ^ (1 - θ) := Real.rpow_pos_of_pos hu_pos _
      rw [add_div, mul_div_assoc K₁, mul_div_assoc K₂]
      congr 2
      rw [div_eq_div_iff hu_pos.ne' hpow_pos.ne']
      nlinarith [hmul_u]
    calc Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .abs ε d : ℝ)) / u
        ≤ (K₁ * (u ^ θ * Real.log u) + K₂ * (Real.log u) ^ (α / (α - p))) / u :=
          div_le_div_of_nonneg_right hnum hu_pos.le
      _ = K₁ * (Real.log u / u ^ (1 - θ)) + K₂ * ((Real.log u) ^ (α / (α - p)) / u) := hdiv_eq
      _ ≤ |K₁ * (Real.log u / u ^ (1 - θ)) + K₂ * ((Real.log u) ^ (α / (α - p)) / u)| :=
          le_abs_self _
      _ < δ := hU
  cases cri with
  | abs => exact habs
  | nor =>
    exact isExpWeaklyTractableST_of_le
      (fun d hd ε hε0 _ ↦ infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε0) habs

private lemma not_isExpWeaklyTractableST_spectralAvgErr_of_s_le_div {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (ht1 : t ≤ 1) (hs_le : s ≤ p / α) :
    ¬ IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  intro hwt
  by_cases hap : α ≤ p
  · have halg := isAlgWeaklyTractableST_of_isExpWeaklyTractableST hs0 hwt
    have hlt := (isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one
      hα hβ hp cri hs0 ht0 ht1).mp halg
    linarith
  · push Not at hap
    have hnor : IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) .nor) s t := by
      cases cri with
      | nor => exact hwt
      | abs =>
        exact isExpWeaklyTractableST_of_le
          (fun d hd ε hε0 _ ↦ infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε0) hwt
    obtain ⟨C_S, hC_S, C₂, hC₂, hS_bound⟩ :=
      exists_const_gevreyHalfTrace_le_exp_log_rpow hα hβ hp hap
    have hlim : Tendsto (fun d : ℕ ↦
        (Real.log C_S + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) /
          (d : ℝ) ^ (α / p)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ ↦ Real.log C_S / (d : ℝ) ^ (α / p)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (div_pos hα hp)).comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun d : ℕ ↦
          C₂ * ((Real.log (2 * (d : ℝ))) ^ (α / (α - p)) / (d : ℝ) ^ (α / p))) atTop (𝓝 0) := by
        simpa [mul_zero] using
          (tendsto_log_two_mul_rpow_div_rpow_nat (k := α / (α - p))
            (div_pos hα hp)).const_mul C₂
      have hcomb := h1.add h2
      simp only [add_zero] at hcomb
      exact hcomb.congr fun d ↦ by ring
    obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim β hβ)
    have hαps : (α / p) * s ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hs_le (div_pos hα hp).le
      have h2 : (α / p) * (p / α) = 1 := by field_simp [hα.ne', hp.ne']
      linarith
    set K : ℝ := (1 + 3 * β) ^ s + 1
    have hK : 0 < K := by positivity
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [isExpWeaklyTractableST_iff] at hnor
    obtain ⟨M, hM⟩ := hnor (Real.log 3 / K) (div_pos hlog3 hK)
    set d : ℕ := max (max 1 D₁) ⌈M⌉₊
    have hd1 : 1 ≤ d := le_trans (le_max_left 1 D₁) (le_max_left _ _)
    have hdD₁ : D₁ ≤ d := le_trans (le_max_right 1 D₁) (le_max_left _ _)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge1
    set ε : ℝ := Real.exp (-3 * β * (d : ℝ) ^ (α / p))
    have hε0 : 0 < ε := Real.exp_pos _
    have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < (d : ℝ) ^ (α / p) := Real.rpow_pos_of_pos hd_pos _; nlinarith)
    have hlogε : Real.log ε⁻¹ = 3 * β * (d : ℝ) ^ (α / p) := by
      rw [Real.log_inv, Real.log_exp]; ring
    have hgeM : M ≤ ε⁻¹ + (d : ℝ) := by
      have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      have h2 : (⌈M⌉₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right (max 1 D₁) ⌈M⌉₊
      linarith [inv_pos.mpr hε0]
    have hlt := hM d hd1 ε hε0 hε1 hgeM
    have hlog_e0 : Real.log (spectralAvgErr α β p 0 d) ≤ β * (d : ℝ) ^ (α / p) := by
      have he0_ge1 : 1 ≤ spectralAvgErr α β p 0 d := one_le_spectralAvgErr_zero hd1 hα hβ hp
      have he0_pos : 0 < spectralAvgErr α β p 0 d := lt_of_lt_of_le zero_lt_one he0_ge1
      have he0_le_S : spectralAvgErr α β p 0 d ≤ gevreyHalfTrace d α β p := by
        have hsq : spectralAvgErr α β p 0 d ≤ (spectralAvgErr α β p 0 d) ^ 2 := by nlinarith
        rw [spectralAvgErr_zero_sq hd1 hα hβ hp] at hsq
        exact hsq.trans (gevreyTrace_le_gevreyHalfTrace hα hβ hp)
      have hlog_le1 : Real.log (spectralAvgErr α β p 0 d) ≤
          Real.log C_S + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
        calc Real.log (spectralAvgErr α β p 0 d)
            ≤ Real.log (gevreyHalfTrace d α β p) := Real.log_le_log he0_pos he0_le_S
          _ ≤ Real.log (C_S * Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)))) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_gevreyHalfTrace hα hβ hp))
                (hS_bound d hd1)
          _ = Real.log C_S + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
              rw [Real.log_mul hC_S.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hD_bound := hD₁ d hdD₁
      rw [Real.dist_eq, sub_zero] at hD_bound
      have hdiv_le : (Real.log C_S + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) /
          (d : ℝ) ^ (α / p) ≤ β := (le_abs_self _).trans hD_bound.le
      have hmul_le := (div_le_iff₀ (Real.rpow_pos_of_pos hd_pos (α / p))).mp hdiv_le
      linarith
    set ε' : ℝ := ε * spectralAvgErr α β p 0 d
    have he0_pos : 0 < spectralAvgErr α β p 0 d :=
      lt_of_lt_of_le zero_lt_one (one_le_spectralAvgErr_zero hd1 hα hβ hp)
    have hε'0 : 0 < ε' := mul_pos hε0 he0_pos
    have hlogε'_le : Real.log ε' ≤ -2 * β * (d : ℝ) ^ (α / p) := by
      rw [Real.log_mul hε0.ne' he0_pos.ne', Real.log_exp]
      linarith
    have hε'1 : ε' < 1 := by
      rw [← Real.log_neg_iff hε'0]
      have : 0 < (d : ℝ) ^ (α / p) := Real.rpow_pos_of_pos hd_pos _
      nlinarith
    have hlogε'_inv : 2 * β * (d : ℝ) ^ (α / p) ≤ Real.log ε'⁻¹ := by
      rw [Real.log_inv]; linarith
    set R' : ℝ := (Real.log ε'⁻¹ / β) ^ (p / α)
    have hd_lt_R' : (d : ℝ) < R' := by
      have h1 : (d : ℝ) ^ (α / p) < Real.log ε'⁻¹ / β := by
        rw [lt_div_iff₀ hβ]
        have : 0 < (d : ℝ) ^ (α / p) := Real.rpow_pos_of_pos hd_pos _
        nlinarith
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hd_pos.le _) h1 (div_pos hp hα)
      have hexp : (α / p) * (p / α) = 1 := by field_simp [hα.ne', hp.ne']
      rwa [← Real.rpow_mul hd_pos.le, hexp, Real.rpow_one] at hpow
    have hpow3_le : 3 ^ d ≤ infoComplexity (spectralAvgErr α β p) .nor ε d := by
      have hbox := pow_d_le_lpLatticeCard hd1 hp (Nat.cast_nonneg d)
      rw [div_self hd_pos.ne', Real.one_rpow, Nat.floor_one] at hbox
      have h3 : (2 * 1 + 1) ^ d = 3 ^ d := by norm_num
      rw [h3] at hbox
      calc 3 ^ d ≤ lpLatticeCard d (d : ℝ) p := hbox
        _ ≤ lpLatticeCardLt d R' p := lpLatticeCard_le_lpLatticeCardLt hp hd_lt_R'
        _ = infoComplexity (spectralWorErr α β p) .abs ε' d :=
            (infoComplexity_spectralWorErr_eq_ncard hα hβ hp .abs hε'0 hε'1).symm
        _ ≤ infoComplexity (spectralAvgErr α β p) .nor ε d :=
            infoComplexity_spectralWorErr_le_spectralAvgErr_nor hd1 hα hβ hp hε0
    have hnum_ge : (d : ℝ) * Real.log 3 ≤
        Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ)) := by
      have hcast : ((3 : ℝ) ^ d) ≤ (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ) := by
        exact_mod_cast hpow3_le
      calc (d : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ d) := (Real.log_pow 3 d).symm
        _ ≤ Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ)) :=
            Real.log_le_log (pow_pos (by norm_num) d) (hcast.trans (le_max_right _ _))
    have hden_le : (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t ≤ K * (d : ℝ) := by
      have h1_le_dpow : (1 : ℝ) ≤ (d : ℝ) ^ (α / p) :=
        Real.one_le_rpow hd_ge1 (div_pos hα hp).le
      have hL_le : 1 + Real.log ε⁻¹ ≤ (1 + 3 * β) * (d : ℝ) ^ (α / p) := by
        rw [hlogε]; linarith
      have hL_nn : 0 ≤ 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
      have hLs_le : (1 + Real.log ε⁻¹) ^ s ≤ (1 + 3 * β) ^ s * (d : ℝ) := by
        calc (1 + Real.log ε⁻¹) ^ s
            ≤ ((1 + 3 * β) * (d : ℝ) ^ (α / p)) ^ s := Real.rpow_le_rpow hL_nn hL_le hs0.le
          _ = (1 + 3 * β) ^ s * ((d : ℝ) ^ (α / p)) ^ s :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (1 + 3 * β) ^ s * (d : ℝ) ^ ((α / p) * s) := by rw [← Real.rpow_mul hd_pos.le]
          _ ≤ (1 + 3 * β) ^ s * (d : ℝ) ^ (1 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hd_ge1 hαps
          _ = (1 + 3 * β) ^ s * (d : ℝ) := by rw [Real.rpow_one]
      have hdt_le : (d : ℝ) ^ t ≤ (d : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd_ge1 ht1
      simp only [K]; linarith
    have hden_pos : 0 < (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
      have hL_pos : 0 < 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
      exact add_pos (Real.rpow_pos_of_pos hL_pos s) (Real.rpow_pos_of_pos hd_pos t)
    have hratio_ge : Real.log 3 / K ≤
        Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ)) /
          ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) := by
      calc Real.log 3 / K = ((d : ℝ) * Real.log 3) / (K * (d : ℝ)) := by
            field_simp [hd_pos.ne', hK.ne']
        _ ≤ ((d : ℝ) * Real.log 3) / ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) :=
            div_le_div_of_nonneg_left (mul_nonneg hd_pos.le hlog3.le) hden_pos hden_le
        _ ≤ Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ)) /
              ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) :=
            div_le_div_of_nonneg_right hnum_ge hden_pos.le
    linarith

/-- For `0 < s ≤ 1` and `0 < t ≤ 1`, `spectralAvgErr` is EXP-`(s, t)`-WT if and only if
`p / α < s`. -/
theorem isExpWeaklyTractableST_spectralAvgErr_iff_of_s_le_one {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t ↔ p / α < s := by
  constructor
  · intro hwt
    by_contra hle
    push Not at hle
    exact not_isExpWeaklyTractableST_spectralAvgErr_of_s_le_div hα hβ hp cri hs0 ht0 ht1 hle hwt
  · intro hdiv
    exact isExpWeaklyTractableST_spectralAvgErr_of_div_lt_s hα hβ hp cri hs0 hs1 ht0 hdiv

/-! ### Parts (iii), (vi), and (ii): EXP-WT, `s > 1`, and failure of stronger EXP notions -/

/-- Average-case approximation with Gevrey kernels is EXP-WT if and only if `p < α`. -/
theorem isExpWT_spectralAvgErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsExpWT (infoComplexity (spectralAvgErr α β p) cri) ↔ p < α := by
  rw [isExpWT_iff,
    isExpWeaklyTractableST_spectralAvgErr_iff_of_s_le_one hα hβ hp cri
      zero_lt_one le_rfl zero_lt_one le_rfl,
    div_lt_one hα]

/-- For `1 < s` and `0 < t ≤ 1`, `spectralAvgErr` is EXP-`(s, t)`-WT if and only if `p < α`. -/
theorem isExpWeaklyTractableST_spectralAvgErr_iff_of_one_lt_s {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 1 < s) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t ↔ p < α := by
  constructor
  · intro hwt
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    exact (isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one hα hβ hp cri hs0 ht0 ht1).mp
      (isAlgWeaklyTractableST_of_isExpWeaklyTractableST hs0 hwt)
  · intro hpa
    have h1t : IsExpWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) 1 t :=
      (isExpWeaklyTractableST_spectralAvgErr_iff_of_s_le_one hα hβ hp cri
        zero_lt_one le_rfl ht0 ht1).mpr ((div_lt_one hα).mpr hpa)
    exact isExpWeaklyTractableST_of_mono hs.le le_rfl h1t

/-- Average-case approximation with Gevrey kernels is never EXP-UWT. -/
theorem not_isExpUWT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsExpUWT (infoComplexity (spectralAvgErr α β p) cri) := by
  intro huwt
  rw [isExpUWT_iff] at huwt
  set s : ℝ := min 1 (p / α)
  have hs0 : 0 < s := lt_min zero_lt_one (div_pos hp hα)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hst := huwt s hs0 1 zero_lt_one
  have hlt := (isExpWeaklyTractableST_spectralAvgErr_iff_of_s_le_one hα hβ hp cri
    hs0 hs1 zero_lt_one le_rfl).mp hst
  linarith [min_le_right (1 : ℝ) (p / α)]

/-- Average-case approximation with Gevrey kernels is never EXP-QPT. -/
theorem not_isExpQPT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsExpQPT (infoComplexity (spectralAvgErr α β p) cri) :=
  fun h ↦ not_isExpUWT_spectralAvgErr hα hβ hp cri (isExpUWT_of_isExpQPT h)

/-- Average-case approximation with Gevrey kernels is never EXP-PT. -/
theorem not_isExpPT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsExpPT (infoComplexity (spectralAvgErr α β p) cri) :=
  fun h ↦ not_isExpQPT_spectralAvgErr hα hβ hp cri (isExpQPT_of_isExpPT h)

/-- Average-case approximation with Gevrey kernels is never EXP-SPT. -/
theorem not_isExpSPT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsExpSPT (infoComplexity (spectralAvgErr α β p) cri) :=
  fun h ↦ not_isExpPT_spectralAvgErr hα hβ hp cri (isExpPT_of_isExpSPT h)

end Papers.arxiv_2412_14791
