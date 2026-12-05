module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Solutions to a Romanoff type
   problem", arXiv:2403.12874, https://arxiv.org/abs/2403.12874, DOI:
   https://doi.org/10.4064/aa240319-3-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12874.PrimorialBlocks

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Tactic

/-!
# Upper Bound on the Romanoff Sumset and Optimality of Theorem 1

Formalization of the upper bound $\mathcal{S}(x) \ll x / \log\log\log x$ on the primorial-block
construction, Theorem 2, and the post-Theorem 2 $x^{1 - \varepsilon}$ corollary
from Sections 1 and 3 of Yuchen Ding, *Solutions to a Romanoff type problem* (`arXiv:2403.12874`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2403_12874.part_I_mertens_bound`: Möbius sieve and Mertens upper bound on
  integers in $[1, x]$ coprime to the primorial $d_s = p_1 \cdots p_s$ for $s \ge 2$.
* `Papers.arxiv_2403_12874.countingFn_sumset_romanoffSet_upper_bound`: upper bound
  $\mathcal{S}(x) \ll x / \log\log\log x$ on `Papers.arxiv_2403_12874.romanoffSet m` for every
  $m \ge 2$ via the three-part decomposition (`\label{eq5}`–`\label{eq8}`).
* `Papers.arxiv_2403_12874.theorem_2`: Theorem 2 establishing existence of a subset
  $B \subseteq \mathbb{N}$ satisfying the $c$-condition with
  $\mathcal{B}(x) \gg x \exp(-(2/m)(\log x)^{1/m}\log\log x)$ and
  $\mathcal{S}(x) \ll x / \log\log\log x$.
* `Papers.arxiv_2403_12874.theorem_2_rpow_corollary`,
  `Papers.arxiv_2403_12874.theorem_2_two_witness`: post-Theorem 2 $x^{1 - \varepsilon}$
  lower-bound corollary and concrete witness at $m = 2$.

## Source correspondence

`main.tex` (`arXiv:2403.12874`, Section 1 & Section 3):
* `\label{eq5}` (Part I Möbius sieve and Mertens bound):
  `Papers.arxiv_2403_12874.part_I_mertens_bound`.
* `\label{eq5}`–`\label{eq8}` (Three-part upper bound $\mathcal{S}(x) \ll x / \log\log\log x$):
  `Papers.arxiv_2403_12874.countingFn_sumset_romanoffSet_upper_bound`.
* `\label{th2}` (Theorem 2): `Papers.arxiv_2403_12874.theorem_2`,
  `Papers.arxiv_2403_12874.theorem_2_two_witness`.
* Section 1 lines 146–151 ($x^{1 - \varepsilon}$ corollary):
  `Papers.arxiv_2403_12874.theorem_2_rpow_corollary`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12874

open Filter Finset
open scoped Asymptotics ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Part I: Möbius sieve and Mertens bound -/

private noncomputable def invArith : ArithmeticFunction ℝ :=
  ⟨fun k ↦ (k : ℝ)⁻¹, by simp⟩

private lemma isMultiplicative_invArith : invArith.IsMultiplicative := by
  refine ⟨by simp [invArith], fun {x y} _ ↦ ?_⟩
  simp [invArith, mul_comm]

private lemma indicator_coprime_eq_sum_divisors {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) :
    (if Nat.Coprime n d then (1 : ℝ) else 0) =
      ∑ k ∈ d.divisors, if k ∣ n then (μ k : ℝ) else 0 := by
  set g := Nat.gcd n d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hmz := congrArg (fun f : ArithmeticFunction ℤ ↦ f g)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
  have hmzR : (∑ k ∈ g.divisors, (μ k : ℝ)) = if g = 1 then (1 : ℝ) else 0 := by
    have hcast : ((∑ k ∈ g.divisors, μ k : ℤ) : ℝ) =
        ((if g = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hmz
    simpa only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero]
      using hcast
  have hdiv_eq : d.divisors.filter (· ∣ n) = g.divisors := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, g]
    exact ⟨fun ⟨⟨hkd, _⟩, hkn⟩ ↦ ⟨Nat.dvd_gcd hkn hkd, hg_pos.ne'⟩,
      fun ⟨hkg, _⟩ ↦ ⟨⟨hkg.trans (Nat.gcd_dvd_right n d), hd.ne'⟩,
        hkg.trans (Nat.gcd_dvd_left n d)⟩⟩
  rw [← Finset.sum_filter, hdiv_eq, hmzR]

private lemma card_dvd_Icc_one (k M : ℕ) (hk : 0 < k) :
    ((Finset.Icc 1 M).filter (fun n ↦ k ∣ n)).card = M / k := by
  have himg : ((Finset.Icc 1 M).filter (fun n ↦ k ∣ n)) =
      (Finset.Icc 1 (M / k)).image (fun m ↦ k * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnM⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hk).mpr (by linarith)⟩, rfl⟩
      by_contra hm0
      have hm : m = 0 := by omega
      subst hm; omega
    · rintro ⟨m, ⟨hm1, hmM⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hk.ne' (by omega)),
        (mul_comm k m).trans_le ((Nat.le_div_iff_mul_le hk).mp hmM)⟩, dvd_mul_right k m⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hk.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma abs_floor_div_sub_div_le_one {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    |((⌊x⌋₊ / k : ℕ) : ℝ) - x / (k : ℝ)| ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle : ((⌊x⌋₊ / k : ℕ) : ℝ) ≤ x / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ k :
      ((⌊x⌋₊ / k : ℕ) : ℝ) * (k : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx)
  have hgt : x / (k : ℝ) - 1 ≤ ((⌊x⌋₊ / k : ℕ) : ℝ) := by
    have hmod : ⌊x⌋₊ + 1 ≤ k * (⌊x⌋₊ / k) + k := by
      have := Nat.div_add_mod ⌊x⌋₊ k
      have := Nat.mod_lt ⌊x⌋₊ hk
      omega
    have hreal : (⌊x⌋₊ : ℝ) + 1 ≤ (k : ℝ) * (((⌊x⌋₊ / k : ℕ) : ℝ) + 1) := by
      have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((k * (⌊x⌋₊ / k) + k : ℕ) : ℝ) := by exact_mod_cast hmod
      push_cast at h1; linarith
    linarith [(div_lt_iff₀' hk_pos).mpr ((Nat.lt_floor_add_one x).trans_le hreal)]
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Part I Mertens and Möbius sieve bound** (`\label{eq5}` in `arXiv:2403.12874`):
there exists $C_1 > 0$ such that for all $s \ge 2$ and $x \ge 0$, the count of integers in
$[1, x]$ coprime to $d_s = p_1 \cdots p_s$ is at most $C_1 x / \log s + 2^s$. -/
theorem part_I_mertens_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (s : ℕ), 2 ≤ s → ∀ {x : ℝ}, 0 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n (oneIdxPrimorial s))).card : ℝ) ≤
        C₁ * (x / Real.log (s : ℝ)) + (2 : ℝ) ^ s := by
  obtain ⟨C_M, hCM_pos, hCM⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.exp (-Real.eulerMascheroniConstant) + C_M / Real.log 2, by positivity, ?_⟩
  intro s hs2 x hx0
  set d := oneIdxPrimorial s
  have hd_pos : 0 < d := oneIdxPrimorial_pos s
  have hs1 : 1 ≤ s := by omega
  have hs_le_p : s ≤ oneIdxPrime s := (Nat.le_succ s).trans (add_one_le_oneIdxPrime hs1)
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hlogp_pos : 0 < Real.log (oneIdxPrime s : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 2 ≤ s).trans hs_le_p)
  have hlogs_le_p : Real.log (s : ℝ) ≤ Real.log (oneIdxPrime s : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hs_le_p)
  have hCM_p := hCM (oneIdxPrime s : ℝ) (by exact_mod_cast (by omega : 2 ≤ s).trans hs_le_p)
  rw [Nat.floor_natCast] at hCM_p
  have hIcc_eq : (Finset.Icc 1 (oneIdxPrime s)).filter Nat.Prime = d.primeFactors := by
    rw [primeFactors_oneIdxPrimorial hs1]; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2.one_le, h1⟩, h2⟩⟩
  rw [hIcc_eq] at hCM_p
  have hprod_le : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) ≤
      (Real.exp (-Real.eulerMascheroniConstant) + C_M / Real.log 2) / Real.log (s : ℝ) := by
    have hlog2_le_p : Real.log 2 ≤ Real.log (oneIdxPrime s : ℝ) :=
      (Real.log_le_log zero_lt_two (by exact_mod_cast hs2)).trans hlogs_le_p
    have hmul_le : (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * Real.log (oneIdxPrime s : ℝ) ≤
        Real.exp (-Real.eulerMascheroniConstant) + C_M / Real.log 2 := by
      linarith [(abs_le.mp hCM_p).2, div_le_div_of_nonneg_left hCM_pos.le hlog2_pos hlog2_le_p]
    exact ((le_div_iff₀ hlogp_pos).mpr hmul_le).trans
      (div_le_div_of_nonneg_left (by positivity) hlogs_pos hlogs_le_p)
  have hsum_coprime :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n d)).card : ℝ) =
        x * (∑ k ∈ d.divisors, (μ k : ℝ) * invArith k) +
          ∑ k ∈ d.divisors, (μ k : ℝ) *
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ k ∣ n)).card - x / (k : ℝ)) := by
    have hcard_sum : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n d)).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n d then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hswap : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n d then (1 : ℝ) else 0) =
        ∑ k ∈ d.divisors, (μ k : ℝ) *
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ k ∣ n)).card : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.Coprime n d then (1 : ℝ) else 0)
          = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ k ∈ d.divisors, if k ∣ n then (μ k : ℝ) else 0 :=
              Finset.sum_congr rfl fun n hn ↦
                indicator_coprime_eq_sum_divisors hd_pos (Finset.mem_Icc.mp hn).1
        _ = ∑ k ∈ d.divisors, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if k ∣ n then (μ k : ℝ) else 0 :=
              Finset.sum_comm
        _ = ∑ k ∈ d.divisors, (μ k : ℝ) *
              (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ k ∣ n)).card : ℝ) :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard_sum, hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [invArith, ArithmeticFunction.coe_mk, div_eq_mul_inv]; ring
  have hmain_eq : ∑ k ∈ d.divisors, (μ k : ℝ) * invArith k =
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← isMultiplicative_invArith.prodPrimeFactors_one_sub invArith (oneIdxPrimorial_ne_zero s)]
    exact Finset.prod_congr rfl fun p _ ↦ by simp [invArith, one_div]
  have herr_le : ∑ k ∈ d.divisors, (μ k : ℝ) *
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ k ∣ n)).card - x / (k : ℝ)) ≤ (2 : ℝ) ^ s := by
    calc ∑ k ∈ d.divisors, (μ k : ℝ) *
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ k ∣ n)).card - x / (k : ℝ))
        ≤ ∑ _k ∈ d.divisors, (1 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
          rw [card_dvd_Icc_one k ⌊x⌋₊ hk_pos]
          have hmu : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have herr := abs_floor_div_sub_div_le_one hx0 hk_pos
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            exact (mul_le_mul hmu herr (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      _ = (2 : ℝ) ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_divisors_oneIdxPrimorial s]; norm_num
  have hmain_le : x * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) ≤
      (Real.exp (-Real.eulerMascheroniConstant) + C_M / Real.log 2) * (x / Real.log (s : ℝ)) :=
    (mul_le_mul_of_nonneg_left hprod_le hx0).trans_eq (by ring)
  rw [hsum_coprime, hmain_eq]
  linarith

/-! ### Three-part decomposition and upper bound on $\mathcal{S}(x)$ -/

private lemma log_le_sqrt_of_le {y : ℝ} (hy : 256 ≤ y) : Real.log y ≤ Real.sqrt y := by
  have hy_pos : 0 < y := by linarith
  have hq_ge4 : (4 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
    have h256 : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := h256
      _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hy (by norm_num)
  have hlog_q : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / 4))]
  have hlog_eq : Real.log y = 4 * Real.log (y ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow hy_pos]; ring
  have hsqrt_eq : Real.sqrt y = y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy_pos]; norm_num
  rw [hlog_eq, hsqrt_eq]
  calc 4 * Real.log (y ^ (1 / 4 : ℝ)) ≤ 4 * y ^ (1 / 4 : ℝ) := by gcongr
    _ ≤ y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by gcongr

private lemma eventually_primeCounting_floor_le :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * (x / Real.log x) := by
  have hnz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  have htend1 : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp
      ArithmeticFunction.primeCounting_floor_isEquivalent_div_log
  filter_upwards [htend1.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_gt_atTop (2 : ℝ)] with x hx_hi hx2
  exact (div_le_iff₀ (div_pos (by linarith) (Real.log_pos (by linarith)))).mp hx_hi

private lemma coprime_add_primorial_of_gt {m s ℓ j p b : ℕ}
    (hs1 : 1 ≤ s) (hsj : s ≤ j) (hjℓ : j ≤ ℓ)
    (hp_pr : p.Prime) (hp_gt : oneIdxPrime ℓ < p) (hb : b ∈ romanoffBlock m j) :
    Nat.Coprime (p + b) (oneIdxPrimorial s) := by
  by_contra hnot
  obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mp hnot)
  have hq_mem : q ∈ (oneIdxPrimorial s).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq_pr, hq_gcd.trans (Nat.gcd_dvd_right _ _), oneIdxPrimorial_ne_zero s⟩
  rw [primeFactors_oneIdxPrimorial hs1, Nat.mem_primesLE] at hq_mem
  have hq_lt_p : q < p :=
    (hq_mem.1.trans (oneIdxPrime_mono hs1 (hsj.trans hjℓ))).trans_lt hp_gt
  have hq_b : q ∣ b := (hq_gcd.trans (Nat.gcd_dvd_right _ _)).trans
    ((oneIdxPrimorial_dvd_of_le hsj).trans (mem_romanoffBlock_iff.mp hb).1)
  have hq_p : q ∣ p := (Nat.dvd_add_left hq_b).mp (hq_gcd.trans (Nat.gcd_dvd_left _ _))
  have hq_eq : q = p := ((Nat.dvd_prime hp_pr).mp hq_p).resolve_left hq_pr.ne_one
  omega

private lemma romanoffBlock_ncard_le_of_le {m j₀ j k : ℕ}
    (hmono : ∀ t : ℕ, j₀ ≤ t → (romanoffBlock m t).ncard < (romanoffBlock m (t + 1)).ncard)
    (hj₀ : j₀ ≤ j) (hjk : j ≤ k) :
    (romanoffBlock m j).ncard ≤ (romanoffBlock m k).ncard := by
  induction hjk with
  | refl => exact le_rfl
  | @step t ht ih => exact ih.trans (hmono t (hj₀.trans ht)).le

private lemma card_filter_Icc_one_prime_eq (N : ℕ) :
    ((Finset.Icc 1 N).filter Nat.Prime).card = Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, hpN⟩, hpr⟩ ↦ ⟨Nat.lt_succ_iff.mpr hpN, hpr⟩,
    fun ⟨hpN, hpr⟩ ↦ ⟨⟨hpr.one_le, Nat.lt_succ_iff.mp hpN⟩, hpr⟩⟩

private lemma sumset_romanoffSet_decomp {m ℓ s j₀ : ℕ} {x : ℝ}
    (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ) (hx_lt : x < Real.exp (((ℓ + 1 : ℕ) : ℝ) ^ m)) (hj₀ : j₀ ≤ s)
    (hmono : ∀ t : ℕ, j₀ ≤ t → (romanoffBlock m t).ncard < (romanoffBlock m (t + 1)).ncard) :
    (countingFn (sumset (romanoffSet m)) x : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n (oneIdxPrimorial s))).card : ℝ) +
      (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
        (countingFn (romanoffBlock m ℓ) x : ℝ)) +
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.exp ((s : ℝ) ^ m) := by
  classical
  let S₁ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n (oneIdxPrimorial s))
  let P_II := (Finset.Icc 1 (oneIdxPrime ℓ)).filter Nat.Prime
  let B_II := (Finset.Icc 1 ⌊x⌋₊).filter (fun b ↦ ∃ j ∈ Finset.Icc s ℓ, b ∈ romanoffBlock m j)
  let S₂ := (P_II ×ˢ B_II).image (fun pb ↦ pb.1 + pb.2)
  let P_III := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let B_III := Finset.Icc 1 ⌊Real.exp ((s : ℝ) ^ m)⌋₊
  let S₃ := (P_III ×ˢ B_III).image (fun pb ↦ pb.1 + pb.2)
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ sumset (romanoffSet m)) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnS⟩
    have hn_le_x : (n : ℝ) ≤ x := (mem_Icc_one_floor_iff.mp hnI).2
    rw [mem_sumset_iff] at hnS
    rcases hnS with ⟨p, b, hp_pr, hb_set, rfl⟩
    rcases mem_romanoffSet_iff.mp hb_set with ⟨j, _, hjb⟩
    have hb1 : 1 ≤ b := one_le_of_mem_romanoffBlock hjb
    have hjℓ : j ≤ ℓ := by
      by_contra hj_gt
      have hpow : (((ℓ + 1 : ℕ) : ℝ) ^ m) ≤ (j : ℝ) ^ m := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.lt_of_not_ge hj_gt) m
      have h1 := (Real.exp_le_exp.mpr hpow).trans (mem_romanoffBlock_iff.mp hjb).2.1
      have h2 : (b : ℝ) ≤ (p + b : ℕ) := by exact_mod_cast Nat.le_add_left b p
      linarith
    by_cases hjs : s ≤ j
    · by_cases hpℓ : oneIdxPrime ℓ < p
      · exact Finset.mem_union_left S₃ (Finset.mem_union_left S₂ (Finset.mem_filter.mpr
          ⟨hnI, coprime_add_primorial_of_gt hs1 hjs hjℓ hp_pr hpℓ hjb⟩))
      · have hp_mem : p ∈ P_II := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, le_of_not_gt hpℓ⟩, hp_pr⟩
        have hb_mem : b ∈ B_II := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hb1, (Nat.le_add_left b p).trans (Finset.mem_Icc.mp hnI).2⟩,
            j, Finset.mem_Icc.mpr ⟨hjs, hjℓ⟩, hjb⟩
        exact Finset.mem_union_left S₃ (Finset.mem_union_right S₁
          (Finset.mem_image.mpr ⟨(p, b), Finset.mem_product.mpr ⟨hp_mem, hb_mem⟩, rfl⟩))
    · have hpow : (((j + 1 : ℕ) : ℝ) ^ m) ≤ (s : ℝ) ^ m := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.lt_of_not_ge hjs) m
      have hb_lt : (b : ℝ) < Real.exp ((s : ℝ) ^ m) :=
        (mem_romanoffBlock_iff.mp hjb).2.2.trans_le (Real.exp_le_exp.mpr hpow)
      have hp_mem : p ∈ P_III := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, (Nat.le_add_right p b).trans (Finset.mem_Icc.mp hnI).2⟩,
          hp_pr⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, b), Finset.mem_product.mpr
        ⟨hp_mem, Finset.mem_Icc.mpr ⟨hb1, Nat.le_floor hb_lt.le⟩⟩, rfl⟩)
  have hcard_union : countingFn (sumset (romanoffSet m)) x ≤ S₁.card + S₂.card + S₃.card := by
    rw [countingFn_def]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hBII_card : B_II.card ≤
      ℓ * (romanoffBlock m (ℓ - 1)).ncard + countingFn (romanoffBlock m ℓ) x := by
    have hBII_sub : B_II ⊆
        ((Finset.Icc s (ℓ - 1)).biUnion fun j ↦ (romanoffBlock_finite m j).toFinset) ∪
          (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ romanoffBlock m ℓ) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbI, j, hj_mem, hjb⟩
      rw [Finset.mem_Icc] at hj_mem
      by_cases hj_eq : j = ℓ
      · subst hj_eq; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbI, hjb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_Icc.mpr ⟨hj_mem.1, by omega⟩,
            (romanoffBlock_finite m j).mem_toFinset.mpr hjb⟩)
    have hsum_le : ∑ j ∈ Finset.Icc s (ℓ - 1), ((romanoffBlock_finite m j).toFinset).card ≤
        ℓ * (romanoffBlock m (ℓ - 1)).ncard := by
      calc ∑ j ∈ Finset.Icc s (ℓ - 1), ((romanoffBlock_finite m j).toFinset).card
          = ∑ j ∈ Finset.Icc s (ℓ - 1), (romanoffBlock m j).ncard := Finset.sum_congr rfl fun j _ ↦
              (Set.ncard_eq_toFinset_card _ (romanoffBlock_finite m j)).symm
        _ ≤ ∑ _j ∈ Finset.Icc s (ℓ - 1), (romanoffBlock m (ℓ - 1)).ncard :=
              Finset.sum_le_sum fun j hj ↦
                romanoffBlock_ncard_le_of_le hmono (hj₀.trans (Finset.mem_Icc.mp hj).1)
                  (Finset.mem_Icc.mp hj).2
        _ = (Finset.Icc s (ℓ - 1)).card * (romanoffBlock m (ℓ - 1)).ncard := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ℓ * (romanoffBlock m (ℓ - 1)).ncard :=
              Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
    have hcnt : ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ romanoffBlock m ℓ)).card =
        countingFn (romanoffBlock m ℓ) x := (countingFn_def (romanoffBlock m ℓ) x).symm
    calc B_II.card
        ≤ (((Finset.Icc s (ℓ - 1)).biUnion fun j ↦ (romanoffBlock_finite m j).toFinset) ∪
              (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ romanoffBlock m ℓ)).card :=
            Finset.card_le_card hBII_sub
      _ ≤ (∑ j ∈ Finset.Icc s (ℓ - 1), ((romanoffBlock_finite m j).toFinset).card) +
            countingFn (romanoffBlock m ℓ) x := by
            rw [← hcnt]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _)
      _ ≤ ℓ * (romanoffBlock m (ℓ - 1)).ncard + countingFn (romanoffBlock m ℓ) x :=
            Nat.add_le_add_right hsum_le _
  have hS₂_card : S₂.card ≤
      ℓ * (ℓ * (romanoffBlock m (ℓ - 1)).ncard + countingFn (romanoffBlock m ℓ) x) :=
    (Finset.card_image_le.trans (Finset.card_product _ _).le).trans (by
      rw [card_filter_Icc_one_prime_eq, primeCounting_oneIdxPrime (hs1.trans hsℓ)]
      exact Nat.mul_le_mul_left _ hBII_card)
  have hS₃_card : (S₃.card : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.exp ((s : ℝ) ^ m) := by
    have hnat : S₃.card ≤ Nat.primeCounting ⌊x⌋₊ * ⌊Real.exp ((s : ℝ) ^ m)⌋₊ := by
      calc S₃.card ≤ (P_III ×ˢ B_III).card := Finset.card_image_le
        _ = Nat.primeCounting ⌊x⌋₊ * ⌊Real.exp ((s : ℝ) ^ m)⌋₊ := by
            rw [Finset.card_product, card_filter_Icc_one_prime_eq, Nat.card_Icc, Nat.add_sub_cancel]
    exact (by exact_mod_cast hnat : (S₃.card : ℝ) ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) * (⌊Real.exp ((s : ℝ) ^ m)⌋₊ : ℝ)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _))
  have h12 : (countingFn (sumset (romanoffSet m)) x : ℝ) ≤
      (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by exact_mod_cast hcard_union
  have h2' : (S₂.card : ℝ) ≤ (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
      (countingFn (romanoffBlock m ℓ) x : ℝ)) := by exact_mod_cast hS₂_card
  linarith

private lemma upperBound_part_I {m s : ℕ} (hm : 2 ≤ m) {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hmert : ∀ {x : ℝ}, 0 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n (oneIdxPrimorial s))).card : ℝ) ≤
        C₁ * (x / Real.log (s : ℝ)) + (2 : ℝ) ^ s)
    {x : ℝ} (hx_ge256 : 256 ≤ x) (hlogx_ge256 : 256 ≤ Real.log x)
    (hll1 : 1 ≤ Real.log (Real.log x)) (hlll_pos : 0 < Real.log (Real.log (Real.log x)))
    (hlll_log2 : 4 * (m : ℝ) * Real.log 2 ≤ Real.log (Real.log (Real.log x)))
    (hs_lo : (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ))) ≤ (s : ℝ))
    (hs_hi : (s : ℝ) ≤ (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ)))) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n (oneIdxPrimorial s))).card : ℝ) ≤
      (4 * (m : ℝ) * C₁ + 1) * (x / Real.log (Real.log (Real.log x))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  let v := (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ)))
  have hlogs_ge : (1 / (4 * (m : ℝ))) * Real.log (Real.log (Real.log x)) ≤ Real.log (s : ℝ) := by
    have hlog_v : Real.log ((1 / 2 : ℝ) * v) ≤ Real.log (s : ℝ) :=
      Real.log_le_log (by positivity) hs_lo
    have hlog_eq : Real.log ((1 / 2 : ℝ) * v) =
        (1 / (2 * (m : ℝ))) * Real.log (Real.log (Real.log x)) - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hll_pos _).ne',
        Real.log_rpow hll_pos, one_div, Real.log_inv]; ring
    have hlog2_le : Real.log 2 ≤ (1 / (4 * (m : ℝ))) * Real.log (Real.log (Real.log x)) := by
      calc Real.log 2 = (1 / (4 * (m : ℝ))) * (4 * (m : ℝ) * Real.log 2) := by
            field_simp [hm_pos.ne']
        _ ≤ (1 / (4 * (m : ℝ))) * Real.log (Real.log (Real.log x)) :=
            mul_le_mul_of_nonneg_left hlll_log2 (by positivity)
    have hhalf : (1 / (2 * (m : ℝ))) * Real.log (Real.log (Real.log x)) -
        (1 / (4 * (m : ℝ))) * Real.log (Real.log (Real.log x)) =
        (1 / (4 * (m : ℝ))) * Real.log (Real.log (Real.log x)) := by field_simp [hm_pos.ne']; ring
    linarith
  have hterm1 : C₁ * (x / Real.log (s : ℝ)) ≤
      4 * (m : ℝ) * C₁ * (x / Real.log (Real.log (Real.log x))) := by
    calc C₁ * (x / Real.log (s : ℝ))
        ≤ C₁ * (x / ((1 / (4 * (m : ℝ))) * Real.log (Real.log (Real.log x)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx0 (by positivity) hlogs_ge)
            hC₁_pos.le
      _ = 4 * (m : ℝ) * C₁ * (x / Real.log (Real.log (Real.log x))) := by field_simp [hm_pos.ne']
  have hpow2_le : (2 : ℝ) ^ s ≤ Real.sqrt x := by
    have hv_le_ll : v ≤ Real.log (Real.log x) := by
      have hexp1 : 1 / (2 * (m : ℝ)) ≤ (1 : ℝ) := by rw [div_le_one (by positivity)]; linarith
      exact (Real.rpow_le_rpow_of_exponent_le hll1 hexp1).trans_eq (Real.rpow_one _)
    have hll_le_half : Real.log (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x := by
      have h2 : 2 ≤ Real.sqrt (Real.log x) :=
        (show (2 : ℝ) = Real.sqrt 4 by norm_num) ▸ Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
        Real.mul_self_sqrt hlogx_pos.le
      nlinarith [log_le_sqrt_of_le hlogx_ge256]
    have hlog2_le1 : Real.log 2 ≤ 1 := ((Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])).le
    have hlog_pow : Real.log ((2 : ℝ) ^ s) ≤ Real.log (Real.sqrt x) := by
      rw [Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
      calc (s : ℝ) * Real.log 2 ≤ (s : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg s)
        _ ≤ (1 / 2 : ℝ) * Real.log x := by
            rw [mul_one]; exact hs_hi.trans (hv_le_ll.trans hll_le_half)
    exact (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hx_pos)).mp hlog_pow
  have hlog_sqrt_x : Real.log (Real.log (Real.log x)) ≤ Real.sqrt x := by
    have h1 : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
      linarith [Real.log_le_sub_one_of_pos hll_pos]
    have h2 : Real.log (Real.log x) ≤ Real.log x := by
      linarith [Real.log_le_sub_one_of_pos hlogx_pos]
    exact (h1.trans h2).trans (log_le_sqrt_of_le hx_ge256)
  have hsqrt_le : Real.sqrt x ≤ x / Real.log (Real.log (Real.log x)) := by
    rw [le_div_iff₀ hlll_pos]
    calc Real.sqrt x * Real.log (Real.log (Real.log x))
        ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hlog_sqrt_x (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx0
  linarith [hmert hx0]

private lemma upperBound_part_II {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ3 : 3 ≤ ℓ) {x : ℝ}
    (hx0 : 0 ≤ x) (hlogx_pos : 0 < Real.log x)
    (hll4m : 4 * (m : ℝ) ≤ Real.log (Real.log x))
    (hll_pos : 0 < Real.log (Real.log x)) (hlll_pos : 0 < Real.log (Real.log (Real.log x)))
    (hu_big : 3 * (m : ℝ) ≤ (Real.log x) ^ (1 / (m : ℝ)))
    (hℓ_le : (ℓ : ℝ) ≤ (Real.log x) ^ (1 / (m : ℝ)))
    (hexp_ℓ_le : Real.exp ((ℓ : ℝ) ^ m) ≤ x)
    (hd_pred_gt : Real.exp ((1 / (2 * (m : ℝ))) * (Real.log x) ^ (1 / (m : ℝ)) *
      Real.log (Real.log x)) < (oneIdxPrimorial (ℓ - 1) : ℝ)) :
    (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
        (countingFn (romanoffBlock m ℓ) x : ℝ)) ≤
      x / Real.log (Real.log (Real.log x)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let u := (Real.log x) ^ (1 / (m : ℝ))
  have hd_pred_pos : (0 : ℝ) < (oneIdxPrimorial (ℓ - 1) : ℝ) := by
    exact_mod_cast oneIdxPrimorial_pos (ℓ - 1)
  have hncard_le : ((romanoffBlock m (ℓ - 1)).ncard : ℝ) ≤
      x / (oneIdxPrimorial (ℓ - 1) : ℝ) := by
    have h1 := romanoffBlock_ncard_le_exp_div m (ℓ - 1)
    rw [show (ℓ - 1) + 1 = ℓ by omega] at h1
    exact h1.trans (div_le_div_of_nonneg_right hexp_ℓ_le hd_pred_pos.le)
  have hcnt_le : (countingFn (romanoffBlock m ℓ) x : ℝ) ≤
      x / (oneIdxPrimorial (ℓ - 1) : ℝ) :=
    (countingFn_romanoffBlock_le m ℓ hx0).trans (div_le_div_of_nonneg_left hx0 hd_pred_pos
      (by exact_mod_cast oneIdxPrimorial_le_of_le (Nat.sub_le ℓ 1)))
  have hinside_le : (ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
        (countingFn (romanoffBlock m ℓ) x : ℝ) ≤
      2 * (ℓ : ℝ) * (x / (oneIdxPrimorial (ℓ - 1) : ℝ)) := by
    have h_single : x / (oneIdxPrimorial (ℓ - 1) : ℝ) ≤
        (ℓ : ℝ) * (x / (oneIdxPrimorial (ℓ - 1) : ℝ)) :=
      le_mul_of_one_le_left (div_nonneg hx0 hd_pred_pos.le) (by exact_mod_cast (by omega : 1 ≤ ℓ))
    linarith [mul_le_mul_of_nonneg_left hncard_le (by positivity : 0 ≤ (ℓ : ℝ))]
  have hprod_le : (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
        (countingFn (romanoffBlock m ℓ) x : ℝ)) ≤
      2 * u ^ 2 * x / (oneIdxPrimorial (ℓ - 1) : ℝ) := by
    calc (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
            (countingFn (romanoffBlock m ℓ) x : ℝ))
        ≤ (ℓ : ℝ) * (2 * (ℓ : ℝ) * (x / (oneIdxPrimorial (ℓ - 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hinside_le (by positivity)
      _ ≤ u * (2 * u * (x / (oneIdxPrimorial (ℓ - 1) : ℝ))) := by
          have hℓ_nn : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
          have hu_nn : 0 ≤ u := by positivity
          gcongr
      _ = 2 * u ^ 2 * x / (oneIdxPrimorial (ℓ - 1) : ℝ) := by ring
  have hd_inv_le : (oneIdxPrimorial (ℓ - 1) : ℝ)⁻¹ ≤
      Real.exp (-(1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) := by
    rw [show -(1 / (2 * (m : ℝ))) * u * Real.log (Real.log x) =
        -((1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) by ring, Real.exp_neg]
    exact ((inv_lt_inv₀ hd_pred_pos (Real.exp_pos _)).mpr hd_pred_gt).le
  have hlll_le_mu : Real.log (Real.log (Real.log x)) ≤ (m : ℝ) * u := by
    have hum : Real.log x = u ^ m := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le, one_div_mul_cancel hm_pos.ne',
        Real.rpow_one]
    calc Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
          linarith [Real.log_le_sub_one_of_pos hll_pos]
      _ = (m : ℝ) * Real.log u := by rw [hum, Real.log_pow]
      _ ≤ (m : ℝ) * u := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogx_pos (1 / (m : ℝ)))])
          hm_pos.le
  have hpoly_le_exp : 2 * u ^ 2 * Real.log (Real.log (Real.log x)) ≤
      Real.exp ((1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) := by
    have hexp_fac : (2 / 3 : ℝ) * u ^ 4 ≤ Real.exp (2 * u) := by
      have hfac := Real.pow_div_factorial_le_exp (2 * u) (by positivity) 4
      rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num] at hfac
      linarith [show (2 * u) ^ 4 / 24 = (2 / 3 : ℝ) * u ^ 4 by ring]
    have hexp_mono : Real.exp (2 * u) ≤
        Real.exp ((1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) :=
      Real.exp_le_exp.mpr (by
        calc 2 * u = (1 / (2 * (m : ℝ))) * u * (4 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
          _ ≤ (1 / (2 * (m : ℝ))) * u * Real.log (Real.log x) :=
              mul_le_mul_of_nonneg_left hll4m (by positivity))
    calc 2 * u ^ 2 * Real.log (Real.log (Real.log x))
        ≤ 2 * u ^ 2 * ((m : ℝ) * u) := mul_le_mul_of_nonneg_left hlll_le_mu (by positivity)
      _ = 2 * (m : ℝ) * u ^ 3 := by ring
      _ ≤ ((2 / 3 : ℝ) * u) * u ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 / 3 : ℝ) * u ^ 4 := by ring
      _ ≤ Real.exp ((1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) := hexp_fac.trans hexp_mono
  calc (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
          (countingFn (romanoffBlock m ℓ) x : ℝ))
      ≤ 2 * u ^ 2 * x * (oneIdxPrimorial (ℓ - 1) : ℝ)⁻¹ := by rwa [div_eq_mul_inv] at hprod_le
    _ ≤ 2 * u ^ 2 * x * Real.exp (-(1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) :=
        mul_le_mul_of_nonneg_left hd_inv_le (by positivity)
    _ = (2 * u ^ 2 * Real.log (Real.log (Real.log x)) *
          Real.exp (-(1 / (2 * (m : ℝ))) * u * Real.log (Real.log x))) *
          (x / Real.log (Real.log (Real.log x))) := by field_simp [hlll_pos.ne']
    _ ≤ 1 * (x / Real.log (Real.log (Real.log x))) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hx0 hlll_pos.le)
        rw [show -(1 / (2 * (m : ℝ))) * u * Real.log (Real.log x) =
            -((1 / (2 * (m : ℝ))) * u * Real.log (Real.log x)) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact hpoly_le_exp
    _ = x / Real.log (Real.log (Real.log x)) := one_mul _

private lemma upperBound_part_III {m s : ℕ} (hm : 2 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hlogx_ge256 : 256 ≤ Real.log x)
    (hll4 : 4 ≤ Real.log (Real.log x)) (hlll_pos : 0 < Real.log (Real.log (Real.log x)))
    (hpc_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * (x / Real.log x))
    (hs_hi : (s : ℝ) ≤ (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ)))) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.exp ((s : ℝ) ^ m) ≤
      2 * (x / Real.log (Real.log (Real.log x))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  let v := (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ)))
  have hs_pow_le : (s : ℝ) ^ m ≤ (1 / 2 : ℝ) * Real.log (Real.log x) := by
    have hvm : v ^ m = Real.sqrt (Real.log (Real.log x)) := by
      dsimp only [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hll_pos.le, Real.sqrt_eq_rpow]
      congr 1; field_simp [hm_pos.ne']
    have h2 : 2 ≤ Real.sqrt (Real.log (Real.log x)) :=
      (show (2 : ℝ) = Real.sqrt 4 by norm_num) ▸ Real.sqrt_le_sqrt hll4
    have hsq : Real.sqrt (Real.log (Real.log x)) * Real.sqrt (Real.log (Real.log x)) =
        Real.log (Real.log x) := Real.mul_self_sqrt hll_pos.le
    exact (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_hi m).trans (by nlinarith)
  have hexp_s_le : Real.exp ((s : ℝ) ^ m) ≤ Real.sqrt (Real.log x) :=
    (Real.exp_le_exp.mpr hs_pow_le).trans_eq (by
      rw [mul_comm, ← Real.rpow_def_of_pos hlogx_pos, Real.sqrt_eq_rpow])
  have hlog_sqrt_logx : Real.log (Real.log (Real.log x)) ≤ Real.sqrt (Real.log x) := by
    linarith [Real.log_le_sub_one_of_pos hll_pos, log_le_sqrt_of_le hlogx_ge256]
  have hsqrt_logx_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlogx_pos
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.exp ((s : ℝ) ^ m)
      ≤ (2 * (x / Real.log x)) * Real.sqrt (Real.log x) :=
        mul_le_mul hpc_le hexp_s_le (Real.exp_pos _).le (by positivity)
    _ = (2 * (x / (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)))) *
          Real.sqrt (Real.log x) := by rw [Real.mul_self_sqrt hlogx_pos.le]
    _ = 2 * (x / Real.sqrt (Real.log x)) := by
        have hs_ne : Real.sqrt (Real.log x) ≠ 0 := hsqrt_logx_pos.ne'
        field_simp
    _ ≤ 2 * (x / Real.log (Real.log (Real.log x))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx0 hlll_pos hlog_sqrt_logx)
          zero_le_two

/-- Upper bound $\mathcal{S}(x) \ll x / \log\log\log x$ on the Romanoff sumset of
`romanoffSet m` (`\label{eq5}`–`\label{eq8}` in `arXiv:2403.12874`) for all $m \ge 2$. -/
theorem countingFn_sumset_romanoffSet_upper_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      (countingFn (sumset (romanoffSet m)) x : ℝ) ≤
        C * (x / Real.log (Real.log (Real.log x))) := by
  obtain ⟨C₁, hC₁_pos, h_mertens⟩ := part_I_mertens_bound
  obtain ⟨j₀, _, h_strictMono⟩ := romanoffBlock_card_strictMono hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have htend_ll : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have htend_lll : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_ll
  have htend_u : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hm_pos)).comp Real.tendsto_log_atTop
  have htend_v : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ))))
      atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp htend_ll
  have htend_s : Tendsto
      (fun x : ℝ ↦ ⌊(Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ)))⌋₊ - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨X, hX⟩ := tendsto_atTop_atTop.mp htend_v ((N + 1 : ℕ) : ℝ)
    exact ⟨X, fun x hx ↦ by
      have hfl := Nat.le_floor (hX x hx)
      omega⟩
  refine ⟨4 * (m : ℝ) * C₁ + 4, by positivity, ?_⟩
  filter_upwards [log_cutoff_eventually hm, primorial_pred_cutoff_lower hm,
    eventually_primeCounting_floor_le,
    htend_s.eventually (eventually_ge_atTop (max j₀ 2)),
    htend_u.eventually (eventually_ge_atTop (3 * (m : ℝ))),
    htend_ll.eventually (eventually_ge_atTop (max 256 (4 * (m : ℝ)))),
    htend_lll.eventually (eventually_ge_atTop (max 1 (4 * (m : ℝ) * Real.log 2))),
    htend_v.eventually (eventually_ge_atTop (4 : ℝ))] with
    x ⟨hx_e, hℓ3, hexp_ℓ_le, hx_lt, _, hℓ_le⟩ hd_pred_gt hpc_le hs_ge hu_big hll_big hlll_big hv4
  set ℓ := ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊
  set u := (Real.log x) ^ (1 / (m : ℝ))
  set v := (Real.log (Real.log x)) ^ (1 / (2 * (m : ℝ)))
  set s := ⌊v⌋₊ - 1
  have hll256 : 256 ≤ Real.log (Real.log x) := (le_max_left _ _).trans hll_big
  have hll4m : 4 * (m : ℝ) ≤ Real.log (Real.log x) := (le_max_right _ _).trans hll_big
  have hlll1 : 1 ≤ Real.log (Real.log (Real.log x)) := (le_max_left _ _).trans hlll_big
  have hlll_log2 : 4 * (m : ℝ) * Real.log 2 ≤ Real.log (Real.log (Real.log x)) :=
    (le_max_right _ _).trans hlll_big
  have hlll_pos : 0 < Real.log (Real.log (Real.log x)) := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_e
  have hlogx_pos : 0 < Real.log x := by
    have h1 : 1 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_e
    linarith
  have hlogx_ge256 : 256 ≤ Real.log x := by linarith [Real.log_le_sub_one_of_pos hlogx_pos]
  have hx_ge256 : 256 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hs2 : 2 ≤ s := (le_max_right _ _).trans hs_ge
  have hs1 : 1 ≤ s := by omega
  have hj₀_s : j₀ ≤ s := (le_max_left _ _).trans hs_ge
  have hv_le_u : v ≤ u := by
    have h1 := Real.rpow_le_rpow hll_pos.le
      (by linarith [Real.log_le_sub_one_of_pos hlogx_pos] : Real.log (Real.log x) ≤ Real.log x)
      (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))
    have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x)
      ((div_le_div_iff₀ (by positivity) hm_pos).mpr (by linarith) :
        1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ))
    exact h1.trans h2
  have hs_le_ℓ : s ≤ ℓ := by
    have hfl : ⌊v⌋₊ ≤ ℓ := Nat.floor_mono hv_le_u
    omega
  have hs_lo : (1 / 2 : ℝ) * v ≤ (s : ℝ) := by
    have h4fl : 4 ≤ ⌊v⌋₊ := Nat.le_floor hv4
    have hcast : (s : ℝ) = (⌊v⌋₊ : ℝ) - 1 := by
      rw [show s = ⌊v⌋₊ - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
    linarith [Nat.lt_floor_add_one v]
  have hs_hi : (s : ℝ) ≤ v :=
    (by exact_mod_cast Nat.sub_le ⌊v⌋₊ 1 : (s : ℝ) ≤ (⌊v⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hdecomp := sumset_romanoffSet_decomp hs1 hs_le_ℓ hx_lt hj₀_s h_strictMono
  have hp1 := upperBound_part_I hm hC₁_pos (h_mertens s hs2) hx_ge256 hlogx_ge256
    (by linarith) hlll_pos hlll_log2 hs_lo hs_hi
  have hp2 := upperBound_part_II hm hℓ3 hx_pos.le hlogx_pos hll4m hll_pos hlll_pos
    hu_big hℓ_le hexp_ℓ_le hd_pred_gt
  have hp3 := upperBound_part_III hm hx_pos.le hlogx_ge256 (by linarith) hlll_pos hpc_le hs_hi
  calc (countingFn (sumset (romanoffSet m)) x : ℝ)
      ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime n (oneIdxPrimorial s))).card : ℝ) +
          (ℓ : ℝ) * ((ℓ : ℝ) * ((romanoffBlock m (ℓ - 1)).ncard : ℝ) +
            (countingFn (romanoffBlock m ℓ) x : ℝ)) +
          (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.exp ((s : ℝ) ^ m) := hdecomp
    _ ≤ (4 * (m : ℝ) * C₁ + 1) * (x / Real.log (Real.log (Real.log x))) +
          x / Real.log (Real.log (Real.log x)) +
          2 * (x / Real.log (Real.log (Real.log x))) := add_le_add (add_le_add hp1 hp2) hp3
    _ = (4 * (m : ℝ) * C₁ + 4) * (x / Real.log (Real.log (Real.log x))) := by ring

/-! ### Theorem 2 and post-Theorem 2 $x^{1 - \varepsilon}$ corollary -/

/-- **Theorem 2** (`\label{th2}` in `arXiv:2403.12874`): for every integer $m \ge 2$, there
exists a subset $B \subseteq \mathbb{N}$ satisfying the $c$-condition such that
$\mathcal{B}(x) \gg x \exp\bigl(-\frac{2}{m} (\log x)^{1/m} \log\log x\bigr)$ and
$\mathcal{S}(x) \ll x / \log\log\log x$. -/
theorem theorem_2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ B : Set ℕ, SatisfiesCCondition B ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        C * (x * Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) *
            Real.log (Real.log x))) ≤
          (countingFn B x : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        (countingFn (sumset B) x : ℝ) ≤ C * (x / Real.log (Real.log (Real.log x)))) := by
  refine ⟨romanoffSet m, satisfiesCCondition_romanoffSet hm, ⟨1 / 2, by norm_num, ?_⟩,
    countingFn_sumset_romanoffSet_upper_bound hm⟩
  filter_upwards [countingFn_romanoffSet_lower_bound hm] with x hx
  linarith [mul_assoc (1 / 2 : ℝ) x
    (Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)))]

/-- **Post-Theorem 2 $x^{1 - \varepsilon}$ corollary** (Section 1, lines 146–151 of
`arXiv:2403.12874`): for every $m \ge 2$, there exists a subset $B \subseteq \mathbb{N}$
satisfying the $c$-condition such that $\mathcal{B}(x) > x^{1 - \varepsilon}$ for every
$\varepsilon > 0$ and all sufficiently large $x$, while $\mathcal{S}(x) \ll x / \log\log\log x$. -/
theorem theorem_2_rpow_corollary {m : ℕ} (hm : 2 ≤ m) :
    ∃ B : Set ℕ, SatisfiesCCondition B ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in Filter.atTop, x ^ (1 - ε) < (countingFn B x : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        (countingFn (sumset B) x : ℝ) ≤ C * (x / Real.log (Real.log (Real.log x)))) := by
  obtain ⟨B, hC, ⟨C, hC_pos, hlo⟩, hhi⟩ := theorem_2 hm
  refine ⟨B, hC, fun ε hε ↦ ?_, hhi⟩
  have hrpow_half : Tendsto (fun x : ℝ ↦ x ^ (ε / 2)) atTop atTop :=
    tendsto_rpow_atTop (half_pos hε)
  filter_upwards [hlo, rpow_one_sub_lt_mul_exp_neg hm (half_pos hε),
    hrpow_half.eventually (eventually_gt_atTop (1 / C)),
    eventually_gt_atTop (0 : ℝ)] with x hx_lo hx_exp hC_rpow hx_pos
  have h1_lt : 1 < C * x ^ (ε / 2) := (div_lt_iff₀' hC_pos).mp hC_rpow
  have hx1_pos : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx_pos (1 - ε)
  have hstep1 : x ^ (1 - ε) < C * x ^ (1 - ε / 2) := by
    calc x ^ (1 - ε) = x ^ (1 - ε) * 1 := (mul_one _).symm
      _ < x ^ (1 - ε) * (C * x ^ (ε / 2)) := mul_lt_mul_of_pos_left h1_lt hx1_pos
      _ = C * (x ^ (1 - ε) * x ^ (ε / 2)) := by ring
      _ = C * x ^ (1 - ε / 2) := by
          rw [← Real.rpow_add hx_pos, show (1 - ε) + ε / 2 = 1 - ε / 2 by ring]
  have hstep2 : C * x ^ (1 - ε / 2) <
      C * (x * Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x))) :=
    mul_lt_mul_of_pos_left hx_exp hC_pos
  exact (hstep1.trans hstep2).trans_le hx_lo

/-- Intended-domain witness instantiating `theorem_2` at $m = 2$. -/
theorem theorem_2_two_witness :
    ∃ B : Set ℕ, SatisfiesCCondition B ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        C * (x * Real.exp (-(2 / (2 : ℝ)) * (Real.log x) ^ (1 / (2 : ℝ)) *
            Real.log (Real.log x))) ≤
          (countingFn B x : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        (countingFn (sumset B) x : ℝ) ≤ C * (x / Real.log (Real.log (Real.log x)))) :=
  theorem_2 (m := 2) le_rfl

end Papers.arxiv_2403_12874
