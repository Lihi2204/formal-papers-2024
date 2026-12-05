module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.Supersaturation
public import PaperLib.Combinatorics.OrderPolytope.ChainPolytope
public import PaperLib.Order.TransferLattice.Decomposition
import Papers.arxiv_2405_09635.ContainerAlgorithm
import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Container Lemma, Counting Theorem, and Butterfly Application

This module formalizes the two-phase container lemma (`\label{lem:container}`, Lemma 2.15), the
main counting theorem (`\label{thm:main}`, Theorem 1.4) proving Conjecture 1.3 for all finite
tree posets, Corollary 1.5, and the Figure 1 application to the butterfly
poset $B$ (`Order.BowtieFour` from `PaperLib.Order.TransferLattice.Decomposition`) embedded in
the $X$ poset (`Order.PosetX`) from `arXiv:2405.09635v2` (*On the number of $P$-free set systems
for tree posets $P$* by József Balogh, Ramon I. Garcia, and Michael C. Wigal), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.exists_two_phase_containers`: Lemma 2.15,
  the two-phase container family $\mathcal{C}$ of size
  $2^{O((\log\log n / \log n)\binom{n}{\lfloor n / 2 \rfloor})}$ whose containers have size at
  most $(k - 1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$.
* `Papers.arxiv_2405_09635.posetFreeCount_treePoset_bounds`,
  `Papers.arxiv_2405_09635.posetSupersatCountingConjectureFor_of_isTreePoset`: Theorem 1.4, proving
  the number of $P$-free set systems in $2^{[n]}$ is
  $2^{(1 + o(1))(k - 1)\binom{n}{\lfloor n / 2 \rfloor}}$ (`PosetSupersatCountingConjectureFor P`).
* `Papers.arxiv_2405_09635.posetSupersatCountingConjectureFor_of_isWeakSubposet_treePoset`:
  Corollary 1.5, extending Theorem 1.4 to any finite poset $P$ contained in
  a tree poset $Q$ of height $k$ with $e(P) = k - 1$.
* `Papers.arxiv_2405_09635.ButterflyPoset`,
  `Papers.arxiv_2405_09635.isWeakSubposet_bowtieFour_posetX`,
  `Papers.arxiv_2405_09635.isWeakSubposet_butterflyPoset_posetX`,
  `Papers.arxiv_2405_09635.isTreePoset_posetX`,
  `Papers.arxiv_2405_09635.isGradedPoset_posetX`,
  `Papers.arxiv_2405_09635.not_isChain_posetX`,
  `Papers.arxiv_2405_09635.posetHeight_posetX`,
  `Papers.arxiv_2405_09635.posetLayerIndex_bowtieFour`,
  `Papers.arxiv_2405_09635.posetLayerIndex_butterflyPoset`,
  `Papers.arxiv_2405_09635.posetSupersatCountingConjectureFor_bowtieFour`,
  `Papers.arxiv_2405_09635.posetSupersatCountingConjectureFor_butterflyPoset`,
  `Papers.arxiv_2405_09635.posetSupersatCountingConjectureFor_posetX`: Figure 1 application to
  the butterfly poset $B$ (`Order.BowtieFour`) and $X$ poset (`Order.PosetX`).

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{lem:container}` (lines 512–541): `exists_two_phase_containers`.
  * `\label{thm:main}` (lines 106–109, 552–559): `posetFreeCount_treePoset_bounds`,
    `posetSupersatCountingConjectureFor_of_isTreePoset`.
  * `\label{cor:main}` (lines 113–120):
    `posetSupersatCountingConjectureFor_of_isWeakSubposet_treePoset`.
  * Figure 1 / `\label{fig:butterfly}` (lines 122–147): `ButterflyPoset` (`Order.BowtieFour`),
    `isWeakSubposet_bowtieFour_posetX`, `isWeakSubposet_butterflyPoset_posetX`,
    `isTreePoset_posetX`, `isGradedPoset_posetX`, `not_isChain_posetX`,
    `posetHeight_posetX`, `posetLayerIndex_bowtieFour`, `posetLayerIndex_butterflyPoset`,
    `posetSupersatCountingConjectureFor_bowtieFour`,
    `posetSupersatCountingConjectureFor_butterflyPoset`,
    `posetSupersatCountingConjectureFor_posetX`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset Filter SimpleGraph
open scoped Topology

/-! ### Entropy and central-binomial asymptotic helpers for Lemma 2.15 -/

private lemma binEntropyLog2_le_of_pos_le_half {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    binEntropyLog2 p ≤ (p * Real.log p⁻¹ + p) / Real.log 2 := by
  rw [binEntropyLog2_eq_neg_mul_logb, Real.logb, Real.logb]
  have h1p : 0 < 1 - p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv : -Real.log (1 - p) ≤ (1 - p)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
  have hterm2 : (1 - p) * (-Real.log (1 - p)) ≤ p := by
    calc (1 - p) * (-Real.log (1 - p))
        ≤ (1 - p) * ((1 - p)⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv h1p.le
      _ = 1 - (1 - p) := by rw [mul_sub, mul_inv_cancel₀ h1p.ne', mul_one]
      _ = p := by ring
  have hterm1 : -p * Real.log p = p * Real.log p⁻¹ := by rw [Real.log_inv]; ring
  have hnum : -p * Real.log p - (1 - p) * Real.log (1 - p) ≤ p * Real.log p⁻¹ + p := by
    linarith
  calc -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2)
      = (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
    _ ≤ (p * Real.log p⁻¹ + p) / Real.log 2 := div_le_div_of_nonneg_right hnum hlog2.le

private lemma binEntropyLog2_div_le {m t : ℕ} (hm : 1 ≤ m) (ht : 3 * m ≤ t) :
    binEntropyLog2 ((m : ℝ) / (t : ℝ)) ≤
      (2 * (m : ℝ) / Real.log 2) * (Real.log (t : ℝ) / (t : ℝ)) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htR : (3 : ℝ) * (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hp0 : 0 < (m : ℝ) / (t : ℝ) := div_pos (by linarith) ht_pos
  have hp1 : (m : ℝ) / (t : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith
  have hbase := binEntropyLog2_le_of_pos_le_half hp0 hp1
  have hinv_ge3 : (3 : ℝ) ≤ ((m : ℝ) / (t : ℝ))⁻¹ := by
    rw [inv_div, le_div_iff₀ (by linarith)]; exact htR
  have hlog_ge1 : 1 ≤ Real.log ((m : ℝ) / (t : ℝ))⁻¹ := by
    have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((m : ℝ) / (t : ℝ))⁻¹ :=
          Real.log_le_log (Real.exp_pos 1) (hlt.le.trans hinv_ge3)
  have hlog_le_t : Real.log ((m : ℝ) / (t : ℝ))⁻¹ ≤ Real.log (t : ℝ) := by
    rw [inv_div]
    refine Real.log_le_log (div_pos ht_pos (by linarith)) ?_
    exact div_le_self ht_pos.le hmR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : ((m : ℝ) / (t : ℝ)) * Real.log ((m : ℝ) / (t : ℝ))⁻¹ + (m : ℝ) / (t : ℝ) ≤
      2 * ((m : ℝ) / (t : ℝ)) * Real.log (t : ℝ) := by
    have h1 : (m : ℝ) / (t : ℝ) ≤ ((m : ℝ) / (t : ℝ)) * Real.log ((m : ℝ) / (t : ℝ))⁻¹ :=
      le_mul_of_one_le_right hp0.le hlog_ge1
    have h2 : ((m : ℝ) / (t : ℝ)) * Real.log ((m : ℝ) / (t : ℝ))⁻¹ ≤
        ((m : ℝ) / (t : ℝ)) * Real.log (t : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le_t hp0.le
    linarith
  calc binEntropyLog2 ((m : ℝ) / (t : ℝ))
      ≤ (((m : ℝ) / (t : ℝ)) * Real.log ((m : ℝ) / (t : ℝ))⁻¹ + (m : ℝ) / (t : ℝ)) / Real.log 2 :=
          hbase
    _ ≤ (2 * ((m : ℝ) / (t : ℝ)) * Real.log (t : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hnum hlog2.le
    _ = (2 * (m : ℝ) / Real.log 2) * (Real.log (t : ℝ) / (t : ℝ)) := by ring

private lemma two_pow_le_two_mul_sqrt_pi_mul_choose_half {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n ≤ 2 * Real.sqrt (Real.pi * (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
  let r := n / 2
  have hn_le : n ≤ 2 * r + 1 := by omega
  have hpow : (2 : ℝ) ^ n ≤ 2 * (4 : ℝ) ^ r := by
    calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * r + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn_le
      _ = 2 * ((2 : ℝ) ^ 2) ^ r := by rw [pow_succ', pow_mul]
      _ = 2 * (4 : ℝ) ^ r := by norm_num
  have hcb := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose r
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((r : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
  have hfour : (4 : ℝ) ^ r ≤
      Real.sqrt (Real.pi * ((r : ℝ) + 1 / 2)) * ((2 * r).choose r : ℝ) := by
    have hlt := (div_lt_iff₀' hsqrt_pos).mp hcb
    exact hlt.le
  have hr_le_n : (r : ℝ) + 1 / 2 ≤ (n : ℝ) := by
    have h1 : 2 * r + 1 ≤ 2 * n := by omega
    have h1R : 2 * (r : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    linarith
  have hsqrt_le : Real.sqrt (Real.pi * ((r : ℝ) + 1 / 2)) ≤ Real.sqrt (Real.pi * (n : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr_le_n Real.pi_pos.le)
  have hch_le : (2 * r).choose r ≤ n.choose (n / 2) := by
    change (2 * r).choose r ≤ n.choose r
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have hrk : r = k := by omega
      rw [hrk, hk]
    · have hrk : r = k := by omega
      rw [hrk, hk]
      exact Nat.choose_le_succ (2 * k) k
  have hchR : ((2 * r).choose r : ℝ) ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast hch_le
  calc (2 : ℝ) ^ n ≤ 2 * (4 : ℝ) ^ r := hpow
    _ ≤ 2 * (Real.sqrt (Real.pi * ((r : ℝ) + 1 / 2)) * ((2 * r).choose r : ℝ)) := by gcongr
    _ ≤ 2 * (Real.sqrt (Real.pi * (n : ℝ)) * (n.choose (n / 2) : ℝ)) := by gcongr
    _ = 2 * Real.sqrt (Real.pi * (n : ℝ)) * (n.choose (n / 2) : ℝ) := by ring

private lemma eventually_log_div_mul_two_pow_le :
    ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ n ≤
        (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * (n.choose (n / 2) : ℝ) := by
  have hlim : Tendsto (fun x : ℝ ↦
      (2 * Real.sqrt Real.pi) * (Real.log x ^ (2 : ℝ) / x ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * Real.sqrt Real.pi)).mul
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (2 * Real.sqrt Real.pi) *
        (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) ≤ 1 :=
    ((hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun n hn ↦ hn.le
  have hlog_big : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.exp 1))
  filter_upwards [eventually_ge_atTop 1, hlog_big, hsmall] with n hn1 hlog_ge hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlog_ge
  have hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (Real.exp_pos 1) hlog_ge
  have hsqrt_eq : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (n : ℝ)]
  have hrpow_div : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hn_split : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [div_eq_div_iff hn_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne', one_mul, hn_split]
  have hpow2 : Real.log (n : ℝ) ^ (2 : ℝ) = Real.log (n : ℝ) * Real.log (n : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hcoef : (Real.log (n : ℝ) / (n : ℝ)) * (2 * Real.sqrt (Real.pi * (n : ℝ))) ≤
      1 / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    calc (Real.log (n : ℝ) / (n : ℝ)) * (2 * Real.sqrt (Real.pi * (n : ℝ))) * Real.log (n : ℝ)
        = (2 * Real.sqrt Real.pi) *
            ((Real.log (n : ℝ) * Real.log (n : ℝ)) * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ))) := by
            rw [hsqrt_eq]; ring
      _ = (2 * Real.sqrt Real.pi) *
            (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [hpow2, hrpow_div]; ring
      _ ≤ 1 := hbound
  have hcoef2 : (Real.log (n : ℝ) / (n : ℝ)) * (2 * Real.sqrt (Real.pi * (n : ℝ))) ≤
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
    hcoef.trans (div_le_div_of_nonneg_right hloglog_ge1 hlog_pos.le)
  have htwo := two_pow_le_two_mul_sqrt_pi_mul_choose_half hn1
  have hch_nn : 0 ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
  have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_pos.le hn_pos.le
  calc (Real.log (n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ n
      ≤ (Real.log (n : ℝ) / (n : ℝ)) *
          (2 * Real.sqrt (Real.pi * (n : ℝ)) * (n.choose (n / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left htwo hdiv_nn
    _ = ((Real.log (n : ℝ) / (n : ℝ)) * (2 * Real.sqrt (Real.pi * (n : ℝ)))) *
          (n.choose (n / 2) : ℝ) := by ring
    _ ≤ (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * (n.choose (n / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef2 hch_nn

private lemma card_container_bound_binEntropy {m t : ℕ} (hm : 1 ≤ m) (ht : 3 * m ≤ t)
    {n : ℕ} {𝒮 : Finset (Finset (Fin n))}
    (𝒞 : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))))
    (hsub : ∀ p ∈ 𝒞, p.1 ⊆ 𝒮)
    (hcard : ∀ p ∈ 𝒞, t * #p.1 ≤ m * #𝒮)
    (huniq : ∀ ℋ ⊆ 𝒮, ∀ 𝒢₁ 𝒢₂ : Finset (Finset (Fin n)),
      (ℋ, 𝒢₁) ∈ 𝒞 → (ℋ, 𝒢₂) ∈ 𝒞 → 𝒢₁ = 𝒢₂) :
    (#𝒞 : ℝ) ≤
      (2 : ℝ) ^ ((2 * (m : ℝ) / Real.log 2) * (Real.log (t : ℝ) / (t : ℝ)) * (#𝒮 : ℝ)) := by
  have ht_pos : 0 < t := by omega
  have hdiv_le := card_tree_containers_le_div (P := Fin m) ht_pos 𝒞 hsub
    (by simpa [Nat.card_fin] using hcard) huniq
  rw [Nat.card_fin] at hdiv_le
  by_cases hS0 : #𝒮 = 0
  · have hsum0 : #𝒞 ≤ 1 := by
      have h1 := hdiv_le
      rw [hS0] at h1
      simpa using h1
    have hexp_nn : 0 ≤ (2 * (m : ℝ) / Real.log 2) * (Real.log (t : ℝ) / (t : ℝ)) * (#𝒮 : ℝ) := by
      rw [hS0, Nat.cast_zero, mul_zero]
    calc (#𝒞 : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hsum0
      _ = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((2 * (m : ℝ) / Real.log 2) * (Real.log (t : ℝ) / (t : ℝ)) * (#𝒮 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nn
  · have hS1 : 1 ≤ #𝒮 := Nat.pos_of_ne_zero hS0
    have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    have hp_lo : 0 ≤ (m : ℝ) / (t : ℝ) := div_nonneg hmR htR.le
    have hp_hi : (m : ℝ) / (t : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ htR (by norm_num), one_mul, mul_comm]
      exact_mod_cast (by omega : 2 * m ≤ t)
    have hfloor_le : m * #𝒮 / t ≤ ⌊((m : ℝ) / (t : ℝ)) * (#𝒮 : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ htR]
      exact_mod_cast Nat.div_mul_le_self (m * #𝒮) t
    have hsum_mono : ∑ i ∈ Finset.range (m * #𝒮 / t + 1), ((#𝒮).choose i : ℝ) ≤
        ∑ i ∈ Finset.range (⌊((m : ℝ) / (t : ℝ)) * (#𝒮 : ℝ)⌋₊ + 1), ((#𝒮).choose i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hfloor_le))
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hC_rpow : (#𝒞 : ℝ) ≤ (2 : ℝ) ^ (binEntropyLog2 ((m : ℝ) / (t : ℝ)) * (#𝒮 : ℝ)) :=
      (by exact_mod_cast hdiv_le : (#𝒞 : ℝ) ≤ _).trans
        (hsum_mono.trans (sum_choose_le_two_rpow_binEntropy ⟨hp_lo, hp_hi⟩ hS1))
    have hH_le := binEntropyLog2_div_le hm ht
    exact hC_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hH_le (Nat.cast_nonneg _)))

/-! ### Lemma 2.15: Two-phase container family -/

/-- Two-phase container family: for any finite graded tree poset $P$ of height $k$ and
$\varepsilon > 0$, there exists a constant $C_0 \ge 0$ such that for all sufficiently large $n$,
there is a finite collection $\mathcal{C}$ of pairs $(\mathcal{H}, \mathcal{G})$ and a map
$\Psi$ sending each $P$-free set system $\mathcal{F} \subseteq 2^{[n]}$ to
$\Psi(\mathcal{F}) = (\mathcal{H}, \mathcal{G}) \in \mathcal{C}$ such that:
1. $\mathcal{H} \subseteq \mathcal{F} \subseteq \mathcal{H} \cup \mathcal{G}$,
2. $|\mathcal{G}| \le (k - 1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$, and
3. $|\mathcal{C}| \le 2^{C_0 (\log\log n / \log n) \binom{n}{\lfloor n / 2 \rfloor}}$. -/
theorem exists_two_phase_containers {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (𝒞 : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))))
        (Ψ : Finset (Finset (Fin n)) →
          Finset (Finset (Fin n)) × Finset (Finset (Fin n))),
        (∀ ℱ : Finset (Finset (Fin n)),
          (ℱ : Set (Finset (Fin n))).IsPosetFree P →
            Ψ ℱ ∈ 𝒞 ∧ (Ψ ℱ).1 ⊆ ℱ ∧ ℱ ⊆ (Ψ ℱ).1 ∪ (Ψ ℱ).2) ∧
        (∀ p ∈ 𝒞, (#p.2 : ℝ) ≤ (((posetHeight P - 1 : ℕ) : ℝ) + ε) *
          (n.choose (n / 2) : ℝ)) ∧
        (#𝒞 : ℝ) ≤ (2 : ℝ) ^ (C₀ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
          (n.choose (n / 2) : ℝ)) := by
  classical
  have : Nonempty P := hP.nonempty
  let x₀ : P := Classical.arbitrary P
  set k := posetHeight P
  set m := Nat.card P
  have hm_pos : 1 ≤ m := Nat.card_pos
  let M₁ : ℝ := (((k - 1) * (2 * k + 2 * m + 1) : ℕ) : ℝ) + 1
  let C₁_exp : ℝ := 2 * (m : ℝ) / Real.log 2
  let C₂_exp : ℝ := (4 * (m : ℝ) / Real.log 2) * M₁
  let C₀ : ℝ := C₁_exp + C₂_exp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  refine ⟨C₀, hC₀_nn, ?_⟩
  have hcor1 := exists_treeBlowup_linear_of_card_gt hP hgrad x₀ (by norm_num : (0 : ℝ) < 1)
  have hcor2 := exists_treeBlowup_log_of_card_gt hP hgrad x₀ hε
  have hlog_ge_e : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.exp 1))
  have hlog_ge_3m : ∀ᶠ n : ℕ in atTop, (3 * m : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((3 * m : ℝ) + 1))).mono fun n hn ↦ by
        dsimp only [Function.comp_def] at hn
        have hlt := Nat.lt_floor_add_one (Real.log (n : ℝ))
        linarith
  filter_upwards [eventually_ge_atTop (max (3 * m) 1), hcor1, hcor2,
    hlog_ge_e, hlog_ge_3m, eventually_log_div_mul_two_pow_le] with
    n hn_ge hcor1_n hcor2_n hlog_e hlog_3m hev_p1
  have hn1 : 0 < n := by omega
  have h3m_n : 3 * m ≤ n := by omega
  have ht₂_3m : 3 * m ≤ ⌊Real.log (n : ℝ)⌋₊ := by exact_mod_cast hlog_3m
  have ht₂_pos : 0 < ⌊Real.log (n : ℝ)⌋₊ := by omega
  obtain ⟨𝒞₁, h𝒞₁_sub, h𝒞₁_cov, h𝒞₁_prop, h𝒞₁_uniq⟩ :=
    exists_tree_containers hP x₀ hn1 (Finset.univ : Finset (Finset (Fin n)))
  choose C₂ hC₂_sub hC₂_cov hC₂_prop hC₂_uniq using
    fun p₁ : Finset (Finset (Fin n)) × Finset (Finset (Fin n)) ↦
      exists_tree_containers hP x₀ ht₂_pos p₁.2
  let 𝒞 : Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :=
    𝒞₁.biUnion fun p₁ ↦ (C₂ p₁).image fun p₂ ↦ (p₁.1 ∪ p₂.1, p₂.2)
  let Ψ : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) × Finset (Finset (Fin n)) := fun ℱ ↦
    if hℱ : (ℱ : Set (Finset (Fin n))).IsPosetFree P then
      let p₁ := (h𝒞₁_cov ℱ (Finset.subset_univ ℱ) hℱ).choose
      let p₂ := (hC₂_cov p₁ (ℱ ∩ p₁.2) Finset.inter_subset_right
        (hℱ.anti (by intro F hF; exact (Finset.mem_inter.mp (by simpa using hF)).1))).choose
      (p₁.1 ∪ p₂.1, p₂.2)
    else (∅, ∅)
  refine ⟨𝒞, Ψ, fun ℱ hℱ ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · simp only [Ψ, hℱ, ↓reduceDIte]
    set p₁ := (h𝒞₁_cov ℱ (Finset.subset_univ ℱ) hℱ).choose
    have hp₁ := (h𝒞₁_cov ℱ (Finset.subset_univ ℱ) hℱ).choose_spec
    have hℱ_inter_free :
        ((ℱ ∩ p₁.2 : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsPosetFree P :=
      hℱ.anti fun F hF ↦ (Finset.mem_inter.mp (by simpa using hF)).1
    set p₂ := (hC₂_cov p₁ (ℱ ∩ p₁.2) Finset.inter_subset_right hℱ_inter_free).choose
    have hp₂ := (hC₂_cov p₁ (ℱ ∩ p₁.2) Finset.inter_subset_right hℱ_inter_free).choose_spec
    refine ⟨Finset.mem_biUnion.mpr ⟨p₁, hp₁.1, Finset.mem_image.mpr ⟨p₂, hp₂.1, rfl⟩⟩,
      Finset.union_subset hp₁.2.1 (hp₂.2.1.trans Finset.inter_subset_left), fun F hF ↦ ?_⟩
    rcases Finset.mem_union.mp (hp₁.2.2 hF) with hH₁ | hG₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hH₁)
    · rcases Finset.mem_union.mp (hp₂.2.2 (Finset.mem_inter.mpr ⟨hF, hG₁⟩)) with hH₂ | hG₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hH₂)
      · exact Finset.mem_union_right _ hG₂
  · obtain ⟨p₁, _, hp₂_img⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨p₂, hp₂_mem, rfl⟩ := Finset.mem_image.mp hp₂_img
    by_contra! hgt
    exact hcor2_n p₂.2 hgt (hC₂_prop p₁ p₂ hp₂_mem).1
  · have hS_univ : (#(Finset.univ : Finset (Finset (Fin n))) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_finset, Fintype.card_fin]
    have h𝒞₁_le : (#𝒞₁ : ℝ) ≤
        (2 : ℝ) ^ (C₁_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
          (n.choose (n / 2) : ℝ)) := by
      have hcard₁ : ∀ p₁ ∈ 𝒞₁, n * #p₁.1 ≤ m * #(Finset.univ : Finset (Finset (Fin n))) :=
        fun p₁ hp₁ ↦ by simpa [m] using (h𝒞₁_prop p₁ hp₁).2.1
      have hb := card_container_bound_binEntropy hm_pos h3m_n 𝒞₁
        (fun p₁ hp₁ ↦ (h𝒞₁_sub p₁ hp₁).1) hcard₁ h𝒞₁_uniq
      rw [hS_univ] at hb
      refine hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hC₁_nn : 0 ≤ C₁_exp := by positivity
      calc (2 * (m : ℝ) / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ n
          = C₁_exp * ((Real.log (n : ℝ) / (n : ℝ)) * (2 : ℝ) ^ n) := by
              dsimp [C₁_exp]; ring
        _ ≤ C₁_exp * ((Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ)) :=
              mul_le_mul_of_nonneg_left hev_p1 hC₁_nn
        _ = C₁_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ) := by ring
    have ht₂_le_log : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (n : ℝ) :=
      Nat.floor_le (lt_of_lt_of_le (Real.exp_pos 1) hlog_e).le
    have hlog_le_two_t₂ : Real.log (n : ℝ) ≤ 2 * (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.log (n : ℝ))
      have h1_le : (1 : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ ⌊Real.log (n : ℝ)⌋₊)
      linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlog_e
    have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by
      exact le_trans (by have := Real.exp_one_lt_d9; linarith [Real.add_one_le_exp (1 : ℝ)]) hlog_e)
    have hlog_t₂_ratio : Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) / (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤
        2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      have ht₂R_pos : (0 : ℝ) < (⌊Real.log (n : ℝ)⌋₊ : ℝ) := Nat.cast_pos.mpr ht₂_pos
      have hnum : Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log ht₂R_pos ht₂_le_log
      calc Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) / (⌊Real.log (n : ℝ)⌋₊ : ℝ)
          ≤ Real.log (Real.log (n : ℝ)) / (⌊Real.log (n : ℝ)⌋₊ : ℝ) :=
              div_le_div_of_nonneg_right hnum ht₂R_pos.le
        _ ≤ Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ) / 2) :=
              div_le_div_of_nonneg_left hloglog_nn (half_pos hlog_pos) (by linarith)
        _ = 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by ring
    have hC₂_le : ∀ p₁ ∈ 𝒞₁, (#(C₂ p₁) : ℝ) ≤
        (2 : ℝ) ^ (C₂_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
          (n.choose (n / 2) : ℝ)) := by
      intro p₁ hp₁
      have hG₁_le : (#p₁.2 : ℝ) ≤ M₁ * (n.choose (n / 2) : ℝ) := by
        by_contra! hgt
        exact hcor1_n p₁.2 (by simpa [M₁, k, m] using hgt) (h𝒞₁_prop p₁ hp₁).1
      have hcard₂ : ∀ p₂ ∈ C₂ p₁, ⌊Real.log (n : ℝ)⌋₊ * #p₂.1 ≤ m * #p₁.2 :=
        fun p₂ hp₂ ↦ by simpa [m] using (hC₂_prop p₁ p₂ hp₂).2.1
      have hb := card_container_bound_binEntropy hm_pos ht₂_3m (C₂ p₁)
        (fun p₂ hp₂ ↦ (hC₂_sub p₁ p₂ hp₂).1) hcard₂ (hC₂_uniq p₁)
      refine hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hC₁_nn : 0 ≤ 2 * (m : ℝ) / Real.log 2 := by positivity
      have hlogt₂_nn : 0 ≤ Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) / (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
        have ht₂R_1 : (1 : ℝ) ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ ⌊Real.log (n : ℝ)⌋₊)
        exact div_nonneg (Real.log_nonneg ht₂R_1) (by linarith)
      have hrhs_nn : 0 ≤ 2 * (m : ℝ) / Real.log 2 *
          (2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by positivity
      calc (2 * (m : ℝ) / Real.log 2) *
              (Real.log (⌊Real.log (n : ℝ)⌋₊ : ℝ) / (⌊Real.log (n : ℝ)⌋₊ : ℝ)) * (#p₁.2 : ℝ)
          ≤ (2 * (m : ℝ) / Real.log 2) *
              (2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) *
              (M₁ * (n.choose (n / 2) : ℝ)) := by
                gcongr
        _ = C₂_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * (n.choose (n / 2) : ℝ) :=
              by dsimp [C₂_exp]; ring
    have h𝒞_sum : (#𝒞 : ℝ) ≤
        (#𝒞₁ : ℝ) * (2 : ℝ) ^ (C₂_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
          (n.choose (n / 2) : ℝ)) := by
      have hbi : #𝒞 ≤ ∑ p₁ ∈ 𝒞₁, #(C₂ p₁) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p₁ _ ↦ Finset.card_image_le)
      calc (#𝒞 : ℝ) ≤ ∑ p₁ ∈ 𝒞₁, (#(C₂ p₁) : ℝ) := by exact_mod_cast hbi
        _ ≤ ∑ _p₁ ∈ 𝒞₁, (2 : ℝ) ^ (C₂_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ)) := Finset.sum_le_sum hC₂_le
        _ = (#𝒞₁ : ℝ) * (2 : ℝ) ^ (C₂_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (#𝒞 : ℝ)
        ≤ (2 : ℝ) ^ (C₁_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ)) *
            (2 : ℝ) ^ (C₂_exp * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ)) :=
            h𝒞_sum.trans (mul_le_mul_of_nonneg_right h𝒞₁_le (Real.rpow_nonneg (by norm_num) _))
      _ = (2 : ℝ) ^ (C₀ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
              (n.choose (n / 2) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; dsimp [C₀]; ring

/-! ### Theorem 1.4 and Corollary 1.5 -/

private lemma posetFreeCount_eq_one_of_posetHeight_eq_one {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hk : posetHeight P = 1) (n : ℕ) :
    posetFreeCount n P = 1 := by
  have : Nonempty P := hP.nonempty
  have hsub : Subsingleton P := ⟨fun x y ↦ by
    by_contra hne
    obtain ⟨w⟩ := hP.isTree.connected.preconnected x y
    cases w with
    | nil => exact hne rfl
    | @cons _ z _ hadj _ =>
      have hlt_pair : ∃ u v : P, u < v := by
        rcases SimpleGraph.hasse_adj.mp hadj with huv | hvu
        · exact ⟨x, z, huv.lt⟩
        · exact ⟨z, x, hvu.lt⟩
      obtain ⟨u, v, huv⟩ := hlt_pair
      have hch : IsChain (· ≤ ·) ({u, v} : Set P) := fun a ha b hb _ ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [huv.le]
      have hcard : ({u, v} : Set P).ncard = 2 := Set.ncard_pair huv.ne
      have hle := ncard_le_posetHeight_of_isChain hch
      omega⟩
  have hfam : posetFreeFamilies n P = {∅} := by
    ext ℱ
    rw [mem_posetFreeFamilies, Finset.mem_singleton]
    refine ⟨fun hfree ↦ ?_, fun h ↦ h ▸ by simp⟩
    by_contra hne
    obtain ⟨F₀, hF₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, hx⟩ := Set.isPosetFree_iff.mp hfree (fun _ ↦ F₀)
      (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ (Subsingleton.elim a b) ▸ le_rfl)
    exact hx (Finset.mem_coe.mpr hF₀)
  rw [posetFreeCount_def, hfam, Finset.card_singleton]

private lemma eventually_posetFreeCount_le_of_isTreePoset {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (posetFreeCount n P : ℝ) ≤
        (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ)) := by
  obtain ⟨Q, _, _, hQ, hQgrad, hQ_ht, ⟨embPQ⟩, _⟩ := exists_graded_tree_extension hP
  obtain ⟨C₀, hC₀_nn, hcont⟩ := exists_two_phase_containers hQ hQgrad (half_pos hε)
  have hloglog : Tendsto (fun n : ℕ ↦
      C₀ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h0 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using (tendsto_const_nhds (x := C₀)).mul h0
  have hsmall : ∀ᶠ n : ℕ in atTop,
      C₀ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤ ε / 2 :=
    (hloglog.eventually (gt_mem_nhds (half_pos hε))).mono fun n hn ↦ hn.le
  filter_upwards [hcont, hsmall] with n ⟨𝒞, Ψ, hΨ_cov, hG_le, h𝒞_le⟩ hC₀_small
  have hmono : posetFreeCount n P ≤ posetFreeCount n Q :=
    posetFreeCount_mono_poset n ⟨embPQ, embPQ.injective, embPQ.monotone⟩
  have hcount_le : posetFreeCount n Q ≤ ∑ p ∈ 𝒞, 2 ^ #p.2 := by
    let φ : Finset (Finset (Fin n)) →
        (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) × Finset (Finset (Fin n)) :=
      fun ℱ ↦ (Ψ ℱ, ℱ \ (Ψ ℱ).1)
    have hinj : Set.InjOn φ (posetFreeFamilies n Q : Set (Finset (Finset (Fin n)))) := by
      intro ℱ₁ h₁ ℱ₂ h₂ hφ
      have hfree₁ := mem_posetFreeFamilies.mp (Finset.mem_coe.mp h₁)
      have hfree₂ := mem_posetFreeFamilies.mp (Finset.mem_coe.mp h₂)
      have hΨeq : Ψ ℱ₁ = Ψ ℱ₂ := (Prod.mk.inj hφ).1
      have hsdiff : ℱ₁ \ (Ψ ℱ₁).1 = ℱ₂ \ (Ψ ℱ₂).1 := (Prod.mk.inj hφ).2
      have hsub₁ := (hΨ_cov ℱ₁ hfree₁).2.1
      have hsub₂ := (hΨ_cov ℱ₂ hfree₂).2.1
      rw [hΨeq] at hsdiff
      calc ℱ₁ = (Ψ ℱ₁).1 ∪ (ℱ₁ \ (Ψ ℱ₁).1) := (Finset.union_sdiff_of_subset hsub₁).symm
        _ = (Ψ ℱ₂).1 ∪ (ℱ₂ \ (Ψ ℱ₂).1) := by rw [hΨeq, hsdiff]
        _ = ℱ₂ := Finset.union_sdiff_of_subset hsub₂
    have himg_sub : (posetFreeFamilies n Q).image φ ⊆
        𝒞.biUnion fun p ↦ p.2.powerset.image fun S ↦ (p, S) := by
      intro x hx
      obtain ⟨ℱ, hℱ, rfl⟩ := Finset.mem_image.mp hx
      have hfree := mem_posetFreeFamilies.mp hℱ
      obtain ⟨hp𝒞, hH, hHG⟩ := hΨ_cov ℱ hfree
      refine Finset.mem_biUnion.mpr ⟨Ψ ℱ, hp𝒞, Finset.mem_image.mpr
        ⟨ℱ \ (Ψ ℱ).1, Finset.mem_powerset.mpr fun F hF ↦ ?_, rfl⟩⟩
      obtain ⟨hFℱ, hFH⟩ := Finset.mem_sdiff.mp hF
      exact (Finset.mem_union.mp (hHG hFℱ)).resolve_left hFH
    calc posetFreeCount n Q = #((posetFreeFamilies n Q).image φ) := by
          rw [posetFreeCount_def]
          exact (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(𝒞.biUnion fun p ↦ p.2.powerset.image fun S ↦ (p, S)) := Finset.card_le_card himg_sub
      _ ≤ ∑ p ∈ 𝒞, #(p.2.powerset.image fun S ↦ (p, S)) := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ 𝒞, #(p.2.powerset) := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ p ∈ 𝒞, 2 ^ #p.2 := Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset p.2
  have hQ_R : (posetFreeCount n Q : ℝ) ≤
      ∑ p ∈ 𝒞, (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) + ε / 2) * (n.choose (n / 2) : ℝ)) := by
    have h1 : (posetFreeCount n Q : ℝ) ≤ ∑ p ∈ 𝒞, (2 : ℝ) ^ (#p.2 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount_le
      simpa using this
    refine h1.trans (Finset.sum_le_sum fun p hp ↦ ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hQ_ht ▸ hG_le p hp)
  rw [Finset.sum_const, nsmul_eq_mul] at hQ_R
  have hch_nn : 0 ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
  calc (posetFreeCount n P : ℝ) ≤ (posetFreeCount n Q : ℝ) := Nat.cast_le.mpr hmono
    _ ≤ (#𝒞 : ℝ) * (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) + ε / 2) *
          (n.choose (n / 2) : ℝ)) := hQ_R
    _ ≤ (2 : ℝ) ^ (C₀ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
            (n.choose (n / 2) : ℝ)) *
          (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) + ε / 2) * (n.choose (n / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right h𝒞_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((C₀ * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
            (((posetHeight P - 1 : ℕ) : ℝ) + ε / 2)) * (n.choose (n / 2) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
    _ ≤ (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by linarith) hch_nn)

private lemma eventually_pow_le_posetFreeCount_of_le_posetLayerIndex
    {P : Type*} [PartialOrder P] [Finite P] [Nonempty P]
    {e : ℕ} (he : e ≤ posetLayerIndex P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (((e : ℝ) - ε) * (n.choose (n / 2) : ℝ)) ≤ (posetFreeCount n P : ℝ) := by
  have hk_ge : 1 ≤ e + 1 := Nat.succ_pos e
  have hlim : Tendsto (fun n : ℕ ↦ 4 * (((e + 1 : ℕ) : ℝ) ^ 3) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, 4 * (((e + 1 : ℕ) : ℝ) ^ 3) / (n : ℝ) ≤ ε :=
    (hlim.eventually (gt_mem_nhds hε)).mono fun n hn ↦ hn.le
  filter_upwards [eventually_ge_atTop (4 * (e + 1)), hsmall] with n hn4 hsmall_n
  have hfree : (consecutiveLayers n (n / 2) e : Set (Finset (Fin n))).IsPosetFree P :=
    isPosetFree_consecutiveLayers_of_le_posetLayerIndex he n (n / 2)
  have hpow_le : 2 ^ #(consecutiveLayers n (n / 2) e) ≤ posetFreeCount n P := by
    rw [posetFreeCount_def, ← Finset.card_powerset (consecutiveLayers n (n / 2) e)]
    refine Finset.card_le_card fun ℱ hℱ ↦ ?_
    rw [mem_posetFreeFamilies]
    exact hfree.anti fun X hX ↦ Finset.mem_coe.mpr
      (Finset.mem_powerset.mp hℱ (Finset.mem_coe.mp hX))
  have hcard_ge := card_consecutiveLayers_ge_sub_error n (e + 1) hk_ge hn4
  simp only [Nat.add_sub_cancel] at hcard_ge
  have hch_nn : 0 ≤ (n.choose (n / 2) : ℝ) := Nat.cast_nonneg _
  have h2R : (2 : ℝ) ^ (#(consecutiveLayers n (n / 2) e) : ℝ) ≤ (posetFreeCount n P : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow_le
  refine le_trans ?_ h2R
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  calc ((e : ℝ) - ε) * (n.choose (n / 2) : ℝ)
      ≤ ((e : ℝ) - 4 * (((e + 1 : ℕ) : ℝ) ^ 3) / (n : ℝ)) * (n.choose (n / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hch_nn
    _ ≤ (#(consecutiveLayers n (n / 2) e) : ℝ) := hcard_ge

private lemma posetSupersatCountingConjectureFor_of_bounds
    {P : Type*} [PartialOrder P] [Nonempty P]
    (hpos : 1 ≤ posetLayerIndex P)
    (hbounds : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 - ε) * (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ)) ≤
        (posetFreeCount n P : ℝ) ∧
      (posetFreeCount n P : ℝ) ≤
        (2 : ℝ) ^ ((1 + ε) * (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ))) :
    PosetSupersatCountingConjectureFor P := by
  rw [posetSupersatCountingConjectureFor_iff]
  let eR : ℝ := (posetLayerIndex P : ℝ)
  have heR_pos : 0 < eR := Nat.cast_pos.mpr hpos
  let o : ℕ → ℝ := fun n ↦
    Real.logb 2 (posetFreeCount n P : ℝ) / (eR * (n.choose (n / 2) : ℝ)) - 1
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbounds (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hd_pos : 0 < eR * (n.choose (n / 2) : ℝ) := mul_pos heR_pos hch_pos
    have hcnt_pos : (0 : ℝ) < (posetFreeCount n P : ℝ) :=
      Nat.cast_pos.mpr (posetFreeCount_pos n P)
    have hlog_eq : Real.logb 2 (posetFreeCount n P : ℝ) =
        (1 + o n) * eR * (n.choose (n / 2) : ℝ) := by
      dsimp [o, eR] at hd_pos ⊢
      field_simp [hd_pos.ne']
      ring
    have hpow_eq : (2 : ℝ) ^ ((1 + o n) * eR * (n.choose (n / 2) : ℝ)) =
        (posetFreeCount n P : ℝ) := by
      rw [← hlog_eq]; exact Real.rpow_logb (by norm_num) (by norm_num) hcnt_pos
    have hlo' : (1 - ε / 2) * (eR * (n.choose (n / 2) : ℝ)) ≤
        (1 + o n) * (eR * (n.choose (n / 2) : ℝ)) := by
      rw [← mul_assoc, ← mul_assoc]
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (hpow_eq ▸ hlo)
    have hhi' : (1 + o n) * (eR * (n.choose (n / 2) : ℝ)) ≤
        (1 + ε / 2) * (eR * (n.choose (n / 2) : ℝ)) := by
      rw [← mul_assoc, ← mul_assoc]
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (hpow_eq ▸ hhi)
    have hlo'' : 1 - ε / 2 ≤ 1 + o n := le_of_mul_le_mul_right hlo' hd_pos
    have hhi'' : 1 + o n ≤ 1 + ε / 2 := le_of_mul_le_mul_right hhi' hd_pos
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  · have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hd_pos : 0 < eR * (n.choose (n / 2) : ℝ) := mul_pos heR_pos hch_pos
    have hcnt_pos : (0 : ℝ) < (posetFreeCount n P : ℝ) :=
      Nat.cast_pos.mpr (posetFreeCount_pos n P)
    have hlog_eq : (1 + o n) * (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ) =
        Real.logb 2 (posetFreeCount n P : ℝ) := by
      dsimp [o, eR] at hd_pos ⊢
      field_simp [hd_pos.ne']
      ring
    rw [hlog_eq, Real.rpow_logb (by norm_num) (by norm_num) hcnt_pos]

/-- Two-sided asymptotic bounds on the number of $P$-free families: for any finite tree poset
$P$ of height $k$ and $\varepsilon > 0$, for all sufficiently large $n$,
$2^{((k - 1) - \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}} \le |\mathrm{Free}(n, P)| \le
2^{((k - 1) + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}}$. -/
theorem posetFreeCount_treePoset_bounds {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) - ε) * (n.choose (n / 2) : ℝ)) ≤
        (posetFreeCount n P : ℝ) ∧
      (posetFreeCount n P : ℝ) ≤
        (2 : ℝ) ^ ((((posetHeight P - 1 : ℕ) : ℝ) + ε) * (n.choose (n / 2) : ℝ)) := by
  have : Nonempty P := hP.nonempty
  have hlo := eventually_pow_le_posetFreeCount_of_le_posetLayerIndex
    (posetHeight_sub_one_le_posetLayerIndex P) hε
  have hhi := eventually_posetFreeCount_le_of_isTreePoset hP hε
  exact hlo.and hhi

/-- The poset counting asymptotic property `PosetSupersatCountingConjectureFor P` holds for
every finite tree poset $P$. -/
theorem posetSupersatCountingConjectureFor_of_isTreePoset {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    PosetSupersatCountingConjectureFor P := by
  have : Nonempty P := hP.nonempty
  have he_eq := posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset hP
  by_cases hk1 : posetHeight P = 1
  · rw [posetSupersatCountingConjectureFor_iff]
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun n ↦ ?_⟩
    rw [posetFreeCount_eq_one_of_posetHeight_eq_one hP hk1 n, he_eq, hk1]
    simp
  · have hk2 : 2 ≤ posetHeight P := by
      have := posetHeight_pos P
      omega
    have he1 : 1 ≤ posetLayerIndex P := by omega
    refine posetSupersatCountingConjectureFor_of_bounds he1 fun ε hε ↦ ?_
    let δ := ε * (posetLayerIndex P : ℝ)
    have hδ : 0 < δ := mul_pos hε (Nat.cast_pos.mpr he1)
    filter_upwards [posetFreeCount_treePoset_bounds hP hδ] with n ⟨hlo, hhi⟩
    rw [← he_eq] at hlo hhi
    constructor
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hlo
      dsimp [δ]; exact le_of_eq (by ring)
    · refine hhi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      dsimp [δ]; exact le_of_eq (by ring)

/-- Explicit asymptotic formula for the number of $P$-free set systems: for every finite tree
poset $P$ of height $k$, there exists $o(n) \to 0$ such that
$|\mathrm{Free}(n, P)| = 2^{(1 + o(n))(k - 1)\binom{n}{\lfloor n / 2 \rfloor}}$ for all $n$. -/
theorem posetFreeCount_treePoset_asymptotic {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ n : ℕ, (posetFreeCount n P : ℝ) =
        (2 : ℝ) ^ ((1 + o n) * ((posetHeight P - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ)) := by
  simpa [posetSupersatCountingConjectureFor_iff,
    posetLayerIndex_eq_posetHeight_sub_one_of_isTreePoset hP] using
    posetSupersatCountingConjectureFor_of_isTreePoset hP

/-- Subposet transfer for poset counting asymptotics: if $P$ is a finite nonempty poset and $Q$
is a finite tree poset of height $k$ containing $P$ as a weak subposet with $e(P) = k - 1$, then
`PosetSupersatCountingConjectureFor P` holds. -/
theorem posetSupersatCountingConjectureFor_of_isWeakSubposet_treePoset
    {P Q : Type*} [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q]
    (hQ : IsTreePoset Q) (hPQ : Order.IsWeakSubposet P Q)
    (he : posetLayerIndex P = posetHeight Q - 1) :
    PosetSupersatCountingConjectureFor P := by
  have : Nonempty Q := hQ.nonempty
  by_cases hk1 : posetHeight Q = 1
  · rw [posetSupersatCountingConjectureFor_iff]
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun n ↦ ?_⟩
    have h1 := posetFreeCount_pos n P
    have hle := posetFreeCount_mono_poset n hPQ
    have hQ1 := posetFreeCount_eq_one_of_posetHeight_eq_one hQ hk1 n
    have hcnt : posetFreeCount n P = 1 := by omega
    rw [hcnt, he, hk1]
    simp
  · have hk2 : 2 ≤ posetHeight Q := by
      have := posetHeight_pos Q
      omega
    have he1 : 1 ≤ posetLayerIndex P := by omega
    refine posetSupersatCountingConjectureFor_of_bounds he1 fun ε hε ↦ ?_
    let δ := ε * (posetLayerIndex P : ℝ)
    have hδ : 0 < δ := mul_pos hε (Nat.cast_pos.mpr he1)
    have hlo := eventually_pow_le_posetFreeCount_of_le_posetLayerIndex (P := P) le_rfl hδ
    have hhi := eventually_posetFreeCount_le_of_isTreePoset hQ hδ
    filter_upwards [hlo, hhi] with n hn_lo hn_hi
    constructor
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hn_lo
      dsimp [δ]; exact le_of_eq (by ring)
    · have hmono : (posetFreeCount n P : ℝ) ≤ (posetFreeCount n Q : ℝ) :=
        Nat.cast_le.mpr (posetFreeCount_mono_poset n hPQ)
      refine hmono.trans (hn_hi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
      rw [← he]
      dsimp [δ]; exact le_of_eq (by ring)

/-! ### Figure 1 application: `Order.BowtieFour` and `Order.PosetX` -/

/-- The four-element butterfly poset, reusing the canonical bowtie poset `Order.BowtieFour`
(`b0, b1 < t0, t1`). -/
public abbrev ButterflyPoset : Type := Order.BowtieFour

/-- The four-element bowtie poset `Order.BowtieFour` embeds as a weak subposet into the $X$ poset
`Order.PosetX` via `.b0 ↦ .a`, `.b1 ↦ .b`, `.t0 ↦ .g`, `.t1 ↦ .h`. -/
theorem isWeakSubposet_bowtieFour_posetX :
    Order.IsWeakSubposet Order.BowtieFour Order.PosetX := by
  let f : Order.BowtieFour → Order.PosetX
    | .b0 => .a
    | .b1 => .b
    | .t0 => .g
    | .t1 => .h
  refine ⟨f, fun x y h ↦ ?_, fun x y hxy ↦ ?_⟩
  · cases x <;> cases y <;> simp_all [f]
  · rw [Order.BowtieFour.le_iff] at hxy
    cases x <;> cases y <;>
      first | exact False.elim (by revert hxy; decide) | decide

/-- The butterfly poset embeds as a weak subposet into the $X$ poset `Order.PosetX`. -/
theorem isWeakSubposet_butterflyPoset_posetX :
    Order.IsWeakSubposet ButterflyPoset Order.PosetX :=
  isWeakSubposet_bowtieFour_posetX

private lemma posetX_hasse_adj_iff (u v : Order.PosetX) :
    (SimpleGraph.hasse Order.PosetX).Adj u v ↔
      (u = .a ∧ v = .c) ∨ (u = .c ∧ v = .a) ∨
      (u = .b ∧ v = .c) ∨ (u = .c ∧ v = .b) ∨
      (u = .c ∧ v = .g) ∨ (u = .g ∧ v = .c) ∨
      (u = .c ∧ v = .h) ∨ (u = .h ∧ v = .c) := by
  have hcov : ∀ x y : Order.PosetX, x ⋖ y ↔
      (x = .a ∧ y = .c) ∨ (x = .b ∧ y = .c) ∨ (x = .c ∧ y = .g) ∨ (x = .c ∧ y = .h) := by
    intro x y
    rw [covBy_iff_lt_and_eq_or_eq, lt_iff_le_and_ne]
    constructor
    · rintro ⟨⟨hle, hne⟩, hmid⟩
      cases x <;> cases y <;>
        first
          | exact False.elim (by revert hle hne; decide)
          | (exfalso; rcases hmid .c (by decide) (by decide) with h | h <;>
              exact absurd h (by decide))
          | simp
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨by decide, fun w hxw hwy ↦ ?_⟩ <;>
        · revert hxw hwy
          cases w <;> decide
  rw [SimpleGraph.hasse_adj, hcov u v, hcov v u]
  cases u <;> cases v <;> decide

/-- The $X$ poset `Order.PosetX` is a tree poset (`SimpleGraph.hasse Order.PosetX` is a tree). -/
theorem isTreePoset_posetX : IsTreePoset Order.PosetX := by
  rw [isTreePoset_iff, SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (SimpleGraph.hasse Order.PosetX).Connected := by
    have hreach_c : ∀ x : Order.PosetX, (SimpleGraph.hasse Order.PosetX).Reachable x .c := by
      intro x
      cases x with
      | a => exact ((posetX_hasse_adj_iff .a .c).mpr (by simp)).reachable
      | b => exact ((posetX_hasse_adj_iff .b .c).mpr (by simp)).reachable
      | c => exact SimpleGraph.Reachable.refl Order.PosetX.c
      | g => exact ((posetX_hasse_adj_iff .g .c).mpr (by simp)).reachable
      | h => exact ((posetX_hasse_adj_iff .h .c).mpr (by simp)).reachable
    exact SimpleGraph.Connected.mk fun x y ↦ (hreach_c x).trans (hreach_c y).symm
  refine ⟨hconn, ?_⟩
  let edgeFun : Fin 4 → (SimpleGraph.hasse Order.PosetX).edgeSet
    | 0 => ⟨s(.a, .c), (posetX_hasse_adj_iff .a .c).mpr (by simp)⟩
    | 1 => ⟨s(.b, .c), (posetX_hasse_adj_iff .b .c).mpr (by simp)⟩
    | 2 => ⟨s(.c, .g), (posetX_hasse_adj_iff .c .g).mpr (by simp)⟩
    | 3 => ⟨s(.c, .h), (posetX_hasse_adj_iff .c .h).mpr (by simp)⟩
  have hbij : Function.Bijective edgeFun := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact False.elim (by
            have hval := congrArg Subtype.val hij
            dsimp only [edgeFun] at hval
            revert hval; decide)
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj := (posetX_hasse_adj_iff u v).mp (by simpa using he)
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨0, Subtype.ext Sym2.eq_swap⟩
        · exact ⟨1, rfl⟩
        · exact ⟨1, Subtype.ext Sym2.eq_swap⟩
        · exact ⟨2, rfl⟩
        · exact ⟨2, Subtype.ext Sym2.eq_swap⟩
        · exact ⟨3, rfl⟩
        · exact ⟨3, Subtype.ext Sym2.eq_swap⟩
  have hedge : Nat.card (SimpleGraph.hasse Order.PosetX).edgeSet = 4 :=
    (Nat.card_congr (Equiv.ofBijective edgeFun hbij)).symm.trans (by simp)
  rw [hedge, Nat.card_eq_fintype_card, Order.PosetX.card_eq_five]

/-- Every maximal chain in `Order.PosetX` has cardinality $3$, so `Order.PosetX` is graded. -/
theorem isGradedPoset_posetX : IsGradedPoset Order.PosetX := by
  have hcard : ∀ C : Set Order.PosetX, IsMaxChain (· ≤ ·) C → C.ncard = 3 := by
    intro C hC
    have hc : Order.PosetX.c ∈ C := by
      by_contra hc
      have hch := hC.1.insert (a := Order.PosetX.c) fun y _ _ ↦ by
        cases y <;> first | exact Or.inl (by decide) | exact Or.inr (by decide)
      exact hc ((hC.2 hch (Set.subset_insert _ C)) ▸ Set.mem_insert _ C)
    have hab : Order.PosetX.a ∈ C ∨ Order.PosetX.b ∈ C := by
      by_contra! hnot
      have hch := hC.1.insert (a := Order.PosetX.a) fun y hy _ ↦ Or.inl (by
        cases y with
        | a => exact absurd hy hnot.1
        | b => exact absurd hy hnot.2
        | _ => decide)
      exact hnot.1 ((hC.2 hch (Set.subset_insert _ C)) ▸ Set.mem_insert _ C)
    have hgh : Order.PosetX.g ∈ C ∨ Order.PosetX.h ∈ C := by
      by_contra! hnot
      have hch := hC.1.insert (a := Order.PosetX.g) fun y hy _ ↦ Or.inr (by
        cases y with
        | g => exact absurd hy hnot.1
        | h => exact absurd hy hnot.2
        | _ => decide)
      exact hnot.1 ((hC.2 hch (Set.subset_insert _ C)) ▸ Set.mem_insert _ C)
    have hnot_ab : ¬ (Order.PosetX.a ∈ C ∧ Order.PosetX.b ∈ C) := fun ⟨ha, hb⟩ ↦ by
      rcases hC.1 ha hb (by decide) with h | h <;> exact absurd h (by decide)
    have hnot_gh : ¬ (Order.PosetX.g ∈ C ∧ Order.PosetX.h ∈ C) := fun ⟨hg, hh⟩ ↦ by
      rcases hC.1 hg hh (by decide) with h | h <;> exact absurd h (by decide)
    rcases hab with ha | hb <;> rcases hgh with hg | hh
    · have hb' : Order.PosetX.b ∉ C := fun hb' ↦ hnot_ab ⟨ha, hb'⟩
      have hh' : Order.PosetX.h ∉ C := fun hh' ↦ hnot_gh ⟨hg, hh'⟩
      have hCeq : C = ({Order.PosetX.a, .c, .g} : Set Order.PosetX) := by
        ext z; cases z <;> simp [ha, hb', hc, hg, hh']
      rw [hCeq, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    · have hb' : Order.PosetX.b ∉ C := fun hb' ↦ hnot_ab ⟨ha, hb'⟩
      have hg' : Order.PosetX.g ∉ C := fun hg' ↦ hnot_gh ⟨hg', hh⟩
      have hCeq : C = ({Order.PosetX.a, .c, .h} : Set Order.PosetX) := by
        ext z; cases z <;> simp [ha, hb', hc, hg', hh]
      rw [hCeq, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    · have ha' : Order.PosetX.a ∉ C := fun ha' ↦ hnot_ab ⟨ha', hb⟩
      have hh' : Order.PosetX.h ∉ C := fun hh' ↦ hnot_gh ⟨hg, hh'⟩
      have hCeq : C = ({Order.PosetX.b, .c, .g} : Set Order.PosetX) := by
        ext z; cases z <;> simp [ha', hb, hc, hg, hh']
      rw [hCeq, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    · have ha' : Order.PosetX.a ∉ C := fun ha' ↦ hnot_ab ⟨ha', hb⟩
      have hg' : Order.PosetX.g ∉ C := fun hg' ↦ hnot_gh ⟨hg', hh⟩
      have hCeq : C = ({Order.PosetX.b, .c, .h} : Set Order.PosetX) := by
        ext z; cases z <;> simp [ha', hb, hc, hg', hh]
      rw [hCeq, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  rw [isGradedPoset_def]
  exact fun C₁ C₂ h₁ h₂ ↦ (hcard C₁ h₁).trans (hcard C₂ h₂).symm

/-- The $X$ poset `Order.PosetX` is not a chain (for instance, `a` and `b` are incomparable). -/
theorem not_isChain_posetX : ¬ IsChain (· ≤ ·) (Set.univ : Set Order.PosetX) := by
  intro hch
  rcases hch (Set.mem_univ Order.PosetX.a) (Set.mem_univ Order.PosetX.b) (by decide) with h | h <;>
    exact absurd h (by decide)

/-- The $X$ poset `Order.PosetX` has height $3$. -/
theorem posetHeight_posetX : posetHeight Order.PosetX = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight Order.PosetX
    rw [← hcard]
    have hnot_ab : ¬ (Order.PosetX.a ∈ C ∧ Order.PosetX.b ∈ C) := fun ⟨ha, hb⟩ ↦ by
      rcases hC ha hb (by decide) with h | h <;> exact absurd h (by decide)
    have hnot_gh : ¬ (Order.PosetX.g ∈ C ∧ Order.PosetX.h ∈ C) := fun ⟨hg, hh⟩ ↦ by
      rcases hC hg hh (by decide) with h | h <;> exact absurd h (by decide)
    classical
    let F : Finset Order.PosetX := C.toFinite.toFinset
    have hF_card : F.card = C.ncard := (Set.ncard_eq_toFinset_card C (Set.toFinite C)).symm
    have hle3 : F.card ≤ 3 := by
      let S₁ : Finset Order.PosetX := {.a, .b}
      let S₂ : Finset Order.PosetX := {.c}
      let S₃ : Finset Order.PosetX := {.g, .h}
      have hsub : F ⊆ S₁ ∪ S₂ ∪ S₃ := fun x _ ↦ by cases x <;> simp [S₁, S₂, S₃]
      have h1 : (F ∩ S₁).card ≤ 1 := by
        by_contra! hgt
        have hS₁ : S₁.card = 2 := by decide
        have hsub1 : S₁ ⊆ F ∩ S₁ :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.subset
        exact hnot_ab ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp
            (hsub1 (by simp [S₁] : Order.PosetX.a ∈ S₁))).1,
          (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp
            (hsub1 (by simp [S₁] : Order.PosetX.b ∈ S₁))).1⟩
      have h2 : (F ∩ S₂).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simp [S₂])
      have h3 : (F ∩ S₃).card ≤ 1 := by
        by_contra! hgt
        have hS₃ : S₃.card = 2 := by decide
        have hsub3 : S₃ ⊆ F ∩ S₃ :=
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.subset
        exact hnot_gh ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp
            (hsub3 (by simp [S₃] : Order.PosetX.g ∈ S₃))).1,
          (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp
            (hsub3 (by simp [S₃] : Order.PosetX.h ∈ S₃))).1⟩
      have hun : F = (F ∩ S₁) ∪ (F ∩ S₂) ∪ (F ∩ S₃) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]; constructor
        · intro hx
          rcases Finset.mem_union.mp (hsub hx) with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1' | h2'
            · exact Or.inl (Or.inl ⟨hx, h1'⟩)
            · exact Or.inl (Or.inr ⟨hx, h2'⟩)
          · exact Or.inr ⟨hx, h3⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      rw [hun]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add h1 h2)) h3)
    exact hF_card ▸ hle3
  · have hch : IsChain (· ≤ ·) ({Order.PosetX.a, .c, .g} : Set Order.PosetX) :=
      fun x hx y hy _ ↦ by
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact Or.inl (by decide) | exact Or.inr (by decide)
    have hcard : ({Order.PosetX.a, .c, .g} : Set Order.PosetX).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
    exact hcard ▸ ncard_le_posetHeight_of_isChain hch

/-- Joint-hypothesis non-vacuity witness for `IsGradedChainCover` on the non-chain $5$-vertex
graded tree poset `Order.PosetX` (`ℓ ≥ 2`). -/
theorem exists_isGradedChainCover_witness :
    ∃ (ℓ : ℕ) (C : Fin ℓ → Set Order.PosetX),
      IsGradedChainCover Order.PosetX C ∧ 2 ≤ ℓ ∧
        ¬ IsChain (· ≤ ·) (Set.univ : Set Order.PosetX) := by
  obtain ⟨ℓ, C, hC⟩ := exists_graded_chain_cover isTreePoset_posetX isGradedPoset_posetX
  have hℓ2 : 2 ≤ ℓ := by
    by_contra! hlt
    have hℓ1 : ℓ = 1 := by have := hC.one_le_len; omega
    subst hℓ1
    have huniv : C 0 = Set.univ := by
      ext u; simp [← hC.iUnion_eq_univ]
    exact not_isChain_posetX (huniv ▸ (hC.isMaxChain 0).isChain)
  exact ⟨ℓ, C, hC, hℓ2, not_isChain_posetX⟩

/-- Non-degenerate joint-hypothesis witness for `IsUpwardLeafBranch`,
`leaf_removal_of_isUpwardLeafBranch`, and `exists_leaf_interval_removal` on the $5$-element
graded non-chain tree poset `Order.PosetX`: `(v, b, u) = (.a, .a, .c)`. -/
theorem exists_isUpwardLeafBranch_witness :
    ∃ v m u : Order.PosetX,
      Nontrivial Order.PosetX ∧ IsTreePoset Order.PosetX ∧ IsGradedPoset Order.PosetX ∧
      ¬ IsChain (· ≤ ·) (Set.univ : Set Order.PosetX) ∧
      IsUpwardLeafBranch v m u := by
  have hnb_a : (SimpleGraph.hasse Order.PosetX).neighborSet .a = {.c} := by
    ext y
    rw [SimpleGraph.mem_neighborSet, posetX_hasse_adj_iff .a y, Set.mem_singleton_iff]
    cases y <;> decide
  have hac_cov : (Order.PosetX.a : Order.PosetX) ⋖ .c :=
    (SimpleGraph.hasse_adj.mp ((posetX_hasse_adj_iff .a .c).mpr (by simp))).elim
      id (fun h ↦ absurd h.lt (by decide))
  have hbc_cov : (Order.PosetX.b : Order.PosetX) ⋖ .c :=
    (SimpleGraph.hasse_adj.mp ((posetX_hasse_adj_iff .b .c).mpr (by simp))).elim
      id (fun h ↦ absurd h.lt (by decide))
  refine ⟨.a, .a, .c, inferInstance, isTreePoset_posetX, isGradedPoset_posetX,
    not_isChain_posetX, ?_⟩
  rw [isUpwardLeafBranch_def]
  refine ⟨le_rfl, hac_cov, ?_, fun x hx y _ hxy ↦ ?_,
    ⟨.b, fun hb ↦ absurd (hb.1 : Order.PosetX.a ≤ .b) (by decide), hbc_cov⟩⟩
  · rw [Nat.card_coe_set_eq, hnb_a, Set.ncard_singleton]
  · have hxa : x = .a := le_antisymm hx.2 hx.1
    subst hxa
    rw [posetX_hasse_adj_iff .a y] at hxy
    refine ⟨rfl, ?_⟩
    cases y <;> simp_all

/-- The extremal layer parameter of `Order.BowtieFour` is $e(\mathrm{BowtieFour}) = 2$. -/
theorem posetLayerIndex_bowtieFour : posetLayerIndex Order.BowtieFour = 2 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    have h3 : 3 ≤ posetLayerIndex Order.BowtieFour := hgt
    have hfree := isPosetFree_consecutiveLayers_of_le_posetLayerIndex h3 3 1
    let f : Order.BowtieFour → Finset (Fin 3)
      | .b0 => {0}
      | .b1 => {1}
      | .t0 => {0, 1}
      | .t1 => {0, 1, 2}
    obtain ⟨x, hx⟩ := Set.isPosetFree_iff.mp hfree f
      (fun x y h ↦ by
        cases x <;> cases y <;> first | rfl | exact False.elim (by revert h; decide))
      (fun x y hxy ↦ by
        rw [Order.BowtieFour.le_iff] at hxy
        cases x <;> cases y <;>
          first | exact False.elim (by revert hxy; decide) | decide)
    exact hx (Finset.mem_coe.mpr (by cases x <;> simp [f]))
  · rw [le_posetLayerIndex_iff]
    intro n r
    rw [Set.isPosetFree_iff]
    intro f hinj hmono
    by_contra! hmem
    have hlt_b0t0 : f .b0 ⊂ f .t0 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hmono (by simp [Order.BowtieFour.le_iff]), fun h ↦ absurd (hinj h) (by decide)⟩
    have hlt_b0t1 : f .b0 ⊂ f .t1 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hmono (by simp [Order.BowtieFour.le_iff]), fun h ↦ absurd (hinj h) (by decide)⟩
    have hlt_b1t0 : f .b1 ⊂ f .t0 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hmono (by simp [Order.BowtieFour.le_iff]), fun h ↦ absurd (hinj h) (by decide)⟩
    have hlt_b1t1 : f .b1 ⊂ f .t1 := Finset.ssubset_iff_subset_ne.mpr
      ⟨hmono (by simp [Order.BowtieFour.le_iff]), fun h ↦ absurd (hinj h) (by decide)⟩
    have hb0_mem := mem_consecutiveLayers.mp (Finset.mem_coe.mp (hmem .b0))
    have hb1_mem := mem_consecutiveLayers.mp (Finset.mem_coe.mp (hmem .b1))
    have ht0_mem := mem_consecutiveLayers.mp (Finset.mem_coe.mp (hmem .t0))
    have ht1_mem := mem_consecutiveLayers.mp (Finset.mem_coe.mp (hmem .t1))
    have hb0_card : #(f .b0) = r := by
      have := Finset.card_lt_card hlt_b0t0; omega
    have hb1_card : #(f .b1) = r := by
      have := Finset.card_lt_card hlt_b1t0; omega
    have ht0_card : #(f .t0) = r + 1 := by
      have := Finset.card_lt_card hlt_b0t0; omega
    have ht1_card : #(f .t1) = r + 1 := by
      have := Finset.card_lt_card hlt_b0t1; omega
    have ht0t1_ne : f .t0 ≠ f .t1 := fun h ↦ absurd (hinj h) (by decide)
    have ht0t1_inter_lt : #(f .t0 ∩ f .t1) < r + 1 := by
      rw [← ht0_card]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq ↦ ht0t1_ne ?_⟩)
      exact Finset.eq_of_subset_of_card_le
        (heq ▸ Finset.inter_subset_right) (by omega)
    have hb0_eq : f .b0 = f .t0 ∩ f .t1 := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hlt_b0t0.subset hlt_b0t1.subset) (by omega)
    have hb1_eq : f .b1 = f .t0 ∩ f .t1 := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hlt_b1t0.subset hlt_b1t1.subset) (by omega)
    exact absurd (hinj (hb0_eq.trans hb1_eq.symm)) (by decide)

/-- The extremal layer parameter of the butterfly poset is $e(B) = 2$. -/
theorem posetLayerIndex_butterflyPoset : posetLayerIndex ButterflyPoset = 2 :=
  posetLayerIndex_bowtieFour

/-- `PosetSupersatCountingConjectureFor` holds for `Order.BowtieFour`, yielding
$2^{(2 + o(1))\binom{n}{\lfloor n / 2 \rfloor}}$ bowtie-free set systems in $2^{[n]}$. -/
theorem posetSupersatCountingConjectureFor_bowtieFour :
    PosetSupersatCountingConjectureFor Order.BowtieFour :=
  posetSupersatCountingConjectureFor_of_isWeakSubposet_treePoset
    isTreePoset_posetX isWeakSubposet_bowtieFour_posetX
    (by rw [posetLayerIndex_bowtieFour, posetHeight_posetX])

/-- `PosetSupersatCountingConjectureFor` holds for `ButterflyPoset`, yielding
$2^{(2 + o(1))\binom{n}{\lfloor n / 2 \rfloor}}$ butterfly-free set systems in $2^{[n]}$. -/
theorem posetSupersatCountingConjectureFor_butterflyPoset :
    PosetSupersatCountingConjectureFor ButterflyPoset :=
  posetSupersatCountingConjectureFor_bowtieFour

/-- `PosetSupersatCountingConjectureFor` holds for the $X$ poset `Order.PosetX`. -/
theorem posetSupersatCountingConjectureFor_posetX :
    PosetSupersatCountingConjectureFor Order.PosetX :=
  posetSupersatCountingConjectureFor_of_isTreePoset isTreePoset_posetX

/-- Concrete non-chain witness for `katonaTarjanConjectureFor_isTreePoset_mul_one_add` on
`Order.PosetX`. -/
theorem katonaTarjanConjectureFor_posetX_mul_one_add :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ n : ℕ, (Finset.posetEx n Order.PosetX : ℝ) =
        ((posetHeight Order.PosetX - 1 : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) * (1 + o n) :=
  katonaTarjanConjectureFor_isTreePoset_mul_one_add isTreePoset_posetX

/-- Concrete non-chain witness for `satisfiesBukhConjecture_of_isTreePoset` on
`Order.PosetX`. -/
theorem satisfiesBukhConjecture_posetX :
    Finset.SatisfiesBukhConjecture Order.PosetX :=
  satisfiesBukhConjecture_of_isTreePoset isTreePoset_posetX

end Papers.arxiv_2405_09635
