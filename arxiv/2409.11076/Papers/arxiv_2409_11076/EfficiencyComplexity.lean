module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dawes, "Selective algorithm processing
   of subset sum distributions", arXiv:2409.11076, https://arxiv.org/abs/2409.11076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11076.OnlineDrivers
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Efficiency Metrics, Local DP/SDP Tradeoff, Space & Time Complexity Analysis

This module formalizes the efficiency metrics, local DP/SDP tradeoff, space complexity, and
conditional/structural time complexity analyses from Sections 1, 3, 4, and 5.2 of Nick Dawes,
*"Selective Algorithm Processing of Subset Sum Distributions"* (`arXiv:2409.11076`):

- Global algorithm efficiency `e = min(T / z, 1)` (`main.tex:16,35`) and its exact relationship to
  total subset-sum evaluations `z`.
- Bin-level efficiency `e* = a / b`, deterministic DP/SDP selection optimality, and an exact
  finite uniform-random subset expectation proof via `Finset.powersetCard` establishing the
  `e*_DP = 1 - q`, `e*_SDP = p`, and homogeneous `max(p, 1 - p) ≥ 1/2` tradeoff (`main.tex:39`).
- Unconditional `O(max(T, n))` space complexity bound (`main.tex:20,41`).
- Unconditional initialization `O(max(T, n))`, sorting `O(n log n) ⊆ O(n^2)`, bin-management
  `O(n^2)`, and conditional `O(max(T, n^2))` total complexity under an efficiency floor `e ≥ ε`
  (`main.tex:15,20,41`), including `runCombined_conditional_time_bound` binding the actual
  instrumented `binOps`, `ipscdWork`, `partWork`, and `totalConsidered` of `runCombinedExec`.
- Fixed bin-size `Ω(nT / l)` bin-management lower bound (`main.tex:198`).
- All-even bin-saturation theorem explaining mathematically why IPSCD (§4.1) is needed
  (`main.tex:143,150`).

## Main definitions

- `efficiency`, `binEfficiency`: global and bin-level efficiency metrics over `ℚ`.
- `SelectiveState.spaceWords`: total memory footprint in words across arrays, bins, and lists.
- `initWork`, `sortWork`, `totalWork`: explicit operation-count model matching
  `main.tex:41,145,154`.

## Main results

- `work_le_of_efficiency_ge` and `selective_maximizes_binEfficiency`.
- `sum_card_inter_powersetCard` and `uniform_avg_dp_sdp_efficiency`: exact finite uniform-subset
  average DP/SDP bin efficiency and `≥ 1/2` bound under homogeneous local density.
- `efficiency_ge_of_step_efficiency_ge`: global aggregation from per-step efficiency `≥ ε`.
- `spaceWords_bound_linear_max`: unconditional `O(max(T, n))` space bound.
- `conditional_time_bound_max_T_nsq`, `runSelective_conditional_time_bound`, and
  `runCombined_conditional_time_bound`: conditional `O(max(T, n^2))` bounds given `e ≥ ε`.
- `fixed_bin_size_overhead`: `n * (T / l)` bin-management overhead for fixed bin size `l`.
- `all_even_bin_saturation_collapse` and `all_even_bin_saturation_state_collapse`: all-even
  inputs leave `≥ l / 2` uncomputed odd sums in every even-width non-last bin and collapse
  actual newly created candidate counts and `e*` to `0` on saturated target bins.
-/

public section

namespace Papers.arxiv_2409_11076

/-! ### Global efficiency `e = min(T / z, 1)` (§1, §3) -/

/-- Global computing efficiency `e = min(T / z, 1)` of a subset-sum system computing `z` candidate
subset sums for target `T` (`main.tex:16,35`). -/
@[expose] def efficiency (T z : ℕ) : ℚ :=
  min ((T : ℚ) / (z : ℚ)) 1

theorem efficiency_pos_and_le_one {T z : ℕ} (hT : 0 < T) (hz : 0 < z) :
    0 < efficiency T z ∧ efficiency T z ≤ 1 := by
  unfold efficiency
  refine ⟨lt_min ?_ zero_lt_one, min_le_right _ _⟩
  exact div_pos (Nat.cast_pos.2 hT) (Nat.cast_pos.2 hz)

/-- Characterization of a lower bound `ε ≤ efficiency T z` for `ε ≤ 1` and `0 < z`. -/
theorem efficiency_ge_iff {T z : ℕ} {ε : ℚ} (hε1 : ε ≤ 1) (hz : 0 < z) :
    ε ≤ efficiency T z ↔ ε * (z : ℚ) ≤ (T : ℚ) := by
  unfold efficiency
  have hzPos : (0 : ℚ) < (z : ℚ) := Nat.cast_pos.2 hz
  rw [le_min_iff, le_div_iff₀ hzPos]
  exact ⟨fun h => h.1, fun h => ⟨h, hε1⟩⟩

/-- Zero-duplicate regime (`main.tex:35`): if `0 < z ≤ T`, then `e = 1`. -/
theorem efficiency_eq_one_of_le {T z : ℕ} (hz : 0 < z) (hle : z ≤ T) :
    efficiency T z = 1 := by
  unfold efficiency
  apply min_eq_right
  have hzPos : (0 : ℚ) < (z : ℚ) := Nat.cast_pos.2 hz
  rw [le_div_iff₀ hzPos, one_mul]
  exact_mod_cast hle

/-- Classic `O(nT)` DP regime (`main.tex:35`): computing `n * T` sums (`n` duplicates per sum)
yields exact efficiency `e = 1 / n`. -/
theorem efficiency_classic_dp {T n : ℕ} (hT : 0 < T) (hn : 0 < n) :
    efficiency T (n * T) = 1 / (n : ℚ) := by
  unfold efficiency
  have hTne : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hT)
  have hnNe : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
  have hdiv : (T : ℚ) / ((n * T : ℕ) : ℚ) = 1 / (n : ℚ) := by
    rw [Nat.cast_mul, div_eq_div_iff (mul_ne_zero hnNe hTne) hnNe]
    ring
  rw [hdiv]
  apply min_eq_left
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  exact div_le_one_of_le₀ hn1 (by positivity)

/-- Efficiency-to-work implication (`main.tex:16,35,39`): if `e ≥ ε > 0` (with `z > 0`), then total
candidate evaluations satisfy `z ≤ T / ε`. -/
theorem work_le_of_efficiency_ge {T z : ℕ} {ε : ℚ} (hz : 0 < z) (hε : 0 < ε)
    (he : ε ≤ efficiency T z) :
    (z : ℚ) ≤ (T : ℚ) / ε := by
  have hzPos : (0 : ℚ) < (z : ℚ) := Nat.cast_pos.2 hz
  have hle : ε ≤ (T : ℚ) / (z : ℚ) := le_trans he (min_le_left _ _)
  have hmul : ε * (z : ℚ) ≤ (T : ℚ) := (le_div_iff₀ hzPos).1 hle
  rw [le_div_iff₀ hε]
  linarith

/-- Half-efficiency threshold (`main.tex:39`): `e > 1/2` implies `z < 2T` (`O(T)` value
processing). -/
theorem work_lt_two_mul_of_efficiency_gt_half {T z : ℕ} (hz : 0 < z)
    (he : (1 / 2 : ℚ) < efficiency T z) :
    (z : ℚ) < 2 * (T : ℚ) := by
  have hzPos : (0 : ℚ) < (z : ℚ) := Nat.cast_pos.2 hz
  have hlt : (1 / 2 : ℚ) < (T : ℚ) / (z : ℚ) := lt_of_lt_of_le he (min_le_left _ _)
  have hmul : (1 / 2 : ℚ) * (z : ℚ) < (T : ℚ) := (lt_div_iff₀ hzPos).1 hlt
  linarith

/-! ### Bin-level efficiency `e* = a / b` & uniform-random DP/SDP tradeoff (§3, `main.tex:39`) -/

/-- Bin-level efficiency `e* = a / b` when `a` new sums are created out of `b` candidate sums
considered (`main.tex:39`). -/
@[expose] def binEfficiency (a b : ℕ) : ℚ :=
  (a : ℚ) / (b : ℚ)

/-- **Deterministic DP/SDP selection optimality** (`main.tex:39,122`): when DP considers `c₁ > 0`
sums, SDP considers `c₂ > 0` sums, and both create the same number `a` of new subset sums (as
proved in `sdp_exact_eq_dp_new_sums`), choosing DP iff `c₁ < c₂` achieves the exact maximum
bin-level efficiency `max(a / c₁, a / c₂)`. -/
theorem selective_maximizes_binEfficiency {a c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    binEfficiency a (if c₁ < c₂ then c₁ else c₂) =
      max (binEfficiency a c₁) (binEfficiency a c₂) := by
  unfold binEfficiency
  have hc₁Q : (0 : ℚ) < (c₁ : ℚ) := Nat.cast_pos.2 hc₁
  have hc₂Q : (0 : ℚ) < (c₂ : ℚ) := Nat.cast_pos.2 hc₂
  have haQ : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  split_ifs with hlt
  · symm
    apply max_eq_left
    exact div_le_div_of_nonneg_left haQ hc₁Q (by exact_mod_cast le_of_lt hlt)
  · symm
    apply max_eq_right
    exact div_le_div_of_nonneg_left haQ hc₂Q (by exact_mod_cast (by omega : c₂ ≤ c₁))

/-- **Exact finite uniform-subset intersection sum**: for a bin `B` of size `l`, any fixed
computed subset `C ⊆ B`, and any uncomputed subset size `u` with `1 ≤ u ≤ l`, summing `|C ∩ U|`
over all `u`-element subsets `U ⊆ B` yields `|C| * choose (l - 1) (u - 1)`. -/
theorem sum_card_inter_powersetCard {B C : Finset ℕ} {u : ℕ}
    (hCB : C ⊆ B) (hu1 : 1 ≤ u) :
    ∑ U ∈ B.powersetCard u, (C ∩ U).card = C.card * Nat.choose (B.card - 1) (u - 1) := by
  have hrew : ∀ U ∈ B.powersetCard u,
      (C ∩ U).card = ∑ x ∈ C, if x ∈ U then 1 else 0 := by
    intro U _
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ x ∈ C,
      (∑ U ∈ B.powersetCard u, if x ∈ U then 1 else 0) = Nat.choose (B.card - 1) (u - 1) := by
    intro x hx
    rw [Finset.sum_boole]
    have hfilt : (B.powersetCard u).filter (fun U => x ∈ U) =
        (B.powersetCard u).filter (({x} : Finset ℕ) ⊆ ·) := by
      ext U
      simp [Finset.singleton_subset_iff]
    rw [Nat.cast_id, hfilt]
    have hsub : ({x} : Finset ℕ) ⊆ B := Finset.singleton_subset_iff.2 (hCB hx)
    have hcard := Finset.card_filter_powersetCard_subset {x} B u hsub (by simpa using hu1)
    simpa using hcard
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- **Exact uniform-random expected new sums** (`main.tex:39`): averaging `|C ∩ U|` uniformly over
all `choose l u` uncomputed subsets `U ⊆ B` of size `u` gives `|C| * u / l`. -/
theorem uniform_avg_new_sums {B C : Finset ℕ} {u : ℕ}
    (hCB : C ⊆ B) (hB : 0 < B.card) (hu1 : 1 ≤ u) (huB : u ≤ B.card) :
    ((∑ U ∈ B.powersetCard u, (C ∩ U).card : ℕ) : ℚ) / ((B.powersetCard u).card : ℚ) =
      ((C.card : ℚ) * (u : ℚ)) / (B.card : ℚ) := by
  rw [sum_card_inter_powersetCard hCB hu1, Finset.card_powersetCard]
  have hchoosePos : 0 < Nat.choose B.card u := Nat.choose_pos huB
  have hchooseNe : ((Nat.choose B.card u : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ne_of_gt hchoosePos)
  have hBne : (B.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hB)
  have hidNat : B.card * Nat.choose (B.card - 1) (u - 1) = u * Nat.choose B.card u := by
    cases hB_eq : B.card with
    | zero => omega
    | succ l' =>
      cases hu_eq : u with
      | zero => omega
      | succ u' =>
        simp only [Nat.add_sub_cancel]
        have h := Nat.add_one_mul_choose_eq l' u'
        linarith
  have hidQ : (B.card : ℚ) * (Nat.choose (B.card - 1) (u - 1) : ℚ) =
      (u : ℚ) * (Nat.choose B.card u : ℚ) := by
    exact_mod_cast hidNat
  rw [Nat.cast_mul]
  rw [div_eq_div_iff hchooseNe hBne]
  calc (C.card : ℚ) * (Nat.choose (B.card - 1) (u - 1) : ℚ) * (B.card : ℚ)
      = (C.card : ℚ) * ((B.card : ℚ) * (Nat.choose (B.card - 1) (u - 1) : ℚ)) := by ring
    _ = (C.card : ℚ) * ((u : ℚ) * (Nat.choose B.card u : ℚ)) := by rw [hidQ]
    _ = (C.card : ℚ) * (u : ℚ) * (Nat.choose B.card u : ℚ) := by ring

/-- **Local DP vs. SDP efficiency tradeoff under uniform random bin distributions** (`main.tex:39`):
for a bin `B` of size `l > 0`, source computed set `C ⊆ B` (`0 < |C| ≤ l`, density `p = |C|/l`),
and uniform target uncomputed set `U ⊆ B` of size `u` (`0 < u ≤ l`, target computed density
`q = 1 - u/l`):
1. Average DP efficiency is `u / l = 1 - q`.
2. Average SDP efficiency is `|C| / l = p`.
3. Selecting DP iff `|C| < u` achieves `max(p, 1 - q)`.
4. Under homogeneous local density (`|C| + u = l`, i.e., `p = q`), this selected efficiency is
   `≥ 1/2`, and strictly `> 1/2` whenever `p ≠ 1/2`. -/
theorem uniform_avg_dp_sdp_efficiency {B C : Finset ℕ} {u : ℕ}
    (hCB : C ⊆ B) (hC : 0 < C.card) (hu1 : 1 ≤ u) (huB : u ≤ B.card) :
    let avgNew := ((∑ U ∈ B.powersetCard u, (C ∩ U).card : ℕ) : ℚ) /
      ((B.powersetCard u).card : ℚ)
    let p : ℚ := (C.card : ℚ) / (B.card : ℚ)
    let q : ℚ := 1 - (u : ℚ) / (B.card : ℚ)
    avgNew / (C.card : ℚ) = 1 - q ∧
      avgNew / (u : ℚ) = p ∧
      avgNew / ((if C.card < u then C.card else u : ℕ) : ℚ) = max p (1 - q) ∧
      (C.card + u = B.card → (1 / 2 : ℚ) ≤ max p (1 - q) ∧
        (p ≠ 1 / 2 → (1 / 2 : ℚ) < max p (1 - q))) := by
  have hB : 0 < B.card := lt_of_lt_of_le (by omega : 0 < u) huB
  have havg := uniform_avg_new_sums hCB hB hu1 huB
  have hCne : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hC)
  have huNe : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hBpos : (0 : ℚ) < (B.card : ℚ) := Nat.cast_pos.2 hB
  dsimp only
  rw [havg]
  have hBne : (B.card : ℚ) ≠ 0 := ne_of_gt hBpos
  have hdp : ((C.card : ℚ) * (u : ℚ)) / (B.card : ℚ) / (C.card : ℚ) =
      1 - (1 - (u : ℚ) / (B.card : ℚ)) := by
    have h1 : ((C.card : ℚ) * (u : ℚ)) / (B.card : ℚ) / (C.card : ℚ) =
        (u : ℚ) / (B.card : ℚ) := by
      rw [div_div, mul_comm (B.card : ℚ) (C.card : ℚ), mul_div_mul_left _ _ hCne]
    linarith
  have hsdp : ((C.card : ℚ) * (u : ℚ)) / (B.card : ℚ) / (u : ℚ) =
      (C.card : ℚ) / (B.card : ℚ) := by
    rw [div_div, mul_div_mul_right _ _ huNe]
  refine ⟨hdp, hsdp, ?_, ?_⟩
  · split_ifs with hlt
    · rw [hdp]
      symm
      apply max_eq_right
      have hCu : (C.card : ℚ) ≤ (u : ℚ) := by exact_mod_cast le_of_lt hlt
      have hdiv := div_le_div_of_nonneg_right hCu (le_of_lt hBpos)
      linarith
    · rw [hsdp]
      symm
      apply max_eq_left
      have huC : (u : ℚ) ≤ (C.card : ℚ) := by exact_mod_cast (by omega : u ≤ C.card)
      have hdiv := div_le_div_of_nonneg_right huC (le_of_lt hBpos)
      linarith
  · intro hsum
    have hsumQ : (C.card : ℚ) + (u : ℚ) = (B.card : ℚ) := by exact_mod_cast hsum
    have h1q : 1 - (1 - (u : ℚ) / (B.card : ℚ)) = 1 - (C.card : ℚ) / (B.card : ℚ) := by
      have hadd : (C.card : ℚ) / (B.card : ℚ) + (u : ℚ) / (B.card : ℚ) = 1 := by
        rw [← add_div, hsumQ, div_self hBne]
      linarith
    rw [h1q]
    constructor
    · by_cases hhalf : (1 / 2 : ℚ) ≤ (C.card : ℚ) / (B.card : ℚ)
      · exact le_trans hhalf (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    · intro hne
      by_cases hhalf : (1 / 2 : ℚ) < (C.card : ℚ) / (B.card : ℚ)
      · exact lt_of_lt_of_le hhalf (le_max_left _ _)
      · have hlt : (C.card : ℚ) / (B.card : ℚ) < 1 / 2 :=
          lt_of_le_of_ne (le_of_not_gt hhalf) hne
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Sharpness remark for heterogeneous bin densities (`main.tex:39,204`): when source density
`p = 1/10` and target density `q = 9/10`, BOTH DP (`1 - q = 1/10`) and SDP (`p = 1/10`) fall
below `1/2`, illustrating why the `e > 1/2` argument relies on locally uniform bin densities. -/
theorem unequal_density_below_half :
    let p : ℚ := 1 / 10
    let q : ℚ := 9 / 10
    max p (1 - q) < 1 / 2 := by
  norm_num

/-- **Global efficiency aggregation theorem** (`main.tex:39`): if steps `i ∈ I` produce `a i`
pairwise disjoint new sums (so `∑ a i ≤ T`) out of `b i` considered sums with per-step efficiency
`ε * b i ≤ a i` (`0 < ε ≤ 1`, total `z = ∑ b i > 0`), then global efficiency satisfies
`ε ≤ efficiency T z`. -/
theorem efficiency_ge_of_step_efficiency_ge {ι : Type*} (I : Finset ι) (a b : ι → ℕ)
    {T : ℕ} {ε : ℚ} (hε1 : ε ≤ 1)
    (hsumA : ∑ i ∈ I, a i ≤ T)
    (hz : 0 < ∑ i ∈ I, b i)
    (hstep : ∀ i ∈ I, ε * (b i : ℚ) ≤ (a i : ℚ)) :
    ε ≤ efficiency T (∑ i ∈ I, b i) := by
  unfold efficiency
  refine le_min ?_ hε1
  have hzPos : (0 : ℚ) < ((∑ i ∈ I, b i : ℕ) : ℚ) := Nat.cast_pos.2 hz
  rw [le_div_iff₀ hzPos]
  calc ε * ((∑ i ∈ I, b i : ℕ) : ℚ)
      = ∑ i ∈ I, ε * (b i : ℚ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ i ∈ I, (a i : ℚ) := Finset.sum_le_sum hstep
    _ = ((∑ i ∈ I, a i : ℕ) : ℚ) := by rw [Nat.cast_sum]
    _ ≤ (T : ℚ) := by exact_mod_cast hsumA

/-! ### Unconditional space complexity `O(max(T, n))` (§1, §3, `main.tex:20,41`) -/

/-- Exact memory footprint (in machine words) of the selective algorithm state (`main.tex:41,145`):
- `T` words for array `s`,
- `2 * T` words for the fixed-array doubly linked list (`prev` and `next`),
- `T` words for optional partition copy `sA`,
- `recent.length` words for the RVDP list `h`,
- `∑ j, ((bins j).computed.length + 5)` words for bin arrays and per-bin summary fields,
- `n` words for the input value array `v`. -/
@[expose] def SelectiveState.spaceWords (cfg : BinConfig) (n : ℕ) (st : SelectiveState cfg) : ℕ :=
  4 * cfg.target + st.recent.length +
    (∑ j : Fin cfg.numBins, ((st.bins j).computed.length + 5)) + n

/-- **Headline Theorem 7 (Unconditional `O(max(T, n))` space complexity)** (`main.tex:20,41`):
for any valid selective state with `g ≤ kBin * n` bins, total word memory satisfies
`spaceWords ≤ 6 * T + (5 * kBin + 1) * n ≤ (5 * kBin + 7) * max T n` (in particular `≤ 17 * max T n`
for the paper's `kBin = 2`). -/
theorem spaceWords_bound_linear_max {cfg : BinConfig} {v : List ℕ} {k n kBin : ℕ}
    {activeUniv : Finset ℕ} {st : SelectiveState cfg}
    (hst : st.Valid v k activeUniv) (hg : cfg.numBins ≤ kBin * n) :
    st.spaceWords cfg n ≤ 6 * cfg.target + (5 * kBin + 1) * n ∧
      st.spaceWords cfg n ≤ (5 * kBin + 7) * max cfg.target n := by
  have hbinsSum : ∑ j : Fin cfg.numBins, (st.bins j).computed.length =
      (achievableSums (v.take k) cfg.target).card := by
    have hterm : ∀ j : Fin cfg.numBins,
        (st.bins j).computed.length =
          (achievableSums (v.take k) cfg.target ∩ cfg.binRange j).card := by
      intro j
      rw [← (hst.bins_consistent j).count_eq, BinSummary.count_eq_card (hst.bins_consistent j)]
    simp_rw [hterm]
    exact cfg.sum_card_inter_binRange (achievableSums_subset_Icc _ _)
  have hS_le : (achievableSums (v.take k) cfg.target).card ≤ cfg.target :=
    card_achievableSums_le _ _
  have hrec_le : st.recent.length ≤ cfg.target := by
    rw [← List.toFinset_card_of_nodup hst.recent_nodup]
    have hsub : st.recent.toFinset ⊆ Finset.Icc 1 cfg.target := by
      intro x hx
      rw [List.mem_toFinset, hst.recent_mem] at hx
      exact achievableSums_subset_Icc _ _ (Finset.mem_sdiff.1 hx.2).1
    calc st.recent.toFinset.card
        ≤ (Finset.Icc 1 cfg.target).card := Finset.card_le_card hsub
      _ = cfg.target := by simp
  have hbinsTotal : ∑ j : Fin cfg.numBins, ((st.bins j).computed.length + 5) =
      (achievableSums (v.take k) cfg.target).card + 5 * cfg.numBins := by
    rw [Finset.sum_add_distrib, hbinsSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hfirst : st.spaceWords cfg n ≤ 6 * cfg.target + (5 * kBin + 1) * n := by
    unfold SelectiveState.spaceWords
    rw [hbinsTotal]
    have h5g : 5 * cfg.numBins ≤ 5 * (kBin * n) := Nat.mul_le_mul_left 5 hg
    have h5eq : 5 * (kBin * n) = 5 * kBin * n := by ring
    have hlin : (5 * kBin + 1) * n = 5 * kBin * n + n := by ring
    omega
  refine ⟨hfirst, ?_⟩
  have hTmax : cfg.target ≤ max cfg.target n := le_max_left _ _
  have hnmax : n ≤ max cfg.target n := le_max_right _ _
  calc st.spaceWords cfg n
      ≤ 6 * cfg.target + (5 * kBin + 1) * n := hfirst
    _ ≤ 6 * max cfg.target n + (5 * kBin + 1) * max cfg.target n :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 hTmax) (Nat.mul_le_mul_left (5 * kBin + 1) hnmax)
    _ = (5 * kBin + 7) * max cfg.target n := by ring

/-! ### Deterministic & conditional `O(max(T, n^2))` time complexity (§3, §5.2) -/

/-- Initialization work (`main.tex:41`): filling `s` (`T`), linking `1..T` (`T`), and
initializing `g` bins (`g`). -/
@[expose] def initWork (T g : ℕ) : ℕ :=
  2 * T + g

/-- Comparison-sort work model `n * (⌊log₂ n⌋ + 1)` (`O(n log n)`, `main.tex:41`). -/
@[expose] def sortWork (n : ℕ) : ℕ :=
  n * (Nat.log 2 n + 1)

theorem initWork_le (T g n kBin : ℕ) (hg : g ≤ kBin * n) :
    initWork T g ≤ (2 + kBin) * max T n := by
  unfold initWork
  have hT : T ≤ max T n := le_max_left _ _
  have hn : n ≤ max T n := le_max_right _ _
  calc 2 * T + g
      ≤ 2 * T + kBin * n := Nat.add_le_add_left hg _
    _ ≤ 2 * max T n + kBin * max T n :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hT) (Nat.mul_le_mul_left kBin hn)
    _ = (2 + kBin) * max T n := by ring

theorem sortWork_le_two_mul_sq (n : ℕ) : sortWork n ≤ 2 * n ^ 2 := by
  unfold sortWork
  cases n with
  | zero => simp
  | succ m =>
    have hlog : Nat.log 2 (m + 1) ≤ m + 1 := Nat.log_le_self 2 (m + 1)
    have hle : Nat.log 2 (m + 1) + 1 ≤ 2 * (m + 1) := by omega
    calc (m + 1) * (Nat.log 2 (m + 1) + 1)
        ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul_left (m + 1) hle
      _ = 2 * (m + 1) ^ 2 := by ring

/-- Total operation count combining initialization, sorting, bin management (`binOps`), IPSCD
strided list rebuilds (`ipscdWork`), dynamic partition reinit (`partWork`), and candidate
subset-sum evaluations (`z`) (`main.tex:41,145,154`). -/
@[expose] def totalWork (T g n binOps ipscdWork partWork z : ℕ) : ℕ :=
  initWork T g + sortWork n + binOps + ipscdWork + partWork + z

/-- **Headline Theorem 8 (Conditional `O(max(T, n^2))` complexity under efficiency floor)**
(`main.tex:15,20,41,145,154`): given `g ≤ kBin * n`, `binOps ≤ n * g` (proved by
`runSelective_binOps_le`), `ipscdWork ≤ 2 * T` (proved by `ipscd_geometric_cost_bound_nat`),
`partWork ≤ 3 * T + g` (`partition_reinit_cost_le`), and efficiency `e = min(T/z, 1) ≥ ε > 0`,
the total work is bounded by `(1 / ε + 7 + 3 * kBin + 2) * max(T, n^2)` (`O(max(T, n^2))`). -/
theorem conditional_time_bound_max_T_nsq
    {T g n kBin binOps ipscdWork partWork z : ℕ} {ε : ℚ}
    (hg : g ≤ kBin * n) (hbin : binOps ≤ n * g) (hipscd : ipscdWork ≤ 2 * T)
    (hpart : partWork ≤ 3 * T + g) (hz : 0 < z) (hε : 0 < ε) (he : ε ≤ efficiency T z) :
    (totalWork T g n binOps ipscdWork partWork z : ℚ) ≤
      (1 / ε + 9 + 3 * (kBin : ℚ)) * ((max T (n ^ 2) : ℕ) : ℚ) := by
  have hzBound : (z : ℚ) ≤ (T : ℚ) / ε := work_le_of_efficiency_ge hz hε he
  have hnsq : n ≤ n ^ 2 := by
    cases n with
    | zero => simp
    | succ m => nlinarith
  have hTle : T ≤ max T (n ^ 2) := le_max_left _ _
  have hn2le : n ^ 2 ≤ max T (n ^ 2) := le_max_right _ _
  have hnle : n ≤ max T (n ^ 2) := le_trans hnsq hn2le
  have hgle : g ≤ kBin * max T (n ^ 2) := le_trans hg (Nat.mul_le_mul_left kBin hnle)
  have hbinle : binOps ≤ kBin * max T (n ^ 2) := by
    calc binOps
        ≤ n * g := hbin
      _ ≤ n * (kBin * n) := Nat.mul_le_mul_left n hg
      _ = kBin * n ^ 2 := by ring
      _ ≤ kBin * max T (n ^ 2) := Nat.mul_le_mul_left kBin hn2le
  have hdet : initWork T g + sortWork n + binOps + ipscdWork + partWork ≤
      (9 + 3 * kBin) * max T (n ^ 2) := by
    have hsort := sortWork_le_two_mul_sq n
    unfold initWork
    calc (2 * T + g) + sortWork n + binOps + ipscdWork + partWork
        ≤ (2 * T + g) + 2 * n ^ 2 + binOps + 2 * T + (3 * T + g) := by omega
      _ = 7 * T + 2 * n ^ 2 + 2 * g + binOps := by ring
      _ ≤ 7 * max T (n ^ 2) + 2 * max T (n ^ 2) + 2 * (kBin * max T (n ^ 2)) +
          kBin * max T (n ^ 2) := by
            have h1 := Nat.mul_le_mul_left 7 hTle
            have h2 := Nat.mul_le_mul_left 2 hn2le
            have h3 := Nat.mul_le_mul_left 2 hgle
            omega
      _ = (9 + 3 * kBin) * max T (n ^ 2) := by ring
  have hdetQ : ((initWork T g + sortWork n + binOps + ipscdWork + partWork : ℕ) : ℚ) ≤
      (9 + 3 * (kBin : ℚ)) * ((max T (n ^ 2) : ℕ) : ℚ) := by
    exact_mod_cast hdet
  have hTQ : (T : ℚ) ≤ ((max T (n ^ 2) : ℕ) : ℚ) := by exact_mod_cast hTle
  have hzMax : (z : ℚ) ≤ (1 / ε) * ((max T (n ^ 2) : ℕ) : ℚ) := by
    calc (z : ℚ)
        ≤ (T : ℚ) / ε := hzBound
      _ = (1 / ε) * (T : ℚ) := by ring
      _ ≤ (1 / ε) * ((max T (n ^ 2) : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hTQ (div_nonneg zero_le_one (le_of_lt hε))
  unfold totalWork
  rw [Nat.cast_add]
  linarith

theorem runSelective_conditional_time_bound {cfg : BinConfig} {v : List ℕ}
    {kBin ipscdWork partWork : ℕ} {ε : ℚ}
    (hv : ∀ a ∈ v, 0 < a) (hg : cfg.numBins ≤ kBin * v.length)
    (hipscd : ipscdWork ≤ 2 * cfg.target) (hpart : partWork ≤ 3 * cfg.target + cfg.numBins)
    (hz : 0 < (runSelective cfg v).totalConsidered) (hε : 0 < ε)
    (he : ε ≤ efficiency cfg.target (runSelective cfg v).totalConsidered) :
    (totalWork cfg.target cfg.numBins v.length (runSelective cfg v).binOps ipscdWork partWork
      (runSelective cfg v).totalConsidered : ℚ) ≤
      (1 / ε + 9 + 3 * (kBin : ℚ)) * ((max cfg.target (v.length ^ 2) : ℕ) : ℚ) :=
  conditional_time_bound_max_T_nsq hg (runSelective_binOps_le cfg hv) hipscd hpart hz hε he

/-- **Unified combined solver conditional `O(max(T, n^2))` bound** (`main.tex:15,20,41,145,154`):
directly binds all instrumented work fields (`binOps`, `ipscdWork`, `partWork`, and
`totalConsidered`) of `runCombinedExec` into `conditional_time_bound_max_T_nsq` with zero
abstract work parameters. -/
theorem runCombined_conditional_time_bound {cfg : BinConfig} {v : List ℕ}
    {kBin sampleSize : ℕ} {limit : ℕ → ℕ} {P1 P2 : ℚ} {P3 : ℕ} {ε : ℚ}
    (hv : ∀ a ∈ v, 0 < a) (hg : cfg.numBins ≤ kBin * v.length)
    (hlim : ∀ d, 0 < limit d)
    (hz : 0 < (runCombinedExec cfg v sampleSize limit P1 P2 P3).totalConsidered)
    (hε : 0 < ε)
    (he : ε ≤ efficiency cfg.target
      (runCombinedExec cfg v sampleSize limit P1 P2 P3).totalConsidered) :
    (totalWork cfg.target cfg.numBins v.length
      (runCombinedExec cfg v sampleSize limit P1 P2 P3).binOps
      (runCombinedExec cfg v sampleSize limit P1 P2 P3).ipscdWork
      (runCombinedExec cfg v sampleSize limit P1 P2 P3).partWork
      (runCombinedExec cfg v sampleSize limit P1 P2 P3).totalConsidered : ℚ) ≤
      (1 / ε + 9 + 3 * (kBin : ℚ)) * ((max cfg.target (v.length ^ 2) : ℕ) : ℚ) := by
  obtain ⟨hbin, hipscd, hpart⟩ :=
    runCombinedExec_bounds (cfg := cfg) hv sampleSize hlim P1 P2 P3
  exact conditional_time_bound_max_T_nsq hg hbin hipscd hpart hz hε he

/-- **Headline Theorem 9 (Fixed bin-size overhead, §5.2)** (`main.tex:198`): if bin width `l > 0`
is held fixed independent of `n` and `g` bins of width `l` cover `1..T` (`T ≤ g * l`), then
scanning all `g` bins for each of `n` input values requires at least `n * (T / l)` bin operations,
explaining why fixed bin size produces `O(max(T, nT / l))` instead of `O(max(T, n^2))`. -/
theorem fixed_bin_size_overhead {T l g n : ℕ} (hl : 0 < l) (hcov : T ≤ g * l) :
    n * (T / l) ≤ n * g ∧ (n : ℚ) * ((T : ℚ) / (l : ℚ)) ≤ ((n * g : ℕ) : ℚ) := by
  have hg : T / l ≤ g := (Nat.div_le_iff_le_mul_add_pred hl).2 (by nlinarith)
  refine ⟨Nat.mul_le_mul_left n hg, ?_⟩
  have hlQ : (0 : ℚ) < (l : ℚ) := Nat.cast_pos.2 hl
  have hdiv : (T : ℚ) / (l : ℚ) ≤ (g : ℚ) := by
    rw [div_le_iff₀ hlQ]
    exact_mod_cast hcov
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)

/-! ### Necessity of IPSCD: all-even bin saturation collapse (§4, `main.tex:143,150`) -/

private theorem even_mem_of_saturated_bin {cfg : BinConfig} {S : Finset ℕ} {m y : ℕ}
    (hSev : ∀ x ∈ S, 2 ∣ x)
    (hwidth : cfg.binSize = 2 * m) (b : Fin cfg.numBins) (hb : b.val + 1 < cfg.numBins)
    (hcard : (S ∩ cfg.binRange b).card = m) (hyB : y ∈ cfg.binRange b) (hyEv : 2 ∣ y) :
    y ∈ S := by
  let odds := (Finset.range m).image (fun t => cfg.lo b + 2 * t)
  have hinj : Set.InjOn (fun t => cfg.lo b + 2 * t) (Finset.range m : Set ℕ) := by
    intro a _ c _ hEq; dsimp only at hEq; omega
  have hoddsCard : odds.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hloOdd : cfg.lo b % 2 = 1 := cfg.lo_mod_two_of_even ⟨m, hwidth⟩ b
  have hoddsSubB : odds ⊆ cfg.binRange b := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at ht
    exact cfg.lo_add_mem_binRange_of_lt hb (by omega)
  have hdisj : Disjoint (S ∩ cfg.binRange b) odds := by
    rw [Finset.disjoint_left]
    intro x hxS hxO
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hxO
    have hxEv := hSev _ (Finset.mem_inter.1 hxS).1
    omega
  have hunionSub : (S ∩ cfg.binRange b) ∪ odds ⊆ cfg.binRange b :=
    Finset.union_subset (Finset.inter_subset_right) hoddsSubB
  have hunionEq : (S ∩ cfg.binRange b) ∪ odds = cfg.binRange b := by
    refine Finset.eq_of_subset_of_card_le hunionSub ?_
    rw [Finset.card_union_of_disjoint hdisj, hcard, hoddsCard, cfg.card_binRange_of_lt hb, hwidth]
    omega
  have hyU : y ∈ (S ∩ cfg.binRange b) ∪ odds := by rw [hunionEq]; exact hyB
  rcases Finset.mem_union.1 hyU with hyS | hyO
  · exact (Finset.mem_inter.1 hyS).1
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hyO
    omega

/-- **Headline Theorem 10 (All-even bin saturation collapse)** (`main.tex:143,150`): if all input
values in `v` are even and bin `j` is a non-last bin of even width `l = 2 * m` (`m > 0`) in
standard mode (`activeUniv = Finset.Icc 1 T`), then:
1. At least `m = l / 2` sums in bin `j` (all odd integers in its range) remain permanently
   uncomputed.
2. At most `m = l / 2` sums in bin `j` (the even integers) can ever be computed.
3. For any even item `vi`, once every target bin `cfg.binOf y` hit by shifting bin `j`'s
   computed sums by `vi` is a saturated non-last bin (`count = m`), the actual set of newly
   created sums is empty (`newSums.card = 0`) and `binEfficiency newSums.card m = 0`. -/
theorem all_even_bin_saturation_collapse {cfg : BinConfig} {v : List ℕ} {m : ℕ}
    (heven : ∀ a ∈ v, 2 ∣ a) (hwidth : cfg.binSize = 2 * m)
    (j : Fin cfg.numBins) (hj : j.val + 1 < cfg.numBins) :
    m ≤ ((Finset.Icc 1 cfg.target \ achievableSums v cfg.target) ∩ cfg.binRange j).card ∧
      (achievableSums v cfg.target ∩ cfg.binRange j).card ≤ m ∧
      (∀ vi, 2 ∣ vi →
        (∀ y ∈ (achievableSums v cfg.target ∩ cfg.binRange j).image (· + vi),
          y ∈ Finset.Icc 1 cfg.target →
          (cfg.binOf y).val + 1 < cfg.numBins ∧
            (achievableSums v cfg.target ∩ cfg.binRange (cfg.binOf y)).card = m) →
        let newSums := ((achievableSums v cfg.target ∩ cfg.binRange j).image (· + vi)) ∩
          (Finset.Icc 1 cfg.target \ achievableSums v cfg.target)
        newSums.card = 0 ∧ binEfficiency newSums.card m = 0) := by
  let odds := (Finset.range m).image (fun t => cfg.lo j + 2 * t)
  have hinj : Set.InjOn (fun t => cfg.lo j + 2 * t) (Finset.range m : Set ℕ) := by
    intro a _ b _ hEq; dsimp only at hEq; omega
  have hoddsCard : odds.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hloOdd : cfg.lo j % 2 = 1 := cfg.lo_mod_two_of_even ⟨m, hwidth⟩ j
  have hoddsSub : odds ⊆ (Finset.Icc 1 cfg.target \ achievableSums v cfg.target) ∩
      cfg.binRange j := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at ht
    have hxB : cfg.lo j + 2 * t ∈ cfg.binRange j :=
      cfg.lo_add_mem_binRange_of_lt hj (by omega)
    have hxNotS : cfg.lo j + 2 * t ∉ achievableSums v cfg.target := by
      intro hmem
      obtain ⟨q, hq⟩ := dvd_of_mem_achievableSums heven hmem
      omega
    exact Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨cfg.binRange_subset_Icc j hxB, hxNotS⟩, hxB⟩
  have huncompGe : m ≤
      ((Finset.Icc 1 cfg.target \ achievableSums v cfg.target) ∩ cfg.binRange j).card := by
    rw [← hoddsCard]
    exact Finset.card_le_card hoddsSub
  have hbinCard : (cfg.binRange j).card = 2 * m := by
    rw [cfg.card_binRange_of_lt hj, hwidth]
  have hpart : (achievableSums v cfg.target ∩ cfg.binRange j).card +
      ((Finset.Icc 1 cfg.target \ achievableSums v cfg.target) ∩ cfg.binRange j).card =
      (cfg.binRange j).card := by
    have hdisj : Disjoint (achievableSums v cfg.target ∩ cfg.binRange j)
        ((Finset.Icc 1 cfg.target \ achievableSums v cfg.target) ∩ cfg.binRange j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).1).2 (Finset.mem_inter.1 hx1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, hB⟩ | ⟨_, hB⟩) <;> exact hB
    · intro hB
      by_cases hS : x ∈ achievableSums v cfg.target
      · left; exact ⟨hS, hB⟩
      · right; exact ⟨⟨cfg.binRange_subset_Icc j hB, hS⟩, hB⟩
  refine ⟨huncompGe, by omega, ?_⟩
  intro vi hviEven hsatTgt
  have hnewEmpty : ((achievableSums v cfg.target ∩ cfg.binRange j).image (· + vi)) ∩
      (Finset.Icc 1 cfg.target \ achievableSums v cfg.target) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyImg, hySdiff⟩ := Finset.mem_inter.1 hy
    obtain ⟨hyIcc, hyNotS⟩ := Finset.mem_sdiff.1 hySdiff
    obtain ⟨x, hxInter, rfl⟩ := Finset.mem_image.1 hyImg
    have hxEv : 2 ∣ x := dvd_of_mem_achievableSums heven (Finset.mem_inter.1 hxInter).1
    have hyEv : 2 ∣ x + vi := dvd_add hxEv hviEven
    obtain ⟨hbNonlast, hbCard⟩ := hsatTgt (x + vi) hyImg hyIcc
    have hyB : x + vi ∈ cfg.binRange (cfg.binOf (x + vi)) :=
      cfg.mem_binRange_binOf (Finset.mem_Icc.1 hyIcc).1 (Finset.mem_Icc.1 hyIcc).2
    have hyS : x + vi ∈ achievableSums v cfg.target :=
      even_mem_of_saturated_bin
        (fun z hz => dvd_of_mem_achievableSums heven hz) hwidth (cfg.binOf (x + vi))
        hbNonlast hbCard hyB hyEv
    exact hyNotS hyS
  dsimp only
  rw [hnewEmpty, Finset.card_empty]
  exact ⟨rfl, by simp [binEfficiency]⟩

/-- **State-level all-even bin saturation collapse** (`main.tex:143,150`): on any valid
`SelectiveState` over an all-even input list `v` and an even incoming item `vi` (`2 ∣ vi`), where
a non-last even-width bin `j` (`l = 2 * m`, `2 ≤ m`) is saturated (`count = m`):
- DP evaluates `m` candidates (`estimateDP = m`), all `m` odd sums in `binRange j` remain
  uncomputed, and whenever the target range lies above `cfg.target` or the target bin(s) `b₁` (and
  `b₂` when `b₂ ≠ b₁`) are saturated non-last bins (`count = m`), the actual newly created DP sum
  list `dpNew` has length `0` and `binEfficiency dpNew.length (dpCandidates st vi j).length = 0`.
- Under the same target-bin saturation hypotheses (and `a₁ ≤ lo b₁ + 1`), `(sdpExactCandidates st
  vi j).length = 0`, `(sdpCandidates st vi j).length = 0`, `sdpInspected` walks at least
  `m - 1 ≥ 1` odd uncomputed sums (`0 < (sdpInspected st vi j).length`), and both
  `binEfficiency (sdpExactCandidates st vi j).length (sdpInspected st vi j).length` and
  `binEfficiency (sdpCandidates st vi j).length (sdpInspected st vi j).length` collapse to `0`. -/
theorem all_even_bin_saturation_state_collapse {cfg : BinConfig} {v : List ℕ}
    {k m vi : ℕ} {st : SelectiveState cfg}
    (hst : st.Valid v k (Finset.Icc 1 cfg.target)) (heven : ∀ a ∈ v, 2 ∣ a)
    (hviEven : 2 ∣ vi) (hwidth : cfg.binSize = 2 * m) (hm : 2 ≤ m)
    (j : Fin cfg.numBins) (hj : j.val + 1 < cfg.numBins) (hsat : (st.bins j).count = m) :
    (dpCandidates st vi j).length = m ∧
      estimateDP st j = m ∧
      ((Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
        cfg.binRange j).card = m ∧
      (∃ c₁ c₂, (st.bins j).minComputed = some c₁ ∧ (st.bins j).maxComputed = some c₂) ∧
      (∀ c₁ c₂, (st.bins j).minComputed = some c₁ → (st.bins j).maxComputed = some c₂ →
        let dpNew := (dpCandidates st vi j).filter
          (fun y => decide (1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0))
        (cfg.target < c₁ + vi →
          dpNew.length = 0 ∧
          binEfficiency dpNew.length (dpCandidates st vi j).length = 0 ∧
          (sdpExactCandidates st vi j).length = 0 ∧
          (sdpCandidates st vi j).length = 0) ∧
        (c₁ + vi ≤ cfg.target →
          let a₁ := c₁ + vi
          let a₂ := min (c₂ + vi) cfg.target
          let b₁ := cfg.binOf a₁
          let b₂ := cfg.binOf a₂
          b₁.val + 1 < cfg.numBins → (st.bins b₁).count = m →
          (b₂ ≠ b₁ → b₂.val + 1 < cfg.numBins ∧ (st.bins b₂).count = m) →
          dpNew.length = 0 ∧
          binEfficiency dpNew.length (dpCandidates st vi j).length = 0 ∧
          (sdpExactCandidates st vi j).length = 0 ∧
          (sdpCandidates st vi j).length = 0 ∧
          (a₁ ≤ cfg.lo b₁ + 1 →
            m - 1 ≤ (sdpInspected st vi j).length ∧
            0 < (sdpInspected st vi j).length ∧
            binEfficiency (sdpExactCandidates st vi j).length
              (sdpInspected st vi j).length = 0 ∧
            binEfficiency (sdpCandidates st vi j).length
              (sdpInspected st vi j).length = 0))) := by
  have hdp : (dpCandidates st vi j).length = m :=
    (length_dpCandidates hst vi j).trans hsat
  have hest : estimateDP st j = m := hsat
  have htakeEven : ∀ a ∈ v.take k, 2 ∣ a := fun a ha => heven a (List.mem_of_mem_take ha)
  have hcntCard : (achievableSums (v.take k) cfg.target ∩ cfg.binRange j).card = m := by
    rw [← BinSummary.count_eq_card (hst.bins_consistent j), hsat]
  have hbinCard : (cfg.binRange j).card = 2 * m := by
    rw [cfg.card_binRange_of_lt hj, hwidth]
  have hpart : (achievableSums (v.take k) cfg.target ∩ cfg.binRange j).card +
      ((Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
        cfg.binRange j).card = (cfg.binRange j).card := by
    have hdisj : Disjoint (achievableSums (v.take k) cfg.target ∩ cfg.binRange j)
        ((Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
          cfg.binRange j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).1).2 (Finset.mem_inter.1 hx1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨_, hB⟩ | ⟨_, hB⟩) <;> exact hB
    · intro hB
      by_cases hS : x ∈ achievableSums (v.take k) cfg.target
      · left; exact ⟨hS, hB⟩
      · right; exact ⟨⟨cfg.binRange_subset_Icc j hB, hS⟩, hB⟩
  have huncompEq : ((Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
      cfg.binRange j).card = m := by omega
  have hS_ne : (achievableSums (v.take k) cfg.target ∩ cfg.binRange j).Nonempty := by
    rw [← Finset.card_pos, hcntCard]
    omega
  have hexBounds :
      ∃ c₁ c₂, (st.bins j).minComputed = some c₁ ∧ (st.bins j).maxComputed = some c₂ := by
    have hminS := (hst.bins_consistent j).minComputed_spec
    have hmaxS := (hst.bins_consistent j).maxComputed_spec
    cases hmin : (st.bins j).minComputed with
    | none => rw [hmin] at hminS; exact absurd hminS.eq_empty hS_ne.ne_empty
    | some c₁ =>
      cases hmax : (st.bins j).maxComputed with
      | none => rw [hmax] at hmaxS; exact absurd hmaxS.eq_empty hS_ne.ne_empty
      | some c₂ => exact ⟨c₁, c₂, rfl, rfl⟩
  refine ⟨hdp, hest, huncompEq, hexBounds, ?_⟩
  intro c₁ c₂ hmin hmax
  have hminSpec := (hst.bins_consistent j).minComputed_spec
  have hmaxSpec := (hst.bins_consistent j).maxComputed_spec
  rw [hmin] at hminSpec
  rw [hmax] at hmaxSpec
  have hcompSub : ∀ x ∈ (st.bins j).computed,
      x ∈ achievableSums (v.take k) cfg.target ∩ cfg.binRange j := fun x hx =>
    ((hst.bins_consistent j).computed_mem x).1 hx
  constructor
  · intro hgt
    have hdpEmpty : (dpCandidates st vi j).filter
        (fun y => decide (1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0)) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy
      simp only [List.mem_filter, mem_dpCandidates_iff, decide_eq_true_eq] at hy
      obtain ⟨⟨x, hxMem, rfl⟩, _, hyT, _⟩ := hy
      have hc₁_le : c₁ ≤ x := hminSpec.2 x (hcompSub x hxMem)
      omega
    have hsdpInspNil : sdpInspected st vi j = [] :=
      sdpInspected_eq_nil_of_target_lt hmin hmax hgt
    have hsdpNil : sdpCandidates st vi j = [] :=
      sdpCandidates_eq_nil_of_inspected_nil hsdpInspNil
    have hsdpExNil : sdpExactCandidates st vi j = [] :=
      sdpExactCandidates_eq_nil_of_candidates_nil hsdpNil
    rw [hdpEmpty, hsdpExNil, hsdpNil]
    exact ⟨rfl, by simp [binEfficiency], rfl, rfl⟩
  · intro ha₁T
    dsimp only
    intro hb₁ hb₁Sat hb₂Sat
    set a₁ := c₁ + vi
    set a₂ := min (c₂ + vi) cfg.target
    set b₁ := cfg.binOf a₁
    set b₂ := cfg.binOf a₂
    have hS_b₁ : (achievableSums (v.take k) cfg.target ∩ cfg.binRange b₁).card = m := by
      rw [← BinSummary.count_eq_card (hst.bins_consistent b₁), hb₁Sat]
    have hdpEmpty : (dpCandidates st vi j).filter
        (fun y => decide (1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0)) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy
      simp only [List.mem_filter, mem_dpCandidates_iff, decide_eq_true_eq] at hy
      obtain ⟨⟨x, hxMem, rfl⟩, hy1, hyT, hyIdx⟩ := hy
      have hxInter := hcompSub x hxMem
      have hx_lo : c₁ ≤ x := hminSpec.2 x hxInter
      have hx_hi : x ≤ c₂ := hmaxSpec.2 x hxInter
      have ha₁_le : a₁ ≤ x + vi := by omega
      have h_le_a₂ : x + vi ≤ a₂ := by omega
      have hb_lo : b₁.val ≤ (cfg.binOf (x + vi)).val := cfg.binOf_mono ha₁_le
      have hb_hi : (cfg.binOf (x + vi)).val ≤ b₂.val := cfg.binOf_mono h_le_a₂
      have hc₁_mem : c₁ ∈ cfg.binRange j := (Finset.mem_inter.1 hminSpec.1).2
      have hc₂_mem : c₂ ∈ cfg.binRange j := (Finset.mem_inter.1 hmaxSpec.1).2
      have hspan : b₂.val ≤ b₁.val + 1 :=
        (cfg.sdp_bin_span_le_one (v := vi) hc₁_mem hc₂_mem (hminSpec.2 c₂ hmaxSpec.1) ha₁T).2
      have hxEv : 2 ∣ x := dvd_of_mem_achievableSums htakeEven (Finset.mem_inter.1 hxInter).1
      have hyEv : 2 ∣ x + vi := dvd_add hxEv hviEven
      have hyB : x + vi ∈ cfg.binRange (cfg.binOf (x + vi)) := cfg.mem_binRange_binOf hy1 hyT
      have hyS : x + vi ∈ achievableSums (v.take k) cfg.target := by
        by_cases hbEq : cfg.binOf (x + vi) = b₁
        · rw [hbEq] at hyB
          exact even_mem_of_saturated_bin
            (fun z hz => dvd_of_mem_achievableSums htakeEven hz) hwidth b₁ hb₁ hS_b₁ hyB hyEv
        · have hbEq2 : cfg.binOf (x + vi) = b₂ := by
            apply Fin.ext
            have hneVal : (cfg.binOf (x + vi)).val ≠ b₁.val := fun h => hbEq (Fin.ext h)
            omega
          have hb₂Ne : b₂ ≠ b₁ := by rw [← hbEq2]; exact hbEq
          obtain ⟨hb₂Nonlast, hb₂Cnt⟩ := hb₂Sat hb₂Ne
          have hS_b₂ : (achievableSums (v.take k) cfg.target ∩ cfg.binRange b₂).card = m := by
            rw [← BinSummary.count_eq_card (hst.bins_consistent b₂), hb₂Cnt]
          rw [hbEq2] at hyB
          exact even_mem_of_saturated_bin
            (fun z hz => dvd_of_mem_achievableSums htakeEven hz) hwidth b₂ hb₂Nonlast hS_b₂
            hyB hyEv
      have hpos := (hst.firstIdx_pos_iff (x + vi)).2 hyS
      omega
    have hsdpNil : sdpCandidates st vi j = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy
      have hySnd := sdpCandidates_sound hst j hy
      obtain ⟨hyStep, hyNotS⟩ := Finset.mem_sdiff.1 hySnd
      obtain ⟨hy1, hyT, hyDisj⟩ := mem_stepSums_iff.1 hyStep
      have hyEv : 2 ∣ y := by
        rcases hyDisj with hS | rfl | ⟨x, hxS, rfl⟩
        · exact absurd hS hyNotS
        · exact hviEven
        · exact dvd_add (dvd_of_mem_achievableSums htakeEven hxS) hviEven
      have hyInsp : y ∈ sdpInspected st vi j := mem_sdpInspected_of_mem_sdpCandidates hy
      have hyRng := sdpInspected_mem_binRange hst hmin hmax ha₁T hyInsp
      have hyS : y ∈ achievableSums (v.take k) cfg.target := by
        rcases hyRng with hyB₁ | ⟨hb₂Ne, hyB₂⟩
        · exact even_mem_of_saturated_bin
            (fun z hz => dvd_of_mem_achievableSums htakeEven hz) hwidth b₁ hb₁ hS_b₁ hyB₁ hyEv
        · obtain ⟨hb₂Nonlast, hb₂Cnt⟩ := hb₂Sat hb₂Ne
          have hS_b₂ : (achievableSums (v.take k) cfg.target ∩ cfg.binRange b₂).card = m := by
            rw [← BinSummary.count_eq_card (hst.bins_consistent b₂), hb₂Cnt]
          exact even_mem_of_saturated_bin
            (fun z hz => dvd_of_mem_achievableSums htakeEven hz) hwidth b₂ hb₂Nonlast hS_b₂
            hyB₂ hyEv
      exact hyNotS hyS
    have hsdpExNil : sdpExactCandidates st vi j = [] :=
      sdpExactCandidates_eq_nil_of_candidates_nil hsdpNil
    have hdpLen0 : ((dpCandidates st vi j).filter
        (fun y => decide (1 ≤ y ∧ y ≤ cfg.target ∧ st.firstIdx y = 0))).length = 0 := by
      rw [hdpEmpty, List.length_nil]
    have hsdpExLen0 : (sdpExactCandidates st vi j).length = 0 := by
      rw [hsdpExNil, List.length_nil]
    have hsdpLen0 : (sdpCandidates st vi j).length = 0 := by
      rw [hsdpNil, List.length_nil]
    refine ⟨hdpLen0, ?_, hsdpExLen0, hsdpLen0, ?_⟩
    · rw [hdpLen0]
      simp [binEfficiency]
    · intro ha₁lo
      let odds := (Finset.range m).image (fun t => cfg.lo b₁ + 2 * t)
      have hinj : Set.InjOn (fun t => cfg.lo b₁ + 2 * t) (Finset.range m : Set ℕ) := by
        intro a _ b _ hEq; dsimp only at hEq; omega
      have hloOdd : cfg.lo b₁ % 2 = 1 := cfg.lo_mod_two_of_even ⟨m, hwidth⟩ b₁
      have hoddsSub : odds ⊆ (Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
          cfg.binRange b₁ := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_range] at ht
        have hxB : cfg.lo b₁ + 2 * t ∈ cfg.binRange b₁ :=
          cfg.lo_add_mem_binRange_of_lt hb₁ (by omega)
        have hxNotS : cfg.lo b₁ + 2 * t ∉ achievableSums (v.take k) cfg.target := by
          intro hmem
          obtain ⟨q, hq⟩ := dvd_of_mem_achievableSums htakeEven hmem
          omega
        exact Finset.mem_inter.2
          ⟨Finset.mem_sdiff.2 ⟨cfg.binRange_subset_Icc b₁ hxB, hxNotS⟩, hxB⟩
      have hmaxSpecU := (hst.bins_consistent b₁).maxUncomputed_spec
      have hU_nonempty : ((Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
          cfg.binRange b₁).Nonempty :=
        ⟨cfg.lo b₁ + 2 * 0, hoddsSub (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩)⟩
      cases hmaxU : (st.bins b₁).maxUncomputed with
      | none =>
        rw [hmaxU] at hmaxSpecU
        exact absurd hmaxSpecU.eq_empty hU_nonempty.ne_empty
      | some u₁ =>
        rw [hmaxU] at hmaxSpecU
        obtain ⟨hu₁Mem, hu₁Max⟩ := hmaxSpecU
        obtain ⟨part2, hpart2⟩ := sdpInspected_eq_walkDown_append hmin hmax ha₁T hmaxU
        have hu₁U : u₁ ∈ Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target :=
          (Finset.mem_inter.1 hu₁Mem).1
        obtain ⟨hwNodup, hwMem⟩ := UncomputedList.walkDown_nodup_and_mem hst.uncomp_consistent hu₁U
        let subOdds := (Finset.Icc 1 (m - 1)).image (fun t => cfg.lo b₁ + 2 * t)
        have hsubInj : Set.InjOn (fun t => cfg.lo b₁ + 2 * t)
            (Finset.Icc 1 (m - 1) : Set ℕ) := by
          intro a _ b _ hEq; dsimp only at hEq; omega
        have hsubCard : subOdds.card = m - 1 := by
          rw [Finset.card_image_of_injOn hsubInj, Nat.card_Icc]
          omega
        have hsubWalk : subOdds ⊆ (st.uncomp.walkDown u₁ a₁).toFinset := by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
          rw [Finset.mem_Icc] at ht
          have hxOdd : cfg.lo b₁ + 2 * t ∈ odds :=
            Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), rfl⟩
          have hxInt := hoddsSub hxOdd
          have hlastOdd : cfg.lo b₁ + 2 * (m - 1) ∈
              (Finset.Icc 1 cfg.target \ achievableSums (v.take k) cfg.target) ∩
                cfg.binRange b₁ :=
            hoddsSub (Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 (by omega), rfl⟩)
          have hle_u₁ : cfg.lo b₁ + 2 * t ≤ u₁ := by
            have := hu₁Max _ hlastOdd
            omega
          rw [List.mem_toFinset]
          exact (hwMem _).2 ⟨(Finset.mem_inter.1 hxInt).1, by omega, hle_u₁⟩
        have hlenWalk : m - 1 ≤ (st.uncomp.walkDown u₁ a₁).length := by
          rw [← hsubCard, ← List.toFinset_card_of_nodup hwNodup]
          exact Finset.card_le_card hsubWalk
        have hinspGe : m - 1 ≤ (sdpInspected st vi j).length := by
          dsimp only [a₁] at hlenWalk
          rw [hpart2, List.length_append]
          omega
        refine ⟨hinspGe, by omega, ?_, ?_⟩
        · rw [hsdpExLen0]; simp [binEfficiency]
        · rw [hsdpLen0]; simp [binEfficiency]

end Papers.arxiv_2409_11076
