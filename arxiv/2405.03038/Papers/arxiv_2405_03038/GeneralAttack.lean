module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "On the use of dynamical
   systems in cryptography", arXiv:2405.03038, https://arxiv.org/abs/2405.03038. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03038.DynamicsDefs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Devaney Chaos, Pigeonhole Lower Bounds, and Refutations of General Claims

Formalizes the dynamical-systems foundations and mathematical analysis of Section 3.1
(`main.tex:270-323`), together with Remark 5 (`main.tex:353`) and Remark 7 (`main.tex:387`),
of *On the use of dynamical systems in cryptography* (`arXiv:2405.03038`):

## Sound results proved
- `tentMap_two_isUnimodalOnIcc`, `tentMap_two_isDevaneyChaoticOnIcc`: unconditional proof that
  the full tent map `f₂(x) = 2 min(x, 1 - x)` is continuous, unimodal, and chaotic in Devaney's
  sense (topological transitivity, dense periodic points, sensitive dependence with `δ = 1/2`),
  establishing joint non-vacuity of all Section 3.1 standing hypotheses
  (`standing_hypotheses_nonvacuous`).
- `tentMap_surjOn_unitIcc_iff` (Remark 7, `main.tex:387`): `f_μ` is surjective on `[0, 1]` iff
  `μ = 2`.
- `short_prefix_not_injective_bitString`, `short_prefix_not_injective_dyadicGrid` (Remark 5,
  `main.tex:353`): fewer than `n` output bits cannot uniquely determine an `n`-bit key.

## Refutations of false general claims in Section 3.1 (under all standing hypotheses)
- `refute_step1_even_root_count` (`main.tex:295`): for unimodal chaotic `f₂`, `f₂(x) = 1` has
  `1` root and `f₂(x) ∈ {1/2, 1}` has `3` roots (both odd), refuting the even-root-count claim.
- `refute_remark3_strict_shrinking` (`main.tex:297, 318`): for `f₂` and 2-piece step function
  `thresholdStep (3 / 4)`, the realized output `[true, false]` gives `A^(2) = A^(1) = (3/8, 5/8)`,
  refuting strict interval shrinking `(a', b') ⊂neq (a, b)` and contraction factor `C < 1`.
- `refute_remark2_interval_count` (`main.tex:314`): for `f₂` and 3-piece step function
  `bandEncoder` (`s = 3`), the number of interval components of `A^(n)` for `0^n` is at least
  `Nat.fib (n + 1)` (`8 > 2s = 6` at `n = 5`), refuting both `|E_i| ≤ 2s` and any polynomial
  upper bound.
- `refute_step3_poly_dyadic_candidates` (Eq. (4), `main.tex:303`): for `f₂` and `bandEncoder`,
  every realized all-zero prefix `0^t` (for arbitrary `t : ℕ`, including any `t = poly(n) > n`)
  admits at least `Nat.fib (n + 1)` distinct dyadic keys in `I_n`, exceeding every polynomial in
  `n`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_03038

open Set

/-! ### Unimodality, dyadic surjectivity, and Devaney chaos of `tentMap 2` -/

/-- The full tent map `tentMap 2` is continuous and unimodal on `[0, 1]` with turning point `1/2`
(`main.tex:272, 336`). -/
theorem tentMap_two_isUnimodalOnIcc : IsUnimodalOnIcc (tentMap 2) := by
  rw [isUnimodalOnIcc_iff]
  refine ⟨tentMap_mapsTo_unitIcc (by norm_num) le_rfl,
    (continuous_tentMap 2).continuousOn, 1 / 2, ⟨by norm_num, by norm_num⟩, Or.inl ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy
    rw [tentMap_of_le_half 2 hx.2, tentMap_of_le_half 2 hy.2]
    linarith
  · intro x hx y hy hxy
    rw [tentMap_of_half_le 2 hx.1, tentMap_of_half_le 2 hy.1]
    linarith

/-- For every `k : ℕ` and `m < 2^k`, the `k`-th iterate `(tentMap 2)^[k]` maps the dyadic interval
`[m / 2^k, (m + 1) / 2^k]` surjectively onto `[0, 1]`. -/
theorem tentMap_two_iterate_surj_dyadicInterval (k m : ℕ) (hm : m < 2 ^ k) :
    SurjOn (tentMap 2)^[k]
      (Icc (dyadicPoint k m) (dyadicPoint k (m + 1))) unitIcc := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    intro y hy
    refine ⟨y, ?_, by simp⟩
    rw [dyadicPoint_zero, zero_add, dyadicPoint_zero_prec, Nat.cast_one]
    exact mem_unitIcc.mp hy
  | succ k ih =>
    intro y hy
    by_cases hleft : m < 2 ^ k
    · obtain ⟨u, huI, huEq⟩ := ih m hleft hy
      refine ⟨u / 2, ?_, ?_⟩
      · rw [dyadicPoint_succ, dyadicPoint_succ]
        exact ⟨by linarith [huI.1], by linarith [huI.2]⟩
      · have hu_le : u ≤ 1 :=
          le_trans huI.2 (dyadicPoint_mem_unitIcc (Nat.succ_le_of_lt hleft)).2
        rw [Function.iterate_succ_apply, tentMap_of_le_half 2 (by linarith)]
        have : 2 * (u / 2) = u := by ring
        rw [this, huEq]
    · have hm_ge : 2 ^ k ≤ m := Nat.le_of_not_lt hleft
      let m' : ℕ := 2 ^ (k + 1) - 1 - m
      have hm' : m' < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      obtain ⟨u, huI, huEq⟩ := ih m' hm' hy
      refine ⟨1 - u / 2, ?_, ?_⟩
      · have hlo : dyadicPoint (k + 1) m = 1 - dyadicPoint k (m' + 1) / 2 := by
          have hm_eq : m = 2 ^ (k + 1) - (m' + 1) := by omega
          have hle : m' + 1 ≤ 2 ^ (k + 1) := by omega
          rw [hm_eq, ← dyadicPoint_one_sub hle, dyadicPoint_succ]
        have hhi : dyadicPoint (k + 1) (m + 1) = 1 - dyadicPoint k m' / 2 := by
          have hm_eq : m + 1 = 2 ^ (k + 1) - m' := by omega
          have hle : m' ≤ 2 ^ (k + 1) := by omega
          rw [hm_eq, ← dyadicPoint_one_sub hle, dyadicPoint_succ]
        rw [hlo, hhi]
        exact ⟨by linarith [huI.2], by linarith [huI.1]⟩
      · have hu_le : u ≤ 1 :=
          le_trans huI.2 (dyadicPoint_mem_unitIcc (Nat.succ_le_of_lt hm')).2
        rw [Function.iterate_succ_apply, tentMap_of_half_le 2 (by linarith)]
        have : 2 * (1 - (1 - u / 2)) = u := by ring
        rw [this, huEq]

/-- Every open set meeting `[0, 1]` contains a dyadic interval `[m / 2^k, (m + 1) / 2^k]`
with `1 ≤ k` and `m < 2^k`. -/
private theorem exists_dyadicInterval_subset_open {U : Set ℝ} (hU : IsOpen U)
    (hne : (U ∩ unitIcc).Nonempty) :
    ∃ k m : ℕ, 1 ≤ k ∧ m < 2 ^ k ∧
      Icc (dyadicPoint k m) (dyadicPoint k (m + 1)) ⊆ U := by
  obtain ⟨x, hxU, hxI⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε (show (1 : ℝ) / 2 < 1 by norm_num)
  let k : ℕ := k₀ + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le k₀)
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ k < ε := by
    have hpow : ((1 : ℝ) / 2) ^ k ≤ ((1 : ℝ) / 2) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k₀)
    have hrew : ((1 : ℝ) / 2) ^ k = (1 : ℝ) / (2 : ℝ) ^ k := by rw [one_div_pow, one_div]
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  by_cases hx1 : x = 1
  · refine ⟨k, 2 ^ k - 1, hk_pos, Nat.sub_lt (by positivity) Nat.zero_lt_one, ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, hx1]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hhi : dyadicPoint k (2 ^ k - 1 + 1) = 1 := by
      rw [Nat.sub_add_cancel h2k, dyadicPoint_two_pow]
    have hlo : dyadicPoint k (2 ^ k - 1) = 1 - 1 / (2 : ℝ) ^ k := by
      have h1 : dyadicPoint k (2 ^ k - 1 + 1) = dyadicPoint k (2 ^ k - 1) + 1 / (2 : ℝ) ^ k :=
        dyadicPoint_add_one k (2 ^ k - 1)
      linarith
    have hy1 : y ≤ 1 := hhi ▸ hy.2
    have hy0 : 1 - 1 / (2 : ℝ) ^ k ≤ y := hlo ▸ hy.1
    rw [abs_lt]
    constructor <;> linarith
  · have hx_lt : x < 1 := lt_of_le_of_ne hxI.2 hx1
    let m : ℕ := ⌊x * (2 : ℝ) ^ k⌋₊
    have hm_lt : m < 2 ^ k := by
      rw [Nat.floor_lt (mul_nonneg hxI.1 hpow_pos.le)]
      calc x * (2 : ℝ) ^ k < 1 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right hx_lt hpow_pos
        _ = ((2 ^ k : ℕ) : ℝ) := by simp
    have hmx_lo : dyadicPoint k m ≤ x :=
      dyadicPoint_le_real_iff.mpr (Nat.floor_le (mul_nonneg hxI.1 hpow_pos.le))
    have hmx_hi : x ≤ dyadicPoint k (m + 1) := by
      rw [real_le_dyadicPoint_iff]
      have := Nat.lt_floor_add_one (x * (2 : ℝ) ^ k)
      push_cast
      linarith
    refine ⟨k, m, hk_pos, hm_lt, ?_⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hwidth : dyadicPoint k (m + 1) - dyadicPoint k m = 1 / (2 : ℝ) ^ k := by
      rw [dyadicPoint_add_one]
      ring
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2]

/-- `tentMap 2` is topologically transitive on `[0, 1]`. -/
theorem tentMap_two_isTopTransitiveOnIcc : IsTopTransitiveOnIcc (tentMap 2) := by
  rw [isTopTransitiveOnIcc_iff]
  intro U V hU hV hUne hVne
  obtain ⟨k, m, _, hm, hsub⟩ := exists_dyadicInterval_subset_open hU hUne
  obtain ⟨y, hyV, hyI⟩ := hVne
  obtain ⟨x, hxJ, hfx⟩ := tentMap_two_iterate_surj_dyadicInterval k m hm hyI
  have hxI : x ∈ unitIcc :=
    ⟨le_trans (dyadicPoint_nonneg k m) hxJ.1,
      le_trans hxJ.2 (dyadicPoint_mem_unitIcc (Nat.succ_le_of_lt hm)).2⟩
  exact ⟨k, x, ⟨hsub hxJ, hxI⟩, hfx.symm ▸ ⟨hyV, hyI⟩⟩

/-- `tentMap 2` has dense periodic points in `[0, 1]`. -/
theorem tentMap_two_hasDensePeriodicPtsOnIcc : HasDensePeriodicPtsOnIcc (tentMap 2) := by
  rw [hasDensePeriodicPtsOnIcc_iff]
  intro U hU hUne
  obtain ⟨k, m, hk, hm, hsub⟩ := exists_dyadicInterval_subset_open hU hUne
  have hsurj := tentMap_two_iterate_surj_dyadicInterval k m hm
  obtain ⟨u, huJ, hfu⟩ := hsurj zero_mem_unitIcc
  obtain ⟨v, hvJ, hfv⟩ := hsurj one_mem_unitIcc
  have hJ_sub : Icc (dyadicPoint k m) (dyadicPoint k (m + 1)) ⊆ unitIcc := fun x hx =>
    ⟨le_trans (dyadicPoint_nonneg k m) hx.1,
      le_trans hx.2 (dyadicPoint_mem_unitIcc (Nat.succ_le_of_lt hm)).2⟩
  let g : ℝ → ℝ := fun x => (tentMap 2)^[k] x - x
  have hg_cont : Continuous g := ((continuous_tentMap 2).iterate k).sub continuous_id
  have hgu : g u ≤ 0 := by
    have := (hJ_sub huJ).1
    simp only [g, hfu]
    linarith
  have hgv : 0 ≤ g v := by
    have := (hJ_sub hvJ).2
    simp only [g, hfv]
    linarith
  have h0 : ∃ x ∈ Icc (dyadicPoint k m) (dyadicPoint k (m + 1)), g x = 0 := by
    rcases le_total u v with huv | hvu
    · obtain ⟨x, hx, hgx⟩ :=
        intermediate_value_Icc huv hg_cont.continuousOn ⟨hgu, hgv⟩
      exact ⟨x, ⟨le_trans huJ.1 hx.1, le_trans hx.2 hvJ.2⟩, hgx⟩
    · obtain ⟨x, hx, hgx⟩ :=
        intermediate_value_Icc' hvu hg_cont.continuousOn ⟨hgu, hgv⟩
      exact ⟨x, ⟨le_trans hvJ.1 hx.1, le_trans hx.2 huJ.2⟩, hgx⟩
  obtain ⟨x, hxJ, hgx⟩ := h0
  refine ⟨x, ⟨hsub hxJ, hJ_sub hxJ⟩, k, hk, ?_⟩
  change (tentMap 2)^[k] x = x
  linarith [hgx]

/-- `tentMap 2` has sensitive dependence on initial conditions on `[0, 1]` with sensitivity
constant `δ = 1 / 2`. -/
theorem tentMap_two_hasSensitiveDependenceOnIcc : HasSensitiveDependenceOnIcc (tentMap 2) := by
  rw [hasSensitiveDependenceOnIcc_iff]
  refine ⟨1 / 2, by norm_num, fun x hx ε hε => ?_⟩
  obtain ⟨k, m, _, hm, hsub⟩ :=
    exists_dyadicInterval_subset_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε, hx⟩
  have hsurj := tentMap_two_iterate_surj_dyadicInterval k m hm
  have hJ_sub : Icc (dyadicPoint k m) (dyadicPoint k (m + 1)) ⊆ unitIcc := fun y hy =>
    ⟨le_trans (dyadicPoint_nonneg k m) hy.1,
      le_trans hy.2 (dyadicPoint_mem_unitIcc (Nat.succ_le_of_lt hm)).2⟩
  by_cases hfx : (tentMap 2)^[k] x ≤ 1 / 2
  · obtain ⟨y, hyJ, hfy⟩ := hsurj one_mem_unitIcc
    have hy_ball : |y - x| < ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hsub hyJ
    refine ⟨y, hJ_sub hyJ, k, hy_ball, ?_⟩
    rw [hfy, abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨y, hyJ, hfy⟩ := hsurj zero_mem_unitIcc
    have hy_ball : |y - x| < ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hsub hyJ
    refine ⟨y, hJ_sub hyJ, k, hy_ball, ?_⟩
    rw [hfy, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith

/-- The full tent map `tentMap 2` is chaotic in Devaney's sense on `[0, 1]` (Remark 3,
`main.tex:318`). -/
theorem tentMap_two_isDevaneyChaoticOnIcc : IsDevaneyChaoticOnIcc (tentMap 2) :=
  isDevaneyChaoticOnIcc_iff.mpr
    ⟨tentMap_mapsTo_unitIcc (by norm_num) le_rfl, (continuous_tentMap 2).continuousOn,
      tentMap_two_isTopTransitiveOnIcc, tentMap_two_hasDensePeriodicPtsOnIcc,
      tentMap_two_hasSensitiveDependenceOnIcc⟩

/-- Remark 7 (`main.tex:387`): for `μ ∈ [0, 2]`, the tent map `f_μ` maps `[0, 1]` surjectively
onto `[0, 1]` if and only if `μ = 2`. -/
theorem tentMap_surjOn_unitIcc_iff {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) :
    SurjOn (tentMap μ) unitIcc unitIcc ↔ μ = 2 := by
  constructor
  · intro hsurj
    obtain ⟨x, _, hfx⟩ := hsurj one_mem_unitIcc
    have hle := tentMap_le_half_mul hμ0 x
    linarith
  · rintro rfl
    intro y hy
    refine ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [tentMap_of_le_half 2 (by linarith [hy.2])]
    ring

/-- Unconditional joint non-vacuity witness for all standing hypotheses of Section 3.1
(`main.tex:272, 318`): `(tentMap 2, tentEncoder)` is unimodal, Devaney chaotic, surjective on
`[0, 1]`, and maps onto the binary alphabet `Bool` via a non-constant step function. -/
theorem standing_hypotheses_nonvacuous :
    IsUnimodalOnIcc (tentMap 2) ∧
      IsDevaneyChaoticOnIcc (tentMap 2) ∧
      SurjOn (tentMap 2) unitIcc unitIcc ∧
      IsStepFunctionOnIcc tentEncoder ∧
      Function.Surjective tentEncoder := by
  refine ⟨tentMap_two_isUnimodalOnIcc, tentMap_two_isDevaneyChaoticOnIcc,
    (tentMap_surjOn_unitIcc_iff (by norm_num) le_rfl).mpr rfl,
    tentEncoder_isStepFunctionOnIcc, fun b => ?_⟩
  cases b
  · exact ⟨0, (tentEncoder_eq_false_iff 0).mpr (by norm_num)⟩
  · exact ⟨1, (tentEncoder_eq_true_iff 1).mpr (by norm_num)⟩

/-! ### Remark 5: Information-theoretic lower bound (`main.tex:353`) -/

/-- Remark 5 (`main.tex:353`): if `m < n`, no function from `n`-bit keys to `m`-bit outputs can
be injective, so an adversary observing fewer than `n` bits cannot uniquely determine an `n`-bit
secret key. -/
theorem short_prefix_not_injective_bitString {m n : ℕ} (h : m < n)
    (Φ : (Fin n → Bool) → (Fin m → Bool)) : ¬ Function.Injective Φ := by
  intro hinj
  have hle := Fintype.card_le_of_injective Φ hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) h
  omega

/-- Remark 5 (`main.tex:353`) on the `(2^n + 1)`-point dyadic grid `I_n`: even `m ≤ n` output bits
cannot injectively distinguish all `2^n + 1` points of `I_n`. -/
theorem short_prefix_not_injective_dyadicGrid {m n : ℕ} (h : m ≤ n)
    (Φ : Fin (2 ^ n + 1) → (Fin m → Bool)) : ¬ Function.Injective Φ := by
  intro hinj
  have hle := Fintype.card_le_of_injective Φ hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  omega

/-! ### Refutation 1: Step 1 root-count parity (`main.tex:295`) -/

/-- The preimage of the peak value `1` under `tentMap 2` in `[0, 1]` is the singleton `{1/2}`. -/
theorem tentMap_two_preimage_one :
    {x ∈ unitIcc | tentMap 2 x = 1} = {(1 : ℝ) / 2} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff, mem_unitIcc]
  constructor
  · rintro ⟨⟨_, _⟩, hfx⟩
    by_cases hx : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 hx] at hfx
      linarith
    · rw [tentMap_of_half_le 2 (le_of_not_ge hx)] at hfx
      linarith
  · rintro rfl
    exact ⟨⟨by norm_num, by norm_num⟩, by rw [tentMap_half]; norm_num⟩

/-- The combined root set `{x ∈ [0, 1] | f₂(x) = 1/2 ∨ f₂(x) = 1}` for the interval endpoints of
`tentEncoder⁻¹({true}) = (1/2, 1]` is `{1/4, 1/2, 3/4}`. -/
theorem tentMap_two_preimage_half_or_one :
    {x ∈ unitIcc | tentMap 2 x = 1 / 2 ∨ tentMap 2 x = 1} =
      {(1 : ℝ) / 4, 1 / 2, 3 / 4} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, mem_unitIcc]
  constructor
  · rintro ⟨⟨_, _⟩, hfx | hfx⟩
    · by_cases hx : x ≤ 1 / 2
      · rw [tentMap_of_le_half 2 hx] at hfx
        exact Or.inl (by linarith)
      · rw [tentMap_of_half_le 2 (le_of_not_ge hx)] at hfx
        exact Or.inr (Or.inr (by linarith))
    · by_cases hx : x ≤ 1 / 2
      · rw [tentMap_of_le_half 2 hx] at hfx
        exact Or.inr (Or.inl (by linarith))
      · rw [tentMap_of_half_le 2 (le_of_not_ge hx)] at hfx
        exact Or.inr (Or.inl (by linarith))
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
      rw [tentMap_of_le_half 2 (by norm_num)]
      norm_num
    · exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (by rw [tentMap_half]; norm_num)⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
      rw [tentMap_of_half_le 2 (by norm_num)]
      norm_num

/-- **Refutation of Section 3.1 Step 1 root-count parity (`main.tex:295`)**:
Even for the continuous unimodal Devaney-chaotic map `tentMap 2` and the 2-piece step function
`tentEncoder`, the root set `{x ∈ [0, 1] | f₂(x) = 1}` has odd cardinality `1`, and the combined
endpoint root set `{x ∈ [0, 1] | f₂(x) = 1/2 ∨ f₂(x) = 1}` for `c₁ = 1` has odd cardinality `3`. -/
theorem refute_step1_even_root_count :
    IsUnimodalOnIcc (tentMap 2) ∧
      IsDevaneyChaoticOnIcc (tentMap 2) ∧
      IsStepFunctionOnIcc tentEncoder ∧
      Odd (Set.ncard {x ∈ unitIcc | tentMap 2 x = 1}) ∧
      Odd (Set.ncard {x ∈ unitIcc | tentMap 2 x = 1 / 2 ∨ tentMap 2 x = 1}) := by
  refine ⟨tentMap_two_isUnimodalOnIcc, tentMap_two_isDevaneyChaoticOnIcc,
    tentEncoder_isStepFunctionOnIcc, ?_, ?_⟩
  · rw [tentMap_two_preimage_one, Set.ncard_singleton]
    exact odd_one
  · rw [tentMap_two_preimage_half_or_one]
    have hcard : Set.ncard ({(1 : ℝ) / 4, 1 / 2, 3 / 4} : Set ℝ) = 3 := by
      rw [Set.ncard_insert_of_notMem (by norm_num),
        Set.ncard_insert_of_notMem (by norm_num), Set.ncard_singleton]
    rw [hcard]
    exact ⟨1, by norm_num⟩

/-! ### Refutation 2: Step 2 strict shrinking and Remark 3 (`main.tex:297, 318`) -/

/-- A 2-piece threshold step function `g_θ(x) = decide (θ < x)` on `[0, 1]`. -/
@[expose]
noncomputable def thresholdStep (θ x : ℝ) : Bool :=
  by classical exact decide (θ < x)

/-- Every threshold function `thresholdStep θ` (`θ ∈ [0, 1]`) is a 2-piece step function on
`[0, 1]`. -/
theorem thresholdStep_isStepFunctionOnIcc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsStepFunctionOnIcc (thresholdStep θ) := by
  classical
  rw [isStepFunctionOnIcc_iff]
  refine ⟨{Icc (0 : ℝ) θ, Ioc θ 1}, ?_, ?_, ?_⟩
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact ordConnected_Icc
    · exact ordConnected_Ioc
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_Icc, mem_Ioc, mem_unitIcc]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> constructor <;> linarith
    · rintro ⟨ha, hb⟩
      by_cases hx : x ≤ θ
      · exact Or.inl ⟨ha, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, hb⟩
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact ⟨false, fun x hx => by simp [thresholdStep, not_lt.mpr hx.2]⟩
    · exact ⟨true, fun x hx => by simp [thresholdStep, hx.1]⟩

/-- For `(tentMap 2, thresholdStep (3/4))`, the Step 1 candidate set for `[true]` is
`(3/8, 5/8)`. -/
theorem tent_threshold_three_quarters_step1 :
    candidateSet (tentMap 2) (thresholdStep (3 / 4)) [true] = Ioo (3 / 8) (5 / 8) := by
  classical
  ext x
  simp only [mem_candidateSet_iff, thresholdStep, mem_unitIcc,
    mem_Ioo, List.length_singleton, Fin.forall_fin_one, Fin.val_zero, zero_add,
    Function.iterate_one, Fin.getElem_fin, List.getElem_cons_zero, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, _⟩, h⟩
    by_cases hx : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 hx] at h
      constructor <;> linarith
    · rw [tentMap_of_half_le 2 (le_of_not_ge hx)] at h
      constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_cases hx : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 hx]
      linarith
    · rw [tentMap_of_half_le 2 (le_of_not_ge hx)]
      linarith

/-- For `(tentMap 2, thresholdStep (3/4))`, every point in `(3/8, 5/8)` already yields `false` at
step 2, so the Step 2 candidate set for `[true, false]` equals Step 1's `(3/8, 5/8)`. -/
theorem tent_threshold_three_quarters_step2 :
    candidateSet (tentMap 2) (thresholdStep (3 / 4)) [true, false] = Ioo (3 / 8) (5 / 8) := by
  classical
  ext x
  rw [show ([true, false] : List Bool) = [true] ++ [false] from rfl, mem_candidateSet_concat_iff,
    tent_threshold_three_quarters_step1]
  simp only [mem_Ioo, thresholdStep, List.length_singleton]
  refine ⟨fun h => h.1, fun hx => ⟨hx, ?_⟩⟩
  have h1 : 3 / 4 < tentMap 2 x := by
    by_cases h : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 h]; linarith [hx.1]
    · rw [tentMap_of_half_le 2 (le_of_not_ge h)]; linarith [hx.2]
  have h1_le : tentMap 2 x ≤ 1 :=
    (tentMap_mapsTo_unitIcc (by norm_num) le_rfl ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
  have h2_le : (tentMap 2)^[1 + 1] x ≤ 3 / 4 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, tentMap_of_half_le 2 (by linarith)]
    linarith
  simp only [decide_eq_false_iff_not, not_lt]
  exact h2_le

/-- **Refutation of Section 3.1 Step 2 strict shrinking and Remark 3 (`main.tex:297, 318`)**:
Under all standing hypotheses (`tentMap 2` is unimodal and Devaney chaotic; `thresholdStep (3/4)`
is a 2-piece step function; output `[true, false]` is realized by the dyadic key `1/2 ∈ I_n` for
every `n ≥ 1`), the candidate interval does not strictly shrink (`A^(2) = A^(1) = (3/8, 5/8)`),
and no constant `C < 1` contracts its length. -/
theorem refute_remark3_strict_shrinking :
    IsUnimodalOnIcc (tentMap 2) ∧
      IsDevaneyChaoticOnIcc (tentMap 2) ∧
      IsStepFunctionOnIcc (thresholdStep (3 / 4)) ∧
      (∀ n ≥ 1, (1 : ℝ) / 2 ∈ dyadicGrid n ∧
        (1 : ℝ) / 2 ∈ candidateSet (tentMap 2) (thresholdStep (3 / 4)) [true, false]) ∧
      candidateSet (tentMap 2) (thresholdStep (3 / 4)) [true, false] =
        candidateSet (tentMap 2) (thresholdStep (3 / 4)) [true] ∧
      ∀ C < (1 : ℝ), ¬ ((5 / 8 - 3 / 8 : ℝ) ≤ C * (5 / 8 - 3 / 8)) := by
  refine ⟨tentMap_two_isUnimodalOnIcc, tentMap_two_isDevaneyChaoticOnIcc,
    thresholdStep_isStepFunctionOnIcc (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨⟨2 ^ (n - 1), ?_, ?_⟩, ?_⟩
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
    · have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
      symm
      rw [dyadicPoint_eq_iff, hpow]
      push_cast
      ring
    · rw [tent_threshold_three_quarters_step2]
      constructor <;> norm_num
  · rw [tent_threshold_three_quarters_step1, tent_threshold_three_quarters_step2]
  · intro C hC hle
    linarith

/-! ### Refutations 3 & 4: Remark 2 (`|E_i| ≤ 2s`) and Step 3 Eq. (4) (`main.tex:303, 314`) -/

/-- A 3-piece step function `bandEncoder : [0, 1] → Bool` equal to `true` on `(1/8, 1/4)` and
`false` on `[0, 1/8] ∪ [1/4, 1]`. -/
@[expose]
noncomputable def bandEncoder (x : ℝ) : Bool :=
  by classical exact decide ((1 : ℝ) / 8 < x ∧ x < 1 / 4)

/-- `bandEncoder` is a 3-piece step function on `[0, 1]`. -/
theorem bandEncoder_isStepFunctionOnIcc : IsStepFunctionOnIcc bandEncoder := by
  classical
  rw [isStepFunctionOnIcc_iff]
  refine ⟨{Icc (0 : ℝ) (1 / 8), Ioo (1 / 8) (1 / 4), Icc (1 / 4) 1}, ?_, ?_, ?_⟩
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl
    · exact ordConnected_Icc
    · exact ordConnected_Ioo
    · exact ordConnected_Icc
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_Icc, mem_Ioo, mem_unitIcc]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    · rintro ⟨h0, h1⟩
      by_cases ha : x ≤ 1 / 8
      · exact Or.inl ⟨h0, ha⟩
      · by_cases hb : x < 1 / 4
        · exact Or.inr (Or.inl ⟨lt_of_not_ge ha, hb⟩)
        · exact Or.inr (Or.inr ⟨le_of_not_gt hb, h1⟩)
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl
    · exact ⟨false, fun x hx => by
        simp only [bandEncoder, decide_eq_false_iff_not, not_and_or, not_lt]
        exact Or.inl hx.2⟩
    · exact ⟨true, fun x hx => by
        simp only [bandEncoder, decide_eq_true_eq]
        exact hx⟩
    · exact ⟨false, fun x hx => by
        simp only [bandEncoder, decide_eq_false_iff_not, not_and_or, not_lt]
        exact Or.inr hx.1⟩

/-- For `(tentMap 2, bandEncoder)`, the Step 1 candidate set for `[false]` is the union of `s = 3`
disjoint closed intervals `[0, 1/16] ∪ [1/8, 7/8] ∪ [15/16, 1]`. -/
theorem bandEncoder_step1_eq :
    candidateSet (tentMap 2) bandEncoder [false] =
      Icc (0 : ℝ) (1 / 16) ∪ Icc (1 / 8) (7 / 8) ∪ Icc (15 / 16) 1 := by
  classical
  ext x
  simp only [mem_candidateSet_iff, bandEncoder, mem_unitIcc, mem_union,
    mem_Icc, List.length_singleton, Fin.forall_fin_one, Fin.val_zero, zero_add,
    Function.iterate_one, Fin.getElem_fin, List.getElem_cons_zero, decide_eq_false_iff_not,
    not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    by_cases hx : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 hx] at h
      rcases h with hlo | hhi
      · exact Or.inl (Or.inl ⟨h0, by linarith⟩)
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · rw [tentMap_of_half_le 2 (le_of_not_ge hx)] at h
      rcases h with hlo | hhi
      · exact Or.inr ⟨by linarith, h1⟩
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  · rintro ((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩)
    · refine ⟨⟨h0, by linarith⟩, Or.inl ?_⟩
      rw [tentMap_of_le_half 2 (by linarith)]
      linarith
    · refine ⟨⟨by linarith, by linarith⟩, Or.inr ?_⟩
      by_cases hx : x ≤ 1 / 2
      · rw [tentMap_of_le_half 2 hx]; linarith
      · rw [tentMap_of_half_le 2 (le_of_not_ge hx)]; linarith
    · refine ⟨⟨by linarith, h1⟩, Or.inl ?_⟩
      rw [tentMap_of_half_le 2 (by linarith)]
      linarith

/-- Paired recursion producing `(fibUpper k, fibLower k)` at precision `k + 1`. -/
private def fibPair : ℕ → Finset ℕ × Finset ℕ
  | 0 => ({1}, ∅)
  | k + 1 =>
    let p := fibPair k
    ((p.1.image (fun m => 2 ^ (k + 2) - m)) ∪ (p.2.image (fun m => 2 ^ (k + 2) - m)), p.1)

/-- Recursive family of dyadic numerators at precision `k + 1` in `[1/2, 7/8]` whose full forward
orbit under `tentMap 2` avoids `(1/8, 1/4)`. -/
private def fibUpper (k : ℕ) : Finset ℕ := (fibPair k).1

/-- Recursive family of dyadic numerators at precision `k + 1` in `[1/4, 1/2)` whose full forward
orbit under `tentMap 2` avoids `(1/8, 1/4)`. -/
private def fibLower (k : ℕ) : Finset ℕ := (fibPair k).2

private theorem fibUpper_zero : fibUpper 0 = {1} := rfl
private theorem fibLower_zero : fibLower 0 = ∅ := rfl
private theorem fibUpper_succ (k : ℕ) :
    fibUpper (k + 1) =
      (fibUpper k).image (fun m => 2 ^ (k + 2) - m) ∪
        (fibLower k).image (fun m => 2 ^ (k + 2) - m) := rfl
private theorem fibLower_succ (k : ℕ) : fibLower (k + 1) = fibUpper k := rfl

/-- Numerator bounds for `fibUpper k` and `fibLower k` at precision `k + 1`. -/
private theorem fibBounds (k : ℕ) :
    (∀ m ∈ fibUpper k, 2 ^ k ≤ m ∧ 8 * m ≤ 7 * 2 ^ (k + 1)) ∧
      (∀ m ∈ fibLower k, 2 ^ k ≤ 2 * m ∧ m < 2 ^ k ∧ 8 * m ≤ 7 * 2 ^ k) := by
  induction k with
  | zero =>
    constructor
    · intro m hm
      rw [fibUpper_zero, Finset.mem_singleton] at hm
      subst hm
      omega
    · intro m hm
      rw [fibLower_zero] at hm
      exact absurd hm (Finset.notMem_empty m)
  | succ k ih =>
    rcases ih with ⟨ihU, ihL⟩
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    constructor
    · intro m hm
      rw [fibUpper_succ, Finset.mem_union] at hm
      rcases hm with hm1 | hm2
      · rcases Finset.mem_image.mp hm1 with ⟨a, ha, rfl⟩
        have h := ihU a ha
        omega
      · rcases Finset.mem_image.mp hm2 with ⟨a, ha, rfl⟩
        have h := ihL a ha
        omega
    · intro m hm
      rw [fibLower_succ] at hm
      have h := ihU m hm
      omega

/-- Exact Fibonacci cardinalities of `fibUpper k` and `fibLower k`. -/
private theorem fibCards (k : ℕ) :
    (fibUpper k).card = Nat.fib (k + 1) ∧ (fibLower k).card = Nat.fib k := by
  induction k with
  | zero =>
    simp [fibUpper_zero, fibLower_zero]
  | succ k ih =>
    rcases fibBounds k with ⟨hbU, hbL⟩
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    have hdisj :
        Disjoint ((fibUpper k).image (fun m => 2 ^ (k + 2) - m))
          ((fibLower k).image (fun m => 2 ^ (k + 2) - m)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩
      have ha' := hbU a ha
      have hb' := hbL b hb
      omega
    have hinjU : Set.InjOn (fun m => 2 ^ (k + 2) - m) (fibUpper k) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := hbU a ha
      have hb' := hbU b hb
      omega
    have hinjL : Set.InjOn (fun m => 2 ^ (k + 2) - m) (fibLower k) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := hbL a ha
      have hb' := hbL b hb
      omega
    constructor
    · rw [fibUpper_succ, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hinjU, Finset.card_image_of_injOn hinjL,
        ih.1, ih.2, Nat.fib_add_two, Nat.add_comm]
    · rw [fibLower_succ, ih.1]

/-- Every element of `fibUpper k ∪ fibLower k` has `bandEncoder ((tentMap 2)^[j] x) = false`
for every `j ≥ 1`. -/
private theorem fibOrbit_avoids_band (k : ℕ) :
    ∀ m ∈ fibUpper k ∪ fibLower k,
      ∀ j ≥ 1, chaoticStreamOutput (tentMap 2) bandEncoder j (dyadicPoint (k + 1) m) = false := by
  induction k with
  | zero =>
    intro m hm j hj
    rw [fibUpper_zero, fibLower_zero, Finset.union_empty, Finset.mem_singleton] at hm
    subst hm
    have hx : dyadicPoint 1 1 = 1 / 2 := by simpa using dyadicPoint_half 0
    rw [hx]
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
    cases j' with
    | zero =>
      have h1 : (tentMap 2)^[1] ((1 : ℝ) / 2) = 1 := by
        rw [Function.iterate_one, tentMap_half]
        norm_num
      classical
      change bandEncoder ((tentMap 2)^[1] ((1 : ℝ) / 2)) = false
      rw [h1]
      simp only [bandEncoder, decide_eq_false_iff_not, not_and_or, not_lt]
      exact Or.inr (by norm_num)
    | succ r =>
      have hstep2 : (tentMap 2)^[2] ((1 : ℝ) / 2) = 0 := by
        rw [Function.iterate_succ_apply', Function.iterate_one, tentMap_half]
        norm_num
      have hfix : ∀ t : ℕ, (tentMap 2)^[t] (0 : ℝ) = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply, tentMap_zero, iht]
      have hit : (tentMap 2)^[r + 1 + 1] ((1 : ℝ) / 2) = 0 := by
        have hsplit : r + 1 + 1 = r + 2 := by omega
        rw [hsplit, Function.iterate_add_apply, hstep2, hfix]
      classical
      change bandEncoder ((tentMap 2)^[r + 1 + 1] ((1 : ℝ) / 2)) = false
      rw [hit]
      simp only [bandEncoder, decide_eq_false_iff_not, not_and_or, not_lt]
      exact Or.inl (by norm_num)
  | succ k ih =>
    intro m hm j hj
    rcases fibBounds k with ⟨hbU, hbL⟩
    have hstep :
        ∃ a ∈ fibUpper k ∪ fibLower k,
          tentMap 2 (dyadicPoint (k + 2) m) = dyadicPoint (k + 1) a ∧
            (1 : ℝ) / 4 ≤ dyadicPoint (k + 1) a := by
      simp only [Finset.mem_union] at hm
      rcases hm with hmU | hmL
      · rw [fibUpper_succ, Finset.mem_union] at hmU
        rcases hmU with hmU1 | hmU2
        · rcases Finset.mem_image.mp hmU1 with ⟨a, ha, rfl⟩
          have hba := hbU a ha
          have ha_le : a ≤ 2 ^ (k + 2) := by
            have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
            omega
          have hhalf : (1 : ℝ) / 2 ≤ dyadicPoint (k + 2) (2 ^ (k + 2) - a) := by
            rw [real_le_dyadicPoint_iff, Nat.cast_sub ha_le]
            have h1 : (a : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
              have : a ≤ 2 ^ (k + 1) := by omega
              exact_mod_cast this
            have h2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]
            push_cast
            linarith
          have hval :
              tentMap 2 (dyadicPoint (k + 2) (2 ^ (k + 2) - a)) = dyadicPoint (k + 1) a := by
            rw [tentMap_of_half_le 2 hhalf, ← dyadicPoint_one_sub ha_le, sub_sub_cancel,
              dyadicPoint_succ]
            ring
          have hge : (1 : ℝ) / 4 ≤ dyadicPoint (k + 1) a := by
            rw [real_le_dyadicPoint_iff]
            have h1 : (2 : ℝ) ^ k ≤ (a : ℝ) := by exact_mod_cast hba.1
            have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
            linarith
          exact ⟨a, Finset.mem_union_left _ ha, hval, hge⟩
        · rcases Finset.mem_image.mp hmU2 with ⟨a, ha, rfl⟩
          have hba := hbL a ha
          have ha_le : a ≤ 2 ^ (k + 2) := by
            have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
            have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
            omega
          have hhalf : (1 : ℝ) / 2 ≤ dyadicPoint (k + 2) (2 ^ (k + 2) - a) := by
            rw [real_le_dyadicPoint_iff, Nat.cast_sub ha_le]
            have h1 : (a : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
              have h1' : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
              have : a ≤ 2 ^ (k + 1) := by omega
              exact_mod_cast this
            have h2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]
            push_cast
            linarith
          have hval :
              tentMap 2 (dyadicPoint (k + 2) (2 ^ (k + 2) - a)) = dyadicPoint (k + 1) a := by
            rw [tentMap_of_half_le 2 hhalf, ← dyadicPoint_one_sub ha_le, sub_sub_cancel,
              dyadicPoint_succ]
            ring
          have hge : (1 : ℝ) / 4 ≤ dyadicPoint (k + 1) a := by
            rw [real_le_dyadicPoint_iff]
            have h1 : (2 : ℝ) ^ k ≤ 2 * (a : ℝ) := by exact_mod_cast hba.1
            have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
            linarith
          exact ⟨a, Finset.mem_union_right _ ha, hval, hge⟩
      · rw [fibLower_succ] at hmL
        have hbm := hbU m hmL
        have hhalf : dyadicPoint (k + 2) m ≤ 1 / 2 := by
          rw [dyadicPoint_le_real_iff]
          have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            have : m ≤ 2 ^ (k + 1) := by omega
            exact_mod_cast this
          have h2 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]
          linarith
        have hval : tentMap 2 (dyadicPoint (k + 2) m) = dyadicPoint (k + 1) m := by
          rw [tentMap_of_le_half 2 hhalf, dyadicPoint_succ]
          ring
        have hge : (1 : ℝ) / 4 ≤ dyadicPoint (k + 1) m := by
          rw [real_le_dyadicPoint_iff]
          have h1 : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hbm.1
          have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ, mul_comm]
          linarith
        exact ⟨m, Finset.mem_union_left _ hmL, hval, hge⟩
    obtain ⟨a, ha, hval, hge⟩ := hstep
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
    cases j' with
    | zero =>
      classical
      change bandEncoder ((tentMap 2)^[1] (dyadicPoint (k + 2) m)) = false
      rw [Function.iterate_one, hval]
      simp only [bandEncoder, decide_eq_false_iff_not, not_and_or, not_lt]
      exact Or.inr hge
    | succ r =>
      rw [chaoticStreamOutput_succ, hval]
      exact ih a ha (r + 1) (Nat.succ_le_succ (Nat.zero_le r))

/-- Any two distinct dyadic points coming from `fibUpper k ∪ fibLower k` are separated by a point
`w` whose iterate at some step `1 ≤ j ≤ k + 1` enters `(1/8, 1/4)`, so they cannot lie in the same
interval (`OrdConnected` subset) of
`candidateSet (tentMap 2) bandEncoder (List.replicate (k + 1) false)`. -/
private theorem fibOrbit_separated (k : ℕ) :
    ∀ m₁ ∈ fibUpper k ∪ fibLower k, ∀ m₂ ∈ fibUpper k ∪ fibLower k, m₁ < m₂ →
      ∃ w ∈ Ioo (dyadicPoint (k + 1) m₁) (dyadicPoint (k + 1) m₂),
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 1 ∧
          chaoticStreamOutput (tentMap 2) bandEncoder j w = true := by
  induction k with
  | zero =>
    intro m₁ hm₁ m₂ hm₂ hlt
    rw [fibUpper_zero, fibLower_zero, Finset.union_empty, Finset.mem_singleton] at hm₁ hm₂
    omega
  | succ k ih =>
    intro m₁ hm₁ m₂ hm₂ hlt
    rcases fibBounds k with ⟨hbU, hbL⟩
    rcases fibBounds (k + 1) with ⟨hbU1, hbL1⟩
    simp only [Finset.mem_union] at hm₁ hm₂
    rcases hm₁ with hm₁U | hm₁L <;> rcases hm₂ with hm₂U | hm₂L
    · -- Both in `fibUpper (k + 1)`: reflected images in `fibUpper k ∪ fibLower k`
      rw [fibUpper_succ, Finset.mem_union] at hm₁U hm₂U
      have unpack : ∀ m,
          m ∈ (fibUpper k).image (fun m => 2 ^ (k + 2) - m) ∨
            m ∈ (fibLower k).image (fun m => 2 ^ (k + 2) - m) →
            ∃ a ∈ fibUpper k ∪ fibLower k, 2 ^ (k + 2) - a = m ∧ a < 2 ^ (k + 1) := by
        intro m hm
        rcases hm with hm1 | hm2
        · rcases Finset.mem_image.mp hm1 with ⟨a, ha, rfl⟩
          have h := hbU a ha
          have h2k : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          exact ⟨a, Finset.mem_union_left _ ha, rfl, by omega⟩
        · rcases Finset.mem_image.mp hm2 with ⟨a, ha, rfl⟩
          have h := hbL a ha
          have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
          exact ⟨a, Finset.mem_union_right _ ha, rfl, by omega⟩
      obtain ⟨a₁, ha₁, rfl, ha₁_lt⟩ := unpack m₁ hm₁U
      obtain ⟨a₂, ha₂, rfl, ha₂_lt⟩ := unpack m₂ hm₂U
      have ha_lt : a₂ < a₁ := by
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
        omega
      obtain ⟨w', hw', j, hj1, hjk, hjtrue⟩ := ih a₂ ha₂ a₁ ha₁ ha_lt
      refine ⟨1 - w' / 2, ?_, j + 1, Nat.succ_le_succ (Nat.zero_le j), by omega, ?_⟩
      · have ha₁_le : a₁ ≤ 2 ^ (k + 2) := by
          have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
          omega
        have ha₂_le : a₂ ≤ 2 ^ (k + 2) := by
          have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
          omega
        have heq1 : dyadicPoint (k + 2) (2 ^ (k + 2) - a₁) = 1 - dyadicPoint (k + 1) a₁ / 2 := by
          rw [← dyadicPoint_one_sub ha₁_le, dyadicPoint_succ]
        have heq2 : dyadicPoint (k + 2) (2 ^ (k + 2) - a₂) = 1 - dyadicPoint (k + 1) a₂ / 2 := by
          rw [← dyadicPoint_one_sub ha₂_le, dyadicPoint_succ]
        rw [heq1, heq2]
        exact ⟨by linarith [hw'.2], by linarith [hw'.1]⟩
      · have hw'_le : w' ≤ 1 :=
          le_trans hw'.2.le (dyadicPoint_mem_unitIcc ha₁_lt.le).2
        have hstep : tentMap 2 (1 - w' / 2) = w' := by
          rw [tentMap_of_half_le 2 (by linarith)]
          ring
        rw [chaoticStreamOutput_succ, hstep]
        exact hjtrue
    · -- Impossible: `m₁ ∈ fibUpper (k + 1)` implies `m₁ ≥ 2^(k+1) > m₂`
      have h1 := hbU1 m₁ hm₁U
      have h2 := hbL1 m₂ hm₂L
      omega
    · -- `m₁ ∈ fibLower (k + 1)` (`≤ 7/16`), `m₂ ∈ fibUpper (k + 1)` (`≥ 1/2`): `w = 29/64`
      have h1 := hbL1 m₁ hm₁L
      have h2 := hbU1 m₂ hm₂U
      have hpow1 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]
      have hx1_le : dyadicPoint (k + 2) m₁ ≤ 7 / 16 := by
        rw [dyadicPoint_le_real_iff]
        have hcast : 8 * (m₁ : ℝ) ≤ 7 * (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1.2.2
        linarith
      have hx2_ge : (1 : ℝ) / 2 ≤ dyadicPoint (k + 2) m₂ := by
        rw [real_le_dyadicPoint_iff]
        have hcast : (2 : ℝ) ^ (k + 1) ≤ (m₂ : ℝ) := by exact_mod_cast h2.1
        linarith
      refine ⟨29 / 64, ⟨by linarith, by linarith⟩, 2, by decide, by omega, ?_⟩
      have hstep1 : tentMap 2 ((29 : ℝ) / 64) = 29 / 32 := by
        rw [tentMap_of_le_half 2 (by norm_num)]
        norm_num
      have hstep2 : tentMap 2 ((29 : ℝ) / 32) = 3 / 16 := by
        rw [tentMap_of_half_le 2 (by norm_num)]
        norm_num
      classical
      rw [chaoticStreamOutput_succ, chaoticStreamOutput_succ, chaoticStreamOutput_zero,
        hstep1, hstep2]
      simp only [bandEncoder, decide_eq_true_eq]
      constructor <;> norm_num
    · -- Both in `fibLower (k + 1) = fibUpper k`: scale by `1/2`
      rw [fibLower_succ] at hm₁L hm₂L
      obtain ⟨w', hw', j, hj1, hjk, hjtrue⟩ :=
        ih m₁ (Finset.mem_union_left _ hm₁L) m₂ (Finset.mem_union_left _ hm₂L) hlt
      refine ⟨w' / 2, ?_, j + 1, Nat.succ_le_succ (Nat.zero_le j), by omega, ?_⟩
      · rw [dyadicPoint_succ (k + 1) m₁, dyadicPoint_succ (k + 1) m₂]
        exact ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
      · have hw'_le : w' ≤ 1 := by
          have h2 : m₂ ≤ 2 ^ (k + 1) := by
            have := hbU m₂ hm₂L
            omega
          exact le_trans hw'.2.le (dyadicPoint_mem_unitIcc h2).2
        have hstep : tentMap 2 (w' / 2) = w' := by
          rw [tentMap_of_le_half 2 (by linarith)]
          ring
        rw [chaoticStreamOutput_succ, hstep]
        exact hjtrue

/-- Elementary exponential lower bound on Fibonacci numbers: `2^k ≤ Nat.fib (2 * k + 1)`. -/
private theorem two_pow_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, Nat.fib_add_two, pow_succ]
    have hmono : Nat.fib (2 * k + 1) ≤ Nat.fib (2 * k + 1 + 1) :=
      Nat.fib_mono (Nat.le_succ _)
    omega

/-- Exponential Fibonacci growth beats every polynomial bound `C * (n + 1)^d`. -/
private theorem exists_poly_lt_fib (C d : ℕ) :
    ∃ n ≥ 1, C * (n + 1) ^ d < Nat.fib (n + 1) := by
  have htend : Filter.Tendsto (fun k : ℕ => ((C : ℝ) * ((2 * k + 1 : ℝ)) ^ d) / (2 : ℝ) ^ k)
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ d * ((1 : ℝ) / 2) ^ k)
        Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one d (by norm_num)
    have hmul : Filter.Tendsto
        (fun k : ℕ => ((C : ℝ) * (3 : ℝ) ^ d) * ((k : ℝ) ^ d * ((1 : ℝ) / 2) ^ k))
        Filter.atTop (nhds 0) := by
      simpa using hbase.const_mul ((C : ℝ) * (3 : ℝ) ^ d)
    refine squeeze_zero' ?_ ?_ hmul
    · exact Filter.Eventually.of_forall fun k => by positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have h2k : (2 * k + 1 : ℝ) ≤ 3 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hpow : (2 * k + 1 : ℝ) ^ d ≤ (3 : ℝ) ^ d * (k : ℝ) ^ d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2k d
      have hrew :
          ((C : ℝ) * (3 : ℝ) ^ d) * ((k : ℝ) ^ d * ((1 : ℝ) / 2) ^ k) =
            ((C : ℝ) * ((3 : ℝ) ^ d * (k : ℝ) ^ d)) / (2 : ℝ) ^ k := by
        rw [one_div_pow, div_eq_mul_inv]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C))
        (by positivity)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let k : ℕ := max 1 K
  have hk1 : 1 ≤ k := le_max_left 1 K
  have hlt_real : (C : ℝ) * (2 * k + 1 : ℝ) ^ d < (2 : ℝ) ^ k := by
    have h := hK k (le_max_right 1 K)
    rwa [div_lt_one (by positivity)] at h
  have hlt_nat : C * (2 * k + 1) ^ d < 2 ^ k := by exact_mod_cast hlt_real
  refine ⟨2 * k, by omega, lt_of_lt_of_le hlt_nat (two_pow_le_fib k)⟩

/-- **Refutation of Section 3.1 Remark 2 (`main.tex:314`)**:
Under all standing hypotheses (`tentMap 2` is unimodal and Devaney chaotic; `bandEncoder` is a
3-piece step function with `s = 3` Step-1 intervals), any decomposition of
`candidateSet (tentMap 2) bandEncoder (List.replicate n false)` into a finite family `E` of
intervals (`OrdConnected` subsets) satisfies `Nat.fib (n + 1) ≤ E.card`. In particular:
1. At `n = 5`, `E.card ≥ 8 > 6 = 2 * s`, refuting `|E_i| ≤ 2s`.
2. For every polynomial bound `C * (n + 1)^d`, there exists `n ≥ 1` with
   `C * (n + 1)^d < E.card`, refuting any polynomial upper bound on `|E_i|`. -/
theorem refute_remark2_interval_count :
    IsUnimodalOnIcc (tentMap 2) ∧
      IsDevaneyChaoticOnIcc (tentMap 2) ∧
      IsStepFunctionOnIcc bandEncoder ∧
      (∀ n ≥ 1, ∀ E : Finset (Set ℝ),
        (∀ J ∈ E, J.OrdConnected) →
        (⋃ J ∈ E, J) = candidateSet (tentMap 2) bandEncoder (List.replicate n false) →
        Nat.fib (n + 1) ≤ E.card) ∧
      (∀ C d : ℕ, ∃ n ≥ 1, C * (n + 1) ^ d < Nat.fib (n + 1)) := by
  refine ⟨tentMap_two_isUnimodalOnIcc, tentMap_two_isDevaneyChaoticOnIcc,
    bandEncoder_isStepFunctionOnIcc, ?_, exists_poly_lt_fib⟩
  intro n hn E hord hcov
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let S : Finset ℕ := fibUpper k ∪ fibLower k
  have hdisj_UL : Disjoint (fibUpper k) (fibLower k) := by
    rw [Finset.disjoint_left]
    intro m hmU hmL
    have h1 := (fibBounds k).1 m hmU
    have h2 := (fibBounds k).2 m hmL
    omega
  have hcardS : S.card = Nat.fib (k + 2) := by
    have hc := fibCards k
    rw [Finset.card_union_of_disjoint hdisj_UL, hc.1, hc.2, Nat.fib_add_two, Nat.add_comm]
  have hmem : ∀ m ∈ S,
      dyadicPoint (k + 1) m ∈
        candidateSet (tentMap 2) bandEncoder (List.replicate (k + 1) false) := by
    intro m hm
    have hm_le : m ≤ 2 ^ (k + 1) := by
      simp only [S, Finset.mem_union] at hm
      rcases hm with hmU | hmL
      · have := (fibBounds k).1 m hmU; omega
      · have := (fibBounds k).2 m hmL
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
    refine ⟨dyadicPoint_mem_unitIcc hm_le, fun i => ?_⟩
    have hget : (List.replicate (k + 1) false)[i] = false := by simp
    rw [hget]
    exact fibOrbit_avoids_band k m hm (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  classical
  have hex : ∀ m ∈ S, ∃ J ∈ E, dyadicPoint (k + 1) m ∈ J := by
    intro m hm
    have hmemU := hmem m hm
    rw [← hcov] at hmemU
    simpa only [mem_iUnion, exists_prop] using hmemU
  choose f hfE hfm using hex
  let g : ℕ → Set ℝ := fun m => if hm : m ∈ S then f m hm else ∅
  have hinj : Set.InjOn g S := by
    intro m₁ hm₁' m₂ hm₂' heq
    have hm₁ : m₁ ∈ S := Finset.mem_coe.mp hm₁'
    have hm₂ : m₂ ∈ S := Finset.mem_coe.mp hm₂'
    have hf_eq : f m₁ hm₁ = f m₂ hm₂ := by
      have h1 : g m₁ = f m₁ hm₁ := by simp [g, hm₁]
      have h2 : g m₂ = f m₂ hm₂ := by simp [g, hm₂]
      exact h1.symm.trans (heq.trans h2)
    by_contra hne
    have hsep :
        ∃ w ∈ Ioo (dyadicPoint (k + 1) (min m₁ m₂)) (dyadicPoint (k + 1) (max m₁ m₂)),
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 1 ∧
            chaoticStreamOutput (tentMap 2) bandEncoder j w = true := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using
          fibOrbit_separated k m₁ hm₁ m₂ hm₂ hlt
      · simpa [min_eq_right hgt.le, max_eq_left hgt.le] using
          fibOrbit_separated k m₂ hm₂ m₁ hm₁ hgt
    obtain ⟨w, hwI, j, hj1, hjk, hjtrue⟩ := hsep
    have hJord : (f m₁ hm₁).OrdConnected := hord _ (hfE m₁ hm₁)
    have hm1J : dyadicPoint (k + 1) m₁ ∈ f m₁ hm₁ := hfm m₁ hm₁
    have hm2J : dyadicPoint (k + 1) m₂ ∈ f m₁ hm₁ := hf_eq ▸ hfm m₂ hm₂
    have hwJ : w ∈ f m₁ hm₁ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [min_eq_left hlt.le, max_eq_right hlt.le] at hwI
        exact hJord.out hm1J hm2J ⟨hwI.1.le, hwI.2.le⟩
      · simp only [min_eq_right hgt.le, max_eq_left hgt.le] at hwI
        exact hJord.out hm2J hm1J ⟨hwI.1.le, hwI.2.le⟩
    have hwCand : w ∈ candidateSet (tentMap 2) bandEncoder (List.replicate (k + 1) false) := by
      rw [← hcov]
      exact mem_iUnion₂.mpr ⟨f m₁ hm₁, hfE m₁ hm₁, hwJ⟩
    have hj_lt : j - 1 < (List.replicate (k + 1) false).length := by
      simp only [List.length_replicate]
      omega
    have hfalse := hwCand.2 ⟨j - 1, hj_lt⟩
    have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    have hget : (List.replicate (k + 1) false)[(⟨j - 1, hj_lt⟩ : Fin _)] = false := by simp
    rw [hj_eq, hget, hjtrue] at hfalse
    exact Bool.noConfusion hfalse
  have himg_sub : S.image g ⊆ E := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨m, hm, rfl⟩
    have : g m = f m hm := by simp [g, hm]
    rw [this]
    exact hfE m hm
  calc Nat.fib (k + 1 + 1) = S.card := hcardS.symm
    _ = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ E.card := Finset.card_le_card himg_sub

/-- **Refutation of Section 3.1 Step 3 Equation (4) (`main.tex:303`)**:
Under all standing hypotheses (`tentMap 2` is unimodal and Devaney chaotic; `bandEncoder` is a
3-piece step function), for EVERY security parameter `n ≥ 1` and EVERY observation length `t : ℕ`
(including any `t = poly(n) > n`), the realized all-zero stream `List.replicate t false` admits
a finite set `S` of at least `Nat.fib (n + 1)` distinct candidate dyadic keys in `I_n`.
Consequently, `|A^(t) ∩ I_n|` exceeds every polynomial bound `C * (n + 1)^d`. -/
theorem refute_step3_poly_dyadic_candidates :
    IsUnimodalOnIcc (tentMap 2) ∧
      IsDevaneyChaoticOnIcc (tentMap 2) ∧
      IsStepFunctionOnIcc bandEncoder ∧
      (∀ n ≥ 1, ∀ t : ℕ,
        ∃ S : Finset ℝ,
          S.card = Nat.fib (n + 1) ∧
          (↑S : Set ℝ) ⊆
            candidateSet (tentMap 2) bandEncoder (List.replicate t false) ∩ dyadicGrid n) ∧
      (∀ C d : ℕ, ∃ n ≥ 1, C * (n + 1) ^ d < Nat.fib (n + 1)) := by
  refine ⟨tentMap_two_isUnimodalOnIcc, tentMap_two_isDevaneyChaoticOnIcc,
    bandEncoder_isStepFunctionOnIcc, ?_, exists_poly_lt_fib⟩
  intro n hn t
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let M : Finset ℕ := fibUpper k ∪ fibLower k
  have hdisj_UL : Disjoint (fibUpper k) (fibLower k) := by
    rw [Finset.disjoint_left]
    intro m hmU hmL
    have h1 := (fibBounds k).1 m hmU
    have h2 := (fibBounds k).2 m hmL
    omega
  have hcardM : M.card = Nat.fib (k + 2) := by
    have hc := fibCards k
    rw [Finset.card_union_of_disjoint hdisj_UL, hc.1, hc.2, Nat.fib_add_two, Nat.add_comm]
  classical
  refine ⟨M.image (dyadicPoint (k + 1)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective M (dyadicPoint_injective (k + 1)), hcardM]
  · intro x hx
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have hm_le : m ≤ 2 ^ (k + 1) := by
      simp only [M, Finset.mem_union] at hm
      rcases hm with hmU | hmL
      · have := (fibBounds k).1 m hmU; omega
      · have := (fibBounds k).2 m hmL
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
    refine ⟨⟨dyadicPoint_mem_unitIcc hm_le, fun i => ?_⟩, dyadicPoint_mem_dyadicGrid hm_le⟩
    have hget : (List.replicate t false)[i] = false := by simp
    rw [hget]
    exact fibOrbit_avoids_band k m hm (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))

end Papers.arxiv_2405_03038
