module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import PaperLib.Analysis.BanachIdeal.PIntegral
public import PaperLib.Analysis.Normed.BanachLattice.LatticeAlgebra
public import PaperLib.Analysis.SequenceSpace.Basic
public import Papers.arxiv_2401_08792.ClosednessAndDuality
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Analysis.Normed.BanachLattice.Kakutani
import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Papers.arxiv_2401_08792.GrothendieckLemma
import Papers.arxiv_2401_08792.SequenceExamples
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Function-Space Examples and the Example 1 Rademacher Norm Erratum

Formalization of all function-space examples and the Example 1 Rademacher distance erratum from
Emelyanov, Erkurşun-Özcan, and Gorokhova, *d-Operators in Banach Lattices* (`arXiv:2401.08792`),
under standard Lean axioms:

1. **Rademacher functions on `unitInterval` and Example 1**:
   - `rademacherFun`, `rademacherPosFun`, `rademacherPosLpInfty`, and the canonical embedding
     `lpInftyToLp p hp : Lp ℝ ∞ volume →L[ℝ] Lp ℝ (ENNReal.ofReal p) volume` (`1 ≤ p < ∞`).
   - Exact `L^p` separation `norm_lpInftyToLp_rademacherPos_sub`:
     `‖T(r_m^+) - T(r_n^+)‖_p = 2^{-1/p}` for `m ≠ n`, proving `¬ IsCompactOperator T` and
     correcting the paper's `2^{-2/p}` misprint in `main.tex` line 251.
   - `isDCompact_lpInftyToLp`: `T ∈ d-K(L^∞[0, 1], L^p[0, 1])` for all `1 ≤ p < ∞`.
2. **Example 3 and Example 6**:
   - `isDLimited_lpInftyToLp_one` and `not_isLimitedOperator_lpInftyToLp_one`:
     `L^∞[0, 1] ↪ L^1[0, 1]` lies in `d-Lim \ Lim` (by separability of `L^1[0, 1]`).
   - `isDAndrews_lpInftyToLp` and `not_isAndrewsOperator_lpInftyToLp`:
     for `1 < p < ∞`, `L^∞[0, 1] ↪ L^p[0, 1]` lies in `d-And \ And` (by reflexivity of
     `L^p[0, 1]`).
3. **Example 2 (`\label{example-d-wc0}`, `T : C[0, 1] → c`)**:
   - `evalOneDivSuccCLM : ContinuousMap unitInterval ℝ →L[ℝ] SequenceSpace.ConvergentSeq ℝ`,
     `(Tf)_k = f(1 / (k + 1))`.
   - `isDWeaklyCompact_evalOneDivSuccCLM`: `T ∈ d-W(C[0, 1], c)` via AM-AL duality (`(C[0, 1])'`
     is an AL-space, hence a KB-space) and Theorem 2.
   - `not_isWeaklyCompact_evalOneDivSuccCLM` and `not_isDCompact_evalOneDivSuccCLM`:
     `T ∉ W(C[0, 1], c)` and `T ∉ d-K(C[0, 1], c)`.

## Source correspondence (`main.tex`)

- `\label{example-d-c0}` (Example 1): `rademacherFun`, `rademacherPosFun`,
  `rademacherPosLpInfty`, `lpInftyToLp`, `norm_lpInftyToLp_rademacherPos_sub`,
  `not_isCompactOperator_lpInftyToLp`, `isDCompact_lpInftyToLp`
- `\label{example-d-wc0}` (Example 2): `evalOneDivSuccCLM`,
  `isDWeaklyCompact_evalOneDivSuccCLM`, `not_isWeaklyCompact_evalOneDivSuccCLM`,
  `not_isDCompact_evalOneDivSuccCLM`
- `\label{example-d-L0}` (Example 3): `isDLimited_lpInftyToLp_one`,
  `not_isLimitedOperator_lpInftyToLp_one`
- `\label{example-d-And0}` (Example 6): `isDAndrews_lpInftyToLp`,
  `not_isAndrewsOperator_lpInftyToLp`

## Formalization Notes

- Section 2.2, Example 1 (`\label{example-d-c0}`, `main.tex` line 251) states
  `‖T(r_n^+) - T(r_m^+)‖_p = 2^{-2/p}` for `n ≠ m`. Since `|r_n^+ - r_m^+| = 1` on a set of
  Lebesgue measure `1 / 2` (rather than `1 / 4`), the exact `L^p` norm is `2^{-1/p}`
  (`norm_lpInftyToLp_rademacherPos_sub`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContinuousMap ENNReal NNReal Pointwise unitInterval

namespace Papers.arxiv_2401_08792

/-! ### Section 1: Rademacher Functions on `unitInterval` and Example 1 -/

section RademacherAndExample1

/-- The `n`-th Rademacher function `r_n` on `[0, 1]`, taking values `±1` on dyadic intervals of
length `2^{-(n+1)}`. -/
noncomputable def rademacherFun (n : ℕ) (t : I) : ℝ :=
  if Odd ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ then -1 else 1

/-- The positive part `r_n^+ = max(r_n, 0)` of the `n`-th Rademacher function on `[0, 1]`. -/
noncomputable def rademacherPosFun (n : ℕ) (t : I) : ℝ :=
  if Even ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ then 1 else 0

lemma rademacherPosFun_eq_max (n : ℕ) (t : I) :
    rademacherPosFun n t = max (rademacherFun n t) 0 := by
  dsimp only [rademacherPosFun, rademacherFun]
  rcases Nat.even_or_odd ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ with he | ho
  · have hno : ¬ Odd ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ := Nat.not_odd_iff_even.mpr he
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, ite_eq_right_iff.mpr fun h ↦ absurd h hno]
    norm_num
  · have hne : ¬ Even ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd ho h]
    norm_num

lemma measurable_rademacherPosFun (n : ℕ) : Measurable (rademacherPosFun n) := by
  have hfloor : Measurable fun t : I ↦ ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_subtype_coe)
  exact Measurable.ite (hfloor (MeasurableSet.of_discrete (s := {k : ℕ | Even k})))
    measurable_const measurable_const

lemma memLp_rademacherPosFun (n : ℕ) : MemLp (rademacherPosFun n) ∞ (volume : Measure I) :=
  memLp_top_of_bound (measurable_rademacherPosFun n).aestronglyMeasurable 1 <|
    Eventually.of_forall fun t ↦ by
      dsimp only [rademacherPosFun]
      split_ifs <;> norm_num

/-- The positive part `r_n^+` as an element of `L^∞[0, 1]`. -/
noncomputable def rademacherPosLpInfty (n : ℕ) : Lp ℝ ∞ (volume : Measure I) :=
  (memLp_rademacherPosFun n).toLp (rademacherPosFun n)

lemma norm_rademacherPosLpInfty_le_one (n : ℕ) : ‖rademacherPosLpInfty n‖ ≤ 1 := by
  dsimp only [rademacherPosLpInfty]
  rw [Lp.norm_toLp (rademacherPosFun n) (memLp_rademacherPosFun n)]
  have hle : eLpNorm (rademacherPosFun n) ∞ (volume : Measure I) ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_exponent_top]
    · exact eLpNormEssSup_le_of_ae_bound
        (Eventually.of_forall fun t ↦ by dsimp only [rademacherPosFun]; split_ifs <;> norm_num)
    · exact (measurable_rademacherPosFun n).aestronglyMeasurable
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (by simpa using hle)).trans_eq ENNReal.toReal_one

/-- Canonical continuous linear embedding `L^∞[0, 1] →L[ℝ] L^p[0, 1]` for `1 ≤ p < ∞`. -/
noncomputable def lpInftyToLp (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp ℝ ∞ (volume : Measure I) →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume : Measure I) :=
  MeasureTheory.Lp.inclusionCLM ℝ (volume : Measure I) (p := ENNReal.ofReal p) (q := ∞) le_top

private noncomputable def dyadicIco (N k : ℕ) : Set I :=
  Subtype.val ⁻¹' Set.Ico ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N)

private lemma measurableSet_dyadicIco (N k : ℕ) : MeasurableSet (dyadicIco N k) :=
  measurableSet_Ico.preimage measurable_subtype_coe

private lemma pairwiseDisjoint_dyadicIco (N : ℕ) :
    Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (dyadicIco N k₁) (dyadicIco N k₂) := by
  suffices hlt : ∀ k₁ k₂ : ℕ, k₁ < k₂ → Disjoint (dyadicIco N k₁) (dyadicIco N k₂) from
    fun k₁ k₂ hne ↦ (lt_or_gt_of_ne hne).elim (hlt k₁ k₂) fun h ↦ (hlt k₂ k₁ h).symm
  intro k₁ k₂ hk
  rw [Set.disjoint_left]
  intro t ht1 ht2
  have h1 : ((t : ℝ)) < ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := ht1.2
  have h2 : ((k₂ : ℝ) / (2 : ℝ) ^ N) ≤ (t : ℝ) := ht2.1
  have hle : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hdiv : ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ (k₂ : ℝ) / (2 : ℝ) ^ N :=
    div_le_div_of_nonneg_right hle hpow.le
  linarith

private lemma volume_dyadicIco {N k : ℕ} (hk : k < 2 ^ N) :
    (volume : Measure I) (dyadicIco N k) = ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ N) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hsub : Set.Ico ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ⊆ I := by
    intro x hx
    rw [Set.mem_Icc]
    refine ⟨(div_nonneg (Nat.cast_nonneg k) hpow.le).trans hx.1, ?_⟩
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.succ_le_of_lt hk
    exact hx.2.le.trans ((div_le_div_of_nonneg_right hle hpow.le).trans_eq (div_self hpow.ne'))
  rw [unitInterval.volume_apply]
  have himg : (Subtype.val : I → ℝ) '' dyadicIco N k =
      Set.Ico ((k : ℝ) / (2 : ℝ) ^ N) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) := by
    ext x
    simp only [dyadicIco, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
  rw [himg, Real.volume_Ico]
  congr 1
  push_cast
  ring

private lemma floor_dyadic_eq {N k : ℕ} {t : I} (ht : t ∈ dyadicIco N k) :
    ⌊(2 : ℝ) ^ N * (t : ℝ)⌋₊ = k := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hlo : (k : ℝ) ≤ (2 : ℝ) ^ N * (t : ℝ) := by
    have := (div_le_iff₀ hpow).mp ht.1
    linarith
  have hhi : (2 : ℝ) ^ N * (t : ℝ) < (k : ℝ) + 1 := by
    have h1 := (lt_div_iff₀ hpow).mp ht.2
    have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    linarith
  exact (Nat.floor_eq_iff (mul_nonneg hpow.le t.2.1)).mpr ⟨hlo, hhi⟩

private lemma floor_dyadic_sub_eq {m n k : ℕ} (hmn : m < n) {t : I}
    (ht : t ∈ dyadicIco (n + 1) k) :
    ⌊(2 : ℝ) ^ (m + 1) * (t : ℝ)⌋₊ = k / 2 ^ (n - m) := by
  have hN : n + 1 = (m + 1) + (n - m) := by omega
  have hpow_m : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hpow_d : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  have hfloor_n : ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊ = k := floor_dyadic_eq ht
  have hprod : (2 : ℝ) ^ (n + 1) * (t : ℝ) =
      ((2 : ℝ) ^ (m + 1) * (t : ℝ)) * (2 : ℝ) ^ (n - m) := by
    rw [hN, pow_add]; ring
  rw [hprod] at hfloor_n
  have hnonneg : 0 ≤ (2 : ℝ) ^ (m + 1) * (t : ℝ) := mul_nonneg hpow_m.le t.2.1
  have hbounds := (Nat.floor_eq_iff (mul_nonneg hnonneg hpow_d.le)).mp hfloor_n
  let d : ℕ := 2 ^ (n - m)
  have hd_pos : 0 < d := Nat.two_pow_pos (n - m)
  have hdiv_lo : ((k / d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (t : ℝ) := by
    have hmul : (k / d) * d ≤ k := Nat.div_mul_le_self k d
    have hmul_r : ((k / d : ℕ) : ℝ) * (2 : ℝ) ^ (n - m) ≤ (k : ℝ) := by
      exact_mod_cast hmul
    have hprod_le : ((k / d : ℕ) : ℝ) * (2 : ℝ) ^ (n - m) ≤
        ((2 : ℝ) ^ (m + 1) * (t : ℝ)) * (2 : ℝ) ^ (n - m) := hmul_r.trans hbounds.1
    exact le_of_mul_le_mul_right hprod_le hpow_d
  have hdiv_hi : (2 : ℝ) ^ (m + 1) * (t : ℝ) < ((k / d : ℕ) : ℝ) + 1 := by
    have hlt : k + 1 ≤ (k / d + 1) * d := by
      rw [Nat.add_one_mul]
      exact Nat.succ_le_of_lt (Nat.lt_div_mul_add hd_pos)
    have hlt_r : (k : ℝ) + 1 ≤ (((k / d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by
      exact_mod_cast hlt
    have hprod_lt : ((2 : ℝ) ^ (m + 1) * (t : ℝ)) * (2 : ℝ) ^ (n - m) <
        (((k / d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (n - m) := hbounds.2.trans_le hlt_r
    exact lt_of_mul_lt_mul_right hprod_lt hpow_d.le
  exact (Nat.floor_eq_iff hnonneg).mpr ⟨hdiv_lo, hdiv_hi⟩

private lemma card_rademacher_diff_dyadic {m n : ℕ} (hmn : m < n) :
    ((Finset.range (2 ^ (n + 1))).filter
      fun k ↦ ¬ (Even (k / 2 ^ (n - m)) ↔ Even k)).card = 2 ^ n := by
  let S := (Finset.range (2 ^ (n + 1))).filter
    fun k ↦ ¬ (Even (k / 2 ^ (n - m)) ↔ Even k)
  let f : ℕ → ℕ := fun q ↦ 2 * q + if Even (q / 2 ^ (n - m - 1)) then 1 else 0
  have hf_mem : ∀ q ∈ Finset.range (2 ^ n), f q ∈ S := by
    intro q hq
    have hq_lt : q < 2 ^ n := Finset.mem_range.mp hq
    have hpow_eq : 2 ^ (n - m) = 2 * 2 ^ (n - m - 1) := by
      have : n - m = (n - m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiv_q : f q / 2 ^ (n - m) = q / 2 ^ (n - m - 1) := by
      dsimp only [f]
      rw [hpow_eq, ← Nat.div_div_eq_div_mul]
      split_ifs <;> congr 1 <;> omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · dsimp only [f]; rw [pow_succ']; split_ifs <;> omega
    · rw [hdiv_q]
      dsimp only [f]
      split_ifs with he
      · intro hiff
        have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
        exact (Nat.not_even_iff_odd.mpr hodd) (hiff.mp he)
      · intro hiff
        have heven : Even (2 * q + 0) := ⟨q, by omega⟩
        exact he (hiff.mpr heven)
  have hf_inj : Set.InjOn f (Finset.range (2 ^ n)) := by
    intro q₁ _ q₂ _ hfq
    dsimp only [f] at hfq
    split_ifs at hfq <;> omega
  have hf_surj : Set.SurjOn f (Finset.range (2 ^ n)) S := by
    intro k hk
    obtain ⟨hk_range, hk_prop⟩ := Finset.mem_filter.mp hk
    have hk_lt : k < 2 ^ (n + 1) := Finset.mem_range.mp hk_range
    refine ⟨k / 2, Finset.mem_range.mpr ?_, ?_⟩
    · rw [pow_succ'] at hk_lt; omega
    · have hpow_eq : 2 ^ (n - m) = 2 * 2 ^ (n - m - 1) := by
        have : n - m = (n - m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hdiv_k : k / 2 ^ (n - m) = (k / 2) / 2 ^ (n - m - 1) := by
        rw [hpow_eq, ← Nat.div_div_eq_div_mul]
      dsimp only [f]
      split_ifs with he
      · have hnot_even : ¬ Even k := fun hek ↦ hk_prop (hdiv_k ▸ ⟨fun _ ↦ hek, fun _ ↦ he⟩)
        have hodd : Odd k := Nat.not_even_iff_odd.mp hnot_even
        obtain ⟨r, rfl⟩ := hodd
        omega
      · have heven : Even k := by
          by_contra hnot
          exact hk_prop ⟨fun h ↦ absurd (hdiv_k ▸ h) he, fun h ↦ absurd h hnot⟩
        obtain ⟨r, rfl⟩ := heven
        omega
  have hcard := Finset.card_bij (fun q _ ↦ f q) hf_mem (fun q₁ h₁ q₂ h₂ h ↦ hf_inj h₁ h₂ h)
    (fun k hk ↦ let ⟨q, hq, hfq⟩ := hf_surj hk; ⟨q, hq, hfq⟩)
  simpa only [Finset.card_range] using hcard.symm

private lemma integral_rademacherPos_sub_rpow {m n : ℕ} (hmn : m < n) {p : ℝ} (hp : 1 ≤ p) :
    ∫ t : I, |rademacherPosFun m t - rademacherPosFun n t| ^ p ∂volume = 1 / 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let U : Set I := ⋃ k ∈ Finset.range (2 ^ (n + 1)), dyadicIco (n + 1) k
  have hU_eq : U = {t : I | (t : ℝ) < 1} := by
    ext t
    simp only [U, mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨k, hk, ht⟩
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.succ_le_of_lt hk
      exact ht.2.trans_le ((div_le_div_of_nonneg_right hle hpow.le).trans_eq (div_self hpow.ne'))
    · intro ht1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      let k : ℕ := ⌊(2 : ℝ) ^ (n + 1) * (t : ℝ)⌋₊
      have hk_lt : k < 2 ^ (n + 1) := by
        rw [Nat.floor_lt (mul_nonneg hpow.le t.2.1)]
        have : (2 : ℝ) ^ (n + 1) * (t : ℝ) < (2 : ℝ) ^ (n + 1) * 1 :=
          mul_lt_mul_of_pos_left ht1 hpow
        simpa only [mul_one, Nat.cast_pow, Nat.cast_ofNat] using this
      refine ⟨k, hk_lt, ?_, ?_⟩
      · exact (div_le_iff₀ hpow).mpr
          ((Nat.floor_le (mul_nonneg hpow.le t.2.1)).trans_eq (mul_comm _ _))
      · refine (lt_div_iff₀ hpow).mpr ?_
        have hlt1 : (2 : ℝ) ^ (n + 1) * (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith
  have hcompl : Uᶜ = ({⟨1, right_mem_Icc.mpr zero_le_one⟩} : Set I) := by
    rw [hU_eq]
    ext t
    change ¬ ((t : ℝ) < 1) ↔ t = ⟨1, right_mem_Icc.mpr zero_le_one⟩
    rw [not_lt, Subtype.ext_iff]
    exact ⟨fun h ↦ le_antisymm t.2.2 h, fun h ↦ h ▸ le_rfl⟩
  have hae_U : ∀ᵐ t ∂(volume : Measure I), t ∈ U := by
    rw [ae_iff]
    change (volume : Measure I) Uᶜ = 0
    rw [hcompl]
    exact measure_singleton _
  have hint_U : ∫ t : I, |rademacherPosFun m t - rademacherPosFun n t| ^ p ∂volume =
      ∫ t in U, |rademacherPosFun m t - rademacherPosFun n t| ^ p ∂volume :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero
      (by filter_upwards [hae_U] with t ht hnot; exact absurd ht hnot)).symm
  have hint_biUnion :
      ∫ t in U, |rademacherPosFun m t - rademacherPosFun n t| ^ p ∂volume =
        ∑ k ∈ Finset.range (2 ^ (n + 1)),
          ∫ t in dyadicIco (n + 1) k, |rademacherPosFun m t - rademacherPosFun n t| ^ p ∂volume :=
    integral_biUnion_finset (Finset.range (2 ^ (n + 1)))
      (fun k _ ↦ measurableSet_dyadicIco (n + 1) k)
      (fun k₁ _ k₂ _ hne ↦ pairwiseDisjoint_dyadicIco (n + 1) hne)
      (fun _ _ ↦ (Integrable.of_bound
        (((measurable_rademacherPosFun m).sub (measurable_rademacherPosFun n)).norm.pow_const
          p).aestronglyMeasurable
        (2 ^ p) (Eventually.of_forall fun t ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ (zero_le_one.trans hp)
          dsimp only [rademacherPosFun]
          split_ifs <;> norm_num)).integrableOn)
  rw [hint_U, hint_biUnion]
  have hterm : ∀ k ∈ Finset.range (2 ^ (n + 1)),
      (∫ t in dyadicIco (n + 1) k,
        |rademacherPosFun m t - rademacherPosFun n t| ^ p ∂volume) =
        if ¬ (Even (k / 2 ^ (n - m)) ↔ Even k) then (1 : ℝ) / (2 : ℝ) ^ (n + 1) else 0 := by
    intro k hk
    have hk_lt : k < 2 ^ (n + 1) := Finset.mem_range.mp hk
    have hcongr : Set.EqOn (fun t : I ↦ |rademacherPosFun m t - rademacherPosFun n t| ^ p)
        (fun _ : I ↦ if ¬ (Even (k / 2 ^ (n - m)) ↔ Even k) then 1 else 0)
        (dyadicIco (n + 1) k) := by
      intro t ht
      dsimp only [rademacherPosFun]
      rw [floor_dyadic_eq ht, floor_dyadic_sub_eq hmn ht]
      by_cases hem : Even (k / 2 ^ (n - m)) <;> by_cases hen : Even k <;>
        simp [hem, hen, Real.zero_rpow hp0]
    rw [setIntegral_congr_fun (measurableSet_dyadicIco (n + 1) k) hcongr,
      setIntegral_const, Measure.real, volume_dyadicIco hk_lt,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, card_rademacher_diff_dyadic hmn]
  push_cast
  rw [pow_succ']
  field_simp

/-- **Example 1 & Erratum**: For every `1 ≤ p < ∞` and `m ≠ n`, the
embedding `T : L^∞[0, 1] → L^p[0, 1]` satisfies `‖T(r_m^+) - T(r_n^+)‖_p = 2^{-1/p}`
(refuting the paper's misprint `2^{-2/p}` in `main.tex` line 251). -/
theorem norm_lpInftyToLp_rademacherPos_sub {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {m n : ℕ} (hmn : m ≠ n) :
    ‖lpInftyToLp p (rademacherPosLpInfty m) - lpInftyToLp p (rademacherPosLpInfty n)‖ =
      (2 : ℝ) ^ (-(1 / p)) := by
  suffices hlt : ∀ a b : ℕ, a < b →
      ‖lpInftyToLp p (rademacherPosLpInfty a) - lpInftyToLp p (rademacherPosLpInfty b)‖ =
        (2 : ℝ) ^ (-(1 / p)) by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt m n h
    · rw [norm_sub_rev]; exact hlt n m h
  intro a b hab
  have hq0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  have hae : (lpInftyToLp p (rademacherPosLpInfty a) -
      lpInftyToLp p (rademacherPosLpInfty b) : I → ℝ) =ᵐ[volume]
      fun t : I ↦ rademacherPosFun a t - rademacherPosFun b t := by
    filter_upwards [Lp.inclusionCLM_coeFn (𝕜 := ℝ) (μ := (volume : Measure I))
        (p := ENNReal.ofReal p) (q := ∞) le_top (rademacherPosLpInfty a),
      Lp.inclusionCLM_coeFn (𝕜 := ℝ) (μ := (volume : Measure I))
        (p := ENNReal.ofReal p) (q := ∞) le_top (rademacherPosLpInfty b),
      (memLp_rademacherPosFun a).coeFn_toLp,
      (memLp_rademacherPosFun b).coeFn_toLp] with t ha hb hta htb
    dsimp only [lpInftyToLp]
    rw [Pi.sub_apply, ha, hb]
    dsimp only [rademacherPosLpInfty]
    rw [hta, htb]
  have hmemLp :
      MemLp (fun t : I ↦ rademacherPosFun a t - rademacherPosFun b t) (ENNReal.ofReal p) volume :=
    ((memLp_rademacherPosFun a).sub (memLp_rademacherPosFun b)).mono_exponent
      (p := ENNReal.ofReal p) le_top
  rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans hae),
    hmemLp.eLpNorm_eq_integral_rpow_norm hq0 hq_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _)]
  simp only [Real.norm_eq_abs, hq_toReal]
  rw [integral_rademacherPos_sub_rpow hab hp, one_div, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), one_div]

/-- **Example 1**: For `1 ≤ p < ∞`, the natural embedding
`L^∞[0, 1] → L^p[0, 1]` is not compact. -/
theorem not_isCompactOperator_lpInftyToLp (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ IsCompactOperator (lpInftyToLp p) := by
  intro hcomp
  change IsCompactOperator (lpInftyToLp p).toLinearMap at hcomp
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (lpInftyToLp p).toLinearMap zero_lt_one] at hcomp
  obtain ⟨_, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n ↦
    subset_closure (mem_image_of_mem (lpInftyToLp p).toLinearMap
      (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le
        (norm_rademacherPosLpInfty_le_one n))))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1 / 2 : ℝ) (by norm_num)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hlt
  change ‖lpInftyToLp p (rademacherPosLpInfty (φ N)) -
    lpInftyToLp p (rademacherPosLpInfty (φ (N + 1)))‖ < 1 / 2 at hlt
  rw [norm_lpInftyToLp_rademacherPos_sub hp (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))]
    at hlt
  have hge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / p)) := by
    have hpow : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / p)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (div_le_one_of_le₀ hp (zero_le_one.trans hp)))
    simpa only [Real.rpow_neg_one, one_div] using hpow
  linarith

/-- **Example 1**: For `1 ≤ p < ∞`, the natural embedding
`L^∞[0, 1] → L^p[0, 1]` is d-compact. -/
theorem isDCompact_lpInftyToLp (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsDCompact (lpInftyToLp p) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ((isDCompact_tfae (lpInftyToLp p)).out 1 4).mpr fun D hD _ hnorm ↦ ?_
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  have hex : ∀ n : ℕ, ∃ x : Lp ℝ ∞ (volume : Measure I),
      x ∈ D ∧ dist (u n) (lpInftyToLp p x) < (1 : ℝ) / (n + 1) := fun n ↦
    let ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hu n) ((1 : ℝ) / (n + 1)) (by positivity)
    ⟨x, hx, hdist⟩
  choose x hxD hxdist using hex
  by_cases hfin : (Set.range x).Finite
  · obtain ⟨a, φ, hφ, hconst⟩ := exists_strictMono_const_of_finite_range hfin
    refine ⟨lpInftyToLp p a,
      subset_closure (mem_image_of_mem _ (hconst 0 ▸ hxD (φ 0))), φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (1 : ℝ) / (φ k + 1)) (fun _ ↦ dist_nonneg)
      (fun k ↦ by
        change dist (u (φ k)) (lpInftyToLp p a) ≤ (1 : ℝ) / (φ k + 1)
        rw [← hconst k]
        exact (hxdist (φ k)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  · obtain ⟨φ, hφ, hx'_inj⟩ := exists_strictMono_injective_of_infinite_range hfin
    let x' : ℕ → Lp ℝ ∞ (volume : Measure I) := x ∘ φ
    have hx'_disj : IsDisjointSeq x' := isDisjointSeq_iff.mpr fun j k hjk ↦
      (isPairwiseDisjoint_iff.mp hD) (hxD _) (hxD _) (hx'_inj.ne hjk)
    let f : ℕ → I → ℝ := fun k ↦ (x' k : I → ℝ)
    let g : ℕ → I → ℝ := fun k ↦ (Lp.aestronglyMeasurable (x' k)).mk (f k)
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
      (Lp.aestronglyMeasurable (x' k)).measurable_mk
    have hf_ae_g : ∀ k : ℕ, f k =ᵐ[volume] g k := fun k ↦
      (Lp.aestronglyMeasurable (x' k)).ae_eq_mk
    have hae_nonneg : ∀ k : ℕ, ∀ᵐ t ∂(volume : Measure I), 0 ≤ f k t := fun k ↦
      (Lp.coeFn_nonneg (f := x' k)).mpr (hnorm _ (hxD _)).1
    have hae_le_one : ∀ k : ℕ, ∀ᵐ t ∂(volume : Measure I), f k t ≤ 1 := fun k ↦ by
      filter_upwards [Lp.ae_norm_le_norm_top (x' k)] with t ht
      have hle1 : ‖x' k‖ ≤ 1 := (hnorm _ (hxD _)).2.le
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (ht.trans hle1))
    have hae_disj : ∀ j k : ℕ, j ≠ k → ∀ᵐ t ∂(volume : Measure I), min (f j t) (f k t) = 0 := by
      intro j k hjk
      have hd : x' j ⊓ x' k = 0 :=
        (VectorLattice.disjoint_iff_of_nonneg (hnorm _ (hxD _)).1 (hnorm _ (hxD _)).1).mp
          ((isDisjointSeq_iff.mp hx'_disj) hjk)
      filter_upwards [Lp.coeFn_inf (x' j) (x' k), Lp.coeFn_zero ℝ ∞ (volume : Measure I)] with t
        hinf hz
      rw [hd] at hinf
      exact (hz.symm.trans hinf).symm
    let S₀ : ℕ → Set I := fun k ↦ {t : I | 0 < g k t}
    have hS₀_meas : ∀ k : ℕ, MeasurableSet (S₀ k) := fun k ↦
      measurableSet_lt measurable_const (hg_meas k)
    have hS₀_inter_null : ∀ j k : ℕ, j ≠ k → (volume : Measure I) (S₀ j ∩ S₀ k) = 0 := by
      intro j k hjk
      have hcompl_eq : {t : I | ¬ (t ∉ S₀ j ∩ S₀ k)} = S₀ j ∩ S₀ k := by
        ext t
        simp only [Set.mem_ofPred_eq, not_not]
      rw [← hcompl_eq, ← ae_iff]
      filter_upwards [hae_disj j k hjk, hf_ae_g j, hf_ae_g k] with t ht hfj hfk hmem
      have hpos_j : 0 < f j t := hfj.symm ▸ hmem.1
      have hpos_k : 0 < f k t := hfk.symm ▸ hmem.2
      have hmin_pos : 0 < min (f j t) (f k t) := lt_min hpos_j hpos_k
      linarith
    let S : ℕ → Set I := fun k ↦ S₀ k \ ⋃ j ∈ Finset.range k, S₀ j
    have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
      (hS₀_meas k).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hS₀_meas j)
    have hS_disj : Pairwise fun j k : ℕ ↦ Disjoint (S j) (S k) := by
      suffices hlt : ∀ j k : ℕ, j < k → Disjoint (S j) (S k) from
        fun j k hjk ↦ (lt_or_gt_of_ne hjk).elim (hlt j k) fun h ↦ (hlt k j h).symm
      intro j k hjk
      rw [Set.disjoint_left]
      intro t htj htk
      exact htk.2 (mem_biUnion (Finset.mem_range.mpr hjk) htj.1)
    have hS_vol : ∀ k : ℕ, (volume : Measure I) (S k) = (volume : Measure I) (S₀ k) := by
      intro k
      dsimp only [S]
      rw [← sdiff_self_inter]
      refine measure_sdiff_null ?_
      have hsub : S₀ k ∩ (⋃ j ∈ Finset.range k, S₀ j) ⊆
          ⋃ j ∈ Finset.range k, (S₀ k ∩ S₀ j) := by
        intro t ⟨htk, htu⟩
        obtain ⟨j, hj, htj⟩ := mem_iUnion₂.mp htu
        exact mem_biUnion hj ⟨htk, htj⟩
      refine measure_mono_null hsub
        ((measure_biUnion_null_iff (Finset.countable_toSet (Finset.range k))).mpr fun j hj ↦ ?_)
      exact hS₀_inter_null k j (by have := Finset.mem_range.mp (Finset.mem_coe.mp hj); omega)
    have htsum_S : ∑' k : ℕ, (volume : Measure I) (S k) ≤ 1 := by
      rw [← measure_iUnion hS_disj hS_meas]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    have hsummable_S : Summable fun k : ℕ ↦ ((volume : Measure I) (S k)).toReal :=
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top htsum_S)
    have hvol_S₀_zero : Tendsto (fun k : ℕ ↦ ((volume : Measure I) (S₀ k)).toReal)
        atTop (nhds 0) := by
      simpa only [hS_vol] using hsummable_S.tendsto_atTop_zero
    have hnorm_le : ∀ k : ℕ,
        ‖lpInftyToLp p (x' k)‖ ≤ (((volume : Measure I) (S₀ k)).toReal) ^ (1 / p) := by
      intro k
      have hmemLp_x' : MemLp (f k) (ENNReal.ofReal p) volume :=
        (Lp.memLp (x' k)).mono_exponent (p := ENNReal.ofReal p) le_top
      dsimp only [lpInftyToLp]
      rw [Lp.norm_def, eLpNorm_congr_ae
          (Lp.inclusionCLM_coeFn (𝕜 := ℝ) (μ := (volume : Measure I)) le_top (x' k)),
        hmemLp_x'.eLpNorm_eq_integral_rpow_norm hq0 hq_top,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _)]
      simp only [Real.norm_eq_abs, hq_toReal, one_div]
      refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
        (inv_nonneg.mpr hp_pos.le)
      have hint_eq : ∫ t : I, |f k t| ^ p ∂volume = ∫ t in S₀ k, |f k t| ^ p ∂volume := by
        rw [← integral_indicator (hS₀_meas k)]
        refine integral_congr_ae ?_
        filter_upwards [hae_nonneg k, hf_ae_g k] with t h0 hfg
        by_cases htS : t ∈ S₀ k
        · rw [indicator_of_mem htS]
        · have hg_nonpos : g k t ≤ 0 := not_lt.mp htS
          have hf0 : f k t = 0 := le_antisymm (hfg.trans_le hg_nonpos) h0
          rw [indicator_of_notMem htS, hf0, abs_zero, Real.zero_rpow hp_pos.ne']
      rw [hint_eq]
      have hint_le : ∫ t in S₀ k, |f k t| ^ p ∂volume ≤ ∫ _ in S₀ k, (1 : ℝ) ∂volume := by
        have hint_lhs : IntegrableOn (fun t : I ↦ |f k t| ^ p) (S₀ k) volume := by
          have h1 := (hmemLp_x'.norm_rpow hq0 hq_top).integrable le_rfl
          simpa only [Real.norm_eq_abs, hq_toReal] using h1.integrableOn
        refine setIntegral_mono_ae_restrict hint_lhs (integrableOn_const (measure_ne_top _ _)) ?_
        change ∀ᵐ t ∂(volume.restrict (S₀ k)), |f k t| ^ p ≤ 1
        rw [ae_restrict_iff' (hS₀_meas k)]
        filter_upwards [hae_nonneg k, hae_le_one k] with t h0 h1 _
        rw [abs_of_nonneg h0]
        exact Real.rpow_le_one h0 h1 hp_pos.le
      refine hint_le.trans_eq ?_
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    have hTx'_zero : Tendsto (fun k : ℕ ↦ lpInftyToLp p (x' k)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
      have hcont := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).tendsto 0
      rw [Real.zero_rpow (one_div_ne_zero hp_pos.ne')] at hcont
      exact hcont.comp hvol_S₀_zero
    have h0_mem : (0 : Lp ℝ (ENNReal.ofReal p) (volume : Measure I)) ∈
        _root_.closure (lpInftyToLp p '' D) :=
      isClosed_closure.mem_of_tendsto hTx'_zero
        (Eventually.of_forall fun k ↦ subset_closure (mem_image_of_mem _ (hxD _)))
    refine ⟨0, h0_mem, φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero
      (g := fun k ↦ (1 : ℝ) / (φ k + 1) + dist (lpInftyToLp p (x' k)) 0)
      (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (u (φ k)) (lpInftyToLp p (x' k)) 0).trans
        (add_le_add_left (hxdist (φ k)).le _)) ?_
    rw [tendsto_iff_dist_tendsto_zero] at hTx'_zero
    simpa only [Function.comp_apply, zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add hTx'_zero

end RademacherAndExample1

/-! ### Section 2: Examples 3 and 6 -/

section Examples3And6

/-- Canonical continuous linear embedding `L^∞[0, 1] →L[ℝ] L^1[0, 1]`. -/
noncomputable def lpInftyToLpOne :
    Lp ℝ ∞ (volume : Measure I) →L[ℝ] Lp ℝ 1 (volume : Measure I) :=
  MeasureTheory.Lp.inclusionCLM ℝ (volume : Measure I) (p := 1) (q := ∞) le_top

/-- **Example 3**: The natural embedding `L^∞[0, 1] → L^1[0, 1]` is
d-limited. -/
theorem isDLimited_lpInftyToLp_one :
    IsDLimited lpInftyToLpOne := by
  have : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  have h : IsDLimited (lpInftyToLp 1) := (isDCompact_lpInftyToLp 1 le_rfl).isDLimited
  dsimp only [lpInftyToLp] at h
  have key : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≤ ∞), q = ENNReal.ofReal 1 →
      IsDLimited (MeasureTheory.Lp.inclusionCLM ℝ (volume : Measure I) (p := q) (q := ∞) hq) := by
    rintro _ _ _ rfl
    exact h
  exact key 1 le_top ENNReal.ofReal_one.symm

/-- **Example 3**: The natural embedding `L^∞[0, 1] → L^1[0, 1]` is not
a limited operator (since `L^1[0, 1]` is separable, limited sets are relatively compact). -/
theorem not_isLimitedOperator_lpInftyToLp_one :
    ¬ IsLimitedOperator lpInftyToLpOne := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 1 (volume : Measure I)) :=
    (ContinuousMap.toLp_denseRange ℝ (volume : Measure I) (p := 1) ℝ
      ENNReal.one_ne_top).separableSpace
      (ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure I) ℝ).continuous
  intro hlim
  have hcomp_cl : IsCompact (_root_.closure (lpInftyToLpOne '' Metric.closedBall 0 1)) :=
    isLimitedSet_iff_isCompact_closure_of_separableSpace.mp (isLimitedOperator_iff.mp hlim)
  have hnot_comp : ¬ IsCompactOperator lpInftyToLpOne := by
    have : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
    have h : ¬ IsCompactOperator (lpInftyToLp 1) := not_isCompactOperator_lpInftyToLp 1 le_rfl
    dsimp only [lpInftyToLp] at h
    have key : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≤ ∞), q = ENNReal.ofReal 1 →
        ¬ IsCompactOperator
          (MeasureTheory.Lp.inclusionCLM ℝ (volume : Measure I) (p := q) (q := ∞) hq) := by
      rintro _ _ _ rfl
      exact h
    exact key 1 le_top ENNReal.ofReal_one.symm
  exact hnot_comp
    ((isCompactOperator_iff_isCompact_closure_image_closedBall
      lpInftyToLpOne.toLinearMap zero_lt_one).mpr hcomp_cl)

/-- **Example 6**: For `1 < p < ∞`, the natural embedding
`L^∞[0, 1] → L^p[0, 1]` is a d-Andrews operator. -/
theorem isDAndrews_lpInftyToLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    IsDAndrews (lpInftyToLp p) :=
  (isDCompact_lpInftyToLp p hp.le).isDAndrews

/-- **Example 6**: For `1 < p < ∞`, the natural embedding
`L^∞[0, 1] → L^p[0, 1]` is not an Andrews operator (since `L^p[0, 1]` is reflexive). -/
theorem not_isAndrewsOperator_lpInftyToLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ¬ IsAndrewsOperator (lpInftyToLp p) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_gt : 1 < q := ENNReal.one_lt_ofReal.mpr hp
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hsurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ q (volume : Measure I))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) hq_gt hq_top
  intro hand
  exact not_isCompactOperator_lpInftyToLp p hp.le
    ((isCompactOperator_iff_isAndrewsOperator_of_surjective_inclusionInDoubleDual hsurj
      (lpInftyToLp p)).mpr hand)

end Examples3And6

/-! ### Section 3: Example 2 (`\label{example-d-wc0}`, `T : C[0, 1] → c`) -/

section Example2

/-- Every Banach lattice with an abstract `L`-norm (`HasALNorm`) is a KB-space. -/
theorem isKBSpace_of_hasALNorm (E : Type*)
    [NormedAddCommGroup E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasALNorm E] :
    IsKBSpace E := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono hx0 hbdd ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hnorm_mono : Monotone (fun n ↦ ‖x n‖) := fun m n hmn ↦
    norm_le_norm_of_nonneg_of_le (hx0 m) (hx_mono hmn)
  have hnorm_bdd : BddAbove (Set.range fun n ↦ ‖x n‖) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC _ (mem_range_self n)⟩
  have hnorm_cauchy : CauchySeq (fun n ↦ ‖x n‖) :=
    (tendsto_atTop_ciSup hnorm_mono hnorm_bdd).cauchySeq
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at hnorm_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnorm_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · have hsub0 : 0 ≤ x n - x m := sub_nonneg.mpr (hx_mono hmn)
      have hadd : ‖x m + (x n - x m)‖ = ‖x m‖ + ‖x n - x m‖ :=
        HasALNorm.norm_add_eq_add (hx0 m) hsub0
      rw [add_sub_cancel] at hadd
      have hle_norm : ‖x m‖ ≤ ‖x n‖ := hnorm_mono hmn
      have hdist : dist (x m) (x n) = dist ‖x m‖ ‖x n‖ := by
        rw [dist_comm, dist_eq_norm, dist_comm ‖x m‖ ‖x n‖, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr hle_norm)]
        linarith
      rw [hdist]
      exact hN m hm n hn
    · have hsub0 : 0 ≤ x m - x n := sub_nonneg.mpr (hx_mono hnm)
      have hadd : ‖x n + (x m - x n)‖ = ‖x n‖ + ‖x m - x n‖ :=
        HasALNorm.norm_add_eq_add (hx0 n) hsub0
      rw [add_sub_cancel] at hadd
      have hle_norm : ‖x n‖ ≤ ‖x m‖ := hnorm_mono hnm
      have hdist : dist (x m) (x n) = dist ‖x m‖ ‖x n‖ := by
        rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_norm)]
        linarith
      rw [hdist]
      exact hN m hm n hn
  exact cauchySeq_tendsto_of_complete hx_cauchy

/-- **Section 2.1 remark (lines 227–229)**: If a Banach lattice `E` has order-continuous norm and
`I_E ∈ d-o(E)` (in particular, if `d-o(E, F) = L(E, F)` for all `F`), then `dim(E) < ∞`. -/
theorem finiteDimensional_of_isDOrderBounded_id_of_hasOrderContinuousNorm (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]
    (hid : IsDOrderBounded (ContinuousLinearMap.id ℝ E)) :
    FiniteDimensional ℝ E := by
  by_contra hdim
  obtain ⟨x, hx_disj, hx_nonneg, hx_norm⟩ := exists_disjointSeq_nonneg_norm_eq_one hdim
  have hD : IsDisjointBounded (Set.range x) :=
    isDisjointBounded_iff.mpr ⟨hx_disj.range, isBounded_iff_forall_norm_le.mpr
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (hx_norm n).le⟩⟩
  have hObdd : IsOrderBoundedSet (Set.range x) := by
    have h := (isDOrderBounded_iff.mp hid) (Set.range x) hD
    rw [ContinuousLinearMap.coe_id', Set.image_id] at h
    exact h
  obtain ⟨u, hu0, hu⟩ := isOrderBoundedSet_iff_exists_nonneg_abs_le.mp hObdd
  have hxu : ∀ n : ℕ, x n ≤ u := fun n ↦
    (le_abs_self (x n)).trans (hu (x n) (mem_range_self n))
  let s : ℕ → E := fun n ↦ ∑ k ∈ Finset.range (n + 1), x k
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    change ∑ k ∈ Finset.range (n + 1), x k ≤ ∑ k ∈ Finset.range (n + 1 + 1), x k
    rw [Finset.sum_range_succ (n := n + 1)]
    exact le_add_of_nonneg_right (hx_nonneg (n + 1))
  have hs0 : ∀ n : ℕ, 0 ≤ s n := fun n ↦ Finset.sum_nonneg fun k _ ↦ hx_nonneg k
  have hdisj_sum : ∀ m r : ℕ, r < m →
      VectorLattice.Disjoint (∑ k ∈ Finset.range (r + 1), x k) (x m) := by
    intro m r
    induction r with
    | zero =>
      intro hm
      simpa using (isDisjointSeq_iff.mp hx_disj) (Nat.ne_of_lt hm)
    | succ r ih =>
      intro hm
      rw [Finset.sum_range_succ]
      exact VectorLattice.disjoint_add_left (ih (Nat.lt_of_succ_lt hm))
        ((isDisjointSeq_iff.mp hx_disj) (Nat.ne_of_lt hm))
  have hsu : ∀ n : ℕ, s n ≤ u := by
    intro n
    induction n with
    | zero => simpa [s] using hxu 0
    | succ n ih =>
      have hdisj_sn : VectorLattice.Disjoint (s n) (x (n + 1)) :=
        hdisj_sum (n + 1) n (Nat.lt_succ_self n)
      have hadd_sup : s (n + 1) = s n ⊔ x (n + 1) := by
        change ∑ k ∈ Finset.range (n + 1 + 1), x k = s n ⊔ x (n + 1)
        rw [Finset.sum_range_succ,
          VectorLattice.add_eq_sup_of_disjoint_of_nonneg (hs0 n) (hx_nonneg (n + 1)) hdisj_sn]
      rw [hadd_sup]
      exact sup_le ih (hxu (n + 1))
  have hbdd_above : BddAbove (Set.range s) := ⟨u, by rintro _ ⟨n, rfl⟩; exact hsu n⟩
  obtain ⟨v, hv⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hs_mono hbdd_above
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq 1 zero_lt_one
  have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at hlt
  have hdiff : s (N + 1) - s N = x (N + 1) := by
    change ∑ k ∈ Finset.range (N + 1 + 1), x k - ∑ k ∈ Finset.range (N + 1), x k = x (N + 1)
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [hdiff, hx_norm (N + 1)] at hlt
  linarith

/-- The sequence `1 / (k + 1)` in the unit interval `[0, 1]`. -/
noncomputable def invSuccUnit (k : ℕ) : I :=
  ⟨1 / ((k : ℝ) + 1), div_nonneg zero_le_one (by positivity),
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

private lemma tendsto_invSuccUnit : Tendsto invSuccUnit atTop (nhds (0 : I)) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def evalOneDivSuccLM :
    ContinuousMap I ℝ →ₗ[ℝ] SequenceSpace.ConvergentSeq ℝ where
  toFun f :=
    ⟨⟨fun k ↦ f (invSuccUnit k),
      memℓp_infty ⟨‖f‖, by
        rintro _ ⟨k, rfl⟩
        exact f.norm_coe_le_norm (invSuccUnit k)⟩⟩,
      (SequenceSpace.mem_convergentSeq_iff ℝ _).mpr <|
        (SequenceSpace.memConvergentSeq_def _).mpr
          ⟨f 0, (f.continuous.tendsto 0).comp tendsto_invSuccUnit⟩⟩
  map_add' _ _ := Subtype.ext (lp.ext (funext fun _ ↦ rfl))
  map_smul' _ _ := Subtype.ext (lp.ext (funext fun _ ↦ rfl))

/-- The operator `T : C[0, 1] → c` from Example 2, given by
`(Tf)_k = f(1 / (k + 1))`. -/
noncomputable def evalOneDivSuccCLM :
    ContinuousMap I ℝ →L[ℝ] SequenceSpace.ConvergentSeq ℝ :=
  evalOneDivSuccLM.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg f) fun k ↦ ?_
    exact f.norm_coe_le_norm (invSuccUnit k)

lemma evalOneDivSuccCLM_apply (f : ContinuousMap I ℝ) (k : ℕ) :
    ((evalOneDivSuccCLM f : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      f (invSuccUnit k) := by
  rw [evalOneDivSuccCLM, LinearMap.mkContinuous_apply]
  rfl

/-- **Example 2**: `T : C[0, 1] → c` is d-weakly compact (since
`C[0, 1]` is an AM-space, its dual `(C[0, 1])'` is an AL-space and hence a KB-space). -/
theorem isDWeaklyCompact_evalOneDivSuccCLM : IsDWeaklyCompact evalOneDivSuccCLM := by
  have : IsKBSpace (OrderedDual (ContinuousMap I ℝ)) :=
    isKBSpace_of_hasALNorm (OrderedDual (ContinuousMap I ℝ))
  exact IsDWeaklyCompact.of_isKBSpace_strongDual _ evalOneDivSuccCLM

private noncomputable def stepRampFun (n : ℕ) : ContinuousMap I ℝ where
  toFun t := max 0 (min 1 (((n + 1 : ℝ) * (n + 2 : ℝ)) * ((t : ℝ) - 1 / ((n : ℝ) + 2))))
  continuous_toFun := continuous_const.max (continuous_const.min
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)))

private lemma norm_stepRampFun_le_one (n : ℕ) : ‖stepRampFun n‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro t
  dsimp only [stepRampFun, ContinuousMap.coe_mk]
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private lemma evalOneDivSuccCLM_stepRampFun (n k : ℕ) :
    ((evalOneDivSuccCLM (stepRampFun n) : SequenceSpace.ConvergentSeq ℝ) :
      lp (fun _ : ℕ ↦ ℝ) ∞) k = if k ≤ n then 1 else 0 := by
  rw [evalOneDivSuccCLM_apply]
  dsimp only [stepRampFun, ContinuousMap.coe_mk, invSuccUnit]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
    have hk1_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkn
    have hdiv_ge : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk1_le
    have hdiff_ge : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) ≤
        1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2) := sub_le_sub_right hdiv_ge _
    have hmul_ge : (1 : ℝ) ≤ ((n + 1 : ℝ) * (n + 2 : ℝ)) *
        (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
      have hid : ((n + 1 : ℝ) * (n + 2 : ℝ)) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) = 1 := by
        field_simp
        ring
      calc (1 : ℝ) = ((n + 1 : ℝ) * (n + 2 : ℝ)) *
            (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := hid.symm
        _ ≤ ((n + 1 : ℝ) * (n + 2 : ℝ)) *
            (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
    rw [min_eq_left hmul_ge, max_eq_right zero_le_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    have hn2_le : (n : ℝ) + 2 ≤ (k : ℝ) + 1 := by
      have hk_ge : n + 1 ≤ k := Nat.succ_le_of_lt (not_le.mp hkn)
      have hk_r : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    have hdiv_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hn2_le
    have hmul_nonpos : ((n + 1 : ℝ) * (n + 2 : ℝ)) *
        (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdiv_le)
    rw [min_eq_right (hmul_nonpos.trans zero_le_one), max_eq_left hmul_nonpos]

/-- **Example 2**: `T : C[0, 1] → c` is not weakly compact. -/
theorem not_isWeaklyCompact_evalOneDivSuccCLM : ¬ evalOneDivSuccCLM.IsWeaklyCompact := by
  intro hw
  let K : Set (WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)) :=
    _root_.closure (toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ''
      (evalOneDivSuccCLM '' Metric.closedBall 0 1))
  have hK : IsCompact K := hw.isCompact_closure_image Metric.isBounded_closedBall
  let y : ℕ → SequenceSpace.ConvergentSeq ℝ := fun n ↦ evalOneDivSuccCLM (stepRampFun n)
  let F : ℕ → Set (WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)) :=
    fun N ↦ _root_.closure {w | ∃ n ≥ N, w = toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y n)}
  have hF_sub_K : ∀ N, F N ⊆ K := fun N ↦ closure_mono <| by
    rintro _ ⟨n, _, rfl⟩
    exact mem_image_of_mem _ (mem_image_of_mem _
      (Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (norm_stepRampFun_le_one n))))
  have hF_ne : ∀ N, (F N).Nonempty := fun N ↦
    ⟨toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y N), subset_closure ⟨N, le_rfl, rfl⟩⟩
  have hF_anti : ∀ N, F (N + 1) ⊆ F N := fun N ↦ closure_mono <| by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, (Nat.le_succ N).trans hk, rfl⟩
  have hF_comp0 : IsCompact (F 0) :=
    hK.of_isClosed_subset isClosed_closure (hF_sub_K 0)
  obtain ⟨w₀, hw₀⟩ := hF_comp0.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hF_anti hF_ne (fun _ ↦ isClosed_closure)
  let z₀ : SequenceSpace.ConvergentSeq ℝ := (toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w₀
  have hmem_F : ∀ N : ℕ, toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) z₀ ∈ F N := fun N ↦ by
    simpa [z₀] using Set.mem_iInter.mp hw₀ N
  have hz₀_one : ∀ k : ℕ, (z₀ : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 := by
    intro k
    let evk : StrongDual ℝ (SequenceSpace.ConvergentSeq ℝ) :=
      LinearMap.mkContinuous
        { toFun x := (x : lp (fun _ : ℕ ↦ ℝ) ∞) k
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        1
        fun x ↦ by
          rw [one_mul]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp (fun _ : ℕ ↦ ℝ) ∞) k
    have hevk_cont : Continuous fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        evk ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (SequenceSpace.ConvergentSeq ℝ)).flip evk
    have himg := image_closure_subset_closure_image hevk_cont (mem_image_of_mem _ (hmem_F k))
    have hsub1 : ((fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        evk ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w)) ''
        {w | ∃ n ≥ k, w = toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y n)}) ⊆ {1} := by
      rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      simp only [LinearEquiv.symm_apply_apply, Set.mem_singleton_iff]
      change ((y n : SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1
      rw [evalOneDivSuccCLM_stepRampFun, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    have hres := closure_mono hsub1 himg
    simp only [LinearEquiv.symm_apply_apply, closure_singleton, Set.mem_singleton_iff] at hres
    exact hres
  have hz₀_lim0 : SequenceSpace.cLimCLM ℝ z₀ = 0 := by
    have hlim_cont : Continuous fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        (SequenceSpace.cLimCLM ℝ) ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (SequenceSpace.ConvergentSeq ℝ)).flip
        (SequenceSpace.cLimCLM ℝ)
    have himg := image_closure_subset_closure_image hlim_cont (mem_image_of_mem _ (hmem_F 0))
    have hsub0 : ((fun w : WeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) ↦
        (SequenceSpace.cLimCLM ℝ) ((toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ)).symm w)) ''
        {w | ∃ n ≥ 0, w = toWeakSpace ℝ (SequenceSpace.ConvergentSeq ℝ) (y n)}) ⊆ {0} := by
      rintro _ ⟨_, ⟨n, _, rfl⟩, rfl⟩
      simp only [LinearEquiv.symm_apply_apply, Set.mem_singleton_iff]
      refine SequenceSpace.cLimCLM_eq_of_tendsto ℝ (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop n] with k hk
      simp [y, evalOneDivSuccCLM_stepRampFun, not_le.mpr hk]
    simpa using closure_mono hsub0 himg
  have hz₀_eq_one : z₀ = SequenceSpace.cConstOne ℝ :=
    Subtype.ext (lp.ext (funext fun k ↦ (hz₀_one k).trans (SequenceSpace.cConstOne_apply ℝ k).symm))
  rw [hz₀_eq_one, SequenceSpace.cLimCLM_cConstOne] at hz₀_lim0
  exact one_ne_zero hz₀_lim0

private noncomputable def tentFun (n : ℕ) : ContinuousMap I ℝ where
  toFun t := max 0 (1 - 4 * ((n + 2 : ℝ) ^ 2) * |(t : ℝ) - 1 / ((n : ℝ) + 2)|)
  continuous_toFun := continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_subtype_val.sub continuous_const).abs))

private lemma tentFun_nonneg (n : ℕ) (t : I) : 0 ≤ tentFun n t := le_max_left _ _

private lemma norm_tentFun_le_one (n : ℕ) : ‖tentFun n‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro t
  dsimp only [tentFun, ContinuousMap.coe_mk]
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ?_
  have hnonneg : 0 ≤ 4 * ((n + 2 : ℝ) ^ 2) * |(t : ℝ) - 1 / ((n : ℝ) + 2)| := by positivity
  linarith

private lemma disjoint_tentFun {m n : ℕ} (hmn : m ≠ n) :
    VectorLattice.Disjoint (tentFun m) (tentFun n) := by
  suffices hlt : ∀ a b : ℕ, a < b → VectorLattice.Disjoint (tentFun a) (tentFun b) from
    (lt_or_gt_of_ne hmn).elim (hlt m n) fun h ↦ (hlt n m h).symm
  intro a b hab
  rw [VectorLattice.disjoint_iff_of_nonneg (tentFun_nonneg a) (tentFun_nonneg b)]
  ext t
  change min (tentFun a t) (tentFun b t) = 0
  have ha_pos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have hsep : 1 / ((a : ℝ) + 2) - 1 / ((b : ℝ) + 2) >
      1 / (4 * ((a + 2 : ℝ) ^ 2)) + 1 / (4 * ((b + 2 : ℝ) ^ 2)) := by
    have hab1 : (a : ℝ) + 3 ≤ (b : ℝ) + 2 := by
      have hb_ge : a + 1 ≤ b := Nat.succ_le_of_lt hab
      have hb_r : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb_ge
      linarith
    have h1 : 1 / ((a : ℝ) + 2) - 1 / ((a : ℝ) + 3) ≤
        1 / ((a : ℝ) + 2) - 1 / ((b : ℝ) + 2) :=
      sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hab1) _
    have h2 : 1 / (4 * ((b + 2 : ℝ) ^ 2)) ≤ 1 / (4 * ((a + 2 : ℝ) ^ 2)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) (by norm_num))
    have h3 : 2 * (1 / (4 * ((a + 2 : ℝ) ^ 2))) < 1 / ((a : ℝ) + 2) - 1 / ((a : ℝ) + 3) := by
      have hdiff_id : 1 / ((a : ℝ) + 2) - 1 / ((a : ℝ) + 3) =
          1 / (((a : ℝ) + 2) * ((a : ℝ) + 3)) := by field_simp; ring
      have htwo_id : 2 * (1 / (4 * ((a + 2 : ℝ) ^ 2))) = 1 / (2 * ((a + 2 : ℝ) ^ 2)) := by
        field_simp
        ring
      rw [hdiff_id, htwo_id]
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
      nlinarith
    linarith
  by_cases hta : |(t : ℝ) - 1 / ((a : ℝ) + 2)| < 1 / (4 * ((a + 2 : ℝ) ^ 2))
  · have htb : 1 / (4 * ((b + 2 : ℝ) ^ 2)) ≤ |(t : ℝ) - 1 / ((b : ℝ) + 2)| := by
      have htri : 1 / ((a : ℝ) + 2) - 1 / ((b : ℝ) + 2) ≤
          |(t : ℝ) - 1 / ((a : ℝ) + 2)| + |(t : ℝ) - 1 / ((b : ℝ) + 2)| := by
        calc 1 / ((a : ℝ) + 2) - 1 / ((b : ℝ) + 2)
            ≤ |1 / ((a : ℝ) + 2) - 1 / ((b : ℝ) + 2)| := le_abs_self _
          _ = |((t : ℝ) - 1 / ((b : ℝ) + 2)) - ((t : ℝ) - 1 / ((a : ℝ) + 2))| := by
              congr 1; ring
          _ ≤ |(t : ℝ) - 1 / ((b : ℝ) + 2)| + |(t : ℝ) - 1 / ((a : ℝ) + 2)| := abs_sub _ _
          _ = |(t : ℝ) - 1 / ((a : ℝ) + 2)| + |(t : ℝ) - 1 / ((b : ℝ) + 2)| := add_comm _ _
      linarith
    have hb0 : tentFun b t = 0 := by
      dsimp only [tentFun, ContinuousMap.coe_mk]
      have hmul : (1 : ℝ) ≤ 4 * ((b + 2 : ℝ) ^ 2) * |(t : ℝ) - 1 / ((b : ℝ) + 2)| := by
        have h1 := mul_le_mul_of_nonneg_left htb (by positivity : (0 : ℝ) ≤ 4 * ((b + 2 : ℝ) ^ 2))
        have h2 : 4 * ((b + 2 : ℝ) ^ 2) * (1 / (4 * ((b + 2 : ℝ) ^ 2))) = 1 := by field_simp
        linarith
      exact max_eq_left (by linarith)
    rw [hb0, min_eq_right (tentFun_nonneg a t)]
  · have ha0 : tentFun a t = 0 := by
      dsimp only [tentFun, ContinuousMap.coe_mk]
      have hle := not_lt.mp hta
      have hmul : (1 : ℝ) ≤ 4 * ((a + 2 : ℝ) ^ 2) * |(t : ℝ) - 1 / ((a : ℝ) + 2)| := by
        have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * ((a + 2 : ℝ) ^ 2))
        have h2 : 4 * ((a + 2 : ℝ) ^ 2) * (1 / (4 * ((a + 2 : ℝ) ^ 2))) = 1 := by field_simp
        linarith
      exact max_eq_left (by linarith)
    rw [ha0, min_eq_left (tentFun_nonneg b t)]

private lemma evalOneDivSuccCLM_tentFun (n : ℕ) :
    evalOneDivSuccCLM (tentFun n) = SequenceSpace.cSingle ℝ (n + 1) 1 := by
  refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
  rw [evalOneDivSuccCLM_apply]
  dsimp only [tentFun, ContinuousMap.coe_mk, invSuccUnit]
  by_cases hkn : k = n + 1
  · subst hkn
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast, sub_self, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one,
      SequenceSpace.cSingle_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [SequenceSpace.cSingle_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    have hdist_ge : 1 / (4 * ((n + 2 : ℝ) ^ 2)) ≤
        |1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2)| := by
      rcases lt_or_gt_of_ne hkn with hlt | hgt
      · have hle_n : k ≤ n := Nat.lt_succ_iff.mp hlt
        have hn1_ge : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle_n
        have h1 : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) ≤
            1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2) :=
          sub_le_sub_right (one_div_le_one_div_of_le (by positivity) hn1_ge) _
        have hpos : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
          have : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
          linarith
        rw [abs_of_nonneg hpos]
        have h2 : 1 / (4 * ((n + 2 : ℝ) ^ 2)) ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
          have hid : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp; ring
          rw [hid]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        linarith
      · have hge_n3 : (n : ℝ) + 3 ≤ (k : ℝ) + 1 := by
          have hk_ge : n + 2 ≤ k := Nat.succ_le_of_lt hgt
          have hk_r : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith
        have h1 : 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) ≤
            1 / ((n : ℝ) + 2) - 1 / ((k : ℝ) + 1) :=
          sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hge_n3) _
        have hneg : 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2) ≤ 0 :=
          sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
        rw [abs_of_nonpos hneg, neg_sub]
        have h2 : 1 / (4 * ((n + 2 : ℝ) ^ 2)) ≤ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
          have hid : 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) =
              1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by field_simp; ring
          rw [hid]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        linarith
    have hmul : (1 : ℝ) ≤ 4 * ((n + 2 : ℝ) ^ 2) * |1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 2)| := by
      have h1 := mul_le_mul_of_nonneg_left hdist_ge
        (by positivity : (0 : ℝ) ≤ 4 * ((n + 2 : ℝ) ^ 2))
      have h2 : 4 * ((n + 2 : ℝ) ^ 2) * (1 / (4 * ((n + 2 : ℝ) ^ 2))) = 1 := by field_simp
      linarith
    exact max_eq_left (sub_nonpos.mpr hmul)

/-- **Example 2**: `T : C[0, 1] → c` is not d-compact. -/
theorem not_isDCompact_evalOneDivSuccCLM : ¬ IsDCompact evalOneDivSuccCLM := by
  intro hdc
  let D : Set (ContinuousMap I ℝ) := Set.range tentFun
  have hD : IsDisjointBounded D :=
    isDisjointBounded_iff.mpr
      ⟨isPairwiseDisjoint_iff.mpr (by
          rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩ hne
          exact disjoint_tentFun fun h ↦ hne (by rw [h])),
       isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact norm_tentFun_le_one n⟩⟩
  have hcomp : IsCompact (_root_.closure (evalOneDivSuccCLM '' D)) :=
    (isDCompact_iff.mp hdc) D hD
  obtain ⟨_, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n ↦
    subset_closure (mem_image_of_mem evalOneDivSuccCLM (mem_range_self n))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm,
    evalOneDivSuccCLM_tentFun, evalOneDivSuccCLM_tentFun] at hlt
  have hne : φ N + 1 ≠ φ (N + 1) + 1 := by
    intro heq
    exact Nat.ne_of_lt (Nat.lt_succ_self N) (hφ.injective (Nat.succ.inj heq))
  have hge : (1 : ℝ) ≤ ‖SequenceSpace.cSingle ℝ (φ N + 1) 1 -
      SequenceSpace.cSingle ℝ (φ (N + 1) + 1) 1‖ := by
    have h1 := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (((SequenceSpace.cSingle ℝ (φ N + 1) 1 - SequenceSpace.cSingle ℝ (φ (N + 1) + 1) 1 :
        SequenceSpace.ConvergentSeq ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞)) (φ N + 1)
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, SequenceSpace.cSingle_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), SequenceSpace.cSingle_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero, Real.norm_eq_abs, abs_one] at h1
    exact h1
  linarith

end Example2

end Papers.arxiv_2401_08792
