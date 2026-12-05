module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_08714.MainTheorems
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to the c-MultiQueue (`lem:best-of-c-satisfies-☆` and `thm:expected-rank-error`)

This module formalizes Section 4 of Walzer and Williams (`arXiv:2410.08714`, `main.tex`,
lines 219–238 and 438–532):

* `bestOfCPMF`: the genuine best-of-`c` selection distribution sampling `⌊c⌋` queues with
  probability `1 - ε` and `⌊c⌋ + 1` queues with probability `ε = c - ⌊c⌋`, each drawn i.i.d.
  uniformly from `Fin n`, and returning their minimum index.
* `lem_best_of_c_satisfies_star` (`lem:best-of-c-satisfies-☆`): proves the closed-form CDF
  `σ_{≤ i} = 1 - (1 - i/n)^⌊c⌋ (1 - ε · i/n)` and verifies `(☆)` for all `c > 1`.
* `thm_expected_rank_error` (`thm:expected-rank-error`): proves all four parts (i)–(iv) for
  the stationary expected rank error `𝔼[E]` of the `c`-MultiQueue.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory intervalIntegral
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Genuine best-of-c deletion distribution -/

/-- Distribution of the minimum of `m ≥ 1` independent uniform draws from `Fin n`. -/
def minOfUniformPMF (n : ℕ) [NeZero n] (m : ℕ) (hm : 0 < m) : PMF (Fin n) :=
  (PMF.ofFintype (fun _ : Fin m → Fin n => ((n : ℝ≥0∞) ^ m)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ENNReal.mul_inv_cancel
        (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne n)))
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))])).map
    fun v => Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v

/-- Fractional part `c - ⌊c⌋₊` as an element of `unitInterval` (for `0 ≤ c`). -/
def fracUnit (c : ℝ) (hc : 0 ≤ c) : unitInterval :=
  ⟨c - (⌊c⌋₊ : ℝ),
    ⟨sub_nonneg.mpr (Nat.floor_le hc), by linarith [Nat.lt_floor_add_one c]⟩⟩

/-- Real value of `fracUnit c hc`. -/
theorem fracUnit_coe (c : ℝ) (hc : 0 ≤ c) :
    (fracUnit c hc : ℝ) = c - (⌊c⌋₊ : ℝ) := by rfl

/-- The best-of-`c` deletion distribution `σ` for `c > 1`: sample `⌊c⌋₊` queues with probability
`1 - (c - ⌊c⌋₊)` and `⌊c⌋₊ + 1` queues with probability `c - ⌊c⌋₊`, each i.i.d. uniform on `Fin n`,
and delete from the queue with smallest rank (`main.tex`, lines 220 and 449). -/
def bestOfCPMF (n : ℕ) [NeZero n] (c : ℝ) (hc : 1 < c) : PMF (Fin n) :=
  (bernoulliMeasure true false (fracUnit c (by linarith))).toPMF.bind fun addOne =>
    if addOne then
      minOfUniformPMF n (⌊c⌋₊ + 1) (Nat.succ_pos _)
    else
      minOfUniformPMF n ⌊c⌋₊ (Nat.floor_pos.mpr (by linarith))

/-- Exact CDF of `minOfUniformPMF n m hm`: `Pr[min ≤ i] = 1 - (1 - (i + 1) / n)^m`. -/
theorem cdf_minOfUniformPMF (n : ℕ) [NeZero n] (m : ℕ) (hm : 0 < m) (i : Fin n) :
    cdf (minOfUniformPMF n m hm) i = 1 - (1 - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ m := by
  have hn : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Compute the complement probability `Pr[min > i]` in `ℝ≥0∞`
  let U : PMF (Fin m → Fin n) :=
    PMF.ofFintype (fun _ : Fin m → Fin n => ((n : ℝ≥0∞) ^ m)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ENNReal.mul_inv_cancel
          (pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne n)))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))])
  let f : (Fin m → Fin n) → Fin n := fun v => Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v
  have hdef : minOfUniformPMF n m hm = U.map f := rfl
  have htot : ∑ j : Fin n, (minOfUniformPMF n m hm j).toReal = 1 := by
    have h1 : ∑ j : Fin n, minOfUniformPMF n m hm j = 1 := by
      simpa [tsum_fintype] using (minOfUniformPMF n m hm).tsum_coe
    rw [← ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ j), h1, ENNReal.toReal_one]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun j : Fin n => j.1 ≤ i.1) (fun j => (minOfUniformPMF n m hm j).toReal)
  have hcdf_eq : cdf (minOfUniformPMF n m hm) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1),
        (minOfUniformPMF n m hm j).toReal := cdf_eq_sum _ i
  have htail_enn :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1), minOfUniformPMF n m hm j =
        ((n - (i.1 + 1) : ℕ) : ℝ≥0∞) ^ m * ((n : ℝ≥0∞) ^ m)⁻¹ := by
    rw [hdef]
    have hmap : ∀ j : Fin n, (U.map f) j =
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → Fin n => f v = j), ((n : ℝ≥0∞) ^ m)⁻¹ := by
      intro j
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : j = f v
      · simp [h, U, PMF.ofFintype_apply]
      · simp [h, Ne.symm h]
    simp_rw [hmap]
    rw [← Finset.sum_biUnion]
    · have hunion :
          (Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1)).biUnion
              (fun j => Finset.univ.filter (fun v : Fin m → Fin n => f v = j)) =
            Finset.univ.filter (fun v : Fin m → Fin n => ∀ r : Fin m, i.1 < (v r).1) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        constructor
        · rintro ⟨j, hij, rfl⟩ r
          have hle : f v ≤ v r := Finset.inf'_le v (Finset.mem_univ r)
          exact lt_of_lt_of_le hij hle
        · intro hall
          refine ⟨f v, ?_, rfl⟩
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v
          dsimp only [f]
          rw [hr]
          exact hall r
      rw [hunion, Finset.sum_const, nsmul_eq_mul]
      congr 1
      -- Cardinality of `{v : Fin m → Fin n | ∀ r, i.1 < (v r).1}` is `(n - (i.1 + 1))^m`
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => i.1 < j.1)
      have hScard : S.card = n - (i.1 + 1) := by
        have hbij : S.image (fun j : Fin n => j.1 - (i.1 + 1)) = Finset.range (n - (i.1 + 1)) := by
          ext a
          simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · intro ha; exact ⟨⟨a + (i.1 + 1), by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
        have hinj : Set.InjOn (fun j : Fin n => j.1 - (i.1 + 1)) (S : Set (Fin n)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          dsimp only at heq
          exact Fin.ext (by omega)
        rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_range]
      have hcard_fn :
          (Finset.univ.filter (fun v : Fin m → Fin n => ∀ r : Fin m, i.1 < (v r).1)).card =
            (n - (i.1 + 1)) ^ m := by
        have heq :
            Finset.univ.filter (fun v : Fin m → Fin n => ∀ r : Fin m, i.1 < (v r).1) =
              Fintype.piFinset (fun _ : Fin m => S) := by
          ext v; simp [S, Fintype.mem_piFinset]
        rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hScard]
      rw [hcard_fn, Nat.cast_pow]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hne (hv1.2.symm.trans hv2.2)
  have htail_real :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 ≤ i.1),
          (minOfUniformPMF n m hm j).toReal =
        (1 - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ m := by
    rw [← ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ j), htail_enn,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv, ← div_pow]
    congr 1
    rw [Nat.cast_sub (by omega : i.1 + 1 ≤ n)]
    field_simp [hn_pos.ne']
  rw [← hcdf_eq, htail_real, htot] at hsplit
  linarith

/-- **Lemma `lem:best-of-c-satisfies-☆`** (`main.tex`, lines 443–460):
For any `c > 1` with `ε = c - ⌊c⌋₊`, the best-of-`c` distribution `bestOfCPMF n c hc` has exact
CDF `σ_{≤ i} = 1 - (1 - i/n)^⌊c⌋ (1 - ε · i/n)` for every `i ∈ [n]` and satisfies `(☆)`. -/
theorem lem_best_of_c_satisfies_star (n : ℕ) [NeZero n] (c : ℝ) (hc : 1 < c) :
    (∀ i : Fin n,
      cdf (bestOfCPMF n c hc) i =
        1 - (1 - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ⌊c⌋₊ *
          (1 - (c - (⌊c⌋₊ : ℝ)) * (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)))) ∧
      SatisfiesStar (bestOfCPMF n c hc) := by
  have hcdf : ∀ i : Fin n,
      cdf (bestOfCPMF n c hc) i =
        1 - (1 - ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ ⌊c⌋₊ *
          (1 - (c - (⌊c⌋₊ : ℝ)) * (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ))) := by
    intro i
    let p := fracUnit c (by linarith)
    have hbt : (bernoulliMeasure true false p).toPMF true = ENNReal.ofReal (p : ℝ) := by
      rw [Measure.toPMF_apply,
        bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
      exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm
    have hbf : (bernoulliMeasure true false p).toPMF false = ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [Measure.toPMF_apply,
        bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
      exact (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm p).2.1).symm
    have hbind : ∀ j : Fin n,
        (bestOfCPMF n c hc j).toReal =
          (1 - (p : ℝ)) * (minOfUniformPMF n ⌊c⌋₊ (Nat.floor_pos.mpr (by linarith)) j).toReal +
            (p : ℝ) * (minOfUniformPMF n (⌊c⌋₊ + 1) (Nat.succ_pos _) j).toReal := by
      intro j
      unfold bestOfCPMF
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hbt, hbf]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ j))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ j)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
      ring
    rw [cdf_eq_sum]
    simp_rw [hbind]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← cdf_eq_sum, ← cdf_eq_sum]
    rw [cdf_minOfUniformPMF, cdf_minOfUniformPMF, fracUnit_coe]
    ring
  refine ⟨hcdf, (satisfiesStar_iff _).mpr fun i => ?_⟩
  rw [hcdf ⟨i.1, by omega⟩]
  dsimp only
  set u : ℝ := ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  set k : ℕ := ⌊c⌋₊
  set ε : ℝ := c - (k : ℝ)
  have hu_pos : 0 < u :=
    div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (NeZero.pos n))
  have hu_lt : u < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (NeZero.pos n))]
    exact_mod_cast (by omega : i.1 + 1 < n)
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_lt : 1 - u < 1 := by linarith
  have hk_ge : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hε_nonneg : 0 ≤ ε := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hprod_lt : (1 - u) ^ k * (1 - ε * u) < 1 - u := by
    by_cases hk2 : 2 ≤ k
    · have hpow_lt : (1 - u) ^ k < 1 - u := by
        calc
          (1 - u) ^ k ≤ (1 - u) ^ 2 := pow_le_pow_of_le_one h1u_pos.le h1u_lt.le hk2
          _ = (1 - u) * (1 - u) := sq _
          _ < (1 - u) * 1 := mul_lt_mul_of_pos_left h1u_lt h1u_pos
          _ = 1 - u := mul_one _
      have h2 : 1 - ε * u ≤ 1 := by nlinarith
      calc
        (1 - u) ^ k * (1 - ε * u) ≤ (1 - u) ^ k * 1 :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg h1u_pos.le k)
        _ = (1 - u) ^ k := mul_one _
        _ < 1 - u := hpow_lt
    · have hk1 : k = 1 := by omega
      have hε_pos : 0 < ε := by
        dsimp only [ε]; rw [hk1, Nat.cast_one]; linarith
      have hεu : 0 < ε * u := mul_pos hε_pos hu_pos
      rw [hk1, pow_one]
      nlinarith
  linarith

/-! ### Integrand `f_c` and Theorem `thm:expected-rank-error` -/

/-- The limiting rank-error integrand `f_c : [0, 1] → ℝ` of Theorem `thm:expected-rank-error`
(`main.tex`, lines 234 and 505), extended continuously to `x = 1` by `f_c(1) = c / (c - 1)`. -/
def rankErrorIntegrand (c x : ℝ) : ℝ :=
  let k := ⌊c⌋₊
  let ε := c - (k : ℝ)
  if x = 1 then
    c / (c - 1)
  else
    x ^ (k - 1) * (1 - ε + ε * x) *
      ((1 - x ^ k * (1 - ε + ε * x)) / (1 - x ^ (k - 1) * (1 - ε + ε * x)))

/-- Denominator `D_c(x) = ∑_{j=0}^{⌊c⌋-2} x^j + ε · x^{⌊c⌋-1}` from the singularity-free form of
`g_c(x)` (`main.tex`, equation `(eq:g-rearranged)`, line 502). -/
private def gDenom (c x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (⌊c⌋₊ - 1), x ^ j) + (c - (⌊c⌋₊ : ℝ)) * x ^ (⌊c⌋₊ - 1)

/-- `gDenom c x > 0` for every `c > 1` and `x ∈ [0, 1]`. -/
private theorem gDenom_pos {c x : ℝ} (hc : 1 < c) (hx : 0 ≤ x) : 0 < gDenom c x := by
  unfold gDenom
  set k := ⌊c⌋₊
  have hk : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hε : 0 ≤ c - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le (by linarith))
  by_cases hk1 : k = 1
  · simp only [hk1, tsub_self, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one,
      Nat.cast_one, sub_pos]
    exact hc
  · have hk2 : 1 ≤ k - 1 := by omega
    have hsum_pos : 1 ≤ ∑ j ∈ Finset.range (k - 1), x ^ j := by
      have h0 : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
      calc
        (1 : ℝ) = x ^ 0 := (pow_zero x).symm
        _ ≤ ∑ j ∈ Finset.range (k - 1), x ^ j :=
          Finset.single_le_sum (fun j _ => pow_nonneg hx j) h0
    have h2 : 0 ≤ (c - (k : ℝ)) * x ^ (k - 1) := mul_nonneg hε (pow_nonneg hx _)
    linarith

/-- Singularity-free identity for `rankErrorIntegrand c x` valid on all of `[0, 1]`
(`main.tex`, line 502). -/
private theorem rankErrorIntegrand_eq_smooth {c x : ℝ} (hc : 1 < c) (hx0 : 0 ≤ x) :
    rankErrorIntegrand c x =
      x ^ (⌊c⌋₊ - 1) * (1 - (c - (⌊c⌋₊ : ℝ)) + (c - (⌊c⌋₊ : ℝ)) * x) *
        (1 + (x ^ (⌊c⌋₊ - 1) * (1 - (c - (⌊c⌋₊ : ℝ)) + (c - (⌊c⌋₊ : ℝ)) * x)) / gDenom c x) := by
  set k := ⌊c⌋₊
  set ε := c - (k : ℝ)
  have hk : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hD_pos : 0 < gDenom c x := gDenom_pos hc hx0
  unfold rankErrorIntegrand
  by_cases hx1 : x = 1
  · subst hx1
    simp only [↓reduceIte, one_pow, one_mul, mul_one]
    have hD1 : gDenom c 1 = c - 1 := by
      unfold gDenom
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hk, Nat.cast_one]
      ring
    rw [hD1]
    have hc1 : c - 1 ≠ 0 := by linarith
    field_simp [hc1]
    ring
  · simp only [hx1, ↓reduceIte]
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have hgeom : (1 - x) * ∑ j ∈ Finset.range (k - 1), x ^ j = 1 - x ^ (k - 1) := by
      have := mul_geom_sum x (k - 1)
      linarith
    have hden_rel : 1 - x ^ (k - 1) * (1 - ε + ε * x) = (1 - x) * gDenom c x := by
      unfold gDenom
      calc
        1 - x ^ (k - 1) * (1 - ε + ε * x)
            = (1 - x ^ (k - 1)) + ε * x ^ (k - 1) * (1 - x) := by ring
        _ = (1 - x) * (∑ j ∈ Finset.range (k - 1), x ^ j) + ε * x ^ (k - 1) * (1 - x) := by
              rw [hgeom]
        _ = (1 - x) * ((∑ j ∈ Finset.range (k - 1), x ^ j) + ε * x ^ (k - 1)) := by ring
    have hpow_k : x ^ k = x ^ (k - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hden_ne : 1 - x ^ (k - 1) * (1 - ε + ε * x) ≠ 0 := by
      rw [hden_rel]; exact mul_ne_zero h1x hD_pos.ne'
    congr 1
    rw [hden_rel]
    field_simp [h1x, hD_pos.ne']
    have hrel' : (1 - x) * gDenom c x = 1 - x ^ (k - 1) * (1 - ε + ε * x) := hden_rel.symm
    dsimp only [ε] at hrel' ⊢
    rw [hpow_k]
    linear_combination -hrel'

/-- `rankErrorIntegrand c` is continuous on `[0, 1]`. -/
private theorem continuousOn_rankErrorIntegrand {c : ℝ} (hc : 1 < c) :
    ContinuousOn (rankErrorIntegrand c) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (fun x : ℝ =>
      x ^ (⌊c⌋₊ - 1) * (1 - (c - (⌊c⌋₊ : ℝ)) + (c - (⌊c⌋₊ : ℝ)) * x) *
        (1 + (x ^ (⌊c⌋₊ - 1) * (1 - (c - (⌊c⌋₊ : ℝ)) + (c - (⌊c⌋₊ : ℝ)) * x)) / gDenom c x))
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ (continuousOn_const.add (ContinuousOn.div ?_ ?_ fun x hx =>
      (gDenom_pos hc hx.1).ne'))
    · fun_prop
    · fun_prop
    · unfold gDenom
      fun_prop
  exact hcont.congr fun x hx => rankErrorIntegrand_eq_smooth hc hx.1

/-- `rankErrorIntegrand c x ≥ 0` for all `x ∈ [0, 1]`. -/
private theorem rankErrorIntegrand_nonneg {c x : ℝ} (hc : 1 < c) (hx0 : 0 ≤ x) :
    0 ≤ rankErrorIntegrand c x := by
  rw [rankErrorIntegrand_eq_smooth hc hx0]
  have hε_le : c - (⌊c⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one c]
  have hε_nn : 0 ≤ c - (⌊c⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hα : 0 ≤ 1 - (c - (⌊c⌋₊ : ℝ)) + (c - (⌊c⌋₊ : ℝ)) * x := by nlinarith
  have hD := gDenom_pos hc hx0
  positivity

/-- `rankErrorIntegrand c` is monotone increasing on `[0, 1]` (`main.tex`, line 505). -/
private theorem monotoneOn_rankErrorIntegrand {c : ℝ} (hc : 1 < c) :
    MonotoneOn (rankErrorIntegrand c) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [rankErrorIntegrand_eq_smooth hc hx.1, rankErrorIntegrand_eq_smooth hc hy.1]
  set k := ⌊c⌋₊
  set ε := c - (k : ℝ)
  have hk : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hε_nn : 0 ≤ ε := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hε_le : ε ≤ 1 := by linarith [Nat.lt_floor_add_one c]
  have hαx : 0 ≤ 1 - ε + ε * x := by nlinarith [hx.1]
  have hαy : 0 ≤ 1 - ε + ε * y := by nlinarith [hy.1]
  have hα_le : 1 - ε + ε * x ≤ 1 - ε + ε * y := by nlinarith
  have hpow_le : x ^ (k - 1) ≤ y ^ (k - 1) := pow_le_pow_left₀ hx.1 hxy (k - 1)
  have hfac_le : x ^ (k - 1) * (1 - ε + ε * x) ≤ y ^ (k - 1) * (1 - ε + ε * y) :=
    mul_le_mul hpow_le hα_le hαx (pow_nonneg hy.1 _)
  have hDx : 0 < gDenom c x := gDenom_pos hc hx.1
  have hDy : 0 < gDenom c y := gDenom_pos hc hy.1
  have hfrac_le :
      (x ^ (k - 1) * (1 - ε + ε * x)) / gDenom c x ≤
        (y ^ (k - 1) * (1 - ε + ε * y)) / gDenom c y := by
    rw [div_le_div_iff₀ hDx hDy]
    -- Show `x^(k-1) * α_x * gDenom c y ≤ y^(k-1) * α_y * gDenom c x`
    unfold gDenom
    have hcore : x ^ (k - 1) * ((∑ j ∈ Finset.range (k - 1), y ^ j) + ε * y ^ (k - 1)) ≤
        y ^ (k - 1) * ((∑ j ∈ Finset.range (k - 1), x ^ j) + ε * x ^ (k - 1)) := by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (k - 1), x ^ (k - 1) * y ^ j ≤ y ^ (k - 1) * x ^ j := by
        intro j hj
        have hjlt : j ≤ k - 1 := le_of_lt (Finset.mem_range.mp hj)
        have hxpow : x ^ (k - 1) = x ^ j * x ^ (k - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjlt]
        have hypow : y ^ (k - 1) = y ^ j * y ^ (k - 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjlt]
        rw [hxpow, hypow]
        have hdiff : x ^ (k - 1 - j) ≤ y ^ (k - 1 - j) := pow_le_pow_left₀ hx.1 hxy _
        have hmul : x ^ j * y ^ j * x ^ (k - 1 - j) ≤ x ^ j * y ^ j * y ^ (k - 1 - j) :=
          mul_le_mul_of_nonneg_left hdiff (mul_nonneg (pow_nonneg hx.1 j) (pow_nonneg hy.1 j))
        linarith
      have hsum := Finset.sum_le_sum hterm
      have hlast : x ^ (k - 1) * (ε * y ^ (k - 1)) = y ^ (k - 1) * (ε * x ^ (k - 1)) := by ring
      linarith
    have h1 : x ^ (k - 1) * (1 - ε + ε * x) * ((∑ j ∈ Finset.range (k - 1), y ^ j) +
        ε * y ^ (k - 1)) ≤
        x ^ (k - 1) * (1 - ε + ε * y) * ((∑ j ∈ Finset.range (k - 1), y ^ j) +
          ε * y ^ (k - 1)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le (pow_nonneg hx.1 _)) ?_
      exact hDy.le
    calc
      x ^ (k - 1) * (1 - ε + ε * x) * ((∑ j ∈ Finset.range (k - 1), y ^ j) + ε * y ^ (k - 1))
          ≤ (1 - ε + ε * y) * (x ^ (k - 1) * ((∑ j ∈ Finset.range (k - 1), y ^ j) +
              ε * y ^ (k - 1))) := by linarith
      _ ≤ (1 - ε + ε * y) * (y ^ (k - 1) * ((∑ j ∈ Finset.range (k - 1), x ^ j) +
              ε * x ^ (k - 1))) := mul_le_mul_of_nonneg_left hcore hαy
      _ = y ^ (k - 1) * (1 - ε + ε * y) * ((∑ j ∈ Finset.range (k - 1), x ^ j) +
              ε * x ^ (k - 1)) := by ring
  have h1_nn : 0 ≤ 1 + x ^ (k - 1) * (1 - ε + ε * x) / gDenom c x := by
    have : 0 ≤ x ^ (k - 1) * (1 - ε + ε * x) / gDenom c x :=
      div_nonneg (mul_nonneg (pow_nonneg hx.1 _) hαx) hDx.le
    linarith
  exact mul_le_mul hfac_le (by linarith) h1_nn (mul_nonneg (pow_nonneg hy.1 _) hαy)

/-- Representation of the stationary expected rank error of the `c`-MultiQueue as the Riemann sum
`∑_{i=1}^{n-1} f_c(i / n)` (`main.tex`, lines 468–476). -/
theorem expected_rank_error_eq_sum_integrand (n : ℕ) [NeZero n] (c : ℝ) (hc : 1 < c) :
    ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n c hc)
        (lem_best_of_c_satisfies_star n c hc).2) =
      ∑ i : Fin (n - 1), rankErrorIntegrand c (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hstar := (lem_best_of_c_satisfies_star n c hc).2
  have hcdf := (lem_best_of_c_satisfies_star n c hc).1
  rw [(expected_rank_error_formula (bestOfCPMF n c hc) hstar).2]
  -- Reindex `i ↦ (n - 2) - i` (i.e., `1 - (i + 1) / n = (j + 1) / n` with `j = n - 2 - i`)
  let rev : Fin (n - 1) ≃ Fin (n - 1) :=
    { toFun := fun i => ⟨n - 2 - i.1, by omega⟩
      invFun := fun i => ⟨n - 2 - i.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp only; omega)
      right_inv := fun i => Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp rev]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set x : ℝ := ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_lt1 : x < 1 := by
    rw [div_lt_one hn_pos]
    exact_mod_cast (by omega : j.1 + 1 < n)
  have hrev_val : ((rev j).1 + 1 : ℕ) = n - (j.1 + 1) := by
    dsimp only [rev, Equiv.coe_fn_mk]; have := j.2; omega
  have h1sub : 1 - (((rev j).1 + 1 : ℕ) : ℝ) / (n : ℝ) = x := by
    rw [hrev_val, Nat.cast_sub (by omega : j.1 + 1 ≤ n)]
    dsimp only [x]
    field_simp [hn_pos.ne']
    ring
  have hval : (((rev j).1 + 1 : ℕ) : ℝ) / (n : ℝ) = 1 - x := by linarith
  have hcdf_j : cdf (bestOfCPMF n c hc) ⟨(rev j).1, by omega⟩ =
      1 - x ^ ⌊c⌋₊ * (1 - (c - (⌊c⌋₊ : ℝ)) + (c - (⌊c⌋₊ : ℝ)) * x) := by
    rw [hcdf ⟨(rev j).1, by omega⟩]
    dsimp only
    rw [h1sub, hval]
    ring
  rw [hcdf_j, hval]
  unfold rankErrorIntegrand
  simp only [hx_lt1.ne, ↓reduceIte]
  set k := ⌊c⌋₊
  set ε := c - (k : ℝ)
  have hk : 1 ≤ k := Nat.floor_pos.mpr (by linarith)
  have hpow : x ^ k = x * x ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hden1 : 1 - x ^ k * (1 - ε + ε * x) - (1 - x) ≠ 0 := by
    have hgt := (satisfiesStar_iff _).mp hstar (rev j)
    rw [hcdf_j, hval] at hgt
    linarith
  have hden2 : 1 - x ^ (k - 1) * (1 - ε + ε * x) ≠ 0 := by
    intro h0
    apply hden1
    rw [hpow]
    linear_combination x * h0
  have hden1' : 1 - x * x ^ (k - 1) * (1 - ε + ε * x) - (1 - x) =
      x * (1 - x ^ (k - 1) * (1 - ε + ε * x)) := by ring
  rw [hpow, hden1']
  field_simp [hx_pos.ne', hden2]
  ring

/-- Helper: sum of `1 + 2 + … + (n - 1)` in `ℝ`. -/
private theorem sum_fin_succ_real (n : ℕ) [NeZero n] :
    (∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ)) = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnat : 2 * ∑ i ∈ Finset.range (n - 1), (i + 1) = n * (n - 1) := by
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        have hih := ih (Nat.succ_pos k)
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [Finset.sum_range_succ, mul_add, hih]
        ring
  have hfin : ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) =
      ((∑ i ∈ Finset.range (n - 1), (i + 1) : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ)), Nat.cast_sum]
  rw [hfin]
  have hcast : (2 : ℝ) * ((∑ i ∈ Finset.range (n - 1), (i + 1) : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at this
    simpa using this
  linarith

/-- Helper: sum of `1² + 2² + … + (n - 1)²` in `ℝ`. -/
private theorem sum_fin_succ_sq_real (n : ℕ) [NeZero n] :
    (∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) ^ 2) =
      ((n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) / 6 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnat : 6 * ∑ i ∈ Finset.range (n - 1), (i + 1) ^ 2 = n * (n - 1) * (2 * n - 1) := by
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        have hih := ih (Nat.succ_pos k)
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [Finset.sum_range_succ, mul_add, hih]
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
        rw [h1, h2]
        ring
  have hfin : ∑ i : Fin (n - 1), ((i.1 + 1 : ℕ) : ℝ) ^ 2 =
      ((∑ i ∈ Finset.range (n - 1), (i + 1) ^ 2 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ) ^ 2), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
  rw [hfin]
  have hcast : (6 : ℝ) * ((∑ i ∈ Finset.range (n - 1), (i + 1) ^ 2 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
      Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul] at this
    simpa using this
  linarith

/-- **Theorem `thm:expected-rank-error` (i)** (`main.tex`, lines 227–228):
For `c = 2`, the stationary expected rank error is `𝔼[E] = (5/6)n - 1 + 1/(6n)`. -/
theorem thm_expected_rank_error_two (n : ℕ) [NeZero n] :
    ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n 2 (by norm_num))
        (lem_best_of_c_satisfies_star n 2 (by norm_num)).2) =
      (5 / 6 : ℝ) * (n : ℝ) - 1 + 1 / (6 * (n : ℝ)) := by
  rw [expected_rank_error_eq_sum_integrand n 2 (by norm_num)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hf2 : ∀ i : Fin (n - 1),
      rankErrorIntegrand 2 (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) =
        (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) + (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
    intro i
    set x := ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)
    have hx_lt1 : x < 1 := by
      rw [div_lt_one hn_pos]; exact_mod_cast (by omega : i.1 + 1 < n)
    unfold rankErrorIntegrand
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    simp only [hx_lt1.ne, ↓reduceIte, hfl]
    have h1x : 1 - x ≠ 0 := by linarith
    field_simp [h1x]
    ring
  simp_rw [hf2, Finset.sum_add_distrib, div_pow, ← Finset.sum_div, sum_fin_succ_real,
    sum_fin_succ_sq_real]
  field_simp [hn_pos.ne']
  ring

/-- **Theorem `thm:expected-rank-error` (ii)** (`main.tex`, lines 229–230):
For `c = 1 + ε` with `ε ∈ (0, 1)`, the stationary expected rank error is
`𝔼[E] = (1/ε - ε/6)n - 1/ε + ε/(6n)`. -/
theorem thm_expected_rank_error_one_add (n : ℕ) [NeZero n] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n (1 + ε) (by linarith))
        (lem_best_of_c_satisfies_star n (1 + ε) (by linarith)).2) =
      (1 / ε - ε / 6) * (n : ℝ) - 1 / ε + ε / (6 * (n : ℝ)) := by
  rw [expected_rank_error_eq_sum_integrand n (1 + ε) (by linarith)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hfl : ⌊1 + ε⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hf : ∀ i : Fin (n - 1),
      rankErrorIntegrand (1 + ε) (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) =
        (1 - ε) / ε + (2 - ε) * (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) +
          ε * (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
    intro i
    set x := ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)
    have hx_lt1 : x < 1 := by
      rw [div_lt_one hn_pos]; exact_mod_cast (by omega : i.1 + 1 < n)
    unfold rankErrorIntegrand
    simp only [hx_lt1.ne, ↓reduceIte, hfl]
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.cast_one, add_sub_cancel_left]
    have h1x : 1 - (1 - ε + ε * x) ≠ 0 := by nlinarith
    field_simp [h1x, hε0.ne']
    ring
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, div_pow, ← Finset.sum_div, sum_fin_succ_real,
    sum_fin_succ_sq_real]
  rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne n)), Nat.cast_one]
  field_simp [hn_pos.ne', hε0.ne']
  ring

/-- **Theorem `thm:expected-rank-error` (iii)** (`main.tex`, lines 231–234):
For any `c > 1`,
`n * ∫_0^1 f_c(x) dx - c / (c - 1) ≤ 𝔼[E] ≤ n * ∫_0^1 f_c(x) dx`. -/
theorem thm_expected_rank_error_integral_bounds (n : ℕ) [NeZero n] (c : ℝ) (hc : 1 < c) :
    (n : ℝ) * (∫ x in (0 : ℝ)..1, rankErrorIntegrand c x) - c / (c - 1) ≤
      ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n c hc)
        (lem_best_of_c_satisfies_star n c hc).2) ∧
      ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n c hc)
        (lem_best_of_c_satisfies_star n c hc).2) ≤
        (n : ℝ) * (∫ x in (0 : ℝ)..1, rankErrorIntegrand c x) := by
  rw [expected_rank_error_eq_sum_integrand n c hc]
  have hn : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcont : ContinuousOn (rankErrorIntegrand c) (Set.Icc 0 1) :=
    continuousOn_rankErrorIntegrand hc
  have hmono : MonotoneOn (rankErrorIntegrand c) (Set.Icc 0 1) :=
    monotoneOn_rankErrorIntegrand hc
  -- Split `∫_0^1 f_c` into `n` equal subintervals `[j/n, (j+1)/n]`
  let a : ℕ → ℝ := fun j => (j : ℝ) / (n : ℝ)
  have hint_sub : ∀ j < n, IntervalIntegrable (rankErrorIntegrand c) volume (a j) (a (j + 1)) := by
    intro j hj
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by dsimp only [a]; gcongr; exact Nat.le_succ j)]
    intro x hx
    exact ⟨le_trans (by positivity) hx.1,
      le_trans hx.2 ((div_le_one hn_pos).mpr (by exact_mod_cast hj))⟩
  have hsplit : ∑ j ∈ Finset.range n, ∫ x in a j..a (j + 1), rankErrorIntegrand c x =
      ∫ x in (0 : ℝ)..1, rankErrorIntegrand c x := by
    have h := sum_integral_adjacent_intervals (a := a) (f := rankErrorIntegrand c) (μ := volume)
      hint_sub
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = 1 := by simp [a, hn_pos.ne']
    rwa [ha0, han] at h
  -- Lower and upper Riemann sum bounds on each subinterval
  have hlow_sub : ∀ j ∈ Finset.range n,
      rankErrorIntegrand c (a j) / (n : ℝ) ≤ ∫ x in a j..a (j + 1), rankErrorIntegrand c x := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    have hab : a j ≤ a (j + 1) := by dsimp only [a]; gcongr; exact Nat.le_succ j
    have hconst : ∫ _ in a j..a (j + 1), rankErrorIntegrand c (a j) =
        rankErrorIntegrand c (a j) / (n : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [a]
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [← hconst]
    refine integral_mono_on hab intervalIntegrable_const (hint_sub j hjlt) fun x hx => ?_
    refine hmono ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hjlt.le)⟩
      ⟨le_trans (by positivity) hx.1,
        le_trans hx.2 ((div_le_one hn_pos).mpr (by exact_mod_cast hjlt))⟩ hx.1
  have hhigh_sub : ∀ j ∈ Finset.range n,
      ∫ x in a j..a (j + 1), rankErrorIntegrand c x ≤
        rankErrorIntegrand c (a (j + 1)) / (n : ℝ) := by
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    have hab : a j ≤ a (j + 1) := by dsimp only [a]; gcongr; exact Nat.le_succ j
    have hconst : ∫ _ in a j..a (j + 1), rankErrorIntegrand c (a (j + 1)) =
        rankErrorIntegrand c (a (j + 1)) / (n : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [a]
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [← hconst]
    refine integral_mono_on hab (hint_sub j hjlt) intervalIntegrable_const fun x hx => ?_
    refine hmono ⟨le_trans (by positivity) hx.1,
        le_trans hx.2 ((div_le_one hn_pos).mpr (by exact_mod_cast hjlt))⟩
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hjlt)⟩ hx.2
  have hsum_low : (∑ j ∈ Finset.range n, rankErrorIntegrand c (a j)) / (n : ℝ) ≤
      ∫ x in (0 : ℝ)..1, rankErrorIntegrand c x := by
    rw [Finset.sum_div, ← hsplit]
    exact Finset.sum_le_sum hlow_sub
  have hsum_high : ∫ x in (0 : ℝ)..1, rankErrorIntegrand c x ≤
      (∑ j ∈ Finset.range n, rankErrorIntegrand c (a (j + 1))) / (n : ℝ) := by
    rw [Finset.sum_div, ← hsplit]
    exact Finset.sum_le_sum hhigh_sub
  have hsum_mid_eq :
      ∑ i : Fin (n - 1), rankErrorIntegrand c (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) =
        ∑ j ∈ Finset.range (n - 1), rankErrorIntegrand c (a (j + 1)) :=
    Fin.sum_univ_eq_sum_range (fun j => rankErrorIntegrand c (a (j + 1))) (n - 1)
  have hlow_rel :
      ∑ j ∈ Finset.range (n - 1), rankErrorIntegrand c (a (j + 1)) ≤
        ∑ j ∈ Finset.range n, rankErrorIntegrand c (a j) := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ']
    have h0 : 0 ≤ rankErrorIntegrand c (a 0) := rankErrorIntegrand_nonneg hc (by simp [a])
    linarith
  have hhigh_rel :
      ∑ j ∈ Finset.range n, rankErrorIntegrand c (a (j + 1)) =
        (∑ j ∈ Finset.range (n - 1), rankErrorIntegrand c (a (j + 1))) + c / (c - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ]
    congr 1
    have h1 : a (n - 1 + 1) = 1 := by
      dsimp only [a]; rw [Nat.sub_add_cancel hn, div_self hn_pos.ne']
    rw [h1]
    simp [rankErrorIntegrand]
  rw [hsum_mid_eq]
  have hmul_low : ∑ j ∈ Finset.range n, rankErrorIntegrand c (a j) ≤
      (n : ℝ) * (∫ x in (0 : ℝ)..1, rankErrorIntegrand c x) := by
    have := mul_le_mul_of_nonneg_left hsum_low hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hmul_high : (n : ℝ) * (∫ x in (0 : ℝ)..1, rankErrorIntegrand c x) ≤
      ∑ j ∈ Finset.range n, rankErrorIntegrand c (a (j + 1)) := by
    have := mul_le_mul_of_nonneg_left hsum_high hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  rw [hhigh_rel] at hmul_high
  exact ⟨by linarith, le_trans hlow_rel hmul_low⟩

/-- For integer `m ≥ 2`, `x^(m - 1) ≤ rankErrorIntegrand m x ≤ (m / (m - 1)) * x^(m - 1)` on
`[0, 1]` (`main.tex`, line 525). -/
private theorem rankErrorIntegrand_nat_bounds {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    x ^ (m - 1) ≤ rankErrorIntegrand (m : ℝ) x ∧
      rankErrorIntegrand (m : ℝ) x ≤ ((m : ℝ) / ((m : ℝ) - 1)) * x ^ (m - 1) := by
  have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  rw [rankErrorIntegrand_eq_smooth hm_gt hx0]
  rw [Nat.floor_natCast, sub_self, sub_zero, zero_mul, add_zero, mul_one]
  have hD_pos : 0 < gDenom (m : ℝ) x := gDenom_pos hm_gt hx0
  have hlow : 1 ≤ 1 + x ^ (m - 1) / gDenom (m : ℝ) x := by
    have : 0 ≤ x ^ (m - 1) / gDenom (m : ℝ) x := div_nonneg (pow_nonneg hx0 _) hD_pos.le
    linarith
  have hhigh : 1 + x ^ (m - 1) / gDenom (m : ℝ) x ≤ (m : ℝ) / ((m : ℝ) - 1) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hfrac : x ^ (m - 1) / gDenom (m : ℝ) x ≤ 1 / ((m : ℝ) - 1) := by
      rw [div_le_div_iff₀ hD_pos hm1_pos, one_mul]
      unfold gDenom
      rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (m - 1), x ^ (m - 1) ≤ x ^ j := fun j hj =>
        pow_le_pow_of_le_one hx0 hx1 (le_of_lt (Finset.mem_range.mp hj))
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hsum
      linarith
    have h1 : 1 + 1 / ((m : ℝ) - 1) = (m : ℝ) / ((m : ℝ) - 1) := by
      field_simp [hm1_pos.ne']; ring
    linarith
  refine ⟨?_, ?_⟩
  · calc x ^ (m - 1) = x ^ (m - 1) * 1 := (mul_one _).symm
      _ ≤ x ^ (m - 1) * (1 + x ^ (m - 1) / gDenom (m : ℝ) x) :=
        mul_le_mul_of_nonneg_left hlow (pow_nonneg hx0 _)
  · calc x ^ (m - 1) * (1 + x ^ (m - 1) / gDenom (m : ℝ) x)
        ≤ x ^ (m - 1) * ((m : ℝ) / ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hhigh (pow_nonneg hx0 _)
      _ = ((m : ℝ) / ((m : ℝ) - 1)) * x ^ (m - 1) := mul_comm _ _

/-- Comparison of `rankErrorIntegrand c x` against its floor and ceiling integers for `c ≥ 2`
(`main.tex`, lines 505 and 531). -/
private theorem rankErrorIntegrand_floor_ceil_bounds {c : ℝ} (hc : 2 ≤ c) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    rankErrorIntegrand (⌈c⌉₊ : ℝ) x ≤ rankErrorIntegrand c x ∧
      rankErrorIntegrand c x ≤ rankErrorIntegrand (⌊c⌋₊ : ℝ) x := by
  set k := ⌊c⌋₊
  set ε := c - (k : ℝ)
  have hk2 : 2 ≤ k := Nat.le_floor hc
  have hc_gt : 1 < c := by linarith
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hε_nn : 0 ≤ ε := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hε_lt : ε < 1 := by linarith [Nat.lt_floor_add_one c]
  have hα_le1 : 1 - ε + ε * x ≤ 1 := by nlinarith
  have hα_ge_x : x ≤ 1 - ε + ε * x := by nlinarith
  have hα_nn : 0 ≤ 1 - ε + ε * x := by nlinarith
  constructor
  · by_cases hε0 : ε = 0
    · have hc_eq : c = (k : ℝ) := by linarith
      rw [hc_eq, Nat.ceil_natCast]
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
      have hceil : ⌈c⌉₊ = k + 1 := by
        rw [Nat.ceil_eq_iff (by omega)]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hceil]
      have hk1_gt : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
      rw [rankErrorIntegrand_eq_smooth hk1_gt hx0, rankErrorIntegrand_eq_smooth hc_gt hx0]
      rw [Nat.floor_natCast, sub_self, sub_zero, zero_mul, add_zero, mul_one, Nat.add_sub_cancel]
      have hDk1 : 0 < gDenom ((k + 1 : ℕ) : ℝ) x := gDenom_pos hk1_gt hx0
      have hDc : 0 < gDenom c x := gDenom_pos hc_gt hx0
      have hpow_k : x ^ k = x ^ (k - 1) * x := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
      have hfac : x ^ k ≤ x ^ (k - 1) * (1 - ε + ε * x) := by
        rw [hpow_k]; exact mul_le_mul_of_nonneg_left hα_ge_x (pow_nonneg hx0 _)
      -- Show `x^k / gDenom (k+1) x ≤ x^(k-1) * α / gDenom c x` via `LHS - RHS = 1 - ε ≥ 0`
      have hfrac : x ^ k / gDenom ((k + 1 : ℕ) : ℝ) x ≤
          (x ^ (k - 1) * (1 - ε + ε * x)) / gDenom c x := by
        rw [div_le_div_iff₀ hDk1 hDc, hpow_k]
        unfold gDenom
        rw [Nat.floor_natCast, sub_self, zero_mul, add_zero, Nat.add_sub_cancel]
        set S : ℝ := ∑ j ∈ Finset.range (k - 1), x ^ j
        have hS1 : ∑ j ∈ Finset.range k, x ^ j = 1 + x * S := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Finset.sum_range_succ']
          simp only [pow_zero, pow_succ', ← Finset.mul_sum, S]
          ring
        have hS2 : ∑ j ∈ Finset.range k, x ^ j = S + x ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Finset.sum_range_succ]
        have hcore :
            x * (S + ε * x ^ (k - 1)) ≤ (1 - ε + ε * x) * (∑ j ∈ Finset.range k, x ^ j) := by
          have hid : (1 - ε + ε * x) * (∑ j ∈ Finset.range k, x ^ j) -
              x * (S + ε * x ^ (k - 1)) = 1 - ε := by
            have h1 : (1 - ε) * (∑ j ∈ Finset.range k, x ^ j) = (1 - ε) * (1 + x * S) := by
              rw [hS1]
            have h2 : ε * x * (∑ j ∈ Finset.range k, x ^ j) = ε * x * (S + x ^ (k - 1)) := by
              rw [hS2]
            linarith
          linarith
        have := mul_le_mul_of_nonneg_left hcore (pow_nonneg hx0 (k - 1))
        linarith
      exact mul_le_mul hfac (by linarith) (by positivity) (by positivity)
  · rw [rankErrorIntegrand_eq_smooth hc_gt hx0, rankErrorIntegrand_eq_smooth hk_gt hx0]
    rw [Nat.floor_natCast, sub_self, sub_zero, zero_mul, add_zero, mul_one]
    have hDc : 0 < gDenom c x := gDenom_pos hc_gt hx0
    have hDk : 0 < gDenom (k : ℝ) x := gDenom_pos hk_gt hx0
    have hD_le : gDenom (k : ℝ) x ≤ gDenom c x := by
      unfold gDenom
      rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]
      have : 0 ≤ ε * x ^ (k - 1) := mul_nonneg hε_nn (pow_nonneg hx0 _)
      linarith
    have hfac : x ^ (k - 1) * (1 - ε + ε * x) ≤ x ^ (k - 1) := by
      calc x ^ (k - 1) * (1 - ε + ε * x) ≤ x ^ (k - 1) * 1 :=
            mul_le_mul_of_nonneg_left hα_le1 (pow_nonneg hx0 _)
        _ = x ^ (k - 1) := mul_one _
    have hfrac : (x ^ (k - 1) * (1 - ε + ε * x)) / gDenom c x ≤
        x ^ (k - 1) / gDenom (k : ℝ) x := by
      calc (x ^ (k - 1) * (1 - ε + ε * x)) / gDenom c x
          ≤ x ^ (k - 1) / gDenom c x := div_le_div_of_nonneg_right hfac hDc.le
        _ ≤ x ^ (k - 1) / gDenom (k : ℝ) x :=
            div_le_div_of_nonneg_left (pow_nonneg hx0 _) hDk hD_le
    exact mul_le_mul hfac (by linarith) (by positivity) (by positivity)

/-- **Theorem `thm:expected-rank-error` (iv)** (`main.tex`, lines 235–236):
For any `c ≥ 2`, `n / ⌈c⌉₊ - c / (c - 1) ≤ 𝔼[E] ≤ n / (⌊c⌋₊ - 1)`. -/
theorem thm_expected_rank_error_crude_bounds (n : ℕ) [NeZero n] (c : ℝ) (hc : 2 ≤ c) :
    (n : ℝ) / (⌈c⌉₊ : ℝ) - c / (c - 1) ≤
      ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n c (by linarith))
        (lem_best_of_c_satisfies_star n c (by linarith)).2) ∧
      ∫ e : ℕ, (e : ℝ) ∂(stationaryRankErrorMeasure (bestOfCPMF n c (by linarith))
        (lem_best_of_c_satisfies_star n c (by linarith)).2) ≤
        (n : ℝ) / ((⌊c⌋₊ : ℝ) - 1) := by
  have hc_gt : 1 < c := by linarith
  have hiii := thm_expected_rank_error_integral_bounds n c hc_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk2 : 2 ≤ ⌊c⌋₊ := Nat.le_floor hc
  have hceil2 : 2 ≤ ⌈c⌉₊ := le_trans hk2 (Nat.floor_le_ceil c)
  have hint_pow : ∀ m : ℕ, 1 ≤ m → ∫ x in (0 : ℝ)..1, x ^ (m - 1) = 1 / (m : ℝ) := by
    intro m hm
    rw [integral_pow]
    have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [h1, one_pow, zero_pow (by omega), sub_zero]
    rw [← Nat.cast_one, ← Nat.cast_add, h1]
  have hint_low : 1 / (⌈c⌉₊ : ℝ) ≤ ∫ x in (0 : ℝ)..1, rankErrorIntegrand c x := by
    rw [← hint_pow ⌈c⌉₊ (by omega)]
    refine integral_mono_on (by norm_num) (continuousOn_pow _).intervalIntegrable
      ((continuousOn_rankErrorIntegrand hc_gt).intervalIntegrable_of_Icc (by norm_num))
      fun x hx => ?_
    exact le_trans (rankErrorIntegrand_nat_bounds hceil2 hx.1 hx.2).1
      (rankErrorIntegrand_floor_ceil_bounds hc hx.1 hx.2).1
  have hint_high : ∫ x in (0 : ℝ)..1, rankErrorIntegrand c x ≤ 1 / ((⌊c⌋₊ : ℝ) - 1) := by
    have hk_pos : (0 : ℝ) < (⌊c⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (⌊c⌋₊ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (⌊c⌋₊ : ℝ) := by exact_mod_cast hk2
      linarith
    have hconst_int :
        ∫ x in (0 : ℝ)..1, ((⌊c⌋₊ : ℝ) / ((⌊c⌋₊ : ℝ) - 1)) * x ^ (⌊c⌋₊ - 1) =
          1 / ((⌊c⌋₊ : ℝ) - 1) := by
      rw [intervalIntegral.integral_const_mul, hint_pow ⌊c⌋₊ (by omega)]
      field_simp [hk_pos.ne', hk1_pos.ne']
    rw [← hconst_int]
    refine integral_mono_on (by norm_num)
      ((continuousOn_rankErrorIntegrand hc_gt).intervalIntegrable_of_Icc (by norm_num))
      (continuousOn_const.mul (continuousOn_pow _)).intervalIntegrable fun x hx => ?_
    exact le_trans (rankErrorIntegrand_floor_ceil_bounds hc hx.1 hx.2).2
      (rankErrorIntegrand_nat_bounds hk2 hx.1 hx.2).2
  constructor
  · have := mul_le_mul_of_nonneg_left hint_low hn_pos.le
    rw [mul_one_div] at this
    linarith [hiii.1]
  · have := mul_le_mul_of_nonneg_left hint_high hn_pos.le
    rw [mul_one_div] at this
    linarith [hiii.2]

end Papers.arxiv_2410_08714
