module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01632.SobolevSpaces
public import Mathlib.Analysis.LocallyConvex.Barrelled

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Periodic Function Spaces, Duals, and Barrelled Duality on the 2-Torus

This module formalizes under standard Lean axioms the periodic test and generalized function
spaces $H^\infty$, $H^{-\infty}$, $E_0$, $E_0^*$, $l_1(|k_1|!)$, and $l_1^*(|k_1|!)$ together
with the topological duality embedding and Banach–Steinhaus barrelled representation theorem on
the 2-torus.

## Main declarations

* `Papers.«arxiv-2407.01632».MemHInfty`, `Papers.«arxiv-2407.01632».HInfty`,
  `Papers.«arxiv-2407.01632».MemHNegInfty`, `Papers.«arxiv-2407.01632».HNegInfty`: rapid-decay
  and polynomial-growth characterizations of $H^\infty$ and $H^{-\infty}$.
* `Papers.«arxiv-2407.01632».MemAnalyticSpace`, `Papers.«arxiv-2407.01632».AnalyticSpace`,
  `Papers.«arxiv-2407.01632».MemAnalyticDual`, `Papers.«arxiv-2407.01632».AnalyticDual`:
  analytic sequence space $E_0$, dual $E_0^*$, and summable duality pairing.
* `Papers.«arxiv-2407.01632».MemFactorialL1`, `Papers.«arxiv-2407.01632».FactorialL1`,
  `Papers.«arxiv-2407.01632».MemFactorialDual`, `Papers.«arxiv-2407.01632».FactorialDual`:
  anisotropic factorial space $l_1(|k_1|!)$, dual $l_1^*(|k_1|!)$, and summable duality pairing.
* `Papers.«arxiv-2407.01632».prop1_dual_embedding`,
  `Papers.«arxiv-2407.01632».prop1_barreled_surjective`,
  `Papers.«arxiv-2407.01632».prop1_barreled_surjective_conj`,
  `Papers.«arxiv-2407.01632».prop1_witness_realSobolev_zero`: topological dual embedding and
  Banach–Steinhaus representation for barrelled spaces continuously embedded in $H^0$.

## Source correspondence

* `main.tex` (Section 2.1, lines 159–240):
  * `\label{St1}`: `prop1_dual_embedding`, `prop1_barreled_surjective`,
    `prop1_barreled_surjective_conj`, `prop1_witness_realSobolev_zero`
  * `\label{Ex1}`: `MemHInfty`, `memHInfty_iff_rapidDecay`, `MemHNegInfty`,
    `memHNegInfty_iff_polyGrowth`
  * `\label{Ex2}`: `MemAnalyticSpace`, `MemAnalyticDual`, `summable_pairing_of_memAnalyticDual`
  * `\label{Ex3}`: `MemFactorialL1`, `MemFactorialDual`, `summable_pairing_of_memFactorialDual`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2407_01632

/-! ### 4. Function Spaces and Duals -/

section FunctionSpaces

private theorem summable_inv_one_add_sq_int : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  rw [Real.norm_of_nonneg (by positivity), one_div]
  exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn)) (by linarith)

private theorem summable_inv_oneAddFreqSq_sq :
    Summable fun k : Fin 2 → ℤ ↦ (oneAddFreqSq k ^ 2)⁻¹ := by
  let g : ℤ × ℤ → ℝ := fun p ↦ (1 + (p.1 : ℝ) ^ 2)⁻¹ * (1 + (p.2 : ℝ) ^ 2)⁻¹
  have hg : Summable g :=
    summable_inv_one_add_sq_int.mul_of_nonneg summable_inv_one_add_sq_int
      (fun n ↦ inv_nonneg.2 (by linarith [sq_nonneg (n : ℝ)]))
      (fun n ↦ inv_nonneg.2 (by linarith [sq_nonneg (n : ℝ)]))
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun k ↦ (k 0, k 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hcomp : Summable (g ∘ e) := (e.summable_iff).2 hg
  refine Summable.of_nonneg_of_le (fun k ↦ inv_nonneg.2 (sq_nonneg (oneAddFreqSq k)))
    (fun k ↦ ?_) hcomp
  dsimp only [Function.comp_apply, g, e, Equiv.coe_fn_mk]
  have h1 : 1 + (k 0 : ℝ) ^ 2 ≤ oneAddFreqSq k := by
    rw [oneAddFreqSq_def, freqSq_def]; linarith [sq_nonneg (k 1 : ℝ)]
  have h2 : 1 + (k 1 : ℝ) ^ 2 ≤ oneAddFreqSq k := by
    rw [oneAddFreqSq_def, freqSq_def]; linarith [sq_nonneg (k 0 : ℝ)]
  have hpos1 : 0 < 1 + (k 0 : ℝ) ^ 2 := by linarith [sq_nonneg (k 0 : ℝ)]
  have hpos2 : 0 < 1 + (k 1 : ℝ) ^ 2 := by linarith [sq_nonneg (k 1 : ℝ)]
  have hmul : (1 + (k 0 : ℝ) ^ 2) * (1 + (k 1 : ℝ) ^ 2) ≤ oneAddFreqSq k ^ 2 := by
    rw [sq (oneAddFreqSq k)]
    exact mul_le_mul h1 h2 hpos2.le (oneAddFreqSq_pos k).le
  have hle : (oneAddFreqSq k ^ 2)⁻¹ ≤ ((1 + (k 0 : ℝ) ^ 2) * (1 + (k 1 : ℝ) ^ 2))⁻¹ :=
    inv_anti₀ (mul_pos hpos1 hpos2) hmul
  simpa only [mul_inv] using hle

private theorem exists_bound_of_tendsto_cofinite {α : Type*} {f : α → ℝ}
    (hf : Tendsto f Filter.cofinite (𝓝 0)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |f k| ≤ C := by
  classical
  have hnorm : Tendsto (fun k ↦ |f k|) Filter.cofinite (𝓝 0) := by
    simpa only [Real.norm_eq_abs, abs_zero] using hf.norm
  have hev : ∀ᶠ k in Filter.cofinite, |f k| < 1 :=
    hnorm.eventually (Iio_mem_nhds zero_lt_one)
  let S : Finset α := (Filter.eventually_cofinite.1 hev).toFinset
  refine ⟨1 + ∑ k ∈ S, |f k|, by positivity, fun k ↦ ?_⟩
  by_cases hk : k ∈ S
  · have hle : |f k| ≤ ∑ j ∈ S, |f j| :=
      Finset.single_le_sum (f := fun j ↦ |f j|) (fun _ _ ↦ abs_nonneg _) hk
    linarith
  · have hk' : ¬ ¬ (|f k| < 1) := by
      simpa [S] using hk
    push Not at hk'
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ S) ↦ abs_nonneg (f j))]

/-! #### Example 1: $H^\infty$ and $H^{-\infty}$ -/

/-- Membership predicate for $H^\infty(\mathbb{T}^2) = \bigcap_{m \in \mathbb{R}} H^m(\mathbb{T}^2)$
(infinitely differentiable periodic functions). -/
def MemHInfty (u : FormalSeries) : Prop :=
  ∀ m : ℝ, MemRealSobolev m u

/-- Definitional unfolding of `MemHInfty`. -/
theorem memHInfty_def (u : FormalSeries) : MemHInfty u ↔ ∀ m : ℝ, MemRealSobolev m u := by rfl

/-- Characterization of `MemHInfty` by polynomial bounds on every power of `oneAddFreqSq`. -/
theorem memHInfty_iff_forall_bound (u : FormalSeries) :
    MemHInfty u ↔ ∀ l : ℕ, ∃ C : ℝ, ∀ k : Fin 2 → ℤ, oneAddFreqSq k ^ l * ‖u k‖ ≤ C := by
  constructor
  · intro hu l
    have hsum : Summable fun k : Fin 2 → ℤ ↦ (oneAddFreqSq k ^ l * ‖u k‖) ^ 2 := by
      have hm := hu (2 * (l : ℝ))
      rw [memRealSobolev_iff] at hm
      refine hm.congr fun k ↦ ?_
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (oneAddFreqSq k) (l * 2), mul_comm l 2]
      push_cast; rfl
    have hB : ∀ k, (oneAddFreqSq k ^ l * ‖u k‖) ^ 2 ≤
        ∑' j : Fin 2 → ℤ, (oneAddFreqSq j ^ l * ‖u j‖) ^ 2 :=
      fun k ↦ hsum.le_tsum k fun _ _ ↦ sq_nonneg _
    refine ⟨Real.sqrt (∑' j : Fin 2 → ℤ, (oneAddFreqSq j ^ l * ‖u j‖) ^ 2), fun k ↦ ?_⟩
    have hle := Real.sqrt_le_sqrt (hB k)
    rwa [Real.sqrt_sq (mul_nonneg (pow_nonneg (oneAddFreqSq_pos k).le l) (norm_nonneg _))] at hle
  · intro h m
    rw [memRealSobolev_iff]
    let l : ℕ := Nat.ceil (max m 0) + 1
    obtain ⟨C, hC⟩ := h l
    have hl : m + 2 ≤ 2 * (l : ℝ) := by
      have hmax : max m 0 ≤ (Nat.ceil (max m 0) : ℝ) := Nat.le_ceil _
      have h0 : 0 ≤ (Nat.ceil (max m 0) : ℝ) := Nat.cast_nonneg _
      have hm : m ≤ (Nat.ceil (max m 0) : ℝ) := (le_max_left m 0).trans hmax
      dsimp only [l]; push_cast; linarith
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (oneAddFreqSq_rpow_pos m k).le (sq_nonneg _))
      (fun k ↦ ?_) (summable_inv_oneAddFreqSq_sq.mul_left (C ^ 2))
    have h1 : (oneAddFreqSq k ^ l * ‖u k‖) ^ 2 ≤ C ^ 2 := by
      have hnonneg : 0 ≤ oneAddFreqSq k ^ l * ‖u k‖ :=
        mul_nonneg (pow_nonneg (oneAddFreqSq_pos k).le l) (norm_nonneg _)
      have hC0 : 0 ≤ C := hnonneg.trans (hC k)
      exact pow_le_pow_left₀ hnonneg (hC k) 2
    have hexp : oneAddFreqSq k ^ m * ‖u k‖ ^ 2 =
        oneAddFreqSq k ^ (m - 2 * (l : ℝ)) * (oneAddFreqSq k ^ l * ‖u k‖) ^ 2 := by
      have hrp : oneAddFreqSq k ^ (m - 2 * (l : ℝ)) * (oneAddFreqSq k ^ l) ^ 2 =
          oneAddFreqSq k ^ m := by
        rw [← pow_mul, ← Real.rpow_natCast _ (l * 2), ← Real.rpow_add (oneAddFreqSq_pos k)]
        congr 1; push_cast; ring
      calc oneAddFreqSq k ^ m * ‖u k‖ ^ 2
          = (oneAddFreqSq k ^ (m - 2 * (l : ℝ)) * (oneAddFreqSq k ^ l) ^ 2) * ‖u k‖ ^ 2 := by
            rw [hrp]
        _ = oneAddFreqSq k ^ (m - 2 * (l : ℝ)) * (oneAddFreqSq k ^ l * ‖u k‖) ^ 2 := by ring
    have hpow_le : oneAddFreqSq k ^ (m - 2 * (l : ℝ)) ≤ (oneAddFreqSq k ^ 2)⁻¹ := by
      have h2 : oneAddFreqSq k ^ (-2 : ℝ) = (oneAddFreqSq k ^ 2)⁻¹ := by
        rw [Real.rpow_neg (oneAddFreqSq_pos k).le, Real.rpow_two]
      rw [← h2]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) (by linarith)
    rw [hexp]
    calc oneAddFreqSq k ^ (m - 2 * (l : ℝ)) * (oneAddFreqSq k ^ l * ‖u k‖) ^ 2
        ≤ oneAddFreqSq k ^ (m - 2 * (l : ℝ)) * C ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (oneAddFreqSq_rpow_pos _ k).le
      _ ≤ (oneAddFreqSq k ^ 2)⁻¹ * C ^ 2 := mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      _ = C ^ 2 * (oneAddFreqSq k ^ 2)⁻¹ := mul_comm _ _

/-- Rapid-decay characterization of `MemHInfty`: `MemHInfty u` holds iff `(1 + k²) ^ l * ‖u k‖ → 0`
along `Filter.cofinite` for every `l : ℕ`. -/
theorem memHInfty_iff_rapidDecay (u : FormalSeries) :
    MemHInfty u ↔
      ∀ l : ℕ, Tendsto (fun k : Fin 2 → ℤ ↦ oneAddFreqSq k ^ l * ‖u k‖)
        Filter.cofinite (𝓝 0) := by
  constructor
  · intro hu l
    have hsum : Summable fun k : Fin 2 → ℤ ↦ (oneAddFreqSq k ^ l * ‖u k‖) ^ 2 := by
      have hm := hu (2 * (l : ℝ))
      rw [memRealSobolev_iff] at hm
      refine hm.congr fun k ↦ ?_
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (oneAddFreqSq k) (l * 2), mul_comm l 2]
      push_cast; rfl
    have ht := (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_cofinite_zero
    rw [Real.sqrt_zero] at ht
    refine ht.congr fun k ↦ ?_
    exact Real.sqrt_sq (mul_nonneg (pow_nonneg (oneAddFreqSq_pos k).le l) (norm_nonneg _))
  · intro h
    rw [memHInfty_iff_forall_bound]
    intro l
    obtain ⟨C, _, hC⟩ := exists_bound_of_tendsto_cofinite (h l)
    refine ⟨C, fun k ↦ (le_abs_self _).trans (hC k)⟩

/-- Submodule `HInfty` of rapidly decaying / infinitely differentiable formal Fourier series. -/
def HInfty : Submodule ℂ FormalSeries where
  carrier := { u | MemHInfty u }
  zero_mem' m := memRealSobolev_zero m
  add_mem' hu hv m := (hu m).add (hv m)
  smul_mem' c _ hu m := (hu m).smul c

/-- Membership in `HInfty`. -/
@[simp]
theorem mem_HInfty_iff (u : FormalSeries) : u ∈ HInfty ↔ MemHInfty u := by rfl

/-- Membership predicate for
$H^{-\infty}(\mathbb{T}^2) = \bigcup_{m \in \mathbb{R}} H^m(\mathbb{T}^2)$
(periodic distributions). -/
def MemHNegInfty (u : FormalSeries) : Prop :=
  ∃ m : ℝ, MemRealSobolev m u

/-- Definitional unfolding of `MemHNegInfty`. -/
theorem memHNegInfty_def (u : FormalSeries) : MemHNegInfty u ↔ ∃ m : ℝ, MemRealSobolev m u := by
  rfl

/-- Polynomial-growth characterization of `MemHNegInfty`. -/
theorem memHNegInfty_iff_polyGrowth (u : FormalSeries) :
    MemHNegInfty u ↔
      ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ C * oneAddFreqSq k ^ l := by
  constructor
  · rintro ⟨m, hu⟩
    rw [memRealSobolev_iff] at hu
    let B : ℝ := ∑' j : Fin 2 → ℤ, oneAddFreqSq j ^ m * ‖u j‖ ^ 2
    have hB0 : 0 ≤ B := tsum_nonneg fun j ↦ mul_nonneg (oneAddFreqSq_rpow_pos m j).le (sq_nonneg _)
    let l : ℕ := Nat.ceil (max (-m / 2) 0)
    have hl : -m ≤ 2 * (l : ℝ) := by
      have hle := (le_max_left (-m / 2) 0).trans (Nat.le_ceil (max (-m / 2) 0))
      linarith
    refine ⟨l, Real.sqrt B, Real.sqrt_nonneg _, fun k ↦ ?_⟩
    have hk_le : oneAddFreqSq k ^ m * ‖u k‖ ^ 2 ≤ B :=
      hu.le_tsum k fun j _ ↦ mul_nonneg (oneAddFreqSq_rpow_pos m j).le (sq_nonneg _)
    have hmul : ‖u k‖ ^ 2 ≤ B * oneAddFreqSq k ^ (-m) := by
      have hpos := oneAddFreqSq_rpow_pos (-m) k
      have hinv : oneAddFreqSq k ^ (-m) * oneAddFreqSq k ^ m = 1 := by
        rw [← Real.rpow_add (oneAddFreqSq_pos k), neg_add_cancel, Real.rpow_zero]
      calc ‖u k‖ ^ 2 = (oneAddFreqSq k ^ (-m) * oneAddFreqSq k ^ m) * ‖u k‖ ^ 2 := by
            rw [hinv, one_mul]
        _ = oneAddFreqSq k ^ (-m) * (oneAddFreqSq k ^ m * ‖u k‖ ^ 2) := by ring
        _ ≤ oneAddFreqSq k ^ (-m) * B := mul_le_mul_of_nonneg_left hk_le hpos.le
        _ = B * oneAddFreqSq k ^ (-m) := mul_comm _ _
    have hpow : oneAddFreqSq k ^ (-m) ≤ (oneAddFreqSq k ^ l) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast _ (l * 2)]
      refine Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) ?_
      push_cast; linarith
    have hsq : ‖u k‖ ^ 2 ≤ (Real.sqrt B * oneAddFreqSq k ^ l) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB0]
      exact hmul.trans (mul_le_mul_of_nonneg_left hpow hB0)
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg B) (pow_nonneg (oneAddFreqSq_pos k).le l)) hsq
  · rintro ⟨l, C, hC0, hC⟩
    refine ⟨-(2 * (l : ℝ) + 2), ?_⟩
    rw [memRealSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (oneAddFreqSq_rpow_pos _ k).le (sq_nonneg _))
      (fun k ↦ ?_) (summable_inv_oneAddFreqSq_sq.mul_left (C ^ 2))
    have hnorm : ‖u k‖ ^ 2 ≤ C ^ 2 * (oneAddFreqSq k ^ l) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
    have hexp : oneAddFreqSq k ^ (-(2 * (l : ℝ) + 2)) * (oneAddFreqSq k ^ l) ^ 2 =
        (oneAddFreqSq k ^ 2)⁻¹ := by
      rw [← pow_mul, ← Real.rpow_natCast _ (l * 2), ← Real.rpow_add (oneAddFreqSq_pos k)]
      have harg : -(2 * (l : ℝ) + 2) + ((l * 2 : ℕ) : ℝ) = -2 := by push_cast; ring
      rw [harg, Real.rpow_neg (oneAddFreqSq_pos k).le, Real.rpow_two]
    calc oneAddFreqSq k ^ (-(2 * (l : ℝ) + 2)) * ‖u k‖ ^ 2
        ≤ oneAddFreqSq k ^ (-(2 * (l : ℝ) + 2)) * (C ^ 2 * (oneAddFreqSq k ^ l) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (oneAddFreqSq_rpow_pos _ k).le
      _ = C ^ 2 * (oneAddFreqSq k ^ (-(2 * (l : ℝ) + 2)) * (oneAddFreqSq k ^ l) ^ 2) := by ring
      _ = C ^ 2 * (oneAddFreqSq k ^ 2)⁻¹ := by rw [hexp]

/-- Submodule `HNegInfty` of periodic distributions on $\mathbb{T}^2$. -/
def HNegInfty : Submodule ℂ FormalSeries where
  carrier := { u | MemHNegInfty u }
  zero_mem' := ⟨0, memRealSobolev_zero 0⟩
  add_mem' := by
    rintro u v ⟨m₁, hu⟩ ⟨m₂, hv⟩
    exact ⟨min m₁ m₂, (hu.of_le (min_le_left _ _)).add (hv.of_le (min_le_right _ _))⟩
  smul_mem' := by
    rintro c u ⟨m, hu⟩
    exact ⟨m, hu.smul c⟩

/-- Membership in `HNegInfty`. -/
@[simp]
theorem mem_HNegInfty_iff (u : FormalSeries) : u ∈ HNegInfty ↔ MemHNegInfty u := by rfl

/-- The Fourier duality pairing between `HNegInfty` and `HInfty` is unconditionally summable. -/
theorem summable_pairing_of_memHNegInfty {u v : FormalSeries}
    (hu : MemHNegInfty u) (hv : MemHInfty v) :
    Summable fun k : Fin 2 → ℤ ↦ u k * star (v k) := by
  rcases hu with ⟨m, hm⟩
  exact RealSobolev.summable_seriesPair m ⟨u, hm⟩ ⟨v, hv (-m)⟩

/-! #### Example 2: Analytic Function Space $E_0$ and Dual $E_0^*$ -/

/-- Membership predicate for the space $E_0$ of periodic functions with exponentially decaying
Fourier coefficients. -/
def MemAnalyticSpace (u : FormalSeries) : Prop :=
  ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
    Summable fun k : Fin 2 → ℤ ↦ Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖u k‖

/-- Definitional unfolding of `MemAnalyticSpace`. -/
theorem memAnalyticSpace_def (u : FormalSeries) :
    MemAnalyticSpace u ↔ ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      Summable fun k : Fin 2 → ℤ ↦ Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖u k‖ := by
  rfl

/-- Membership predicate for the dual space $E_0^*$ of series growing slower than every exponential
$e^{|k_1|\delta_1 + |k_2|\delta_2}$. -/
def MemAnalyticDual (u : FormalSeries) : Prop :=
  ∀ δ₁ > (0 : ℝ), ∀ δ₂ > (0 : ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
      ‖u k‖ ≤ C * Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂)

/-- Definitional unfolding of `MemAnalyticDual`. -/
theorem memAnalyticDual_def (u : FormalSeries) :
    MemAnalyticDual u ↔ ∀ δ₁ > (0 : ℝ), ∀ δ₂ > (0 : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
        ‖u k‖ ≤ C * Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) := by
  rfl

/-- Submodule `AnalyticSpace` ($E_0$). -/
def AnalyticSpace : Submodule ℂ FormalSeries where
  carrier := { u | MemAnalyticSpace u }
  zero_mem' := ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩
  add_mem' := by
    rintro u v ⟨δ₁, hδ₁, δ₂, hδ₂, hu⟩ ⟨ε₁, hε₁, ε₂, hε₂, hv⟩
    refine ⟨min δ₁ ε₁, lt_min hδ₁ hε₁, min δ₂ ε₂, lt_min hδ₂ hε₂, ?_⟩
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hu.add hv)
    have hexp1 : |(k 0 : ℝ)| * min δ₁ ε₁ + |(k 1 : ℝ)| * min δ₂ ε₂ ≤
        |(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
    have hexp2 : |(k 0 : ℝ)| * min δ₁ ε₁ + |(k 1 : ℝ)| * min δ₂ ε₂ ≤
        |(k 0 : ℝ)| * ε₁ + |(k 1 : ℝ)| * ε₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
    have htri : ‖u k + v k‖ ≤ ‖u k‖ + ‖v k‖ := norm_add_le _ _
    have hle1 : Real.exp (|(k 0 : ℝ)| * min δ₁ ε₁ + |(k 1 : ℝ)| * min δ₂ ε₂) * ‖u k‖ ≤
        Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖u k‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp1) (norm_nonneg _)
    have hle2 : Real.exp (|(k 0 : ℝ)| * min δ₁ ε₁ + |(k 1 : ℝ)| * min δ₂ ε₂) * ‖v k‖ ≤
        Real.exp (|(k 0 : ℝ)| * ε₁ + |(k 1 : ℝ)| * ε₂) * ‖v k‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp2) (norm_nonneg _)
    calc Real.exp (|(k 0 : ℝ)| * min δ₁ ε₁ + |(k 1 : ℝ)| * min δ₂ ε₂) * ‖(u + v) k‖
        ≤ Real.exp (|(k 0 : ℝ)| * min δ₁ ε₁ + |(k 1 : ℝ)| * min δ₂ ε₂) * (‖u k‖ + ‖v k‖) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_add]; exact add_le_add hle1 hle2
  smul_mem' := by
    rintro c u ⟨δ₁, hδ₁, δ₂, hδ₂, hu⟩
    refine ⟨δ₁, hδ₁, δ₂, hδ₂, (hu.mul_left ‖c‖).congr fun k ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    ring

/-- Submodule `AnalyticDual` ($E_0^*$). -/
def AnalyticDual : Submodule ℂ FormalSeries where
  carrier := { u | MemAnalyticDual u }
  zero_mem' _ _ _ _ := ⟨0, le_rfl, fun _ ↦ by simp⟩
  add_mem' := by
    intro u v hu hv δ₁ hδ₁ δ₂ hδ₂
    obtain ⟨C₁, hC₁, h₁⟩ := hu δ₁ hδ₁ δ₂ hδ₂
    obtain ⟨C₂, hC₂, h₂⟩ := hv δ₁ hδ₁ δ₂ hδ₂
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ ?_⟩
    calc ‖(u + v) k‖ ≤ ‖u k‖ + ‖v k‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp _ + C₂ * Real.exp _ := add_le_add (h₁ k) (h₂ k)
      _ = (C₁ + C₂) * Real.exp _ := by ring
  smul_mem' := by
    intro c u hu δ₁ hδ₁ δ₂ hδ₂
    obtain ⟨C, hC, h⟩ := hu δ₁ hδ₁ δ₂ hδ₂
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun k ↦ ?_⟩
    calc ‖(c • u) k‖ = ‖c‖ * ‖u k‖ := norm_mul _ _
      _ ≤ ‖c‖ * (C * Real.exp _) := mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)
      _ = (‖c‖ * C) * Real.exp _ := by ring

/-- Membership in `AnalyticSpace`. -/
@[simp]
theorem mem_AnalyticSpace_iff (u : FormalSeries) : u ∈ AnalyticSpace ↔ MemAnalyticSpace u := by
  rfl

/-- Membership in `AnalyticDual`. -/
@[simp]
theorem mem_AnalyticDual_iff (u : FormalSeries) : u ∈ AnalyticDual ↔ MemAnalyticDual u := by rfl

/-- Every element of $E_0$ belongs to $H^\infty$. -/
theorem MemAnalyticSpace.memHInfty {u : FormalSeries} (hu : MemAnalyticSpace u) :
    MemHInfty u := by
  rw [memHInfty_iff_rapidDecay]
  rcases hu with ⟨δ₁, hδ₁, δ₂, hδ₂, hsum⟩
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  intro l
  let K : ℝ := 2 ^ l * (1 + (δ⁻¹) ^ (2 * l) * ((2 * l).factorial : ℝ))
  have hK : 0 ≤ K := by positivity
  have hle : ∀ k : Fin 2 → ℤ,
      oneAddFreqSq k ^ l * ‖u k‖ ≤
        K * (Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖u k‖) := by
    intro k
    let t : ℝ := |(k 0 : ℝ)| * δ + |(k 1 : ℝ)| * δ
    have ht0 : 0 ≤ t := by positivity
    have hf : oneAddFreqSq k ≤ 1 + (t / δ) ^ 2 := by
      have ha : |(k 0 : ℝ)| + |(k 1 : ℝ)| = t / δ := by
        dsimp only [t]; field_simp [hδ.ne']
      have hsq : (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 ≤ (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ 2 := by
        rw [← sq_abs (k 0 : ℝ), ← sq_abs (k 1 : ℝ)]
        nlinarith [abs_nonneg (k 0 : ℝ), abs_nonneg (k 1 : ℝ)]
      rw [oneAddFreqSq_def, freqSq_def, ← ha]
      linarith
    have hpow_le : (1 + (t / δ) ^ 2) ^ l ≤ 2 ^ l * (1 + (t / δ) ^ (2 * l)) := by
      rcases le_or_gt ((t / δ) ^ 2) 1 with hx | hx
      · have h1 : (1 + (t / δ) ^ 2) ^ l ≤ (2 : ℝ) ^ l :=
          pow_le_pow_left₀ (by positivity) (by linarith) l
        have h2 : (2 : ℝ) ^ l ≤ 2 ^ l * (1 + (t / δ) ^ (2 * l)) :=
          le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg (div_nonneg ht0 hδ.le) (2 * l)])
        exact h1.trans h2
      · have h1 : (1 + (t / δ) ^ 2) ^ l ≤ (2 * (t / δ) ^ 2) ^ l :=
          pow_le_pow_left₀ (by positivity) (by linarith) l
        rw [mul_pow, ← pow_mul] at h1
        have h2 : 2 ^ l * (t / δ) ^ (2 * l) ≤ 2 ^ l * (1 + (t / δ) ^ (2 * l)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h1.trans h2
    have hexp_t : (1 + (t / δ) ^ (2 * l)) ≤
        (1 + (δ⁻¹) ^ (2 * l) * ((2 * l).factorial : ℝ)) * Real.exp t := by
      have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht0
      have h2 : t ^ (2 * l) ≤ ((2 * l).factorial : ℝ) * Real.exp t := by
        have hfac : (0 : ℝ) < ((2 * l).factorial : ℝ) := by positivity
        exact (div_le_iff₀' hfac).1 (Real.pow_div_factorial_le_exp t ht0 (2 * l))
      have h3 : (t / δ) ^ (2 * l) = (δ⁻¹) ^ (2 * l) * t ^ (2 * l) := by
        rw [div_eq_mul_inv, mul_pow, mul_comm]
      rw [h3]
      have h4 : (δ⁻¹) ^ (2 * l) * t ^ (2 * l) ≤
          (δ⁻¹) ^ (2 * l) * (((2 * l).factorial : ℝ) * Real.exp t) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [add_le_add h1 h4]
    have hmono : Real.exp t ≤ Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) :=
      Real.exp_le_exp.2 (add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)))
    have hfreq : oneAddFreqSq k ^ l ≤ K * Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) :=
      calc oneAddFreqSq k ^ l ≤ (1 + (t / δ) ^ 2) ^ l :=
            pow_le_pow_left₀ (oneAddFreqSq_pos k).le hf l
        _ ≤ 2 ^ l * (1 + (t / δ) ^ (2 * l)) := hpow_le
        _ ≤ 2 ^ l * ((1 + (δ⁻¹) ^ (2 * l) * ((2 * l).factorial : ℝ)) * Real.exp t) :=
            mul_le_mul_of_nonneg_left hexp_t (by positivity)
        _ = K * Real.exp t := by dsimp only [K]; ring
        _ ≤ K * Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) :=
            mul_le_mul_of_nonneg_left hmono hK
    calc oneAddFreqSq k ^ l * ‖u k‖
        ≤ (K * Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂)) * ‖u k‖ :=
          mul_le_mul_of_nonneg_right hfreq (norm_nonneg _)
      _ = K * (Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖u k‖) := by ring
  have hzero : Tendsto (fun k : Fin 2 → ℤ ↦
      K * (Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖u k‖)) Filter.cofinite (𝓝 0) :=
    (hsum.mul_left K).tendsto_cofinite_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun k ↦ mul_nonneg (pow_nonneg (oneAddFreqSq_pos k).le l) (norm_nonneg _)) hle

/-- The duality pairing `u k * star (v k)` between $E_0^*$ and $E_0$ is unconditionally summable. -/
theorem summable_pairing_of_memAnalyticDual {u v : FormalSeries}
    (hu : MemAnalyticDual u) (hv : MemAnalyticSpace v) :
    Summable fun k : Fin 2 → ℤ ↦ u k * star (v k) := by
  rcases hv with ⟨δ₁, hδ₁, δ₂, hδ₂, hvsum⟩
  obtain ⟨C, hC0, hC⟩ := hu δ₁ hδ₁ δ₂ hδ₂
  refine Summable.of_norm_bounded (hvsum.mul_left C) fun k ↦ ?_
  rw [norm_mul, Complex.star_def, Complex.norm_conj]
  calc ‖u k‖ * ‖v k‖
      ≤ (C * Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂)) * ‖v k‖ :=
        mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
    _ = C * (Real.exp (|(k 0 : ℝ)| * δ₁ + |(k 1 : ℝ)| * δ₂) * ‖v k‖) := by ring

/-! #### Example 3: Anisotropic Factorial Space $l_1(|k_1|!)$ and Dual $l_1^*(|k_1|!)$ -/

/-- Membership predicate for $l_1(|k_1|!)$: summability of `|k₀|! * ‖u k‖`. -/
def MemFactorialL1 (u : FormalSeries) : Prop :=
  Summable fun k : Fin 2 → ℤ ↦ ((k 0).natAbs.factorial : ℝ) * ‖u k‖

/-- Definitional unfolding of `MemFactorialL1`. -/
theorem memFactorialL1_def (u : FormalSeries) :
    MemFactorialL1 u ↔ Summable fun k : Fin 2 → ℤ ↦ ((k 0).natAbs.factorial : ℝ) * ‖u k‖ := by
  rfl

/-- Membership predicate for the dual space $l_1^*(|k_1|!)$ of sequences with
`‖u k‖ ≤ C * |k₀|!`. -/
def MemFactorialDual (u : FormalSeries) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ C * ((k 0).natAbs.factorial : ℝ)

/-- Definitional unfolding of `MemFactorialDual`. -/
theorem memFactorialDual_def (u : FormalSeries) :
    MemFactorialDual u ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
      ‖u k‖ ≤ C * ((k 0).natAbs.factorial : ℝ) := by rfl

/-- Submodule `FactorialL1` ($l_1(|k_1|!)$). -/
def FactorialL1 : Submodule ℂ FormalSeries where
  carrier := { u | MemFactorialL1 u }
  zero_mem' := by simp [MemFactorialL1]
  add_mem' := by
    intro u v hu hv
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hu.add hv)
    have htri : ‖(u + v) k‖ ≤ ‖u k‖ + ‖v k‖ := norm_add_le _ _
    calc ((k 0).natAbs.factorial : ℝ) * ‖(u + v) k‖
        ≤ ((k 0).natAbs.factorial : ℝ) * (‖u k‖ + ‖v k‖) :=
          mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)
      _ = ((k 0).natAbs.factorial : ℝ) * ‖u k‖ + ((k 0).natAbs.factorial : ℝ) * ‖v k‖ := by ring
  smul_mem' := by
    intro c u hu
    refine (hu.mul_left ‖c‖).congr fun k ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring

/-- Submodule `FactorialDual` ($l_1^*(|k_1|!)$). -/
def FactorialDual : Submodule ℂ FormalSeries where
  carrier := { u | MemFactorialDual u }
  zero_mem' := ⟨0, le_rfl, fun _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun k ↦ ?_⟩
    calc ‖(u + v) k‖ ≤ ‖u k‖ + ‖v k‖ := norm_add_le _ _
      _ ≤ C₁ * ((k 0).natAbs.factorial : ℝ) + C₂ * ((k 0).natAbs.factorial : ℝ) :=
        add_le_add (h₁ k) (h₂ k)
      _ = (C₁ + C₂) * ((k 0).natAbs.factorial : ℝ) := by ring
  smul_mem' := by
    rintro c u ⟨C, hC, h⟩
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun k ↦ ?_⟩
    calc ‖(c • u) k‖ = ‖c‖ * ‖u k‖ := norm_mul _ _
      _ ≤ ‖c‖ * (C * ((k 0).natAbs.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)
      _ = (‖c‖ * C) * ((k 0).natAbs.factorial : ℝ) := by ring

/-- Membership in `FactorialL1`. -/
@[simp]
theorem mem_FactorialL1_iff (u : FormalSeries) : u ∈ FactorialL1 ↔ MemFactorialL1 u := by rfl

/-- Membership in `FactorialDual`. -/
@[simp]
theorem mem_FactorialDual_iff (u : FormalSeries) : u ∈ FactorialDual ↔ MemFactorialDual u := by
  rfl

/-- Every element of $l_1(|k_1|!)$ belongs to $H^0(\mathbb{T}^2)$. -/
theorem MemFactorialL1.memRealSobolev_zero {u : FormalSeries} (hu : MemFactorialL1 u) :
    MemRealSobolev 0 u := by
  have hl1 : Summable fun k : Fin 2 → ℤ ↦ ‖u k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hu
    have hfac : (1 : ℝ) ≤ ((k 0).natAbs.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k 0).natAbs
    exact le_mul_of_one_le_left (norm_nonneg _) hfac
  have hl2 : Summable fun k : Fin 2 → ℤ ↦ ‖u k‖ ^ 2 := by
    have hB : ∀ k, ‖u k‖ ≤ ∑' j : Fin 2 → ℤ, ‖u j‖ := fun k ↦ hl1.le_tsum k fun _ _ ↦ norm_nonneg _
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hl1.mul_left (∑' j : Fin 2 → ℤ, ‖u j‖))
    rw [sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)
  rw [memRealSobolev_iff]
  exact hl2.congr fun k ↦ by rw [Real.rpow_zero, one_mul]

/-- The duality pairing `u k * star (v k)` between $l_1^*(|k_1|!)$ and $l_1(|k_1|!)$ is
unconditionally summable. -/
theorem summable_pairing_of_memFactorialDual {u v : FormalSeries}
    (hu : MemFactorialDual u) (hv : MemFactorialL1 v) :
    Summable fun k : Fin 2 → ℤ ↦ u k * star (v k) := by
  rcases hu with ⟨C, _, hC⟩
  refine Summable.of_norm_bounded (hv.mul_left C) fun k ↦ ?_
  rw [norm_mul, Complex.star_def, Complex.norm_conj]
  calc ‖u k‖ * ‖v k‖
      ≤ (C * ((k 0).natAbs.factorial : ℝ)) * ‖v k‖ :=
        mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
    _ = C * (((k 0).natAbs.factorial : ℝ) * ‖v k‖) := by ring

end FunctionSpaces

/-! ### 5. Duality Embedding and Barrelled Representation -/

section DualityRepresentation

/-- Linear map sending a continuous linear functional `φ : StrongDual ℂ E` to the formal Fourier
series `k ↦ φ (e k)`. -/
def dualToFormalSeries {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E]
    (e : (Fin 2 → ℤ) → E) : StrongDual ℂ E →ₗ[ℂ] FormalSeries where
  toFun φ k := φ (e k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `dualToFormalSeries`. -/
@[simp]
theorem dualToFormalSeries_apply {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E]
    (e : (Fin 2 → ℤ) → E) (φ : StrongDual ℂ E) (k : Fin 2 → ℤ) :
    dualToFormalSeries e φ k = φ (e k) := by rfl

/-- Uniqueness of Fourier expansion coefficients with respect to a spherical basis in a space
continuously linearly mapped into `H^0`. -/
theorem prop1_coeff_unique {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E]
    (ι : E →L[ℂ] RealSobolev 0) (e : (Fin 2 → ℤ) → E)
    (he : ∀ k, ι (e k) = RealSobolev.monomial 0 k) {v : E} {c : FormalSeries}
    (hc : Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, c k • e k) atTop (𝓝 v)) :
    c = (ι v).coeff := by
  ext j
  have hcoeff : Tendsto (fun N : ℕ ↦
      (RealSobolev.coeffCLM 0 j) (ι (∑ k ∈ sphereBall N, c k • e k)))
      atTop (𝓝 ((ι v).coeff j)) := by
    have ht := ((RealSobolev.coeffCLM 0 j).continuous.tendsto (ι v)).comp
      ((ι.continuous.tendsto v).comp hc)
    rw [RealSobolev.coeffCLM_apply] at ht
    exact ht
  have hev : ∀ᶠ N in atTop,
      (RealSobolev.coeffCLM 0 j) (ι (∑ k ∈ sphereBall N, c k • e k)) = c j := by
    refine Filter.eventually_atTop.2 ⟨(j 0).natAbs ^ 2 + (j 1).natAbs ^ 2, fun N hN ↦ ?_⟩
    rw [map_sum, map_sum]
    rw [Finset.sum_eq_single j]
    · simp only [map_smul, RealSobolev.coeffCLM_apply, smul_eq_mul, he,
        RealSobolev.coeff_monomial, Pi.single_eq_same, mul_one]
    · intro k _ hkj
      simp only [map_smul, RealSobolev.coeffCLM_apply, smul_eq_mul, he,
        RealSobolev.coeff_monomial, Pi.single_eq_of_ne hkj.symm, mul_zero]
    · intro hj; exact absurd ((mem_sphereBall N j).2 hN) hj
  exact (tendsto_nhds_unique (hcoeff.congr' hev) tendsto_const_nhds).symm

/-- Topological dual embedding for a topological vector space continuously embedded in `H^0` with a
spherical Fourier basis: the coefficient map `v ↦ (ι v).coeff` is injective, `φ ↦ (k ↦ φ (e k))`
is injective, Fourier expansions have unique coefficients, and `φ v` (and `star (φ v)`) are
recovered as spherical limits of the Fourier pairing. -/
theorem prop1_dual_embedding {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E]
    (ι : E →L[ℂ] RealSobolev 0) (hι : Function.Injective ι)
    (e : (Fin 2 → ℤ) → E) (he : ∀ k, ι (e k) = RealSobolev.monomial 0 k)
    (hbasis : ∀ v : E,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, (ι v).coeff k • e k) atTop (𝓝 v)) :
    Function.Injective (fun v : E ↦ (ι v).coeff) ∧
      Function.Injective (dualToFormalSeries e) ∧
      (∀ (v : E) (c : FormalSeries),
        Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, c k • e k) atTop (𝓝 v) →
        c = (ι v).coeff) ∧
      (∀ φ : StrongDual ℂ E, ∀ v : E,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, φ (e k) * (ι v).coeff k)
          atTop (𝓝 (φ v))) ∧
      (∀ φ : StrongDual ℂ E, ∀ v : E,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, star (φ (e k)) * star ((ι v).coeff k))
          atTop (𝓝 (star (φ v)))) := by
  have hcoeff_inj : Function.Injective (fun v : E ↦ (ι v).coeff) := by
    intro v₁ v₂ hv
    exact hι (RealSobolev.ext hv)
  have huniq : ∀ (v : E) (c : FormalSeries),
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, c k • e k) atTop (𝓝 v) →
      c = (ι v).coeff :=
    fun v c hc ↦ prop1_coeff_unique ι e he hc
  have hlim : ∀ φ : StrongDual ℂ E, ∀ v : E,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, φ (e k) * (ι v).coeff k)
        atTop (𝓝 (φ v)) := by
    intro φ v
    have h1 := (φ.continuous.tendsto v).comp (hbasis v)
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hinj : Function.Injective (dualToFormalSeries e) := by
    intro φ₁ φ₂ hφ
    ext v
    have hseq : (fun N : ℕ ↦ ∑ k ∈ sphereBall N, φ₁ (e k) * (ι v).coeff k) =
        fun N : ℕ ↦ ∑ k ∈ sphereBall N, φ₂ (e k) * (ι v).coeff k := by
      funext N
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : φ₁ (e k) = φ₂ (e k) := congrFun hφ k
      rw [hk]
    have h2 := hlim φ₂ v
    rw [← hseq] at h2
    exact tendsto_nhds_unique (hlim φ₁ v) h2
  have hconj : ∀ φ : StrongDual ℂ E, ∀ v : E,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, star (φ (e k)) * star ((ι v).coeff k))
        atTop (𝓝 (star (φ v))) := by
    intro φ v
    have h1 := (Complex.continuous_conj.tendsto (φ v)).comp (hlim φ v)
    refine h1.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.star_def, map_sum, map_mul]
  exact ⟨hcoeff_inj, hinj, huniq, hlim, hconj⟩

/-- Banach–Steinhaus surjectivity for barrelled spaces: every formal Fourier series whose spherical
pairing converges pointwise on `E` defines a continuous linear functional `φ : StrongDual ℂ E`
with `φ (e k) = u k`. -/
theorem prop1_barreled_surjective {E : Type*} [UniformSpace E] [AddCommGroup E] [Module ℂ E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [BarrelledSpace ℂ E]
    (ι : E →L[ℂ] RealSobolev 0) (e : (Fin 2 → ℤ) → E)
    (he : ∀ k, ι (e k) = RealSobolev.monomial 0 k)
    (u : FormalSeries)
    (hu : ∀ v : E, ∃ L : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * (ι v).coeff k) atTop (𝓝 L)) :
    ∃ φ : StrongDual ℂ E, (∀ k, φ (e k) = u k) ∧
      ∀ v : E, Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * (ι v).coeff k) atTop (𝓝 (φ v)) := by
  let T : ℕ → StrongDual ℂ E :=
    fun N ↦ ∑ k ∈ sphereBall N, u k • ((RealSobolev.coeffCLM 0 k).comp ι)
  let f : E → ℂ := fun v ↦ (hu v).choose
  have hf_pt : ∀ v : E, Tendsto (fun N ↦ T N v) atTop (𝓝 (f v)) := fun v ↦ by
    have hlim := (hu v).choose_spec
    refine hlim.congr fun N ↦ ?_
    simp only [T, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      RealSobolev.coeffCLM_apply, smul_eq_mul]
  have hf : Tendsto (fun N x ↦ T N x) atTop (𝓝 f) := tendsto_pi_nhds.2 hf_pt
  let φ : StrongDual ℂ E := continuousLinearMapOfTendsto T hf
  have hφ_lim : ∀ v : E,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * (ι v).coeff k) atTop (𝓝 (φ v)) :=
    fun v ↦ (hu v).choose_spec
  refine ⟨φ, fun k ↦ ?_, hφ_lim⟩
  have hev : ∀ᶠ N in atTop, ∑ j ∈ sphereBall N, u j * (ι (e k)).coeff j = u k := by
    refine Filter.eventually_atTop.2 ⟨(k 0).natAbs ^ 2 + (k 1).natAbs ^ 2, fun N hN ↦ ?_⟩
    rw [he k, Finset.sum_eq_single k]
    · simp [RealSobolev.coeff_monomial, Pi.single_eq_same]
    · intro j _ hjk
      simp [RealSobolev.coeff_monomial, Pi.single_eq_of_ne hjk]
    · intro hk_mem
      exact absurd ((mem_sphereBall N k).2 hN) hk_mem
  exact tendsto_nhds_unique (hφ_lim (e k)) (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Conjugate-pairing form of Banach–Steinhaus surjectivity for barrelled spaces, directly
matching the sesquilinear pairing `∑_{k² ≤ N} u_k \overline{v_k}`. -/
theorem prop1_barreled_surjective_conj {E : Type*} [UniformSpace E] [AddCommGroup E] [Module ℂ E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [BarrelledSpace ℂ E]
    (ι : E →L[ℂ] RealSobolev 0) (e : (Fin 2 → ℤ) → E)
    (he : ∀ k, ι (e k) = RealSobolev.monomial 0 k)
    (u : FormalSeries)
    (hu : ∀ v : E, ∃ L : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * star ((ι v).coeff k)) atTop (𝓝 L)) :
    ∃ φ : StrongDual ℂ E, (∀ k, star (φ (e k)) = u k) ∧
      ∀ v : E, Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * star ((ι v).coeff k))
        atTop (𝓝 (star (φ v))) := by
  have hu' : ∀ v : E, ∃ L : ℂ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, star (u k) * (ι v).coeff k) atTop (𝓝 L) := by
    intro v
    rcases hu v with ⟨L, hL⟩
    refine ⟨star L, ((Complex.continuous_conj.tendsto L).comp hL).congr fun N ↦ ?_⟩
    simp only [Function.comp_apply, Complex.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  obtain ⟨φ, hφk, hφlim⟩ := prop1_barreled_surjective ι e he (fun k ↦ star (u k)) hu'
  refine ⟨φ, fun k ↦ by rw [hφk k, star_star], fun v ↦ ?_⟩
  have hc := (Complex.continuous_conj.tendsto (φ v)).comp (hφlim v)
  refine hc.congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj]

/-- Concrete instantiation of the dual embedding and barrelled surjectivity on `RealSobolev 0`,
together with an explicit nontrivial dual witness. -/
theorem prop1_witness_realSobolev_zero :
    let e : (Fin 2 → ℤ) → RealSobolev 0 := RealSobolev.monomial 0
    Function.Injective (dualToFormalSeries e) ∧
      (∀ u : FormalSeries,
        (∀ v : RealSobolev 0, ∃ L : ℂ,
          Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * v.coeff k) atTop (𝓝 L)) →
        ∃ φ : StrongDual ℂ (RealSobolev 0), (∀ k, φ (e k) = u k) ∧
          ∀ v : RealSobolev 0,
            Tendsto (fun N : ℕ ↦ ∑ k ∈ sphereBall N, u k * v.coeff k) atTop (𝓝 (φ v))) ∧
      (∃ φ : StrongDual ℂ (RealSobolev 0), φ (e 0) = 1) := by
  let ι : RealSobolev 0 →L[ℂ] RealSobolev 0 := ContinuousLinearMap.id ℂ (RealSobolev 0)
  let e : (Fin 2 → ℤ) → RealSobolev 0 := RealSobolev.monomial 0
  have hemb := prop1_dual_embedding ι Function.injective_id e (fun _ ↦ rfl)
    (fun v ↦ RealSobolev.tendsto_sphereBall_sum 0 v)
  refine ⟨hemb.2.1, fun u hu ↦ prop1_barreled_surjective ι e (fun _ ↦ rfl) u hu, ?_⟩
  refine ⟨RealSobolev.coeffCLM 0 0, ?_⟩
  simp only [RealSobolev.coeffCLM_apply, RealSobolev.coeff_monomial, Pi.single_eq_same]

end DualityRepresentation

end Papers.arxiv_2407_01632

end
