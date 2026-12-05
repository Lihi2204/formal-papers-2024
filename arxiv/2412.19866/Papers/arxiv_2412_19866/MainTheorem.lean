module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Asymptotic expansions for the
   reciprocal Hardy-Littlewood logarithmic integrals", arXiv:2412.19866,
   https://arxiv.org/abs/2412.19866. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import PaperLib.Analysis.Asymptotics.AsymptoticExpansion
public import PaperLib.NumberTheory.Prime.HardyLittlewood.KTupleConjecture
public import Papers.arxiv_2412_19866.Integrals
public import Papers.arxiv_2412_19866.Sequence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Main Asymptotic Expansions for Reciprocal Hardy–Littlewood Logarithmic Integrals

This module formalizes **Theorem 2.7** (`main_result`, `main.tex:314-347`) and the Section 1
asymptotic-expansion transfer principle (`main.tex:162-172`) of Glenn Bruda,
*"Asymptotic expansions for the reciprocal Hardy-Littlewood logarithmic integrals"*
(`arXiv:2412.19866`):

- `reciprocalLogScale k n x`: the Poincaré asymptotic sequence
  $((\log x)^k / x) \cdot (\log x)^{-n}$ (`isAsymptoticSeq_reciprocalLogScale`).
- `reciprocalCoeff k n`: the coefficients $1, -k, -a_1^{(k)}, -a_2^{(k)}, \dots$, agreeing with
  $1, -1, -\mathcal{I}_2, -\mathcal{I}_3, \dots$ at $k = 1$ (`reciprocalCoeff_one_add_two`).
- `hasAsymptoticExpansion_inv_of_cauchy_prod`: general transfer of a formal power series
  inverse identity to a reciprocal Poincaré asymptotic expansion.
- **Theorem 2.7** (`main_result`, `main.tex:314-347`), proved in three complementary forms:
  1. `inv_liFinitePart_hasAsymptoticExpansion` for the Hadamard finite-part integral
     `liFinitePart k` (all $k \ge 1$);
  2. `inv_logIntegral_hasAsymptoticExpansion` for the literal Cauchy principal value
     `logIntegral` ($k = 1$);
  3. `inv_offsetLogIntegral_hasAsymptoticExpansion` for the offset Hardy–Littlewood integral
     $\int_c^x (\log t)^{-k}\,dt$ (`offsetLogIntegral k c`, all $k \ge 1, c > 1$, including
     $c = 2$ as in Conjecture 1.3).
- Leading-term equivalences `liFinitePart_isEquivalent`, `logIntegral_isEquivalent`, and
  `offsetLogIntegral_isEquivalent` ($\int_c^x (\log t)^{-k}\,dt \sim x / (\log x)^k$).
- Section 1 transfer lemmas (`hasAsymptoticExpansion_inv_of_sub_isBigO_all` and
  `hasAsymptoticExpansion_inv_of_sub_isBigO_exp_sqrt`, `main.tex:162-172`), showing that any
  function differing from `logIntegral` by $O(x / (\log x)^M)$ for every $M$ (in particular by
  de la Vallée Poussin's $O(x e^{-a\sqrt{\log x}})$) shares Panaitopol's reciprocal expansion.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology Asymptotics

namespace Papers.arxiv_2412_19866

/-! ### Asymptotic Scale and Coefficients for Theorem 2.7 -/

/-- The asymptotic scale $\varphi_n^{(k)}(x) = \frac{(\log x)^k}{x} (\log x)^{-n}$ for Theorem 2.7
(`main.tex:317`) and Section 1 (`main.tex:162` at `k = 1`). -/
noncomputable def reciprocalLogScale (k n : ℕ) (x : ℝ) : ℝ :=
  ((Real.log x) ^ k / x) * (Real.log x)⁻¹ ^ n

/-- Pointwise evaluation of `reciprocalLogScale`. -/
theorem reciprocalLogScale_apply (k n : ℕ) (x : ℝ) :
    reciprocalLogScale k n x = ((Real.log x) ^ k / x) * (Real.log x)⁻¹ ^ n := by
  rfl

/-- The coefficients of the reciprocal asymptotic expansion in Theorem 2.7 (`main.tex:317`):
`c 0 = 1`, `c 1 = -k`, and `c (m + 2) = -a_{m+1}^(k)`. -/
def reciprocalCoeff (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -(k : ℝ)
  | m + 2 => -(seqA k (m + 1) : ℝ)

@[simp]
theorem reciprocalCoeff_zero (k : ℕ) : reciprocalCoeff k 0 = 1 := by rfl

@[simp]
theorem reciprocalCoeff_one (k : ℕ) : reciprocalCoeff k 1 = -(k : ℝ) := by rfl

@[simp]
theorem reciprocalCoeff_add_two (k m : ℕ) :
    reciprocalCoeff k (m + 2) = -(seqA k (m + 1) : ℝ) := by rfl

/-- At `k = 1`, the coefficients for `n ≥ 2` are `-I_n`, matching Panaitopol's Proposition 1.2
(`main.tex:157`). -/
theorem reciprocalCoeff_one_add_two (m : ℕ) :
    reciprocalCoeff 1 (m + 2) = -(indecomposablePermCount (m + 2) : ℝ) := by
  rw [reciprocalCoeff_add_two, seqA_one_eq_indecomposablePermCount]
  norm_cast

/-- Connection between `reciprocalCoeff k n` and the formal power series `1 - genSeriesA ℝ k`. -/
theorem reciprocalCoeff_eq_coeff_one_sub_genSeriesA (k n : ℕ) :
    reciprocalCoeff k n = PowerSeries.coeff n (1 - genSeriesA ℝ k) := by
  match n with
  | 0 => simp [map_sub, PowerSeries.coeff_one]
  | 1 => simp [map_sub, PowerSeries.coeff_one]
  | m + 2 => simp [map_sub, PowerSeries.coeff_one]

/-- `reciprocalLogScale k` is a Poincaré asymptotic sequence as `x → +∞`. -/
theorem isAsymptoticSeq_reciprocalLogScale (k : ℕ) :
    Asymptotics.IsAsymptoticSeq (atTop : Filter ℝ) (reciprocalLogScale k) := by
  rw [Asymptotics.isAsymptoticSeq_iff]
  intro n
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    simp only [reciprocalLogScale, pow_succ]
    field_simp [hx0.ne', hlog.ne']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hpos : 0 < reciprocalLogScale k n x := by
      unfold reciprocalLogScale
      positivity
    exact absurd hzero hpos.ne'

/-! ### General Reciprocal Asymptotic Expansion via Formal Power Series Inversion -/

private lemma finite_sum_inv_pow_isBigO (c : ℕ → ℝ) (N : ℕ) :
    (fun u : ℝ ↦ ∑ n ∈ Finset.range N, c n * u⁻¹ ^ n) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  induction N with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using
      (Asymptotics.isBigO_zero (fun _ : ℝ ↦ (1 : ℝ)) (atTop : Filter ℝ) :
        (fun _ : ℝ ↦ (0 : ℝ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
  | succ N ih =>
    have hterm : (fun u : ℝ ↦ c N * u⁻¹ ^ N) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hpow : (fun u : ℝ ↦ u⁻¹ ^ N) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
        have h := Asymptotics.isAsymptoticSeq_inv_pow_atTop.isBigO_of_le (Nat.zero_le N)
        simpa [pow_zero] using h
      exact hpow.const_mul_left (c N)
    refine (ih.add hterm).congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    rw [Finset.sum_range_succ]

private lemma cauchy_prod_truncation_sub_one_isBigO {b c : ℕ → ℝ}
    (hcauchy : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), b i * c (N - i) = if N = 0 then 1 else 0)
    (N : ℕ) :
    (fun u : ℝ ↦ 1 - (∑ i ∈ Finset.range N, b i * u⁻¹ ^ i) *
      (∑ j ∈ Finset.range N, c j * u⁻¹ ^ j)) =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ N) := by
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero]
    exact Asymptotics.isBigO_refl _ _
  | succ M =>
    have hprod_expand : ∀ u : ℝ,
        (∑ i ∈ Finset.range (M + 1), b i * u⁻¹ ^ i) *
          (∑ j ∈ Finset.range (M + 1), c j * u⁻¹ ^ j) =
        (∑ m ∈ Finset.range (M + 1),
          (∑ i ∈ Finset.range (m + 1), b i * c (m - i)) * u⁻¹ ^ m) +
        ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p ↦ M + 1 ≤ p.fst + p.snd),
          (b p.fst * c p.snd) * u⁻¹ ^ (p.fst + p.snd) := by
      intro u
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hpart := (Finset.sum_filter_add_sum_filter_not
        (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
        (fun p : ℕ × ℕ ↦ p.fst + p.snd < M + 1)
        (fun p : ℕ × ℕ ↦ (b p.fst * u⁻¹ ^ p.fst) * (c p.snd * u⁻¹ ^ p.snd))).symm
      rw [hpart]
      have hterm_eq : ∀ p : ℕ × ℕ,
          (b p.fst * u⁻¹ ^ p.fst) * (c p.snd * u⁻¹ ^ p.snd) =
          (b p.fst * c p.snd) * u⁻¹ ^ (p.fst + p.snd) := by
        intro p
        rw [pow_add]
        ring
      have hge_eq :
          (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p : ℕ × ℕ ↦ ¬ p.fst + p.snd < M + 1) =
          (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p : ℕ × ℕ ↦ M + 1 ≤ p.fst + p.snd) := by
        ext p
        simp only [Finset.mem_filter, not_lt]
      rw [hge_eq]
      congr 1
      · have hfiber :
            ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
                (fun p : ℕ × ℕ ↦ p.fst + p.snd < M + 1),
              (b p.fst * u⁻¹ ^ p.fst) * (c p.snd * u⁻¹ ^ p.snd) =
            ∑ m ∈ Finset.range (M + 1),
              ∑ p ∈ ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
                  (fun p : ℕ × ℕ ↦ p.fst + p.snd < M + 1)).filter
                  (fun p : ℕ × ℕ ↦ p.fst + p.snd = m),
                (b p.fst * u⁻¹ ^ p.fst) * (c p.snd * u⁻¹ ^ p.snd) := by
          refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).right
        rw [hfiber]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < M + 1 := Finset.mem_range.mp hm
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun p _ ↦ p.fst) ?_ ?_ ?_ ?_
        · intro p hp
          have hsum : p.fst + p.snd = m := (Finset.mem_filter.mp hp).right
          exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ hfst
          have hsum₁ : p₁.fst + p₁.snd = m := (Finset.mem_filter.mp hp₁).right
          have hsum₂ : p₂.fst + p₂.snd = m := (Finset.mem_filter.mp hp₂).right
          ext
          · exact hfst
          · omega
        · intro i hi
          have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine ⟨(i, m - i), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro p hp
          have hsum : p.fst + p.snd = m := (Finset.mem_filter.mp hp).right
          have hsnd : p.snd = m - p.fst := by omega
          rw [hterm_eq, hsum, hsnd]
      · refine Finset.sum_congr rfl fun p _ ↦ hterm_eq p
    have hlow : ∀ u : ℝ,
        ∑ m ∈ Finset.range (M + 1),
          (∑ i ∈ Finset.range (m + 1), b i * c (m - i)) * u⁻¹ ^ m = 1 := by
      intro u
      have hterm : ∀ m ∈ Finset.range (M + 1),
          (∑ i ∈ Finset.range (m + 1), b i * c (m - i)) * u⁻¹ ^ m =
          if m = 0 then (1 : ℝ) else 0 := by
        intro m _
        rw [hcauchy m]
        split_ifs with h0
        · subst h0; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    have hhigh :
        (fun u : ℝ ↦ ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
            (fun p ↦ M + 1 ≤ p.fst + p.snd),
          (b p.fst * c p.snd) * u⁻¹ ^ (p.fst + p.snd))
        =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ (M + 1)) := by
      set S := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ ↦ M + 1 ≤ p.fst + p.snd)
      have hmem : ∀ p ∈ S,
          (fun u : ℝ ↦ (b p.fst * c p.snd) * u⁻¹ ^ (p.fst + p.snd))
          =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ (M + 1)) := by
        intro p hp
        have hge : M + 1 ≤ p.fst + p.snd := (Finset.mem_filter.mp hp).right
        exact (Asymptotics.isAsymptoticSeq_inv_pow_atTop.isBigO_of_le hge).const_mul_left _
      have hsum_O : ∀ T : Finset (ℕ × ℕ),
          (∀ p ∈ T, (fun u : ℝ ↦ (b p.fst * c p.snd) * u⁻¹ ^ (p.fst + p.snd))
            =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ (M + 1))) →
          (fun u : ℝ ↦ ∑ p ∈ T, (b p.fst * c p.snd) * u⁻¹ ^ (p.fst + p.snd))
            =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ (M + 1)) := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simpa using (Asymptotics.isBigO_zero (fun u : ℝ ↦ u⁻¹ ^ (M + 1)) (atTop : Filter ℝ))
        | insert a s ha ih =>
          intro hT
          have haO := hT a (Finset.mem_insert_self a s)
          have hsO := ih fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
          refine (haO.add hsO).congr' ?_ EventuallyEq.rfl
          filter_upwards with u
          rw [Finset.sum_insert ha]
      exact hsum_O S hmem
    refine hhigh.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    rw [hprod_expand u, hlow u]
    ring

/-- General reciprocal asymptotic expansion theorem: if `g(u) ~ ∑ b_n u⁻ⁿ` as `u → +∞` with
`b 0 ≠ 0`, and `c` is the formal Cauchy inverse of `b`, then `g(u)⁻¹ ~ ∑ c_n u⁻ⁿ` as `u → +∞`. -/
theorem hasAsymptoticExpansion_inv_of_cauchy_prod {g : ℝ → ℝ} {b c : ℕ → ℝ}
    (hg : Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ) g b (fun n u ↦ u⁻¹ ^ n))
    (hb0 : b 0 ≠ 0)
    (hcauchy : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), b i * c (N - i) = if N = 0 then 1 else 0) :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ) (fun u ↦ (g u)⁻¹) c
      (fun n u ↦ u⁻¹ ^ n) := by
  have hg_tend : Tendsto g atTop (𝓝 (b 0)) := by
    have h0 := Asymptotics.hasAsymptoticExpansion_iff.mp hg 0
    simp only [zero_add, Finset.sum_range_one, smul_eq_mul, pow_zero, mul_one] at h0
    have hsub : Tendsto (fun u : ℝ ↦ g u - b 0) atTop (𝓝 0) := by
      simpa using h0.tendsto_div_nhds_zero
    simpa using hsub.add_const (b 0)
  have hinv_O : (fun u : ℝ ↦ (g u)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hpos : 0 < |b 0| / 2 := half_pos (abs_pos.mpr hb0)
    have hev : ∀ᶠ u in atTop, |b 0| / 2 ≤ |g u| := by
      have hdist := (Metric.tendsto_nhds.mp hg_tend) (|b 0| / 2) hpos
      filter_upwards [hdist] with u hu
      rw [Real.dist_eq] at hu
      have htri := abs_sub_abs_le_abs_sub (b 0) (g u)
      rw [abs_sub_comm] at htri
      linarith
    refine Asymptotics.IsBigO.of_bound ((|b 0| / 2)⁻¹) ?_
    filter_upwards [hev] with u hu
    rw [Real.norm_eq_abs, abs_inv, Real.norm_eq_abs, abs_one, mul_one]
    exact inv_anti₀ hpos hu
  have hg_ne : ∀ᶠ u in atTop, g u ≠ 0 := by
    filter_upwards [hg_tend.eventually_ne hb0] with u hu
    exact hu
  rw [Asymptotics.hasAsymptoticExpansion_iff_forall_isBigO
    Asymptotics.isAsymptoticSeq_inv_pow_atTop]
  intro N
  have hrem : (fun u : ℝ ↦ g u - ∑ i ∈ Finset.range N, b i * u⁻¹ ^ i)
      =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ N) := by
    simpa [smul_eq_mul] using hg.isBigO_remainder N
  have hQ_O : (fun u : ℝ ↦ ∑ j ∈ Finset.range N, c j * u⁻¹ ^ j)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    finite_sum_inv_pow_isBigO c N
  have hterm2 : (fun u : ℝ ↦ (g u - ∑ i ∈ Finset.range N, b i * u⁻¹ ^ i) *
      (∑ j ∈ Finset.range N, c j * u⁻¹ ^ j)) =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ N) := by
    simpa [mul_one] using hrem.mul hQ_O
  have hterm1 := cauchy_prod_truncation_sub_one_isBigO hcauchy N
  have hprod : (fun u : ℝ ↦ (g u)⁻¹ *
      ((1 - (∑ i ∈ Finset.range N, b i * u⁻¹ ^ i) * (∑ j ∈ Finset.range N, c j * u⁻¹ ^ j)) -
        (g u - ∑ i ∈ Finset.range N, b i * u⁻¹ ^ i) * (∑ j ∈ Finset.range N, c j * u⁻¹ ^ j)))
      =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ N) := by
    simpa [one_mul] using hinv_O.mul (hterm1.sub hterm2)
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg_ne] with u hu
  simp only [smul_eq_mul]
  field_simp [hu]
  ring

/-! ### Theorem 2.7 (`main_result`, `main.tex:314-347`) -/

private lemma liFinitePart_scaled_hasAsymptoticExpansion {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun u ↦ u ^ k * Real.exp (-u) * liFinitePart k (Real.exp u))
      (fun n ↦ (k.ascFactorial n : ℝ)) (fun n u ↦ u⁻¹ ^ n) := by
  rw [Asymptotics.hasAsymptoticExpansion_iff_forall_isBigO
    Asymptotics.isAsymptoticSeq_inv_pow_atTop]
  intro N
  have hEi := expIntegral_scaled_hasAsymptoticExpansion.isBigO_remainder (N + (k - 1))
  have hmul := (Asymptotics.isBigO_refl
    (fun u : ℝ ↦ ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1)) atTop).mul hEi
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hRHS : (fun u : ℝ ↦ (((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1)) * u⁻¹ ^ (N + (k - 1)))
      =O[atTop] (fun u : ℝ ↦ u⁻¹ ^ N) := by
    refine ((Asymptotics.isBigO_refl (fun u : ℝ ↦ u⁻¹ ^ N) atTop).const_mul_left
      ((k - 1).factorial : ℝ)⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [pow_add, inv_pow, inv_pow]
    field_simp [hu.ne']
  refine (hmul.trans hRHS).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hexp_gt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hli := liFinitePart_eq hk hexp_pos hexp_gt1.ne'
  rw [Real.log_exp, ← expIntegral_eq_logIntegral_exp u] at hli
  have hexp_cancel : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsum_split :
      ∑ m ∈ Finset.range (N + (k - 1)), (m.factorial : ℝ) * u⁻¹ ^ m =
        (∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) +
        ∑ n ∈ Finset.range N, ((n + (k - 1)).factorial : ℝ) * u⁻¹ ^ (n + (k - 1)) := by
    rw [add_comm N (k - 1), Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [add_comm (k - 1) n]
  have hLHS_rewrite :
      u ^ k * Real.exp (-u) * liFinitePart k (Real.exp u) =
        ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
          (u * Real.exp (-u) * expIntegral u -
            ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) := by
    rw [hli]
    have hpowk : u ^ k = u ^ (k - 1) * u := by
      have hksub : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hksub, pow_succ]
    have hsum_u :
        u ^ k * Real.exp (-u) *
            (Real.exp u * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / u ^ (i + 1)) =
          u ^ (k - 1) * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i := by
      have h1 : Real.exp (-u) * Real.exp u = 1 := hexp_cancel
      rw [hpowk]
      calc u ^ (k - 1) * u * Real.exp (-u) *
              (Real.exp u * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / u ^ (i + 1))
          = u ^ (k - 1) * (Real.exp (-u) * Real.exp u) *
              (u * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / u ^ (i + 1)) := by ring
        _ = u ^ (k - 1) * ∑ i ∈ Finset.range (k - 1),
              u * ((i.factorial : ℝ) / u ^ (i + 1)) := by rw [h1, mul_one, Finset.mul_sum]
        _ = u ^ (k - 1) * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_succ', inv_pow]
            field_simp [hu.ne']
    calc u ^ k * Real.exp (-u) *
            (((k - 1).factorial : ℝ)⁻¹ *
              (expIntegral u -
                Real.exp u * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / u ^ (i + 1)))
        = ((k - 1).factorial : ℝ)⁻¹ *
            (u ^ k * Real.exp (-u) * expIntegral u -
              u ^ k * Real.exp (-u) *
                (Real.exp u * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) / u ^ (i + 1))) := by
          ring
      _ = ((k - 1).factorial : ℝ)⁻¹ *
            (u ^ (k - 1) * (u * Real.exp (-u) * expIntegral u) -
              u ^ (k - 1) * ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) := by
          rw [hsum_u, hpowk]; ring
      _ = ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
            (u * Real.exp (-u) * expIntegral u -
              ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) := by ring
  have hsum_asc :
      ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
          (∑ n ∈ Finset.range N, ((n + (k - 1)).factorial : ℝ) * u⁻¹ ^ (n + (k - 1))) =
        ∑ n ∈ Finset.range N, (k.ascFactorial n : ℝ) * u⁻¹ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfac :
        ((k - 1).factorial : ℝ) * (k.ascFactorial n : ℝ) = ((n + (k - 1)).factorial : ℝ) := by
      exact_mod_cast (by
        have := Nat.factorial_mul_ascFactorial' k n hk
        have heq : k + n - 1 = n + (k - 1) := by omega
        rwa [heq] at this)
    rw [← hfac, pow_add, inv_pow, inv_pow]
    field_simp [hfac_ne, hu.ne']
  simp only [smul_eq_mul]
  rw [hLHS_rewrite, hsum_split]
  calc ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
          (u * Real.exp (-u) * expIntegral u -
            ((∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) +
              ∑ n ∈ Finset.range N, ((n + (k - 1)).factorial : ℝ) * u⁻¹ ^ (n + (k - 1))))
      = ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
            (u * Real.exp (-u) * expIntegral u -
              ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) -
          ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
            ∑ n ∈ Finset.range N, ((n + (k - 1)).factorial : ℝ) * u⁻¹ ^ (n + (k - 1)) := by ring
    _ = ((k - 1).factorial : ℝ)⁻¹ * u ^ (k - 1) *
            (u * Real.exp (-u) * expIntegral u -
              ∑ i ∈ Finset.range (k - 1), (i.factorial : ℝ) * u⁻¹ ^ i) -
          ∑ n ∈ Finset.range N, (k.ascFactorial n : ℝ) * u⁻¹ ^ n := by rw [hsum_asc]

private lemma cauchy_prod_ascFact_reciprocalCoeff (k N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (k.ascFactorial i : ℝ) * reciprocalCoeff k (N - i) =
      if N = 0 then 1 else 0 := by
  have hps := congrArg (PowerSeries.coeff N) (one_sub_genSeriesA_mul_ascFactSeries ℝ k)
  rw [mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (ascFactSeries ℝ k) *
        PowerSeries.coeff j (1 - genSeriesA ℝ k)) N] at hps
  simpa only [coeff_ascFactSeries, ← reciprocalCoeff_eq_coeff_one_sub_genSeriesA] using hps

/-- **Theorem 2.7** (`main_result`, `main.tex:314-347`) for the Hadamard finite-part
Hardy–Littlewood logarithmic integral `liFinitePart k` (`k ≥ 1`):
$$\frac{1}{\mathrm{li}_k^{\mathrm{pf}}(x)} \sim \frac{(\log x)^k}{x}
\left(1 - \frac{k}{\log x} - \sum_{n \ge 1} \frac{a_n^{(k)}}{(\log x)^{n+1}}\right)$$
as $x \to +\infty$. -/
theorem inv_liFinitePart_hasAsymptoticExpansion {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ (liFinitePart k x)⁻¹) (reciprocalCoeff k) (reciprocalLogScale k) := by
  have hinv_u : Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun u ↦ (u ^ k * Real.exp (-u) * liFinitePart k (Real.exp u))⁻¹)
      (reciprocalCoeff k) (fun n u ↦ u⁻¹ ^ n) :=
    hasAsymptoticExpansion_inv_of_cauchy_prod
      (liFinitePart_scaled_hasAsymptoticExpansion hk)
      (by simp)
      (cauchy_prod_ascFact_reciprocalCoeff k)
  have hcomp := hinv_u.comp_tendsto Real.tendsto_log_atTop
  rw [Asymptotics.hasAsymptoticExpansion_iff]
  intro N
  have hN := Asymptotics.hasAsymptoticExpansion_iff.mp hcomp N
  have hmul := (Asymptotics.isBigO_refl (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop).mul_isLittleO hN
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    simp only [Function.comp_apply, smul_eq_mul, Real.exp_log hx0, Real.exp_neg, mul_sub,
      Finset.mul_sum, reciprocalLogScale]
    congr 1
    · rw [mul_inv, mul_inv, inv_inv]
      field_simp [hx0.ne', hlog.ne']
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
  · filter_upwards with x
    rfl

/-- **Theorem 2.7 at `k = 1`** (`main_result`, `main.tex:314-347`) for the literal Cauchy principal
value logarithmic integral `logIntegral`:
$$\frac{1}{\mathrm{li}(x)} \sim \frac{\log x}{x}
\left(1 - \frac{1}{\log x} - \sum_{n \ge 2} \frac{\mathcal{I}_n}{(\log x)^n}\right)$$
as $x \to +\infty$. -/
theorem inv_logIntegral_hasAsymptoticExpansion :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ (logIntegral x)⁻¹) (reciprocalCoeff 1) (reciprocalLogScale 1) := by
  refine (inv_liFinitePart_hasAsymptoticExpansion (k := 1) le_rfl).congr ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [liFinitePart_one_eq_logIntegral (lt_trans zero_lt_one hx) hx.ne']

/-! ### Leading-Term Equivalences and Section 1 Transfer Principle (`main.tex:162-172`) -/

/-- Leading asymptotic equivalence $\mathrm{li}_k^{\mathrm{pf}}(x) \sim x / (\log x)^k$ as
`x → +∞` (`k ≥ 1`). -/
theorem liFinitePart_isEquivalent {k : ℕ} (hk : 1 ≤ k) :
    liFinitePart k ~[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ k) := by
  have h0 := (inv_liFinitePart_hasAsymptoticExpansion hk).finite 0
  have hinv_equiv : (fun x : ℝ ↦ (liFinitePart k x)⁻¹) ~[atTop]
      (fun x : ℝ ↦ (Real.log x) ^ k / x) := by
    have heq := (Asymptotics.hasFiniteAsymptoticExpansion_zero_iff_isEquivalent
      (by simp : reciprocalCoeff k 0 ≠ 0)).mp h0
    refine heq.congr_right ?_
    filter_upwards with x
    simp [reciprocalLogScale]
  have hrec := hinv_equiv.inv
  refine (hrec.congr_left ?_).congr_right ?_
  · filter_upwards with x
    simp only [Pi.inv_apply, inv_inv]
  · filter_upwards with x
    simp only [Pi.inv_apply, inv_div]

/-- Leading asymptotic equivalence $\mathrm{li}(x) \sim x / \log x$ as `x → +∞`. -/
theorem logIntegral_isEquivalent :
    logIntegral ~[atTop] (fun x : ℝ ↦ x / Real.log x) :=
  Real.pvLogIntegral_isEquivalent_div_log

/-- Section 1 transfer principle (`main.tex:162-172`): if `g⁻¹` has an asymptotic expansion in
`reciprocalLogScale k` with leading coefficient `1`, and `f x - g x = O(x / (log x)^M)` for
every `M : ℕ`, then `f⁻¹` has the exact same asymptotic expansion. -/
theorem hasAsymptoticExpansion_inv_of_sub_isBigO_all {k : ℕ} {f g : ℝ → ℝ} {a : ℕ → ℝ}
    (hg : Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ (g x)⁻¹) a (reciprocalLogScale k))
    (ha0 : a 0 = 1)
    (hdiff : ∀ M : ℕ, (fun x : ℝ ↦ f x - g x) =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M)) :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ (f x)⁻¹) a (reciprocalLogScale k) := by
  have hginv_equiv : (fun x : ℝ ↦ (g x)⁻¹) ~[atTop] (fun x : ℝ ↦ (Real.log x) ^ k / x) := by
    have heq := (Asymptotics.hasFiniteAsymptoticExpansion_zero_iff_isEquivalent
      (by rw [ha0]; exact one_ne_zero)).mp (hg.finite 0)
    refine heq.congr_right ?_
    filter_upwards with x
    simp [ha0, reciprocalLogScale]
  have hg_equiv : g ~[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ k) := by
    have hrec := hginv_equiv.inv
    refine (hrec.congr_left ?_).congr_right ?_
    · filter_upwards with x; simp only [Pi.inv_apply, inv_inv]
    · filter_upwards with x; simp only [Pi.inv_apply, inv_div]
  have hdiff_o : (fun x : ℝ ↦ f x - g x) =o[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ k) := by
    have hbig := hdiff (k + 1)
    have hstep : (fun x : ℝ ↦ x / (Real.log x) ^ (k + 1)) =o[atTop]
        (fun x : ℝ ↦ x / (Real.log x) ^ k) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have hlim : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        have hlog : 0 < Real.log x := Real.log_pos hx
        rw [pow_succ]
        field_simp [hx0.ne', hlog.ne']
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
        have hpos : 0 < x / (Real.log x) ^ k :=
          div_pos (lt_trans zero_lt_one hx) (pow_pos (Real.log_pos hx) k)
        exact absurd hzero hpos.ne'
    exact hbig.trans_isLittleO hstep
  have hf_equiv : f ~[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ k) := by
    have hadd := hdiff_o.add_isEquivalent hg_equiv
    refine hadd.congr_left ?_
    filter_upwards with x
    simp only [Pi.add_apply]
    ring
  have hfinv_O : (fun x : ℝ ↦ (f x)⁻¹) =O[atTop] (fun x : ℝ ↦ (Real.log x) ^ k / x) := by
    have h := hf_equiv.inv.isBigO
    refine h.congr' EventuallyEq.rfl ?_
    filter_upwards with x
    simp only [Pi.inv_apply, inv_div]
  have hginv_O : (fun x : ℝ ↦ (g x)⁻¹) =O[atTop] (fun x : ℝ ↦ (Real.log x) ^ k / x) :=
    hginv_equiv.isBigO
  have hf_ne : ∀ᶠ x in atTop, f x ≠ 0 := by
    filter_upwards [hf_equiv.bound (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop (1 : ℝ)] with x hbd hx
    have hpos : 0 < x / (Real.log x) ^ k :=
      div_pos (lt_trans zero_lt_one hx) (pow_pos (Real.log_pos hx) k)
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_le] at hbd
    linarith
  have hg_ne : ∀ᶠ x in atTop, g x ≠ 0 := by
    filter_upwards [hg_equiv.bound (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop (1 : ℝ)] with x hbd hx
    have hpos : 0 < x / (Real.log x) ^ k :=
      div_pos (lt_trans zero_lt_one hx) (pow_pos (Real.log_pos hx) k)
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_le] at hbd
    linarith
  rw [Asymptotics.hasAsymptoticExpansion_iff_sub_isBigO (isAsymptoticSeq_reciprocalLogScale k) hg]
  intro n
  have hprod_O := ((hdiff (n + k)).neg_left.mul hfinv_O).mul hginv_O
  refine hprod_O.congr' ?_ ?_
  · filter_upwards [hf_ne, hg_ne] with x hfx hgx
    field_simp [hfx, hgx]
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    simp only [reciprocalLogScale, pow_add, inv_pow]
    field_simp [hx0.ne', hlog.ne']

/-- Any constant is `O(x / (log x)^M)` as `x → +∞` for every `M : ℕ`. -/
private lemma const_isBigO_div_log_pow (C : ℝ) (M : ℕ) :
    (fun _ : ℝ ↦ C) =O[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
  have htend : Tendsto (fun x : ℝ ↦ (Real.log x) ^ M * Real.exp (-Real.log x)) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp Real.tendsto_log_atTop
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine htend.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      rw [Real.exp_neg, Real.exp_log hx0, one_div, inv_div, div_eq_mul_inv]
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
      exact absurd hzero (div_pos (lt_trans zero_lt_one hx) (pow_pos (Real.log_pos hx) M)).ne'
  simpa using h1.isBigO.const_mul_left C

/-- **Theorem 2.7 for the offset Hardy–Littlewood integral** $\int_c^x (\log t)^{-k}\,dt$
(`k ≥ 1`, `c > 1`, including `c = 2` matching Conjecture 1.3, `main.tex:181, 314-347`):
$$\left(\int_c^x \frac{dt}{(\log t)^k}\right)^{-1} \sim \frac{(\log x)^k}{x}
\left(1 - \frac{k}{\log x} - \sum_{n \ge 1} \frac{a_n^{(k)}}{(\log x)^{n+1}}\right)$$
as $x \to +\infty$. -/
theorem inv_offsetLogIntegral_hasAsymptoticExpansion {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c) :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ (offsetLogIntegral k c x)⁻¹) (reciprocalCoeff k) (reciprocalLogScale k) := by
  refine hasAsymptoticExpansion_inv_of_sub_isBigO_all
    (inv_liFinitePart_hasAsymptoticExpansion hk) rfl fun M ↦ ?_
  refine (const_isBigO_div_log_pow (-liFinitePart k c) M).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [offsetLogIntegral_eq_sub_liFinitePart hk hc hx]
  ring

/-- Leading asymptotic equivalence for the offset Hardy–Littlewood integral:
$\int_c^x (\log t)^{-k}\,dt \sim x / (\log x)^k$ as $x \to +\infty$ (`k ≥ 1`, `c > 1`). -/
theorem offsetLogIntegral_isEquivalent {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c) :
    offsetLogIntegral k c ~[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ k) := by
  have h0 := (inv_offsetLogIntegral_hasAsymptoticExpansion hk hc).finite 0
  have hinv_equiv : (fun x : ℝ ↦ (offsetLogIntegral k c x)⁻¹) ~[atTop]
      (fun x : ℝ ↦ (Real.log x) ^ k / x) := by
    have heq := (Asymptotics.hasFiniteAsymptoticExpansion_zero_iff_isEquivalent
      (by simp : reciprocalCoeff k 0 ≠ 0)).mp h0
    refine heq.congr_right ?_
    filter_upwards with x
    simp [reciprocalLogScale]
  have hrec := hinv_equiv.inv
  refine (hrec.congr_left ?_).congr_right ?_
  · filter_upwards with x; simp only [Pi.inv_apply, inv_inv]
  · filter_upwards with x; simp only [Pi.inv_apply, inv_div]

/-- Section 1 de la Vallée Poussin transfer remark (`main.tex:162-172`): any function `f` with
`f x - li(x) = O(x * exp (-a * √(log x)))` for some `a > 0` shares the exact reciprocal
asymptotic expansion of `li(x)⁻¹` (and hence Panaitopol's expansion). -/
theorem hasAsymptoticExpansion_inv_of_sub_isBigO_exp_sqrt {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hdiff : (fun x : ℝ ↦ f x - logIntegral x) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-a * Real.sqrt (Real.log x)))) :
    Asymptotics.HasAsymptoticExpansion (atTop : Filter ℝ)
      (fun x ↦ (f x)⁻¹) (reciprocalCoeff 1) (reciprocalLogScale 1) := by
  refine hasAsymptoticExpansion_inv_of_sub_isBigO_all inv_logIntegral_hasAsymptoticExpansion rfl
    fun M ↦ hdiff.trans ?_
  have htend : Tendsto (fun x : ℝ ↦
      (a * Real.sqrt (Real.log x)) ^ (2 * M) * Real.exp (-(a * Real.sqrt (Real.log x))))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun x : ℝ ↦ a * Real.sqrt (Real.log x)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop ha
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * M)).comp hsqrt
  have ho : (fun x : ℝ ↦ x * Real.exp (-a * Real.sqrt (Real.log x)))
      =o[atTop] (fun x : ℝ ↦ x / (Real.log x) ^ M) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hscaled : Tendsto (fun x : ℝ ↦ (a ^ (2 * M))⁻¹ *
          ((a * Real.sqrt (Real.log x)) ^ (2 * M) * Real.exp (-(a * Real.sqrt (Real.log x)))))
          atTop (𝓝 0) := by
        simpa using htend.const_mul (a ^ (2 * M))⁻¹
      refine hscaled.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hlog : 0 < Real.log x := Real.log_pos hx
      have hsq : Real.sqrt (Real.log x) ^ (2 * M) = (Real.log x) ^ M := by
        rw [pow_mul, Real.sq_sqrt hlog.le]
      rw [mul_pow, hsq, neg_mul]
      field_simp [hx0.ne', hlog.ne', ha.ne']
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx hzero
      exact absurd hzero (div_pos (lt_trans zero_lt_one hx) (pow_pos (Real.log_pos hx) M)).ne'
  exact ho.isBigO

/-! ### Conjecture 1.3: First Hardy–Littlewood Conjecture (`main.tex:178-184`) -/

/-- **Conjecture 1.3 (First Hardy–Littlewood Conjecture, `main.tex:178-184`)**, reusing
`PaperLib.Nat.HardyLittlewoodKTupleConjecture` from
`PaperLib.NumberTheory.Prime.HardyLittlewood.KTupleConjecture`. -/
abbrev HardyLittlewoodKTupleConjecture : Prop :=
  PaperLib.Nat.HardyLittlewoodKTupleConjecture

/-- Literal integral form of **Conjecture 1.3** (`main.tex:178-184`): for every `k ≥ 1` and
strictly increasing positive integer shifts `0 < m 0 < ... < m (k - 1)` whose doubled shift
tuple `(0, 2 * m 0, ..., 2 * m (k - 1))` does not cover all residues modulo any prime, the
prime tuple count `primeTupleCount (Fin.cons 0 (fun i ↦ 2 * m i)) N` is asymptotic to
`hardyLittlewoodSingularSeries * ∫_2^N (log t)^{-(k+1)} dt` as `N → ∞`. -/
def HardyLittlewoodFirstConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (m : Fin k → ℕ), StrictMono m → (∀ i : Fin k, 0 < m i) →
    PaperLib.Nat.IsAdmissibleShiftTuple (Fin.cons 0 (fun i ↦ 2 * m i)) →
      (fun N : ℕ ↦ (PaperLib.Nat.primeTupleCount (Fin.cons 0 (fun i ↦ 2 * m i)) N : ℝ))
        ~[atTop]
      (fun N : ℕ ↦
        PaperLib.Nat.hardyLittlewoodSingularSeries (Fin.cons 0 (fun i ↦ 2 * m i)) *
          offsetLogIntegral (k + 1) 2 (N : ℝ))

/-- Definitional unfolding of `HardyLittlewoodFirstConjecture` for downstream `module` callers. -/
theorem hardyLittlewoodFirstConjecture_def :
    HardyLittlewoodFirstConjecture ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (m : Fin k → ℕ), StrictMono m → (∀ i : Fin k, 0 < m i) →
        PaperLib.Nat.IsAdmissibleShiftTuple (Fin.cons 0 (fun i ↦ 2 * m i)) →
          (fun N : ℕ ↦ (PaperLib.Nat.primeTupleCount (Fin.cons 0 (fun i ↦ 2 * m i)) N : ℝ))
            ~[atTop]
          (fun N : ℕ ↦
            PaperLib.Nat.hardyLittlewoodSingularSeries (Fin.cons 0 (fun i ↦ 2 * m i)) *
              offsetLogIntegral (k + 1) 2 (N : ℝ)) :=
  Iff.rfl

private lemma injective_cons_zero_two_mul {k : ℕ} {m : Fin k → ℕ}
    (hm : StrictMono m) (hmpos : ∀ i : Fin k, 0 < m i) :
    Function.Injective (Fin.cons 0 (fun i ↦ 2 * m i)) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b' =>
      simp only [Fin.cons_zero, Fin.cons_succ] at hab
      have := hmpos b'
      omega
  | succ a' =>
    induction b using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ, Fin.cons_zero] at hab
      have := hmpos a'
      omega
    | succ b' =>
      simp only [Fin.cons_succ] at hab
      have hmn : m a' = m b' := by omega
      exact congrArg Fin.succ (hm.injective hmn)

/-- At `q = 2`, the Euler factor of `(0, 2m₁, ..., 2mₖ)` equals `2 ^ k` (`main.tex:181`). -/
theorem hardyLittlewoodLocalFactor_cons_zero_two_mul_two {k : ℕ} (m : Fin k → ℕ) :
    PaperLib.Nat.hardyLittlewoodLocalFactor (Fin.cons 0 (fun i ↦ 2 * m i)) 2 = (2 : ℝ) ^ k := by
  rw [PaperLib.Nat.hardyLittlewoodLocalFactor_of_prime _ Nat.prime_two]
  have hcount : PaperLib.Nat.tupleResidueCount (Fin.cons 0 (fun i ↦ 2 * m i)) 2 = 1 := by
    rw [PaperLib.Nat.tupleResidueCount_eq_card_image _ (by norm_num)]
    have himg : Finset.univ.image (fun i : Fin (k + 1) ↦
        (((Fin.cons 0 (fun j ↦ 2 * m j) : Fin (k + 1) → ℕ) i : ℕ) : ZMod 2)) = {(0 : ZMod 2)} := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp
        · simp [show (2 : ZMod 2) = 0 by decide]
      · rintro rfl
        exact ⟨0, by simp⟩
    rw [himg, Finset.card_singleton]
  rw [hcount]
  have hnum : (1 : ℝ) - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hden : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hnum, hden, pow_succ', div_mul_eq_div_div, div_self (by norm_num), one_div, inv_pow, inv_inv]

/-- Explicit factorization of the singular series into `2 ^ k` times the odd-prime Euler product
(`main.tex:181`): `hardyLittlewoodSingularSeries (0, 2m₁, ..., 2mₖ) =
2^k * ∏'_{q ≥ 3 prime} (1 - 1/q)^{-(k+1)} (1 - w/q)`. -/
theorem hardyLittlewoodSingularSeries_cons_zero_two_mul_eq {k : ℕ} {m : Fin k → ℕ}
    (hm : StrictMono m) (hmpos : ∀ i : Fin k, 0 < m i) :
    PaperLib.Nat.hardyLittlewoodSingularSeries (Fin.cons 0 (fun i ↦ 2 * m i)) =
      (2 : ℝ) ^ k *
        ∏' q : {q : Nat.Primes // q ≠ ⟨2, Nat.prime_two⟩},
          PaperLib.Nat.hardyLittlewoodLocalFactor (Fin.cons 0 (fun i ↦ 2 * m i)) q := by
  let a : Fin (k + 1) → ℕ := Fin.cons 0 (fun i ↦ 2 * m i)
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let s : Set Nat.Primes := {p2}
  have hsumm : Summable (fun q : Nat.Primes ↦ ‖PaperLib.Nat.hardyLittlewoodLocalFactor a q - 1‖) :=
    PaperLib.Nat.summable_norm_hardyLittlewoodLocalFactor_sub_one_of_injective
      (injective_cons_zero_two_mul hm hmpos)
  have hs : Multipliable
      ((fun q : Nat.Primes ↦ PaperLib.Nat.hardyLittlewoodLocalFactor a q) ∘ (↑) : s → ℝ) :=
    (Set.finite_singleton p2).multipliable _
  have hsc : Multipliable
      ((fun q : Nat.Primes ↦ PaperLib.Nat.hardyLittlewoodLocalFactor a q) ∘ (↑) : ↑sᶜ → ℝ) := by
    have hsub : Summable (fun q : ↑sᶜ ↦ ‖PaperLib.Nat.hardyLittlewoodLocalFactor a q - 1‖) :=
      hsumm.comp_injective Subtype.coe_injective
    simpa [Function.comp_def] using multipliable_one_add_of_summable hsub
  have hsplit := hs.tprod_mul_tprod_compl hsc
  have h2 : (∏' q : s, PaperLib.Nat.hardyLittlewoodLocalFactor a q) = (2 : ℝ) ^ k :=
    (tprod_singleton p2 (fun q : Nat.Primes ↦ PaperLib.Nat.hardyLittlewoodLocalFactor a q)).trans
      (hardyLittlewoodLocalFactor_cons_zero_two_mul_two m)
  have hodd : (∏' q : ↑sᶜ, PaperLib.Nat.hardyLittlewoodLocalFactor a q) =
      ∏' q : {q : Nat.Primes // q ≠ p2},
        PaperLib.Nat.hardyLittlewoodLocalFactor a q :=
    tprod_congr_subtype (fun q : Nat.Primes ↦ PaperLib.Nat.hardyLittlewoodLocalFactor a q)
      fun q ↦ Set.mem_compl_singleton_iff
  rw [PaperLib.Nat.hardyLittlewoodSingularSeries_def, ← hsplit, h2, hodd]

/-- Equivalence between the integral form of **Conjecture 1.3** (`HardyLittlewoodFirstConjecture`,
`main.tex:178-184`, using `offsetLogIntegral (k + 1) 2`) and
`PaperLib.Nat.HardyLittlewoodKTupleConjecture`. -/
theorem hardyLittlewoodFirstConjecture_iff :
    HardyLittlewoodFirstConjecture ↔ PaperLib.Nat.HardyLittlewoodKTupleConjecture := by
  rw [PaperLib.Nat.hardyLittlewoodKTupleConjecture_iff_cons_zero_positive_even]
  constructor
  · intro h m g hg hgpos hadm
    cases m with
    | zero =>
      exact PaperLib.Nat.satisfiesHardyLittlewoodKTuple_fin_one _
    | succ k =>
      let m' : Fin (k + 1) → ℕ := fun i ↦ g i / 2
      have hm'_eq : g = fun i ↦ 2 * m' i := by
        ext i
        exact (Nat.mul_div_cancel' (hgpos i).2.two_dvd).symm
      have hm'_mono : StrictMono m' := by
        intro i j hij
        have hlt := hg hij
        have hi : 2 * m' i = g i := Nat.mul_div_cancel' (hgpos i).2.two_dvd
        have hj : 2 * m' j = g j := Nat.mul_div_cancel' (hgpos j).2.two_dvd
        omega
      have hm'_pos : ∀ i, 0 < m' i := fun i ↦ by
        have hpos := (hgpos i).1
        have hi : 2 * m' i = g i := Nat.mul_div_cancel' (hgpos i).2.two_dvd
        omega
      have heq := h (k + 1) (Nat.succ_pos k) m' hm'_mono hm'_pos (hm'_eq ▸ hadm)
      have hlog :
          (fun N : ℕ ↦ offsetLogIntegral (k + 1 + 1) 2 (N : ℝ)) ~[atTop]
            (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (k + 1 + 1)) :=
        (offsetLogIntegral_isEquivalent (k := k + 1 + 1) (by omega)
          (by norm_num : (1 : ℝ) < 2)).comp_tendsto tendsto_natCast_atTop_atTop
      have hscale :
          (fun N : ℕ ↦ PaperLib.Nat.hardyLittlewoodSingularSeries
            (Fin.cons 0 (fun i ↦ 2 * m' i)) * offsetLogIntegral (k + 1 + 1) 2 (N : ℝ)) ~[atTop]
          (fun N : ℕ ↦ PaperLib.Nat.hardyLittlewoodSingularSeries
            (Fin.cons 0 (fun i ↦ 2 * m' i)) * (N : ℝ) / (Real.log (N : ℝ)) ^ (k + 1 + 1)) := by
        have hm := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
          PaperLib.Nat.hardyLittlewoodSingularSeries (Fin.cons 0 (fun i ↦ 2 * m' i)))).mul hlog
        refine hm.congr_right (.of_forall fun N ↦ ?_)
        simp only [Pi.mul_apply]
        ring
      rw [hm'_eq]
      exact heq.trans hscale
  · intro h k hk m hm hmpos hadm
    have hg : StrictMono (fun i ↦ 2 * m i) := fun i j hij ↦
      Nat.mul_lt_mul_of_pos_left (hm hij) (by decide)
    have hgpos : ∀ i, 0 < 2 * m i ∧ Even (2 * m i) := fun i ↦
      ⟨by have := hmpos i; omega, ⟨m i, by omega⟩⟩
    have hsat := h k (fun i ↦ 2 * m i) hg hgpos hadm
    have hlog :
        (fun N : ℕ ↦ offsetLogIntegral (k + 1) 2 (N : ℝ)) ~[atTop]
          (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (k + 1)) :=
      (offsetLogIntegral_isEquivalent (k := k + 1) (by omega)
        (by norm_num : (1 : ℝ) < 2)).comp_tendsto tendsto_natCast_atTop_atTop
    have hscale :
        (fun N : ℕ ↦ PaperLib.Nat.hardyLittlewoodSingularSeries
          (Fin.cons 0 (fun i ↦ 2 * m i)) * offsetLogIntegral (k + 1) 2 (N : ℝ)) ~[atTop]
        (fun N : ℕ ↦ PaperLib.Nat.hardyLittlewoodSingularSeries
          (Fin.cons 0 (fun i ↦ 2 * m i)) * (N : ℝ) / (Real.log (N : ℝ)) ^ (k + 1)) := by
      have hm' := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
        PaperLib.Nat.hardyLittlewoodSingularSeries (Fin.cons 0 (fun i ↦ 2 * m i)))).mul hlog
      refine hm'.congr_right (.of_forall fun N ↦ ?_)
      simp only [Pi.mul_apply]
      ring
    exact hsat.trans hscale.symm

/-- Non-vacuous witness for the hypotheses of Conjecture 1.3 (`main.tex:178-184`):
for `k = 1` and `m = ![1]` (the twin prime constellation `(p, p + 2)`), all hypotheses hold
and the singular series is strictly positive. -/
theorem hardyLittlewoodFirstConjecture_twin_admissible :
    1 ≤ (1 : ℕ) ∧ StrictMono (![1] : Fin 1 → ℕ) ∧ (∀ i : Fin 1, 0 < (![1] : Fin 1 → ℕ) i) ∧
      PaperLib.Nat.IsAdmissibleShiftTuple (Fin.cons 0 (fun i ↦ 2 * (![1] : Fin 1 → ℕ) i)) ∧
      0 < PaperLib.Nat.hardyLittlewoodSingularSeries
        (Fin.cons 0 (fun i ↦ 2 * (![1] : Fin 1 → ℕ) i)) := by
  have hcons : Fin.cons 0 (fun i : Fin 1 ↦ 2 * (![1] : Fin 1 → ℕ) i) = ![0, 2] := by
    ext i
    fin_cases i <;> rfl
  refine ⟨le_rfl, fun i j hij ↦ by fin_cases i; fin_cases j; omega,
    fun i ↦ by fin_cases i; norm_num, ?_, ?_⟩ <;> rw [hcons]
  · exact PaperLib.Nat.isAdmissibleShiftTuple_twin
  · exact PaperLib.Nat.hardyLittlewoodSingularSeries_twin_pos

/-- Negative witness for Conjecture 1.3 (`main.tex:178-184`): `m = ![1, 2]` gives `(p, p+2, p+4)`,
which covers all residues modulo `3` and is therefore excluded. -/
theorem not_isAdmissible_cons_zero_two_four :
    ¬ PaperLib.Nat.IsAdmissibleShiftTuple (Fin.cons 0 (fun i ↦ 2 * (![1, 2] : Fin 2 → ℕ) i)) := by
  have hcons : Fin.cons 0 (fun i : Fin 2 ↦ 2 * (![1, 2] : Fin 2 → ℕ) i) = ![0, 2, 4] := by
    ext i
    fin_cases i <;> rfl
  rw [hcons]
  exact PaperLib.Nat.not_isAdmissibleShiftTuple_zero_two_four

end Papers.arxiv_2412_19866
