module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Log
public import Papers.arxiv_2411_11184.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Formal Exponential, Logarithm, Scaling Endomorphisms, and Anti-Automorphism

This module formalizes the formal analytic and algebraic operations of §1.1 of Yury A. Neretin,
*A Lie group corresponding to the free Lie algebra and its universality* (`arXiv:2411.11184`):
formal exponential $\exp$ and logarithm $\ln$ on ${}^+\overline{\mathrm{Afr}}_n$, scaling
endomorphisms $\mathcal{M}_\xi$, and the canonical anti-automorphism $x \mapsto x^\circ$.

## Main declarations

- `Papers.arxiv_2411_11184.substPowerSeries`, `Papers.arxiv_2411_11184.seriesExp`,
  `Papers.arxiv_2411_11184.seriesLog`, `Papers.arxiv_2411_11184.seriesLog_seriesExp`,
  `Papers.arxiv_2411_11184.seriesExp_seriesLog`,
  `Papers.arxiv_2411_11184.seriesExp_add_of_commute`: univariate formal power series
  substitution, formal exponential and logarithm, mutual inverse identities, and the exponential
  law for commuting series.
- `Papers.arxiv_2411_11184.dilationAfr`, `Papers.arxiv_2411_11184.dilation`,
  `Papers.arxiv_2411_11184.dilationEquiv`: degree-homogeneous scaling endomorphisms
  $\mathcal{M}_\xi$ on $\mathrm{Afr}_n$ and $\overline{\mathrm{Afr}}_n$.
- `Papers.arxiv_2411_11184.starCircAfr`, `Papers.arxiv_2411_11184.starCirc`,
  `Papers.arxiv_2411_11184.starCircOpEquiv`, `Papers.arxiv_2411_11184.starCirc_seriesExp`:
  the canonical anti-automorphism $x \mapsto x^\circ$ sending $\omega_j \mapsto -\omega_j$.

## Source correspondence

- §1.1 (`arXiv:2411.11184`, `main.tex:404-451`): `seriesExp`, `seriesLog`, `seriesLog_seriesExp`,
  `seriesExp_seriesLog_one_add`, `dilationAfr`, `dilation`, `dilationEquiv`, `starCircAfr`,
  `starCirc`, `starCircOpEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_11184

@[instance_reducible]
private def decidableEqWordLocal (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordLocal

/-! ### Formal exponential and logarithm via univariate power series substitution -/

/-- Evaluation of a univariate formal power series $p \in \mathbb{R}[[T]]$ at a formal series
$x \in \overline{\mathrm{Afr}}_n$, truncated at word length. -/
def substPowerSeries {n : ℕ} (p : PowerSeries ℝ) (x : AfrComplete n) : AfrComplete n :=
  ofCoeff n fun α ↦
    ∑ m ∈ Finset.range (wordLength α + 1), PowerSeries.coeff m p * coeff α (x ^ m)

theorem coeff_substPowerSeries {n : ℕ} (p : PowerSeries ℝ) (x : AfrComplete n)
    (α : Word n) :
    coeff α (substPowerSeries p x) =
      ∑ m ∈ Finset.range (wordLength α + 1), PowerSeries.coeff m p * coeff α (x ^ m) :=
  coeff_ofCoeff _ α

theorem coeff_substPowerSeries_eq_sum_of_le {n : ℕ} (p : PowerSeries ℝ)
    {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) {α : Word n} {N : ℕ}
    (hN : wordLength α ≤ N) :
    coeff α (substPowerSeries p x) =
      ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m p * coeff α (x ^ m) := by
  rw [coeff_substPowerSeries]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [coeff_pow_eq_zero_of_wordLength_lt hx (by omega), mul_zero]

private theorem hasSum_substPowerSeries {n : ℕ} (p : PowerSeries ℝ) {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) :
    HasSum (fun m : ℕ ↦ PowerSeries.coeff m p • x ^ m) (substPowerSeries p x) := by
  refine hasSum_of_coeff_eventually_const _ _ fun α ↦ ?_
  refine ⟨wordLength α + 1, fun m hm ↦ ?_, ?_⟩
  · rw [coeff_smul, coeff_pow_eq_zero_of_wordLength_lt hx (by omega), mul_zero]
  · simp [coeff_substPowerSeries]

private def substPowerSeriesAlgHom {n : ℕ} {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    PowerSeries ℝ →ₐ[ℝ] AfrComplete n where
  toFun p := substPowerSeries p x
  map_one' := by
    ext α
    rw [coeff_substPowerSeries, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [PowerSeries.coeff_one, hm]
    · simp
  map_mul' p q := by
    ext α
    rw [coeff_mul]
    have hrhs : ∑ uv ∈ Finset.mulAntidiagonal α,
        coeff uv.1 (substPowerSeries p x) * coeff uv.2 (substPowerSeries q x) =
        ∑ uv ∈ Finset.mulAntidiagonal α,
          (∑ i ∈ Finset.range (wordLength α + 1),
              PowerSeries.coeff i p * coeff uv.1 (x ^ i)) *
            (∑ j ∈ Finset.range (wordLength α + 1),
              PowerSeries.coeff j q * coeff uv.2 (x ^ j)) := by
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have hlen : wordLength uv.1 + wordLength uv.2 = wordLength α := by
        rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
      rw [coeff_substPowerSeries_eq_sum_of_le p hx (N := wordLength α) (by omega),
        coeff_substPowerSeries_eq_sum_of_le q hx (N := wordLength α) (by omega)]
    rw [hrhs]
    have hprod : ∑ uv ∈ Finset.mulAntidiagonal α,
        (∑ i ∈ Finset.range (wordLength α + 1), PowerSeries.coeff i p * coeff uv.1 (x ^ i)) *
          (∑ j ∈ Finset.range (wordLength α + 1), PowerSeries.coeff j q * coeff uv.2 (x ^ j)) =
        ∑ ij ∈ Finset.range (wordLength α + 1) ×ˢ Finset.range (wordLength α + 1),
          (PowerSeries.coeff ij.1 p * PowerSeries.coeff ij.2 q) *
            coeff α (x ^ (ij.1 + ij.2)) := by
      calc _ = ∑ ij ∈ Finset.range (wordLength α + 1) ×ˢ Finset.range (wordLength α + 1),
            ∑ uv ∈ Finset.mulAntidiagonal α,
              (PowerSeries.coeff ij.1 p * PowerSeries.coeff ij.2 q) *
                (coeff uv.1 (x ^ ij.1) * coeff uv.2 (x ^ ij.2)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun uv _ ↦ ?_
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
            exact Finset.sum_congr rfl fun ij _ ↦ by ring
        _ = _ := Finset.sum_congr rfl fun ij _ ↦ by
            rw [← Finset.mul_sum, ← coeff_mul, ← pow_add]
    rw [hprod, coeff_substPowerSeries]
    simp_rw [PowerSeries.coeff_mul, Finset.sum_mul, Finset.sum_sigma']
    have hbij : ∑ s ∈ (Finset.range (wordLength α + 1)).sigma Finset.antidiagonal,
        PowerSeries.coeff s.2.1 p * PowerSeries.coeff s.2.2 q * coeff α (x ^ s.1) =
        ∑ ij ∈ (Finset.range (wordLength α + 1) ×ˢ Finset.range (wordLength α + 1)).filter
            (fun ij ↦ ij.1 + ij.2 ≤ wordLength α),
          (PowerSeries.coeff ij.1 p * PowerSeries.coeff ij.2 q) *
            coeff α (x ^ (ij.1 + ij.2)) := by
      refine Finset.sum_nbij' (fun s ↦ s.2) (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
        (fun s hs ↦ ?_) (fun ij hij ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun s hs ↦ ?_)
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · rw [Finset.mem_filter] at hij
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
        dsimp only
        omega
      · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
        exact Sigma.ext hs.2 (by simp)
      · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
        rw [hs.2]
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
    simp only [Finset.mem_filter, not_and] at hnot
    have hlt : wordLength α < ij.1 + ij.2 := by have := hnot hij; omega
    rw [coeff_pow_eq_zero_of_wordLength_lt hx hlt, mul_zero]
  map_zero' := by ext α; simp [coeff_substPowerSeries]
  map_add' p q := by ext α; simp [coeff_substPowerSeries, add_mul, Finset.sum_add_distrib]
  commutes' r := by
    ext α
    rw [coeff_substPowerSeries, Finset.sum_eq_single 0]
    · simp [coeff_algebraMap_eq_ite, coeff_one_eq_ite]
    · intro m _ hm
      simp [PowerSeries.coeff_C, hm]
    · simp

private theorem substPowerSeriesAlgHom_X {n : ℕ} {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    substPowerSeriesAlgHom hx PowerSeries.X = x := by
  ext α
  change coeff α (substPowerSeries PowerSeries.X x) = coeff α x
  by_cases hα : wordLength α = 0
  · have h1 : α = 1 := wordLength_eq_zero.mp hα
    subst h1
    rw [coeff_substPowerSeries, wordLength_one, Finset.sum_range_one, PowerSeries.coeff_zero_X,
      zero_mul, mem_AfrCompletePos.mp hx]
  · rw [coeff_substPowerSeries, Finset.sum_eq_single 1]
    · simp
    · intro m _ hm
      simp [PowerSeries.coeff_X, hm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

private theorem substPowerSeries_subst {n : ℕ} (f : PowerSeries ℝ) {g : PowerSeries ℝ}
    (hg : PowerSeries.constantCoeff g = 0) {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    substPowerSeries (f.subst g) x =
      substPowerSeries f (substPowerSeries g x) := by
  have hgs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  ext α
  let N := wordLength α
  have hlhs : coeff α (substPowerSeries (f.subst g) x) =
      coeff α (substPowerSeries (∑ d ∈ Finset.range (N + 1),
        PowerSeries.C (PowerSeries.coeff d f) * g ^ d) x) := by
    rw [coeff_substPowerSeries, coeff_substPowerSeries]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    rw [PowerSeries.coeff_subst' hgs, map_sum]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [smul_eq_mul]
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      apply hd
      have hord : (d : ENat) ≤ (g ^ d).order := by
        simpa using PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hg
      have hm_lt : (m : ENat) < (g ^ d).order := by
        have hmN : m < N + 1 := Finset.mem_range.mp hm
        exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord
      rw [PowerSeries.coeff_of_lt_order m hm_lt, smul_zero]
  rw [hlhs]
  change coeff α (substPowerSeriesAlgHom hx
      (∑ d ∈ Finset.range (N + 1), PowerSeries.C (PowerSeries.coeff d f) * g ^ d)) = _
  rw [map_sum]
  simp only [map_mul, PowerSeries.C_eq_algebraMap, AlgHom.commutes, map_pow]
  rw [map_sum, coeff_substPowerSeries]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  change coeff α (algebraMap ℝ (AfrComplete n) (PowerSeries.coeff d f) *
      (substPowerSeries g x) ^ d) = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, coeff_smul]

/-- Formal exponential $\exp x = \sum_{m=0}^\infty \frac{1}{m!} x^m$ on $\overline{\mathrm{Afr}}_n$,
truncated at word length so it agrees with the power series on ${}^+\overline{\mathrm{Afr}}_n$. -/
def seriesExp {n : ℕ} (x : AfrComplete n) : AfrComplete n :=
  substPowerSeries (PowerSeries.exp ℝ) x

theorem coeff_seriesExp {n : ℕ} (x : AfrComplete n) (α : Word n) :
    coeff α (seriesExp x) =
      ∑ m ∈ Finset.range (wordLength α + 1), ((m.factorial : ℝ)⁻¹) * coeff α (x ^ m) := by
  rw [seriesExp, coeff_substPowerSeries]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [PowerSeries.coeff_exp]

@[simp]
theorem coeff_one_seriesExp {n : ℕ} (x : AfrComplete n) :
    coeff 1 (seriesExp x) = 1 := by
  rw [coeff_seriesExp, wordLength_one, Finset.sum_range_one]
  simp

theorem seriesExp_sub_one_mem_AfrCompletePos {n : ℕ} (x : AfrComplete n) :
    seriesExp x - 1 ∈ AfrCompletePos n := by
  rw [mem_AfrCompletePos, coeff_sub, coeff_one_seriesExp, coeff_one_one, sub_self]

/-- Topological convergence of $\exp x = \sum_{m=0}^\infty \frac{1}{m!} x^m$ in
$\overline{\mathrm{Afr}}_n$. -/
theorem hasSum_seriesExp {n : ℕ} {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • x ^ m) (seriesExp x) := by
  rw [seriesExp]
  have h := hasSum_substPowerSeries (PowerSeries.exp ℝ) hx
  convert h using 2 with m
  simp [PowerSeries.coeff_exp]

@[simp]
theorem seriesExp_zero (n : ℕ) : seriesExp (0 : AfrComplete n) = 1 := by
  ext α
  rw [coeff_seriesExp, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [zero_pow hm, coeff_zero, mul_zero]
  · simp

/-- Formal logarithm $\ln u = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{m} (u - 1)^m$ on
$\overline{\mathrm{Afr}}_n$. -/
def seriesLog {n : ℕ} (u : AfrComplete n) : AfrComplete n :=
  substPowerSeries (PowerSeries.log ℝ) (u - 1)

theorem coeff_seriesLog_one_add {n : ℕ} (y : AfrComplete n) (α : Word n) :
    coeff α (seriesLog (1 + y)) =
      ∑ m ∈ Finset.range (wordLength α),
        ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) * coeff α (y ^ (m + 1)) := by
  rw [seriesLog, add_sub_cancel_left, coeff_substPowerSeries, Finset.sum_range_succ']
  simp only [PowerSeries.coeff_log, ↓reduceIte, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have hpow : (-1 : ℚ) ^ (m + 1 + 1) = (-1 : ℚ) ^ m := by
    rw [pow_add, pow_add]
    ring
  rw [ite_eq_right (Nat.succ_ne_zero m), hpow]
  simp [map_div₀, map_pow]

/-- Topological convergence of $\ln(1 + y) = \sum_{m=1}^\infty \frac{(-1)^{m-1}}{m} y^m$ in
$\overline{\mathrm{Afr}}_n$. -/
theorem hasSum_seriesLog_one_add {n : ℕ} {y : AfrComplete n} (hy : y ∈ AfrCompletePos n) :
    HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • y ^ (m + 1))
      (seriesLog (1 + y)) := by
  refine hasSum_of_coeff_eventually_const _ _ fun α ↦ ?_
  refine ⟨wordLength α, fun m hm ↦ ?_, ?_⟩
  · rw [coeff_smul, coeff_pow_eq_zero_of_wordLength_lt hy (by omega), mul_zero]
  · simp [coeff_seriesLog_one_add]

theorem seriesLog_mem_AfrCompletePos {n : ℕ} (u : AfrComplete n) :
    seriesLog u ∈ AfrCompletePos n := by
  rw [mem_AfrCompletePos, seriesLog, coeff_substPowerSeries, wordLength_one, Finset.sum_range_one]
  simp [PowerSeries.coeff_log]

theorem seriesLog_one_add_mem_AfrCompletePos {n : ℕ} (y : AfrComplete n) :
    seriesLog (1 + y) ∈ AfrCompletePos n :=
  seriesLog_mem_AfrCompletePos (1 + y)

@[simp]
theorem seriesLog_one (n : ℕ) : seriesLog (1 : AfrComplete n) = 0 := by
  ext α
  rw [seriesLog, sub_self, coeff_substPowerSeries, coeff_zero]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [PowerSeries.coeff_log]
  · rw [zero_pow hm, coeff_zero, mul_zero]

/-- $\ln(\exp x) = x$ for every $x \in {}^+\overline{\mathrm{Afr}}_n$. -/
theorem seriesLog_seriesExp {n : ℕ} {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    seriesLog (seriesExp x) = x := by
  have hexp1 : seriesExp x - 1 = substPowerSeries (PowerSeries.exp ℝ - 1) x := by
    change substPowerSeriesAlgHom hx (PowerSeries.exp ℝ) - 1 =
      substPowerSeriesAlgHom hx (PowerSeries.exp ℝ - 1)
    rw [map_sub, map_one]
  rw [seriesLog, hexp1, ← substPowerSeries_subst (PowerSeries.log ℝ)
    (by simp [PowerSeries.constantCoeff_exp]) hx, PowerSeries.subst_log_exp_sub_one ℝ]
  exact substPowerSeriesAlgHom_X hx

/-- $\exp(\ln(1 + y)) = 1 + y$ for every $y \in {}^+\overline{\mathrm{Afr}}_n$. -/
theorem seriesExp_seriesLog_one_add {n : ℕ} {y : AfrComplete n} (hy : y ∈ AfrCompletePos n) :
    seriesExp (seriesLog (1 + y)) = 1 + y := by
  rw [seriesExp, seriesLog, add_sub_cancel_left,
    ← substPowerSeries_subst (PowerSeries.exp ℝ) PowerSeries.constantCoeff_log hy,
    PowerSeries.subst_exp_log ℝ]
  change substPowerSeriesAlgHom hy (1 + PowerSeries.X) = 1 + y
  rw [map_add, map_one, substPowerSeriesAlgHom_X hy]

/-- $\exp(\ln u) = u$ for every $u \in \overline{\mathrm{Afr}}_n$ with constant term $1$. -/
theorem seriesExp_seriesLog {n : ℕ} {u : AfrComplete n} (hu : coeff 1 u = 1) :
    seriesExp (seriesLog u) = u := by
  have hy : u - 1 ∈ AfrCompletePos n := by
    rw [mem_AfrCompletePos, coeff_sub, hu, coeff_one_one, sub_self]
  simpa [add_sub_cancel] using seriesExp_seriesLog_one_add hy

/-- Exponential law $\exp(x + y) = \exp x \cdot \exp y$ for commuting series
$x, y \in {}^+\overline{\mathrm{Afr}}_n$. -/
theorem seriesExp_add_of_commute {n : ℕ} {x y : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) (hy : y ∈ AfrCompletePos n) (hxy : Commute x y) :
    seriesExp (x + y) = seriesExp x * seriesExp y := by
  ext α
  let N := wordLength α
  rw [seriesExp, coeff_substPowerSeries, coeff_mul]
  have hrhs : ∑ uv ∈ Finset.mulAntidiagonal α,
      coeff uv.1 (seriesExp x) * coeff uv.2 (seriesExp y) =
      ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          coeff α (x ^ ij.1 * y ^ ij.2) := by
    calc _ = ∑ uv ∈ Finset.mulAntidiagonal α,
          (∑ i ∈ Finset.range (N + 1), ((i.factorial : ℝ)⁻¹) * coeff uv.1 (x ^ i)) *
            (∑ j ∈ Finset.range (N + 1), ((j.factorial : ℝ)⁻¹) * coeff uv.2 (y ^ j)) := by
          refine Finset.sum_congr rfl fun uv huv ↦ ?_
          have hlen : wordLength uv.1 + wordLength uv.2 = N := by
            rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
          rw [seriesExp, seriesExp,
            coeff_substPowerSeries_eq_sum_of_le _ hx (N := N) (by omega),
            coeff_substPowerSeries_eq_sum_of_le _ hy (N := N) (by omega)]
          simp [PowerSeries.coeff_exp]
      _ = ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            ∑ uv ∈ Finset.mulAntidiagonal α,
              (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
                (coeff uv.1 (x ^ ij.1) * coeff uv.2 (y ^ ij.2)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun uv _ ↦ ?_
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun ij _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun ij _ ↦ by rw [← Finset.mul_sum, ← coeff_mul]
  rw [hrhs]
  have hlhs : ∑ m ∈ Finset.range (N + 1),
      PowerSeries.coeff m (PowerSeries.exp ℝ) * coeff α ((x + y) ^ m) =
      ∑ m ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal m,
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          coeff α (x ^ ij.1 * y ^ ij.2) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hxy.add_pow', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hm := Finset.mem_antidiagonal.mp hij
    rw [PowerSeries.coeff_exp, ← Nat.cast_smul_eq_nsmul ℝ, coeff_smul]
    have hchoose : (m.choose ij.1 : ℝ) * ((m.factorial : ℝ)⁻¹) =
        ((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹) := by
      have hfac : (m.choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast (by
          rw [← hm]
          simpa [Nat.add_sub_cancel_left] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right ij.1 ij.2))
      have hf1 : (ij.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (ij.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      linarith
    simp only [map_inv₀, map_natCast, one_div]
    calc ((m.factorial : ℝ)⁻¹) * ((m.choose ij.1 : ℝ) * coeff α (x ^ ij.1 * y ^ ij.2))
        = ((m.choose ij.1 : ℝ) * ((m.factorial : ℝ)⁻¹)) * coeff α (x ^ ij.1 * y ^ ij.2) := by ring
      _ = _ := by rw [hchoose]
  rw [hlhs, Finset.sum_sigma']
  have hbij : ∑ s ∈ (Finset.range (N + 1)).sigma Finset.antidiagonal,
      (((s.2.1.factorial : ℝ)⁻¹) * ((s.2.2.factorial : ℝ)⁻¹)) *
        coeff α (x ^ s.2.1 * y ^ s.2.2) =
      ∑ ij ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun ij ↦ ij.1 + ij.2 ≤ N),
        (((ij.1.factorial : ℝ)⁻¹) * ((ij.2.factorial : ℝ)⁻¹)) *
          coeff α (x ^ ij.1 * y ^ ij.2) := by
    refine Finset.sum_nbij' (fun s ↦ s.2) (fun ij ↦ ⟨ij.1 + ij.2, ij⟩)
      (fun s hs ↦ ?_) (fun ij hij ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · rw [Finset.mem_filter] at hij
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
      dsimp only
      omega
    · rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
      exact Sigma.ext hs.2 (by simp)
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
  simp only [Finset.mem_filter, not_and] at hnot
  have hgt : N < ij.1 + ij.2 := by have := hnot hij; omega
  have h0 : coeff α (x ^ ij.1 * y ^ ij.2) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hlen : wordLength uv.1 + wordLength uv.2 = N := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
    by_cases h1 : wordLength uv.1 < ij.1
    · rw [coeff_pow_eq_zero_of_wordLength_lt hx h1, zero_mul]
    · rw [coeff_pow_eq_zero_of_wordLength_lt hy (by omega), mul_zero]
  rw [h0, mul_zero]

theorem seriesExp_mul_seriesExp_neg {n : ℕ} {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    seriesExp x * seriesExp (-x) = 1 := by
  rw [← seriesExp_add_of_commute hx ((AfrCompletePos n).neg_mem hx) (Commute.neg_right rfl),
    add_neg_cancel, seriesExp_zero]

theorem seriesExp_neg_mul_seriesExp {n : ℕ} {x : AfrComplete n} (hx : x ∈ AfrCompletePos n) :
    seriesExp (-x) * seriesExp x = 1 := by
  rw [← seriesExp_add_of_commute ((AfrCompletePos n).neg_mem hx) hx (Commute.neg_left rfl),
    neg_add_cancel, seriesExp_zero]

/-! ### Scaling endomorphisms $\mathcal{M}_\xi$ (`dilation`) -/

/-- Degree-homogeneous scaling $\mathcal{M}_\xi : \mathrm{Afr}_n \to \mathrm{Afr}_n$ sending
$\omega_j \mapsto \xi \omega_j$. -/
def dilationAfr {n : ℕ} (ξ : ℝ) : Afr n →ₐ[ℝ] Afr n :=
  FreeAlgebra.lift ℝ fun j ↦ ξ • omegaAfr n j

@[simp]
theorem dilationAfr_omegaAfr {n : ℕ} (ξ : ℝ) (j : Fin n) :
    dilationAfr ξ (omegaAfr n j) = ξ • omegaAfr n j := by
  simp [dilationAfr, omegaAfr_def]

@[simp]
theorem dilationAfr_monomialAfr {n : ℕ} (ξ : ℝ) (α : Word n) :
    dilationAfr ξ (monomialAfr α) = (ξ ^ wordLength α) • monomialAfr α := by
  induction α using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp [FreeMonoid.ofList_nil]
    | cons a l ih =>
      rw [FreeMonoid.ofList_cons, monomialAfr_mul, map_mul, monomialAfr_of,
        dilationAfr_omegaAfr, ih, wordLength_mul, wordLength_of, pow_add, pow_one,
        smul_mul_smul_comm, ← monomialAfr_of, ← monomialAfr_mul]

/-- Scaling automorphism $\mathcal{M}_\xi$ of $\mathrm{Afr}_n$ for $\xi \neq 0$. -/
def dilationAfrEquiv {n : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0) : Afr n ≃ₐ[ℝ] Afr n :=
  AlgEquiv.ofAlgHom (dilationAfr ξ) (dilationAfr ξ⁻¹)
    (by ext j; simp [← omegaAfr_def, smul_smul, hξ])
    (by ext j; simp [← omegaAfr_def, smul_smul, hξ])

/-- Degree-homogeneous scaling $\mathcal{M}_\xi : \overline{\mathrm{Afr}}_n \to
\overline{\mathrm{Afr}}_n$ multiplying each coefficient $c_\alpha$ by $\xi^{|\alpha|}$. -/
def dilation {n : ℕ} (ξ : ℝ) : AfrComplete n →ₐ[ℝ] AfrComplete n where
  toFun x := ofCoeff n fun α ↦ ξ ^ wordLength α * coeff α x
  map_one' := by
    ext α
    rw [coeff_ofCoeff, coeff_one_eq_ite]
    split_ifs with hα
    · subst hα; simp
    · simp
  map_mul' x y := by
    ext α
    rw [coeff_ofCoeff, coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hlen : wordLength uv.1 + wordLength uv.2 = wordLength α := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
    rw [coeff_ofCoeff, coeff_ofCoeff, ← hlen, pow_add]
    ring
  map_zero' := by ext α; simp
  map_add' x y := by ext α; simp [mul_add]
  commutes' r := by
    ext α
    rw [coeff_ofCoeff, coeff_algebraMap_eq_ite]
    split_ifs with hα
    · subst hα; simp
    · simp

@[simp]
theorem coeff_dilation {n : ℕ} (ξ : ℝ) (α : Word n) (x : AfrComplete n) :
    coeff α (dilation ξ x) = ξ ^ wordLength α * coeff α x :=
  coeff_ofCoeff _ α

@[continuity, fun_prop]
theorem continuous_dilation {n : ℕ} (ξ : ℝ) :
    Continuous (dilation ξ : AfrComplete n → AfrComplete n) := by
  rw [continuous_iff_forall_coeff]
  intro α
  simp_rw [coeff_dilation]
  exact continuous_const.mul (continuous_coeff α)

@[simp]
theorem dilation_omega {n : ℕ} (ξ : ℝ) (j : Fin n) :
    dilation ξ (omega n j) = ξ • omega n j := by
  ext α
  rw [coeff_dilation, coeff_smul, coeff_omega_eq_ite]
  split_ifs with hα
  · subst hα; simp
  · simp

@[simp]
theorem dilation_monomial {n : ℕ} (ξ : ℝ) (α : Word n) (c : ℝ) :
    dilation ξ (monomial α c) = monomial α (ξ ^ wordLength α * c) := by
  ext β
  rw [coeff_dilation, coeff_monomial_eq_ite, coeff_monomial_eq_ite]
  split_ifs with h
  · subst h; rfl
  · simp

@[simp]
theorem homogPart_dilation {n : ℕ} (ξ : ℝ) (j : ℕ) (x : AfrComplete n) :
    homogPart j (dilation ξ x) = (ξ ^ j) • homogPart j x := by
  ext α
  rw [coeff_homogPart, coeff_smul, coeff_homogPart, coeff_dilation]
  split_ifs with hα
  · subst hα; rfl
  · simp

@[simp]
theorem dilation_dilation {n : ℕ} (ξ η : ℝ) (x : AfrComplete n) :
    dilation ξ (dilation η x) = dilation (ξ * η) x := by
  ext α
  simp [mul_pow, mul_assoc]

@[simp]
theorem dilation_one_param {n : ℕ} (x : AfrComplete n) :
    dilation (1 : ℝ) x = x := by
  ext α
  simp

theorem dilation_zero_param {n : ℕ} (x : AfrComplete n) :
    dilation (0 : ℝ) x = algebraMap ℝ (AfrComplete n) (coeff 1 x) := by
  ext α
  rw [coeff_dilation, coeff_algebraMap_eq_ite]
  split_ifs with hα
  · subst hα; simp
  · have hpos : wordLength α ≠ 0 := mt wordLength_eq_zero.mp hα
    rw [zero_pow hpos, zero_mul]

theorem dilation_zero_eq_homogPart_zero {n : ℕ} (x : AfrComplete n) :
    dilation (0 : ℝ) x = homogPart 0 x := by
  ext α
  rw [coeff_dilation, coeff_homogPart]
  split_ifs with hα
  · rw [hα, pow_zero, one_mul]
  · rw [zero_pow hα, zero_mul]

theorem dilation_afrToComplete {n : ℕ} (ξ : ℝ) (x : Afr n) :
    dilation ξ (afrToComplete n x) = afrToComplete n (dilationAfr ξ x) := by
  have halg : (dilation ξ).comp (afrToComplete n) = (afrToComplete n).comp (dilationAfr ξ) := by
    apply FreeAlgebra.hom_ext
    ext j
    simp [← omegaAfr_def]
  exact DFunLike.congr_fun halg x

theorem dilation_lie {n : ℕ} (ξ : ℝ) (x y : AfrComplete n) :
    dilation ξ ⁅x, y⁆ = ⁅dilation ξ x, dilation ξ y⁆ := by
  simp [AfrComplete.lie_def]

theorem dilation_mem_AfrCompletePos {n : ℕ} (ξ : ℝ) {x : AfrComplete n}
    (hx : x ∈ AfrCompletePos n) : dilation ξ x ∈ AfrCompletePos n := by
  rw [mem_AfrCompletePos] at hx ⊢
  simp [hx]

theorem dilation_seriesExp {n : ℕ} (ξ : ℝ) (x : AfrComplete n) :
    dilation ξ (seriesExp x) = seriesExp (dilation ξ x) := by
  ext α
  rw [coeff_dilation, coeff_seriesExp, coeff_seriesExp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← map_pow, coeff_dilation]
  ring

/-- Scaling automorphism $\mathcal{M}_\xi$ of $\overline{\mathrm{Afr}}_n$ for $\xi \neq 0$. -/
def dilationEquiv {n : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0) : AfrComplete n ≃ₐ[ℝ] AfrComplete n :=
  AlgEquiv.ofAlgHom (dilation ξ) (dilation ξ⁻¹)
    (by ext x; simp [mul_inv_cancel₀ hξ])
    (by ext x; simp [inv_mul_cancel₀ hξ])

@[simp]
theorem dilationEquiv_apply {n : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0) (x : AfrComplete n) :
    dilationEquiv hξ x = dilation ξ x := by rfl

@[simp]
theorem dilationEquiv_symm_apply {n : ℕ} {ξ : ℝ} (hξ : ξ ≠ 0) (x : AfrComplete n) :
    (dilationEquiv hξ).symm x = dilation ξ⁻¹ x := by rfl

/-! ### Canonical anti-automorphism $x \mapsto x^\circ$ (`starCirc`) -/

/-- Canonical algebra equivalence $\mathrm{Afr}_n \simeq \mathrm{Afr}_n^{\mathrm{op}}$ sending
$\omega_j \mapsto -\omega_j$. -/
def starCircAfrOpEquiv (n : ℕ) : Afr n ≃ₐ[ℝ] (Afr n)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift ℝ fun j ↦ MulOpposite.op (-omegaAfr n j))
    (AlgHom.opComm (FreeAlgebra.lift ℝ fun j ↦ MulOpposite.op (-omegaAfr n j)))
    (by
      ext x
      obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
      induction y using FreeAlgebra.induction with
      | grade0 r => simp
      | grade1 j => simp [omegaAfr_def]
      | add a b ha hb =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
        rw [MulOpposite.op_add, map_add, map_add, ha, hb]
      | mul a b ha hb =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb ⊢
        rw [MulOpposite.op_mul, map_mul, map_mul, ha, hb])
    (by
      ext j
      simp [omegaAfr_def])

/-- Canonical anti-automorphism $x \mapsto x^\circ$ on $\mathrm{Afr}_n$. -/
def starCircAfr (n : ℕ) : Afr n →ₗ[ℝ] Afr n :=
  (MulOpposite.opLinearEquiv ℝ).symm.toLinearMap.comp (starCircAfrOpEquiv n).toLinearMap

@[simp]
theorem starCircAfr_omegaAfr (n : ℕ) (j : Fin n) :
    starCircAfr n (omegaAfr n j) = -omegaAfr n j := by
  simp [starCircAfr, starCircAfrOpEquiv, omegaAfr_def]

@[simp]
theorem starCircAfr_one (n : ℕ) : starCircAfr n 1 = 1 := by
  simp [starCircAfr]

theorem starCircAfr_mul {n : ℕ} (x y : Afr n) :
    starCircAfr n (x * y) = starCircAfr n y * starCircAfr n x := by
  change MulOpposite.unop (starCircAfrOpEquiv n (x * y)) = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

@[simp]
theorem starCircAfr_monomialAfr {n : ℕ} (α : Word n) :
    starCircAfr n (monomialAfr α) =
      ((-1 : ℝ) ^ wordLength α) • monomialAfr (wordReverse α) := by
  induction α using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp [FreeMonoid.ofList_nil]
    | cons a l ih =>
      rw [FreeMonoid.ofList_cons, monomialAfr_mul, starCircAfr_mul, monomialAfr_of,
        starCircAfr_omegaAfr, ih, wordReverse_mul, wordReverse_of, monomialAfr_mul,
        monomialAfr_of, wordLength_mul, wordLength_of, pow_add, pow_one, mul_neg,
        smul_mul_assoc, ← neg_smul, neg_one_mul]

/-- Canonical anti-automorphism $x \mapsto x^\circ$ on $\overline{\mathrm{Afr}}_n$, given on
coefficients by $(x^\circ)_\alpha = (-1)^{|\alpha|} x_{\alpha^{\mathrm{rev}}}$. -/
def starCirc {n : ℕ} : AfrComplete n →ₗ[ℝ] AfrComplete n where
  toFun x := ofCoeff n fun α ↦ (-1 : ℝ) ^ wordLength α * coeff (wordReverse α) x
  map_add' x y := by ext α; simp [mul_add]
  map_smul' r x := by ext α; simp; ring

@[simp]
theorem coeff_starCirc {n : ℕ} (α : Word n) (x : AfrComplete n) :
    coeff α (starCirc x) = (-1 : ℝ) ^ wordLength α * coeff (wordReverse α) x :=
  coeff_ofCoeff _ α

@[continuity, fun_prop]
theorem continuous_starCirc (n : ℕ) :
    Continuous (starCirc : AfrComplete n → AfrComplete n) := by
  rw [continuous_iff_forall_coeff]
  intro α
  simp_rw [coeff_starCirc]
  fun_prop

@[simp]
theorem starCirc_starCirc {n : ℕ} (x : AfrComplete n) :
    starCirc (starCirc x) = x := by
  ext α
  rw [coeff_starCirc, coeff_starCirc, wordLength_wordReverse, wordReverse_wordReverse,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

@[simp]
theorem starCirc_one (n : ℕ) : starCirc (1 : AfrComplete n) = 1 := by
  ext α
  rw [coeff_starCirc, coeff_one_eq_ite, coeff_one_eq_ite]
  by_cases hα : α = 1
  · subst hα
    simp
  · have hrev : wordReverse α ≠ 1 := fun h ↦ hα (by simpa using congrArg wordReverse h)
    simp [hα, hrev]

@[simp]
theorem starCirc_omega (n : ℕ) (j : Fin n) :
    starCirc (omega n j) = -omega n j := by
  ext α
  rw [coeff_starCirc, coeff_neg, coeff_omega_eq_ite, coeff_omega_eq_ite]
  by_cases hα : α = FreeMonoid.of j
  · subst hα
    simp
  · have hrev : wordReverse α ≠ FreeMonoid.of j := fun h ↦
      hα (by simpa using congrArg wordReverse h)
    simp [hα, hrev]

@[simp]
theorem starCirc_monomial {n : ℕ} (α : Word n) (c : ℝ) :
    starCirc (monomial α c) = monomial (wordReverse α) ((-1 : ℝ) ^ wordLength α * c) := by
  ext β
  rw [coeff_starCirc, coeff_monomial_eq_ite, coeff_monomial_eq_ite]
  by_cases hβ : β = wordReverse α
  · subst hβ
    simp
  · have hrev : wordReverse β ≠ α := fun h ↦ hβ (by simpa using congrArg wordReverse h)
    simp [hβ, hrev]

theorem starCirc_mul {n : ℕ} (x y : AfrComplete n) :
    starCirc (x * y) = starCirc y * starCirc x := by
  ext α
  rw [coeff_starCirc, coeff_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_nbij' (fun uv ↦ (wordReverse uv.2, wordReverse uv.1))
    (fun pq ↦ (wordReverse pq.2, wordReverse pq.1))
    (fun uv huv ↦ ?_) (fun pq hpq ↦ ?_) (fun uv _ ↦ by simp) (fun pq _ ↦ by simp)
    (fun uv huv ↦ ?_)
  · rw [Finset.mem_mulAntidiagonal] at huv ⊢
    simpa [wordReverse_mul] using congrArg wordReverse huv
  · rw [Finset.mem_mulAntidiagonal] at hpq ⊢
    simpa [wordReverse_mul] using congrArg wordReverse hpq
  · have hlen : wordLength uv.1 + wordLength uv.2 = wordLength α := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv, wordLength_wordReverse]
    rw [coeff_starCirc, coeff_starCirc, wordLength_wordReverse, wordLength_wordReverse,
      wordReverse_wordReverse, wordReverse_wordReverse, ← hlen, pow_add]
    ring

/-- Canonical algebra equivalence $\overline{\mathrm{Afr}}_n \simeq
\overline{\mathrm{Afr}}_n^{\mathrm{op}}$ induced by $x \mapsto x^\circ$. -/
def starCircOpEquiv (n : ℕ) : AfrComplete n ≃ₐ[ℝ] (AfrComplete n)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.trans
      (LinearEquiv.ofInvolutive starCirc starCirc_starCirc)
      (MulOpposite.opLinearEquiv ℝ))
    (by
      change MulOpposite.op (starCirc (1 : AfrComplete n)) = 1
      rw [starCirc_one]
      rfl)
    (fun x y ↦ by
      change MulOpposite.op (starCirc (x * y)) =
        MulOpposite.op (starCirc x) * MulOpposite.op (starCirc y)
      rw [starCirc_mul, ← MulOpposite.op_mul])

theorem starCirc_afrToComplete {n : ℕ} (x : Afr n) :
    starCirc (afrToComplete n x) = afrToComplete n (starCircAfr n x) := by
  have hlin : starCirc.comp (afrToComplete n).toLinearMap =
      (afrToComplete n).toLinearMap.comp (starCircAfr n) := by
    refine (FreeAlgebra.basisFreeMonoid ℝ (Fin n)).ext fun α ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← monomialAfr_def]
    rw [afrToComplete_monomialAfr, starCirc_monomial, mul_one, starCircAfr_monomialAfr,
      map_smul, afrToComplete_monomialAfr]
    ext β
    simp [coeff_monomial_eq_ite, mul_ite]
  exact DFunLike.congr_fun hlin x

theorem starCirc_pow {n : ℕ} (x : AfrComplete n) (m : ℕ) :
    starCirc (x ^ m) = (starCirc x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, starCirc_mul, ih, ← pow_succ']

theorem starCirc_seriesExp {n : ℕ} (x : AfrComplete n) :
    starCirc (seriesExp x) = seriesExp (starCirc x) := by
  ext α
  rw [coeff_starCirc, coeff_seriesExp, coeff_seriesExp, wordLength_wordReverse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← starCirc_pow, coeff_starCirc]
  ring

theorem starCirc_dilation {n : ℕ} (ξ : ℝ) (x : AfrComplete n) :
    starCirc (dilation ξ x) = dilation ξ (starCirc x) := by
  ext α
  rw [coeff_starCirc, coeff_dilation, coeff_dilation, coeff_starCirc, wordLength_wordReverse]
  ring

theorem starCirc_lie {n : ℕ} (x y : AfrComplete n) :
    starCirc ⁅x, y⁆ = -⁅starCirc x, starCirc y⁆ := by
  simp only [AfrComplete.lie_def, map_sub, starCirc_mul, neg_sub]

end Papers.arxiv_2411_11184

