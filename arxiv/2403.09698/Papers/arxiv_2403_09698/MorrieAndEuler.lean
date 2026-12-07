module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Pérez Aparicio, "New
   Generalizations of Morrie's Law and the Euler Product Formula", arXiv:2403.09698 (v2),
   https://arxiv.org/abs/2403.09698v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Morrie's Law, Euler's Sinc Product Formula, and Telescoping Generalizations

This module formalizes Sections 1 and 2 (Equations (1)–(7)) of Carlos A. Pérez Aparicio,
*New Generalizations of Morrie's Law and the Euler Product Formula* (`arXiv:2403.09698v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09698.sin_mul_morrieLaw_complex`,
  `Papers.arxiv_2403_09698.morrieLaw_complex`,
  `Papers.arxiv_2403_09698.sin_mul_morrieLaw_real`,
  `Papers.arxiv_2403_09698.morrieLaw_real`:
  Morrie's cosine-product identity over `ℂ` and `ℝ`.
* `Papers.arxiv_2403_09698.hasProd_cos_two_zpow_complex`,
  `Papers.arxiv_2403_09698.eulerSincProd_hasProd_complex`,
  `Papers.arxiv_2403_09698.eulerSincProd_complex`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_cos_two_zpow_complex`,
  `Papers.arxiv_2403_09698.hasProd_cos_two_zpow_real`,
  `Papers.arxiv_2403_09698.eulerSincProd_hasProd_real`,
  `Papers.arxiv_2403_09698.eulerSincProd_real`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_cos_two_zpow_real`,
  `Papers.arxiv_2403_09698.vieteFormula_hasProd`,
  `Papers.arxiv_2403_09698.vieteFormula`:
  Euler's infinite cosine product for `sinc z` over `ℂ` and `ℝ`, partial-product convergence,
  and Viète's infinite product for `2 / π` at `z = π / 2`.
* `Papers.arxiv_2403_09698.genMorrieLaw_int_complex`,
  `Papers.arxiv_2403_09698.genMorrieLaw_succ_complex`,
  `Papers.arxiv_2403_09698.genMorrieLaw_nat_complex`,
  `Papers.arxiv_2403_09698.genMorrieLaw_int_real`,
  `Papers.arxiv_2403_09698.genMorrieLaw_succ_real`,
  `Papers.arxiv_2403_09698.genMorrieLaw_nat_real`,
  `Papers.arxiv_2403_09698.genMorrieLaw_two_zero_complex`:
  Telescoping $q$-sine-cosecant product generalizations over `ℤ` and `ℕ` indices on `ℂ` and `ℝ`,
  including the inductive step and the $m = 0, q = 2$ specialization.
* `Papers.arxiv_2403_09698.morrieLaw_csc_complex`,
  `Papers.arxiv_2403_09698.morrieLaw_csc_real`:
  Cosecant form of Morrie's law over `ℂ` and `ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2403.09698v2`):
  - Section 1, Equation (1): `sin_mul_morrieLaw_complex`, `morrieLaw_complex`,
    `sin_mul_morrieLaw_real`, `morrieLaw_real`.
  - Section 1, Equation (2) & Viète specialization: `hasProd_cos_two_zpow_complex`,
    `eulerSincProd_hasProd_complex`, `eulerSincProd_complex`,
    `tendsto_prod_range_cos_two_zpow_complex`, `hasProd_cos_two_zpow_real`,
    `eulerSincProd_hasProd_real`, `eulerSincProd_real`, `tendsto_prod_range_cos_two_zpow_real`,
    `vieteFormula_hasProd`, `vieteFormula`.
  - Section 2, Equation (3): `genMorrieLaw_int_complex`, `genMorrieLaw_nat_complex`,
    `genMorrieLaw_int_real`, `genMorrieLaw_nat_real`, `genMorrieLaw_two_zero_complex`.
  - Section 2, Equation (4): `morrieLaw_csc_complex`, `morrieLaw_csc_real`.
  - Section 2, Equations (5)–(7) (inductive step $n \to n + 1$): `genMorrieLaw_succ_complex`,
    `genMorrieLaw_succ_real`, and the inductive proof of `genMorrieLaw_int_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09698

open Filter PaperLib
open scoped Topology

/-! ### Section 1: Morrie's Law -/

/-- Multiplicative form of Morrie's law over `ℂ`, valid without nonvanishing hypotheses on
`Complex.sin α`. -/
theorem sin_mul_morrieLaw_complex (n : ℕ) (α : ℂ) :
    Complex.sin α * (2 ^ n * ∏ k ∈ Finset.range n, Complex.cos (2 ^ k * α)) =
      Complex.sin (2 ^ n * α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    calc
      Complex.sin α *
          (2 ^ n * 2 * ((∏ k ∈ Finset.range n, Complex.cos (2 ^ k * α)) *
            Complex.cos (2 ^ n * α)))
        = 2 * (Complex.sin α * (2 ^ n * ∏ k ∈ Finset.range n, Complex.cos (2 ^ k * α))) *
            Complex.cos (2 ^ n * α) := by ring
      _ = 2 * Complex.sin (2 ^ n * α) * Complex.cos (2 ^ n * α) := by rw [ih]
      _ = Complex.sin (2 * (2 ^ n * α)) := (Complex.sin_two_mul (2 ^ n * α)).symm
      _ = Complex.sin (2 ^ n * 2 * α) := by ring_nf

/-- Morrie's cosine-product identity over `ℂ`. -/
theorem morrieLaw_complex (n : ℕ) {α : ℂ} (hsin : Complex.sin α ≠ 0) :
    2 ^ n * ∏ k ∈ Finset.range n, Complex.cos (2 ^ k * α) =
      Complex.sin (2 ^ n * α) / Complex.sin α := by
  rw [← sin_mul_morrieLaw_complex n α, mul_div_cancel_left₀ _ hsin]

/-- Multiplicative form of Morrie's law over `ℝ`, valid without nonvanishing hypotheses on
`Real.sin α`. -/
theorem sin_mul_morrieLaw_real (n : ℕ) (α : ℝ) :
    Real.sin α * (2 ^ n * ∏ k ∈ Finset.range n, Real.cos (2 ^ k * α)) =
      Real.sin (2 ^ n * α) := by
  exact_mod_cast sin_mul_morrieLaw_complex n (α : ℂ)

/-- Morrie's cosine-product identity over `ℝ`. -/
theorem morrieLaw_real (n : ℕ) {α : ℝ} (hsin : Real.sin α ≠ 0) :
    2 ^ n * ∏ k ∈ Finset.range n, Real.cos (2 ^ k * α) =
      Real.sin (2 ^ n * α) / Real.sin α := by
  rw [← sin_mul_morrieLaw_real n α, mul_div_cancel_left₀ _ hsin]

/-! ### Section 1: Euler's Sinc Product Formula and Viète's Formula -/

private lemma complex_sin_mul_int_eq_zero {w : ℂ} (hw : Complex.sin w = 0) (q : ℤ) :
    Complex.sin (w * (q : ℂ)) = 0 := by
  rw [Complex.sin_eq_zero_iff] at hw ⊢
  obtain ⟨k, rfl⟩ := hw
  exact ⟨k * q, by push_cast; ring⟩

private lemma complex_sin_mul_nat_eq_zero {w : ℂ} (hw : Complex.sin w = 0) (n : ℕ) :
    Complex.sin (n * w) = 0 := by
  simpa [mul_comm] using complex_sin_mul_int_eq_zero hw n

private lemma sin_mul_prod_range_cos_two_zpow (N : ℕ) (z : ℂ) :
    Complex.sin (z / 2 ^ N) *
        (2 ^ N * ∏ k ∈ Finset.range N, Complex.cos (2 ^ (-(k : ℤ) - 1) * z)) =
      Complex.sin z := by
  have hprod :
      ∏ k ∈ Finset.range N, Complex.cos (2 ^ (-(k : ℤ) - 1) * z) =
        ∏ k ∈ Finset.range N, Complex.cos (2 ^ k * (z / 2 ^ N)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    congr 1
    have hcast : ((N - 1 - k : ℕ) : ℤ) = (N : ℤ) - 1 - k := by omega
    rw [hcast]
    have h2 : (2 : ℂ) ^ (-((N : ℤ) - 1 - k) - 1) = (2 : ℂ) ^ k * ((2 : ℂ) ^ N)⁻¹ := by
      have hexp : -((N : ℤ) - 1 - k) - 1 = (k : ℤ) + -(N : ℤ) := by omega
      rw [hexp, zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg, zpow_natCast]
    rw [h2]
    ring
  rw [hprod, sin_mul_morrieLaw_complex N (z / 2 ^ N),
    mul_div_cancel₀ _ (pow_ne_zero N two_ne_zero)]

private lemma tendsto_prod_range_cos_two_zpow_complex_sinc (z : ℂ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, Complex.cos (2 ^ (-(k : ℤ) - 1) * z))
      Filter.atTop (nhds (Complex.sinc z)) := by
  classical
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [Complex.sinc_of_ne_zero hz]
    have htend_arg : Filter.Tendsto (fun N : ℕ ↦ z / (2 : ℂ) ^ N) Filter.atTop (nhds 0) := by
      have hhalf : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℂ) ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
      simpa [div_eq_mul_inv, one_div] using tendsto_const_nhds.mul hhalf
    have htend_sinc :
        Filter.Tendsto (fun N : ℕ ↦ Complex.sinc (z / (2 : ℂ) ^ N)) Filter.atTop (nhds 1) := by
      have hc : Filter.Tendsto Complex.sinc (nhds 0) (nhds (Complex.sinc 0)) :=
        Complex.continuous_sinc.continuousAt
      rw [Complex.sinc_zero] at hc
      exact hc.comp htend_arg
    by_cases h_ne : ∀ N : ℕ, 1 ≤ N → Complex.sin (z / (2 : ℂ) ^ N) ≠ 0
    · have hlim :
          Filter.Tendsto
            (fun N : ℕ ↦ (Complex.sin z / z) * (Complex.sinc (z / (2 : ℂ) ^ N))⁻¹)
            Filter.atTop (nhds (Complex.sin z / z)) := by
        simpa using tendsto_const_nhds.mul (htend_sinc.inv₀ one_ne_zero)
      refine hlim.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩
      dsimp
      have hN : Complex.sin (z / (2 : ℂ) ^ N) ≠ 0 := h_ne N hN1
      have hzw : z / (2 : ℂ) ^ N ≠ 0 := div_ne_zero hz (pow_ne_zero N two_ne_zero)
      rw [Complex.sinc_of_ne_zero hzw, inv_div, ← sin_mul_prod_range_cos_two_zpow N z]
      field_simp [hz, hN, pow_ne_zero N two_ne_zero]
    · push Not at h_ne
      obtain ⟨N₁, hN₁_pos, hsin_N₁⟩ := h_ne
      have hsin_z : Complex.sin z = 0 := by
        have hz_eq : z = ((2 ^ N₁ : ℕ) : ℂ) * (z / (2 : ℂ) ^ N₁) := by
          push_cast
          exact (mul_div_cancel₀ _ (pow_ne_zero N₁ two_ne_zero)).symm
        rw [hz_eq]
        exact complex_sin_mul_nat_eq_zero hsin_N₁ (2 ^ N₁)
      rw [hsin_z, zero_div]
      have hev_ne : ∃ K : ℕ, ∀ M ≥ K, Complex.sin (z / (2 : ℂ) ^ M) ≠ 0 := by
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend_sinc.eventually_ne one_ne_zero)
        refine ⟨K, fun M hMK hsinM ↦ hK M hMK ?_⟩
        have hzw : z / (2 : ℂ) ^ M ≠ 0 := div_ne_zero hz (pow_ne_zero M two_ne_zero)
        rw [Complex.sinc_of_ne_zero hzw, hsinM, zero_div]
      let P : ℕ → Prop := fun N ↦ ∀ M ≥ N, Complex.sin (z / (2 : ℂ) ^ M) ≠ 0
      let M₀ : ℕ := Nat.find (p := P) hev_ne
      have hM₀_spec : P M₀ := Nat.find_spec (p := P) hev_ne
      have hN₁_lt_M₀ : N₁ < M₀ := by
        by_contra hle
        exact hM₀_spec N₁ (not_lt.mp hle) hsin_N₁
      obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, M₀ = m + 1 := ⟨M₀ - 1, by omega⟩
      have hm_lt : m < M₀ := by omega
      have hnot_Pm : ¬ P m := Nat.find_min (p := P) hev_ne hm_lt
      dsimp [P] at hnot_Pm
      push Not at hnot_Pm
      obtain ⟨r, hmr, hsin_r⟩ := hnot_Pm
      have hm_zero : Complex.sin (z / (2 : ℂ) ^ m) = 0 := by
        obtain rfl : r = m := by
          by_contra hne
          exact hM₀_spec r (by omega) hsin_r
        exact hsin_r
      have hm_succ_ne : Complex.sin (z / (2 : ℂ) ^ (m + 1)) ≠ 0 :=
        hM₀_spec (m + 1) (by omega)
      have hcos_zero : Complex.cos (z / (2 : ℂ) ^ (m + 1)) = 0 := by
        have hdouble :
            Complex.sin (z / (2 : ℂ) ^ m) =
              2 * Complex.sin (z / (2 : ℂ) ^ (m + 1)) *
                Complex.cos (z / (2 : ℂ) ^ (m + 1)) := by
          have harg : z / (2 : ℂ) ^ m = 2 * (z / (2 : ℂ) ^ (m + 1)) := by
            rw [pow_succ]
            ring
          rw [harg, Complex.sin_two_mul]
        rw [hm_zero] at hdouble
        rcases mul_eq_zero.mp hdouble.symm with h2sin | hcos
        · rcases mul_eq_zero.mp h2sin with h2 | hsin_m1
          · exact absurd h2 two_ne_zero
          · exact absurd hsin_m1 hm_succ_ne
        · exact hcos
      have hterm_zero : Complex.cos (2 ^ (-(m : ℤ) - 1) * z) = 0 := by
        have harg : (2 : ℂ) ^ (-(m : ℤ) - 1) * z = z / (2 : ℂ) ^ (m + 1) := by
          have hexp : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_neg, zpow_natCast]
          ring
        rw [harg, hcos_zero]
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) hterm_zero).symm

private lemma multipliable_cos_two_zpow_complex (z : ℂ) :
    Multipliable (fun k : ℕ ↦ Complex.cos (2 ^ (-(k : ℤ) - 1) * z)) := by
  have hdecomp :
      (fun k : ℕ ↦ Complex.cos (2 ^ (-(k : ℤ) - 1) * z)) =
        fun k : ℕ ↦ 1 + (Complex.cos (2 ^ (-(k : ℤ) - 1) * z) - 1) := by
    ext k
    ring
  rw [hdecomp]
  refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
  have hsin_eq_sinc : ∀ u : ℂ, Complex.sin u = u * Complex.sinc u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · rw [Complex.sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) ‖z‖).bddAbove_image Complex.continuous_sinc.norm.continuousOn
  have hM0 : 0 ≤ M := by
    have hmem : ‖Complex.sinc 0‖ ∈ (fun u : ℂ ↦ ‖Complex.sinc u‖) '' Metric.closedBall 0 ‖z‖ :=
      ⟨0, Metric.mem_closedBall_self (norm_nonneg z), rfl⟩
    exact le_trans (norm_nonneg _) (hM hmem)
  have hgeom : Summable (fun k : ℕ ↦ 2 * (‖z‖ * M / 4) ^ 2 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
  let u : ℂ := (2 : ℂ) ^ (-(k : ℤ) - 2) * z
  have h2u : 2 * u = (2 : ℂ) ^ (-(k : ℤ) - 1) * z := by
    have hexp : -(k : ℤ) - 1 = 1 + (-(k : ℤ) - 2) := by omega
    rw [hexp, zpow_add₀ two_ne_zero, zpow_one]
    ring
  have hcos_sub : Complex.cos (2 ^ (-(k : ℤ) - 1) * z) - 1 = -2 * Complex.sin u ^ 2 := by
    rw [← h2u, Complex.cos_two_mul]
    have hsq := Complex.cos_sq_add_sin_sq u
    linear_combination 2 * hsq
  rw [hcos_sub, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
  have hu_norm : ‖u‖ = (2 : ℝ) ^ (-(k : ℤ) - 2) * ‖z‖ := by
    simp [u, norm_zpow]
  have hu_mem : u ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
    have hpow_le : (2 : ℝ) ^ (-(k : ℤ) - 2) ≤ 1 := by
      have hexp : -(k : ℤ) - 2 = -((k + 2 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact mul_le_of_le_one_left (norm_nonneg z) hpow_le
  have hsinc_le : ‖Complex.sinc u‖ ≤ M := hM ⟨u, hu_mem, rfl⟩
  have hsin_le : ‖Complex.sin u‖ ≤ (2 : ℝ) ^ (-(k : ℤ) - 2) * ‖z‖ * M := by
    rw [hsin_eq_sinc u, norm_mul, hu_norm]
    exact mul_le_mul_of_nonneg_left hsinc_le (by positivity)
  have hsq_le : ‖Complex.sin u‖ ^ 2 ≤ ((2 : ℝ) ^ (-(k : ℤ) - 2) * ‖z‖ * M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsin_le 2
  have hrhs :
      2 * ((2 : ℝ) ^ (-(k : ℤ) - 2) * ‖z‖ * M) ^ 2 =
        2 * (‖z‖ * M / 4) ^ 2 * (1 / 4 : ℝ) ^ k := by
    have hexp : -(k : ℤ) - 2 = -((k + 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, pow_add]
    have h2k : ((2 : ℝ) ^ k * 2 ^ 2) ^ 2 = (4 : ℝ) ^ k * 16 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [mul_pow, mul_pow, inv_pow, h2k, mul_inv, ← inv_pow, ← one_div (4 : ℝ)]
    ring
  linarith

/-- Unconditional infinite cosine product representation of `Complex.sinc z` on `ℂ`. -/
theorem hasProd_cos_two_zpow_complex (z : ℂ) :
    HasProd (fun k : ℕ ↦ Complex.cos (2 ^ (-(k : ℤ) - 1) * z)) (Complex.sinc z) :=
  (multipliable_cos_two_zpow_complex z).hasProd_iff_tendsto_nat.mpr
    (tendsto_prod_range_cos_two_zpow_complex_sinc z)

/-- Euler's infinite cosine product for `Complex.sin z / z` away from `0` (as `HasProd`). -/
theorem eulerSincProd_hasProd_complex {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun k : ℕ ↦ Complex.cos (2 ^ (-(k : ℤ) - 1) * z)) (Complex.sin z / z) := by
  simpa [Complex.sinc_of_ne_zero hz] using hasProd_cos_two_zpow_complex z

/-- Euler's infinite cosine product for `Complex.sin z / z` away from `0` (as `∏'`). -/
theorem eulerSincProd_complex {z : ℂ} (hz : z ≠ 0) :
    ∏' k : ℕ, Complex.cos (2 ^ (-(k : ℤ) - 1) * z) = Complex.sin z / z :=
  (eulerSincProd_hasProd_complex hz).tprod_eq

/-- Convergence of the finite partial products in Euler's formula over `ℂ`. -/
theorem tendsto_prod_range_cos_two_zpow_complex {z : ℂ} (hz : z ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, Complex.cos (2 ^ (-(k : ℤ) - 1) * z))
      Filter.atTop (nhds (Complex.sin z / z)) :=
  (eulerSincProd_hasProd_complex hz).tendsto_prod_nat

/-- Unconditional infinite cosine product representation of `Real.sinc x` on `ℝ`. -/
theorem hasProd_cos_two_zpow_real (x : ℝ) :
    HasProd (fun k : ℕ ↦ Real.cos (2 ^ (-(k : ℤ) - 1) * x)) (Real.sinc x) := by
  have h := (Complex.continuous_re.tendsto _).comp (hasProd_cos_two_zpow_complex (x : ℂ))
  rw [Complex.sinc_ofReal, Complex.ofReal_re] at h
  refine h.congr fun s ↦ ?_
  dsimp
  have hcast :
      ∏ k ∈ s, Complex.cos (2 ^ (-(k : ℤ) - 1) * (x : ℂ)) =
        ((∏ k ∈ s, Real.cos (2 ^ (-(k : ℤ) - 1) * x) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Euler's infinite cosine product for `Real.sin x / x` away from `0` (as `HasProd`). -/
theorem eulerSincProd_hasProd_real {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun k : ℕ ↦ Real.cos (2 ^ (-(k : ℤ) - 1) * x)) (Real.sin x / x) := by
  simpa [Real.sinc_of_ne_zero hx] using hasProd_cos_two_zpow_real x

/-- Euler's infinite cosine product for `Real.sin x / x` away from `0` (as `∏'`). -/
theorem eulerSincProd_real {x : ℝ} (hx : x ≠ 0) :
    ∏' k : ℕ, Real.cos (2 ^ (-(k : ℤ) - 1) * x) = Real.sin x / x :=
  (eulerSincProd_hasProd_real hx).tprod_eq

/-- Convergence of the finite partial products in Euler's formula over `ℝ`. -/
theorem tendsto_prod_range_cos_two_zpow_real {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, Real.cos (2 ^ (-(k : ℤ) - 1) * x))
      Filter.atTop (nhds (Real.sin x / x)) :=
  (eulerSincProd_hasProd_real hx).tendsto_prod_nat

/-- Viète's infinite product formula for `2 / π`, obtained at `z = π / 2` (as `HasProd`). -/
theorem vieteFormula_hasProd :
    HasProd (fun k : ℕ ↦ Real.cos (Real.pi / 2 ^ (k + 2))) (2 / Real.pi) := by
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have h := eulerSincProd_hasProd_real hpi
  have hlim : Real.sin (Real.pi / 2) / (Real.pi / 2) = 2 / Real.pi := by
    rw [Real.sin_pi_div_two, one_div_div]
  rw [hlim] at h
  refine h.congr_fun fun k ↦ ?_
  congr 1
  have hexp : -(k : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) + 1 := by omega
  rw [hexp, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one]
  ring

/-- Viète's infinite product formula `∏' k, Real.cos (Real.pi / 2 ^ (k + 2)) = 2 / Real.pi`. -/
theorem vieteFormula :
    ∏' k : ℕ, Real.cos (Real.pi / 2 ^ (k + 2)) = 2 / Real.pi :=
  vieteFormula_hasProd.tprod_eq

/-! ### Section 2: Generalized Telescoping Morrie Laws -/

/-- Generalized telescoping $q$-sine-cosecant product identity over natural intervals
`Finset.Ico m n` on `ℂ`. -/
theorem genMorrieLaw_nat_complex {q : ℤ} {m n : ℕ} (hmn : m ≤ n) (hq : q ≠ 0) {z : ℂ}
    (hsin : Complex.sin (z * (q : ℂ) ^ n) ≠ 0) :
    ∏ k ∈ Finset.Ico m n, (q : ℂ) * Complex.sin (z * (q : ℂ) ^ k) *
      (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ =
    (q : ℂ) ^ ((n : ℤ) - m) * Complex.sin (z * (q : ℂ) ^ m) *
      (Complex.sin (z * (q : ℂ) ^ n))⁻¹ := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
  revert hsin
  refine Nat.le_induction ?base ?step n hmn
  · intro hsin
    simp [mul_inv_cancel₀ hsin]
  · intro n hmn ih hsin_succ
    have hsin_n : Complex.sin (z * (q : ℂ) ^ n) ≠ 0 := by
      intro h0
      apply hsin_succ
      rw [pow_succ, ← mul_assoc]
      exact complex_sin_mul_int_eq_zero h0 q
    rw [Finset.prod_Ico_succ_top hmn, ih hsin_n]
    have hexp : ((n + 1 : ℕ) : ℤ) - m = ((n : ℤ) - m) + 1 := by omega
    rw [hexp, zpow_add_one₀ hqC]
    calc
      (q : ℂ) ^ ((n : ℤ) - m) * Complex.sin (z * (q : ℂ) ^ m) *
          (Complex.sin (z * (q : ℂ) ^ n))⁻¹ *
          ((q : ℂ) * Complex.sin (z * (q : ℂ) ^ n) *
            (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹)
        = (q : ℂ) ^ ((n : ℤ) - m) * (q : ℂ) * Complex.sin (z * (q : ℂ) ^ m) *
            ((Complex.sin (z * (q : ℂ) ^ n))⁻¹ * Complex.sin (z * (q : ℂ) ^ n)) *
            (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹ := by ring
      _ = (q : ℂ) ^ ((n : ℤ) - m) * (q : ℂ) * Complex.sin (z * (q : ℂ) ^ m) *
            (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹ := by
          rw [inv_mul_cancel₀ hsin_n, mul_one]

/-- Generalized telescoping $q$-sine-cosecant product identity over integer intervals
`Finset.Ico m n` on `ℂ`. -/
theorem genMorrieLaw_int_complex {q m n : ℤ} (hmn : m ≤ n) (hq : q ≠ 0) {z : ℂ}
    (hsin : Complex.sin (z * (q : ℂ) ^ n) ≠ 0) :
    ∏ k ∈ Finset.Ico m n, (q : ℂ) * Complex.sin (z * (q : ℂ) ^ k) *
      (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ =
    (q : ℂ) ^ (n - m) * Complex.sin (z * (q : ℂ) ^ m) *
      (Complex.sin (z * (q : ℂ) ^ n))⁻¹ := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
  let d : ℕ := (n - m).toNat
  have hd : (d : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
  let w : ℂ := z * (q : ℂ) ^ m
  have hw_pow : ∀ j : ℕ, w * (q : ℂ) ^ j = z * (q : ℂ) ^ (m + (j : ℤ)) := by
    intro j
    rw [← zpow_natCast, zpow_add₀ hqC]
    ring
  have hsin_w : Complex.sin (w * (q : ℂ) ^ d) ≠ 0 := by
    rw [hw_pow d, hd, add_sub_cancel]
    exact hsin
  have h := genMorrieLaw_nat_complex (Nat.zero_le d) hq hsin_w
  have hprod :
      ∏ k ∈ Finset.Ico m n, (q : ℂ) * Complex.sin (z * (q : ℂ) ^ k) *
        (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ =
      ∏ j ∈ Finset.Ico 0 d, (q : ℂ) * Complex.sin (w * (q : ℂ) ^ j) *
        (Complex.sin (w * (q : ℂ) ^ (j + 1)))⁻¹ := by
    refine Finset.prod_bij (fun k _ ↦ (k - m).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨m + (j : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_eq : m + (((k - m).toNat : ℕ) : ℤ) = k := by omega
      have hk1_eq : m + ((((k - m).toNat + 1 : ℕ)) : ℤ) = k + 1 := by omega
      rw [hw_pow, hw_pow, hk_eq, hk1_eq]
  rw [hprod, h, hd, Nat.cast_zero, sub_zero, pow_zero, mul_one, hw_pow d, hd, add_sub_cancel]

/-- Inductive-step form of the generalized telescoping $q$-sine-cosecant product over
`Finset.Ico m (n + 1)` on `ℂ`. -/
theorem genMorrieLaw_succ_complex {q m n : ℤ} (hmn : m ≤ n + 1) (hq : q ≠ 0) {z : ℂ}
    (hsin : Complex.sin (z * (q : ℂ) ^ (n + 1)) ≠ 0) :
    ∏ k ∈ Finset.Ico m (n + 1), (q : ℂ) * Complex.sin (z * (q : ℂ) ^ k) *
      (Complex.sin (z * (q : ℂ) ^ (k + 1)))⁻¹ =
    (q : ℂ) ^ (-m + n + 1) * Complex.sin (z * (q : ℂ) ^ m) *
      (Complex.sin (z * (q : ℂ) ^ (n + 1)))⁻¹ := by
  have hexp : -m + n + 1 = n + 1 - m := by omega
  rw [hexp]
  exact genMorrieLaw_int_complex hmn hq hsin

/-- Generalized telescoping $q$-sine-cosecant product identity over integer intervals
`Finset.Ico m n` on `ℝ`. -/
theorem genMorrieLaw_int_real {q m n : ℤ} (hmn : m ≤ n) (hq : q ≠ 0) {x : ℝ}
    (hsin : Real.sin (x * (q : ℝ) ^ n) ≠ 0) :
    ∏ k ∈ Finset.Ico m n, (q : ℝ) * Real.sin (x * (q : ℝ) ^ k) *
      (Real.sin (x * (q : ℝ) ^ (k + 1)))⁻¹ =
    (q : ℝ) ^ (n - m) * Real.sin (x * (q : ℝ) ^ m) *
      (Real.sin (x * (q : ℝ) ^ n))⁻¹ := by
  apply Complex.ofReal_injective
  have hsinC : Complex.sin ((x : ℂ) * (q : ℂ) ^ n) ≠ 0 := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have h := genMorrieLaw_int_complex hmn hq hsinC
  push_cast
  exact h

/-- Inductive-step form of the generalized telescoping $q$-sine-cosecant product over
`Finset.Ico m (n + 1)` on `ℝ`. -/
theorem genMorrieLaw_succ_real {q m n : ℤ} (hmn : m ≤ n + 1) (hq : q ≠ 0) {x : ℝ}
    (hsin : Real.sin (x * (q : ℝ) ^ (n + 1)) ≠ 0) :
    ∏ k ∈ Finset.Ico m (n + 1), (q : ℝ) * Real.sin (x * (q : ℝ) ^ k) *
      (Real.sin (x * (q : ℝ) ^ (k + 1)))⁻¹ =
    (q : ℝ) ^ (-m + n + 1) * Real.sin (x * (q : ℝ) ^ m) *
      (Real.sin (x * (q : ℝ) ^ (n + 1)))⁻¹ := by
  have hexp : -m + n + 1 = n + 1 - m := by omega
  rw [hexp]
  exact genMorrieLaw_int_real hmn hq hsin

/-- Generalized telescoping $q$-sine-cosecant product identity over natural intervals
`Finset.Ico m n` on `ℝ`. -/
theorem genMorrieLaw_nat_real {q : ℤ} {m n : ℕ} (hmn : m ≤ n) (hq : q ≠ 0) {x : ℝ}
    (hsin : Real.sin (x * (q : ℝ) ^ n) ≠ 0) :
    ∏ k ∈ Finset.Ico m n, (q : ℝ) * Real.sin (x * (q : ℝ) ^ k) *
      (Real.sin (x * (q : ℝ) ^ (k + 1)))⁻¹ =
    (q : ℝ) ^ ((n : ℤ) - m) * Real.sin (x * (q : ℝ) ^ m) *
      (Real.sin (x * (q : ℝ) ^ n))⁻¹ := by
  apply Complex.ofReal_injective
  have hsinC : Complex.sin ((x : ℂ) * (q : ℂ) ^ n) ≠ 0 := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have h := genMorrieLaw_nat_complex hmn hq hsinC
  push_cast
  exact h

/-- Specialization of the generalized telescoping identity to `q = 2` and `m = 0` on `ℂ`. -/
theorem genMorrieLaw_two_zero_complex (n : ℕ) {z : ℂ} (hsin : Complex.sin (2 ^ n * z) ≠ 0) :
    ∏ k ∈ Finset.range n, (2 : ℂ) * Complex.sin (2 ^ k * z) *
      (Complex.sin (2 ^ (k + 1) * z))⁻¹ =
    (2 : ℂ) ^ n * Complex.sin z * (Complex.sin (2 ^ n * z))⁻¹ := by
  have hsin' : Complex.sin (z * ((2 : ℤ) : ℂ) ^ n) ≠ 0 := by
    simpa [mul_comm] using hsin
  have h := genMorrieLaw_nat_complex (q := 2) (Nat.zero_le n) (by decide) hsin'
  simpa [Nat.Ico_zero_eq_range, mul_comm] using h

/-! ### Section 2: Cosecant Form of Morrie's Law -/

/-- Cosecant form of Morrie's law over `ℂ`. -/
theorem morrieLaw_csc_complex (n : ℕ) {z : ℂ} (hsin : Complex.sin z ≠ 0) :
    ∏ k ∈ Finset.range n, Complex.cos (2 ^ k * z) =
      (2 : ℂ) ^ (-(n : ℤ)) * (Complex.sin z)⁻¹ * Complex.sin (2 ^ n * z) := by
  have h := morrieLaw_complex n hsin
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  calc
    ∏ k ∈ Finset.range n, Complex.cos (2 ^ k * z)
      = (2 : ℂ) ^ (-(n : ℤ)) * (2 ^ n * ∏ k ∈ Finset.range n, Complex.cos (2 ^ k * z)) := by
          rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2, one_mul]
    _ = (2 : ℂ) ^ (-(n : ℤ)) * (Complex.sin (2 ^ n * z) / Complex.sin z) := by rw [h]
    _ = (2 : ℂ) ^ (-(n : ℤ)) * (Complex.sin z)⁻¹ * Complex.sin (2 ^ n * z) := by ring

/-- Cosecant form of Morrie's law over `ℝ`. -/
theorem morrieLaw_csc_real (n : ℕ) {z : ℝ} (hsin : Real.sin z ≠ 0) :
    ∏ k ∈ Finset.range n, Real.cos (2 ^ k * z) =
      (2 : ℝ) ^ (-(n : ℤ)) * (Real.sin z)⁻¹ * Real.sin (2 ^ n * z) := by
  apply Complex.ofReal_injective
  have hsinC : Complex.sin (z : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have h := morrieLaw_csc_complex n hsinC
  push_cast
  exact h

end Papers.arxiv_2403_09698
