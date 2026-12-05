module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.HillVariationOrbit

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fourth-Order Small-m Asymptotics of Hill's Variation Orbit

This module establishes the fourth-order small-`m` Taylor expansions of the HVO scale factor
`a_0(m) / m^(2/3)`, gravitational mass-scale ratio `hvoMassScaleRatio`, Fourier-series coefficients
`b_n(m)`, and uniform spatial variation orbit `hillVariationOrbit τ m` (`arXiv:2402.19181`).

## Main declarations

- **Scale and mass-ratio expansions**: `isBigO_hvoScaleA0_div_rpow`, `isBigO_hvoMassScaleRatio`.
- **Fourier-coefficient expansions**: `isBigO_hvoCoeffB_neg_one`, `isBigO_hvoCoeffB_one`,
  `isBigO_hvoCoeffB_of_ne`, `isBigO_hvoCoeffB_of_mem`.
- **Uniform variation-orbit expansion**: `exists_norm_hillVariationOrbit_sub_le`,
  `isBigO_hillVariationOrbit`.

## Source correspondence

- `3_1_EHEM.tex`: small-`m` power series of HVO coefficients and
  variation orbit (lines 1-23, 55-130).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19181

/-! ### Fourth-order small-$m$ asymptotic expansions -/

section Asymptotics

private lemma isBigO_mul_pow_four_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    (fun m ↦ f m * m ^ 4) =O[nhds 0] (fun m ↦ m ^ 4) := by
  simpa using (hf.tendsto.isBigO_one ℝ).mul (Asymptotics.isBigO_refl (fun m : ℝ ↦ m ^ 4) (nhds 0))

private lemma isBigO_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, f i =O[nhds 0] (fun m ↦ m ^ 4)) :
    (fun m ↦ ∑ i ∈ s, f i m) =O[nhds 0] (fun m ↦ m ^ 4) :=
  (Asymptotics.IsBigO.sum (s := s) h).congr'
    (Filter.Eventually.of_forall fun m ↦ Finset.sum_apply m s f) Filter.EventuallyEq.rfl

private lemma isBigO_cubic_div_one_sub_cube (a b c : ℝ) {f : ℝ → ℝ}
    (hf : ∀ m : ℝ, 3 - m ≠ 0 → 1 - m / 3 ≠ 0 →
      f m = ((a + b * m + c * m ^ 2) / (1 - m / 3) ^ 3) * m ^ 4) :
    f =O[nhds 0] (fun m ↦ m ^ 4) := by
  let R : ℝ → ℝ := fun m ↦ (a + b * m + c * m ^ 2) / (1 - m / 3) ^ 3
  have hR : ContinuousAt R 0 := by
    have hn : ContinuousAt (fun m : ℝ ↦ a + b * m + c * m ^ 2) 0 := by fun_prop
    have hd : ContinuousAt (fun m : ℝ ↦ (1 - m / 3) ^ 3) 0 := by fun_prop
    exact hn.div hd (by norm_num)
  refine (isBigO_mul_pow_four_of_continuousAt hR).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 3)] with m hm
  have h3m : 3 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  have hden : 1 - m / 3 ≠ 0 := by
    intro h0
    apply hm
    linarith
  exact (hf m h3m hden).symm

private lemma isBigO_hvoParamM_pow {p : ℕ} (hp : 4 ≤ p) :
    (fun m ↦ hvoParamM m ^ p) =O[nhds 0] (fun m ↦ m ^ 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  let g : ℝ → ℝ := fun m ↦ (1 - m / 3)⁻¹ ^ (4 + k) * m ^ k
  have hg : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun m : ℝ ↦ 1 - m / 3) 0 := by fun_prop
    exact ((h1.inv₀ (by norm_num)).pow (4 + k)).mul (continuousAt_id.pow k)
  refine (isBigO_mul_pow_four_of_continuousAt hg).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0 : ℝ) ≠ 3)] with m hm
  have hden : 1 - m / 3 ≠ 0 := by
    intro h0
    apply hm
    linarith
  simp only [g, hvoParamM_def, div_eq_mul_inv]
  ring

private lemma isBigO_pow_sub_pow_of_isBigO {f g : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (hfg : (fun m ↦ f m - g m) =O[nhds 0] (fun m ↦ m ^ 4)) :
    (fun m ↦ f m ^ 3 - g m ^ 3) =O[nhds 0] (fun m ↦ m ^ 4) := by
  have hq : ContinuousAt (fun m ↦ f m ^ 2 + f m * g m + g m ^ 2) 0 :=
    ((hf.pow 2).add (hf.mul hg)).add (hg.pow 2)
  have hprod : (fun m ↦ (f m - g m) * (f m ^ 2 + f m * g m + g m ^ 2))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
    simpa using hfg.mul (hq.tendsto.isBigO_one ℝ)
  refine hprod.congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun m ↦ by ring

private lemma isBigO_hvoPolyD_sub_cubic :
    (fun m ↦ hvoPolyD (hvoParamM m) -
        (1 - (8 / 9 : ℝ) * m + (85 / 162 : ℝ) * m ^ 2 - (283 / 2187 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  let P3 : ℝ → ℝ := fun M ↦
    1 - (8 / 9 : ℝ) * M + (133 / 162 : ℝ) * M ^ 2 - (1264 / 2187 : ℝ) * M ^ 3
  have htail : (fun m ↦ hvoPolyD (hvoParamM m) - P3 (hvoParamM m)) =O[nhds 0] (fun m ↦ m ^ 4) := by
    have heq : ∀ m, hvoPolyD (hvoParamM m) - P3 (hvoParamM m) =
        ∑ k ∈ Finset.Icc (4 : ℕ) 9, hvoCoeffD k * hvoParamM m ^ k := by
      intro m
      rw [hvoPolyD_def]
      simp only [P3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        show Finset.Icc (4 : ℕ) 9 = {4, 5, 6, 7, 8, 9} by decide,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        not_false_eq_true, or_self, Finset.sum_singleton, hvoCoeffD_zero, hvoCoeffD_one,
        hvoCoeffD_two, hvoCoeffD_three]
      ring
    simp_rw [heq]
    exact isBigO_fun_sum (Finset.Icc (4 : ℕ) 9) _ fun k hk ↦
      (isBigO_hvoParamM_pow (Finset.mem_Icc.mp hk).1).const_mul_left (hvoCoeffD k)
  have hP3 : (fun m ↦ P3 (hvoParamM m) -
      (1 - (8 / 9 : ℝ) * m + (85 / 162 : ℝ) * m ^ 2 - (283 / 2187 : ℝ) * m ^ 3))
        =O[nhds 0] (fun m ↦ m ^ 4) := by
    refine isBigO_cubic_div_one_sub_cube (-(1475 / 4374 : ℝ)) (821 / 13122 : ℝ)
      (-(283 / 59049 : ℝ)) fun m h3m hden ↦ ?_
    simp only [P3, hvoParamM_def]
    field_simp
    ring
  simpa [sub_add_sub_cancel] using htail.add hP3

private lemma isBigO_hvoPolyD_cube_sub :
    (fun m ↦ (hvoPolyD (hvoParamM m)) ^ 3 -
        (1 - (8 / 3 : ℝ) * m + (71 / 18 : ℝ) * m ^ 2 - (35 / 9 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  let D3 : ℝ → ℝ := fun m ↦
    1 - (8 / 9 : ℝ) * m + (85 / 162 : ℝ) * m ^ 2 - (283 / 2187 : ℝ) * m ^ 3
  have hM : ContinuousAt hvoParamM 0 := (hasDerivAt_hvoParamM (by norm_num)).continuousAt
  have hD_cont : ContinuousAt (fun m ↦ hvoPolyD (hvoParamM m)) 0 :=
    ((hasDerivAt_hvoPolyD (hvoParamM 0)).continuousAt).comp hM
  have hD3_cont : ContinuousAt D3 0 := by fun_prop
  have hcube1 := isBigO_pow_sub_pow_of_isBigO hD_cont hD3_cont isBigO_hvoPolyD_sub_cubic
  have hcube2 : (fun m ↦ (D3 m) ^ 3 -
      (1 - (8 / 3 : ℝ) * m + (71 / 18 : ℝ) * m ^ 2 - (35 / 9 : ℝ) * m ^ 3))
        =O[nhds 0] (fun m ↦ m ^ 4) := by
    let U : ℝ → ℝ := fun m ↦
      (72427 / 26244 : ℝ) - (85517 / 59049 : ℝ) * m + (7101647 / 12754584 : ℝ) * m ^ 2 -
        (8696873 / 57395628 : ℝ) * m ^ 3 + (6807565 / 258280326 : ℝ) * m ^ 4 -
        (22665187 / 10460353203 : ℝ) * m ^ 5
    have hU : ContinuousAt U 0 := by fun_prop
    refine (isBigO_mul_pow_four_of_continuousAt hU).congr' ?_ Filter.EventuallyEq.rfl
    refine Filter.Eventually.of_forall fun m ↦ ?_
    simp only [D3, U]
    ring
  simpa [sub_add_sub_cancel] using hcube1.add hcube2

/-- Fourth-order small-$m$ expansion of $a_0(m) / m^{2/3}$ as $m \to 0^+$:
$a_0(m) / m^{2/3} = 1 - \frac{2}{3} m + \frac{7}{18} m^2 - \frac{4}{81} m^3 + O(m^4)$. -/
theorem isBigO_hvoScaleA0_div_rpow :
    (fun m ↦ hvoScaleA0 m / m ^ ((2 : ℝ) / 3) -
        (1 - (2 / 3 : ℝ) * m + (7 / 18 : ℝ) * m ^ 2 - (4 / 81 : ℝ) * m ^ 3))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun m ↦ m ^ 4) := by
  let f : ℝ → ℝ := fun m ↦ (1 - m / 3) ^ (-(2 : ℝ) / 3) * hvoPolyD (hvoParamM m)
  let Q : ℝ → ℝ := fun m ↦
    1 - (2 / 3 : ℝ) * m + (7 / 18 : ℝ) * m ^ 2 - (4 / 81 : ℝ) * m ^ 3
  have hf_cont : ContinuousAt f 0 := by
    have hbase : ContinuousAt (fun m : ℝ ↦ 1 - m / 3) 0 := by fun_prop
    have hrpow : ContinuousAt (fun m : ℝ ↦ (1 - m / 3) ^ (-(2 : ℝ) / 3)) 0 :=
      hbase.rpow_const (Or.inl (by norm_num))
    have hM : ContinuousAt hvoParamM 0 := (hasDerivAt_hvoParamM (by norm_num)).continuousAt
    have hD : ContinuousAt (fun m ↦ hvoPolyD (hvoParamM m)) 0 :=
      ((hasDerivAt_hvoPolyD (hvoParamM 0)).continuousAt).comp hM
    exact hrpow.mul hD
  have hQ_cont : ContinuousAt Q 0 := by fun_prop
  have hcube_diff : (fun m ↦ f m ^ 3 - Q m ^ 3) =O[nhds 0] (fun m ↦ m ^ 4) := by
    let C3 : ℝ → ℝ := fun m ↦
      1 - (8 / 3 : ℝ) * m + (71 / 18 : ℝ) * m ^ 2 - (35 / 9 : ℝ) * m ^ 3
    have h1 : (fun m ↦ (1 - m / 3) ^ 2 * Q m ^ 3 - C3 m) =O[nhds 0] (fun m ↦ m ^ 4) := by
      let B : ℝ → ℝ := fun m ↦
        (901 / 324 : ℝ) - (361 / 243 : ℝ) * m + (10415 / 17496 : ℝ) * m ^ 2 -
          (4627 / 26244 : ℝ) * m ^ 3 + (5813 / 157464 : ℝ) * m ^ 4 -
          (2683 / 531441 : ℝ) * m ^ 5 + (632 / 1594323 : ℝ) * m ^ 6 -
          (64 / 4782969 : ℝ) * m ^ 7
      have hB : ContinuousAt B 0 := by fun_prop
      refine (isBigO_mul_pow_four_of_continuousAt hB).congr' ?_ Filter.EventuallyEq.rfl
      refine Filter.Eventually.of_forall fun m ↦ ?_
      simp only [Q, C3, B]
      ring
    have h2 : (fun m ↦ (hvoPolyD (hvoParamM m)) ^ 3 - (1 - m / 3) ^ 2 * Q m ^ 3)
        =O[nhds 0] (fun m ↦ m ^ 4) := by
      refine (isBigO_hvoPolyD_cube_sub.sub h1).congr' ?_ Filter.EventuallyEq.rfl
      exact Filter.Eventually.of_forall fun m ↦ by simp only [C3]; ring
    have hinv : ContinuousAt (fun m : ℝ ↦ ((1 - m / 3) ^ 2)⁻¹) 0 := by
      have hsq : ContinuousAt (fun m : ℝ ↦ (1 - m / 3) ^ 2) 0 := by fun_prop
      exact hsq.inv₀ (by norm_num)
    have h3 : (fun m ↦ ((1 - m / 3) ^ 2)⁻¹ *
        ((hvoPolyD (hvoParamM m)) ^ 3 - (1 - m / 3) ^ 2 * Q m ^ 3))
          =O[nhds 0] (fun m ↦ m ^ 4) := by
      simpa using (hinv.tendsto.isBigO_one ℝ).mul h2
    refine h3.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 3)] with m hm
    have hm_lt : m < 3 := hm
    have hpos : 0 < 1 - m / 3 := by linarith
    have hr3 : ((1 - m / 3) ^ (-(2 : ℝ) / 3)) ^ 3 = ((1 - m / 3) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      have hexp : -(2 : ℝ) / 3 * (3 : ℕ) = (-2 : ℤ) := by norm_num
      rw [hexp, Real.rpow_intCast, zpow_neg, zpow_two, sq]
    simp only [f, mul_pow, hr3]
    field_simp [hpos.ne']
  have hden_cont : ContinuousAt (fun m ↦ (f m ^ 2 + f m * Q m + Q m ^ 2)⁻¹) 0 := by
    have hsum : ContinuousAt (fun m ↦ f m ^ 2 + f m * Q m + Q m ^ 2) 0 :=
      ((hf_cont.pow 2).add (hf_cont.mul hQ_cont)).add (hQ_cont.pow 2)
    have hval : f 0 ^ 2 + f 0 * Q 0 + Q 0 ^ 2 ≠ 0 := by
      simp [f, Q]
      norm_num
    exact hsum.inv₀ hval
  have hfQ : (fun m ↦ f m - Q m) =O[nhds 0] (fun m ↦ m ^ 4) := by
    have hprod : (fun m ↦ (f m ^ 2 + f m * Q m + Q m ^ 2)⁻¹ * (f m ^ 3 - Q m ^ 3))
        =O[nhds 0] (fun m ↦ m ^ 4) := by
      simpa using (hden_cont.tendsto.isBigO_one ℝ).mul hcube_diff
    refine hprod.congr' ?_ Filter.EventuallyEq.rfl
    have hne : ∀ᶠ m in nhds 0, f m ^ 2 + f m * Q m + Q m ^ 2 ≠ 0 := by
      have hsum : ContinuousAt (fun m ↦ f m ^ 2 + f m * Q m + Q m ^ 2) 0 :=
        ((hf_cont.pow 2).add (hf_cont.mul hQ_cont)).add (hQ_cont.pow 2)
      refine hsum.eventually_ne ?_
      simp [f, Q]
      norm_num
    filter_upwards [hne] with m hm
    rw [← div_eq_inv_mul, div_eq_iff hm]
    ring
  refine (hfQ.mono nhdsWithin_le_nhds).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3)] with m hm
  have hm_pos : 0 < m := hm.1
  have hden_pos : 0 < 1 - m / 3 := by linarith [hm.2]
  have hm_rpow_ne : m ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hrpow : hvoFactorG0 (hvoParamM m) / m ^ ((2 : ℝ) / 3) = (1 - m / 3) ^ (-(2 : ℝ) / 3) := by
    rw [hvoFactorG0_def, hvoParamM_def, Real.div_rpow hm_pos.le hden_pos.le,
      div_right_comm, div_self hm_rpow_ne, one_div, ← Real.rpow_neg hden_pos.le, neg_div]
  simp only [f, Q, hvoScaleA0_def]
  rw [mul_comm (hvoFactorG0 _), mul_div_assoc, hrpow, mul_comm]

/-- Fourth-order small-$m$ expansion of `hvoMassScaleRatio m` (note the $m^3$ coefficient vanishes
identically):
$\mathrm{hvoMassScaleRatio}(m) = 1 + 2 m + \frac{3}{2} m^2 + O(m^4)$. -/
theorem isBigO_hvoMassScaleRatio :
    (fun m ↦ hvoMassScaleRatio m - (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  let C3 : ℝ → ℝ := fun m ↦
    1 - (8 / 3 : ℝ) * m + (71 / 18 : ℝ) * m ^ 2 - (35 / 9 : ℝ) * m ^ 3
  have h1 : (fun m ↦ (1 - m / 3) ^ 2 - (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * C3 m)
      =O[nhds 0] (fun m ↦ m ^ 4) := by
    let V : ℝ → ℝ := fun m ↦ (67 / 36 : ℝ) + (35 / 6 : ℝ) * m
    have hV : ContinuousAt V 0 := by fun_prop
    refine (isBigO_mul_pow_four_of_continuousAt hV).congr' ?_ Filter.EventuallyEq.rfl
    refine Filter.Eventually.of_forall fun m ↦ ?_
    simp only [C3, V]
    ring
  have hpoly_cont : ContinuousAt (fun m : ℝ ↦ 1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) 0 := by fun_prop
  have h2 : (fun m ↦ (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) *
      (C3 m - (hvoPolyD (hvoParamM m)) ^ 3)) =O[nhds 0] (fun m ↦ m ^ 4) := by
    simpa using (hpoly_cont.tendsto.isBigO_one ℝ).mul isBigO_hvoPolyD_cube_sub.neg_left
  have hnum : (fun m ↦ (1 - m / 3) ^ 2 -
      (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (hvoPolyD (hvoParamM m)) ^ 3)
        =O[nhds 0] (fun m ↦ m ^ 4) := by
    refine (h1.add h2).congr' ?_ Filter.EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun m ↦ by ring
  have hM : ContinuousAt hvoParamM 0 := (hasDerivAt_hvoParamM (by norm_num)).continuousAt
  have hD3_cont : ContinuousAt (fun m ↦ (hvoPolyD (hvoParamM m)) ^ 3) 0 :=
    (((hasDerivAt_hvoPolyD (hvoParamM 0)).continuousAt).comp hM).pow 3
  have hD3_zero_ne : (hvoPolyD (hvoParamM 0)) ^ 3 ≠ 0 := by simp
  have hinv_cont : ContinuousAt (fun m ↦ ((hvoPolyD (hvoParamM m)) ^ 3)⁻¹) 0 :=
    hD3_cont.inv₀ hD3_zero_ne
  have hprod : (fun m ↦ ((hvoPolyD (hvoParamM m)) ^ 3)⁻¹ *
      ((1 - m / 3) ^ 2 - (1 + 2 * m + (3 / 2 : ℝ) * m ^ 2) * (hvoPolyD (hvoParamM m)) ^ 3))
        =O[nhds 0] (fun m ↦ m ^ 4) := by
    simpa using (hinv_cont.tendsto.isBigO_one ℝ).mul hnum
  refine hprod.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hD3_cont.eventually_ne hD3_zero_ne] with m hm
  rw [hvoMassScaleRatio_def, ← div_eq_inv_mul, sub_div, mul_div_cancel_right₀ _ hm]

/-- Fourth-order small-$m$ expansion of $b_{-1}(m)$:
$b_{-1}(m) = -\frac{19}{16} m^2 - \frac{5}{3} m^3 + O(m^4)$. -/
theorem isBigO_hvoCoeffB_neg_one :
    (fun m ↦ hvoCoeffB (-1) m - (-(19 / 16 : ℝ) * m ^ 2 - (5 / 3 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  let P_m1 : ℝ → ℝ := fun M ↦ -(19 / 16 : ℝ) * M ^ 2 - (7 / 8 : ℝ) * M ^ 3
  have htail : (fun m ↦ hvoCoeffB (-1) m - P_m1 (hvoParamM m)) =O[nhds 0] (fun m ↦ m ^ 4) := by
    have heq : ∀ m, hvoCoeffB (-1) m - P_m1 (hvoParamM m) =
        ∑ k ∈ Finset.Icc (4 : ℕ) 9, hvoCoeffC (-1) k * hvoParamM m ^ k := by
      intro m
      rw [hvoCoeffB_def]
      simp only [P_m1, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        show Finset.Icc (4 : ℕ) 9 = {4, 5, 6, 7, 8, 9} by decide,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        not_false_eq_true, or_self, Finset.sum_singleton, hvoCoeffC_zero_right,
        hvoCoeffC_one_right, hvoCoeffC_neg_one_two, hvoCoeffC_neg_one_three]
      ring
    simp_rw [heq]
    exact isBigO_fun_sum (Finset.Icc (4 : ℕ) 9) _ fun k hk ↦
      (isBigO_hvoParamM_pow (Finset.mem_Icc.mp hk).1).const_mul_left (hvoCoeffC (-1) k)
  have hhead : (fun m ↦ P_m1 (hvoParamM m) - (-(19 / 16 : ℝ) * m ^ 2 - (5 / 3 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
    refine isBigO_cubic_div_one_sub_cube (-(61 / 48 : ℝ)) (221 / 432 : ℝ) (-(5 / 81 : ℝ))
      fun m h3m hden ↦ ?_
    simp only [P_m1, hvoParamM_def]
    field_simp
    ring
  simpa [sub_add_sub_cancel] using htail.add hhead

/-- Fourth-order small-$m$ expansion of $b_1(m)$:
$b_1(m) = \frac{3}{16} m^2 + \frac{1}{2} m^3 + O(m^4)$. -/
theorem isBigO_hvoCoeffB_one :
    (fun m ↦ hvoCoeffB 1 m - ((3 / 16 : ℝ) * m ^ 2 + (1 / 2 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  let P_1 : ℝ → ℝ := fun M ↦ (3 / 16 : ℝ) * M ^ 2 + (3 / 8 : ℝ) * M ^ 3
  have htail : (fun m ↦ hvoCoeffB 1 m - P_1 (hvoParamM m)) =O[nhds 0] (fun m ↦ m ^ 4) := by
    have heq : ∀ m, hvoCoeffB 1 m - P_1 (hvoParamM m) =
        ∑ k ∈ Finset.Icc (4 : ℕ) 9, hvoCoeffC 1 k * hvoParamM m ^ k := by
      intro m
      rw [hvoCoeffB_def]
      simp only [P_1, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        show Finset.Icc (4 : ℕ) 9 = {4, 5, 6, 7, 8, 9} by decide,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        not_false_eq_true, or_self, Finset.sum_singleton, hvoCoeffC_zero_right,
        hvoCoeffC_one_right, hvoCoeffC_one_two, hvoCoeffC_one_three]
      ring
    simp_rw [heq]
    exact isBigO_fun_sum (Finset.Icc (4 : ℕ) 9) _ fun k hk ↦
      (isBigO_hvoParamM_pow (Finset.mem_Icc.mp hk).1).const_mul_left (hvoCoeffC 1 k)
  have hhead : (fun m ↦ P_1 (hvoParamM m) - ((3 / 16 : ℝ) * m ^ 2 + (1 / 2 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
    refine isBigO_cubic_div_one_sub_cube (7 / 16 : ℝ) (-(23 / 144 : ℝ)) (1 / 54 : ℝ)
      fun m h3m hden ↦ ?_
    simp only [P_1, hvoParamM_def]
    field_simp
    ring
  simpa [sub_add_sub_cancel] using htail.add hhead

/-- For every integer harmonic index $n \notin \{-1, 1\}$, $b_n(m) = O(m^4)$ as $m \to 0$. -/
theorem isBigO_hvoCoeffB_of_ne {n : ℤ} (hn1 : n ≠ -1) (hn2 : n ≠ 1) :
    hvoCoeffB n =O[nhds 0] (fun m ↦ m ^ 4) := by
  have heq : hvoCoeffB n = fun m ↦
      ∑ k ∈ Finset.Icc (4 : ℕ) 9, hvoCoeffC n k * hvoParamM m ^ k := by
    ext m
    rw [hvoCoeffB_def]
    have hc0 := hvoCoeffC_eq_zero_of_lt_four hn1 hn2 (p := 0) (by omega)
    have hc1 := hvoCoeffC_eq_zero_of_lt_four hn1 hn2 (p := 1) (by omega)
    have hc2 := hvoCoeffC_eq_zero_of_lt_four hn1 hn2 (p := 2) (by omega)
    have hc3 := hvoCoeffC_eq_zero_of_lt_four hn1 hn2 (p := 3) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      show Finset.Icc (4 : ℕ) 9 = {4, 5, 6, 7, 8, 9} by decide,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      not_false_eq_true, or_self, Finset.sum_singleton, hc0, hc1, hc2, hc3]
    ring
  rw [heq]
  exact isBigO_fun_sum (Finset.Icc (4 : ℕ) 9) _ fun k hk ↦
    (isBigO_hvoParamM_pow (Finset.mem_Icc.mp hk).1).const_mul_left (hvoCoeffC n k)

/-- For every $n \in \{-4, -3, -2, 2, 3, 4\}$, $b_n(m) = O(m^4)$ as $m \to 0$. -/
theorem isBigO_hvoCoeffB_of_mem {n : ℤ}
    (hn : n ∈ ({-4, -3, -2, 2, 3, 4} : Finset ℤ)) :
    hvoCoeffB n =O[nhds 0] (fun m ↦ m ^ 4) := by
  fin_cases hn <;> exact isBigO_hvoCoeffB_of_ne (by decide) (by decide)

private lemma abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _

/-- Uniform-in-$\tau$ fourth-order bound on Hill's variation orbit near $m = 0$: there exists
$C > 0$ such that eventually as $m \to 0$, for all $\tau \in \mathbb{R}$,
$\|\bar{\bm{\rho}}(\tau, m) - m^2 [-\cos 2\tau, \frac{11}{8}\sin 2\tau, 0]^T
  - m^3 [-\frac{7}{6}\cos 2\tau, \frac{13}{6}\sin 2\tau, 0]^T\| \le C m^4$. -/
theorem exists_norm_hillVariationOrbit_sub_le :
    ∃ C > 0, ∀ᶠ m in nhds 0, ∀ τ : ℝ,
      ‖hillVariationOrbit τ m -
          (m ^ 2 • !₂[-Real.cos (2 * τ), (11 / 8 : ℝ) * Real.sin (2 * τ), 0] +
            m ^ 3 • !₂[-(7 / 6 : ℝ) * Real.cos (2 * τ), (13 / 6 : ℝ) * Real.sin (2 * τ), 0])‖ ≤
        C * m ^ 4 := by
  have hsum1 : (fun m ↦ (hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
    refine (isBigO_hvoCoeffB_one.add isBigO_hvoCoeffB_neg_one).congr' ?_ Filter.EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun m ↦ by ring
  have hdiff1 : (fun m ↦ (hvoCoeffB 1 m - hvoCoeffB (-1) m) -
      ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)) =O[nhds 0] (fun m ↦ m ^ 4) := by
    refine (isBigO_hvoCoeffB_one.sub isBigO_hvoCoeffB_neg_one).congr' ?_ Filter.EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun m ↦ by ring
  have h2p := isBigO_hvoCoeffB_of_ne (n := 2) (by decide) (by decide)
  have h2m := isBigO_hvoCoeffB_of_ne (n := -2) (by decide) (by decide)
  have h3p := isBigO_hvoCoeffB_of_ne (n := 3) (by decide) (by decide)
  have h3m := isBigO_hvoCoeffB_of_ne (n := -3) (by decide) (by decide)
  have h4p := isBigO_hvoCoeffB_of_ne (n := 4) (by decide) (by decide)
  have h4m := isBigO_hvoCoeffB_of_ne (n := -4) (by decide) (by decide)
  let err : ℝ → ℝ := fun m ↦
    |(hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3)| +
      |(hvoCoeffB 1 m - hvoCoeffB (-1) m) - ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)| +
      2 * (|hvoCoeffB 2 m| + |hvoCoeffB (-2) m| + |hvoCoeffB 3 m| + |hvoCoeffB (-3) m| +
        |hvoCoeffB 4 m| + |hvoCoeffB (-4) m|)
  have herr : err =O[nhds 0] (fun m ↦ m ^ 4) := by
    have htail := (((((h2p.norm_left.add h2m.norm_left).add h3p.norm_left).add
      h3m.norm_left).add h4p.norm_left).add h4m.norm_left).const_mul_left 2
    simpa [err, Real.norm_eq_abs, add_assoc] using
      (hsum1.norm_left.add hdiff1.norm_left).add htail
  obtain ⟨C, hC_pos, hC_ev⟩ := Asymptotics.isBigO_iff'.mp herr
  refine ⟨C * 2, by positivity, ?_⟩
  filter_upwards [hC_ev] with m hm τ
  let dx : ℝ := hillVariationOrbit τ m 0 -
    (-m ^ 2 * Real.cos (2 * τ) - (7 / 6 : ℝ) * m ^ 3 * Real.cos (2 * τ))
  let dy : ℝ := hillVariationOrbit τ m 1 -
    ((11 / 8 : ℝ) * m ^ 2 * Real.sin (2 * τ) + (13 / 6 : ℝ) * m ^ 3 * Real.sin (2 * τ))
  have hvec : hillVariationOrbit τ m -
      (m ^ 2 • !₂[-Real.cos (2 * τ), (11 / 8 : ℝ) * Real.sin (2 * τ), 0] +
        m ^ 3 • !₂[-(7 / 6 : ℝ) * Real.cos (2 * τ), (13 / 6 : ℝ) * Real.sin (2 * τ), 0]) =
      dx • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        dy • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp [dx, dy] <;> ring
  have hnorm_e0 : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hnorm_e1 : ‖(!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hdx_le : |dx| ≤
      |(hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3)| +
        (|hvoCoeffB 2 m| + |hvoCoeffB (-2) m| + |hvoCoeffB 3 m| + |hvoCoeffB (-3) m| +
          |hvoCoeffB 4 m| + |hvoCoeffB (-4) m|) := by
    have hdx_eq : dx =
        ((hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3)) *
          Real.cos (2 * τ) +
        (hvoCoeffB 2 m + hvoCoeffB (-2) m) * Real.cos (2 * (2 : ℝ) * τ) +
        (hvoCoeffB 3 m + hvoCoeffB (-3) m) * Real.cos (2 * (3 : ℝ) * τ) +
        (hvoCoeffB 4 m + hvoCoeffB (-4) m) * Real.cos (2 * (4 : ℝ) * τ) := by
      simp only [dx, hillVariationOrbit_apply_zero,
        show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        not_false_eq_true, or_self, Finset.sum_singleton]
      push_cast
      rw [mul_one]
      ring
    rw [hdx_eq]
    refine (abs_add_four_le _ _ _ _).trans ?_
    have hc1 : |((hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3)) *
        Real.cos (2 * τ)| ≤
        |(hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hc2 : |(hvoCoeffB 2 m + hvoCoeffB (-2) m) * Real.cos (2 * (2 : ℝ) * τ)| ≤
        |hvoCoeffB 2 m| + |hvoCoeffB (-2) m| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (abs_add_le _ _)
    have hc3 : |(hvoCoeffB 3 m + hvoCoeffB (-3) m) * Real.cos (2 * (3 : ℝ) * τ)| ≤
        |hvoCoeffB 3 m| + |hvoCoeffB (-3) m| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (abs_add_le _ _)
    have hc4 : |(hvoCoeffB 4 m + hvoCoeffB (-4) m) * Real.cos (2 * (4 : ℝ) * τ)| ≤
        |hvoCoeffB 4 m| + |hvoCoeffB (-4) m| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (abs_add_le _ _)
    calc
      _ ≤ |(hvoCoeffB 1 m + hvoCoeffB (-1) m) - (-m ^ 2 - (7 / 6 : ℝ) * m ^ 3)| +
          (|hvoCoeffB 2 m| + |hvoCoeffB (-2) m|) +
          (|hvoCoeffB 3 m| + |hvoCoeffB (-3) m|) +
          (|hvoCoeffB 4 m| + |hvoCoeffB (-4) m|) :=
        add_le_add (add_le_add (add_le_add hc1 hc2) hc3) hc4
      _ = _ := by ring
  have hdy_le : |dy| ≤
      |(hvoCoeffB 1 m - hvoCoeffB (-1) m) - ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)| +
        (|hvoCoeffB 2 m| + |hvoCoeffB (-2) m| + |hvoCoeffB 3 m| + |hvoCoeffB (-3) m| +
          |hvoCoeffB 4 m| + |hvoCoeffB (-4) m|) := by
    have hdy_eq : dy =
        ((hvoCoeffB 1 m - hvoCoeffB (-1) m) - ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)) *
          Real.sin (2 * τ) +
        (hvoCoeffB 2 m - hvoCoeffB (-2) m) * Real.sin (2 * (2 : ℝ) * τ) +
        (hvoCoeffB 3 m - hvoCoeffB (-3) m) * Real.sin (2 * (3 : ℝ) * τ) +
        (hvoCoeffB 4 m - hvoCoeffB (-4) m) * Real.sin (2 * (4 : ℝ) * τ) := by
      simp only [dy, hillVariationOrbit_apply_one,
        show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
        not_false_eq_true, or_self, Finset.sum_singleton]
      push_cast
      rw [mul_one]
      ring
    rw [hdy_eq]
    refine (abs_add_four_le _ _ _ _).trans ?_
    have hs1 : |((hvoCoeffB 1 m - hvoCoeffB (-1) m) -
        ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)) * Real.sin (2 * τ)| ≤
        |(hvoCoeffB 1 m - hvoCoeffB (-1) m) -
          ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hs2 : |(hvoCoeffB 2 m - hvoCoeffB (-2) m) * Real.sin (2 * (2 : ℝ) * τ)| ≤
        |hvoCoeffB 2 m| + |hvoCoeffB (-2) m| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_sub _ _)
    have hs3 : |(hvoCoeffB 3 m - hvoCoeffB (-3) m) * Real.sin (2 * (3 : ℝ) * τ)| ≤
        |hvoCoeffB 3 m| + |hvoCoeffB (-3) m| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_sub _ _)
    have hs4 : |(hvoCoeffB 4 m - hvoCoeffB (-4) m) * Real.sin (2 * (4 : ℝ) * τ)| ≤
        |hvoCoeffB 4 m| + |hvoCoeffB (-4) m| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_sub _ _)
    calc
      _ ≤ |(hvoCoeffB 1 m - hvoCoeffB (-1) m) -
            ((11 / 8 : ℝ) * m ^ 2 + (13 / 6 : ℝ) * m ^ 3)| +
          (|hvoCoeffB 2 m| + |hvoCoeffB (-2) m|) +
          (|hvoCoeffB 3 m| + |hvoCoeffB (-3) m|) +
          (|hvoCoeffB 4 m| + |hvoCoeffB (-4) m|) :=
        add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4
      _ = _ := by ring
  rw [hvec]
  have htri : ‖dx • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      dy • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ |dx| + |dy| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg dx, abs_nonneg dy]
  have herr_le : err m ≤ C * m ^ 4 := by
    have hm4_nonneg : 0 ≤ m ^ 4 := by positivity
    have hnorm_err : err m ≤ ‖err m‖ := le_abs_self _
    have hnorm_m4 : ‖m ^ 4‖ = m ^ 4 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hm4_nonneg]
    rw [hnorm_m4] at hm
    linarith
  have hsum_dxy : |dx| + |dy| ≤ err m := by
    simp only [err]
    linarith
  have hm4 : 0 ≤ C * m ^ 4 := mul_nonneg hC_pos.le (by positivity)
  linarith

/-- Fourth-order small-$m$ expansion of Hill's variation orbit $\bar{\bm{\rho}}(\tau, m)$:
$\bar{\bm{\rho}}(\tau, m) = m^2 [-\cos 2\tau, \frac{11}{8}\sin 2\tau, 0]^T +
  m^3 [-\frac{7}{6}\cos 2\tau, \frac{13}{6}\sin 2\tau, 0]^T + O(m^4)$. -/
theorem isBigO_hillVariationOrbit (τ : ℝ) :
    (fun m ↦ hillVariationOrbit τ m -
        (m ^ 2 • !₂[-Real.cos (2 * τ), (11 / 8 : ℝ) * Real.sin (2 * τ), 0] +
          m ^ 3 • !₂[-(7 / 6 : ℝ) * Real.cos (2 * τ), (13 / 6 : ℝ) * Real.sin (2 * τ), 0]))
      =O[nhds 0] (fun m ↦ m ^ 4) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_hillVariationOrbit_sub_le
  rw [Asymptotics.isBigO_iff']
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hC] with m hm
  have hm4 : ‖m ^ 4‖ = m ^ 4 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hm4]
  exact hm τ

end Asymptotics

end Papers.arxiv_2402_19181

end
