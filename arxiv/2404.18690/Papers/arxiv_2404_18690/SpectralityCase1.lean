module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18690.Defs
public import Papers.arxiv_2404_18690.Preliminaries
public import Papers.arxiv_2404_18690.Estimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth

/-!
# Case 1 Spectrality: Infinitely Many Steps of Cardinality at Least Three

Formalizes Case 1 of Section 3 of Yali Zheng and Yingqing Xiao, *"On the spectrality of a class of
Moran measures"* (`arXiv:2404.18690`, `main.tex`, lines 554–736):
uniform tail Fourier lower bounds, factor lower bounds for three-element
digit sets and consecutive digit sets, and spectrality of
`moranMeasure p D` with spectrum `paperLambda p D σ` when `{n : ℕ | 3 ≤ (D n).card}` is
infinite. All proofs rely exclusively on standard Lean axioms.

## Main declarations

* `exists_pos_le_norm_fourierMeasure_moranTail_succ`: uniform positive lower bound on the shifted
  tail Fourier transform $|\widehat{\mu}_{>n_k+1}(\xi + \lambda)|$.
* `exists_pos_le_norm_fourierMeasure_moranFactor_t2`,
  `exists_pos_le_norm_fourierMeasure_moranFactor_t2_of_limsup`,
  `exists_pos_le_norm_fourierMeasure_moranFactor_t2_uniform`: positive lower bounds on the
  three-element factor $|\widehat{\delta}_{P_{n_k+1}^{-1}\mathcal{D}_{n_k}}(\xi + \lambda)|$.
* `norm_fourierMeasure_moranFactor_t1_ge`,
  `exists_pos_le_norm_fourierMeasure_moranFactor_t1`: positive lower bounds on the consecutive
  digit factor $|\widehat{\delta}_{P_{n_k+1}^{-1}\mathcal{D}_{n_k}}(\xi + \lambda)|$.
* `isSpectralPair_paperLambda_of_infinite_card_ge_three`: spectrality of `(moranMeasure p D,
  paperLambda p D σ)` whenever infinitely many digit sets have cardinality at least `3`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2404_18690

/-! ### 1. Elementary Helpers -/

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [Real.cos_neg] using h (-x) (neg_nonneg.mpr hx)
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2)
  have hderiv : ∀ s : ℝ, HasDerivAt g (-Real.sin s + s) s := fun s ↦ by
    have h1 : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (0 - 2 * s ^ (2 - 1) / 2) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hderiv s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        linarith [Real.sin_le hs0])
  have h0 : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [g, Real.cos_zero] at h0
  linarith

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} {n : ℕ}
    (ha : ∀ t < n, 0 ≤ a t ∧ a t ≤ 1) :
    1 - ∑ t ∈ Finset.range n, a t ≤ ∏ t ∈ Finset.range n, (1 - a t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hih : 1 - ∑ t ∈ Finset.range n, a t ≤ ∏ t ∈ Finset.range n, (1 - a t) :=
      ih fun t ht ↦ ha t (Nat.lt_succ_of_lt ht)
    have han := ha n (Nat.lt_succ_self n)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range n, a t :=
      Finset.sum_nonneg fun t ht ↦ (ha t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))).1
    have hstep :
        (1 - ∑ t ∈ Finset.range n, a t) * (1 - a n) ≤
          (∏ t ∈ Finset.range n, (1 - a t)) * (1 - a n) :=
      mul_le_mul_of_nonneg_right hih (by linarith [han.2])
    nlinarith [mul_nonneg hsum_nn han.1]

private lemma hp_two_le_abs_of_t123 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) (k : ℕ) : 2 ≤ |p k| := by
  rw [abs_of_pos (by linarith [hT.one_lt_p k])]
  linarith [hT.one_lt_p k]

private lemma hbound_one_of_t123 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) :
    ∀ k, ∀ d ∈ D k, |(d : ℝ)| / |(p k : ℝ)| ≤ 1 := fun k d hd ↦ by
  have ⟨hd0, hdp⟩ := hT.digit_mem_bounds k hd
  have hp0 : (0 : ℝ) < (p k : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p k by linarith [hT.one_lt_p k])
  rwa [abs_of_nonneg (by exact_mod_cast hd0), abs_of_pos hp0]

private lemma abs_add_div_scaleProd_le_one_add_pow {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (n : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ 1)
    {lam : ℤ} (hlam : lam ∈ paperLambdaFinset p D σ n) :
    |ξ + (lam : ℝ)| / (scaleProd p n : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ n := by
  have hPn_pos : (0 : ℝ) < (scaleProd p n : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) n
  have h2pow : (2 : ℝ) ^ n ≤ (scaleProd p n : ℝ) := by
    exact_mod_cast two_pow_le_scaleProd hT.one_lt_p n
  have htri : |ξ + (lam : ℝ)| / (scaleProd p n : ℝ) ≤
      |ξ| / (scaleProd p n : ℝ) + |(lam : ℝ)| / (scaleProd p n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le ξ (lam : ℝ)) hPn_pos.le
  have h1 : |ξ| / (scaleProd p n : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    calc |ξ| / (scaleProd p n : ℝ)
        ≤ 1 / (scaleProd p n : ℝ) := div_le_div_of_nonneg_right hξ hPn_pos.le
      _ ≤ 1 / (2 : ℝ) ^ n := div_le_div_of_nonneg_left zero_le_one (by positivity) h2pow
      _ = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]
  have h2 : |(lam : ℝ)| / (scaleProd p n : ℝ) ≤ 1 := abs_div_scaleProd_le_one hT hσ n hlam
  linarith

/-! ### 2. Tail Fourier Lower Bound (Proposition 3.3) -/

private lemma hBound_le_tail {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) {n : ℕ} (h7 : 7 < n) (hcard : 3 ≤ (D n).card) (t : ℕ) :
    hBound D n (n + 1 + t) ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t * (1 + (1 / 2 : ℝ) ^ 7) := by
  rw [hBound_def]
  have hIco_split :
      ∏ i ∈ Finset.Ico n (n + 1 + t), ((D i).card : ℝ)⁻¹ =
        ((D n).card : ℝ)⁻¹ * ∏ i ∈ Finset.Ico (n + 1) (n + 1 + t), ((D i).card : ℝ)⁻¹ := by
    have hcon := Finset.prod_Ico_consecutive (f := fun i ↦ ((D i).card : ℝ)⁻¹)
      (Nat.le_succ n) (Nat.le_add_right (n + 1) t)
    rw [← hcon, Nat.Ico_succ_singleton, Finset.prod_singleton]
  have hfirst : ((D n).card : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hcard)
  have hrest :
      ∏ i ∈ Finset.Ico (n + 1) (n + 1 + t), ((D i).card : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ t := by
    calc ∏ i ∈ Finset.Ico (n + 1) (n + 1 + t), ((D i).card : ℝ)⁻¹
        ≤ ∏ _i ∈ Finset.Ico (n + 1) (n + 1 + t), (1 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by exact_mod_cast hT.card_ge_two i)
      _ = (1 / 2 : ℝ) ^ t := by
          rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hIco_le :
      ∏ i ∈ Finset.Ico n (n + 1 + t), ((D i).card : ℝ)⁻¹ ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ t := by
    rw [hIco_split]
    exact mul_le_mul hfirst hrest (Finset.prod_nonneg fun _ _ ↦ by positivity) (by norm_num)
  have hrange_le : ∏ j ∈ Finset.range n, ((D j).card : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ 7 := by
    calc ∏ j ∈ Finset.range n, ((D j).card : ℝ)⁻¹
        ≤ ∏ _j ∈ Finset.range n, (1 / 2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by exact_mod_cast hT.card_ge_two j)
      _ = (1 / 2 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hIco_nn : 0 ≤ ∏ i ∈ Finset.Ico n (n + 1 + t), ((D i).card : ℝ)⁻¹ :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hrange_nn : 0 ≤ (∏ j ∈ Finset.range n, ((D j).card : ℝ)⁻¹) + 1 := by
    have : 0 ≤ ∏ j ∈ Finset.range n, ((D j).card : ℝ)⁻¹ :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    linarith
  have hadd_le : (∏ j ∈ Finset.range n, ((D j).card : ℝ)⁻¹) + 1 ≤ 1 + (1 / 2 : ℝ) ^ 7 := by
    linarith
  exact mul_le_mul hIco_le hadd_le hrange_nn (by positivity)

private lemma maskPoly_tail_step_ge {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {n : ℕ} (h7 : 7 < n) (hcard : 3 ≤ (D n).card)
    {ξ : ℝ} (hξ : |ξ| < 1) {lam : ℤ} (hlam : lam ∈ paperLambdaFinset p D σ n) (t : ℕ) :
    1 - ((1 / 2 : ℝ) * (43 * Real.pi / 96) ^ 2) * (1 / 4 : ℝ) ^ t ≤
      ‖maskPoly (D (n + 1 + t)) ((ξ + (lam : ℝ)) / (scaleProd p (n + 1 + t + 1) : ℝ))‖ := by
  set m : ℕ := n + 1 + t
  set B : ℝ := (43 * Real.pi / 96) * (1 / 2 : ℝ) ^ t
  have hnm : n ≤ m := by omega
  have hPm1_pos : (0 : ℝ) < (scaleProd p (m + 1) : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) (m + 1)
  have hPm1_ne : scaleProd p (m + 1) ≠ 0 :=
    scaleProd_ne_zero (fun j ↦ by linarith [hT.one_lt_p j]) (m + 1)
  have hB_eq : (1 / 2 : ℝ) * B ^ 2 = ((1 / 2 : ℝ) * (43 * Real.pi / 96) ^ 2) * (1 / 4 : ℝ) ^ t := by
    simp only [B, mul_pow]
    rw [show ((1 / 2 : ℝ) ^ t) ^ 2 = (1 / 4 : ℝ) ^ t by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have hB_ge : (4 / 3 : ℝ) * Real.pi * hBound D n m ≤ B := by
    have hhb := hBound_le_tail hT h7 hcard t
    have hmul := mul_le_mul_of_nonneg_left hhb (show (0 : ℝ) ≤ (4 / 3 : ℝ) * Real.pi by positivity)
    refine hmul.trans_eq ?_
    simp only [B]; ring
  have hhb_pos : 0 < hBound D n m := hBound_pos hT.nonempty n m
  rw [← hB_eq]
  rcases hT.step m with ht1 | ht2 | ht3
  · rcases satisfiesT1_iff.mp ht1 with ⟨N, hN, hDm, -, -⟩
    have hcard_m : (D m).card = N := by
      rw [hDm, Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range]
    have hp27 := prop2_7_t1 hT hσ hnm hξ.le hlam ht1
    rw [hcard_m] at hp27
    set u : ℝ := (N : ℝ) * Real.pi * (ξ + (lam : ℝ)) / (scaleProd p (m + 1) : ℝ)
    have hu_abs : |u| ≤ B := by
      have hu_eq : |u| = Real.pi * ((N : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) := by
        simp only [u, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hPm1_pos,
          Nat.abs_cast]
        ring
      rw [hu_eq]
      have h1 : Real.pi * ((N : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) ≤
          Real.pi * ((1 / 2 : ℝ) * hBound D n m) :=
        mul_le_mul_of_nonneg_left hp27 Real.pi_pos.le
      nlinarith [Real.pi_pos, hhb_pos, hB_ge]
    have hu_sq : u ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    rw [hDm]
    have hge := norm_maskPoly_consecutive_ge (by omega : 0 < N) hPm1_ne (ξ + (lam : ℝ))
    have hB_nn : 0 ≤ B ^ 2 := sq_nonneg B
    linarith
  · rcases satisfiesT2Step_iff.mp ht2 with ⟨a, b, ha, hab, -, -, -, hDm⟩
    have ⟨hadd, hsub⟩ := prop2_7_t2 hT hσ hnm hξ.le hlam ha hab hDm
    set u : ℝ := Real.pi * ((a + b : ℤ) : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (m + 1) : ℝ)
    set v : ℝ := Real.pi * ((a - b : ℤ) : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (m + 1) : ℝ)
    have hu_abs : |u| ≤ B := by
      have hu_eq :
          |u| = Real.pi * (|(a + b : ℝ)| / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) := by
        simp only [u, Int.cast_add, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hPm1_pos]
        ring
      rw [hu_eq]
      have h1 : Real.pi * (|(a + b : ℝ)| / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) ≤
          Real.pi * ((4 / 3 : ℝ) * hBound D n m) :=
        mul_le_mul_of_nonneg_left hadd.le Real.pi_pos.le
      linarith
    have hv_abs : |v| ≤ B := by
      have hv_eq :
          |v| = Real.pi * (|(a - b : ℝ)| / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) := by
        simp only [v, Int.cast_sub, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hPm1_pos]
        ring
      rw [hv_eq]
      have h1 : Real.pi * (|(a - b : ℝ)| / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) ≤
          Real.pi * ((4 / 3 : ℝ) * hBound D n m) :=
        mul_le_mul_of_nonneg_left hsub.le Real.pi_pos.le
      linarith
    have hu_sq : u ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    have hv_sq : v ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv_abs 2
    have hcos_u : 1 - B ^ 2 / 2 ≤ Real.cos u := by
      linarith [one_sub_sq_div_two_le_cos u]
    have hcos_v : 1 - B ^ 2 / 2 ≤ Real.cos v := by
      linarith [one_sub_sq_div_two_le_cos v]
    rw [hDm]
    have hge := norm_maskPoly_triple_ge ha hab hPm1_ne (ξ + (lam : ℝ))
    have habs : Real.cos u + 2 * Real.cos v ≤ |Real.cos u + 2 * Real.cos v| := le_abs_self _
    linarith
  · rcases satisfiesT3_iff.mp ht3 with ⟨d, -, -, hd, -, -, -, -, hDm⟩
    have hp27 := prop2_7_t3 hT hσ hnm hξ.le hlam ht3 hDm
    set u : ℝ := Real.pi * ((d : ℤ) : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (m + 1) : ℝ)
    have hu_abs : |u| ≤ B := by
      have hu_eq : |u| = Real.pi * ((d : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) := by
        simp only [u, Int.cast_natCast, abs_div, abs_mul, abs_of_pos Real.pi_pos,
          abs_of_pos hPm1_pos, Nat.abs_cast]
        ring
      rw [hu_eq]
      have h1 : Real.pi * ((d : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)|) ≤
          Real.pi * hBound D n m :=
        mul_le_mul_of_nonneg_left hp27.le Real.pi_pos.le
      nlinarith [Real.pi_pos, hhb_pos, hB_ge]
    have hu_sq : u ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    rw [hDm]
    have hge := norm_maskPoly_pair_ge (show (d : ℤ) ≠ 0 by omega) hPm1_ne (ξ + (lam : ℝ))
    linarith

/-- Uniform positive lower bound on the shifted tail Fourier transform
`‖fourierMeasure (moranTail p D (nk k + 1)) (vec1 (ξ + lam))‖` along any strictly increasing
sequence `nk` with `7 < nk k` and `3 ≤ (D (nk k)).card`. -/
theorem exists_pos_le_norm_fourierMeasure_moranTail_succ {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) {nk : ℕ → ℕ} (_hnk : StrictMono nk)
    (h7 : ∀ k, 7 < nk k) (hcard : ∀ k, 3 ≤ (D (nk k)).card) :
    ∃ ε > 0, ∀ (σ : ℕ → ℤ), (∀ j, σ j = 1 ∨ σ j = -1) →
      ∀ k, ∀ ξ : ℝ, |ξ| < 1 → ∀ lam ∈ paperLambdaFinset p D σ (nk k),
        ε ≤ ‖fourierMeasure (moranTail p D (nk k + 1)) (vec1 (ξ + (lam : ℝ)))‖ := by
  set c : ℝ := (1 / 2 : ℝ) * (43 * Real.pi / 96) ^ 2
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    simp only [c]
    nlinarith
  refine ⟨(1 - c) * (1 - c / 3), mul_pos (by linarith) (by linarith),
    fun σ hσ k ξ hξ lam hlam ↦ ?_⟩
  have htend := (tendsto_prod_maskPoly_moranTail (hp_two_le_abs_of_t123 hT) hT.nonempty
    zero_le_one (hbound_one_of_t123 hT) (nk k + 1) (ξ + (lam : ℝ))).norm
  refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [norm_prod]
  have hprod_ge :
      ∏ t ∈ Finset.range (M' + 1), (1 - c * (1 / 4 : ℝ) ^ t) ≤
        ∏ t ∈ Finset.range (M' + 1),
          ‖maskPoly (D (nk k + 1 + t))
            ((ξ + (lam : ℝ)) / (scaleProd p (nk k + 1 + t + 1) : ℝ))‖ := by
    refine Finset.prod_le_prod₀ (fun t _ ↦ ?_) fun t _ ↦
      maskPoly_tail_step_ge hT hσ (h7 k) (hcard k) hξ hlam t
    have hpow : (1 / 4 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hsplit :
      ∏ t ∈ Finset.range (M' + 1), (1 - c * (1 / 4 : ℝ) ^ t) =
        (∏ t ∈ Finset.range M', (1 - c * (1 / 4 : ℝ) ^ (t + 1))) * (1 - c) := by
    rw [Finset.prod_range_succ']
    simp
  have hweier :
      1 - ∑ t ∈ Finset.range M', c * (1 / 4 : ℝ) ^ (t + 1) ≤
        ∏ t ∈ Finset.range M', (1 - c * (1 / 4 : ℝ) ^ (t + 1)) := by
    refine one_sub_sum_le_prod_one_sub fun t _ ↦ ⟨by positivity, ?_⟩
    have hpow : (1 / 4 : ℝ) ^ (t + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hsum_le : ∑ t ∈ Finset.range M', c * (1 / 4 : ℝ) ^ (t + 1) ≤ c / 3 := by
    have hrew :
        ∑ t ∈ Finset.range M', c * (1 / 4 : ℝ) ^ (t + 1) =
          (c / 4) * ∑ t ∈ Finset.range M', (1 / 4 : ℝ) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ]; ring
    rw [hrew, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hpow_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M' := by positivity
    have hval : (c / 4) * (((1 / 4 : ℝ) ^ M' - 1) / (1 / 4 - 1)) =
        (c / 3) * (1 - (1 / 4 : ℝ) ^ M') := by ring
    rw [hval]
    nlinarith
  have htail_ge :
      (1 - c) * (1 - c / 3) ≤ ∏ t ∈ Finset.range (M' + 1), (1 - c * (1 / 4 : ℝ) ^ t) := by
    rw [hsplit]
    have h1 : 1 - c / 3 ≤ ∏ t ∈ Finset.range M', (1 - c * (1 / 4 : ℝ) ^ (t + 1)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - c by linarith)]
  exact htail_ge.trans hprod_ge

/-! ### 3. Three-Element Factor Lower Bounds (Lemma 3.4) -/

private lemma norm_fourierMeasure_moranFactor_triple_ge {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {n : ℕ} {a b : ℤ} (ha : 0 < a) (hab : a < b) (hDn : D n = {0, a, b})
    {l' c : ℝ}
    (hc : ∀ x y : ℝ, 0 ≤ x * y → |x| ≤ l' * Real.pi → |y| ≤ l' * Real.pi →
      c ≤ 1 + 8 * trigTriple x y)
    (hb_bd : (b : ℝ) / (p n : ℝ) * (1 + (1 / 2 : ℝ) ^ n) ≤ l')
    {ξ : ℝ} (hξ : |ξ| < 1) {lam : ℤ} (hlam : lam ∈ paperLambdaFinset p D σ n) :
    Real.sqrt (c / 9) ≤ ‖fourierMeasure (moranFactor p D n) (vec1 (ξ + (lam : ℝ)))‖ := by
  have hpne : ∀ j, p j ≠ 0 := fun j ↦ by linarith [hT.one_lt_p j]
  have hPn_pos : (0 : ℝ) < (scaleProd p n : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) n
  have hpn_pos : (0 : ℝ) < (p n : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p n by linarith [hT.one_lt_p n])
  have hPn1_ne : scaleProd p (n + 1) ≠ 0 := scaleProd_ne_zero hpne (n + 1)
  have hPn1_pos : (0 : ℝ) < (scaleProd p (n + 1) : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) (n + 1)
  rw [fourierMeasure_moranFactor hpne hT.nonempty n, hDn]
  set ω₁ : ℝ := Real.pi * (a : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ)
  set ω₂ : ℝ := Real.pi * (b : ℝ) * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ)
  have hsq :
      ‖maskPoly {0, a, b} ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ))‖ ^ 2 =
        (1 / 9 : ℝ) * (1 + 8 * trigTriple ω₁ ω₂) := by
    rw [norm_maskPoly_triple_sq ha hab hPn1_ne (ξ + (lam : ℝ)), trigTriple_def]
    have hsub : ω₁ - ω₂ = Real.pi * ((a - b : ℤ) : ℝ) * (ξ + (lam : ℝ)) /
        (scaleProd p (n + 1) : ℝ) := by
      simp only [ω₁, ω₂]; push_cast; ring
    rw [hsub]; ring
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
  have habr : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hω_prod : 0 ≤ ω₁ * ω₂ := by
    have heq :
        ω₁ * ω₂ =
          (a : ℝ) * (b : ℝ) * (Real.pi * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ)) ^ 2 := by
      simp only [ω₁, ω₂]; ring
    rw [heq]; positivity
  have hquot := abs_add_div_scaleProd_le_one_add_pow hT hσ n hξ.le hlam
  have hω₂_abs : |ω₂| ≤ l' * Real.pi := by
    have heq :
        |ω₂| = Real.pi * ((b : ℝ) / (p n : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p n : ℝ)) := by
      simp only [ω₂, scaleProd_succ, Int.cast_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos hbr, abs_of_pos hPn_pos, abs_of_pos hpn_pos]
      field_simp [hPn_pos.ne', hpn_pos.ne']
    rw [heq]
    have h1 :
        Real.pi * ((b : ℝ) / (p n : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p n : ℝ)) ≤
          Real.pi * ((b : ℝ) / (p n : ℝ)) * (1 + (1 / 2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hquot (by positivity)
    have h2 : Real.pi * ((b : ℝ) / (p n : ℝ)) * (1 + (1 / 2 : ℝ) ^ n) ≤ Real.pi * l' := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb_bd Real.pi_pos.le
    linarith
  have hω₁_abs : |ω₁| ≤ l' * Real.pi := by
    have hle : |ω₁| ≤ |ω₂| := by
      simp only [ω₁, ω₂, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos har, abs_of_pos hbr,
        abs_of_pos hPn1_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habr.le Real.pi_pos.le)
          (abs_nonneg _)) hPn1_pos.le
    exact hle.trans hω₂_abs
  have hc_le : c ≤ 1 + 8 * trigTriple ω₁ ω₂ := hc ω₁ ω₂ hω_prod hω₁_abs hω₂_abs
  have hsq_ge : c / 9 ≤ ‖maskPoly {0, a, b} ((ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ))‖ ^ 2 := by
    rw [hsq]; linarith
  exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, hsq_ge⟩

private lemma exists_nat_one_add_pow_mul_le {nk : ℕ → ℕ} (hnk : StrictMono nk)
    {l₀ l' : ℝ} (hl₀ : 0 ≤ l₀) (hlt : l₀ < l') :
    ∃ N : ℕ, ∀ k ≥ N, l₀ * (1 + (1 / 2 : ℝ) ^ (nk k)) ≤ l' := by
  have htend : Tendsto (fun k : ℕ ↦ l₀ * (1 + (1 / 2 : ℝ) ^ k)) atTop (𝓝 (l₀ * (1 + 0))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  rw [add_zero, mul_one] at htend
  have hev := (tendsto_order.mp htend).2 l' hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (nk k) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hnk.id_le k)
  have h1 : l₀ * (1 + (1 / 2 : ℝ) ^ (nk k)) ≤ l₀ * (1 + (1 / 2 : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_left (by linarith) hl₀
  exact h1.trans (hN k hk).le

/-- Positive lower bound on the three-element factor Fourier transform along a subsequence `nk`
whose ratio `b k / p (nk k)` is eventually bounded by `l < 2 / 3`. -/
theorem exists_pos_le_norm_fourierMeasure_moranFactor_t2 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {nk : ℕ → ℕ} (hnk : StrictMono nk) {a b : ℕ → ℤ}
    (ha : ∀ k, 0 < a k) (hab : ∀ k, a k < b k)
    (hD : ∀ k, D (nk k) = {0, a k, b k})
    {l : ℝ} (hl : l < 2 / 3) (hbd : ∀ᶠ k in atTop, (b k : ℝ) / (p (nk k) : ℝ) ≤ l) :
    ∃ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ ξ : ℝ, |ξ| < 1 → ∀ lam ∈ paperLambdaFinset p D σ (nk k),
      ε ≤ ‖fourierMeasure (moranFactor p D (nk k)) (vec1 (ξ + (lam : ℝ)))‖ := by
  set l₀ : ℝ := max l 0
  have hl₀_nn : 0 ≤ l₀ := le_max_right l 0
  have hl₀_lt : l₀ < 2 / 3 := max_lt hl (by norm_num)
  set l' : ℝ := (l₀ + 2 / 3) / 2
  have hl'_gt : l₀ < l' := by simp only [l']; linarith
  have hl'_lt : l' < 2 / 3 := by simp only [l']; linarith
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_pos_le_one_add_eight_trigTriple
      (show l' * Real.pi < 2 * Real.pi / 3 by nlinarith [Real.pi_pos])
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hbd
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_add_pow_mul_le hnk hl₀_nn hl'_gt
  refine ⟨Real.sqrt (c / 9), Real.sqrt_pos.mpr (by positivity), max N₁ N₂,
    fun k hk ξ hξ lam hlam ↦ ?_⟩
  have hbk : (b k : ℝ) / (p (nk k) : ℝ) ≤ l₀ :=
    (hN₁ k (le_trans (le_max_left N₁ N₂) hk)).trans (le_max_left l 0)
  have hmul : (b k : ℝ) / (p (nk k) : ℝ) * (1 + (1 / 2 : ℝ) ^ (nk k)) ≤ l' :=
    (mul_le_mul_of_nonneg_right hbk (by positivity)).trans
      (hN₂ k (le_trans (le_max_right N₁ N₂) hk))
  exact norm_fourierMeasure_moranFactor_triple_ge hT hσ (ha k) (hab k) (hD k) hc hmul hξ hlam

/-- Positive lower bound on the three-element factor Fourier transform along a subsequence `nk`
satisfying `limsup (b k / p (nk k)) < 2 / 3`. -/
theorem exists_pos_le_norm_fourierMeasure_moranFactor_t2_of_limsup {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {nk : ℕ → ℕ} (hnk : StrictMono nk) {a b : ℕ → ℤ}
    (ha : ∀ k, 0 < a k) (hab : ∀ k, a k < b k)
    (hD : ∀ k, D (nk k) = {0, a k, b k})
    (hlim : Filter.limsup (fun k ↦ (b k : ℝ) / (p (nk k) : ℝ)) atTop < 2 / 3) :
    ∃ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ ξ : ℝ, |ξ| < 1 → ∀ lam ∈ paperLambdaFinset p D σ (nk k),
      ε ≤ ‖fourierMeasure (moranFactor p D (nk k)) (vec1 (ξ + (lam : ℝ)))‖ := by
  set L : ℝ := Filter.limsup (fun k ↦ (b k : ℝ) / (p (nk k) : ℝ)) atTop
  set l : ℝ := (L + 2 / 3) / 2
  have hl_gt : L < l := by simp only [l]; linarith
  have hl_lt : l < 2 / 3 := by simp only [l]; linarith
  have hbdd : Filter.IsBoundedUnder (fun x₁ x₂ ↦ x₂ ≥ x₁) atTop
      (fun k ↦ (b k : ℝ) / (p (nk k) : ℝ)) := by
    obtain ⟨r, -, hr_bd⟩ := hT.t2_bound
    exact Filter.isBoundedUnder_of ⟨r, fun k ↦ hr_bd (nk k) (a k) (b k) (ha k) (hab k) (hD k)⟩
  have hbd : ∀ᶠ k in atTop, (b k : ℝ) / (p (nk k) : ℝ) ≤ l :=
    (Filter.eventually_lt_of_limsup_lt hl_gt hbdd).mono fun _ h ↦ h.le
  exact exists_pos_le_norm_fourierMeasure_moranFactor_t2 hT hσ hnk ha hab hD hl_lt hbd

/-- Uniform positive lower bound on the three-element factor Fourier transform at all sufficiently
large indices `k` of a strictly increasing sequence `nk` where the three-element condition holds. -/
theorem exists_pos_le_norm_fourierMeasure_moranFactor_t2_uniform {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {nk : ℕ → ℕ} (hnk : StrictMono nk) :
    ∃ ε > 0, ∃ N : ℕ, ∀ k ≥ N, SatisfiesT2Step (p (nk k)) (D (nk k)) →
      ∀ ξ : ℝ, |ξ| < 1 → ∀ lam ∈ paperLambdaFinset p D σ (nk k),
        ε ≤ ‖fourierMeasure (moranFactor p D (nk k)) (vec1 (ξ + (lam : ℝ)))‖ := by
  obtain ⟨r, hr, hbd⟩ := hT.t2_bound
  set l₀ : ℝ := max r 0
  have hl₀_nn : 0 ≤ l₀ := le_max_right r 0
  have hl₀_lt : l₀ < 2 / 3 := max_lt hr (by norm_num)
  set l' : ℝ := (l₀ + 2 / 3) / 2
  have hl'_gt : l₀ < l' := by simp only [l']; linarith
  have hl'_lt : l' < 2 / 3 := by simp only [l']; linarith
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_pos_le_one_add_eight_trigTriple
      (show l' * Real.pi < 2 * Real.pi / 3 by nlinarith [Real.pi_pos])
  obtain ⟨N, hN⟩ := exists_nat_one_add_pow_mul_le hnk hl₀_nn hl'_gt
  refine ⟨Real.sqrt (c / 9), Real.sqrt_pos.mpr (by positivity), N,
    fun k hk ht2 ξ hξ lam hlam ↦ ?_⟩
  rcases satisfiesT2Step_iff.mp ht2 with ⟨a, b, ha, hab, -, -, -, hDk⟩
  have hbk : (b : ℝ) / (p (nk k) : ℝ) ≤ l₀ :=
    (hbd (nk k) a b ha hab hDk).trans (le_max_left r 0)
  have hmul : (b : ℝ) / (p (nk k) : ℝ) * (1 + (1 / 2 : ℝ) ^ (nk k)) ≤ l' :=
    (mul_le_mul_of_nonneg_right hbk (by positivity)).trans (hN k hk)
  exact norm_fourierMeasure_moranFactor_triple_ge hT hσ ha hab hDk hc hmul hξ hlam

/-! ### 4. Consecutive-Digit Factor Lower Bounds (Lemma 3.5) -/

/-- Explicit pointwise lower bound on the factor Fourier transform at any step `n` satisfying the
consecutive-digit condition. -/
theorem norm_fourierMeasure_moranFactor_t1_ge {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {n : ℕ}
    (ht1 : SatisfiesT1 (p n) (D n)) {ξ : ℝ} (hξ : |ξ| < 1)
    {lam : ℤ} (hlam : lam ∈ paperLambdaFinset p D σ n) :
    1 - (1 / 6 : ℝ) * (3 * Real.pi / 4) ^ 2 ≤
      ‖fourierMeasure (moranFactor p D n) (vec1 (ξ + (lam : ℝ)))‖ := by
  have hpne : ∀ j, p j ≠ 0 := fun j ↦ by linarith [hT.one_lt_p j]
  have hPn_pos : (0 : ℝ) < (scaleProd p n : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) n
  have hpn_pos : (0 : ℝ) < (p n : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p n by linarith [hT.one_lt_p n])
  have hPn1_ne : scaleProd p (n + 1) ≠ 0 := scaleProd_ne_zero hpne (n + 1)
  rcases satisfiesT1_iff.mp ht1 with ⟨N, hN, hDn, hdvd, hlt⟩
  have h2N_le : 2 * (N : ℤ) ≤ p n := by
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by nlinarith
    nlinarith
  have hN_div_p : (N : ℝ) / (p n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpn_pos]
    have h2r : 2 * (N : ℝ) ≤ (p n : ℝ) := by exact_mod_cast h2N_le
    linarith
  have h2pow : (2 : ℝ) ^ n ≤ (scaleProd p n : ℝ) := by
    exact_mod_cast two_pow_le_scaleProd hT.one_lt_p n
  have hquot : |ξ + (lam : ℝ)| / (scaleProd p n : ℝ) ≤ 3 / 2 := by
    have htri : |ξ + (lam : ℝ)| / (scaleProd p n : ℝ) ≤
        |ξ| / (scaleProd p n : ℝ) + |(lam : ℝ)| / (scaleProd p n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_add_le ξ (lam : ℝ)) hPn_pos.le
    have h1 : |ξ| / (scaleProd p n : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
      calc |ξ| / (scaleProd p n : ℝ)
          ≤ 1 / (scaleProd p n : ℝ) := div_le_div_of_nonneg_right hξ.le hPn_pos.le
        _ ≤ 1 / (2 : ℝ) ^ n := div_le_div_of_nonneg_left zero_le_one (by positivity) h2pow
        _ = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]
    have h2 : |(lam : ℝ)| / (scaleProd p n : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n :=
      abs_div_scaleProd_le_one_sub_pow hT hσ n hlam
    linarith
  set u : ℝ := (N : ℝ) * Real.pi * (ξ + (lam : ℝ)) / (scaleProd p (n + 1) : ℝ)
  have hu_abs : |u| ≤ 3 * Real.pi / 4 := by
    have heq :
        |u| = Real.pi * ((N : ℝ) / (p n : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p n : ℝ)) := by
      simp only [u, scaleProd_succ, Int.cast_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        Nat.abs_cast, abs_of_pos hPn_pos, abs_of_pos hpn_pos]
      field_simp [hPn_pos.ne', hpn_pos.ne']
    rw [heq]
    have h1 :
        Real.pi * ((N : ℝ) / (p n : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p n : ℝ)) ≤
          Real.pi * (1 / 2 : ℝ) * (3 / 2 : ℝ) := by
      have hmid : Real.pi * ((N : ℝ) / (p n : ℝ)) ≤ Real.pi * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hN_div_p Real.pi_pos.le
      exact mul_le_mul hmid hquot (div_nonneg (abs_nonneg _) hPn_pos.le) (by positivity)
    linarith
  have hu_sq : u ^ 2 ≤ (3 * Real.pi / 4) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
  rw [fourierMeasure_moranFactor hpne hT.nonempty n, hDn]
  have hge := norm_maskPoly_consecutive_ge (by omega : 0 < N) hPn1_ne (ξ + (lam : ℝ))
  linarith

private lemma one_sub_sixth_three_pi_div_four_sq_pos :
    0 < 1 - (1 / 6 : ℝ) * (3 * Real.pi / 4) ^ 2 := by
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Uniform positive lower bound on the consecutive-digit factor Fourier transform along any
strictly increasing subsequence `nk` satisfying the consecutive-digit condition. -/
theorem exists_pos_le_norm_fourierMeasure_moranFactor_t1 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) {σ : ℕ → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {nk : ℕ → ℕ} (_hnk : StrictMono nk)
    (ht1 : ∀ k, SatisfiesT1 (p (nk k)) (D (nk k))) :
    ∃ ε > 0, ∀ k, ∀ ξ : ℝ, |ξ| < 1 → ∀ lam ∈ paperLambdaFinset p D σ (nk k),
      ε ≤ ‖fourierMeasure (moranFactor p D (nk k)) (vec1 (ξ + (lam : ℝ)))‖ :=
  ⟨1 - (1 / 6 : ℝ) * (3 * Real.pi / 4) ^ 2, one_sub_sixth_three_pi_div_four_sq_pos,
    fun k _ hξ _ hlam ↦ norm_fourierMeasure_moranFactor_t1_ge hT hσ (ht1 k) hξ hlam⟩

/-! ### 5. Spectrality in Case 1 (Proposition 3.6) -/

/-- Spectrality of the Moran measure `moranMeasure p D` with spectrum `paperLambda p D σ` when
infinitely many digit sets `D n` have cardinality at least `3`. -/
theorem isSpectralPair_paperLambda_of_infinite_card_ge_three {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) (hinf : {n : ℕ | 3 ≤ (D n).card}.Infinite)
    {σ : ℕ → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    IsSpectralPair (moranMeasure p D) (paperLambda p D σ) := by
  let S : Set ℕ := {n : ℕ | 7 < n ∧ 3 ≤ (D n).card}
  have hS_eq : S = {n : ℕ | 3 ≤ (D n).card} \ Set.Iic 7 := by
    ext n
    simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iic, not_le]
    exact and_comm
  have hS_inf : S.Infinite := by
    rw [hS_eq]
    exact hinf.sdiff (Set.finite_Iic 7)
  let nk : ℕ → ℕ := Nat.nth (· ∈ S)
  have hnk : StrictMono nk := Nat.nth_strictMono hS_inf
  have hmem : ∀ k, nk k ∈ S := fun k ↦ Nat.nth_mem_of_infinite hS_inf k
  have h7 : ∀ k, 7 < nk k := fun k ↦ (hmem k).1
  have hcard : ∀ k, 3 ≤ (D (nk k)).card := fun k ↦ (hmem k).2
  obtain ⟨ε₁, hε₁, htail_succ⟩ :=
    exists_pos_le_norm_fourierMeasure_moranTail_succ hT hnk h7 hcard
  obtain ⟨ε₂, hε₂, N, hfac_t2⟩ :=
    exists_pos_le_norm_fourierMeasure_moranFactor_t2_uniform hT hσ hnk
  set ε₃ : ℝ := 1 - (1 / 6 : ℝ) * (3 * Real.pi / 4) ^ 2
  have hε₃ : 0 < ε₃ := one_sub_sixth_three_pi_div_four_sq_pos
  set ε' : ℝ := min ε₂ ε₃
  have hε' : 0 < ε' := lt_min hε₂ hε₃
  let nk' : ℕ → ℕ := fun k ↦ nk (k + N)
  have hnk' : StrictMono nk' := fun _ _ hab ↦ hnk (Nat.add_lt_add_right hab N)
  refine isSpectralPair_paperLambda_of_tail_lower_bound hT hσ hnk'
    (mul_pos hε' hε₁) zero_lt_one fun k ξ hξ lam hlam ↦ ?_
  have hfac :
      ε' ≤ ‖fourierMeasure (moranFactor p D (nk' k)) (vec1 (ξ + (lam : ℝ)))‖ := by
    rcases hT.step (nk' k) with ht1 | ht2 | ht3
    · exact (min_le_right ε₂ ε₃).trans
        (norm_fourierMeasure_moranFactor_t1_ge hT hσ ht1 hξ hlam)
    · exact (min_le_left ε₂ ε₃).trans
        (hfac_t2 (k + N) (Nat.le_add_left N k) ht2 ξ hξ lam hlam)
    · exfalso
      have h2 := ht3.card_eq.1
      dsimp only [nk'] at h2
      have h3 := hcard (k + N)
      omega
  have hsucc :
      ε₁ ≤ ‖fourierMeasure (moranTail p D (nk' k + 1)) (vec1 (ξ + (lam : ℝ)))‖ :=
    htail_succ σ hσ (k + N) ξ hξ lam hlam
  rw [fourierMeasure_moranTail_eq_mul_succ (hp_two_le_abs_of_t123 hT) hT.nonempty
    zero_le_one (hbound_one_of_t123 hT) (nk' k), norm_mul]
  exact mul_le_mul hfac hsucc hε₁.le (norm_nonneg _)

end Papers.arxiv_2404_18690
