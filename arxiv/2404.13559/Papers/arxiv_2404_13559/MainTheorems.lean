module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13559.UniformBoxGalois

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Papers.arxiv_2404_13559.UniformMeasures

/-!
# Full Symmetric Galois Group Theorems for Slowly Growing Uniform Boxes

This module formalizes Section 4.1 and Section 1
of Lior Bary-Soroker and Noam Goldgraber, *Full Galois groups of polynomials with slowly growing
coefficients* (`arXiv:2404.13559`), proving that random monic integral polynomials with independent
uniform integer coefficients have Galois group `S_n` over `ℚ` asymptotically almost surely as the
box size `L → ∞`, uniformly in the degree `n ≥ 1`:

1. **Shifted uniform box theorem (Theorem 4.1)**:
   `prob_not_hasFullSymmetricGaloisGroup_lt_of_isUniformIntIoc` and
   `prob_hasFullSymmetricGaloisGroup_of_isUniformIntIoc` establish `lim_{L → ∞} ℙ(G_f = S_n) = 1`
   uniformly over all `(n, a)` with `n ≥ 1` and `L < n ^ 7 → |a| ≤ (1 / 2) * exp(n ^ (1 / 3))`,
   splitting at `L ≥ n ^ 7` via Gallagher's large-sieve bound
   (`measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher`) and at `L < n ^ 7` via the
   Bary-Soroker–Koukoulopoulos–Kozma alternating-group bound
   (`measureReal_not_containsAlternatingGaloisGroup_le_bkk`) combined with Theorem 1.2
   (`prob_isSquare_discr_le_of_isUniformIntIoc`) and the algebraic bridge
   `Polynomial.not_containsAlternating_or_isSquare_discr_of_not_hasFullSymmetric`.
2. **Symmetric box theorem (Theorem 1.1)**:
   `isUniformIntIoc_symmetricBox_iff` and
   `prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox` specialize Theorem 4.1 to the
   symmetric integer box `[-L, L] ∩ ℤ` (`a = -L - 1`, length `2 * L + 1`).
3. **Canonical probability-space instantiation**:
   `exists_prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox` realizes the symmetric box law
   on `(ℕ → ℤ, Measure.infinitePi ν)` via `exists_iIndepFun_isUniformIntIoc` and satisfies the
   conclusion uniformly.

## Main declarations

* `Papers.arxiv_2404_13559.isUniformIntIoc_symmetricBox_iff`: equivalence between uniform mass on
  `[-L, L] ∩ ℤ` and `IsUniformIntIoc μ ξ (-(L : ℤ) - 1) (2 * L + 1)`.
* `Papers.arxiv_2404_13559.prob_not_hasFullSymmetricGaloisGroup_lt_of_isUniformIntIoc`: uniform
  upper bound `ℙ(G_f ≠ S_n) < η` under Theorem 4.1 hypotheses.
* `Papers.arxiv_2404_13559.prob_hasFullSymmetricGaloisGroup_of_isUniformIntIoc`: Theorem 4.1.
* `Papers.arxiv_2404_13559.prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox`: Theorem 1.1.
* `Papers.arxiv_2404_13559.exists_prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox`:
  canonical infinite-product instantiation of Theorem 1.1.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 4.1:
  `Papers.arxiv_2404_13559.prob_not_hasFullSymmetricGaloisGroup_lt_of_isUniformIntIoc`,
  `Papers.arxiv_2404_13559.prob_hasFullSymmetricGaloisGroup_of_isUniformIntIoc`.
* Section 1, Theorem 1.1:
  `Papers.arxiv_2404_13559.isUniformIntIoc_symmetricBox_iff`,
  `Papers.arxiv_2404_13559.prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox`,
  `Papers.arxiv_2404_13559.exists_prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2404_13559

/-! ### 1. Measurability and Asymptotic Decay Helpers -/

section Helpers

private lemma measurableSet_hasFullSymmetricGaloisGroup_monicOfCoeffs
    {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ζ : ℕ → Ω → ℤ)
    (hmeas : ∀ k < n, Measurable (ζ k)) :
    MeasurableSet {ω | HasFullSymmetricGaloisGroup
      ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} := by
  classical
  let P : (Fin n → ℤ) → Prop := fun c ↦
    HasFullSymmetricGaloisGroup
      ((monicOfCoeffs n (fun k ↦ if h : k < n then c ⟨k, h⟩ else 0)).map (Int.castRingHom ℚ))
  have hpre :
      {ω | HasFullSymmetricGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} =
        (fun ω (i : Fin n) ↦ ζ i ω) ⁻¹' {c : Fin n → ℤ | P c} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P]
    have hpoly :
        monicOfCoeffs n (fun k ↦ ζ k ω) =
          monicOfCoeffs n (fun k ↦ if h : k < n then ζ k ω else 0) :=
      (monicOfCoeffs_eq_iff n _ _).mpr fun k hk ↦ by simp [hk]
    rw [hpoly]
  have hmeas_fun : Measurable (fun ω (i : Fin n) ↦ ζ i ω) :=
    measurable_pi_iff.mpr fun i ↦ hmeas i.1 i.2
  rw [hpre]
  exact hmeas_fun MeasurableSet.of_discrete

private lemma eventually_nat_pow7_le_half_exp :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 7 ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have hlim :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (21 : ℝ) *
          Real.exp (-(1 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 3)))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 21 1 zero_lt_one).comp hu
  have hev := hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with n hn
  have hrpow_eq : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (21 : ℝ) = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (n : ℝ) 7]
    congr 1
    norm_num
  rw [hrpow_eq, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv] at hn
  have hexp_pos : 0 < Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := Real.exp_pos _
  rw [div_le_iff₀ hexp_pos] at hn
  linarith

private lemma eventually_gallagher_tail_lt {C_G η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ C_G * L ^ (-(1 / 14 : ℝ)) * Real.log L < η := by
  have hdecay :
      Tendsto (fun L : ℝ ↦ Real.log L * Real.exp (-(1 / 14 : ℝ) * Real.log L))
        atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 14)
      (by norm_num)).comp Real.tendsto_log_atTop
    refine h0.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with L hL
    simp [Real.rpow_one]
  have hmul :
      Tendsto (fun L : ℝ ↦ C_G * (Real.log L * Real.exp (-(1 / 14 : ℝ) * Real.log L)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul C_G
  filter_upwards [eventually_ge_atTop (2 : ℝ), hmul.eventually (gt_mem_nhds hη)] with L hL2 hlt
  refine ⟨hL2, ?_⟩
  have hLpos : 0 < L := by linarith
  have hrpow : L ^ (-(1 / 14 : ℝ)) = Real.exp (-(1 / 14 : ℝ) * Real.log L) := by
    rw [Real.rpow_def_of_pos hLpos]; ring_nf
  rw [hrpow]
  linarith

private lemma eventually_bkk_slow_tails_lt {K_U η : ℝ} (_hK_U : 0 < K_U) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop,
      27 ≤ L ∧ 1 < Real.log (Real.log L) ∧ 2 * Real.exp 1 ≤ (3 / 4 : ℝ) * Real.log L ∧
        1 / L < η / 4 ∧
        K_U * (2 : ℝ) ^ (-((1 / 4 : ℝ) * (Real.log L / Real.log (Real.log L)))) < η / 4 ∧
        K_U * (7 * ((L ^ ((1 : ℝ) / 7)) * Real.exp (-((3 / 16 : ℝ) * (L ^ ((1 : ℝ) / 7)))))) <
          η / 4 := by
  have hll_atTop : Tendsto (fun L : ℝ ↦ Real.log (Real.log L)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog34 : Tendsto (fun L : ℝ ↦ (3 / 4 : ℝ) * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hinvL : Tendsto (fun L : ℝ ↦ 1 / L) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hfrac_atTop : Tendsto (fun L : ℝ ↦ Real.log L / Real.log (Real.log L)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hll_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1,
      hll_atTop.eventually_gt_atTop 0] with L hlog1 hll_pos
    have hfac := Real.pow_div_factorial_le_exp (Real.log (Real.log L)) hll_pos.le 2
    have hexp_eq : Real.exp (Real.log (Real.log L)) = Real.log L :=
      Real.exp_log (zero_lt_one.trans hlog1)
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hexp_eq, hfac2] at hfac
    rw [div_le_div_iff₀ (by norm_num) hll_pos]
    nlinarith
  have hpow2_zero :
      Tendsto (fun L : ℝ ↦
        K_U * (2 : ℝ) ^ (-((1 / 4 : ℝ) * (Real.log L / Real.log (Real.log L))))) atTop (𝓝 0) := by
    have hexp0 :
        Tendsto (fun L : ℝ ↦
          Real.exp (-((1 / 4 : ℝ) * Real.log 2) * (Real.log L / Real.log (Real.log L))))
          atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith)).mpr hfrac_atTop)
    have heq :
        (fun L : ℝ ↦ K_U * (2 : ℝ) ^ (-((1 / 4 : ℝ) * (Real.log L / Real.log (Real.log L))))) =
        (fun L : ℝ ↦
          K_U * Real.exp (-((1 / 4 : ℝ) * Real.log 2) *
            (Real.log L / Real.log (Real.log L)))) := by
      ext L
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 2; ring
    rw [heq]
    simpa only [mul_zero] using hexp0.const_mul K_U
  have hu7 : Tendsto (fun L : ℝ ↦ L ^ ((1 : ℝ) / 7)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 7)
  have hterm2_zero :
      Tendsto (fun L : ℝ ↦
        K_U * (7 * ((L ^ ((1 : ℝ) / 7)) * Real.exp (-((3 / 16 : ℝ) * (L ^ ((1 : ℝ) / 7)))))))
        atTop (𝓝 0) := by
    have hbase :
        Tendsto (fun L : ℝ ↦
          (L ^ ((1 : ℝ) / 7)) * Real.exp (-((3 / 16 : ℝ) * (L ^ ((1 : ℝ) / 7)))))
          atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (3 / 16)
        (by norm_num)).comp hu7
      refine h0.congr' ?_
      filter_upwards [hu7.eventually_ge_atTop 0] with L hL
      simp [Real.rpow_one]
    simpa only [mul_zero] using (hbase.const_mul 7).const_mul K_U
  have hη4 : (0 : ℝ) < η / 4 := by linarith
  filter_upwards
    [eventually_ge_atTop (27 : ℝ),
     hll_atTop.eventually_gt_atTop 1,
     hlog34.eventually_ge_atTop (2 * Real.exp 1),
     hinvL.eventually (gt_mem_nhds hη4),
     hpow2_zero.eventually (gt_mem_nhds hη4),
     hterm2_zero.eventually (gt_mem_nhds hη4)]
    with L h27 hll1 hexp h1L ht1 ht2
  exact ⟨h27, hll1, hexp, h1L, ht1, ht2⟩

end Helpers

/-! ### 2. Main Uniform Galois Group Theorems (Theorems 4.1 and 1.1) -/

section MainTheorems

universe u

/-- Equivalence between uniform mass on the symmetric integer box `[-L, L] ∩ ℤ` and
`IsUniformIntIoc μ ξ (-(L : ℤ) - 1) (2 * L + 1)`. -/
theorem isUniformIntIoc_symmetricBox_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → ℤ} {L : ℕ} :
    IsUniformIntIoc μ ξ (-(L : ℤ) - 1) (2 * L + 1) ↔
      Measurable ξ ∧ ∀ z : ℤ,
        μ (ξ ⁻¹' {z}) =
          if z ∈ Finset.Icc (-(L : ℤ)) L then ((2 * L + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [isUniformIntIoc_iff, IsUniformIntIoc.symmetric_box_Ioc_eq_Icc]
  exact ⟨fun ⟨hm, _, hz⟩ ↦ ⟨hm, hz⟩, fun ⟨hm, hz⟩ ↦ ⟨hm, Nat.succ_pos _, hz⟩⟩

/-- **Uniform exceptional-event Galois bound on shifted slow-growth integer boxes**:
for every `η > 0`, there exists `N > 0` such that for any probability space `(Ω, μ)`, any
integers `L ≥ N`, `n ≥ 1`, and `a : ℤ` satisfying `L < n ^ 7 → |a| ≤ (1 / 2) * exp(n ^ (1 / 3))`,
and any independent family `ζ_0, ..., ζ_{n-1}` uniformly distributed on `(a, a + L] ∩ ℤ`,
`ℙ(G_f ≠ S_n) < η`. -/
theorem prob_not_hasFullSymmetricGaloisGroup_lt_of_isUniformIntIoc :
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, 0 < N ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (L n : ℕ) (a : ℤ), N ≤ L → 1 ≤ n →
          (L < n ^ 7 → |(a : ℝ)| ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
          ∀ (ζ : ℕ → Ω → ℤ),
            iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
            μ.real {ω | ¬ HasFullSymmetricGaloisGroup
              ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} < η := by
  intro η hη
  obtain ⟨C_G, hC_G_pos, hGal⟩ := measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher.{u}
  obtain ⟨C_B, hC_B_pos, c_B, hc_B_pos, hBKK⟩ :=
    measureReal_not_containsAlternatingGaloisGroup_le_bkk.{u}
  obtain ⟨K_U, hK_U_pos, hUnif_all⟩ := prob_isSquare_discr_le_of_isUniformIntIoc.{u}
  obtain ⟨N_U, _, hUnif⟩ := hUnif_all (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hM₀_ev :
      ∀ᶠ n : ℕ in atTop,
        9 ≤ n ∧ (n : ℝ) ^ 7 ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) ∧
          C_B * (n : ℝ) ^ (-c_B) < η / 4 := by
    have hCB_zero : Tendsto (fun n : ℕ ↦ C_B * (n : ℝ) ^ (-c_B)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ C_B * (n : ℝ) ^ (-c_B)) atTop (𝓝 (C_B * 0)) :=
        ((tendsto_rpow_neg_atTop hc_B_pos).comp tendsto_natCast_atTop_atTop).const_mul C_B
      rwa [mul_zero] at h0
    filter_upwards [eventually_ge_atTop 9, eventually_nat_pow7_le_half_exp,
      hCB_zero.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 4))]
      with n hn9 hpow hCB
    exact ⟨hn9, hpow, hCB⟩
  rw [eventually_atTop] at hM₀_ev
  obtain ⟨M₀, hM₀⟩ := hM₀_ev
  have hL_ev :=
    (eventually_gallagher_tail_lt (C_G := C_G) hη).and
      (eventually_bkk_slow_tails_lt hK_U_pos hη)
  rw [eventually_atTop] at hL_ev
  obtain ⟨L₀, hL₀⟩ := hL_ev
  let N : ℕ := max (max N_U 33730) (max (M₀ ^ 7) (Nat.ceil L₀))
  have hNpos : 0 < N := by omega
  refine ⟨N, hNpos, fun {Ω} _ μ _ L n a hNL hn1 ha_cond ζ hind hunif ↦ ?_⟩
  have hL_ge_L₀ : L₀ ≤ (L : ℝ) :=
    (Nat.le_ceil L₀).trans
      (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hNL))
  obtain ⟨⟨hL2_real, hGal_lt⟩, ⟨hL27, hll1, hexp_log, h1L_lt, ht1_lt, ht2_lt⟩⟩ :=
    hL₀ (L : ℝ) hL_ge_L₀
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlog_ll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith
  by_cases hL_ge_n7 : n ^ 7 ≤ L
  · have hL2 : 2 ≤ L := by omega
    have hG := hGal hn1 hL2 hind hunif
    have hn7_le_L : (n : ℝ) ^ 7 ≤ (L : ℝ) := by exact_mod_cast hL_ge_n7
    have hn3_le : (n : ℝ) ^ 3 ≤ (L : ℝ) ^ ((3 : ℝ) / 7) := by
      have h1 : ((n : ℝ) ^ 7) ^ ((3 : ℝ) / 7) ≤ (L : ℝ) ^ ((3 : ℝ) / 7) :=
        Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n) 7) hn7_le_L (by norm_num)
      rwa [← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_mul (Nat.cast_nonneg n),
        show (7 : ℕ) * ((3 : ℝ) / 7) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1
    have hsqrt_eq : Real.sqrt (L : ℝ) = (L : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hrpow_div :
        (L : ℝ) ^ ((3 : ℝ) / 7) / (L : ℝ) ^ ((1 : ℝ) / 2) = (L : ℝ) ^ (-(1 / 14 : ℝ)) := by
      rw [← Real.rpow_sub hLpos]
      congr 1
      norm_num
    have hbound :
        C_G * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) ≤
          C_G * (L : ℝ) ^ (-(1 / 14 : ℝ)) * Real.log (L : ℝ) := by
      calc C_G * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ)
          ≤ C_G * (L : ℝ) ^ ((3 : ℝ) / 7) * Real.log (L : ℝ) / (L : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [hsqrt_eq]
            gcongr
        _ = C_G * ((L : ℝ) ^ ((3 : ℝ) / 7) / (L : ℝ) ^ ((1 : ℝ) / 2)) * Real.log (L : ℝ) := by
            ring
        _ = C_G * (L : ℝ) ^ (-(1 / 14 : ℝ)) * Real.log (L : ℝ) := by rw [hrpow_div]
    exact (hG.trans hbound).trans_lt hGal_lt
  · push Not at hL_ge_n7
    have hn_gt_M₀ : M₀ < n := by
      by_contra hle
      push Not at hle
      have hpow : n ^ 7 ≤ M₀ ^ 7 := Nat.pow_le_pow_left hle 7
      have hM7 : M₀ ^ 7 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hNL)
      omega
    have hn_ge_M₀ : M₀ ≤ n := hn_gt_M₀.le
    obtain ⟨hn9, hn7_exp, hCB_lt⟩ := hM₀ n hn_ge_M₀
    have ha_bd := ha_cond hL_ge_n7
    have hL_real_lt : (L : ℝ) ≤ (n : ℝ) ^ 7 := by exact_mod_cast hL_ge_n7.le
    have hbox :
        ∀ k ∈ Finset.Ioc a (a + (L : ℤ)),
          |(k : ℝ)| ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hka : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.le
      have hkaL : (k : ℝ) ≤ (a : ℝ) + (L : ℝ) := by exact_mod_cast hk.2
      have hk_upper : (k : ℝ) ≤ |(a : ℝ)| + (L : ℝ) := by
        linarith [le_abs_self (a : ℝ)]
      have hk_lower : -(|(a : ℝ)| + (L : ℝ)) ≤ (k : ℝ) := by
        have hneg : -(k : ℝ) ≤ |(a : ℝ)| := (neg_le_neg hka).trans (neg_le_abs _)
        linarith
      have hsum : |(a : ℝ)| + (L : ℝ) ≤ Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
        linarith [ha_bd, hL_real_lt, hn7_exp]
      exact (abs_le.mpr ⟨hk_lower, hk_upper⟩).trans hsum
    have hsub :
        {ω | ¬ HasFullSymmetricGaloisGroup
            ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} ⊆
          {ω | ¬ ContainsAlternatingGaloisGroup
              ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} ∪
            {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} := by
      intro ω hω
      exact not_containsAlternating_or_isSquare_discr_of_not_hasFullSymmetric _ hω
    have hunion :
        μ.real {ω | ¬ HasFullSymmetricGaloisGroup
            ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} ≤
          μ.real {ω | ¬ ContainsAlternatingGaloisGroup
              ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} +
            μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hL33730 : 33730 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hNL)
    have hLN_U : N_U ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hNL)
    have hB := hBKK hn1 hL33730 hbox hind hunif
    have hU := hUnif (1 / 16 : ℝ) (by norm_num) (by norm_num) μ a L n (by omega) hLN_U ζ hind hunif
    have hterm1_lt :
        K_U * (2 : ℝ) ^
            (-((1 / 2 : ℝ) - (1 / 4 : ℝ)) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) <
          η / 4 := by
      have hexp_eq :
          -((1 / 2 : ℝ) - (1 / 4 : ℝ)) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) =
          -((1 / 4 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by ring
      rwa [hexp_eq]
    have hterm2_lt :
        K_U * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
            ((2 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.log (L : ℝ))) ^
              (((1 / 4 : ℝ) - (1 / 16 : ℝ)) * (n : ℝ))) <
          η / 4 := by
      have hlog_div_le : Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤ Real.log (L : ℝ) :=
        div_le_self hlog_pos.le hll1.le
      have h1m_pos : 0 < (3 / 4 : ℝ) * Real.log (L : ℝ) := by positivity
      have hbase_le : (2 : ℝ) / ((3 / 4 : ℝ) * Real.log (L : ℝ)) ≤ (Real.exp 1)⁻¹ := by
        rw [div_le_iff₀ h1m_pos, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
        linarith [hexp_log]
      have hL17_pos : 0 < (L : ℝ) ^ ((1 : ℝ) / 7) := Real.rpow_pos_of_pos hLpos _
      have hL17_le_n : (L : ℝ) ^ ((1 : ℝ) / 7) ≤ (n : ℝ) := by
        have h1 : (L : ℝ) ^ ((1 : ℝ) / 7) ≤ ((n : ℝ) ^ 7) ^ ((1 : ℝ) / 7) :=
          Real.rpow_le_rpow hLpos.le hL_real_lt (by norm_num)
        rwa [← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_mul (Nat.cast_nonneg n),
          show (7 : ℕ) * ((1 : ℝ) / 7) = 1 by norm_num, Real.rpow_one] at h1
      have hrpow_le_exp :
          ((2 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.log (L : ℝ))) ^
              (((1 / 4 : ℝ) - (1 / 16 : ℝ)) * (n : ℝ)) ≤
            Real.exp (-((3 / 16 : ℝ) * ((L : ℝ) ^ ((1 : ℝ) / 7)))) := by
        have hnorm1 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
        have hnorm2 : ((1 / 4 : ℝ) - (1 / 16 : ℝ)) = 3 / 16 := by norm_num
        rw [hnorm1, hnorm2]
        calc ((2 : ℝ) / ((3 / 4 : ℝ) * Real.log (L : ℝ))) ^ ((3 / 16 : ℝ) * (n : ℝ))
            ≤ ((Real.exp 1)⁻¹) ^ ((3 / 16 : ℝ) * (n : ℝ)) :=
              Real.rpow_le_rpow (div_nonneg (by norm_num) h1m_pos.le) hbase_le (by positivity)
          _ = Real.exp (-((3 / 16 : ℝ) * (n : ℝ))) := by
              rw [← Real.exp_neg, ← Real.exp_mul]; congr 1; ring
          _ ≤ Real.exp (-((3 / 16 : ℝ) * ((L : ℝ) ^ ((1 : ℝ) / 7)))) :=
              Real.exp_le_exp.mpr (by linarith)
      have hlog_le_7 : Real.log (L : ℝ) ≤ 7 * (L : ℝ) ^ ((1 : ℝ) / 7) := by
        have hlog17 : Real.log ((L : ℝ) ^ ((1 : ℝ) / 7)) ≤ (L : ℝ) ^ ((1 : ℝ) / 7) :=
          (Real.log_le_sub_one_of_pos hL17_pos).trans (by linarith)
        rw [Real.log_rpow hLpos] at hlog17
        linarith
      have hprod_le :
          (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
              ((2 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.log (L : ℝ))) ^
                (((1 / 4 : ℝ) - (1 / 16 : ℝ)) * (n : ℝ)) ≤
            7 * (((L : ℝ) ^ ((1 : ℝ) / 7)) *
              Real.exp (-((3 / 16 : ℝ) * ((L : ℝ) ^ ((1 : ℝ) / 7))))) := by
        calc (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                ((2 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.log (L : ℝ))) ^
                  (((1 / 4 : ℝ) - (1 / 16 : ℝ)) * (n : ℝ))
            ≤ Real.log (L : ℝ) * Real.exp (-((3 / 16 : ℝ) * ((L : ℝ) ^ ((1 : ℝ) / 7)))) := by
              refine mul_le_mul hlog_div_le hrpow_le_exp ?_ hlog_pos.le
              have : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
              rw [this]
              exact Real.rpow_nonneg (div_nonneg (by norm_num) h1m_pos.le) _
          _ ≤ (7 * (L : ℝ) ^ ((1 : ℝ) / 7)) *
                Real.exp (-((3 / 16 : ℝ) * ((L : ℝ) ^ ((1 : ℝ) / 7)))) :=
              mul_le_mul_of_nonneg_right hlog_le_7 (Real.exp_pos _).le
          _ = 7 * (((L : ℝ) ^ ((1 : ℝ) / 7)) *
                Real.exp (-((3 / 16 : ℝ) * ((L : ℝ) ^ ((1 : ℝ) / 7))))) := by ring
      exact (mul_le_mul_of_nonneg_left hprod_le hK_U_pos.le).trans_lt ht2_lt
    have hU' :
        μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} < η / 4 + η / 4 := by
      have hU_add :
          μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤
            K_U * (2 : ℝ) ^
                (-((1 / 2 : ℝ) - (1 / 4 : ℝ)) *
                  (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
              K_U * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                  ((2 : ℝ) / ((1 - (1 / 4 : ℝ)) * Real.log (L : ℝ))) ^
                    (((1 / 4 : ℝ) - (1 / 16 : ℝ)) * (n : ℝ))) := by
        simpa only [mul_add] using hU
      exact hU_add.trans_lt (add_lt_add hterm1_lt hterm2_lt)
    linarith [hunion, hB, hU', h1L_lt, hCB_lt]

/-- **Theorem 4.1: full symmetric Galois group convergence on shifted
slow-growth integer boxes.**
As `L → ∞`, the probability that `X^n + ∑_{k < n} ζ_k X^k` (with independent coefficients uniform
on `(a, a + L] ∩ ℤ`) has full symmetric Galois group `S_n` over `ℚ` converges to `1` uniformly
over all `(n, a)` satisfying `n ≥ 1` and `L < n ^ 7 → |a| ≤ (1 / 2) * exp(n ^ (1 / 3))`. -/
theorem prob_hasFullSymmetricGaloisGroup_of_isUniformIntIoc :
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, 0 < N ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (L n : ℕ) (a : ℤ), N ≤ L → 1 ≤ n →
          (L < n ^ 7 → |(a : ℝ)| ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))) →
          ∀ (ζ : ℕ → Ω → ℤ),
            iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
            1 - η < μ.real {ω | HasFullSymmetricGaloisGroup
              ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} := by
  intro η hη
  obtain ⟨N, hNpos, hN⟩ := prob_not_hasFullSymmetricGaloisGroup_lt_of_isUniformIntIoc.{u} η hη
  refine ⟨N, hNpos, fun {Ω} _ μ _ L n a hNL hn1 ha_cond ζ hind hunif ↦ ?_⟩
  have hlt := hN μ L n a hNL hn1 ha_cond ζ hind hunif
  have hmeas := measurableSet_hasFullSymmetricGaloisGroup_monicOfCoeffs n ζ
    (fun k hk ↦ (hunif k hk).measurable)
  have hcompl :
      μ.real {ω | ¬ HasFullSymmetricGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} =
        1 - μ.real {ω | HasFullSymmetricGaloisGroup
          ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} := by
    have heq :
        {ω | ¬ HasFullSymmetricGaloisGroup
            ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} =
          ({ω | HasFullSymmetricGaloisGroup
            ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))})ᶜ := rfl
    rw [heq, measureReal_compl hmeas, probReal_univ]
  linarith

/-- **Theorem 1.1: full symmetric Galois group convergence on symmetric
integer boxes.**
For random monic polynomials `X^n + ∑_{k < n} ζ_k X^k` with independent coefficients `ζ_k`
uniformly distributed on the symmetric integer box `[-L, L] ∩ ℤ`,
`lim_{L → ∞} ℙ(G_f = S_n) = 1` uniformly in `n ≥ 1`. -/
theorem prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox :
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, 0 < N ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (L n : ℕ), N ≤ L → 1 ≤ n →
          ∀ (ζ : ℕ → Ω → ℤ),
            iIndepFun ζ μ →
            (∀ k < n, Measurable (ζ k) ∧ ∀ z : ℤ,
              μ (ζ k ⁻¹' {z}) =
                if z ∈ Finset.Icc (-(L : ℤ)) L then ((2 * L + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) →
            1 - η < μ.real {ω | HasFullSymmetricGaloisGroup
              ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} := by
  intro η hη
  obtain ⟨N', hN'pos, hThm41⟩ := prob_hasFullSymmetricGaloisGroup_of_isUniformIntIoc.{u} η hη
  have hM₁_ev := eventually_nat_pow7_le_half_exp
  rw [eventually_atTop] at hM₁_ev
  obtain ⟨M₁, hM₁⟩ := hM₁_ev
  let N : ℕ := max N' (M₁ ^ 7)
  have hNpos : 0 < N := lt_of_lt_of_le hN'pos (le_max_left _ _)
  refine ⟨N, hNpos, fun {Ω} _ μ _ L n hNL hn1 ζ hind hunif ↦ ?_⟩
  have hN'L' : N' ≤ 2 * L + 1 := by
    have : N' ≤ L := (le_max_left _ _).trans hNL
    omega
  have ha_cond :
      2 * L + 1 < n ^ 7 →
        |((-(L : ℤ) - 1 : ℤ) : ℝ)| ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
    intro hlt
    have hM7 : M₁ ^ 7 ≤ L := (le_max_right _ _).trans hNL
    have hn_ge_M₁ : M₁ ≤ n := by
      by_contra hltM
      push Not at hltM
      have hpow : n ^ 7 ≤ M₁ ^ 7 := Nat.pow_le_pow_left hltM.le 7
      omega
    have hpow7_exp := hM₁ n hn_ge_M₁
    have habs_le : |((-(L : ℤ) - 1 : ℤ) : ℝ)| ≤ (n : ℝ) ^ 7 := by
      have h1 : ((-(L : ℤ) - 1 : ℤ) : ℝ) = -((L : ℝ) + 1) := by push_cast; ring
      rw [h1, abs_neg, abs_of_nonneg (by positivity)]
      have hnat : L + 1 ≤ n ^ 7 := by omega
      exact_mod_cast hnat
    exact habs_le.trans hpow7_exp
  have hunif_ioc : ∀ k < n, IsUniformIntIoc μ (ζ k) (-(L : ℤ) - 1) (2 * L + 1) :=
    fun k hk ↦ isUniformIntIoc_symmetricBox_iff.mpr (hunif k hk)
  exact hThm41 μ (2 * L + 1) n (-(L : ℤ) - 1) hN'L' hn1 ha_cond ζ hind hunif_ioc

/-- **Canonical symmetric-box probability-space instantiation of Theorem 1.1**:
on the product space `(ℕ → ℤ, Measure.infinitePi ν)` with coordinate projections `ω ↦ ω k`
distributed i.i.d. uniformly on `[-L, L] ∩ ℤ`, `ℙ(G_f = S_n) > 1 - η` uniformly for all `L ≥ N`
and all `n ≥ 1`. -/
theorem exists_prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox :
    ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, 0 < N ∧
        ∀ L n : ℕ, N ≤ L → 1 ≤ n →
          ∃ (μ : Measure (ℕ → ℤ)), IsProbabilityMeasure μ ∧
            iIndepFun (fun k (ω : ℕ → ℤ) ↦ ω k) μ ∧
            (∀ k : ℕ, ∀ z : ℤ,
              μ ((fun ω : ℕ → ℤ ↦ ω k) ⁻¹' {z}) =
                if z ∈ Finset.Icc (-(L : ℤ)) L then ((2 * L + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) ∧
            1 - η < μ.real {ω | HasFullSymmetricGaloisGroup
              ((monicOfCoeffs n (fun k ↦ ω k)).map (Int.castRingHom ℚ))} := by
  intro η hη
  obtain ⟨N, hNpos, hThm⟩ := prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox.{0} η hη
  refine ⟨N, hNpos, fun L n hNL hn1 ↦ ?_⟩
  obtain ⟨μ, hμ_prob, hind, hunif⟩ :=
    exists_iIndepFun_isUniformIntIoc (-(L : ℤ) - 1) (2 * L + 1) (Nat.succ_pos _)
  refine ⟨μ, hμ_prob, hind, fun k z ↦ (hunif k).symmetric_box z, ?_⟩
  exact hThm μ L n hNL hn1 (fun k ω ↦ ω k) hind
    (fun k _ ↦ ⟨measurable_pi_apply k, fun z ↦ (hunif k).symmetric_box z⟩)

end MainTheorems

end Papers.arxiv_2404_13559
