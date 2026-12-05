module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Arman, Andriy Bondarenko, Fedor
   Nazarov, Andriy Prymak, Danylo Radchenko, "Small volume bodies of constant width",
   arXiv:2405.18501 (v2), https://arxiv.org/abs/2405.18501 (DOI:
   https://doi.org/10.1093/imrn/rnaf020). Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18501.EffectiveRadius
public import Papers.arxiv_2405_18501.IntegralIdentity
public import Papers.arxiv_2405_18501.PolynomialAnalysis

import Papers.arxiv_2405_18501.VolumeEstimate

/-!
# Small-Volume Constant-Width Bodies and Resolution of Schramm's Question

This module completes the formalization of Arman, Bondarenko, Nazarov, Prymak, and Radchenko,
*Small volume bodies of constant width*, establishing the finite-dimensional effective-radius
estimates (Eq. (5) and Eq. (6)), the sharp asymptotic bound `r_n < c` for every
`c > s / 2` (in particular `r_n < 9 / 10` for all sufficiently large `n`), the main exponential
sub-ball volume theorem (Theorem 1), the affirmative resolution of Schramm's
uniform-gap question across all `n ≥ 2` together with `n = 1` boundary sharpness, and an explicit
quantitative dimension threshold (`n ≥ 10000`) with a concrete witness in `ℝ¹⁰⁰⁰⁰`.

## Main declarations

- `ConvexBody.volumeRadius_constWidthBody_le_of_subset_cornerTriangle`,
  `ConvexBody.minConstantWidthVolumeRadius_le_of_subset_cornerTriangle`: effective-radius upper
  bounds Eq. (5) from any positive corner triangle `Real.cornerTriangle α β` containing
  `Real.subQuadSet`.
- `ConvexBody.volumeRadius_constWidthBody_le_optRadius`,
  `ConvexBody.minConstantWidthVolumeRadius_le_optRadius`: optimal effective-radius upper bounds
  Eq. (6) in terms of `Real.optRadius`.
- `Real.tendsto_add_one_rpow_inv_atTop`,
  `ConvexBody.eventually_volumeRadius_constWidthBody_lt`,
  `ConvexBody.eventually_minConstantWidthVolumeRadius_lt`,
  `ConvexBody.eventually_volumeRadius_constWidthBody_lt_nine_tenths`,
  `ConvexBody.eventually_minConstantWidthVolumeRadius_lt_nine_tenths`,
  `ConvexBody.exists_nat_forall_ge_minConstantWidthVolumeRadius_lt_nine_tenths`: convergence
  `(n + 1) ^ (1 / n) → 1`, sharp asymptotic bound `< c` for every `c > Real.optRadius / 2`, and the
  `9 / 10` asymptotic effective-radius bound (`main.tex:156, 325–328`).
- `ConvexBody.eventually_volume_real_constWidthBody_lt`,
  `ConvexBody.exists_nat_forall_ge_constWidthBody_volume_lt`,
  `ConvexBody.exists_nat_forall_ge_exists_hasConstantWidth_two_volume_lt`: constructive and
  existential forms of the main exponential volume bound (Theorem 1).
- `ConvexBody.exists_pos_forall_two_le_volumeRadius_constWidthBody_le`,
  `ConvexBody.exists_pos_forall_two_le_minConstantWidthVolumeRadius_le`,
  `ConvexBody.not_exists_pos_forall_one_le_minConstantWidthVolumeRadius_le`: uniform
  effective-radius gap `≤ 1 - ε` across all `n ≥ 2` answering Schramm's question
  (`main.tex:155–156, 335–340`), and sharpness showing failure at `n = 1`.
- `ConvexBody.volume_real_constWidthBody_lt_of_ge`,
  `ConvexBody.volumeRadius_constWidthBody_lt_nine_tenths_of_ge`,
  `ConvexBody.minConstantWidthVolumeRadius_lt_nine_tenths_of_ge`,
  `ConvexBody.constWidthBody_ten_thousand_spec`: explicit quantitative threshold `n ≥ 10000` and
  concrete witness in `EuclideanSpace ℝ (Fin 10000)`.

## Source correspondence

Source: `main.tex`.

- Introduction (`main.tex:155–156`):
  `ConvexBody.eventually_minConstantWidthVolumeRadius_lt_nine_tenths`,
  `ConvexBody.exists_nat_forall_ge_minConstantWidthVolumeRadius_lt_nine_tenths`,
  `ConvexBody.exists_pos_forall_two_le_minConstantWidthVolumeRadius_le`.
- Theorem 1 (`main.tex:158–160`):
  `ConvexBody.eventually_volume_real_constWidthBody_lt`,
  `ConvexBody.exists_nat_forall_ge_constWidthBody_volume_lt`,
  `ConvexBody.exists_nat_forall_ge_exists_hasConstantWidth_two_volume_lt`.
- Section 3, Eq. (5) (`main.tex:316–318`):
  `ConvexBody.volumeRadius_constWidthBody_le_of_subset_cornerTriangle`,
  `ConvexBody.minConstantWidthVolumeRadius_le_of_subset_cornerTriangle`.
- Section 3, Eq. (6) (`main.tex:320–323`):
  `ConvexBody.volumeRadius_constWidthBody_le_optRadius`,
  `ConvexBody.minConstantWidthVolumeRadius_le_optRadius`.
- Section 3, asymptotic conclusion (`main.tex:325–328`):
  `Real.tendsto_add_one_rpow_inv_atTop`,
  `ConvexBody.eventually_volumeRadius_constWidthBody_lt`,
  `ConvexBody.eventually_minConstantWidthVolumeRadius_lt`,
  `ConvexBody.eventually_volumeRadius_constWidthBody_lt_nine_tenths`.
- Section 3, Schramm's Corollary 4 (`main.tex:335–340`):
  `ConvexBody.exists_pos_forall_two_le_volumeRadius_constWidthBody_le`,
  `ConvexBody.exists_pos_forall_two_le_minConstantWidthVolumeRadius_le`,
  `ConvexBody.not_exists_pos_forall_one_le_minConstantWidthVolumeRadius_le`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2405_18501

/-! ### Limit `(n + 1) ^ (1 / n) → 1` -/

namespace Real

/-- The sequence `(n + 1 : ℝ) ^ ((n : ℝ)⁻¹)` converges to `1` along `Filter.atTop`. -/
theorem tendsto_add_one_rpow_inv_atTop :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ ((n : ℝ)⁻¹)) atTop (nhds 1) := by
  have ht : Tendsto (fun x : ℝ ↦ x ^ (1 / (1 * x + (-1)))) atTop (nhds 1) :=
    tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one
  have hcomp :=
    ht.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hexp : (1 : ℝ) / (1 * ((n : ℝ) + 1) + -1) = (n : ℝ)⁻¹ := by
    rw [show (1 : ℝ) * ((n : ℝ) + 1) + -1 = (n : ℝ) by ring, one_div]
  rw [hexp]

end Real

namespace ConvexBody

/-! ### Effective-Radius Bounds -/

/-- For every positive integer `n` and positive reals `α, β` whose corner triangle
`Real.cornerTriangle α β` contains `Real.subQuadSet`, the volume radius of `constWidthBody n` is at
most `(1 / 2) * (n + 1) ^ (n⁻¹) * √(α ^ 2 + β ^ 2)`. -/
theorem volumeRadius_constWidthBody_le_of_subset_cornerTriangle (n : ℕ) [NeZero n] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsub : Real.subQuadSet ⊆ Real.cornerTriangle α β) :
    (constWidthBody n).volumeRadius ≤
      (1 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n : ℝ)⁻¹) * √(α ^ 2 + β ^ 2) := by
  rw [volumeRadius_le_iff_volume_real_le (by positivity), finrank_euclideanSpace_fin,
    coe_constWidthBody]
  have hpow :
      ((1 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n : ℝ)⁻¹) * √(α ^ 2 + β ^ 2)) ^ n =
        (n + 1 : ℝ) * (√(α ^ 2 + β ^ 2) / 2) ^ n := by
    rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n), div_pow,
      div_pow, one_pow]
    ring
  rw [hpow]
  exact EuclideanSpace.volume_real_constWidthSet_le_of_subset_cornerTriangle n hα hβ hsub

/-- For every positive integer `n` and positive reals `α, β` whose corner triangle
`Real.cornerTriangle α β` contains `Real.subQuadSet`, the minimum constant-width-`2` volume radius
`minConstantWidthVolumeRadius n` is at most `(1 / 2) * (n + 1) ^ (n⁻¹) * √(α ^ 2 + β ^ 2)`. -/
theorem minConstantWidthVolumeRadius_le_of_subset_cornerTriangle (n : ℕ) [NeZero n] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsub : Real.subQuadSet ⊆ Real.cornerTriangle α β) :
    minConstantWidthVolumeRadius n ≤
      (1 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n : ℝ)⁻¹) * √(α ^ 2 + β ^ 2) :=
  (minConstantWidthVolumeRadius_le_constWidthBody n).trans
    (volumeRadius_constWidthBody_le_of_subset_cornerTriangle n hα hβ hsub)

/-- For every positive integer `n`, the volume radius of `constWidthBody n` is at most
`(1 / 2) * (n + 1) ^ (n⁻¹) * Real.optRadius`. -/
theorem volumeRadius_constWidthBody_le_optRadius (n : ℕ) [NeZero n] :
    (constWidthBody n).volumeRadius ≤
      (1 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n : ℝ)⁻¹) * Real.optRadius := by
  obtain ⟨α, hα, β, hβ, hsub, hreq⟩ := Real.isLeast_cornerTriangle_optRadius.1
  rw [hreq]
  exact volumeRadius_constWidthBody_le_of_subset_cornerTriangle n hα hβ hsub

/-- For every positive integer `n`, the minimum constant-width-`2` volume radius
`minConstantWidthVolumeRadius n` is at most `(1 / 2) * (n + 1) ^ (n⁻¹) * Real.optRadius`. -/
theorem minConstantWidthVolumeRadius_le_optRadius (n : ℕ) [NeZero n] :
    minConstantWidthVolumeRadius n ≤
      (1 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n : ℝ)⁻¹) * Real.optRadius :=
  (minConstantWidthVolumeRadius_le_constWidthBody n).trans
    (volumeRadius_constWidthBody_le_optRadius n)

/-! ### Asymptotic Effective-Radius Bounds -/

/-- For every `c > Real.optRadius / 2`, the volume radius of `constWidthBody n` is eventually
strictly less than `c` as `n → ∞`. -/
theorem eventually_volumeRadius_constWidthBody_lt {c : ℝ} (hc : Real.optRadius / 2 < c) :
    ∀ᶠ n in atTop, (constWidthBody n).volumeRadius < c := by
  have hlim :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n + 1 : ℝ) ^ ((n : ℝ)⁻¹) * Real.optRadius) atTop
        (nhds (Real.optRadius / 2)) := by
    have h := (Real.tendsto_add_one_rpow_inv_atTop.const_mul (1 / 2 : ℝ)).mul_const Real.optRadius
    rwa [show (1 / 2 : ℝ) * 1 * Real.optRadius = Real.optRadius / 2 by ring] at h
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hlim).2 c hc] with n hn1 hlt
  have : NeZero n := ⟨by omega⟩
  exact (volumeRadius_constWidthBody_le_optRadius n).trans_lt hlt

/-- For every `c > Real.optRadius / 2`, the minimum constant-width-`2` volume radius
`minConstantWidthVolumeRadius n` is eventually strictly less than `c` as `n → ∞`. -/
theorem eventually_minConstantWidthVolumeRadius_lt {c : ℝ} (hc : Real.optRadius / 2 < c) :
    ∀ᶠ n in atTop, minConstantWidthVolumeRadius n < c := by
  filter_upwards [eventually_volumeRadius_constWidthBody_lt hc] with n hn
  exact (minConstantWidthVolumeRadius_le_constWidthBody n).trans_lt hn

/-- The volume radius of `constWidthBody n` is strictly less than `9 / 10` for all sufficiently
large `n`. -/
theorem eventually_volumeRadius_constWidthBody_lt_nine_tenths :
    ∀ᶠ n in atTop, (constWidthBody n).volumeRadius < 9 / 10 :=
  eventually_volumeRadius_constWidthBody_lt Real.half_optRadius_lt_nine_tenths

/-- The minimum constant-width-`2` volume radius `minConstantWidthVolumeRadius n` is strictly less
than `9 / 10` for all sufficiently large `n`. -/
theorem eventually_minConstantWidthVolumeRadius_lt_nine_tenths :
    ∀ᶠ n in atTop, minConstantWidthVolumeRadius n < 9 / 10 :=
  eventually_minConstantWidthVolumeRadius_lt Real.half_optRadius_lt_nine_tenths

/-- There exists a dimension threshold `N` such that `minConstantWidthVolumeRadius n < 9 / 10` for
every `n ≥ N`. -/
theorem exists_nat_forall_ge_minConstantWidthVolumeRadius_lt_nine_tenths :
    ∃ N : ℕ, ∀ n ≥ N, minConstantWidthVolumeRadius n < 9 / 10 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_minConstantWidthVolumeRadius_lt_nine_tenths
  exact ⟨N, fun n hn ↦ hN n hn⟩

/-! ### Exponential Sub-Ball Volume Bounds -/

/-- For all sufficiently large `n`, the Lebesgue volume of `constWidthBody n` in `ℝⁿ` is strictly
less than `(9 / 10) ^ n` times the volume of the unit ball `Metric.closedBall 0 1`. -/
theorem eventually_volume_real_constWidthBody_lt :
    ∀ᶠ n in atTop,
      volume.real (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) <
        (9 / 10 : ℝ) ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_volumeRadius_constWidthBody_lt_nine_tenths] with n hn1 hlt
  have : NeZero n := ⟨by omega⟩
  have hvol := (volumeRadius_lt_iff_volume_real_lt (by norm_num : (0 : ℝ) ≤ 9 / 10)).mp hlt
  rwa [finrank_euclideanSpace_fin] at hvol

/-- Constructive exponential volume bound: there exists `N : ℕ` such that for every `n ≥ N`,
`constWidthBody n` is a full-dimensional convex body in `ℝⁿ` of constant width `2` whose Lebesgue
volume is strictly less than `(9 / 10) ^ n` times the volume of the unit ball. -/
theorem exists_nat_forall_ge_constWidthBody_volume_lt :
    ∃ N : ℕ, ∀ n ≥ N,
      Convex.IsConvexBody (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) ∧
        (constWidthBody n).HasConstantWidth 2 ∧
        volume.real (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) <
          (9 / 10 : ℝ) ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_volume_real_constWidthBody_lt
  refine ⟨N, fun n hn ↦ ⟨?_, hasConstantWidth_constWidthBody n, hN n hn⟩⟩
  rw [coe_constWidthBody]
  exact isConvexBody_constWidthSet n

/-- There exists `N : ℕ` such that for every `n ≥ N`, there exists a full-dimensional convex body
`M` in `EuclideanSpace ℝ (Fin n)` of constant width `2` whose Lebesgue volume is strictly less than
`(9 / 10) ^ n` times the volume of the unit ball `Metric.closedBall 0 1`. -/
theorem exists_nat_forall_ge_exists_hasConstantWidth_two_volume_lt :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ M : ConvexBody (EuclideanSpace ℝ (Fin n)),
        Convex.IsConvexBody (M : Set (EuclideanSpace ℝ (Fin n))) ∧
          M.HasConstantWidth 2 ∧
          volume.real (M : Set (EuclideanSpace ℝ (Fin n))) <
            (9 / 10 : ℝ) ^ n *
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨N, hN⟩ := exists_nat_forall_ge_constWidthBody_volume_lt
  exact ⟨N, fun n hn ↦ ⟨constWidthBody n, hN n hn⟩⟩

/-! ### Uniform Effective-Radius Gap Across `n ≥ 2` and `n = 1` Sharpness -/

/-- Constructive uniform sub-ball gap: there exists `ε > 0` such that
`(constWidthBody n).volumeRadius ≤ 1 - ε` for all `n ≥ 2`. -/
theorem exists_pos_forall_two_le_volumeRadius_constWidthBody_le :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n ≥ 2, (constWidthBody n).volumeRadius ≤ 1 - ε := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_volumeRadius_constWidthBody_lt_nine_tenths
  let T : Finset ℝ :=
    insert (1 / 10 : ℝ)
      ((Finset.Ico 2 n₀).image fun k ↦ 1 - (constWidthBody k).volumeRadius)
  have hT_ne : T.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := T.min' hT_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · norm_num
    · rcases Finset.mem_image.mp hx_img with ⟨k, hk, rfl⟩
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      linarith [volumeRadius_constWidthBody_lt_one hk2]
  refine ⟨ε, hε_pos, fun n hn ↦ ?_⟩
  rcases lt_or_ge n n₀ with hlt | hge
  · have hmem : 1 - (constWidthBody n).volumeRadius ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨hn, hlt⟩))
    have hmin : ε ≤ 1 - (constWidthBody n).volumeRadius := Finset.min'_le T _ hmem
    linarith
  · have hmin : ε ≤ 1 / 10 := Finset.min'_le T _ (Finset.mem_insert_self _ _)
    have hlt9 : (constWidthBody n).volumeRadius < 9 / 10 := hn₀ n hge
    linarith

/-- Affirmative answer to Schramm's question: there exists `ε > 0` such that
`minConstantWidthVolumeRadius n ≤ 1 - ε` for every dimension `n ≥ 2`. -/
theorem exists_pos_forall_two_le_minConstantWidthVolumeRadius_le :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n ≥ 2, minConstantWidthVolumeRadius n ≤ 1 - ε := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_forall_two_le_volumeRadius_constWidthBody_le
  exact ⟨ε, hε, fun n hn ↦ (minConstantWidthVolumeRadius_le_constWidthBody n).trans (hle n hn)⟩

/-- Boundary sharpness at `n = 1`: there is no `ε > 0` satisfying
`minConstantWidthVolumeRadius n ≤ 1 - ε` for all `n ≥ 1`. -/
theorem not_exists_pos_forall_one_le_minConstantWidthVolumeRadius_le :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ n ≥ 1, minConstantWidthVolumeRadius n ≤ 1 - ε := by
  rintro ⟨ε, hε, h⟩
  have h1 : minConstantWidthVolumeRadius 1 ≤ 1 - ε := h 1 le_rfl
  rw [minConstantWidthVolumeRadius_one] at h1
  linarith

/-! ### Explicit Quantitative Threshold (`n ≥ 10000`) and Concrete Witness in `ℝ¹⁰⁰⁰⁰` -/

private lemma mul_sqrt_three_two_three_pow_lt_nine_tenths_pow {n : ℕ} (hn : 10000 ≤ n) :
    (n + 1 : ℝ) * (√(323 / 100 : ℝ) / 2) ^ n < (9 / 10 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hbern : (2 : ℝ) ≤ (324 / 323 : ℝ) ^ 323 := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 323) 323
      have hl : 1 + ((323 : ℕ) : ℝ) * (1 / 323 : ℝ) = 2 := by norm_num
      have hr : (1 : ℝ) + 1 / 323 = 324 / 323 := by norm_num
      rwa [hl, hr] at h
    have hpow14 : (16384 : ℝ) ≤ (324 / 323 : ℝ) ^ 4522 := by
      have h := pow_le_pow_left₀ zero_le_two hbern 14
      rw [show (2 : ℝ) ^ 14 = 16384 by norm_num, ← pow_mul] at h
      exact h
    have hpow5000 : (324 / 323 : ℝ) ^ 4522 ≤ (324 / 323 : ℝ) ^ 5000 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 324 / 323) (by omega)
    have h10001 : (10001 : ℝ) < (324 / 323 : ℝ) ^ 5000 :=
      (by norm_num : (10001 : ℝ) < 16384).trans_le (hpow14.trans hpow5000)
    have hbase_pos : 0 < (323 / 400 : ℝ) ^ 5000 :=
      pow_pos (by norm_num : (0 : ℝ) < 323 / 400) 5000
    have hmul :
        (10001 : ℝ) * (323 / 400 : ℝ) ^ 5000 <
          (324 / 323 : ℝ) ^ 5000 * (323 / 400 : ℝ) ^ 5000 :=
      mul_lt_mul_of_pos_right h10001 hbase_pos
    have hlhs :
        (√(323 / 100 : ℝ) / 2) ^ 10000 = (323 / 400 : ℝ) ^ 5000 := by
      rw [show (10000 : ℕ) = 2 * 5000 by rfl, pow_mul, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 323 / 100)]
      congr 1
      norm_num
    have hrhs :
        (324 / 323 : ℝ) ^ 5000 * (323 / 400 : ℝ) ^ 5000 = (9 / 10 : ℝ) ^ 10000 := by
      rw [← mul_pow, show (10000 : ℕ) = 2 * 5000 by rfl, pow_mul]
      congr 1
      norm_num
    rw [show ((10000 : ℕ) + 1 : ℝ) = 10001 by norm_num, hlhs, ← hrhs]
    exact hmul
  | succ k hk ih =>
    have hstep_ratio : ((k + 1 : ℕ) + 1 : ℝ) ≤ (649 / 648 : ℝ) * (k + 1 : ℝ) := by
      have hk_real : (10000 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      push_cast
      linarith
    have hstep_fac : (649 / 648 : ℝ) * (√(323 / 100 : ℝ) / 2) ≤ 9 / 10 := by
      have hsq :
          ((649 / 648 : ℝ) * (√(323 / 100 : ℝ) / 2)) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 323 / 100)]
        norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
    have hrad_pos : 0 < √(323 / 100 : ℝ) / 2 := by positivity
    calc
      ((k + 1 : ℕ) + 1 : ℝ) * (√(323 / 100 : ℝ) / 2) ^ (k + 1)
          = ((k + 1 : ℕ) + 1 : ℝ) * ((√(323 / 100 : ℝ) / 2) ^ k * (√(323 / 100 : ℝ) / 2)) := by
              rw [pow_succ]
      _ ≤ ((649 / 648 : ℝ) * (k + 1 : ℝ)) *
            ((√(323 / 100 : ℝ) / 2) ^ k * (√(323 / 100 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hstep_ratio (by positivity)
      _ = ((649 / 648 : ℝ) * (√(323 / 100 : ℝ) / 2)) *
            ((k + 1 : ℝ) * (√(323 / 100 : ℝ) / 2) ^ k) := by ring
      _ ≤ (9 / 10 : ℝ) * ((k + 1 : ℝ) * (√(323 / 100 : ℝ) / 2) ^ k) :=
          mul_le_mul_of_nonneg_right hstep_fac (by positivity)
      _ < (9 / 10 : ℝ) * (9 / 10 : ℝ) ^ k :=
          mul_lt_mul_of_pos_left ih (by norm_num)
      _ = (9 / 10 : ℝ) ^ (k + 1) := by rw [pow_succ']

/-- Explicit quantitative volume threshold: for every dimension `n ≥ 10000`, the Lebesgue volume of
`constWidthBody n` is strictly less than `(9 / 10) ^ n` times the volume of the unit ball. -/
theorem volume_real_constWidthBody_lt_of_ge {n : ℕ} (hn : 10000 ≤ n) :
    volume.real (constWidthBody n : Set (EuclideanSpace ℝ (Fin n))) <
      (9 / 10 : ℝ) ^ n * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : NeZero n := ⟨by omega⟩
  have hball_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
      Metric.isBounded_closedBall.measure_lt_top.ne
  have hopt : Real.optRadius / 2 ≤ √(323 / 100 : ℝ) / 2 := by
    have h := Real.isLeast_optRadius.2 Real.sqrt_three_two_three_div_hundred_mem_optRadiusSet
    linarith
  have hpow : (Real.optRadius / 2) ^ n ≤ (√(323 / 100 : ℝ) / 2) ^ n :=
    pow_le_pow_left₀ (by linarith [Real.optRadius_pos]) hopt n
  calc
    volume.real (constWidthBody n : Set (EuclideanSpace ℝ (Fin n)))
        ≤ (n + 1 : ℝ) * (Real.optRadius / 2) ^ n *
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [coe_constWidthBody]
          exact EuclideanSpace.volume_real_constWidthSet_le_optRadius n
    _ ≤ (n + 1 : ℝ) * (√(323 / 100 : ℝ) / 2) ^ n *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hball_pos.le
    _ < (9 / 10 : ℝ) ^ n *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        mul_lt_mul_of_pos_right (mul_sqrt_three_two_three_pow_lt_nine_tenths_pow hn) hball_pos

/-- Explicit quantitative effective-radius threshold: for every dimension `n ≥ 10000`,
`(constWidthBody n).volumeRadius < 9 / 10`. -/
theorem volumeRadius_constWidthBody_lt_nine_tenths_of_ge {n : ℕ} (hn : 10000 ≤ n) :
    (constWidthBody n).volumeRadius < 9 / 10 := by
  have : NeZero n := ⟨by omega⟩
  rw [volumeRadius_lt_iff_volume_real_lt (by norm_num : (0 : ℝ) ≤ 9 / 10),
    finrank_euclideanSpace_fin]
  exact volume_real_constWidthBody_lt_of_ge hn

/-- Explicit quantitative minimum effective-radius threshold: for every dimension `n ≥ 10000`,
`minConstantWidthVolumeRadius n < 9 / 10`. -/
theorem minConstantWidthVolumeRadius_lt_nine_tenths_of_ge {n : ℕ} (hn : 10000 ≤ n) :
    minConstantWidthVolumeRadius n < 9 / 10 :=
  (minConstantWidthVolumeRadius_le_constWidthBody n).trans_lt
    (volumeRadius_constWidthBody_lt_nine_tenths_of_ge hn)

/-- Concrete explicit witness in `EuclideanSpace ℝ (Fin 10000)`: `constWidthBody 10000` is a
full-dimensional convex body of constant width `2` satisfying
`(constWidthBody 10000).volumeRadius < 9 / 10` and having Lebesgue volume strictly less than
`(9 / 10) ^ 10000` times the volume of the unit ball. -/
theorem constWidthBody_ten_thousand_spec :
    Convex.IsConvexBody (constWidthBody 10000 : Set (EuclideanSpace ℝ (Fin 10000))) ∧
      (constWidthBody 10000).HasConstantWidth 2 ∧
      (constWidthBody 10000).volumeRadius < 9 / 10 ∧
      volume.real (constWidthBody 10000 : Set (EuclideanSpace ℝ (Fin 10000))) <
        (9 / 10 : ℝ) ^ 10000 *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 10000)) 1) :=
  ⟨by rw [coe_constWidthBody]; exact isConvexBody_constWidthSet 10000,
    hasConstantWidth_constWidthBody 10000,
    volumeRadius_constWidthBody_lt_nine_tenths_of_ge le_rfl,
    volume_real_constWidthBody_lt_of_ge le_rfl⟩

end ConvexBody

end Papers.arxiv_2405_18501
